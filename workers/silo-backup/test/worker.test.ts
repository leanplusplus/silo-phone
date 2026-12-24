import { describe, expect, it } from "vitest";
import { SELF } from "cloudflare:test";
import {
  EMPTY_SHA256_HEX,
  buildCanonicalSignPayload,
  bytesToHex,
  sha256Hex,
} from "../src/auth";

const ADMIN_HEADER = { Authorization: "Bearer test-admin-token-only-for-vitest" };

interface TestDevice {
  deviceId: string;
  alg: "p256" | "ed25519";
  pubkeyHex: string;
  privateKey: CryptoKey;
}

async function generateP256Device(deviceId: string): Promise<TestDevice> {
  const kp = (await crypto.subtle.generateKey(
    { name: "ECDSA", namedCurve: "P-256" },
    true,
    ["sign", "verify"],
  )) as CryptoKeyPair;
  const rawPub = new Uint8Array((await crypto.subtle.exportKey("raw", kp.publicKey)) as ArrayBuffer);
  return { deviceId, alg: "p256", pubkeyHex: bytesToHex(rawPub), privateKey: kp.privateKey };
}

async function generateEd25519Device(deviceId: string): Promise<TestDevice> {
  const kp = (await crypto.subtle.generateKey(
    { name: "Ed25519" },
    true,
    ["sign", "verify"],
  )) as CryptoKeyPair;
  const rawPub = new Uint8Array((await crypto.subtle.exportKey("raw", kp.publicKey)) as ArrayBuffer);
  return { deviceId, alg: "ed25519", pubkeyHex: bytesToHex(rawPub), privateKey: kp.privateKey };
}

async function signDeviceRequest(
  dev: TestDevice,
  method: string,
  pathAndQuery: string,
  body?: Uint8Array | string,
  extraHeaders?: Record<string, string>,
  overrideTs?: number,
): Promise<Response> {
  const bodyBytes =
    body === undefined
      ? null
      : typeof body === "string"
        ? new TextEncoder().encode(body)
        : body;
  const bodySha = bodyBytes ? await sha256Hex(bodyBytes) : EMPTY_SHA256_HEX;
  const ts = String(overrideTs ?? Math.floor(Date.now() / 1000));
  const payload = buildCanonicalSignPayload(method, pathAndQuery, ts, bodySha);
  const sigBuf =
    dev.alg === "p256"
      ? await crypto.subtle.sign({ name: "ECDSA", hash: "SHA-256" }, dev.privateKey, payload)
      : await crypto.subtle.sign("Ed25519", dev.privateKey, payload);
  const headers: Record<string, string> = {
    "X-Silo-Device": dev.deviceId,
    "X-Silo-Timestamp": ts,
    "X-Silo-Signature": bytesToHex(new Uint8Array(sigBuf)),
    "X-Silo-Body-Sha256": bodySha,
    ...(extraHeaders ?? {}),
  };
  return SELF.fetch(`https://backup.example.com${pathAndQuery}`, {
    method,
    headers,
    body: bodyBytes ?? undefined,
  });
}

async function pairDevice(
  dev: TestDevice,
  opts: { acl?: "rw" | "append-only"; quotaBytes?: number; rePair?: boolean } = {},
): Promise<Response> {
  return SELF.fetch("https://backup.example.com/admin/v1/devices", {
    method: "POST",
    headers: { ...ADMIN_HEADER, "Content-Type": "application/json" },
    body: JSON.stringify({
      deviceId: dev.deviceId,
      pubkeyHex: dev.pubkeyHex,
      alg: dev.alg,
      acl: opts.acl ?? "rw",
      quotaBytes: opts.quotaBytes,
      rePair: opts.rePair,
    }),
  });
}

describe("silo-backup worker", () => {
  it("answers /health without auth and fails closed on admin without valid Bearer token", async () => {
    const h = await SELF.fetch("https://backup.example.com/health");
    expect(h.status).toBe(200);
    expect(await h.json()).toEqual({ ok: true, worker: "silo-backup", environment: "prod", v: 1 });

    const noAuth = await SELF.fetch("https://backup.example.com/admin/v1/status");
    expect(noAuth.status).toBe(401);

    const badAuth = await SELF.fetch("https://backup.example.com/admin/v1/status", {
      headers: { Authorization: "Bearer wrong-token" },
    });
    expect(badAuth.status).toBe(401);
  });

  it("pairs a P-256 device, enforces cloudkit save/query/load/delete, CAS If-Match, and streaming R2 blobs", async () => {
    const komodo = await generateP256Device("komodo-test-1");
    expect((await pairDevice(komodo)).status).toBe(201);

    // Account check
    const acct = await signDeviceRequest(komodo, "GET", "/v1/account");
    expect(acct.status).toBe(200);
    expect(await acct.json()).toMatchObject({ status: "available", user: "komodo-test-1", acl: "rw" });

    // Save raw encrypted binary blob via streaming PUT
    const ciphertext = new Uint8Array(4096);
    crypto.getRandomValues(ciphertext);
    const fieldsHeader = encodeURIComponent(JSON.stringify({ kind: "wallet", version: 3 }));
    const put1 = await signDeviceRequest(
      komodo,
      "PUT",
      "/v1/records/WinnowBackup/primary?container=com.btcswift.app",
      ciphertext,
      { "Content-Type": "application/octet-stream", "X-Silo-Fields": fieldsHeader },
    );
    expect(put1.status).toBe(200);
    const put1Json = (await put1.json()) as { etag: string; sizeBytes: number };
    expect(put1Json.sizeBytes).toBe(4096);
    expect(put1Json.etag).toMatch(/^[0-9a-f]{32}$/);

    // CAS conflict with stale If-Match -> 409 serverRecordChanged
    const conflict = await signDeviceRequest(
      komodo,
      "PUT",
      "/v1/records/WinnowBackup/primary?container=com.btcswift.app",
      ciphertext,
      { "If-Match": "00000000000000000000000000000000" },
    );
    expect(conflict.status).toBe(409);
    expect(await conflict.json()).toMatchObject({ error: "serverRecordChanged", currentEtag: put1Json.etag });

    // CAS update with matching If-Match succeeds and rotates etag
    const ciphertext2 = new Uint8Array(1024);
    crypto.getRandomValues(ciphertext2);
    const put2 = await signDeviceRequest(
      komodo,
      "PUT",
      "/v1/records/WinnowBackup/primary?container=com.btcswift.app",
      ciphertext2,
      { "If-Match": put1Json.etag, "X-Silo-Fields": encodeURIComponent(JSON.stringify({ kind: "wallet", version: 4 })) },
    );
    expect(put2.status).toBe(200);
    const put2Json = (await put2.json()) as { etag: string; sizeBytes: number };
    expect(put2Json.etag).not.toBe(put1Json.etag);
    expect(put2Json.sizeBytes).toBe(1024);

    // Query with equals filter + key projection
    const q = await signDeviceRequest(
      komodo,
      "POST",
      "/v1/query",
      JSON.stringify({
        container: "com.btcswift.app",
        type: "WinnowBackup",
        equals: { kind: "wallet", version: 4 },
        keys: ["version"],
      }),
      { "Content-Type": "application/json" },
    );
    expect(q.status).toBe(200);
    const qJson = (await q.json()) as { records: Array<{ name: string; fields: Record<string, unknown> }> };
    expect(qJson.records).toHaveLength(1);
    expect(qJson.records[0]!.name).toBe("primary");
    expect(qJson.records[0]!.fields).toEqual({ version: 4 });

    // Binary GET streams exact bytes back
    const getBin = await signDeviceRequest(
      komodo,
      "GET",
      "/v1/records/WinnowBackup/primary?container=com.btcswift.app",
    );
    expect(getBin.status).toBe(200);
    expect(getBin.headers.get("ETag")).toBe(`"${put2Json.etag}"`);
    const gotBytes = new Uint8Array(await getBin.arrayBuffer());
    expect(bytesToHex(gotBytes)).toBe(bytesToHex(ciphertext2));

    // JSON envelope save & load (EL2 CapBroker convenience path)
    const nvCipher = new Uint8Array([0xde, 0xad, 0xbe, 0xef, 0x01, 0x02]);
    const putJsonResp = await signDeviceRequest(
      komodo,
      "PUT",
      "/v1/records/SiloNv2/latest?container=silo.nv2",
      JSON.stringify({ fields: { seq: 7 }, assetHex: bytesToHex(nvCipher) }),
      { "Content-Type": "application/json" },
    );
    expect(putJsonResp.status).toBe(200);

    const getJsonResp = await signDeviceRequest(
      komodo,
      "GET",
      "/v1/records/SiloNv2/latest?container=silo.nv2&format=json",
    );
    expect(getJsonResp.status).toBe(200);
    expect(await getJsonResp.json()).toMatchObject({
      name: "latest",
      fields: { seq: 7 },
      assetHex: bytesToHex(nvCipher),
    });

    // Admin status shows device usage without exposing blob contents
    const statusResp = await SELF.fetch("https://backup.example.com/admin/v1/status", {
      headers: ADMIN_HEADER,
    });
    expect(statusResp.status).toBe(200);
    const statusJson = (await statusResp.json()) as { devices: Array<{ deviceId: string; recordCount: number; usedBytes: number }> };
    const row = statusJson.devices.find((d) => d.deviceId === "komodo-test-1");
    expect(row).toMatchObject({ recordCount: 2, usedBytes: 1024 + 6 });

    // Delete record
    const del = await signDeviceRequest(
      komodo,
      "DELETE",
      "/v1/records/WinnowBackup/primary?container=com.btcswift.app",
    );
    expect(del.status).toBe(200);
    expect(await del.json()).toEqual({ ok: true, deleted: true });

    const missing = await signDeviceRequest(
      komodo,
      "GET",
      "/v1/records/WinnowBackup/primary?container=com.btcswift.app",
    );
    expect(missing.status).toBe(404);
  });

  it("enforces replay window, Ed25519 auth, append-only ACL, quota, cross-device isolation, and revocation", async () => {
    const stallion = await generateEd25519Device("stallion-append");
    expect((await pairDevice(stallion, { acl: "append-only", quotaBytes: 256 })).status).toBe(201);

    // Stale timestamp rejected
    const stale = await signDeviceRequest(
      stallion,
      "GET",
      "/v1/account",
      undefined,
      undefined,
      Math.floor(Date.now() / 1000) - 900,
    );
    expect(stale.status).toBe(401);

    // First write succeeds
    const b1 = new Uint8Array(128).fill(0xaa);
    const r1 = await signDeviceRequest(stallion, "PUT", "/v1/records/Snap/s1", b1);
    expect(r1.status).toBe(200);

    // Overwrite refused under append-only ACL
    const rOverwrite = await signDeviceRequest(stallion, "PUT", "/v1/records/Snap/s1", b1);
    expect(rOverwrite.status).toBe(403);
    expect(await rOverwrite.json()).toMatchObject({ error: "appendOnly" });

    // Delete refused under append-only ACL
    const rDel = await signDeviceRequest(stallion, "DELETE", "/v1/records/Snap/s1");
    expect(rDel.status).toBe(403);

    // Quota exceeded refused (128 already used, 200 > 256)
    const bBig = new Uint8Array(200).fill(0xbb);
    const rQuota = await signDeviceRequest(stallion, "PUT", "/v1/records/Snap/s2", bBig);
    expect(rQuota.status).toBe(413);
    expect(await rQuota.json()).toMatchObject({ error: "quotaExceeded" });

    // Cross-device isolation: another device cannot read stallion's record
    const other = await generateP256Device("other-device");
    expect((await pairDevice(other)).status).toBe(201);
    const crossRead = await signDeviceRequest(other, "GET", "/v1/records/Snap/s1");
    expect(crossRead.status).toBe(404);

    // Revoking device immediately locks it out
    const rev = await SELF.fetch("https://backup.example.com/admin/v1/devices/stallion-append", {
      method: "DELETE",
      headers: ADMIN_HEADER,
    });
    expect(rev.status).toBe(200);
    expect(await rev.json()).toMatchObject({ ok: true, revoked: true });

    const afterRev = await signDeviceRequest(stallion, "GET", "/v1/account");
    expect(afterRev.status).toBe(403);
    expect(await afterRev.json()).toMatchObject({ error: "deviceRevoked" });
  });
});
