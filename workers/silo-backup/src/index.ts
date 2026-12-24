import {
  EMPTY_SHA256_HEX,
  buildCanonicalSignPayload,
  bytesToHex,
  hexToBytes,
  randomHex,
  sha256Hex,
  validateDevicePubkey,
  verifyAdminToken,
  verifyDeviceSignature,
  type DeviceAcl,
  type KeyAlg,
} from "./auth";

interface DeviceRow {
  device_id: string;
  pubkey_hex: string;
  alg: KeyAlg;
  acl: DeviceAcl;
  quota_bytes: number;
  created_at: number;
  last_seen_at: number | null;
  revoked_at: number | null;
}

interface RecordRow {
  device_id: string;
  container: string;
  record_type: string;
  record_name: string;
  fields_json: string;
  blob_key: string | null;
  size_bytes: number;
  etag: string;
  saved_at: number;
}

interface DeviceStatusRow {
  device_id: string;
  alg: KeyAlg;
  acl: DeviceAcl;
  quota_bytes: number;
  created_at: number;
  last_seen_at: number | null;
  revoked_at: number | null;
  record_count: number;
  used_bytes: number;
  last_backup_at: number | null;
}

const IDENT_RE = /^[A-Za-z0-9._:@-]{1,128}$/;
const MAX_FIELDS_JSON_BYTES = 32 * 1024;
const MAX_JSON_ENVELOPE_BYTES = 2 * 1024 * 1024;

function json(data: unknown, status = 200, extraHeaders?: Record<string, string>): Response {
  return new Response(JSON.stringify(data), {
    status,
    headers: {
      "Content-Type": "application/json; charset=utf-8",
      "Cache-Control": "no-store",
      ...extraHeaders,
    },
  });
}

function logEvent(event: string, fields: Record<string, unknown>): void {
  console.log(JSON.stringify({ event, ...fields }));
}

function parsePositiveInt(raw: string | undefined, fallback: number): number {
  if (!raw) return fallback;
  const n = Number(raw);
  return Number.isSafeInteger(n) && n > 0 ? n : fallback;
}

function isValidIdent(s: string): boolean {
  return IDENT_RE.test(s) && !s.includes("..");
}

function parseContainer(url: URL): string | null {
  const c = (url.searchParams.get("container") ?? "default").trim();
  return isValidIdent(c) ? c : null;
}

function parseRecordRoute(pathname: string): { type: string; name: string } | null {
  const m = /^\/v1\/records\/([^/]+)\/([^/]+)$/.exec(pathname);
  if (!m) return null;
  let type: string;
  let name: string;
  try {
    type = decodeURIComponent(m[1]!);
    name = decodeURIComponent(m[2]!);
  } catch {
    return null;
  }
  if (!isValidIdent(type) || !isValidIdent(name)) return null;
  return { type, name };
}

function parseFieldsObject(raw: unknown): Record<string, unknown> | null {
  if (raw === undefined || raw === null) return {};
  if (typeof raw !== "object" || Array.isArray(raw)) return null;
  const encoded = JSON.stringify(raw);
  if (new TextEncoder().encode(encoded).length > MAX_FIELDS_JSON_BYTES) return null;
  return raw as Record<string, unknown>;
}

function decodeHeaderFields(headerVal: string | null): Record<string, unknown> | null {
  if (!headerVal) return {};
  if (headerVal.length > MAX_FIELDS_JSON_BYTES * 2) return null;
  try {
    const parsed = JSON.parse(decodeURIComponent(headerVal)) as unknown;
    return parseFieldsObject(parsed);
  } catch {
    return null;
  }
}

async function authenticateDevice(
  request: Request,
  url: URL,
  env: Env,
  ctx: ExecutionContext,
  nowSec: number,
): Promise<{ ok: true; device: DeviceRow; claimedBodySha256: string } | { ok: false; response: Response }> {
  const deviceId = (request.headers.get("X-Silo-Device") ?? "").trim();
  const tsStr = (request.headers.get("X-Silo-Timestamp") ?? "").trim();
  const sigHex = (request.headers.get("X-Silo-Signature") ?? "").trim();
  const bodyShaHeader = (request.headers.get("X-Silo-Body-Sha256") ?? EMPTY_SHA256_HEX).trim().toLowerCase();

  if (!isValidIdent(deviceId) || !/^\d{1,15}$/.test(tsStr) || !/^[0-9a-fA-F]{128}$/.test(sigHex)) {
    logEvent("device_auth_failed", { reason: "missing_or_malformed_headers" });
    return { ok: false, response: json({ ok: false, error: "unauthorized" }, 401) };
  }
  if (!/^[0-9a-f]{64}$/.test(bodyShaHeader)) {
    logEvent("device_auth_failed", { reason: "bad_body_sha256", deviceId });
    return { ok: false, response: json({ ok: false, error: "badBodyHash" }, 400) };
  }

  const tsNum = Number(tsStr);
  const skew = parsePositiveInt(env.CLOCK_SKEW_SECONDS, 300);
  if (!Number.isSafeInteger(tsNum) || Math.abs(nowSec - tsNum) > skew) {
    logEvent("device_auth_failed", { reason: "timestamp_skew", deviceId });
    return { ok: false, response: json({ ok: false, error: "timestampSkew" }, 401) };
  }

  const device = await env.DB.prepare(
    "SELECT device_id, pubkey_hex, alg, acl, quota_bytes, created_at, last_seen_at, revoked_at FROM devices WHERE device_id = ?",
  )
    .bind(deviceId)
    .first<DeviceRow>();

  if (!device) {
    logEvent("device_auth_failed", { reason: "unknown_device", deviceId });
    return { ok: false, response: json({ ok: false, error: "unauthorized" }, 401) };
  }
  if (device.revoked_at !== null) {
    logEvent("device_auth_failed", { reason: "revoked_device", deviceId });
    return { ok: false, response: json({ ok: false, error: "deviceRevoked" }, 403) };
  }

  const pathAndQuery = url.pathname + url.search;
  const payload = buildCanonicalSignPayload(request.method, pathAndQuery, tsStr, bodyShaHeader);
  const valid = await verifyDeviceSignature(device.alg, device.pubkey_hex, sigHex, payload);
  if (!valid) {
    logEvent("device_auth_failed", { reason: "invalid_signature", deviceId });
    return { ok: false, response: json({ ok: false, error: "invalidSignature" }, 401) };
  }

  ctx.waitUntil(
    env.DB.prepare("UPDATE devices SET last_seen_at = ? WHERE device_id = ?")
      .bind(nowSec, device.device_id)
      .run()
      .catch((err: unknown) => {
        console.error(JSON.stringify({ event: "last_seen_update_failed", error: String(err) }));
      }),
  );

  return { ok: true, device, claimedBodySha256: bodyShaHeader };
}

async function getDeviceUsedBytes(env: Env, deviceId: string): Promise<number> {
  const row = await env.DB.prepare(
    "SELECT COALESCE(SUM(size_bytes), 0) AS used_bytes FROM records WHERE device_id = ?",
  )
    .bind(deviceId)
    .first<{ used_bytes: number }>();
  return Number(row?.used_bytes ?? 0);
}

async function handleAdmin(request: Request, url: URL, env: Env, nowSec: number): Promise<Response> {
  const ok = await verifyAdminToken(request.headers.get("Authorization"), env.ADMIN_TOKEN);
  if (!ok) {
    logEvent("admin_refused", { path: url.pathname, method: request.method });
    return json({ ok: false, error: "unauthorized" }, 401);
  }

  if (request.method === "GET" && url.pathname === "/admin/v1/status") {
    const res = await env.DB.prepare(
      `SELECT d.device_id, d.alg, d.acl, d.quota_bytes, d.created_at, d.last_seen_at, d.revoked_at,
              COUNT(r.record_name) AS record_count,
              COALESCE(SUM(r.size_bytes), 0) AS used_bytes,
              MAX(r.saved_at) AS last_backup_at
       FROM devices d
       LEFT JOIN records r ON r.device_id = d.device_id
       GROUP BY d.device_id
       ORDER BY d.created_at ASC`,
    ).all<DeviceStatusRow>();

    return json({
      ok: true,
      worker: "silo-backup",
      environment: env.ENVIRONMENT ?? "prod",
      nowSec,
      devices: res.results.map((d) => ({
        deviceId: d.device_id,
        alg: d.alg,
        acl: d.acl,
        quotaBytes: Number(d.quota_bytes),
        usedBytes: Number(d.used_bytes),
        recordCount: Number(d.record_count),
        createdAt: Number(d.created_at),
        lastSeenAt: d.last_seen_at === null ? null : Number(d.last_seen_at),
        revokedAt: d.revoked_at === null ? null : Number(d.revoked_at),
        lastBackupAt: d.last_backup_at === null ? null : Number(d.last_backup_at),
      })),
    });
  }

  if (request.method === "POST" && url.pathname === "/admin/v1/devices") {
    let body: {
      deviceId?: string;
      device_id?: string;
      pubkeyHex?: string;
      pubkey_hex?: string;
      alg?: string;
      acl?: string;
      quotaBytes?: number;
      quota_bytes?: number;
      rePair?: boolean;
    };
    try {
      body = await request.json();
    } catch {
      return json({ ok: false, error: "badJson" }, 400);
    }

    const deviceId = (body.deviceId ?? body.device_id ?? "").trim();
    const pubkeyHex = (body.pubkeyHex ?? body.pubkey_hex ?? "").trim().toLowerCase();
    const alg: KeyAlg = body.alg === "ed25519" ? "ed25519" : "p256";
    if (body.alg !== undefined && body.alg !== "p256" && body.alg !== "ed25519") {
      return json({ ok: false, error: "invalidAlg" }, 400);
    }
    const acl: DeviceAcl = body.acl === "append-only" ? "append-only" : "rw";
    if (body.acl !== undefined && body.acl !== "rw" && body.acl !== "append-only") {
      return json({ ok: false, error: "invalidAcl" }, 400);
    }
    if (!isValidIdent(deviceId)) {
      return json({ ok: false, error: "invalidDeviceId" }, 400);
    }
    if (!validateDevicePubkey(alg, pubkeyHex)) {
      return json({ ok: false, error: "invalidPubkey" }, 400);
    }

    const defaultQuota = parsePositiveInt(env.DEFAULT_QUOTA_BYTES, 1073741824);
    const rawQuota = body.quotaBytes ?? body.quota_bytes;
    const quotaBytes =
      typeof rawQuota === "number" && Number.isSafeInteger(rawQuota) && rawQuota > 0
        ? rawQuota
        : defaultQuota;

    const existing = await env.DB.prepare(
      "SELECT device_id, revoked_at FROM devices WHERE device_id = ?",
    )
      .bind(deviceId)
      .first<{ device_id: string; revoked_at: number | null }>();

    if (existing && existing.revoked_at !== null && body.rePair !== true) {
      return json({ ok: false, error: "deviceWasRevoked", hint: "pass rePair:true to re-enroll" }, 409);
    }

    await env.DB.prepare(
      `INSERT INTO devices (device_id, pubkey_hex, alg, acl, quota_bytes, created_at, revoked_at)
       VALUES (?, ?, ?, ?, ?, ?, NULL)
       ON CONFLICT(device_id) DO UPDATE SET
         pubkey_hex = excluded.pubkey_hex,
         alg = excluded.alg,
         acl = excluded.acl,
         quota_bytes = excluded.quota_bytes,
         revoked_at = NULL`,
    )
      .bind(deviceId, pubkeyHex, alg, acl, quotaBytes, nowSec)
      .run();

    logEvent("device_paired", { deviceId, alg, acl, quotaBytes });
    return json({ ok: true, deviceId, alg, acl, quotaBytes }, existing ? 200 : 201);
  }

  const delMatch = /^\/admin\/v1\/devices\/([^/]+)$/.exec(url.pathname);
  if (request.method === "DELETE" && delMatch) {
    let deviceId: string;
    try {
      deviceId = decodeURIComponent(delMatch[1]!);
    } catch {
      return json({ ok: false, error: "invalidDeviceId" }, 400);
    }
    if (!isValidIdent(deviceId)) {
      return json({ ok: false, error: "invalidDeviceId" }, 400);
    }
    const res = await env.DB.prepare(
      "UPDATE devices SET revoked_at = ? WHERE device_id = ? AND revoked_at IS NULL",
    )
      .bind(nowSec, deviceId)
      .run();
    const revoked = (res.meta.changes ?? 0) > 0;
    logEvent("device_revoked", { deviceId, revoked });
    return json({ ok: true, deviceId, revoked, revokedAt: nowSec });
  }

  return json({ ok: false, error: "notFound" }, 404);
}

async function handleQuery(
  request: Request,
  env: Env,
  device: DeviceRow,
  claimedBodySha256: string,
): Promise<Response> {
  const rawBuf = new Uint8Array(await request.arrayBuffer());
  if (rawBuf.length > 65536) {
    return json({ ok: false, error: "queryTooLarge" }, 413);
  }
  const actualSha = await sha256Hex(rawBuf);
  if (actualSha !== claimedBodySha256) {
    return json({ ok: false, error: "bodyHashMismatch" }, 401);
  }

  let body: {
    container?: string;
    type?: string;
    equals?: Record<string, unknown>;
    sortBy?: string;
    ascending?: boolean;
    keys?: string[];
    limit?: number;
  };
  try {
    body = JSON.parse(new TextDecoder().decode(rawBuf)) as typeof body;
  } catch {
    return json({ ok: false, error: "badJson" }, 400);
  }

  const container = (body.container ?? "default").trim();
  const recordType = (body.type ?? "").trim();
  if (!isValidIdent(container) || !isValidIdent(recordType)) {
    return json({ ok: false, error: "invalidQueryTarget" }, 400);
  }

  const limit = Math.min(Math.max(Number(body.limit ?? 100) || 100, 1), 500);
  const rows = await env.DB.prepare(
    `SELECT record_name, record_type, container, fields_json, size_bytes, etag, saved_at
     FROM records
     WHERE device_id = ? AND container = ? AND record_type = ?
     ORDER BY saved_at DESC
     LIMIT 1000`,
  )
    .bind(device.device_id, container, recordType)
    .all<RecordRow>();

  const equals = body.equals && typeof body.equals === "object" && !Array.isArray(body.equals)
    ? body.equals
    : null;

  let items = rows.results.map((r) => {
    let fields: Record<string, unknown> = {};
    try {
      const parsed = JSON.parse(r.fields_json) as unknown;
      if (parsed && typeof parsed === "object" && !Array.isArray(parsed)) {
        fields = parsed as Record<string, unknown>;
      }
    } catch {
      fields = {};
    }
    return {
      name: r.record_name,
      type: r.record_type,
      container: r.container,
      etag: r.etag,
      sizeBytes: Number(r.size_bytes),
      savedAt: Number(r.saved_at),
      fields,
    };
  });

  if (equals) {
    items = items.filter((item) =>
      Object.entries(equals).every(([k, expected]) => item.fields[k] === expected),
    );
  }

  if (body.sortBy && typeof body.sortBy === "string") {
    const sortKey = body.sortBy;
    const asc = body.ascending !== false;
    items.sort((a, b) => {
      const va = sortKey === "savedAt" ? a.savedAt : a.fields[sortKey];
      const vb = sortKey === "savedAt" ? b.savedAt : b.fields[sortKey];
      let cmp = 0;
      if (typeof va === "number" && typeof vb === "number") {
        cmp = va - vb;
      } else {
        cmp = String(va ?? "").localeCompare(String(vb ?? ""));
      }
      return asc ? cmp : -cmp;
    });
  }

  items = items.slice(0, limit);

  if (Array.isArray(body.keys) && body.keys.length > 0) {
    const allowedKeys = new Set(body.keys.filter((k): k is string => typeof k === "string"));
    items = items.map((item) => {
      const projected: Record<string, unknown> = {};
      for (const [k, v] of Object.entries(item.fields)) {
        if (allowedKeys.has(k)) projected[k] = v;
      }
      return { ...item, fields: projected };
    });
  }

  return json({ ok: true, records: items });
}

interface StreamPutResult {
  sizeBytes: number;
  bodySha256: string;
  tooLarge: boolean;
}

/** Streams request.body straight to R2 while computing SHA-256 and enforcing maxBytes.
 *  Uses FixedLengthStream when Content-Length is known (zero full-body buffering). */
async function streamBodyToR2AndHash(
  body: ReadableStream<Uint8Array>,
  bucket: R2Bucket,
  blobKey: string,
  maxBytes: number,
  contentLength: number | null,
): Promise<StreamPutResult> {
  if (contentLength !== null && contentLength > 0) {
    if (contentLength > maxBytes) {
      return { sizeBytes: contentLength, bodySha256: "", tooLarge: true };
    }
    const [forR2, forHash] = body.tee();
    const fixed = new FixedLengthStream(contentLength);
    const digestStream = new crypto.DigestStream("SHA-256");
    try {
      const pipeR2 = forR2.pipeTo(fixed.writable);
      const hashDone = forHash.pipeTo(digestStream);
      const putDone = bucket.put(blobKey, fixed.readable, {
        httpMetadata: { contentType: "application/octet-stream" },
      });
      await Promise.all([pipeR2, hashDone, putDone]);
      const digestBuf = await digestStream.digest;
      return {
        sizeBytes: contentLength,
        bodySha256: bytesToHex(new Uint8Array(digestBuf)),
        tooLarge: false,
      };
    } catch (err) {
      await bucket.delete(blobKey).catch(() => {});
      throw err;
    }
  }

  // Fallback for chunked transfer without Content-Length: read into bounded chunks <= maxBytes
  const reader = body.getReader();
  const chunks: Uint8Array[] = [];
  let sizeBytes = 0;
  for (;;) {
    const { done, value } = await reader.read();
    if (done) break;
    if (!value) continue;
    sizeBytes += value.byteLength;
    if (sizeBytes > maxBytes) {
      await reader.cancel().catch(() => {});
      return { sizeBytes, bodySha256: "", tooLarge: true };
    }
    chunks.push(value);
  }
  const merged = new Uint8Array(sizeBytes);
  let off = 0;
  for (const c of chunks) {
    merged.set(c, off);
    off += c.byteLength;
  }
  const bodySha256 = await sha256Hex(merged);
  if (sizeBytes > 0) {
    await bucket.put(blobKey, merged, {
      httpMetadata: { contentType: "application/octet-stream" },
    });
  }
  return { sizeBytes, bodySha256, tooLarge: false };
}

async function handlePutRecord(
  request: Request,
  url: URL,
  env: Env,
  ctx: ExecutionContext,
  device: DeviceRow,
  claimedBodySha256: string,
  route: { type: string; name: string },
  container: string,
  nowSec: number,
): Promise<Response> {
  const maxRecordBytes = parsePositiveInt(env.MAX_RECORD_BYTES, 33554432);
  const contentLengthHdr = request.headers.get("Content-Length");
  let knownContentLength: number | null = null;
  if (contentLengthHdr !== null) {
    const cl = Number(contentLengthHdr);
    if (!Number.isSafeInteger(cl) || cl < 0 || cl > maxRecordBytes) {
      return json({ ok: false, error: "recordTooLarge", maxBytes: maxRecordBytes }, 413);
    }
    knownContentLength = cl;
  }

  const existing = await env.DB.prepare(
    `SELECT blob_key, size_bytes, etag
     FROM records
     WHERE device_id = ? AND container = ? AND record_type = ? AND record_name = ?`,
  )
    .bind(device.device_id, container, route.type, route.name)
    .first<{ blob_key: string | null; size_bytes: number; etag: string }>();

  if (device.acl === "append-only" && existing) {
    return json({ ok: false, error: "appendOnly" }, 403);
  }

  const ifMatch = request.headers.get("If-Match")?.trim();
  if (ifMatch) {
    const cleanMatch = ifMatch.replace(/^"|"$/g, "");
    if (!existing || existing.etag !== cleanMatch) {
      return json(
        {
          ok: false,
          error: "serverRecordChanged",
          currentEtag: existing?.etag ?? null,
        },
        409,
      );
    }
  }

  const newEtag = randomHex(16);
  const blobKey = `v1/${device.device_id}/${container}/${route.type}/${route.name}/${newEtag}`;
  const contentType = (request.headers.get("Content-Type") ?? "").toLowerCase();

  let fieldsObj: Record<string, unknown> = {};
  let storedBlobKey: string | null = null;
  let newSizeBytes = 0;

  if (contentType.startsWith("application/json")) {
    const rawBuf = new Uint8Array(await request.arrayBuffer());
    if (rawBuf.length > MAX_JSON_ENVELOPE_BYTES) {
      return json({ ok: false, error: "recordTooLarge", maxBytes: MAX_JSON_ENVELOPE_BYTES }, 413);
    }
    const actualSha = await sha256Hex(rawBuf);
    if (actualSha !== claimedBodySha256) {
      return json({ ok: false, error: "bodyHashMismatch" }, 401);
    }
    let parsed: { fields?: unknown; assetHex?: string; asset?: string };
    try {
      parsed = JSON.parse(new TextDecoder().decode(rawBuf)) as typeof parsed;
    } catch {
      return json({ ok: false, error: "badJson" }, 400);
    }
    const validFields = parseFieldsObject(parsed.fields);
    if (!validFields) {
      return json({ ok: false, error: "invalidFields" }, 400);
    }
    fieldsObj = validFields;
    const assetHex = parsed.assetHex ?? parsed.asset;
    if (assetHex !== undefined && assetHex !== "") {
      const assetBytes = hexToBytes(assetHex);
      if (!assetBytes) {
        return json({ ok: false, error: "invalidAssetHex" }, 400);
      }
      if (assetBytes.byteLength > maxRecordBytes) {
        return json({ ok: false, error: "recordTooLarge", maxBytes: maxRecordBytes }, 413);
      }
      const usedBytes = await getDeviceUsedBytes(env, device.device_id);
      const projected = usedBytes - Number(existing?.size_bytes ?? 0) + assetBytes.byteLength;
      if (projected > Number(device.quota_bytes)) {
        return json({ ok: false, error: "quotaExceeded", quotaBytes: Number(device.quota_bytes) }, 413);
      }
      await env.BLOBS.put(blobKey, assetBytes, {
        httpMetadata: { contentType: "application/octet-stream" },
      });
      storedBlobKey = blobKey;
      newSizeBytes = assetBytes.byteLength;
    }
  } else {
    const parsedFields = decodeHeaderFields(request.headers.get("X-Silo-Fields"));
    if (!parsedFields) {
      return json({ ok: false, error: "invalidFields" }, 400);
    }
    fieldsObj = parsedFields;

    if (!request.body) {
      if (claimedBodySha256 !== EMPTY_SHA256_HEX) {
        return json({ ok: false, error: "bodyHashMismatch" }, 401);
      }
    } else {
      const streamed = await streamBodyToR2AndHash(
        request.body,
        env.BLOBS,
        blobKey,
        maxRecordBytes,
        knownContentLength,
      );
      if (streamed.tooLarge) {
        return json({ ok: false, error: "recordTooLarge", maxBytes: maxRecordBytes }, 413);
      }
      if (streamed.bodySha256 !== claimedBodySha256) {
        ctx.waitUntil(env.BLOBS.delete(blobKey).catch(() => {}));
        return json({ ok: false, error: "bodyHashMismatch" }, 401);
      }
      if (streamed.sizeBytes === 0) {
        ctx.waitUntil(env.BLOBS.delete(blobKey).catch(() => {}));
      } else {
        const usedBytes = await getDeviceUsedBytes(env, device.device_id);
        const projected = usedBytes - Number(existing?.size_bytes ?? 0) + streamed.sizeBytes;
        if (projected > Number(device.quota_bytes)) {
          ctx.waitUntil(env.BLOBS.delete(blobKey).catch(() => {}));
          return json({ ok: false, error: "quotaExceeded", quotaBytes: Number(device.quota_bytes) }, 413);
        }
        storedBlobKey = blobKey;
        newSizeBytes = streamed.sizeBytes;
      }
    }
  }

  const fieldsJson = JSON.stringify(fieldsObj);

  if (ifMatch && existing) {
    const cleanMatch = ifMatch.replace(/^"|"$/g, "");
    const upd = await env.DB.prepare(
      `UPDATE records
       SET fields_json = ?, blob_key = ?, size_bytes = ?, etag = ?, saved_at = ?
       WHERE device_id = ? AND container = ? AND record_type = ? AND record_name = ? AND etag = ?`,
    )
      .bind(fieldsJson, storedBlobKey, newSizeBytes, newEtag, nowSec, device.device_id, container, route.type, route.name, cleanMatch)
      .run();
    if ((upd.meta.changes ?? 0) === 0) {
      if (storedBlobKey) ctx.waitUntil(env.BLOBS.delete(storedBlobKey).catch(() => {}));
      return json({ ok: false, error: "serverRecordChanged" }, 409);
    }
  } else {
    await env.DB.prepare(
      `INSERT INTO records (device_id, container, record_type, record_name, fields_json, blob_key, size_bytes, etag, saved_at)
       VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
       ON CONFLICT(device_id, container, record_type, record_name) DO UPDATE SET
         fields_json = excluded.fields_json,
         blob_key = excluded.blob_key,
         size_bytes = excluded.size_bytes,
         etag = excluded.etag,
         saved_at = excluded.saved_at`,
    )
      .bind(device.device_id, container, route.type, route.name, fieldsJson, storedBlobKey, newSizeBytes, newEtag, nowSec)
      .run();
  }

  if (existing?.blob_key && existing.blob_key !== storedBlobKey) {
    const staleKey = existing.blob_key;
    ctx.waitUntil(
      env.BLOBS.delete(staleKey).catch((err: unknown) => {
        console.error(JSON.stringify({ event: "r2_gc_failed", error: String(err) }));
      }),
    );
  }

  logEvent("record_saved", {
    deviceId: device.device_id,
    container,
    type: route.type,
    sizeBytes: newSizeBytes,
  });

  return json(
    {
      ok: true,
      name: route.name,
      type: route.type,
      container,
      etag: newEtag,
      sizeBytes: newSizeBytes,
      savedAt: nowSec,
    },
    200,
    { ETag: `"${newEtag}"` },
  );
}

async function handleGetRecord(
  request: Request,
  url: URL,
  env: Env,
  device: DeviceRow,
  claimedBodySha256: string,
  route: { type: string; name: string },
  container: string,
): Promise<Response> {
  if (claimedBodySha256 !== EMPTY_SHA256_HEX) {
    return json({ ok: false, error: "bodyHashMismatch" }, 401);
  }

  const row = await env.DB.prepare(
    `SELECT fields_json, blob_key, size_bytes, etag, saved_at
     FROM records
     WHERE device_id = ? AND container = ? AND record_type = ? AND record_name = ?`,
  )
    .bind(device.device_id, container, route.type, route.name)
    .first<RecordRow>();

  if (!row) {
    return json({ ok: false, error: "notFound" }, 404);
  }

  const maxBytesParam = url.searchParams.get("maxBytes");
  if (maxBytesParam !== null) {
    const maxBytes = Number(maxBytesParam);
    if (!Number.isSafeInteger(maxBytes) || maxBytes <= 0) {
      return json({ ok: false, error: "invalidMaxBytes" }, 400);
    }
    if (Number(row.size_bytes) > maxBytes) {
      return json({ ok: false, error: "recordTooLarge", sizeBytes: Number(row.size_bytes), maxBytes }, 413);
    }
  }

  const metaOnly = url.searchParams.get("meta") === "1";
  const wantJson = url.searchParams.get("format") === "json";

  if (metaOnly || (!row.blob_key && !wantJson)) {
    let fields: unknown = {};
    try {
      fields = JSON.parse(row.fields_json);
    } catch {
      fields = {};
    }
    return json(
      {
        ok: true,
        name: route.name,
        type: route.type,
        container,
        etag: row.etag,
        sizeBytes: Number(row.size_bytes),
        savedAt: Number(row.saved_at),
        fields,
      },
      200,
      { ETag: `"${row.etag}"` },
    );
  }

  if (wantJson) {
    let fields: unknown = {};
    try {
      fields = JSON.parse(row.fields_json);
    } catch {
      fields = {};
    }
    let assetHex = "";
    if (row.blob_key) {
      if (Number(row.size_bytes) > MAX_JSON_ENVELOPE_BYTES) {
        return json({ ok: false, error: "useBinaryDownload" }, 413);
      }
      const obj = await env.BLOBS.get(row.blob_key);
      if (obj) {
        assetHex = bytesToHex(new Uint8Array(await obj.arrayBuffer()));
      }
    }
    return json(
      {
        ok: true,
        name: route.name,
        type: route.type,
        container,
        etag: row.etag,
        sizeBytes: Number(row.size_bytes),
        savedAt: Number(row.saved_at),
        fields,
        assetHex,
      },
      200,
      { ETag: `"${row.etag}"` },
    );
  }

  const obj = await env.BLOBS.get(row.blob_key!);
  if (!obj) {
    return json({ ok: false, error: "blobMissing" }, 404);
  }

  return new Response(obj.body, {
    status: 200,
    headers: {
      "Content-Type": "application/octet-stream",
      "Cache-Control": "no-store",
      ETag: `"${row.etag}"`,
      "X-Silo-Fields": encodeURIComponent(row.fields_json),
      "X-Silo-Saved-At": String(row.saved_at),
      "X-Silo-Size-Bytes": String(row.size_bytes),
    },
  });
}

async function handleDeleteRecord(
  env: Env,
  ctx: ExecutionContext,
  device: DeviceRow,
  claimedBodySha256: string,
  route: { type: string; name: string },
  container: string,
): Promise<Response> {
  if (claimedBodySha256 !== EMPTY_SHA256_HEX) {
    return json({ ok: false, error: "bodyHashMismatch" }, 401);
  }
  if (device.acl === "append-only") {
    return json({ ok: false, error: "appendOnly" }, 403);
  }

  const existing = await env.DB.prepare(
    `SELECT blob_key FROM records
     WHERE device_id = ? AND container = ? AND record_type = ? AND record_name = ?`,
  )
    .bind(device.device_id, container, route.type, route.name)
    .first<{ blob_key: string | null }>();

  const res = await env.DB.prepare(
    `DELETE FROM records
     WHERE device_id = ? AND container = ? AND record_type = ? AND record_name = ?`,
  )
    .bind(device.device_id, container, route.type, route.name)
    .run();

  if (existing?.blob_key) {
    const staleKey = existing.blob_key;
    ctx.waitUntil(
      env.BLOBS.delete(staleKey).catch((err: unknown) => {
        console.error(JSON.stringify({ event: "r2_delete_failed", error: String(err) }));
      }),
    );
  }

  const deleted = (res.meta.changes ?? 0) > 0;
  logEvent("record_deleted", { deviceId: device.device_id, container, type: route.type, deleted });
  return json({ ok: true, deleted });
}

export default {
  async fetch(request: Request, env: Env, ctx: ExecutionContext): Promise<Response> {
    try {
      const url = new URL(request.url);
      const nowSec = Math.floor(Date.now() / 1000);

      if (request.method === "GET" && url.pathname === "/health") {
        return json({
          ok: true,
          worker: "silo-backup",
          environment: env.ENVIRONMENT ?? "prod",
          v: 1,
        });
      }

      if (url.pathname.startsWith("/admin/v1/")) {
        return await handleAdmin(request, url, env, nowSec);
      }

      if (url.pathname.startsWith("/v1/")) {
        const auth = await authenticateDevice(request, url, env, ctx, nowSec);
        if (!auth.ok) return auth.response;

        if (request.method === "GET" && url.pathname === "/v1/account") {
          if (auth.claimedBodySha256 !== EMPTY_SHA256_HEX) {
            return json({ ok: false, error: "bodyHashMismatch" }, 401);
          }
          const usedBytes = await getDeviceUsedBytes(env, auth.device.device_id);
          return json({
            status: "available",
            user: auth.device.device_id,
            acl: auth.device.acl,
            quotaBytes: Number(auth.device.quota_bytes),
            usedBytes,
          });
        }

        if (request.method === "POST" && url.pathname === "/v1/query") {
          return await handleQuery(request, env, auth.device, auth.claimedBodySha256);
        }

        const route = parseRecordRoute(url.pathname);
        if (route) {
          const container = parseContainer(url);
          if (!container) {
            return json({ ok: false, error: "invalidContainer" }, 400);
          }
          if (request.method === "PUT") {
            return await handlePutRecord(
              request,
              url,
              env,
              ctx,
              auth.device,
              auth.claimedBodySha256,
              route,
              container,
              nowSec,
            );
          }
          if (request.method === "GET") {
            return await handleGetRecord(
              request,
              url,
              env,
              auth.device,
              auth.claimedBodySha256,
              route,
              container,
            );
          }
          if (request.method === "DELETE") {
            return await handleDeleteRecord(
              env,
              ctx,
              auth.device,
              auth.claimedBodySha256,
              route,
              container,
            );
          }
        }
      }

      return json({ ok: false, error: "notFound" }, 404);
    } catch (err) {
      const msg = err instanceof Error ? err.message : "unknown";
      console.error(JSON.stringify({ event: "unhandled_error", error: msg }));
      return json({ ok: false, error: "internalError" }, 500);
    }
  },
} satisfies ExportedHandler<Env>;
