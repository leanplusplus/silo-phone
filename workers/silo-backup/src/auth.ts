// Cryptographic authentication helpers for Silo Backup.
// Supports:
//   - Constant-time SHA-256 Bearer verification for DeskPilot admin plane (/admin/v1/*)
//   - Per-device NIST P-256 (uncompressed 65-byte pubkey, raw 64-byte r||s signature,
//     matching SiloEl2 KeyBackend) and Ed25519 (32-byte pubkey, 64-byte signature)

export type KeyAlg = "p256" | "ed25519";
export type DeviceAcl = "rw" | "append-only";

export const EMPTY_SHA256_HEX =
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";

export function bytesToHex(bytes: Uint8Array): string {
  let out = "";
  for (let i = 0; i < bytes.length; i++) {
    out += bytes[i]!.toString(16).padStart(2, "0");
  }
  return out;
}

export function hexToBytes(hex: string): Uint8Array | null {
  const s = hex.trim().toLowerCase();
  if (s.length === 0 || s.length % 2 !== 0 || !/^[0-9a-f]+$/.test(s)) {
    return null;
  }
  const out = new Uint8Array(s.length / 2);
  for (let i = 0; i < out.length; i++) {
    out[i] = parseInt(s.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

export function randomHex(byteLen: number): string {
  const buf = new Uint8Array(byteLen);
  crypto.getRandomValues(buf);
  return bytesToHex(buf);
}

export async function sha256Hex(data: ArrayBuffer | Uint8Array): Promise<string> {
  const digest = await crypto.subtle.digest("SHA-256", data);
  return bytesToHex(new Uint8Array(digest));
}

/** Constant-time token comparison: hashes both inputs to fixed 32-byte SHA-256 digests first. */
export async function verifyAdminToken(authHeader: string | null, expectedToken: string | undefined): Promise<boolean> {
  if (!expectedToken || expectedToken.length < 16) return false;
  if (!authHeader || !authHeader.startsWith("Bearer ")) return false;
  const provided = authHeader.slice(7);
  if (provided.length === 0) return false;
  const enc = new TextEncoder();
  const [providedHash, expectedHash] = await Promise.all([
    crypto.subtle.digest("SHA-256", enc.encode(provided)),
    crypto.subtle.digest("SHA-256", enc.encode(expectedToken)),
  ]);
  return crypto.subtle.timingSafeEqual(providedHash, expectedHash);
}

export function validateDevicePubkey(alg: KeyAlg, pubkeyHex: string): Uint8Array | null {
  const bytes = hexToBytes(pubkeyHex);
  if (!bytes) return null;
  if (alg === "p256") {
    // Uncompressed NIST P-256 SEC1 point: 0x04 || x32 || y32 (65 bytes)
    if (bytes.length !== 65 || bytes[0] !== 0x04) return null;
    return bytes;
  }
  if (alg === "ed25519") {
    if (bytes.length !== 32) return null;
    return bytes;
  }
  return null;
}

export function buildCanonicalSignPayload(
  method: string,
  pathAndQuery: string,
  timestampSec: string,
  bodySha256Hex: string,
): Uint8Array {
  const canonical = `SILO-BACKUP-V1\n${method.toUpperCase()}\n${pathAndQuery}\n${timestampSec}\n${bodySha256Hex.toLowerCase()}`;
  return new TextEncoder().encode(canonical);
}

export async function verifyDeviceSignature(
  alg: KeyAlg,
  pubkeyHex: string,
  sigHex: string,
  payload: Uint8Array,
): Promise<boolean> {
  const pubBytes = validateDevicePubkey(alg, pubkeyHex);
  const sigBytes = hexToBytes(sigHex);
  if (!pubBytes || !sigBytes || sigBytes.length !== 64) return false;
  try {
    if (alg === "p256") {
      const key = await crypto.subtle.importKey(
        "raw",
        pubBytes,
        { name: "ECDSA", namedCurve: "P-256" },
        false,
        ["verify"],
      );
      return await crypto.subtle.verify(
        { name: "ECDSA", hash: "SHA-256" },
        key,
        sigBytes,
        payload,
      );
    }
    const key = await crypto.subtle.importKey(
      "raw",
      pubBytes,
      { name: "Ed25519" },
      false,
      ["verify"],
    );
    return await crypto.subtle.verify("Ed25519", key, sigBytes, payload);
  } catch {
    return false;
  }
}
