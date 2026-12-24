-- Silo Backup initial D1 schema: paired device public keys and per-device encrypted record metadata.

CREATE TABLE IF NOT EXISTS devices (
  device_id    TEXT PRIMARY KEY,
  pubkey_hex   TEXT NOT NULL,
  alg          TEXT NOT NULL CHECK (alg IN ('p256', 'ed25519')),
  acl          TEXT NOT NULL CHECK (acl IN ('rw', 'append-only')),
  quota_bytes  INTEGER NOT NULL DEFAULT 1073741824,
  created_at   INTEGER NOT NULL,
  last_seen_at INTEGER,
  revoked_at   INTEGER
);

CREATE TABLE IF NOT EXISTS records (
  device_id    TEXT NOT NULL,
  container    TEXT NOT NULL,
  record_type  TEXT NOT NULL,
  record_name  TEXT NOT NULL,
  fields_json  TEXT NOT NULL DEFAULT '{}',
  blob_key     TEXT,
  size_bytes   INTEGER NOT NULL DEFAULT 0,
  etag         TEXT NOT NULL,
  saved_at     INTEGER NOT NULL,
  PRIMARY KEY (device_id, container, record_type, record_name),
  FOREIGN KEY (device_id) REFERENCES devices(device_id)
);

CREATE INDEX IF NOT EXISTS idx_records_query
  ON records (device_id, container, record_type, saved_at DESC);
