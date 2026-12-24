// Fails when wrangler.jsonc violates placeholder hygiene, observability, or binding isolation.
import { readFileSync } from "node:fs";
import { parse } from "jsonc-parser";

const rawText = readFileSync(new URL("../wrangler.jsonc", import.meta.url), "utf8");
const config = parse(rawText);
const problems = [];

if (config.name !== "silo-backup") {
  problems.push(`Worker name must be "silo-backup", got "${config.name}"`);
}
if (config.account_id !== "YOUR_CLOUDFLARE_ACCOUNT_ID") {
  problems.push("account_id must remain the placeholder YOUR_CLOUDFLARE_ACCOUNT_ID in git");
}
if (!Array.isArray(config.compatibility_flags) || !config.compatibility_flags.includes("nodejs_compat")) {
  problems.push("compatibility_flags must include nodejs_compat");
}
if (config.observability?.enabled !== true || config.observability?.traces?.enabled !== true) {
  problems.push("observability.enabled and observability.traces.enabled must both be true");
}
if (config.workers_dev !== false || config.preview_urls !== false) {
  problems.push("top-level workers_dev and preview_urls must be false");
}
if ("ADMIN_TOKEN" in (config.vars ?? {})) {
  problems.push("ADMIN_TOKEN must be a Wrangler secret, never in vars");
}

const seen = new Map();
for (const [scopeName, scope] of [["prod", config], ...Object.entries(config.env ?? {})]) {
  for (const d of scope.d1_databases ?? []) {
    const k = `d1:${d.database_name}`;
    if (seen.has(k)) problems.push(`${k} is shared by ${seen.get(k)} and ${scopeName}`);
    seen.set(k, scopeName);
    if (!/^00000000-0000-0000-0000-00000000000\d$/.test(d.database_id ?? "")) {
      problems.push(`${scopeName} D1 database_id must be a placeholder UUID in git`);
    }
  }
  for (const b of scope.r2_buckets ?? []) {
    const k = `r2:${b.bucket_name}`;
    if (seen.has(k)) problems.push(`${k} is shared by ${seen.get(k)} and ${scopeName}`);
    seen.set(k, scopeName);
  }
  if (scope === config) {
    const routes = (scope.routes ?? []).map((r) => r.pattern);
    if (routes.some((p) => p !== "backup.example.com")) {
      problems.push("top-level route must remain placeholder backup.example.com in git");
    }
  } else if (!Array.isArray(scope.routes) || scope.routes.length > 0) {
    problems.push(`${scopeName} must clear routes`);
  }
}

if (problems.length > 0) {
  for (const p of problems) console.error(`wrangler.jsonc: ${p}`);
  process.exit(1);
}
console.log("wrangler.jsonc: ok");
