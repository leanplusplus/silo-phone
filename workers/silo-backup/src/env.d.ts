// Secret bindings are provisioned via `wrangler secret put` (prod) or `.dev.vars` (local)
// and are intentionally absent from tracked wrangler.jsonc.
interface Env {
  ADMIN_TOKEN?: string;
}
