# Sourced by the EL2 build scripts: resolves LEAN_SILICON and MINI_PRINT, or fails.
if [ -z "${LEAN_SILICON:-}" ]; then
  for cand in \
    "$ROOT_DIR/../lean-silicon/.lake/build/bin/lean-silicon" \
    "$HOME/code/lean-silicon/.lake/build/bin/lean-silicon"; do
    if [ -x "$cand" ]; then
      LEAN_SILICON="$cand"
      break
    fi
  done
fi
if [ ! -x "${LEAN_SILICON:-}" ]; then
  echo "Missing lean-silicon (v0.2.2 or later). Set LEAN_SILICON to the binary from" >&2
  echo "https://github.com/leanplusplus/lean-silicon/releases" >&2
  exit 1
fi
export LEAN_SILICON

UNIML_DIR="${UNIML_DIR:-$(cd "$ROOT_DIR/.." && pwd)/port-4pr-stack/uniml}"
MINI_PRINT="${MINI_PRINT:-$UNIML_DIR/.lake/build/bin/mini-print}"
if [ ! -x "$MINI_PRINT" ]; then
  echo "Missing mini-print at $MINI_PRINT (set UNIML_DIR or MINI_PRINT)" >&2
  exit 1
fi
