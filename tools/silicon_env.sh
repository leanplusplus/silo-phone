# Sourced by the EL2 build scripts: resolves LEAN_SILICON and MINI_PRINT, or fails.
if [ -z "${LEAN_SILICON:-}" ]; then
  for cand in \
    "$ROOT_DIR/../lean-silicon/.lake/build/bin/lean-silicon" \
    "$HOME/code/lean-silicon/.lake/build/bin/lean-silicon" \
    "$(command -v lean-silicon 2>/dev/null || true)"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      LEAN_SILICON="$cand"
      break
    fi
  done
fi
if [ ! -x "${LEAN_SILICON:-}" ]; then
  echo "Missing lean-silicon (v0.2.4 or later). Set LEAN_SILICON to the binary from" >&2
  echo "https://github.com/leanplusplus/lean-silicon/releases" >&2
  exit 1
fi
export LEAN_SILICON

if [ -z "${UNIML_DIR:-}" ]; then
  for ucand in \
    "$ROOT_DIR/../uniml" \
    "$HOME/code/uniml"; do
    if [ -f "$ucand/Runtime/Utf8.lean" ]; then
      UNIML_DIR="$ucand"
      break
    fi
  done
fi
UNIML_DIR="${UNIML_DIR:-$(cd "$ROOT_DIR/.." && pwd)/uniml}"
MINI_PRINT="${MINI_PRINT:-$UNIML_DIR/.lake/build/bin/mini-print}"
if [ ! -x "$MINI_PRINT" ]; then
  echo "Missing mini-print at $MINI_PRINT (set UNIML_DIR or MINI_PRINT)" >&2
  exit 1
fi
export UNIML_DIR MINI_PRINT

MINI_RT_EXCLUDE="lean_byte_array_copy_slice,lean_byte_array_push,lean_copy_sarray_nonlinear,lean_dec_ref_cold,lean_initialize_runtime_module,lean_internal_panic_out_of_memory,lean_internal_panic_overflow,lean_internal_panic_unreachable,lean_mk_string_unchecked,lean_sarray_eq_cold,lean_string_append,lean_string_eq_cold,lean_string_mk,lean_string_to_utf8"
if "$MINI_PRINT" --json array 2>/dev/null | grep -q '"lean_copy_sarray"'; then
  MINI_RT_EXCLUDE="lean_copy_sarray,$MINI_RT_EXCLUDE"
fi
export MINI_RT_EXCLUDE
