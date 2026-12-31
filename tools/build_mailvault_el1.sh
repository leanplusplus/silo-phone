#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

LLVM_TC="${LLVM_TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0}"
MAILVAULT_DIR="${MAILVAULT_DIR:-/Users/posix4e/code/mailvault-v3}"
WINNOW_LEAN_DIR="${WINNOW_LEAN_DIR:-/Users/posix4e/code/winnow-lean}"

# Resolve v4.35.0 lean-silicon binary (el1_mailvault uses leanprover/lean4:v4.35.0)
resolve_lean_silicon_v435() {
  if [ -n "${LEAN_SILICON_V435:-}" ] && [ -x "$LEAN_SILICON_V435" ]; then
    printf '%s' "$LEAN_SILICON_V435"
    return
  fi
  if [ -n "${LEAN_SILICON:-}" ] && [ -x "$LEAN_SILICON" ]; then
    # If caller passed the lean4-stack-v4 binary, prefer sibling build/v435/lean-silicon
    local cand_root
    cand_root="$(cd "$(dirname "$LEAN_SILICON")/../../.." 2>/dev/null && pwd || true)"
    if [ -n "$cand_root" ] && [ -x "$cand_root/build/v435/lean-silicon" ]; then
      printf '%s' "$cand_root/build/v435/lean-silicon"
      return
    fi
    printf '%s' "$LEAN_SILICON"
    return
  fi
  for p in \
    "$(cd "$PWD/.." && pwd)/lean-silicon/build/v435/lean-silicon" \
    "$HOME/.gemini/antigravity/scratch/lean-silicon/build/v435/lean-silicon"; do
    if [ -x "$p" ]; then
      printf '%s' "$p"
      return
    fi
  done
}

resolve_uniml_dir() {
  if [ -n "${UNIML_DIR:-}" ] && [ -d "$UNIML_DIR" ]; then
    printf '%s' "$UNIML_DIR"
    return
  fi
  for p in \
    "$(cd "$PWD/.." && pwd)/port-4pr-stack/uniml" \
    "$HOME/.gemini/antigravity/scratch/port-4pr-stack/uniml"; do
    if [ -d "$p" ]; then
      printf '%s' "$p"
      return
    fi
  done
}

SILICON_BIN="$(resolve_lean_silicon_v435)"
UNIML_DIR="$(resolve_uniml_dir)"
MINI_PRINT="${MINI_PRINT:-$UNIML_DIR/.lake/build/bin/mini-print}"

if [ ! -x "$LLVM_TC/bin/clang" ]; then
  echo "ERROR: Missing Lean 4 v4.35.0 clang (assembler) at $LLVM_TC/bin/clang" >&2
  exit 1
fi
if [ -z "$SILICON_BIN" ] || [ ! -x "$SILICON_BIN" ]; then
  echo "ERROR: Missing v4.35.0 lean-silicon binary (set LEAN_SILICON_V435 or LEAN_SILICON)" >&2
  exit 1
fi
if [ -z "$UNIML_DIR" ] || [ ! -x "$MINI_PRINT" ]; then
  echo "ERROR: Missing mini-print binary at $MINI_PRINT (set UNIML_DIR / MINI_PRINT)" >&2
  exit 1
fi
if [ ! -d "$MAILVAULT_DIR/lean/Vault" ] || [ ! -d "$MAILVAULT_DIR/app/App" ]; then
  echo "ERROR: Missing mailvault-v3 repository at $MAILVAULT_DIR" >&2
  exit 1
fi
if [ ! -d "$WINNOW_LEAN_DIR/Lean" ]; then
  echo "ERROR: Missing winnow-lean repository at $WINNOW_LEAN_DIR" >&2
  exit 1
fi

AS="$LLVM_TC/bin/clang"
mkdir -p build build/mailvault_silicon_objs
ln -sf "$LLVM_TC/bin/ld64.lld" build/ld.lld
LD="$PWD/build/ld.lld"

echo "1. Building Zero-C MailVaultHost + MailVaultEl1 via Lake (leanprover/lean4:v4.35.0)..."
(cd el1_mailvault && lake build MailVaultHost)

echo "2. Assembling minimal entry asm (0 C files!) & compiling Zero-C EL1 runtime (MailVaultNativeHal + MailVaultInitRt + Mini/MiniRt)..."
"$AS" -c --target=aarch64-unknown-none-elf -ffreestanding -nostdinc \
  -fpie -mstrict-align -Oz \
  -o build/mailvault_silicon_objs/mailvault_el1_entry.o el1_mailvault/mailvault_el1_entry.S

(cd el1_mailvault && \
  lake env "$SILICON_BIN" --arch arm64 --format elf64 --visibility hidden --function-sections \
    --no-main --no-init --no-boxed --quiet compile-file MailVaultNativeHal.lean ../build/mailvault_silicon_objs/mv_native_hal.o && \
  lake env "$SILICON_BIN" --arch arm64 --format elf64 --visibility hidden --function-sections \
    --no-main --no-init --quiet compile-file MailVaultInitRt.lean ../build/mailvault_silicon_objs/mv_init_rt.o)

MINI_RT_EXCLUDE="lean_byte_array_copy_slice,lean_byte_array_push,lean_copy_sarray_nonlinear,lean_dec_ref_cold,lean_initialize_runtime_module,lean_internal_panic_out_of_memory,lean_internal_panic_overflow,lean_internal_panic_unreachable,lean_mk_string_unchecked,lean_sarray_eq_cold,lean_string_append,lean_string_eq_cold,lean_string_mk,lean_string_to_utf8"
if "$MINI_PRINT" --json array 2>/dev/null | grep -q '"lean_copy_sarray"'; then
  MINI_RT_EXCLUDE="lean_copy_sarray,$MINI_RT_EXCLUDE"
fi
"$SILICON_BIN" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
  emit-mini-rt --exclude "$MINI_RT_EXCLUDE" build/mailvault_silicon_objs/mini_rt.o

"$MINI_PRINT" --json alloc > build/mailvault_silicon_objs/mini_alloc.json
"$SILICON_BIN" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
  compile-mini build/mailvault_silicon_objs/mini_alloc.json build/mailvault_silicon_objs/mini_alloc.o \
  --rename rt_malloc=mini_rt_malloc --rename rt_free=mini_rt_free

for part in free array hash string number small; do
  "$MINI_PRINT" --json "$part" > "build/mailvault_silicon_objs/mini_${part}.json"
  "$SILICON_BIN" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
    compile-mini "build/mailvault_silicon_objs/mini_${part}.json" "build/mailvault_silicon_objs/mini_${part}.o"
done

(cd el1_mailvault && \
  lake env "$SILICON_BIN" --arch arm64 --format elf64 --visibility hidden --function-sections \
    --no-main --no-init --quiet compile-file "$UNIML_DIR/Runtime/Utf8.lean" ../build/mailvault_silicon_objs/mini_utf8.o && \
  lake env "$SILICON_BIN" --arch arm64 --format elf64 --visibility hidden --function-sections \
    --no-main --no-init --quiet compile-file "$UNIML_DIR/Runtime/Big.lean" ../build/mailvault_silicon_objs/mini_big.o)

echo "3. Compiling ALL MailVault Lean modules natively with lean-silicon v4.35.0 (0 C files, 0 Clang IR!)..."
python3 - "$SILICON_BIN" "$MAILVAULT_DIR" "$WINNOW_LEAN_DIR" "$PWD" "$PWD/el1_mailvault" "$PWD/build/mailvault_silicon_objs" <<'PY'
import os, sys, subprocess, concurrent.futures

lean_silicon, mv_dir, winnow_dir, repo_root, root, out_dir = sys.argv[1:7]
ir_dir = os.path.join(root, ".lake/build/ir")
src_map = {
    "Secp": os.path.join(winnow_dir, "Lean"),
    "Winnow": os.path.join(winnow_dir, "Lean"),
    "Vault": os.path.join(mv_dir, "lean"),
    "LeanNative": os.path.join(mv_dir, "app/.lake/packages/leannative/framework/lean"),
    "App": os.path.join(mv_dir, "app"),
    "SiloEl1": repo_root,
}
skip = {"App/Perform", "App/Project", "App/Main", "LeanNative/Cli", "LeanNative/CmdCli", "LeanNative/Selftest"}
rels = []
for dp, _, fns in os.walk(ir_dir):
    for fn in fns:
        if fn.endswith(".c"):
            rel = os.path.relpath(os.path.join(dp, fn), ir_dir)[:-2]
            if rel in skip or rel.startswith("Journeys"):
                continue
            rels.append(rel)
rels.sort()

# Prune any stale sil_*.o not in current module set
expected = {"sil_" + rel.replace("/", "_") + ".o" for rel in rels}
for fn in os.listdir(out_dir):
    if fn.startswith("sil_") and fn.endswith(".o") and fn not in expected:
        os.remove(os.path.join(out_dir, fn))

def build_one(rel):
    top = rel.split("/")[0]
    src = os.path.join(src_map.get(top, root), rel + ".lean")
    setup = os.path.join(ir_dir, rel + ".setup.json")
    cfile = os.path.join(ir_dir, rel + ".c")
    out = os.path.join(out_dir, "sil_" + rel.replace("/", "_") + ".o")
    if os.path.exists(out) and os.path.getmtime(out) >= os.path.getmtime(cfile) and os.path.getmtime(out) >= os.path.getmtime(src):
        return rel, 0, ""
    cmd = ["lake", "env", lean_silicon, "--arch", "arm64", "--format", "elf64",
           "--visibility", "hidden", "--function-sections", "--no-main", "--quiet",
           "--setup", setup, "compile-file", src, out]
    r = subprocess.run(cmd, cwd=root, capture_output=True, text=True)
    return rel, r.returncode, (r.stdout + r.stderr).strip()

fails = []
with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.environ.get("LEAN_SILICON_JOBS", "8"))) as ex:
    for rel, rc, err in ex.map(build_one, rels):
        if rc != 0:
            fails.append((rel, err))
print(f"   MailVault Zero-C lean-silicon ARM64 ELF64: {len(rels)-len(fails)}/{len(rels)} modules (0 C files, 0 Clang IR)")
if fails:
    for rel, err in fails[:5]:
        sys.stderr.write(f"ERROR: lean-silicon failed on {rel}: {err}\n")
    sys.exit(1)
PY

ALL_OBJS=(
  build/mailvault_silicon_objs/mailvault_el1_entry.o
  build/mailvault_silicon_objs/mv_native_hal.o
  build/mailvault_silicon_objs/mv_init_rt.o
  build/mailvault_silicon_objs/mini_rt.o
  build/mailvault_silicon_objs/mini_alloc.o
  build/mailvault_silicon_objs/mini_free.o
  build/mailvault_silicon_objs/mini_array.o
  build/mailvault_silicon_objs/mini_hash.o
  build/mailvault_silicon_objs/mini_string.o
  build/mailvault_silicon_objs/mini_number.o
  build/mailvault_silicon_objs/mini_small.o
  build/mailvault_silicon_objs/mini_utf8.o
  build/mailvault_silicon_objs/mini_big.o
)
while IFS= read -r -d '' obj; do
  ALL_OBJS+=("$obj")
done < <(find build/mailvault_silicon_objs -maxdepth 1 -name 'sil_*.o' -print0 | sort -z)

echo "4. Linking ZERO-C build/mailvault_el1.elf (PIE ARM64, --gc-sections, ${#ALL_OBJS[@]} objs, 0 C files)..."
"$LD" -pie -nostdlib --gc-sections -z notext -z noexecstack \
  -T el1_mailvault/mailvault_el1.ld \
  -o build/mailvault_el1.elf \
  "${ALL_OBJS[@]}"

python3 - <<'PY'
import struct, sys

data = open("build/mailvault_el1.elf", "rb").read()
e_shoff, = struct.unpack_from("<Q", data, 40)
e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", data, 58)
secs = [struct.unpack_from("<IIQQQQIIQQ", data, e_shoff + i * e_shentsize) for i in range(e_shnum)]

undef = 0
undef_names = []
rela_cnt = 0
non_1027 = 0
max_end = 0
for s in secs:
    if s[2] & 2:
        max_end = max(max_end, s[3] + s[5])
    if s[1] in (2, 11):
        strtab = secs[s[6]][4]
        for o in range(s[4], s[4] + s[5], s[9]):
            st_name, st_info, _, st_shndx, _, _ = struct.unpack_from("<IBBHQQ", data, o)
            if st_shndx == 0 and st_name != 0:
                end = data.index(b"\x00", strtab + st_name)
                nm = data[strtab + st_name:end].decode("utf-8", "replace")
                if nm != "_GLOBAL_OFFSET_TABLE_":
                    undef += 1
                    undef_names.append(nm)
    if s[1] == 4:
        for o in range(s[4], s[4] + s[5], s[9]):
            _, r_info, _ = struct.unpack_from("<QQq", data, o)
            rela_cnt += 1
            if (r_info & 0xFFFFFFFF) != 1027:
                non_1027 += 1

print(f"ZERO-C MAILVAULT EL1 ELF check: UNDEF={undef} rela_count={rela_cnt} non_1027={non_1027} max_end=0x{max_end:x} ({max_end//1024} KiB)")
if undef:
    print("UNDEF symbols:", undef_names[:40])
if undef != 0 or non_1027 != 0 or max_end >= 0x01400000:
    sys.exit("MAILVAULT EL1 ELF audit failed!")
PY

echo "5. Extracting build/mailvault_el1.bin & packing SILOEL1F + SILO_MANIFEST into build/mailvault_el1.img..."
"$LD" -pie -nostdlib --no-dynamic-linker --gc-sections --oformat binary \
  -T el1_mailvault/mailvault_el1.ld \
  -o build/mailvault_el1.bin \
  "${ALL_OBJS[@]}"

python3 tools/pack_silo_el1.py \
  --bin build/mailvault_el1.bin \
  --out build/mailvault_el1.img \
  --app-id nu.wuli.mailvault \
  --uses "key.*,keychain.*,http.*,random.bytes,clock.*,timezone" \
  --tag MVAULT01 \
  --max-bytes 12582912
