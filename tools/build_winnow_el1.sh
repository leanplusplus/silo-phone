#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

LLVM_TC="${LLVM_TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0}"

# The newest Winnow whose app still builds with plain Lean v4.35.0 (the next commit, 9444982, needs a forked
# compiler), and the LeanNative its LeanApp/lake-manifest.json names.
WINNOW_LEAN_REV=01cf0d369ab2f0c4f8e87f2bd280de15eecb4fdf
LEANNATIVE_REV=462917a37deb476c3240cfda9922d0a84a453673
WINNOW_SRC="$PWD/build/winnow-src/winnow-lean"
LEANNATIVE_SRC="$PWD/build/winnow-src/leannative"

# Winnow uses Lean v4.35.0; auto-resolve v435/lean-silicon even if LEAN_SILICON points to v4.29 binary
if [ -n "${LEAN_SILICON_V435:-}" ] && [ -x "$LEAN_SILICON_V435" ]; then
  LEAN_SILICON="$LEAN_SILICON_V435"
else
  V435_CAND=""
  for cand in \
    "${LEAN_SILICON:+$(dirname "$LEAN_SILICON")/v435/lean-silicon}" \
    "$(cd "$PWD/.." && pwd)/lean-silicon/build/v435/lean-silicon" \
    "$HOME/.gemini/antigravity/scratch/lean-silicon/build/v435/lean-silicon"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      V435_CAND="$cand"
      break
    fi
  done
  if [ -n "$V435_CAND" ]; then
    LEAN_SILICON="$V435_CAND"
  fi
fi

if [ -z "${UNIML_DIR:-}" ]; then
  for cand in \
    "$(cd "$PWD/.." && pwd)/port-4pr-stack/uniml" \
    "$HOME/.gemini/antigravity/scratch/port-4pr-stack/uniml"; do
    if [ -d "$cand" ]; then
      UNIML_DIR="$cand"
      break
    fi
  done
fi
MINI_PRINT="${MINI_PRINT:-${UNIML_DIR:-}/".lake/build/bin/mini-print"}"

if [ ! -x "$LLVM_TC/bin/clang" ]; then
  echo "ERROR: Missing Lean 4 v4.35.0 clang at $LLVM_TC/bin/clang" >&2
  exit 1
fi
if [ -z "${LEAN_SILICON:-}" ] || [ ! -x "$LEAN_SILICON" ]; then
  echo "ERROR: Missing lean-silicon v4.35.0 at ${LEAN_SILICON:-<unset>}" >&2
  exit 1
fi
if [ ! -x "$MINI_PRINT" ]; then
  echo "ERROR: Missing mini-print at $MINI_PRINT" >&2
  exit 1
fi

# Puts commit $3 in $1, a repository of its own that this script alone writes. The commit comes from the local
# checkout $2 when that has it, which is only read, and otherwise from $4.
fetch_pinned() {
  local dest="$1" from="$2" rev="$3" url="$4"
  if [ "$(git -C "$dest" rev-parse --verify --quiet HEAD 2>/dev/null)" != "$rev" ] || [ ! -d "$dest/.git" ]; then
    git -C "$from" cat-file -e "$rev^{commit}" 2>/dev/null || from="$url"
    echo "   fetching ${rev:0:12} from $from"
    rm -rf "$dest"
    git init --quiet "$dest"
    git -C "$dest" fetch --quiet --depth 1 --no-tags "$from" "$rev"
    git -C "$dest" checkout --quiet --detach "$rev"
  fi
  if [ -n "$(git -C "$dest" status --porcelain)" ]; then
    echo "ERROR: $dest differs from the pinned commit; delete it to fetch it again" >&2
    exit 1
  fi
}
echo "0. Pinned sources: winnow-lean ${WINNOW_LEAN_REV:0:12}, leannative ${LEANNATIVE_REV:0:12}..."
fetch_pinned "$WINNOW_SRC" "${WINNOW_LEAN_DIR:-$PWD/../winnow-lean}" "$WINNOW_LEAN_REV" \
  "${WINNOW_LEAN_URL:-https://github.com/winnowwallet/winnow-lean.git}"
fetch_pinned "$LEANNATIVE_SRC" "${LEANNATIVE_DIR:-$PWD/../leannative}" "$LEANNATIVE_REV" \
  "${LEANNATIVE_URL:-https://github.com/LeanNative/leannative.git}"

CC="$LLVM_TC/bin/clang"
mkdir -p build build/winnow_silicon_objs
ln -sf "$LLVM_TC/bin/ld64.lld" build/ld.lld
LD="$PWD/build/ld.lld"

echo "1. Building WinnowHost + WinnowEl1 + SiloEl1 via Lake (leanprover/lean4:v4.35.0, ZERO C)..."
(cd el1_winnow && lake build WinnowHost)

echo "2. Compiling ZERO-C EL1 runtime (el1_entry.S + WinnowNativeHal + WinnowInitRt + MiniRt + Mini + Big + Utf8)..."
"$CC" -c --target=aarch64-unknown-none-elf -ffreestanding -nostdinc \
  -fpie -mstrict-align -Oz -o build/winnow_silicon_objs/el1_entry.o el1_winnow/el1_entry.S

(cd el1_winnow && lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
  --no-main --no-init --no-boxed --quiet compile-file WinnowNativeHal.lean ../build/winnow_silicon_objs/winnow_native_hal.o)
(cd el1_winnow && lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
  --no-main --no-init --no-boxed --quiet compile-file WinnowInitRt.lean ../build/winnow_silicon_objs/winnow_init_rt.o)

MINI_RT_EXCLUDE="lean_byte_array_copy_slice,lean_byte_array_push,lean_copy_sarray_nonlinear,lean_dec_ref_cold,lean_initialize_runtime_module,lean_internal_panic_out_of_memory,lean_internal_panic_overflow,lean_internal_panic_unreachable,lean_mk_string_unchecked,lean_sarray_eq_cold,lean_string_append,lean_string_eq_cold,lean_string_mk,lean_string_to_utf8"
"$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
  emit-mini-rt --exclude "$MINI_RT_EXCLUDE" build/winnow_silicon_objs/mini_rt.o

"$MINI_PRINT" --json alloc > build/winnow_silicon_objs/mini_alloc.json
"$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
  compile-mini build/winnow_silicon_objs/mini_alloc.json build/winnow_silicon_objs/mini_alloc.o \
  --rename rt_malloc=mini_rt_malloc --rename rt_free=mini_rt_free

for part in free array hash string secret number small; do
  "$MINI_PRINT" --json "$part" > "build/winnow_silicon_objs/mini_${part}.json"
  "$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
    compile-mini "build/winnow_silicon_objs/mini_${part}.json" "build/winnow_silicon_objs/mini_${part}.o"
done

(cd el1_winnow && lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
  --no-main --no-init --quiet compile-file "$UNIML_DIR/Runtime/Utf8.lean" ../build/winnow_silicon_objs/mini_utf8.o)
(cd el1_winnow && lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
  --no-main --no-init --quiet compile-file "$UNIML_DIR/Runtime/Big.lean" ../build/winnow_silicon_objs/mini_big.o)

echo "2b. Compiling ALL WinnowEl1 + WinnowHost + SiloEl1 Lean modules natively with lean-silicon (0 C files!)..."
python3 - "$LEAN_SILICON" "$WINNOW_SRC" "$LEANNATIVE_SRC" "$PWD" "$PWD/el1_winnow" "$PWD/build/winnow_silicon_objs" <<'PY'
import os, sys, subprocess, concurrent.futures

lean_silicon, winnow_dir, leannative_dir, repo_root, root, out_dir = sys.argv[1:7]
ir_dir = os.path.join(root, ".lake/build/ir")
lib_dir = os.path.join(root, ".lake/build/lib/lean")
src_map = {
    "Secp": os.path.join(winnow_dir, "Lean"),
    "SecpCt": os.path.join(winnow_dir, "Lean"),
    "WinnowCore": os.path.join(winnow_dir, "Lean"),
    "Winnow": os.path.join(winnow_dir, "Lean"),
    "LeanNative": os.path.join(leannative_dir, "framework/lean"),
    "WinnowApp": os.path.join(winnow_dir, "LeanApp"),
    "SiloEl1": repo_root,
}
skip = {"WinnowApp/Main", "WinnowApp/Real"}
rels = []
for dp, _, fns in os.walk(ir_dir):
    for fn in fns:
        if fn.endswith(".setup.json"):
            rel = os.path.relpath(os.path.join(dp, fn), ir_dir)[:-11]
            if rel in skip or rel.startswith("WinnowApp/Real/"):
                continue
            rels.append(rel)
rels.sort()

# Remove stale sil_*.o files from previous builds
expected_outs = {"sil_" + rel.replace("/", "_") + ".o" for rel in rels}
for fn in os.listdir(out_dir):
    if fn.startswith("sil_") and fn.endswith(".o") and fn not in expected_outs:
        os.remove(os.path.join(out_dir, fn))

def build_one(rel):
    top = rel.split("/")[0]
    src = os.path.join(src_map.get(top, root), rel + ".lean")
    setup = os.path.join(ir_dir, rel + ".setup.json")
    olean = os.path.join(lib_dir, rel + ".olean")
    out = os.path.join(out_dir, "sil_" + rel.replace("/", "_") + ".o")
    if (os.path.exists(out) and os.path.exists(olean)
        and os.path.getmtime(out) >= os.path.getmtime(olean)
        and os.path.getmtime(out) >= os.path.getmtime(setup)
        and os.path.getmtime(out) >= os.path.getmtime(src)):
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
print(f"   Winnow ZERO-C lean-silicon ARM64 ELF64: {len(rels)-len(fails)}/{len(rels)} modules (0 C files, 0 Clang IR)")
if fails:
    for rel, err in fails[:5]:
        sys.stderr.write(f"ERROR: lean-silicon failed on {rel}: {err}\n")
    sys.exit(1)
PY

RT_OBJS=(
  build/winnow_silicon_objs/el1_entry.o
  build/winnow_silicon_objs/winnow_native_hal.o
  build/winnow_silicon_objs/winnow_init_rt.o
  build/winnow_silicon_objs/mini_rt.o
  build/winnow_silicon_objs/mini_alloc.o
  build/winnow_silicon_objs/mini_free.o
  build/winnow_silicon_objs/mini_array.o
  build/winnow_silicon_objs/mini_hash.o
  build/winnow_silicon_objs/mini_string.o
  build/winnow_silicon_objs/mini_secret.o
  build/winnow_silicon_objs/mini_number.o
  build/winnow_silicon_objs/mini_small.o
  build/winnow_silicon_objs/mini_utf8.o
  build/winnow_silicon_objs/mini_big.o
)

LEAN_OBJS=()
while IFS= read -r -d '' obj; do
  LEAN_OBJS+=("$obj")
done < <(find build/winnow_silicon_objs -maxdepth 1 -name 'sil_*.o' -print0 | sort -z)

echo "3. Linking ZERO-C build/winnow_el1.elf (PIE ARM64, --gc-sections, 0 C files, ${#LEAN_OBJS[@]} Lean objs)..."
"$LD" -pie -nostdlib --gc-sections -z notext -z noexecstack \
  -T el1_winnow/winnow_el1.ld \
  -o build/winnow_el1.elf \
  "${RT_OBJS[@]}" \
  "${LEAN_OBJS[@]}"

python3 - <<'PY'
import struct, sys

data = open("build/winnow_el1.elf", "rb").read()
e_shoff, = struct.unpack_from("<Q", data, 40)
e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", data, 58)
secs = [struct.unpack_from("<IIQQQQIIQQ", data, e_shoff + i * e_shentsize) for i in range(e_shnum)]

undef = 0
undef_names = []
rela_cnt = 0
non_1027 = 0
for s in secs:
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

print(f"WINNOW ZERO-C EL1 ELF check: UNDEF={undef} rela_count={rela_cnt} non_1027={non_1027}")
if undef:
    print("UNDEF symbols:", undef_names[:40])
if undef != 0 or non_1027 != 0:
    sys.exit("WINNOW EL1 ELF audit failed!")
PY

echo "4. Extracting build/winnow_el1.bin & packing SILOEL1F + SILO_MANIFEST into build/winnow_el1.img..."
"$LD" -pie -nostdlib --no-dynamic-linker --gc-sections --oformat binary \
  -T el1_winnow/winnow_el1.ld \
  -o build/winnow_el1.bin \
  "${RT_OBJS[@]}" \
  "${LEAN_OBJS[@]}"

python3 tools/pack_silo_el1.py \
  --bin build/winnow_el1.bin \
  --out build/winnow_el1.img \
  --app-id com.btcswift.app \
  --uses "bitcoin.*,keychain.*,http.*,clock.now,timezone,fb.flip" \
  --tag WINNOW01 \
  --max-bytes 12582912
