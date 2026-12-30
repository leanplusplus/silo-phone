#!/usr/bin/env bash
# Standalone lean build for Banana Pi BPI-R4 (MediaTek MT7988A + MT7996 Wi-Fi 7).
# Compiles ONLY SiloBpiR4 + SiloNet + Secp/SecpCt + minimal shared EL2 (zero Pixel
# Camera/Audio/Modem/Beeper/SipPhone/Btc/Vault/Ext4/Ufs/CapBroker/embedded EL1 blobs).
# Emits:
#   build/silo-bpi-r4.elf   (ARM64 PIE ELF64)
#   build/silo-bpi-r4.Image (standard 64-byte ARM64 U-Boot booti Image)
#   build/silo-bpi-r4.itb   (U-Boot external-data FIT image for TFTP/SD/eMMC boot)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

USE_ARMV80=0
for arg in "$@"; do
  case "$arg" in
    --armv80)
      USE_ARMV80=1
      ;;
    *)
      echo "Usage: $0 [--armv80]" >&2
      exit 1
      ;;
  esac
done

LLVM_TC="${LLVM_TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0}"
if [ -z "${STACK_TC:-}" ]; then
  if [ -d "$HOME/.elan/toolchains/leanplusplus--lean4---v4.38.0-lnpp.3" ]; then
    STACK_TC="$HOME/.elan/toolchains/leanplusplus--lean4---v4.38.0-lnpp.3"
  else
    STACK_TC="$HOME/.elan/toolchains/lean4-stack-v4"
  fi
fi
CC="$LLVM_TC/bin/clang"
RATTLE_BINCHECK_DIR="${RATTLE_BINCHECK_DIR:-$(cd "$ROOT_DIR/.." && pwd)/lean-bincheck-rattle-x86/.lake/build/bin}"
if [ -z "${BINCHECK:-}" ]; then
  if [ -x "$STACK_TC/bin/lean-bincheck" ]; then
    BINCHECK="$STACK_TC/bin/lean-bincheck"
  elif [ -x "$RATTLE_BINCHECK_DIR/lean-bincheck" ]; then
    BINCHECK="$RATTLE_BINCHECK_DIR/lean-bincheck"
  else
    BINCHECK="$STACK_TC/bin/lean-bincheck"
  fi
fi
LD="build/ld.lld"
OBJ_DIR="build/bpi-r4"
mkdir -p "$OBJ_DIR"
ln -sf "$LLVM_TC/bin/ld64.lld" "$LD"

LN_DIR="${LN_DIR:-$HOME/code/leannative-journey-v2}"
LN_UK_DIR="${LN_UK_DIR:-$LN_DIR/framework/native/unikernel}"
if [ -z "${UNIML_DIR:-}" ]; then
  UNIML_CAND="$HOME/.gemini/antigravity/scratch/port-4pr-stack/uniml"
  if [ -x "$UNIML_CAND/.lake/build/bin/mini-print" ]; then
    UNIML_DIR="$UNIML_CAND"
  else
    UNIML_DIR="$(cd "$ROOT_DIR/.." && pwd)/port-4pr-stack/uniml"
  fi
fi
MINI_PRINT="${MINI_PRINT:-$UNIML_DIR/.lake/build/bin/mini-print}"

# Auto-detect lean-silicon v0.2.2 unless --armv80 (Cortex-A73 zero-LSE) is requested
if [ "$USE_ARMV80" = "1" ]; then
  unset LEAN_SILICON
  export SKIP_BINCHECK=1
elif [ -z "${LEAN_SILICON:-}" ]; then
  CAND="$HOME/.gemini/antigravity/scratch/silicon-v0.2.2/darwin/lean-silicon-v0.2.2-darwin-arm64/bin/lean-silicon"
  if [ -x "$CAND" ]; then
    export LEAN_SILICON="$CAND"
  fi
fi

echo "1. Building Secp + SecpCt + SiloNet + SiloBpiR4 + minimal SiloEl2 BPI-R4 modules via Lake..."
lake build \
  Secp SecpCt SiloNet SiloBpiR4 \
  SiloEl2.Hal:c SiloEl2.Fdt:c SiloEl2.Console:c SiloEl2.Gicv3:c \
  SiloEl2.Power:c SiloEl2.DsiPanel:c SiloEl2.Oled:c SiloEl2.Usb:c \
  SiloEl2.MtkEth:c SiloEl2.MtkPpe:c SiloEl2.Router:c SiloEl2.MeshTransit:c \
  SiloEl2.MtkPcie:c SiloEl2.Mt7996:c SiloEl2.Mt7996Mcu:c \
  SiloEl2.Wpa3Sae:c SiloEl2.WifiAp:c \
  SiloEl2.MtkWdt:c SiloEl2.MtkMsdc:c SiloEl2.UbootEnv:c \
  SiloEl2.OtaLifecycle:c SiloEl2.BpiRemote:c

BPI_COMMON_CFLAGS=(
  --target=aarch64-unknown-none-elf
  -ffreestanding -nostdinc
  -isystem "$LLVM_TC/include/clang"
  -ffp-contract=off -std=c99
  -fpie -fvisibility=hidden -fno-stack-protector
  -mstrict-align -mgeneral-regs-only -fdata-sections -ffunction-sections
  -fno-vectorize -fno-slp-vectorize
  -I "$LN_UK_DIR/include" -I "$LN_UK_DIR"
)

# Compile pixel_boot.S with ZERO -DSILO_EMBED_*_IMG flags (no Pixel EL1 guest blobs!)
"$CC" -c "${BPI_COMMON_CFLAGS[@]}" -Oz -o "$OBJ_DIR/pixel_boot.o" pixel_boot.S
OBJS=("$OBJ_DIR/pixel_boot.o")
EXTRA_LINK_FLAGS=()

if [ -n "${LEAN_SILICON:-}" ]; then
  echo "2. Compiling lean-silicon native EL2 runtime + SiloBpiR4 Lean..."
  lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
    --no-main --no-init --no-boxed --quiet compile-file el2/El2NativeHal.lean "$OBJ_DIR/el2_native_hal.o"
  lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
    --no-main --no-init --no-boxed --quiet compile-file el2/El2InitRt.lean "$OBJ_DIR/el2_init_rt.o"
  MINI_RT_EXCLUDE="lean_byte_array_copy_slice,lean_byte_array_push,lean_copy_sarray_nonlinear,lean_dec_ref_cold,lean_initialize_runtime_module,lean_internal_panic_out_of_memory,lean_internal_panic_overflow,lean_internal_panic_unreachable,lean_mk_string_unchecked,lean_sarray_eq_cold,lean_string_append,lean_string_eq_cold,lean_string_mk,lean_string_to_utf8"
  "$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
    emit-mini-rt --small-nat --exclude "$MINI_RT_EXCLUDE" "$OBJ_DIR/mini_rt.o"
  if [ ! -x "$MINI_PRINT" ]; then
    echo "build_bpi_r4.sh: missing mini-print binary at $MINI_PRINT (set UNIML_DIR / MINI_PRINT)" >&2
    exit 1
  fi
  "$MINI_PRINT" --json alloc > "$OBJ_DIR/mini_alloc.json"
  "$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
    compile-mini "$OBJ_DIR/mini_alloc.json" "$OBJ_DIR/mini_alloc.o" \
    --rename rt_malloc=mini_rt_malloc --rename rt_free=mini_rt_free
  for part in free array hash; do
    "$MINI_PRINT" --json "$part" > "$OBJ_DIR/mini_${part}.json"
    "$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
      compile-mini "$OBJ_DIR/mini_${part}.json" "$OBJ_DIR/mini_${part}.o"
  done
  "$MINI_PRINT" --json string > "$OBJ_DIR/mini_string.json"
  "$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
    compile-mini "$OBJ_DIR/mini_string.json" "$OBJ_DIR/mini_string.o" \
    --rename lean_string_push=lean_string_push_cold \
    --rename lean_string_to_utf8=mini_string_to_utf8_borrowed
  lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --no-init --quiet \
    compile-file "$UNIML_DIR/Runtime/Utf8.lean" "$OBJ_DIR/mini_utf8.o"
  OBJS+=(
    "$OBJ_DIR/el2_native_hal.o"
    "$OBJ_DIR/el2_init_rt.o"
    "$OBJ_DIR/mini_rt.o"
    "$OBJ_DIR/mini_alloc.o"
    "$OBJ_DIR/mini_free.o"
    "$OBJ_DIR/mini_array.o"
    "$OBJ_DIR/mini_string.o"
    "$OBJ_DIR/mini_hash.o"
    "$OBJ_DIR/mini_utf8.o"
  )
  EXTRA_LINK_FLAGS+=("--defsym=initialize_silo_SiloEl2_Core=initialize_silo_SiloBpiR4_Core")
else
  echo "2. Compiling ARMv8.0-A (Cortex-A73 zero-LSE) EL2 runtime + SiloBpiR4 Lean IR..."
  "$CC" -c "${BPI_COMMON_CFLAGS[@]}" -DSILO_EL2_INIT_FN=initialize_silo_SiloBpiR4_Core \
    -O2 -Wall -Wextra -Werror -o "$OBJ_DIR/el2_hal.o" el2/el2_hal.c
  "$CC" -c "${BPI_COMMON_CFLAGS[@]}" -Oz -Wall -Wextra -Werror \
    -Dlean_string_to_utf8=ln_uk_lean_string_to_utf8_borrowed \
    -o "$OBJ_DIR/ln_unikernel_rt.o" "$LN_UK_DIR/ln_unikernel_rt.c"
  "$CC" -c "${BPI_COMMON_CFLAGS[@]}" -Oz -Wall -Wextra -Werror \
    -o "$OBJ_DIR/armv80_compat.o" el2/armv80_compat.c
  OBJS+=(
    "$OBJ_DIR/el2_hal.o"
    "$OBJ_DIR/ln_unikernel_rt.o"
    "$OBJ_DIR/armv80_compat.o"
  )
fi

MOD_CS=(
  ".lake/build/ir/Secp/Bytes.c"
  ".lake/build/ir/Secp/Sha256.c"
  ".lake/build/ir/SecpCt/Word.c"
  ".lake/build/ir/SecpCt/Field.c"
  ".lake/build/ir/SecpCt/Scalar.c"
  ".lake/build/ir/SecpCt/Point.c"
  ".lake/build/ir/SecpCt/SecretOps.c"
  ".lake/build/ir/SecpCt/SecretLadderSteps.c"
  ".lake/build/ir/SecpCt/SecretLadder.c"
  ".lake/build/ir/SecpCt/Sha256Words.c"
  ".lake/build/ir/SecpCt/SecretShaSteps.c"
  ".lake/build/ir/SecpCt/SecretSha.c"
  ".lake/build/ir/SecpCt/SecretNonce.c"
  ".lake/build/ir/SecpCt/Schnorr.c"
  ".lake/build/ir/SecpCt/Keys.c"
  ".lake/build/ir/SiloNet/Packet.c"
  ".lake/build/ir/SiloNet/Bip340Auth.c"
  ".lake/build/ir/SiloNet/Wpa3Sae.c"
  ".lake/build/ir/SiloNet/WifiIe.c"
  ".lake/build/ir/SiloNet.c"
  ".lake/build/ir/SiloEl2/Hal.c"
  ".lake/build/ir/SiloEl2/Fdt.c"
  ".lake/build/ir/SiloEl2/Console.c"
  ".lake/build/ir/SiloEl2/Gicv3.c"
  ".lake/build/ir/SiloEl2/Power.c"
  ".lake/build/ir/SiloEl2/DsiPanel.c"
  ".lake/build/ir/SiloEl2/Oled.c"
  ".lake/build/ir/SiloEl2/Usb.c"
  ".lake/build/ir/SiloEl2/MtkEth.c"
  ".lake/build/ir/SiloEl2/MtkPpe.c"
  ".lake/build/ir/SiloEl2/Router.c"
  ".lake/build/ir/SiloEl2/MeshTransit.c"
  ".lake/build/ir/SiloEl2/MtkPcie.c"
  ".lake/build/ir/SiloEl2/Mt7996.c"
  ".lake/build/ir/SiloEl2/Mt7996Mcu.c"
  ".lake/build/ir/SiloEl2/Wpa3Sae.c"
  ".lake/build/ir/SiloEl2/WifiAp.c"
  ".lake/build/ir/SiloEl2/MtkWdt.c"
  ".lake/build/ir/SiloEl2/MtkMsdc.c"
  ".lake/build/ir/SiloEl2/UbootEnv.c"
  ".lake/build/ir/SiloEl2/OtaLifecycle.c"
  ".lake/build/ir/SiloEl2/BpiRemote.c"
  ".lake/build/ir/SiloBpiR4/Core.c"
)

if [ -n "${LEAN_SILICON:-}" ]; then
  silicon_ok=0
  silicon_fallback=0
  mkdir -p "$OBJ_DIR/silicon-logs"
  printf '%s\n' "${MOD_CS[@]}" | xargs -P "${LEAN_SILICON_JOBS:-8}" -I {} bash -c '
    cfile="$1"
    obj_dir="$2"
    rel="${cfile#.lake/build/ir/}"
    rel="${rel%.c}"
    base="$(echo "$rel" | tr / _)"
    out="${obj_dir}/${base}.o"
    log="${obj_dir}/silicon-logs/${base}.log"
    if lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --quiet \
        --setup ".lake/build/ir/${rel}.setup.json" compile-file "${rel}.lean" "$out" >"$log" 2>&1; then
      echo "SILICON" > "${obj_dir}/silicon-logs/${base}.status"
    else
      echo "FALLBACK" > "${obj_dir}/silicon-logs/${base}.status"
    fi
  ' _ {} "$OBJ_DIR"
  for cfile in "${MOD_CS[@]}"; do
    rel="${cfile#.lake/build/ir/}"
    rel="${rel%.c}"
    base="$(echo "$rel" | tr / _)"
    status="$(cat "$OBJ_DIR/silicon-logs/${base}.status" 2>/dev/null || echo FALLBACK)"
    if [ "$status" = "SILICON" ]; then
      silicon_ok=$((silicon_ok + 1))
    else
      err="$(tail -n 3 "$OBJ_DIR/silicon-logs/${base}.log" 2>/dev/null | tr "\n" " ")"
      if [ "${LEAN_SILICON_STRICT:-0}" = "1" ]; then
        echo "build_bpi_r4.sh: LEAN_SILICON_STRICT=1 failed on ${rel}: ${err}" >&2
        exit 1
      fi
      echo "build_bpi_r4.sh: lean-silicon fallback to clang for ${rel}: ${err}" >&2
      manifest="${cfile}.secret.json"
      opt="-Oz"
      if [ -f "$manifest" ] && python3 -c "import json,sys; d=json.load(open(sys.argv[1])); sys.exit(0 if d.get('symbols') else 1)" "$manifest"; then
        opt="-O2"
      fi
      "$CC" -c "${BPI_COMMON_CFLAGS[@]}" -include el2/lnpp3_unikernel_compat.h "$opt" -DNDEBUG -w -o "$OBJ_DIR/${base}.o" "$cfile"
      silicon_fallback=$((silicon_fallback + 1))
    fi
    OBJS+=("$OBJ_DIR/${base}.o")
  done
  echo "   lean-silicon ARM64 ELF64: ${silicon_ok}/${#MOD_CS[@]} modules (clang fallback: ${silicon_fallback})"
else
  export CC LLVM_TC LN_UK_DIR OBJ_DIR
  printf '%s\n' "${MOD_CS[@]}" | xargs -P "${BPI_CLANG_JOBS:-8}" -I {} bash -c '
    set -euo pipefail
    cfile="$1"
    base="$(echo "$cfile" | sed "s|.lake/build/ir/||; s|/|_|g; s|\.c$||")"
    manifest="${cfile}.secret.json"
    opt="-Oz"
    if [ -f "$manifest" ] && python3 -c "import json,sys; d=json.load(open(sys.argv[1])); sys.exit(0 if d.get(\"symbols\") else 1)" "$manifest"; then
      opt="-O2"
    fi
    "$CC" -c --target=aarch64-unknown-none-elf \
      -ffreestanding -nostdinc -isystem "$LLVM_TC/include/clang" \
      -ffp-contract=off -std=c99 -fpie -fvisibility=hidden -fno-stack-protector \
      -mstrict-align -mgeneral-regs-only -fdata-sections -ffunction-sections \
      -fno-vectorize -fno-slp-vectorize \
      -I "$LN_UK_DIR/include" -I "$LN_UK_DIR" \
      -include el2/lnpp3_unikernel_compat.h "$opt" -DNDEBUG -w \
      -o "$OBJ_DIR/${base}.o" "$cfile"
  ' _ {}
  for cfile in "${MOD_CS[@]}"; do
    base="$(echo "$cfile" | sed 's|.lake/build/ir/||; s|/|_|g; s|\.c$||')"
    OBJS+=("$OBJ_DIR/${base}.o")
  done
  echo "   clang ARMv8.0-A ELF64: ${#MOD_CS[@]} modules compiled"
fi

SECRET_APART=()
while IFS= read -r sym; do SECRET_APART+=("--keep-unique=$sym"); done < <(python3 - "${MOD_CS[@]}" <<'PY'
import json, os, sys
for c in sys.argv[1:]:
    if os.path.exists(c + ".secret.json"):
        for sym in json.load(open(c + ".secret.json")).get("symbols", []):
            print(sym["symbol"])
PY
)

BPI_LINK=(-pie -nostdlib --no-dynamic-linker --gc-sections --icf=all ${EXTRA_LINK_FLAGS[@]+"${EXTRA_LINK_FLAGS[@]}"} "${SECRET_APART[@]}" -T pixel.ld)
"$LD" "${BPI_LINK[@]}" -o build/silo-bpi-r4.elf "${OBJS[@]}" 2> "$OBJ_DIR/link.log" || { cat "$OBJ_DIR/link.log" >&2; exit 1; }
"$LD" "${BPI_LINK[@]}" --oformat binary -o build/silo-bpi-r4.Image "${OBJS[@]}" 2>> "$OBJ_DIR/link.log" || { cat "$OBJ_DIR/link.log" >&2; exit 1; }
grep -v "could not find symbol .* to keep unique$" "$OBJ_DIR/link.log" >&2 || true

echo "3. Auditing lean BPI-R4 ARM64 PIE ELF..."
python3 - "${MOD_CS[@]}" <<'PY'
import json, os, re, struct, sys

data = open("build/silo-bpi-r4.elf", "rb").read()
e_shoff, = struct.unpack_from("<Q", data, 40)
e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", data, 58)
secs = [struct.unpack_from("<IIQQQQIIQQ", data, e_shoff + i * e_shentsize) for i in range(e_shnum)]
shstr = secs[e_shstrndx][4]
def sname(idx): return data[shstr + idx:data.index(b"\x00", shstr + idx)].decode()

undef = 0
defined_syms = set()
for s in secs:
    if s[1] == 2:
        strtab = secs[s[6]][4]
        for o in range(s[4], s[4] + s[5], s[9]):
            st_name, _, _, st_shndx, _, _ = struct.unpack_from("<IBBHQQ", data, o)
            if st_shndx == 0 and st_name != 0:
                undef += 1
            elif st_shndx != 0 and st_name != 0:
                n = data[strtab + st_name:data.index(b"\x00", strtab + st_name)].decode("utf-8", "replace")
                defined_syms.add(n)

rela_cnt = non_1027 = 0
for s in secs:
    if s[1] == 4:
        for o in range(s[4], s[4] + s[5], 24):
            _, r_info, _ = struct.unpack_from("<QQq", data, o)
            rela_cnt += 1
            if (r_info & 0xffffffff) != 1027:
                non_1027 += 1

img = open("build/silo-bpi-r4.Image", "rb").read()
armd = img[0x38:0x3C] == b"ARMd"
print(f"   ELF/Image : ARMd={armd} UNDEF={undef} rela={rela_cnt} non_1027={non_1027} size={len(img):,} B ({len(img)/1024/1024:.2f} MiB)")
for s in secs:
    if s[2] & 2:
        n = sname(s[0])
        kind = "NOBITS" if s[1] == 8 else "PROGBITS"
        print(f"     {n:12s} {s[5]:8d} B [{kind}]")
if not armd or undef != 0 or non_1027 != 0:
    sys.exit("BPI-R4 ELF audit failed!")

wifiap_c = open(".lake/build/ir/SiloEl2/WifiAp.c").read()
bad_apply = re.findall(r"lean_apply_1[3-9]\b", wifiap_c)
if bad_apply:
    sys.exit(f"WifiAp.c contains unsupported high-arity apply: {sorted(set(bad_apply))}")

forbidden_prefixes = (
    "l_SiloEl2_Camera", "l_SiloEl2_Audio", "l_SiloEl2_Aoc", "l_SiloEl2_Bluetooth",
    "l_SiloEl2_Modem", "l_SiloEl2_SipPhone", "l_SiloEl2_Beeper", "l_SiloEl2_VoiceCall",
    "l_SiloEl2_Btc_", "l_SiloEl2_Vault_", "l_SiloEl2_Ext4_", "l_SiloEl2_Ufs_",
    "l_SiloEl2_TrustyTipc", "l_SiloEl2_SecElem", "l_SiloEl2_KeyBackend",
    "l_SiloEl2_CapBroker", "l_SiloEl2_ServiceManager", "l_SiloEl2_Scheduler",
)
leaked = sorted(sym for sym in defined_syms if sym.startswith(forbidden_prefixes))
if leaked:
    sys.exit(f"Pixel-only symbols leaked into BPI-R4 ELF: {leaked[:10]}")

manifest_syms = []
for c in sys.argv[1:]:
    mp = c + ".secret.json"
    if os.path.exists(mp):
        manifest_syms.extend(json.load(open(mp)).get("symbols", []))
kept = [sym for sym in manifest_syms if sym["symbol"] in defined_syms]
json.dump({"isa": "arm64", "symbols": kept}, open("build/silo-bpi-r4.secret.json", "w"), indent=2)
print(f"   SecretSym : {len(kept)}/{len(manifest_syms)} kept in BPI-R4 ARM64 ELF")
PY

if [ "${SKIP_BINCHECK:-0}" != "1" ]; then
  echo "4. Running lean-bincheck ARM64 audit --strict..."
  "$BINCHECK" audit --isa arm64 --manifest build/silo-bpi-r4.secret.json --binary build/silo-bpi-r4.elf --strict
else
  echo "4. Skipping lean-bincheck (--armv80 Clang Cortex-A73 build)."
fi

python3 tools/bpi_r4_pack.py build/silo-bpi-r4.Image build/silo-bpi-r4.itb
ITB_SZ=$(stat -f%z build/silo-bpi-r4.itb)
if [ "$ITB_SZ" -ge 8388608 ]; then
  echo "ERROR: build/silo-bpi-r4.itb (${ITB_SZ} B) exceeds 8 MiB U-Boot slot window!" >&2
  exit 1
fi
echo "=== BPI-R4 LEAN BUILD READY ==="
ls -lh build/silo-bpi-r4.elf build/silo-bpi-r4.Image build/silo-bpi-r4.itb
