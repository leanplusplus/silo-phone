#!/usr/bin/env bash
# Standalone Zero-C ARMv8.0-A (Cortex-A73, zero LSE) EL2 build for Banana Pi BPI-R4
# (MediaTek MT7988A + MT7996 Wi-Fi 7) via `lean-silicon --march armv8.0-a`.
# Compiles ONLY SiloBpiR4 + SiloNet + Secp/SecpCt + minimal shared EL2 (0 C files,
# 0 Clang fallback, 0 LSE opcodes, 0 Pixel guest blobs).
# Emits:
#   build/silo-bpi-r4.elf   (ARM64 PIE ELF64)
#   build/silo-bpi-r4.Image (standard 64-byte ARM64 U-Boot booti Image)
#   build/silo-bpi-r4.itb   (U-Boot external-data FIT image for TFTP/SD/eMMC boot)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

for arg in "$@"; do
  case "$arg" in
    --armv80)
      # Backwards-compatible flag: Zero-C `--march armv8.0-a` is now the unconditional default.
      ;;
    *)
      echo "Usage: $0 [--armv80]" >&2
      exit 1
      ;;
  esac
done

LLVM_TC="${LLVM_TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0}"
if [ -z "${STACK_TC:-}" ]; then
  for tc_cand in \
    "$HOME/.elan/toolchains/leanplusplus--lean4---v4.38.0-lnpp.4" \
    "$HOME/.elan/toolchains/leanplusplus--lean4---v4.38.0-lnpp.3" \
    "$HOME/.elan/toolchains/lean4-stack-v4"; do
    if [ -d "$tc_cand" ]; then
      STACK_TC="$tc_cand"
      break
    fi
  done
  STACK_TC="${STACK_TC:-$LLVM_TC}"
fi

if [ -x "$LLVM_TC/bin/clang" ]; then
  CC="$LLVM_TC/bin/clang"
elif [ -x "$STACK_TC/bin/clang" ]; then
  CC="$STACK_TC/bin/clang"
else
  CC="$(command -v clang)"
fi

OBJ_DIR="build/bpi-r4"
LD="build/ld.lld"
mkdir -p "$OBJ_DIR"
if [ -x "$LLVM_TC/bin/ld.lld" ]; then
  ln -sf "$LLVM_TC/bin/ld.lld" "$LD"
elif [ -x "$LLVM_TC/bin/ld64.lld" ]; then
  ln -sf "$LLVM_TC/bin/ld64.lld" "$LD"
elif [ -x "$STACK_TC/bin/ld.lld" ]; then
  ln -sf "$STACK_TC/bin/ld.lld" "$LD"
elif [ -x "$STACK_TC/bin/ld64.lld" ]; then
  ln -sf "$STACK_TC/bin/ld64.lld" "$LD"
else
  ln -sf "$(command -v ld.lld)" "$LD"
fi

if [ -z "${OBJDUMP:-}" ]; then
  if [ -x "$LLVM_TC/bin/llvm-objdump" ]; then
    OBJDUMP="$LLVM_TC/bin/llvm-objdump"
  elif [ -x "$STACK_TC/bin/llvm-objdump" ]; then
    OBJDUMP="$STACK_TC/bin/llvm-objdump"
  elif command -v llvm-objdump >/dev/null 2>&1; then
    OBJDUMP="$(command -v llvm-objdump)"
  elif command -v xcrun >/dev/null 2>&1 && xcrun -f llvm-objdump >/dev/null 2>&1; then
    OBJDUMP="$(xcrun -f llvm-objdump)"
  else
    echo "build_bpi_r4.sh: missing llvm-objdump (set OBJDUMP)" >&2
    exit 1
  fi
fi

RATTLE_BINCHECK_DIR="${RATTLE_BINCHECK_DIR:-$(cd "$ROOT_DIR/.." && pwd)/lean-bincheck-rattle-x86/.lake/build/bin}"
if [ -z "${BINCHECK:-}" ]; then
  for bc_cand in \
    "$STACK_TC/bin/lean-bincheck" \
    "$HOME/.elan/toolchains/leanplusplus--lean4---v4.38.0-lnpp.3/bin/lean-bincheck" \
    "$RATTLE_BINCHECK_DIR/lean-bincheck" \
    "$(command -v lean-bincheck 2>/dev/null || true)"; do
    if [ -n "$bc_cand" ] && [ -x "$bc_cand" ]; then
      BINCHECK="$bc_cand"
      break
    fi
  done
fi

source "$SCRIPT_DIR/silicon_env.sh"

echo "1. Building Secp + SecpCt + SiloNet + SiloApps + SiloBpiR4 + minimal SiloEl2 BPI-R4 modules via Lake..."
lake build \
  Secp SecpCt SiloNet SiloApps SiloBpiR4 \
  SiloEl2.Hal:c SiloEl2.Fdt:c SiloEl2.Console:c SiloEl2.Gicv3:c \
  SiloEl2.Power:c SiloEl2.DsiPanel:c SiloEl2.Oled:c SiloEl2.Usb:c \
  SiloEl2.MtkEth:c SiloEl2.MtkPpe:c SiloEl2.Router:c SiloEl2.MeshTransit:c \
  SiloEl2.MtkPcie:c SiloEl2.Mt7996:c SiloEl2.Mt7996Mcu:c \
  SiloEl2.Wpa3Sae:c SiloEl2.WifiAp:c \
  SiloEl2.MtkWdt:c SiloEl2.MtkMsdc:c SiloEl2.UbootEnv:c \
  SiloEl2.OtaLifecycle:c SiloEl2.BpiRemote:c

# Assemble pixel_boot.S strictly for ARMv8.0-A with ZERO embedded Pixel EL1 guest blobs (0 C files!)
"$CC" -c --target=aarch64-unknown-none-elf -march=armv8-a \
  -ffreestanding -nostdinc -fpie -fvisibility=hidden -fno-stack-protector \
  -mstrict-align -mgeneral-regs-only -fdata-sections -ffunction-sections \
  -Oz -o "$OBJ_DIR/pixel_boot.o" pixel_boot.S
OBJS=("$OBJ_DIR/pixel_boot.o")

echo "2. Compiling Zero-C ARMv8.0-A EL2 runtime + SiloBpiR4 Lean via lean-silicon --march armv8.0-a..."
lake env "$LEAN_SILICON" --arch arm64 --march armv8.0-a --format elf64 --visibility hidden --function-sections \
  --no-main --no-init --no-boxed --quiet compile-file el2/El2NativeHal.lean "$OBJ_DIR/el2_native_hal.o"
lake env "$LEAN_SILICON" --arch arm64 --march armv8.0-a --format elf64 --visibility hidden --function-sections \
  --no-main --no-init --no-boxed --quiet compile-file el2/El2InitRt.lean "$OBJ_DIR/el2_init_rt.o"
"$LEAN_SILICON" --target aarch64-unknown-none-elf --march armv8.0-a --visibility hidden --function-sections --quiet \
  emit-mini-rt --small-nat --exclude "$MINI_RT_EXCLUDE" "$OBJ_DIR/mini_rt.o"
"$MINI_PRINT" --json alloc > "$OBJ_DIR/mini_alloc.json"
"$LEAN_SILICON" --target aarch64-unknown-none-elf --march armv8.0-a --visibility hidden --function-sections --quiet \
  compile-mini "$OBJ_DIR/mini_alloc.json" "$OBJ_DIR/mini_alloc.o" \
  --rename rt_malloc=mini_rt_malloc --rename rt_free=mini_rt_free
for part in free array hash; do
  "$MINI_PRINT" --json "$part" > "$OBJ_DIR/mini_${part}.json"
  "$LEAN_SILICON" --target aarch64-unknown-none-elf --march armv8.0-a --visibility hidden --function-sections --quiet \
    compile-mini "$OBJ_DIR/mini_${part}.json" "$OBJ_DIR/mini_${part}.o"
done
"$MINI_PRINT" --json string > "$OBJ_DIR/mini_string.json"
"$LEAN_SILICON" --target aarch64-unknown-none-elf --march armv8.0-a --visibility hidden --function-sections --quiet \
  compile-mini "$OBJ_DIR/mini_string.json" "$OBJ_DIR/mini_string.o" \
  --rename lean_string_push=lean_string_push_cold \
  --rename lean_string_to_utf8=mini_string_to_utf8_borrowed
lake env "$LEAN_SILICON" --arch arm64 --march armv8.0-a --format elf64 --visibility hidden --function-sections \
  --no-main --no-init --quiet compile-file "$UNIML_DIR/Runtime/Utf8.lean" "$OBJ_DIR/mini_utf8.o"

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
  ".lake/build/ir/SiloNet/Sha256Slice.c"
  ".lake/build/ir/SiloNet/Wpa3Sae.c"
  ".lake/build/ir/SiloNet/WifiIe.c"
  ".lake/build/ir/SiloNet/Crossbar.c"
  ".lake/build/ir/SiloNet/CrossbarProofs.c"
  ".lake/build/ir/SiloNet/Goldilocks.c"
  ".lake/build/ir/SiloNet/WhirZkp.c"
  ".lake/build/ir/SiloNet/WhirZkpProofs.c"
  ".lake/build/ir/SiloNet/TripleRatchetZkp.c"
  ".lake/build/ir/SiloNet/ManifestV2.c"
  ".lake/build/ir/SiloNet/ManifestV2Proofs.c"
  ".lake/build/ir/SiloNet/Sdv2Auth.c"
  ".lake/build/ir/SiloNet.c"
  ".lake/build/ir/SiloApps/Manifests.c"
  ".lake/build/ir/SiloApps/DnsApp.c"
  ".lake/build/ir/SiloApps/UptimeApp.c"
  ".lake/build/ir/SiloApps/RatchetApp.c"
  ".lake/build/ir/SiloApps/Runtime.c"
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

mkdir -p "$OBJ_DIR/silicon-logs"
rm -f "$OBJ_DIR/silicon-logs"/*.status
printf '%s\n' "${MOD_CS[@]}" | xargs -P "${LEAN_SILICON_JOBS:-8}" -I {} bash -c '
  cfile="$1"
  obj_dir="$2"
  rel="${cfile#.lake/build/ir/}"
  rel="${rel%.c}"
  base="$(echo "$rel" | tr / _)"
  out="${obj_dir}/${base}.o"
  log="${obj_dir}/silicon-logs/${base}.log"
  if lake env "$LEAN_SILICON" --arch arm64 --march armv8.0-a --format elf64 --visibility hidden --function-sections \
      --no-main --quiet --setup ".lake/build/ir/${rel}.setup.json" compile-file "${rel}.lean" "$out" >"$log" 2>&1; then
    echo ok > "${obj_dir}/silicon-logs/${base}.status"
  fi
' _ {} "$OBJ_DIR"

silicon_failed=0
for cfile in "${MOD_CS[@]}"; do
  rel="${cfile#.lake/build/ir/}"
  rel="${rel%.c}"
  base="$(echo "$rel" | tr / _)"
  if [ ! -f "$OBJ_DIR/silicon-logs/${base}.status" ]; then
    echo "build_bpi_r4.sh: lean-silicon --march armv8.0-a failed on ${rel}: $(tail -n 3 "$OBJ_DIR/silicon-logs/${base}.log" 2>/dev/null | tr "\n" " ")" >&2
    silicon_failed=$((silicon_failed + 1))
  fi
  OBJS+=("$OBJ_DIR/${base}.o")
done
if [ "$silicon_failed" -ne 0 ]; then
  echo "build_bpi_r4.sh: ${silicon_failed}/${#MOD_CS[@]} modules failed (0 Clang fallbacks permitted)" >&2
  exit 1
fi
echo "   lean-silicon ARM64v8.0-A ELF64: ${#MOD_CS[@]}/${#MOD_CS[@]} modules (0 C files)"

SECRET_APART=()
while IFS= read -r sym; do SECRET_APART+=("--keep-unique=$sym"); done < <(python3 - "${MOD_CS[@]}" <<'PY'
import json, os, sys
for c in sys.argv[1:]:
    if os.path.exists(c + ".secret.json"):
        for sym in json.load(open(c + ".secret.json")).get("symbols", []):
            print(sym["symbol"])
PY
)

BPI_LINK=(-pie -nostdlib --no-dynamic-linker --gc-sections --icf=all
  "--defsym=initialize_silo_SiloEl2_Core=initialize_silo_SiloBpiR4_Core"
  "${SECRET_APART[@]}" -T pixel.ld)
"$LD" "${BPI_LINK[@]}" -o build/silo-bpi-r4.elf "${OBJS[@]}" 2> "$OBJ_DIR/link.log" || { cat "$OBJ_DIR/link.log" >&2; exit 1; }
"$LD" "${BPI_LINK[@]}" --oformat binary -o build/silo-bpi-r4.Image "${OBJS[@]}" 2>> "$OBJ_DIR/link.log" || { cat "$OBJ_DIR/link.log" >&2; exit 1; }
grep -v "could not find symbol .* to keep unique$" "$OBJ_DIR/link.log" >&2 || true

echo "3. Auditing Zero-C ARMv8.0-A BPI-R4 PIE ELF + zero-LSE / inline-Volatile disassembly..."
python3 - "$OBJDUMP" "${MOD_CS[@]}" <<'PY'
import json, os, re, struct, subprocess, sys

objdump_bin = sys.argv[1]
mod_cs = sys.argv[2:]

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

forbidden_prefixes = (
    "l_SiloEl2_Camera", "l_SiloEl2_Audio", "l_SiloEl2_Aoc", "l_SiloEl2_Bluetooth",
    "l_SiloEl2_Modem", "l_SiloEl2_SipPhone", "l_SiloEl2_Beeper", "l_SiloEl2_VoiceCall",
    "l_SiloEl2_Btc_", "l_SiloEl2_Vault_", "l_SiloEl2_Ext4_", "l_SiloEl2_Ufs_",
    "l_SiloEl2_TrustyTipc", "l_SiloEl2_SecElem", "l_SiloEl2_KeyBackend",
    "l_SiloEl2_CapBroker", "l_SiloEl2_ServiceManager", "l_SiloEl2_Scheduler",
    "lp_silo_SiloEl2_Camera", "lp_silo_SiloEl2_Audio", "lp_silo_SiloEl2_Aoc", "lp_silo_SiloEl2_Bluetooth",
    "lp_silo_SiloEl2_Modem", "lp_silo_SiloEl2_SipPhone", "lp_silo_SiloEl2_Beeper", "lp_silo_SiloEl2_VoiceCall",
    "lp_silo_SiloEl2_Btc_", "lp_silo_SiloEl2_Vault_", "lp_silo_SiloEl2_Ext4_", "lp_silo_SiloEl2_Ufs_",
    "lp_silo_SiloEl2_TrustyTipc", "lp_silo_SiloEl2_SecElem", "lp_silo_SiloEl2_KeyBackend",
    "lp_silo_SiloEl2_CapBroker", "lp_silo_SiloEl2_ServiceManager", "lp_silo_SiloEl2_Scheduler",
)
leaked = sorted(sym for sym in defined_syms if sym.startswith(forbidden_prefixes))
if leaked:
    sys.exit(f"Pixel-only symbols leaked into BPI-R4 ELF: {leaked[:10]}")

# Disassemble ELF and strictly forbid ANY ARMv8.1+ LSE atomic opcodes (Cortex-A73 is ARMv8.0-A!)
# and ANY cross-.o `bl el2_hal_rd*/wr*` calls (inlined via Init.System.Volatile!).
dis = subprocess.check_output([objdump_bin, "-d", "build/silo-bpi-r4.elf"], text=True)
lse_re = re.compile(
    r"^\s*[0-9a-f]+:\s+(?:[0-9a-f]{2}\s+){4}|^\s*[0-9a-f]+:\s+[0-9a-f]{8}\s+",
)
lse_mnem_re = re.compile(
    r"^(?:swp[a]?[l]?[bh]?|casp?[a]?[l]?[bh]?|"
    r"ld(?:add|clr|eor|set|smax|smin|umax|umin)[a]?[l]?[bh]?|"
    r"st(?:add|clr|eor|set|smax|smin|umax|umin)[l]?[bh]?)$"
)
lse_hits = []
hal_call_hits = []
for line in dis.splitlines():
    m = re.match(r"^\s*[0-9a-f]+:\s+(?:[0-9a-f]{8}|(?:[0-9a-f]{2}\s+){4})\s*([a-z][a-z0-9.]*)\b(.*)$", line)
    if not m:
        continue
    mnem, rest = m.group(1), m.group(2)
    if lse_mnem_re.match(mnem):
        lse_hits.append(line.strip())
    if mnem == "bl" and re.search(r"<el2_hal_(?:rd|wr)(?:8|16|32|64|dmb)\b", rest):
        hal_call_hits.append(line.strip())

print(f"   ARMv8.0-A : LSE_opcodes={len(lse_hits)} bl_el2_hal_mmio={len(hal_call_hits)}")
if lse_hits:
    sys.exit(f"FATAL: ARMv8.1+ LSE opcodes emitted in ARMv8.0-A BPI-R4 ELF: {lse_hits[:10]}")
if hal_call_hits:
    sys.exit(f"FATAL: Non-inlined el2_hal_rd*/wr* calls found in BPI-R4 ELF: {hal_call_hits[:10]}")

manifest_syms = []
for c in mod_cs:
    mp = c + ".secret.json"
    if os.path.exists(mp):
        manifest_syms.extend(json.load(open(mp)).get("symbols", []))
kept = [sym for sym in manifest_syms if sym["symbol"] in defined_syms]
json.dump({"isa": "arm64", "symbols": kept}, open("build/silo-bpi-r4.secret.json", "w"), indent=2)
print(f"   SecretSym : {len(kept)}/{len(manifest_syms)} kept in BPI-R4 ARM64 ELF")
PY

if [ "${SKIP_BINCHECK:-0}" != "1" ] && [ -n "${BINCHECK:-}" ] && [ -x "${BINCHECK:-}" ]; then
  echo "4. Running lean-bincheck ARM64 audit --strict..."
  "$BINCHECK" audit --isa arm64 --manifest build/silo-bpi-r4.secret.json --binary build/silo-bpi-r4.elf --strict
elif [ "${SKIP_BINCHECK:-0}" = "1" ]; then
  echo "4. Skipping lean-bincheck (SKIP_BINCHECK=1)."
else
  echo "build_bpi_r4.sh: missing lean-bincheck binary (set BINCHECK or SKIP_BINCHECK=1)" >&2
  exit 1
fi

python3 tools/bpi_r4_pack.py build/silo-bpi-r4.Image build/silo-bpi-r4.itb
ITB_SZ=$(wc -c < build/silo-bpi-r4.itb | tr -d ' ')
if [ "$ITB_SZ" -ge 8388608 ]; then
  echo "ERROR: build/silo-bpi-r4.itb (${ITB_SZ} B) exceeds 8 MiB U-Boot slot window!" >&2
  exit 1
fi
echo "=== BPI-R4 ZERO-C ARMV8.0-A BUILD READY ==="
ls -lh build/silo-bpi-r4.elf build/silo-bpi-r4.Image build/silo-bpi-r4.itb
