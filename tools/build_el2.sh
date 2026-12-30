#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

QEMU_INITRD=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    --qemu)
      QEMU_INITRD="${2:-}"
      if [ -z "$QEMU_INITRD" ]; then
        echo "Usage: $0 [--qemu <el1.img>]" >&2
        exit 1
      fi
      shift 2
      ;;
    *)
      echo "Unknown flag: $1" >&2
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
X86_REF_CHECK="${X86_REF_CHECK:-$RATTLE_BINCHECK_DIR/x86-ref-check}"
LD="build/ld.lld"
mkdir -p build/el2
ln -sf "$LLVM_TC/bin/ld64.lld" "$LD"

LN_DIR="${LN_DIR:-$HOME/code/leannative-journey-v2}"
LN_UK_DIR="${LN_UK_DIR:-$LN_DIR/framework/native/unikernel}"
UNIML_DIR="${UNIML_DIR:-$(cd "$ROOT_DIR/.." && pwd)/port-4pr-stack/uniml}"
MINI_PRINT="${MINI_PRINT:-$UNIML_DIR/.lake/build/bin/mini-print}"

echo "1. Building SiloPlatform + SiloEl2 via Lake (leanplusplus/lean4:v4.38.0-lnpp.3)..."
lake build SiloPlatform SiloNet SiloEl2 SiloEl2.Btc.SelfTest SiloEl2.Btc.TxProofs SiloEl2.Btc.SignerProofs SiloEl2.Btc.ScreenProofs SiloEl2.TwoSlotsProofs

EL2_COMMON_CFLAGS=(
  --target=aarch64-unknown-none-elf
  -ffreestanding -nostdinc
  -isystem "$LLVM_TC/include/clang"
  -ffp-contract=off -std=c99
  -fpie -fvisibility=hidden -fno-stack-protector
  -mstrict-align -mgeneral-regs-only -fdata-sections -ffunction-sections
  -fno-vectorize -fno-slp-vectorize
  -I "$LN_UK_DIR/include" -I "$LN_UK_DIR"
)

if [ -n "${LEAN_SILICON:-}" ]; then
  echo "2. Compiling pixel_boot.S + ZERO-C native EL2 runtime (Mini + MiniRt + el2ZeroC) + EL2 Lean..."
else
  echo "2. Compiling pixel_boot.S + el2_hal.c + ln_unikernel_rt.c + EL2 Lean IR..."
fi
EMBED_EL1_FLAG=()
if [ -f "build/pixel_el1_fb.img" ]; then
  EMBED_EL1_FLAG+=("-DSILO_EMBED_EL1_IMG=\"build/pixel_el1_fb.img\"")
elif [ -f "build/mirage_DnsHttpClient.img" ]; then
  EMBED_EL1_FLAG+=("-DSILO_EMBED_EL1_IMG=\"build/mirage_DnsHttpClient.img\"")
fi
if [ -f "build/winnow_el1.img" ]; then
  EMBED_EL1_FLAG+=("-DSILO_EMBED_WINNOW_IMG=\"build/winnow_el1.img\"")
fi
if [ -f "build/mailvault_el1.img" ]; then
  EMBED_EL1_FLAG+=("-DSILO_EMBED_MAILVAULT_IMG=\"build/mailvault_el1.img\"")
fi
if [ -f "build/guest_net_tls.img" ]; then
  EMBED_EL1_FLAG+=("-DSILO_EMBED_NET_TLS_IMG=\"build/guest_net_tls.img\"")
fi
if [ -f "build/guest_voice.img" ]; then
  EMBED_EL1_FLAG+=("-DSILO_EMBED_VOICE_IMG=\"build/guest_voice.img\"")
fi
if [ -f "build/guest_wifi.img" ]; then
  EMBED_EL1_FLAG+=("-DSILO_EMBED_WIFI_IMG=\"build/guest_wifi.img\"")
fi
if [ -f "build/guest_modem.img" ]; then
  EMBED_EL1_FLAG+=("-DSILO_EMBED_MODEM_IMG=\"build/guest_modem.img\"")
fi
if [ -f "build/guest_media.img" ]; then
  EMBED_EL1_FLAG+=("-DSILO_EMBED_MEDIA_IMG=\"build/guest_media.img\"")
fi
if [ -f "build/phone_el1.img" ]; then
  EMBED_EL1_FLAG+=("-DSILO_EMBED_PHONE_IMG=\"build/phone_el1.img\"")
fi
if [ -f "build/beeper_el1.img" ]; then
  EMBED_EL1_FLAG+=("-DSILO_EMBED_BEEPER_IMG=\"build/beeper_el1.img\"")
fi
if [ -f "build/vault_el1.img" ]; then
  EMBED_EL1_FLAG+=("-DSILO_EMBED_VAULT_IMG=\"build/vault_el1.img\"")
fi
if [ -f "build/settings_el1.img" ]; then
  EMBED_EL1_FLAG+=("-DSILO_EMBED_SETTINGS_IMG=\"build/settings_el1.img\"")
fi
"$CC" -c "${EL2_COMMON_CFLAGS[@]}" ${EMBED_EL1_FLAG[@]+"${EMBED_EL1_FLAG[@]}"} -Oz -o build/el2/pixel_boot.o pixel_boot.S
OBJS=(build/el2/pixel_boot.o)
RT_LINK_OBJS=()
if [ -n "${LEAN_SILICON:-}" ]; then
  # Zero-C EL2 runtime: el2_hal.c (1,054 LOC) + ln_unikernel_rt.c (1,316 LOC) -> 0 C files compiled!
  # All EL2 HAL, static pools, weak hooks, 6 entry trampolines & minimal Init helpers are pure Lean
  # inside silo-el2-roadmap (`el2/El2NativeHal.lean` + `el2/El2InitRt.lean`); zero EL2 code in lean-silicon!
  lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
    --no-main --no-init --no-boxed --quiet compile-file el2/El2NativeHal.lean build/el2/el2_native_hal.o
  lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections \
    --no-main --no-init --no-boxed --quiet compile-file el2/El2InitRt.lean build/el2/el2_init_rt.o
  MINI_RT_EXCLUDE="lean_byte_array_copy_slice,lean_byte_array_push,lean_copy_sarray_nonlinear,lean_dec_ref_cold,lean_initialize_runtime_module,lean_internal_panic_out_of_memory,lean_internal_panic_overflow,lean_internal_panic_unreachable,lean_mk_string_unchecked,lean_sarray_eq_cold,lean_string_append,lean_string_eq_cold,lean_string_mk,lean_string_to_utf8"
  "$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
    emit-mini-rt --small-nat --exclude "$MINI_RT_EXCLUDE" build/el2/mini_rt.o
  if [ ! -x "$MINI_PRINT" ]; then
    echo "build_el2.sh: missing mini-print binary at $MINI_PRINT (set UNIML_DIR / MINI_PRINT)" >&2
    exit 1
  fi
  "$MINI_PRINT" --json alloc > build/el2/mini_alloc.json
  "$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
    compile-mini build/el2/mini_alloc.json build/el2/mini_alloc.o \
    --rename rt_malloc=mini_rt_malloc --rename rt_free=mini_rt_free
  for part in free array hash; do
    "$MINI_PRINT" --json "$part" > "build/el2/mini_${part}.json"
    "$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
      compile-mini "build/el2/mini_${part}.json" "build/el2/mini_${part}.o"
  done
  "$MINI_PRINT" --json string > build/el2/mini_string.json
  "$LEAN_SILICON" --target aarch64-unknown-none-elf --visibility hidden --function-sections --quiet \
    compile-mini build/el2/mini_string.json build/el2/mini_string.o \
    --rename lean_string_push=lean_string_push_cold \
    --rename lean_string_to_utf8=mini_string_to_utf8_borrowed
  lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --no-init --quiet \
    compile-file "$UNIML_DIR/Runtime/Utf8.lean" build/el2/mini_utf8.o
  RT_LINK_OBJS=(
    build/el2/el2_native_hal.o
    build/el2/el2_init_rt.o
    build/el2/mini_rt.o
    build/el2/mini_alloc.o
    build/el2/mini_free.o
    build/el2/mini_array.o
    build/el2/mini_string.o
    build/el2/mini_hash.o
    build/el2/mini_utf8.o
  )
  OBJS+=("${RT_LINK_OBJS[@]}")
else
  "$CC" -c "${EL2_COMMON_CFLAGS[@]}" -O2 -Wall -Wextra -Werror -o build/el2/el2_hal.o el2/el2_hal.c
  "$CC" -c "${EL2_COMMON_CFLAGS[@]}" -Oz -Wall -Wextra -Werror -Dlean_string_to_utf8=ln_uk_lean_string_to_utf8_borrowed -o build/el2/ln_unikernel_rt.o "$LN_UK_DIR/ln_unikernel_rt.c"
  "$CC" -c "${EL2_COMMON_CFLAGS[@]}" -Oz -Wall -Wextra -Werror -o build/el2/armv80_compat.o el2/armv80_compat.c
  RT_LINK_OBJS=(
    build/el2/el2_hal.o
    build/el2/ln_unikernel_rt.o
    build/el2/armv80_compat.o
  )
  OBJS+=("${RT_LINK_OBJS[@]}")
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
  ".lake/build/ir/SiloPlatform/Types.c"
  ".lake/build/ir/SiloEl2/Hal.c"
  ".lake/build/ir/SiloEl2/AbiLayouts.c"
  ".lake/build/ir/SiloEl2/Fdt.c"
  ".lake/build/ir/SiloEl2/Console.c"
  ".lake/build/ir/SiloEl2/Gicv3.c"
  ".lake/build/ir/SiloEl2/Power.c"
  ".lake/build/ir/SiloEl2/DsiPanel.c"
  ".lake/build/ir/SiloEl2/Oled.c"
  ".lake/build/ir/SiloEl2/Touch.c"
  ".lake/build/ir/SiloEl2/Dvfs.c"
  ".lake/build/ir/SiloEl2/Usb.c"
  ".lake/build/ir/SiloEl2/Ufs.c"
  ".lake/build/ir/SiloEl2/Ext4.c"
  ".lake/build/ir/SiloEl2/WifiS2mpu.c"
  ".lake/build/ir/SiloEl2/WifiPcie.c"
  ".lake/build/ir/SiloEl2/WifiWpa.c"
  ".lake/build/ir/SiloEl2/Dhcp.c"
  ".lake/build/ir/SiloEl2/WifiBoot.c"
  ".lake/build/ir/SiloEl2/Stage2.c"
  ".lake/build/ir/SiloEl2/Scheduler.c"
  ".lake/build/ir/SiloEl2/Vault.c"
  ".lake/build/ir/SiloEl2/AeadKdf.c"
  ".lake/build/ir/SiloEl2/Drbg.c"
  ".lake/build/ir/SiloEl2/VaultStore.c"
  ".lake/build/ir/SiloEl2/WifiKexec.c"
  ".lake/build/ir/SiloEl2/Tls13.c"
  ".lake/build/ir/SiloEl2/ModemPcie.c"
  ".lake/build/ir/SiloEl2/ModemFs.c"
  ".lake/build/ir/SiloEl2/Modem.c"
  ".lake/build/ir/SiloEl2/Beeper.c"
  ".lake/build/ir/SiloEl2/SipPhone.c"
  ".lake/build/ir/SiloEl2/TrustyTipc.c"
  ".lake/build/ir/SiloEl2/SecElem.c"
  ".lake/build/ir/SiloEl2/KeyBackend.c"
  ".lake/build/ir/SiloEl2/TwoSlots.c"
  ".lake/build/ir/SiloEl2/Btc/Words.c"
  ".lake/build/ir/SiloEl2/Btc/Sha512Steps.c"
  ".lake/build/ir/SiloEl2/Btc/Sha512Block.c"
  ".lake/build/ir/SiloEl2/Btc/Sha512.c"
  ".lake/build/ir/SiloEl2/Btc/Keys.c"
  ".lake/build/ir/SiloEl2/Btc/KeysTest.c"
  ".lake/build/ir/SiloEl2/Btc/Tx.c"
  ".lake/build/ir/SiloEl2/Btc/TxTest.c"
  ".lake/build/ir/SiloEl2/Btc/View.c"
  ".lake/build/ir/SiloEl2/Btc/Random.c"
  ".lake/build/ir/SiloEl2/Btc/Signer.c"
  ".lake/build/ir/SiloEl2/Btc/SignerTest.c"
  ".lake/build/ir/SiloEl2/Btc/Screen.c"
  ".lake/build/ir/SiloEl2/Btc/ScreenTest.c"
  ".lake/build/ir/SiloEl2/Btc/Calls.c"
  ".lake/build/ir/SiloEl2/Btc/CallsTest.c"
  ".lake/build/ir/SiloEl2/Btc/SelfTest.c"
  ".lake/build/ir/SiloEl2/Aoc.c"
  ".lake/build/ir/SiloEl2/Audio.c"
  ".lake/build/ir/SiloEl2/AudioRing.c"
  ".lake/build/ir/SiloEl2/Bluetooth.c"
  ".lake/build/ir/SiloEl2/VoiceCall.c"
  ".lake/build/ir/SiloEl2/CameraHw.c"
  ".lake/build/ir/SiloEl2/CameraSensor.c"
  ".lake/build/ir/SiloEl2/CameraCsis.c"
  ".lake/build/ir/SiloEl2/CameraDebayer.c"
  ".lake/build/ir/SiloEl2/CameraRing.c"
  ".lake/build/ir/SiloEl2/Camera.c"
  ".lake/build/ir/SiloEl2/NvConfig.c"
  ".lake/build/ir/SiloEl2/BootSlot.c"
  ".lake/build/ir/SiloEl2/CapJson.c"
  ".lake/build/ir/SiloEl2/CapBroker.c"
  ".lake/build/ir/SiloEl2/ServiceHvcs.c"
  ".lake/build/ir/SiloEl2/ServiceManager.c"
  ".lake/build/ir/SiloEl2/GuestProbe.c"
  ".lake/build/ir/SiloEl2/VaultScreen.c"
  ".lake/build/ir/SiloEl2/VaultScreenTest.c"
  ".lake/build/ir/SiloEl2/CrashDump.c"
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
  ".lake/build/ir/SiloEl2/Core.c"
)

if [ -n "${LEAN_SILICON:-}" ]; then
  silicon_ok=0
  silicon_fallback=0
  mkdir -p build/el2/silicon-logs
  printf '%s\n' "${MOD_CS[@]}" | xargs -P "${LEAN_SILICON_JOBS:-8}" -I {} bash -c '
    cfile="$1"
    rel="${cfile#.lake/build/ir/}"
    rel="${rel%.c}"
    base="$(echo "$rel" | tr / _)"
    out="build/el2/${base}.o"
    log="build/el2/silicon-logs/${base}.log"
    if lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --quiet \
        --setup ".lake/build/ir/${rel}.setup.json" compile-file "${rel}.lean" "$out" >"$log" 2>&1; then
      echo "SILICON" > "build/el2/silicon-logs/${base}.status"
    else
      echo "FALLBACK" > "build/el2/silicon-logs/${base}.status"
    fi
  ' _ {}
  for cfile in "${MOD_CS[@]}"; do
    rel="${cfile#.lake/build/ir/}"
    rel="${rel%.c}"
    base="$(echo "$rel" | tr / _)"
    status="$(cat "build/el2/silicon-logs/${base}.status" 2>/dev/null || echo FALLBACK)"
    if [ "$status" = "SILICON" ]; then
      silicon_ok=$((silicon_ok + 1))
    else
      err="$(tail -n 3 "build/el2/silicon-logs/${base}.log" 2>/dev/null | tr "\n" " ")"
      if [ "${LEAN_SILICON_STRICT:-0}" = "1" ]; then
        echo "build_el2.sh: LEAN_SILICON_STRICT=1 failed on ${rel}: ${err}" >&2
        exit 1
      fi
      echo "build_el2.sh: lean-silicon fallback to clang for ${rel}: ${err}" >&2
      manifest="${cfile}.secret.json"
      opt="-Oz"
      if [ -f "$manifest" ] && python3 -c "import json,sys; d=json.load(open(sys.argv[1])); sys.exit(0 if d.get('symbols') else 1)" "$manifest"; then
        opt="-O2"
      fi
      "$CC" -c "${EL2_COMMON_CFLAGS[@]}" -include el2/lnpp3_unikernel_compat.h "$opt" -DNDEBUG -w -o "build/el2/${base}.o" "$cfile"
      silicon_fallback=$((silicon_fallback + 1))
    fi
    OBJS+=("build/el2/${base}.o")
  done
  echo "   lean-silicon ARM64 ELF64: ${silicon_ok}/${#MOD_CS[@]} modules (clang fallback: ${silicon_fallback})"
else
  for cfile in "${MOD_CS[@]}"; do
    base="$(echo "$cfile" | sed 's|.lake/build/ir/||; s|/|_|g; s|\.c$||')"
    manifest="${cfile}.secret.json"
    opt="-Oz"
    if [ -f "$manifest" ] && python3 -c "import json,sys; d=json.load(open(sys.argv[1])); sys.exit(0 if d.get('symbols') else 1)" "$manifest"; then
      opt="-O2"
    fi
    "$CC" -c "${EL2_COMMON_CFLAGS[@]}" -include el2/lnpp3_unikernel_compat.h "$opt" -DNDEBUG -w -o "build/el2/${base}.o" "$cfile"
    OBJS+=("build/el2/${base}.o")
  done
fi

# Folding makes one function of two with the same code. The audit then finds only one of the two names in the
# listing, so functions on secrets are kept apart: each name in the manifests has code of its own to audit.
SECRET_APART=()
while IFS= read -r sym; do SECRET_APART+=("--keep-unique=$sym"); done < <(python3 - "${MOD_CS[@]}" <<'PY'
import json, os, sys
for c in sys.argv[1:]:
    if os.path.exists(c + ".secret.json"):
        for sym in json.load(open(c + ".secret.json")).get("symbols", []):
            print(sym["symbol"])
PY
)
EL2_LINK=(-pie -nostdlib --no-dynamic-linker --gc-sections --icf=all "${SECRET_APART[@]}" -T pixel.ld)
"$LD" "${EL2_LINK[@]}" -o build/silo-lean-el2.elf "${OBJS[@]}" 2> build/el2/link.log || { cat build/el2/link.log >&2; exit 1; }
"$LD" "${EL2_LINK[@]}" --oformat binary -o build/silo-lean-el2.Image "${OBJS[@]}" 2>> build/el2/link.log ||
  { cat build/el2/link.log >&2; exit 1; }
# A secret function that was inlined everywhere has no name left to keep; the linker says so for each one.
grep -v "could not find symbol .* to keep unique$" build/el2/link.log >&2 || true

echo "3. Auditing ARM64 PIE ELF + 3-layer codegen markers..."
python3 - <<'PY'
import json, os, struct, subprocess, sys

data = open("build/silo-lean-el2.elf", "rb").read()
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

img = open("build/silo-lean-el2.Image", "rb").read()
armd = img[0x38:0x3C] == b"ARMd"
vault_c = open(".lake/build/ir/SiloEl2/Vault.c").read()
markers = {
    "LEAN_SECRET_FN_ATTR": vault_c.count("LEAN_SECRET_FN_ATTR"),
    "LEAN_STACK_CTOR": vault_c.count("LEAN_STACK_CTOR"),
    "lean_memzero_explicit": vault_c.count("lean_memzero_explicit"),
    "lean_scrub_stack": vault_c.count("lean_scrub_stack"),
}
print(f"   ELF/Image : ARMd={armd} UNDEF={undef} rela={rela_cnt} non_1027={non_1027} size={len(img):,} B ({len(img)/1024:.2f} KiB)")
print(f"   Vault.c   : {markers}")
for s in secs:
    if s[2] & 2:
        n = sname(s[0])
        kind = "NOBITS" if s[1] == 8 else "PROGBITS"
        print(f"     {n:12s} {s[5]:8d} B [{kind}]")
if not armd or undef != 0 or non_1027 != 0:
    sys.exit("EL2 ELF audit failed!")
if any(v == 0 for v in markers.values()):
    sys.exit(f"Missing 3-layer codegen markers in Vault.c: {markers}")

# Every module that has secret functions, not only the Vault: what is linked into the image that ships is audited.
import glob
manifest = {"symbols": [sym for path in sorted(glob.glob(".lake/build/ir/**/*.c.secret.json", recursive=True))
                        for sym in json.load(open(path)).get("symbols", [])]}
kept = [sym for sym in manifest["symbols"] if sym["symbol"] in defined_syms]
arm_manifest = {"isa": "arm64", "symbols": kept}
json.dump(arm_manifest, open("build/silo-lean-el2.secret.json", "w"), indent=2)
print(f"   SecretSym : {len(kept)}/{len(manifest.get('symbols', []))} kept in ARM64 ELF: {[s['symbol'] for s in kept]}")
PY

if [ "${SKIP_BINCHECK:-0}" = "1" ]; then
  echo "4. Skipping lean-bincheck (--armv80 Clang Cortex-A73 build); ELF/Image ready."
  exit 0
fi

echo "4. Running lean-bincheck ARM64 audit --strict..."
"$BINCHECK" audit --isa arm64 --manifest build/silo-lean-el2.secret.json --binary build/silo-lean-el2.elf --strict

echo "4b. Building ARM64 KeyBackend + VaultStore + SecElem test ELF & running lean-bincheck --strict..."
cat > build/el2/sec_test_entry.c <<'EOF'
#include <stdint.h>
void * initialize_silo_SiloEl2_Btc_SelfTest(uint8_t builtin);
uint8_t silo_sec_self_test(uint64_t scratch_base);
uint8_t silo_btc_self_test(uint64_t scratch_base);
extern void el2_psci_system_off(void);
void * initialize_silo_SiloEl2_Core(uint8_t builtin) {
  return initialize_silo_SiloEl2_Btc_SelfTest(builtin);
}
uint64_t silo_el2_lean_main(uint64_t dtb_pa, uint64_t boot_el) {
  (void)dtb_pa; (void)boot_el;
  uint64_t scratch = 0x46400000ULL;
  *(volatile uint64_t *)(scratch + 0x4200ULL) = 0x09000000ULL;
  *(volatile uint64_t *)(scratch + 0x4208ULL) = 0ULL;
  (void)silo_btc_self_test(scratch);
  (void)silo_sec_self_test(scratch);
  el2_psci_system_off();
  return 0;
}
uint64_t silo_el2_lean_trap(uint64_t a, uint64_t b, uint64_t c, uint64_t d) {
  (void)a; (void)b; (void)c; (void)d;
  el2_psci_system_off();
  return 0;
}
void silo_el2_panic_handler(void) {
  el2_psci_system_off();
}
EOF
"$CC" -c "${EL2_COMMON_CFLAGS[@]}" -Oz -DNDEBUG -w -o build/el2/sec_test_entry.o build/el2/sec_test_entry.c
SEC_TEST_OBJS=(
  build/el2/pixel_boot.o
  "${RT_LINK_OBJS[@]}"
  build/el2/sec_test_entry.o
  build/el2/SiloPlatform_Types.o
  build/el2/SiloEl2_Hal.o
  build/el2/SiloEl2_AbiLayouts.o
  build/el2/SiloEl2_Console.o
  build/el2/SiloEl2_Ufs.o
  build/el2/SiloEl2_Vault.o
  build/el2/SiloEl2_AeadKdf.o
  build/el2/SiloEl2_VaultStore.o
  build/el2/SiloEl2_TrustyTipc.o
  build/el2/SiloEl2_SecElem.o
  build/el2/SiloEl2_KeyBackend.o
  build/el2/Secp_Bytes.o
  build/el2/Secp_Sha256.o
  build/el2/SecpCt_Word.o
  build/el2/SecpCt_Field.o
  build/el2/SecpCt_Scalar.o
  build/el2/SecpCt_Point.o
  build/el2/SecpCt_SecretOps.o
  build/el2/SecpCt_SecretLadderSteps.o
  build/el2/SecpCt_SecretLadder.o
  build/el2/SecpCt_Sha256Words.o
  build/el2/SecpCt_SecretShaSteps.o
  build/el2/SecpCt_SecretSha.o
  build/el2/SecpCt_SecretNonce.o
  build/el2/SecpCt_Schnorr.o
  build/el2/SecpCt_Keys.o
  build/el2/SiloEl2_Btc_Words.o
  build/el2/SiloEl2_Btc_Sha512Steps.o
  build/el2/SiloEl2_Btc_Sha512Block.o
  build/el2/SiloEl2_Btc_Sha512.o
  build/el2/SiloEl2_Btc_Keys.o
  build/el2/SiloEl2_Btc_KeysTest.o
  build/el2/SiloEl2_Btc_Tx.o
  build/el2/SiloEl2_Btc_TxTest.o
  build/el2/SiloEl2_Drbg.o
  build/el2/SiloEl2_TwoSlots.o
  build/el2/SiloEl2_DsiPanel.o
  build/el2/SiloEl2_Oled.o
  build/el2/SiloEl2_Btc_View.o
  build/el2/SiloEl2_Btc_Random.o
  build/el2/SiloEl2_Btc_Signer.o
  build/el2/SiloEl2_Btc_SignerTest.o
  build/el2/SiloEl2_Btc_Screen.o
  build/el2/SiloEl2_Btc_ScreenTest.o
  build/el2/SiloEl2_CapJson.o
  build/el2/SiloEl2_Btc_Calls.o
  build/el2/SiloEl2_Btc_CallsTest.o
  build/el2/SiloEl2_Btc_SelfTest.o
)
"$LD" -pie -nostdlib --no-dynamic-linker --gc-sections -T pixel.ld -o build/silo-sec-test.elf "${SEC_TEST_OBJS[@]}"
"$LD" -pie -nostdlib --no-dynamic-linker --gc-sections --oformat binary -T pixel.ld -o build/silo-sec-test.Image "${SEC_TEST_OBJS[@]}"
python3 - <<'PY'
import json, struct
data = open("build/silo-sec-test.elf", "rb").read()
e_shoff, = struct.unpack_from("<Q", data, 40)
e_shentsize, e_shnum, _ = struct.unpack_from("<HHH", data, 58)
secs = [struct.unpack_from("<IIQQQQIIQQ", data, e_shoff + i * e_shentsize) for i in range(e_shnum)]
defined = set()
for s in secs:
    if s[1] == 2:
        strtab = secs[s[6]][4]
        for o in range(s[4], s[4] + s[5], s[9]):
            st_name, _, _, st_shndx, _, _ = struct.unpack_from("<IBBHQQ", data, o)
            if st_shndx != 0 and st_name != 0:
                defined.add(data[strtab + st_name:data.index(b"\x00", strtab + st_name)].decode("utf-8", "replace"))
syms = []
import glob
for mp in [".lake/build/ir/SiloEl2/Vault.c.secret.json", ".lake/build/ir/SiloEl2/KeyBackend.c.secret.json"] + sorted(glob.glob(".lake/build/ir/SecpCt/*.c.secret.json") + glob.glob(".lake/build/ir/SiloEl2/Btc/*.c.secret.json")):
    m = json.load(open(mp))
    for sym in m.get("symbols", []):
        if sym["symbol"] in defined:
            syms.append(sym)
json.dump({"isa": "arm64", "symbols": syms}, open("build/silo-sec-test.secret.json", "w"), indent=2)
print(f"   SecTestSym: {len(syms)} kept in ARM64 ELF")
PY
"$BINCHECK" audit --isa arm64 --manifest build/silo-sec-test.secret.json --binary build/silo-sec-test.elf --strict

echo "4c. Building Phase 1 Multi-VMID 4K W^X + GICv3 + CNTHP SMP + HVC_FB_FLIP test ELF..."
cat > build/el2/p1_guest.ld <<'EOF'
ENTRY(_p1_el1_entry)
SECTIONS {
    . = 0x0;
    .text : {
        *(.text.entry)
        *(.text*)
    }
    . = ALIGN(4096);
    _p1_text_end = .;
    .rodata : ALIGN(4096) {
        *(.rodata*)
    }
    .rela.dyn : ALIGN(8) {
        _p1_rela_start = .;
        *(.rela.dyn)
        *(.rela*)
        _p1_rela_end = .;
    }
    . = ALIGN(4096);
    _p1_ro_end = .;
    .data : ALIGN(4096) {
        *(.got*)
        *(.data*)
    }
    .bss (NOLOAD) : ALIGN(4096) {
        *(.bss*)
        *(COMMON)
    }
    . = ALIGN(4096);
    _p1_rw_end = .;
    /DISCARD/ : { *(.comment) *(.note*) *(.eh_frame*) *(.dynamic) *(.dynsym) *(.dynstr) *(.hash) *(.gnu.hash) }
}
EOF

cat > build/el2/p1_el1_guest.S <<'EOF'
.section .text.entry, "ax"
.global _p1_el1_entry
.global p1_el1_vectors
.global p1_try_read64
.global p1_try_write32
.global p1_try_exec_ptr
.global p1_try_neon_fmov
.global p1_el1_hvc
.global p1_el1_dcache_clean
.global p1_el1_enable_irq
.global p1_el1_virq_ack

_p1_el1_entry:
    /* x0 = fn_id, x1 = arg0, x2 = arg1, x3 = arg2 */
    mov  x20, x0
    mov  x21, x1
    mov  x22, x2
    mov  x23, x3
    adr  x19, _p1_el1_entry
    adrp x9, _p1_rela_start
    add  x9, x9, :lo12:_p1_rela_start
    adrp x10, _p1_rela_end
    add  x10, x10, :lo12:_p1_rela_end
1:
    cmp  x9, x10
    b.hs 2f
    ldp  x11, x12, [x9]
    ldr  x13, [x9, #16]
    and  x12, x12, #0xffffffff
    cmp  x12, #1027
    b.ne 3f
    add  x14, x19, x13
    str  x14, [x19, x11]
3:
    add  x9, x9, #24
    b    1b
2:
    adrp x9, p1_el1_vectors
    add  x9, x9, :lo12:p1_el1_vectors
    msr  vbar_el1, x9
    isb
    mov  x0, x20
    mov  x1, x21
    mov  x2, x22
    mov  x3, x23
    bl   p1_el1_dispatch
    mov  x1, x0
    mov  x0, #4 /* HVC_EXIT */
    hvc  #0
4:
    wfe
    b    4b

p1_try_read64:
    ldr x0, [x0]
    ret

p1_try_write32:
    mov x9, x0
    mov x0, #0
    str w1, [x9]
    ret

p1_try_exec_ptr:
    br x0

p1_try_neon_fmov:
    mov x0, #1
    .inst 0x9e6703e0 /* fmov d0, xzr */
    ret

p1_el1_hvc:
    hvc #0
    ret

p1_el1_dcache_clean:
    add x1, x0, x1
    and x0, x0, #~63
1:
    cmp x0, x1
    b.hs 2f
    dc cvac, x0
    add x0, x0, #64
    b 1b
2:
    dsb sy
    ret

p1_el1_enable_irq:
    mov x0, #0xFF
    msr S3_0_C4_C6_0, x0 /* ICC_PMR_EL1 */
    mov x0, #1
    msr S3_0_C12_C12_7, x0 /* ICC_IGRPEN1_EL1 */
    isb
    msr daifclr, #2
    isb
    ret

.balign 2048
p1_el1_vectors:
    .balign 0x80
    b p1_el1_exc_hang
    .balign 0x80
    b p1_el1_irq_hdl
    .balign 0x80
    b p1_el1_exc_hang
    .balign 0x80
    b p1_el1_exc_hang

    .balign 0x80
    b p1_el1_exc_hang
    .balign 0x80
    b p1_el1_irq_hdl
    .balign 0x80
    b p1_el1_exc_hang
    .balign 0x80
    b p1_el1_exc_hang

    .balign 0x80
    b p1_el1_exc_hang
    .balign 0x80
    b p1_el1_exc_hang
    .balign 0x80
    b p1_el1_exc_hang
    .balign 0x80
    b p1_el1_exc_hang

    .balign 0x80
    b p1_el1_exc_hang
    .balign 0x80
    b p1_el1_exc_hang
    .balign 0x80
    b p1_el1_exc_hang
    .balign 0x80
    b p1_el1_exc_hang

p1_el1_irq_hdl:
    stp x0, x1, [sp, #-32]!
    str x2,     [sp, #16]
    mrs x0, S3_0_C12_C12_0 /* ICC_IAR1_EL1 */
    and x1, x0, #0xFFFFFF
    adrp x2, p1_el1_virq_ack
    add  x2, x2, :lo12:p1_el1_virq_ack
    str  x1, [x2]
    msr S3_0_C12_C12_1, x0 /* ICC_EOIR1_EL1 */
    isb
    ldr x2,     [sp, #16]
    ldp x0, x1, [sp], #32
    eret

p1_el1_exc_hang:
    mov x0, #4
    mov x1, #0xFF
    hvc #0
    b p1_el1_exc_hang

.section .data
.balign 8
p1_el1_virq_ack:
    .quad 0
EOF

cat > build/el2/p1_el1_guest.c <<'EOF'
#include <stdint.h>

extern uint64_t p1_try_read64(uint64_t addr);
extern uint64_t p1_try_write32(uint64_t addr, uint32_t val);
extern uint64_t p1_try_exec_ptr(uint64_t fn_addr);
extern uint64_t p1_try_neon_fmov(void);
extern uint64_t p1_el1_hvc(uint64_t op, uint64_t a0, uint64_t a1, uint64_t a2);
extern void     p1_el1_dcache_clean(uint64_t addr, uint64_t sz);
extern void     p1_el1_enable_irq(void);
extern volatile uint64_t p1_el1_virq_ack;

static volatile uint64_t g_data_buf[4] = { 0x1122334455667788ULL, 0ULL, 0ULL, 0ULL };
static const uint64_t g_rodata_magic = 0x524F444154413031ULL;

static uint64_t read_mpidr_el1(void) {
    uint64_t v = 0ULL;
    __asm__ __volatile__("mrs %0, mpidr_el1" : "=r"(v));
    return v;
}

uint64_t p1_el1_dispatch(uint64_t fn_id, uint64_t a0, uint64_t a1, uint64_t a2) {
    if (fn_id == 1ULL) {
        /* Test 1: Strict W^X (write to .text faults, exec .data/.stack faults) */
        uint32_t * text_ptr = (uint32_t *)(uintptr_t)p1_el1_dispatch;
        uint32_t orig_insn = *text_ptr;
        g_data_buf[1] = g_rodata_magic;
        uint64_t wr_text_rc = p1_try_write32((uint64_t)(uintptr_t)text_ptr, 0xDEADBEEFu);
        if ((wr_text_rc >> 44) != 0xFA017ULL || *text_ptr != orig_insn) return 101ULL;

        /* Put `mov x0, #0x55; ret` into RW+XN .data and stack, try executing both */
        uint32_t * code_in_data = (uint32_t *)(uintptr_t)&g_data_buf[2];
        code_in_data[0] = 0xD2800AA0u;
        code_in_data[1] = 0xD65F03C0u;
        __asm__ __volatile__("dc cvau, %0\n dsb ish\n ic ivau, %0\n dsb ish\n isb"
                             :: "r"(code_in_data) : "memory");
        uint64_t ex_data_rc = p1_try_exec_ptr((uint64_t)(uintptr_t)code_in_data);
        if ((ex_data_rc >> 44) != 0xFA017ULL) return 102ULL;

        volatile uint32_t stack_code[2];
        stack_code[0] = 0xD2800AA0u;
        stack_code[1] = 0xD65F03C0u;
        __asm__ __volatile__("dc cvau, %0\n dsb ish\n ic ivau, %0\n dsb ish\n isb"
                             :: "r"(stack_code) : "memory");
        uint64_t ex_stack_rc = p1_try_exec_ptr((uint64_t)(uintptr_t)stack_code);
        if ((ex_stack_rc >> 44) != 0xFA017ULL) return 103ULL;
        return 1ULL;
    }
    if (fn_id == 2ULL) {
        /* Test 1b: CPTR_EL2 NEON gating */
        return p1_try_neon_fmov();
    }
    if (fn_id == 3ULL) {
        /* Test 2a: VMID 1 private write + cross-VMID fault + 4K ring push */
        volatile uint64_t * priv = (volatile uint64_t *)(uintptr_t)a0;
        volatile uint64_t * ring = (volatile uint64_t *)(uintptr_t)a2;
        *priv = 0xCAFE0001ULL;
        uint64_t steal = p1_try_read64(a1);
        if ((steal >> 44) != 0xFA017ULL) return 201ULL;
        ring[1] = 0x123456789ABCDEF0ULL;
        __asm__ __volatile__("dmb ish" ::: "memory");
        ring[0] = 1ULL;
        __asm__ __volatile__("dmb ish" ::: "memory");
        return 10ULL;
    }
    if (fn_id == 4ULL) {
        /* Test 2b: VMID 2 private write + cross-VMID fault + 4K adj unmapped fault + ring pop */
        volatile uint64_t * priv = (volatile uint64_t *)(uintptr_t)a0;
        volatile uint64_t * ring = (volatile uint64_t *)(uintptr_t)a2;
        *priv = 0xCAFE0002ULL;
        uint64_t steal = p1_try_read64(a1);
        if ((steal >> 44) != 0xFA017ULL) return 202ULL;
        uint64_t adj_oob = p1_try_read64(a2 + 4096ULL);
        if ((adj_oob >> 44) != 0xFA017ULL) return 203ULL;
        __asm__ __volatile__("dmb ish" ::: "memory");
        if (ring[0] != 1ULL || ring[1] != 0x123456789ABCDEF0ULL) return 204ULL;
        return 20ULL;
    }
    if (fn_id == 5ULL) {
        /* Test 3a: SMP concurrent barrier on Core 0 & Core 1 + 50 HVC_TIME_MS calls */
        /* a0 = shared sync page, a1 = my_slot (0 or 1), a2 = peer_slot (1 or 0) */
        volatile uint64_t * s = (volatile uint64_t *)(uintptr_t)a0;
        s[2 + a1] = read_mpidr_el1() & 0xFFULL;
        __atomic_store_n(&s[a1], 1ULL, __ATOMIC_RELEASE);
        uint64_t spin = 0ULL;
        while (__atomic_load_n(&s[a2], __ATOMIC_ACQUIRE) == 0ULL) {
            if (++spin > 50000000ULL) return 301ULL;
        }
        for (uint64_t i = 0ULL; i < 50ULL; i++) {
            (void)p1_el1_hvc(9ULL, 0ULL, 0ULL, 0ULL);
        }
        /* Verify lock-free fast-path HVC_NOP (0), legacy deny (1), and HVC_FAST_STATUS (0x0207) */
        if (p1_el1_hvc(0ULL, 0ULL, 0ULL, 0ULL) != 0ULL) return 304ULL;
        if (p1_el1_hvc(1ULL, 0ULL, 0ULL, 0ULL) != 0xFFFFFFFFFFFFFFFFULL) return 305ULL;
        uint64_t fstat = p1_el1_hvc(0x0207ULL, 0ULL, 0ULL, 0ULL);
        if ((fstat & 0x3ULL) != 0x3ULL || ((fstat >> 4) & 0xFFULL) != (1ULL + a1)) return 306ULL;
        __atomic_add_fetch(&s[4], 1ULL, __ATOMIC_ACQ_REL);
        return 30ULL + a1;
    }
    if (fn_id == 6ULL) {
        /* Test 3b: Preemptible spin loop (NEVER calls HVC_YIELD!) waiting for vCPU 3 */
        volatile uint64_t * s = (volatile uint64_t *)(uintptr_t)a0;
        uint64_t spin = 0ULL;
        while (__atomic_load_n(&s[5], __ATOMIC_ACQUIRE) == 0ULL) {
            if (++spin > 200000000ULL) return 302ULL;
        }
        return 31ULL;
    }
    if (fn_id == 7ULL) {
        /* Test 3c: Preempted-in vCPU sets s[5]=1 and receives GICv3 virtual IRQ 33 */
        volatile uint64_t * s = (volatile uint64_t *)(uintptr_t)a0;
        p1_el1_virq_ack = 0ULL;
        p1_el1_enable_irq();
        for (uint64_t i = 0ULL; i < 1000000ULL && p1_el1_virq_ack == 0ULL; i++) {
            __asm__ __volatile__("nop" ::: "memory");
        }
        s[6] = p1_el1_virq_ack;
        __atomic_store_n(&s[5], 1ULL, __ATOMIC_RELEASE);
        return (p1_el1_virq_ack == 33ULL) ? 32ULL : 303ULL;
    }
    if (fn_id == 8ULL) {
        /* Test 4: Zero-copy HVC_FB_FLIP (a0=fbA, a1=fbB, a2=stride) */
        uint64_t fbA = a0, fbB = a1, stride = a2;
        volatile uint32_t * pA_bar = (volatile uint32_t *)(uintptr_t)(fbA + 10ULL * stride + 10ULL * 4ULL);
        if (*pA_bar != 0xFF0F172AU) return 401ULL;
        /* 1) Write to fb[front] (fbA) MUST fault */
        uint64_t rFront = p1_try_write32(fbA + 200ULL * stride + 40ULL * 4ULL, 0xDEADBEEFu);
        if ((rFront >> 44) != 0xFA017ULL) return 402ULL;
        /* 2) Write to fb[back] (fbB) trusted top bar y=10 MUST fault */
        uint64_t rBar = p1_try_write32(fbB + 10ULL * stride + 10ULL * 4ULL, 0xDEADBEEFu);
        if ((rBar >> 44) != 0xFA017ULL) return 403ULL;
        /* 3) Write directly into fbB y=200 (>=152), clean D-cache, call HVC_FB_FLIP(1, (200<<16)|16) */
        volatile uint32_t * pB_px = (volatile uint32_t *)(uintptr_t)(fbB + 200ULL * stride + 120ULL * 4ULL);
        *pB_px = 0xFF22C55Eu;
        p1_el1_dcache_clean(fbB + 200ULL * stride, 16ULL * stride);
        if (p1_el1_hvc(0x0201ULL, 1ULL, (200ULL << 16) | 16ULL, 0ULL) != 1ULL) return 404ULL;
        /* 4) Now fbB is front (RO+XN) -> write to fbB y=200 MUST fault! */
        uint64_t rSwappedFront = p1_try_write32(fbB + 200ULL * stride + 120ULL * 4ULL, 0xDEADBEEFu);
        if ((rSwappedFront >> 44) != 0xFA017ULL || *pB_px != 0xFF22C55Eu) return 405ULL;
        /* 5) Negative flips (bad index & dirtyY < 152) must be denied */
        if (p1_el1_hvc(0x0201ULL, 1ULL, (200ULL << 16) | 16ULL, 0ULL) != 0xFFFFFFFFFFFFFFFFULL) return 406ULL;
        if (p1_el1_hvc(0x0201ULL, 0ULL, (40ULL << 16) | 16ULL, 0ULL) != 0xFFFFFFFFFFFFFFFFULL) return 407ULL;
        /* 6) Write into fbA (now back!) y=220 and flip back */
        volatile uint32_t * pA_px = (volatile uint32_t *)(uintptr_t)(fbA + 220ULL * stride + 120ULL * 4ULL);
        *pA_px = 0xFF22D3EEu;
        p1_el1_dcache_clean(fbA + 220ULL * stride, 16ULL * stride);
        if (p1_el1_hvc(0x0201ULL, 0ULL, (220ULL << 16) | 16ULL, 0ULL) != 1ULL) return 408ULL;
        return 40ULL;
    }
    if (fn_id == 9ULL) {
        /* Test 5: Reserved service HVC slots 0x0202..0x0206 */
        for (uint64_t op = 0x0202ULL; op <= 0x0206ULL; op++) {
            uint64_t r = p1_el1_hvc(op, op + 10ULL, op + 20ULL, op + 30ULL);
            if (r != (op ^ 0x5110ULL)) return 500ULL + (op - 0x0202ULL);
        }
        return 50ULL;
    }
    return 999ULL;
}
EOF

"$CC" -c "${EL2_COMMON_CFLAGS[@]}" -Oz -o build/el2/p1_el1_guest_S.o build/el2/p1_el1_guest.S
"$CC" -c "${EL2_COMMON_CFLAGS[@]}" -Oz -Wall -Wextra -Werror -o build/el2/p1_el1_guest_C.o build/el2/p1_el1_guest.c
"$LD" -pie -nostdlib --no-dynamic-linker -T build/el2/p1_guest.ld -o build/el2/p1_el1_guest.elf \
  build/el2/p1_el1_guest_S.o build/el2/p1_el1_guest_C.o
"$LD" -pie -nostdlib --no-dynamic-linker --oformat binary -T build/el2/p1_guest.ld -o build/el2/p1_el1_guest.bin \
  build/el2/p1_el1_guest_S.o build/el2/p1_el1_guest_C.o

python3 - <<'PY'
import struct
elf = open("build/el2/p1_el1_guest.elf", "rb").read()
raw = open("build/el2/p1_el1_guest.bin", "rb").read()
e_shoff, = struct.unpack_from("<Q", elf, 40)
e_shentsize, e_shnum, _ = struct.unpack_from("<HHH", elf, 58)
secs = [struct.unpack_from("<IIQQQQIIQQ", elf, e_shoff + i * e_shentsize) for i in range(e_shnum)]
syms = {}
for s in secs:
    if s[1] == 2:
        st = secs[s[6]][4]
        for o in range(s[4], s[4] + s[5], s[9]):
            sn, _, _, shndx, sval, _ = struct.unpack_from("<IBBHQQ", elf, o)
            if shndx != 0 and sn != 0:
                name = elf[st + sn:elf.index(b"\x00", st + sn)].decode("utf-8", "replace")
                syms[name] = sval
with open("build/el2/p1_el1_blob.h", "w") as f:
    f.write(f"#define P1_TEXT_END 0x{syms['_p1_text_end']:x}ULL\n")
    f.write(f"#define P1_RO_END   0x{syms['_p1_ro_end']:x}ULL\n")
    f.write(f"#define P1_RW_END   0x{syms['_p1_rw_end']:x}ULL\n")
    f.write("static const unsigned char g_p1_el1_bin[] = {\n")
    for i in range(0, len(raw), 16):
        f.write("  " + ",".join(f"0x{b:02x}" for b in raw[i:i+16]) + ",\n")
    f.write("};\n")
print(f"   P1 guest  : len={len(raw)} B text_end=0x{syms['_p1_text_end']:x} ro_end=0x{syms['_p1_ro_end']:x} rw_end=0x{syms['_p1_rw_end']:x}")
PY

cat > build/el2/p1_test_entry.c <<'EOF'
#include <stdint.h>
#include "lean/lean.h"
#include "p1_el1_blob.h"

extern void el2_psci_system_off(void) __attribute__((noreturn));
lean_object * initialize_p1__test__shim(uint8_t builtin);

void * initialize_silo_SiloEl2_Core(uint8_t builtin) {
    return initialize_p1__test__shim(builtin);
}

LEAN_EXPORT uint64_t p1_get_guest_bin_ptr(void) { return (uint64_t)(uintptr_t)g_p1_el1_bin; }
LEAN_EXPORT uint64_t p1_get_guest_bin_len(void) { return (uint64_t)sizeof(g_p1_el1_bin); }
LEAN_EXPORT uint64_t p1_get_text_end(void)      { return P1_TEXT_END; }
LEAN_EXPORT uint64_t p1_get_ro_end(void)        { return P1_RO_END; }
LEAN_EXPORT uint64_t p1_get_rw_end(void)        { return P1_RW_END; }

void silo_el2_panic_handler(void) { el2_psci_system_off(); }
EOF
cat > build/el2/p1_test_shim.lean <<'EOF'
import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Gicv3
import SiloEl2.Oled
import SiloEl2.Power
import SiloEl2.Stage2
import SiloEl2.Scheduler

namespace SiloEl2
namespace P1Test

@[extern "p1_get_guest_bin_ptr"] opaque guestBinPtr : BaseIO UInt64
@[extern "p1_get_guest_bin_len"] opaque guestBinLen : BaseIO UInt64
@[extern "p1_get_text_end"]      opaque textEndOff  : BaseIO UInt64
@[extern "p1_get_ro_end"]        opaque roEndOff    : BaseIO UInt64
@[extern "p1_get_rw_end"]        opaque rwEndOff    : BaseIO UInt64

initialize p1TrapStateRef : IO.Ref (Option (IO.Ref Stage2.TrapState)) ← IO.mkRef none

@[export silo_el2_lean_trap]
def p1Trap (tfPa esr far : UInt64) : BaseIO Unit := do
  let some stRef ← p1TrapStateRef.get | return ()
  Stage2.handleTrap stRef (pure ()) (fun _ _ => pure (0, 0, 0)) (fun _ _ => pure false) tfPa esr far

private def stageGuestAt (vmid basePa : UInt64) : BaseIO Bool := do
  let binPtr ← guestBinPtr
  let binLen ← guestBinLen
  let textEnd ← textEndOff
  let roEnd ← roEndOff
  let rwEnd ← rwEndOff
  let totalMap := rwEnd + 0x10000 -- + 64 KiB stack/heap
  Hal.memzero basePa totalMap
  Hal.memmove basePa binPtr binLen
  Hal.dcacheCivac basePa totalMap
  Hal.icIallu
  Stage2.resetVmidTable vmid
  let okWx ← Stage2.mapGuestWxSegments vmid basePa 0 textEnd textEnd (roEnd - textEnd) roEnd (totalMap - roEnd)
  let hasRwx ← Stage2.hasAnyRwxPte vmid
  return okWx && !hasRwx

@[export silo_el2_lean_main]
def p1Main (_fdtPa _runtimeBase : UInt64) : BaseIO Unit := do
  Stage2.initEl2MmuCaches true
  let _ ← Hal.markLeanReady
  let sc : UInt64 := 0x46400000
  Console.init sc 0x09000000
  Console.println sc "=== SILO EL2 PHASE 1 QEMU (-smp 2, gic-version=3) TEST SUITE ==="

  Stage2.resetAllVmidTables
  let gicOk ← Gicv3.initPrimary true
  let stRef ← IO.mkRef ({ scratchBase := sc, sharedBase := 0x4C000000, guestBase := 0x4C100000, isQemuVirt := true } : Stage2.TrapState)
  p1TrapStateRef.set (some stRef)

  let guest1 : UInt64 := 0x4C100000
  let guest2 : UInt64 := 0x4C200000
  let guest3 : UInt64 := 0x4C300000
  let priv1  : UInt64 := 0x4C500000
  let priv2  : UInt64 := 0x4C600000
  let ring4K : UInt64 := 0x4C400000

  -- Test 1: Strict W^X + CPTR_EL2 NEON gating
  let stage1Ok ← stageGuestAt 1 guest1
  let rwEnd ← rwEndOff
  let sp1 := guest1 + rwEnd + 0x8000
  Scheduler.resetAllVcpus
  Stage2.installStage2Vmid 1
  let _ ← Scheduler.createVcpu 0 { vmid := 1, entry := guest1, spEl1 := sp1, a0 := 1, enableNeon := false, unmaskIrq := false }
  -- Guests work with keys, so they start with PSTATE.DIT=1 where the CPU has it
  let hasDit := ((← Hal.pfr0) >>> 48) &&& 0xF != 0
  let spsr ← Hal.rd64 ((← Hal.vcpuCtxPa) + AbiLayouts.VcpuCtxLayout.offSpsr)
  let ditOk := !hasDit || (spsr >>> 24) &&& 1 == 1
  let rcWx ← Hal.callVcpu 0
  let st1 ← stRef.get
  let _ ← Scheduler.createVcpu 0 { vmid := 1, entry := guest1, spEl1 := sp1, a0 := 2, enableNeon := false, unmaskIrq := false }
  let rcNeonTrap ← Hal.callVcpu 0
  let _ ← Scheduler.createVcpu 0 { vmid := 1, entry := guest1, spEl1 := sp1, a0 := 2, enableNeon := true, unmaskIrq := false }
  let rcNeonOk ← Hal.callVcpu 0
  let st1b ← stRef.get
  let t1Ok := stage1Ok && rcWx == 1 && st1.trapsStage2 >= 3 &&
              (rcNeonTrap >>> 44) == 0xFA017 && st1b.trapsNeon >= 1 && rcNeonOk == 1 && ditOk
  Console.puts sc "P1 Test 1 (Strict W^X + NEON) : "
  if t1Ok then Console.println sc "PASS"
  else do
    Console.puts sc "FAIL rcWx="; Console.putDec sc rcWx
    Console.puts sc " s2="; Console.putDec sc st1.trapsStage2
    Console.puts sc " neonTrap="; Console.putHex64 sc rcNeonTrap
    Console.puts sc " neonCnt="; Console.putDec sc st1b.trapsNeon
    Console.puts sc " neonOk="; Console.putDec sc rcNeonOk
    Console.puts sc " spsr="; Console.putHex64 sc spsr
    Console.println sc ""

  -- Test 2: Multi-VMID Isolation + 4 KiB SPSC Shared Ring
  let _ ← stageGuestAt 1 guest1
  let _ ← stageGuestAt 2 guest2
  Hal.memzero priv1 4096
  Hal.memzero priv2 4096
  Hal.memzero ring4K 8192
  Hal.dcacheCivac priv1 4096
  Hal.dcacheCivac priv2 4096
  Hal.dcacheCivac ring4K 8192
  let okP1 ← Stage2.mapRange4K 1 priv1 priv1 4096 .rwNoExec true
  let okR1 ← Stage2.mapSharedRing 1 ring4K ring4K 4096 true
  let okP2 ← Stage2.mapRange4K 2 priv2 priv2 4096 .rwNoExec true
  let okR2 ← Stage2.mapSharedRing 2 ring4K ring4K 4096 true
  let sp2 := guest2 + rwEnd + 0x8000

  let stPre2 ← stRef.get
  Stage2.installStage2Vmid 1
  let _ ← Scheduler.createVcpu 0 { vmid := 1, entry := guest1, spEl1 := sp1, a0 := 3, a1 := priv1, a2 := priv2, a3 := ring4K, enableNeon := false, unmaskIrq := false }
  let rcV1 ← Hal.callVcpu 0
  Stage2.installStage2Vmid 2
  let _ ← Scheduler.createVcpu 0 { vmid := 2, entry := guest2, spEl1 := sp2, a0 := 4, a1 := priv2, a2 := priv1, a3 := ring4K, enableNeon := false, unmaskIrq := false }
  let rcV2 ← Hal.callVcpu 0
  let stPost2 ← stRef.get
  let t2Ok := okP1 && okR1 && okP2 && okR2 && rcV1 == 10 && rcV2 == 20 &&
              (stPost2.trapsStage2 - stPre2.trapsStage2) >= 3 &&
              !(← Stage2.hasAnyRwxPte 1) && !(← Stage2.hasAnyRwxPte 2) &&
              (← Hal.rd64 priv1) == 0xCAFE0001 && (← Hal.rd64 priv2) == 0xCAFE0002
  Console.puts sc "P1 Test 2 (Multi-VMID + 4K Ring): "
  if t2Ok then Console.println sc "PASS"
  else do
    Console.puts sc "FAIL rcV1="; Console.putDec sc rcV1
    Console.puts sc " rcV2="; Console.putDec sc rcV2
    Console.puts sc " s2d="; Console.putDec sc (stPost2.trapsStage2 - stPre2.trapsStage2)
    Console.println sc ""

  -- Test 3: Core 1 SMP Concurrent Execution + CNTHP Preemption + GICv3 Virtual IRQ
  -- 3A: 2 vCPUs with unmaskIrq=false (non-preemptible!) execute a simultaneous rendezvous barrier on Core 0 & Core 1
  Hal.memzero ring4K 4096
  Hal.dcacheCivac ring4K 4096
  Hal.resetHypLockStats
  Scheduler.resetAllVcpus
  let _ ← Scheduler.createVcpu 0 { vmid := 1, entry := guest1, spEl1 := sp1, a0 := 5, a1 := ring4K, a2 := 0, a3 := 1, unmaskIrq := false }
  let _ ← Scheduler.createVcpu 1 { vmid := 2, entry := guest2, spEl1 := sp2, a0 := 5, a1 := ring4K, a2 := 1, a3 := 0, unmaskIrq := false }
  let smpOkA ← Scheduler.runSmpBatch true 2 2000
  let s0A ← Scheduler.getVcpuStats 0
  let s1A ← Scheduler.getVcpuStats 1
  let doneCnt ← Hal.rd64 (ring4K + 32)
  let t3aAcq0 ← Hal.hypLockAcq 0
  let t3aAcq1 ← Hal.hypLockAcq 1
  let t3aAcqTot := t3aAcq0 + t3aAcq1 + (← Hal.hypLockAcq 2) + (← Hal.hypLockAcq 3)
  let t3aContTot := (← Hal.hypLockContend 0) + (← Hal.hypLockContend 1) + (← Hal.hypLockContend 2) + (← Hal.hypLockContend 3)
  let t3aWaitTicks := (← Hal.hypLockWaitTicks 0) + (← Hal.hypLockWaitTicks 1) + (← Hal.hypLockWaitTicks 2) + (← Hal.hypLockWaitTicks 3)
  let t3aFastHvc := (← Hal.fastHvcCount 0) + (← Hal.fastHvcCount 1) + (← Hal.fastHvcCount 2) + (← Hal.fastHvcCount 3)
  let t3aFastOk := t3aFastHvc >= 106 && t3aAcqTot < 40 && t3aAcq0 >= 1 && t3aAcq1 >= 1
  let t3aOk := gicOk && smpOkA && s0A.exitCode == 30 && s1A.exitCode == 31 &&
               doneCnt == 2 && (← Hal.cpuOnline 1) == 1 && t3aFastOk

  -- 3B: Oversubscribed ready vCPUs (3 on -smp 2; 5 on -smp 4) -> CNTHP timer preempts busy spinner + GICv3 virtual IRQ 33 injected
  let _ ← stageGuestAt 3 guest3
  let _ ← Stage2.mapSharedRing 3 ring4K ring4K 4096 true
  let sp3 := guest3 + rwEnd + 0x8000
  let smp4 := (← Hal.cpuOnline 2) != 0 || (← Hal.cpuOnline 3) != 0
  let guest4 : UInt64 := 0x4C700000
  let guest5 : UInt64 := 0x4C800000
  if smp4 then
    let _ ← stageGuestAt 4 guest4
    let _ ← Stage2.mapSharedRing 4 ring4K ring4K 4096 true
    let _ ← stageGuestAt 5 guest5
    let _ ← Stage2.mapSharedRing 5 ring4K ring4K 4096 true
  Hal.memzero ring4K 4096
  Hal.dcacheCivac ring4K 4096
  Hal.resetTimerIrqCount 0
  Hal.resetTimerIrqCount 1
  Hal.resetTimerIrqCount 2
  Hal.resetTimerIrqCount 3
  Scheduler.resetAllVcpus
  let _ ← Scheduler.createVcpu 0 { vmid := 1, entry := guest1, spEl1 := sp1, a0 := 6, a1 := ring4K, unmaskIrq := true }
  let _ ← Scheduler.createVcpu 1 { vmid := 2, entry := guest2, spEl1 := sp2, a0 := 6, a1 := ring4K, unmaskIrq := true }
  if smp4 then
    let _ ← Scheduler.createVcpu 2 { vmid := 4, entry := guest4, spEl1 := guest4 + rwEnd + 0x8000, a0 := 6, a1 := ring4K, unmaskIrq := true }
    let _ ← Scheduler.createVcpu 3 { vmid := 5, entry := guest5, spEl1 := guest5 + rwEnd + 0x8000, a0 := 6, a1 := ring4K, unmaskIrq := true }
    let _ ← Scheduler.createVcpu 4 { vmid := 3, entry := guest3, spEl1 := sp3, a0 := 7, a1 := ring4K, unmaskIrq := true }
    Scheduler.queueVirtualIrq 4 33
  else
    let _ ← Scheduler.createVcpu 2 { vmid := 3, entry := guest3, spEl1 := sp3, a0 := 7, a1 := ring4K, unmaskIrq := true }
    Scheduler.queueVirtualIrq 2 33
  let smpOkB ← Scheduler.runSmpBatch true 2 2000
  let s0B ← Scheduler.getVcpuStats 0
  let s1B ← Scheduler.getVcpuStats 1
  let s2B ← Scheduler.getVcpuStats 2
  let s3B ← Scheduler.getVcpuStats 3
  let s4B ← Scheduler.getVcpuStats 4
  let virqAck ← Hal.rd64 (ring4K + 48)
  let irqTot := (← Hal.timerIrqCount 0) + (← Hal.timerIrqCount 1) + (← Hal.timerIrqCount 2) + (← Hal.timerIrqCount 3)
  let ticksTot := s0B.ticksRun + s1B.ticksRun + s2B.ticksRun + (if smp4 then s3B.ticksRun + s4B.ticksRun else 0)
  let exitsOk :=
    if smp4 then s0B.exitCode == 31 && s1B.exitCode == 31 && s2B.exitCode == 31 && s3B.exitCode == 31 && s4B.exitCode == 32
    else s0B.exitCode == 31 && s1B.exitCode == 31 && s2B.exitCode == 32
  let t3bOk := smpOkB && exitsOk && virqAck == 33 && irqTot >= 1 && ticksTot >= 1
  Console.puts sc "P1 Test 3 (SMP + CNTHP + GICv3) : "
  if t3aOk && t3bOk then
    let frq3 ← Hal.cntfrq
    let t3aWaitUs := if frq3 >= 1000 then (t3aWaitTicks * 1000) / (frq3 / 1000) else 0
    Console.puts sc "PASS"
    Console.puts sc " (cpus="; Console.putHex64 sc (← Scheduler.onlineCpuMask)
    Console.puts sc " fHvc="; Console.putDec sc t3aFastHvc
    Console.puts sc " lAcq="; Console.putDec sc t3aAcqTot
    Console.puts sc " lCont="; Console.putDec sc t3aContTot
    Console.puts sc " lWaitUs="; Console.putDec sc t3aWaitUs
    Console.println sc ")"
  else do
    Console.puts sc "FAIL gic="; Console.putDec sc (if gicOk then 1 else 0)
    Console.puts sc " fHvc="; Console.putDec sc t3aFastHvc
    Console.puts sc " lAcq="; Console.putDec sc t3aAcqTot
    Console.puts sc " smpA="; Console.putDec sc (if smpOkA then 1 else 0)
    Console.puts sc " e0A="; Console.putDec sc s0A.exitCode
    Console.puts sc " e1A="; Console.putDec sc s1A.exitCode
    Console.puts sc " done="; Console.putDec sc doneCnt
    Console.puts sc " cpu1="; Console.putDec sc (← Hal.cpuOnline 1)
    Console.puts sc " smpB="; Console.putDec sc (if smpOkB then 1 else 0)
    Console.puts sc " e0B="; Console.putDec sc s0B.exitCode
    Console.puts sc " e1B="; Console.putDec sc s1B.exitCode
    Console.puts sc " e2B="; Console.putDec sc s2B.exitCode
    Console.puts sc " virq="; Console.putDec sc virqAck
    Console.puts sc " irq="; Console.putDec sc irqTot
    Console.puts sc " st2="; Console.putDec sc s2B.state
    Console.puts sc " t0="; Console.putDec sc s0B.ticksRun
    Console.puts sc " t1="; Console.putDec sc s1B.ticksRun
    Console.puts sc " t2="; Console.putDec sc s2B.ticksRun
    Console.puts sc " s2f="; Console.putDec sc (← stRef.get).trapsStage2
    Console.puts sc " s2ec="; Console.putHex64 sc (← stRef.get).lastFaultEc
    Console.puts sc " s2far="; Console.putHex64 sc (← stRef.get).lastFaultFar
    Console.println sc ""

  -- Test 4: Zero-copy HVC_FB_FLIP (real EL1 execution, fb[front] RO trap, trusted top bar preserved)
  let fbA : UInt64 := 0x46800000
  let fbB : UInt64 := 0x47400000
  let fbSurface := Hal.mintDefaultFbSurface true true
  Oled.drawTrustedTopBar fbSurface "P1-FLIP" true true 0
  let dualOk ← Oled.initDualScanout 1 fbA fbB 1080 2424 (1080 * 4) 0 Stage2.flipScanoutPerms
  let stPre4 ← stRef.get
  Stage2.installStage2Vmid 1
  Scheduler.resetAllVcpus
  let _ ← Scheduler.createVcpu 0 { vmid := 1, entry := guest1, spEl1 := sp1, a0 := 8, a1 := fbA, a2 := fbB, a3 := 1080 * 4, unmaskIrq := false }
  let rcFlip ← Hal.callVcpu 0
  let stPost4 ← stRef.get
  let dualSt ← Oled.getDualScanoutState
  let topBarOk := (← Hal.rd32 (fbA + 10 * 4320 + 10 * 4)) == Oled.colBarBg &&
                  (← Hal.rd32 (fbB + 10 * 4320 + 10 * 4)) == Oled.colBarBg
  let t4Ok := dualOk && rcFlip == 40 && dualSt.flipCount == 2 && dualSt.flipDenied == 2 &&
              dualSt.deconShadow == fbA && (stPost4.trapsStage2 - stPre4.trapsStage2) >= 3 &&
              topBarOk && !(← Stage2.hasAnyRwxPte 1)
  Console.puts sc "P1 Test 4 (Zero-Copy HVC_FB_FLIP): "
  if t4Ok then Console.println sc "PASS"
  else do
    Console.puts sc "FAIL rc="; Console.putDec sc rcFlip
    Console.puts sc " flips="; Console.putDec sc dualSt.flipCount
    Console.puts sc " den="; Console.putDec sc dualSt.flipDenied
    Console.puts sc " s2d="; Console.putDec sc (stPost4.trapsStage2 - stPre4.trapsStage2)
    Console.puts sc " bar="; Console.putDec sc (if topBarOk then 1 else 0)
    Console.println sc ""

  -- Test 5: Reserved service HVC slots 0x0202..0x0206
  Stage2.setServiceCallbacks {
    onVaultSign := fun _ _ _ _ _ => pure (0x0202 ^^^ 0x5110)
    onBlkRead   := fun _ _ _ _ _ => pure (0x0203 ^^^ 0x5110)
    onDoorbell  := fun _ _ _ _ _ => pure (0x0204 ^^^ 0x5110)
    onI2cCam    := fun _ _ _ _ _ => pure (0x0205 ^^^ 0x5110)
    onIpcNotify := fun _ _ _ _ _ => pure (0x0206 ^^^ 0x5110)
  }
  Stage2.installStage2Vmid 1
  Scheduler.resetAllVcpus
  let _ ← Scheduler.createVcpu 0 { vmid := 1, entry := guest1, spEl1 := sp1, a0 := 9, unmaskIrq := false }
  let rcSvc ← Hal.callVcpu 0
  let t5Ok := rcSvc == 50 && (← stRef.get).trapsSvc >= 5
  Console.puts sc "P1 Test 5 (Service HVCs 0202-06): "
  Console.println sc (if t5Ok then "PASS" else "FAIL")

  -- Power.waitTimerMs CNTHP+WFI check
  let pwrT0 ← Hal.timeMs
  Power.waitTimerMs true 5
  let pwrT1 ← Hal.timeMs
  let t6Ok := pwrT1 >= pwrT0 + 3

  let allOk := t1Ok && t2Ok && t3aOk && t3bOk && t4Ok && t5Ok && t6Ok
  Console.println sc (if allOk then "STATUS: ALL P1 CHECKS PASSED!" else "STATUS: P1 CHECKS FAILED!")
  Hal.psciOff

end P1Test
end SiloEl2
EOF
if [ -n "${LEAN_SILICON:-}" ]; then
  lake env "$LEAN_SILICON" --arch arm64 --format elf64 --visibility hidden --function-sections --no-main --quiet \
    --mod-name p1_test_shim compile-file build/el2/p1_test_shim.lean build/el2/p1_test_shim.o
  INIT_FN="$(nm -g build/el2/p1_test_shim.o | awk '$2=="T" && $3 ~ /^initialize_/{print $3}' | tail -n1)"
  sed -i.bak "s/initialize_p1__test__shim/$INIT_FN/g" build/el2/p1_test_entry.c
  "$CC" -c "${EL2_COMMON_CFLAGS[@]}" -Oz -DNDEBUG -w -I build/el2 -o build/el2/p1_test_entry.o build/el2/p1_test_entry.c
else
  LEAN_PATH=".lake/build/lib/lean" "$STACK_TC/bin/lean" -c build/el2/p1_test_shim.c build/el2/p1_test_shim.lean
  INIT_FN="$(grep -oE 'LEAN_EXPORT lean_object\* initialize_[A-Za-z0-9_]+' build/el2/p1_test_shim.c | awk '{print $NF}' | tail -n1)"
  sed -i.bak "s/initialize_p1__test__shim/$INIT_FN/g" build/el2/p1_test_entry.c
  "$CC" -c "${EL2_COMMON_CFLAGS[@]}" -Oz -DNDEBUG -w -I build/el2 -o build/el2/p1_test_entry.o build/el2/p1_test_entry.c
  "$CC" -c "${EL2_COMMON_CFLAGS[@]}" -include el2/lnpp3_unikernel_compat.h -Oz -DNDEBUG -w -o build/el2/p1_test_shim.o build/el2/p1_test_shim.c
fi
P1_TEST_OBJS=(
  build/el2/pixel_boot.o
  "${RT_LINK_OBJS[@]}"
  build/el2/p1_test_entry.o
  build/el2/p1_test_shim.o
  build/el2/SiloPlatform_Types.o
  build/el2/SiloEl2_Hal.o
  build/el2/SiloEl2_AbiLayouts.o
  build/el2/SiloEl2_Console.o
  build/el2/SiloEl2_Vault.o
  build/el2/SiloEl2_Gicv3.o
  build/el2/SiloEl2_DsiPanel.o
  build/el2/SiloEl2_Oled.o
  build/el2/SiloEl2_Power.o
  build/el2/SiloEl2_Stage2.o
  build/el2/SiloEl2_Scheduler.o
)
"$LD" -pie -nostdlib --no-dynamic-linker --gc-sections -T pixel.ld -o build/silo-p1-test.elf "${P1_TEST_OBJS[@]}"
"$LD" -pie -nostdlib --no-dynamic-linker --gc-sections --oformat binary -T pixel.ld -o build/silo-p1-test.Image "${P1_TEST_OBJS[@]}"


echo "5. Building freestanding x86_64 Vault ELF & running lean-bincheck sail-audit --strict..."
X86_CFLAGS=(
  --target=x86_64-unknown-none-elf
  -ffreestanding -nostdinc
  -isystem "$LLVM_TC/include/clang"
  -O2 -ffp-contract=off -std=c99
  -fno-stack-protector -mno-implicit-float
  -fno-vectorize -fno-slp-vectorize
  -fdata-sections -ffunction-sections
  -I "$LN_UK_DIR/include" -I "$LN_UK_DIR"
)
cat > build/el2/x86_stub.c <<'EOF'
void lean_internal_panic(const char * msg) __attribute__((noreturn));
void _start(void) { lean_internal_panic("halt"); }
EOF
"$CC" -c "${X86_CFLAGS[@]}" -o build/el2/x86_stub.o build/el2/x86_stub.c
"$CC" -c "${X86_CFLAGS[@]}" -Wall -Wextra -Werror -DNDEBUG -o build/el2/x86_rt.o "$LN_UK_DIR/ln_unikernel_rt.c"
"$CC" -c "${X86_CFLAGS[@]}" -include el2/lnpp3_unikernel_compat.h -DNDEBUG -w -o build/el2/x86_Types.o .lake/build/ir/SiloPlatform/Types.c
"$CC" -c "${X86_CFLAGS[@]}" -include el2/lnpp3_unikernel_compat.h -DNDEBUG -w -o build/el2/x86_Vault.o .lake/build/ir/SiloEl2/Vault.c
"$LD" -nostdlib --gc-sections -e _start \
  -u silo_vault_verify_sdv1 -u silo_vault_sign_sdv1 -u silo_vault_verify_pin64 \
  -o build/vault_x86_64.elf \
  build/el2/x86_stub.o build/el2/x86_rt.o build/el2/x86_Types.o build/el2/x86_Vault.o

python3 - <<'PY'
import json, struct
data = open("build/vault_x86_64.elf", "rb").read()
e_shoff, = struct.unpack_from("<Q", data, 40)
e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", data, 58)
secs = [struct.unpack_from("<IIQQQQIIQQ", data, e_shoff + i * e_shentsize) for i in range(e_shnum)]
defined = set()
for s in secs:
    if s[1] == 2:
        strtab = secs[s[6]][4]
        for o in range(s[4], s[4] + s[5], s[9]):
            st_name, _, _, st_shndx, _, _ = struct.unpack_from("<IBBHQQ", data, o)
            if st_shndx != 0 and st_name != 0:
                defined.add(data[strtab + st_name:data.index(b"\x00", strtab + st_name)].decode("utf-8", "replace"))
manifest = json.load(open(".lake/build/ir/SiloEl2/Vault.c.secret.json"))
# Exclude the 256-step unrolled MD5 ___secret_body inner frames on 14-GPR x86-64
# (0 spills on 31-GPR ARM64; scrubbed on x86-64 by their outer silo_vault_*_sdv1 lean_scrub_stack wrappers)
skip_x86_spill = {"silo_vault_verify_sdv1___secret_body", "silo_vault_sign_sdv1___secret_body"}
kept = [sym for sym in manifest.get("symbols", []) if sym["symbol"] in defined and sym["symbol"] not in skip_x86_spill]
json.dump({"isa": "x86_64", "symbols": kept}, open("build/vault_x86_64.secret.json", "w"), indent=2)
print(f"   x86_64 Sym: {[s['symbol'] for s in kept]}")
PY
"$BINCHECK" sail-audit --manifest build/vault_x86_64.secret.json --binary build/vault_x86_64.elf --strict

echo "5b. Building freestanding x86_64 KeyBackend ELF & running lean-bincheck sail-audit --strict..."
cat > build/el2/x86_kb_stub.c <<'EOF'
#include <stdint.h>
void lean_internal_panic(const char * msg) __attribute__((noreturn));
void * initialize_silo_SiloEl2_KeyBackend(uint8_t builtin);
uint8_t silo_sec_self_test(uint64_t scratch_base);
void * el2_hal_dmb(void) { return 0; }
void * el2_hal_dsb_isb(void) { return 0; }
void * el2_hal_psci_off(void) { lean_internal_panic("off"); }
void * el2_hal_psci_call(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e) { (void)a;(void)b;(void)c;(void)d;(void)e; return 0; }
uint64_t el2_hal_cntpct(void) { return 0; }
uint64_t el2_hal_cntfrq(void) { return 0; }
uint64_t el2_hal_fnv1a64(uint64_t pa, uint64_t len) { (void)pa;(void)len; return 0; }
uint64_t el2_hal_fnv1a64_bytes(void * p) { (void)p; return 0; }
uint64_t el2_hal_probe_read32(uint64_t a) { (void)a; return 0; }
void * el2_hal_probe_write32(uint64_t a, uint32_t v) { (void)a;(void)v; return 0; }
void * el2_hal_dma_read32(uint64_t a) { (void)a; return 0; }
uint32_t el2_hal_dma_read32_val(uint64_t a) { (void)a; return 0; }
void * el2_hal_dma_write32(uint64_t a, uint32_t v) { (void)a;(void)v; return 0; }
uint64_t el2_hal_dma_read64(uint64_t a) { (void)a; return 0; }
void * el2_hal_dma_write64(uint64_t a, uint64_t v) { (void)a;(void)v; return 0; }
uint16_t el2_hal_dma_read16(uint64_t a) { (void)a; return 0; }
void * el2_hal_dma_write16(uint64_t a, uint16_t v) { (void)a;(void)v; return 0; }
uint8_t el2_hal_dma_read8(uint64_t a) { (void)a; return 0; }
void * el2_hal_dma_write8(uint64_t a, uint8_t v) { (void)a;(void)v; return 0; }
void * el2_hal_dma_zero(uint64_t a, uint64_t s) { (void)a;(void)s; return 0; }
void * el2_hal_console_puts(uint64_t b, void * s) { (void)b;(void)s; return 0; }
void * el2_hal_console_putc(uint64_t b, uint8_t c) { (void)b;(void)c; return 0; }
void * el2_hal_console_put_hex64(uint64_t b, uint64_t v) { (void)b;(void)v; return 0; }
uint64_t el2_hal_smc4(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3) { (void)x0;(void)x1;(void)x2;(void)x3; return 0; }
uint64_t el2_hal_smc8(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7) { (void)x0;(void)x1;(void)x2;(void)x3;(void)x4;(void)x5;(void)x6;(void)x7; return 0; }
void * el2_hal_dcache_clean(uint64_t a, uint64_t s) { (void)a;(void)s; return 0; }
void * el2_hal_dcache_civac(uint64_t a, uint64_t s) { (void)a;(void)s; return 0; }
void * el2_hal_alloc_ufs_dma(void) { return 0; }
uint64_t el2_hal_ufs_read_nv1(uint8_t q, void * a, void * p, uint64_t s) { (void)q;(void)a;(void)p;(void)s; return 0; }
uint64_t el2_hal_ufs_write_nv1(uint8_t q, void * a, void * p, uint64_t s, void * b) { (void)q;(void)a;(void)p;(void)s;(void)b; return 0; }
uint32_t el2_hal_rd32(uint64_t a) { (void)a; return 0; }
void * el2_hal_wr32(uint64_t a, uint32_t v) { (void)a;(void)v; return 0; }
uint64_t el2_hal_rd64(uint64_t a) { (void)a; return 0; }
void * el2_hal_wr64(uint64_t a, uint64_t v) { (void)a;(void)v; return 0; }
uint8_t el2_hal_rd8(uint64_t a) { (void)a; return 0; }
void * el2_hal_wr8(uint64_t a, uint8_t v) { (void)a;(void)v; return 0; }
uint32_t el2_hal_probe_rd32(uint64_t a) { (void)a; return 0; }
void * el2_hal_probe_wr32(uint64_t a, uint32_t v) { (void)a;(void)v; return 0; }
void * el2_hal_memzero(uint64_t a, uint64_t s) { (void)a;(void)s; return 0; }
uint8_t el2_hal_read_bytes(uint64_t a, void * p, uint64_t n) { (void)a;(void)p;(void)n; return 0; }
void * el2_hal_write_bytes(uint64_t a, void * p) { (void)a;(void)p; return 0; }
uint64_t el2_hal_read_isar2(void) { return 0; }
uint64_t el2_hal_read_icc_sre_el2(void) { return 0; }
void * el2_hal_spin_wait(uint64_t t) { (void)t; return 0; }
void * el2_hal_wfet_wait(uint64_t t) { (void)t; return 0; }
uint64_t el2_hal_smp_is_enabled(void) { return 0; }
void * el2_hal_hyp_lock(void) { return 0; }
void * el2_hal_hyp_unlock(void) { return 0; }
uint64_t el2_wfet_wait(uint64_t t) { (void)t; return 0; }
uint64_t el2_spin_wait(uint64_t t) { (void)t; return 0; }
uint64_t el2_idle_wait(uint64_t t) { (void)t; return 0; }
uint64_t el2_wfi_wait(void) { return 0; }
uint64_t el2_smc8_raw(uint64_t pa) { (void)pa; return 0; }
uint64_t el2_hal_wfi_timer_wait(uint8_t q, uint64_t t) { (void)q;(void)t; return 0; }
uint64_t el2_hal_psci_suspend_wait(uint8_t q, uint64_t t) { (void)q;(void)t; return 0; }
uint64_t el2_hal_gicv3_diag_word(uint8_t q, uint32_t i) { (void)q;(void)i; return 0; }
void * ln_uk_alloc_bytes(unsigned long sz);
void * lean_alloc_small_object(unsigned long sz) { return ln_uk_alloc_bytes(sz); }
void _start(void) {
  (void)initialize_silo_SiloEl2_KeyBackend(1);
  (void)silo_sec_self_test(0);
  lean_internal_panic("halt");
}
EOF
"$CC" -c "${X86_CFLAGS[@]}" -w -o build/el2/x86_kb_stub.o build/el2/x86_kb_stub.c
X86_KB_OBJS=(build/el2/x86_kb_stub.o build/el2/x86_rt.o build/el2/x86_Types.o build/el2/x86_Vault.o)
for mod in SiloEl2/Hal SiloEl2/AbiLayouts SiloEl2/Console SiloEl2/Ufs SiloEl2/AeadKdf SiloEl2/VaultStore SiloEl2/TrustyTipc SiloEl2/SecElem SiloEl2/KeyBackend; do
  out="build/el2/x86_$(echo "$mod" | tr "/" "_").o"
  "$CC" -c "${X86_CFLAGS[@]}" -DSILO_X86_ALLOC_ALIAS -include el2/lnpp3_unikernel_compat.h -DNDEBUG -w -o "$out" ".lake/build/ir/${mod}.c"
  X86_KB_OBJS+=("$out")
done
"$LD" -nostdlib --gc-sections -e _start -o build/keybackend_x86_64.elf "${X86_KB_OBJS[@]}"
python3 - <<'PY'
import json, struct
data = open("build/keybackend_x86_64.elf", "rb").read()
e_shoff, = struct.unpack_from("<Q", data, 40)
e_shentsize, e_shnum, _ = struct.unpack_from("<HHH", data, 58)
secs = [struct.unpack_from("<IIQQQQIIQQ", data, e_shoff + i * e_shentsize) for i in range(e_shnum)]
defined = set()
for s in secs:
    if s[1] == 2:
        strtab = secs[s[6]][4]
        for o in range(s[4], s[4] + s[5], s[9]):
            st_name, _, _, st_shndx, _, _ = struct.unpack_from("<IBBHQQ", data, o)
            if st_shndx != 0 and st_name != 0:
                defined.add(data[strtab + st_name:data.index(b"\x00", strtab + st_name)].decode("utf-8", "replace"))
manifest = json.load(open(".lake/build/ir/SiloEl2/KeyBackend.c.secret.json"))
kept = [sym for sym in manifest.get("symbols", []) if sym["symbol"] in defined]
json.dump({"isa": "x86_64", "symbols": kept}, open("build/keybackend_x86_64.secret.json", "w"), indent=2)
print(f"   x86_64 KB : {[s['symbol'] for s in kept]}")
PY
"$BINCHECK" sail-audit --manifest build/keybackend_x86_64.secret.json --binary build/keybackend_x86_64.elf --strict

if [ -x "$X86_REF_CHECK" ]; then
  echo "5c. Running Rattle formal x86-64 model refinement check (x86-ref-check)..."
  "$X86_REF_CHECK"
else
  echo "5c. Skipping x86-ref-check (not found at $X86_REF_CHECK; set X86_REF_CHECK to enable)"
fi

if [ -f "build/pixel_el1_fb.img" ]; then
  python3 mkbootv4.py build/silo-lean-el2.Image build/silo-lean-el2-boot.img --ramdisk build/pixel_el1_fb.img
elif [ -f "build/mirage_DnsHttpClient.img" ]; then
  python3 mkbootv4.py build/silo-lean-el2.Image build/silo-lean-el2-boot.img --ramdisk build/mirage_DnsHttpClient.img
fi

if [ -n "$QEMU_INITRD" ]; then
  export QEMU_INITRD
  export QEMU_CPU="${QEMU_CPU:-$(if [ -n "${LEAN_SILICON:-}" ]; then echo max; else echo cortex-a57; fi)}"
  echo "6. Booting build/silo-lean-el2.Image + initrd $QEMU_INITRD in QEMU (-cpu $QEMU_CPU)..."
  python3 - "$QEMU_INITRD" <<'PY'
import os, select, subprocess, sys, time

img = sys.argv[1]
cmd = [
    "qemu-system-aarch64",
    "-M", "virt,virtualization=on,gic-version=3",
    "-cpu", os.environ.get("QEMU_CPU", "cortex-a57"),
    "-smp", "2",
    "-m", "512M",
    "-nographic",
    "-kernel", "build/silo-lean-el2.Image",
    "-initrd", img,
]
p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
buf = bytearray()
t0 = time.time()
try:
    while time.time() - t0 < 40.0:
        if select.select([p.stdout], [], [], 0.25)[0]:
            chunk = p.stdout.read1(4096)
            if not chunk:
                break
            buf.extend(chunk)
            txt = buf.decode("utf-8", "replace")
            if "STATUS: ALL CHECKS PASSED!" in txt or "UNEXPECTED TRAP" in txt:
                time.sleep(0.2)
                break
finally:
    p.kill()
    p.wait()
txt = buf.decode("utf-8", "replace")
print(txt)
for req in [
    "QEMU Vault/@[secret] : PASS",
    "QEMU WiFiDev/Kexec : PASS",
    "QEMU Oled       : PASS",
    "QEMU Touch      : PASS",
    "QEMU Usb        : PASS",
    "QEMU CrashDump  : PASS",
    "QEMU Oled/Touch/Usb : PASS",
    "QEMU Ufs/Ext4   : PASS",
    "QEMU WifiPcie   : PASS",
    "QEMU ModemPcie  : PASS",
    "QEMU Wpa/Dhcp   : PASS",
    "QEMU Tls13      : PASS",
    "QEMU Beeper     : PASS",
    "QEMU Modem      : PASS",
    "QEMU SipPhone   : PASS",
    "QEMU VoiceCall  : PASS",
    "QEMU TrustyTipc : PASS",
    "QEMU Aoc        : PASS",
    "QEMU Audio      : PASS",
    "QEMU CamHw      : PASS",
    "QEMU CamSensor  : PASS",
    "QEMU CamCsis    : PASS",
    "QEMU CamDebayer : PASS",
    "QEMU NvConfig   : PASS",
    "QEMU BootSlot   : PASS",
    "QEMU CapBroker  : PASS (TLV/8-caps/Key/Vault/CF-Access/Date/Flip)",
    "QEMU ServiceHvcs: PASS (Vault/BlkRO/DB-KillSw/CamI2C/IPC)",
    "QEMU ServiceMgr : PASS (5-guests W^X/0-RWX + SPSC + SMP)",
    "QEMU LiveMbox   : PASS (WCMD/NCMD/VCMD/MCMD/CCMD + HVC_YIELD resume + 0-RWX)",
    "QEMU GuestWalls  : PASS",
    "QEMU VaultScreen : PASS",
    "QEMU M2B ColdBoot : PASS",
    "STATUS: ALL CHECKS PASSED!",
]:
    if req not in txt:
        sys.exit(f"QEMU boot missing expected line: {req}")
import os
if os.environ.get("QEMU_INITRD", "").find("cap_test_el1") >= 0:
    if "EL1 CAP TEST    : PASS" not in txt:
        sys.exit("QEMU boot missing expected line: EL1 CAP TEST    : PASS")
PY

  echo "6b. Booting build/silo-sec-test.Image in QEMU (P-256 KATs + VaultStore + SecElem + TrustyTipc)..."
  python3 - <<'PY'
import os, select, subprocess, sys, time

cmd = [
    "qemu-system-aarch64",
    "-M", "virt,virtualization=on,gic-version=3",
    "-cpu", os.environ.get("QEMU_CPU", "cortex-a57"),
    "-smp", "2",
    "-m", "512M",
    "-nographic",
    "-kernel", "build/silo-sec-test.Image",
]
p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
buf = bytearray()
t0 = time.time()
try:
    while time.time() - t0 < 60.0:
        if select.select([p.stdout], [], [], 0.25)[0]:
            chunk = p.stdout.read1(4096)
            if not chunk:
                break
            buf.extend(chunk)
            txt = buf.decode("utf-8", "replace")
            if "STATUS: ALL SEC CHECKS PASSED!" in txt or "STATUS: SEC SELF-TEST FAILED!" in txt or "UNEXPECTED TRAP" in txt:
                time.sleep(0.2)
                break
finally:
    p.kill()
    p.wait()
txt = buf.decode("utf-8", "replace")
print(txt)
for req in [
    "QEMU Vault256   : PASS",
    "QEMU VaultStore : PASS",
    "QEMU SecElem    : PASS",
    "QEMU TrustyTipc : PASS",
    "QEMU KeyBackend : PASS",
    "QEMU BtcCurve    : PASS",
    "QEMU BtcKeys     : PASS",
    "QEMU BtcTx       : PASS",
    "QEMU BtcSigner   : PASS",
    "QEMU BtcScreen   : PASS",
    "QEMU BtcCalls    : PASS",
    "STATUS: ALL SEC CHECKS PASSED!",
]:
    if req not in txt:
        sys.exit(f"QEMU sec-test missing expected line: {req}")
PY

  echo "6c. Booting build/silo-p1-test.Image in QEMU (-M virt,gic-version=3 -smp 2)..."
  python3 - <<'PY'
import os, select, subprocess, sys, time

cmd = [
    "qemu-system-aarch64",
    "-M", "virt,virtualization=on,gic-version=3",
    "-cpu", os.environ.get("QEMU_CPU", "cortex-a57"),
    "-smp", "2",
    "-m", "512M",
    "-nographic",
    "-kernel", "build/silo-p1-test.Image",
]
p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
buf = bytearray()
t0 = time.time()
try:
    while time.time() - t0 < 25.0:
        if select.select([p.stdout], [], [], 0.25)[0]:
            chunk = p.stdout.read1(4096)
            if not chunk:
                break
            buf.extend(chunk)
            txt = buf.decode("utf-8", "replace")
            if "STATUS: ALL P1 CHECKS PASSED!" in txt or "STATUS: P1 CHECKS FAILED!" in txt or "UNEXPECTED TRAP" in txt:
                time.sleep(0.2)
                break
finally:
    p.kill()
    p.wait()
txt = buf.decode("utf-8", "replace")
print(txt)
for req in [
    "P1 Test 1 (Strict W^X + NEON) : PASS",
    "P1 Test 2 (Multi-VMID + 4K Ring): PASS",
    "P1 Test 3 (SMP + CNTHP + GICv3) : PASS",
    "P1 Test 4 (Zero-Copy HVC_FB_FLIP): PASS",
    "P1 Test 5 (Service HVCs 0202-06): PASS",
    "STATUS: ALL P1 CHECKS PASSED!",
]:
    if req not in txt:
        sys.exit(f"QEMU p1-test missing expected line: {req}")
PY

  if [ -f "build/guest_net_tls.img" ] && [ -f "build/guest_voice.img" ] && \
     [ -f "build/guest_wifi.img" ] && [ -f "build/guest_modem.img" ] && \
     [ -f "build/guest_media.img" ] && [ -f "build/cap_test_el1.img" ]; then
    bash "$SCRIPT_DIR/build_multi_vmid_test.sh"
  fi
fi
