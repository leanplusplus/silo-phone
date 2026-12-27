#!/usr/bin/env bash
set -euo pipefail
DEV="${1:-/dev/disk14}"
PART="${DEV}s5"
MNT="/tmp/bpi_boot_mnt"
mkdir -p "$MNT"
diskutil unmountDisk "$DEV" >/dev/null 2>&1 || true
mount -t msdos "$PART" "$MNT"
trap 'umount "$MNT" >/dev/null 2>&1 || true' EXIT
rm -f "$MNT/boot_silo_once"
cat > "$MNT/uEnv.txt" <<'EOF'
# Silo EL2 auto-TFTP booti (2s timeout -> automatic fallback to Debian 6.18)
ipaddr=192.168.2.214
serverip=192.168.2.101
netmask=255.255.254.0
netretry=no
tftptimeout=1000
tftptimeoutcountmax=2
newboot=if tftp 0x44000000 silo-bpi-r4.Image ; then fatload mmc 0:5 0x45f00000 bpi-r4.dtb ; booti 0x44000000 - 0x45f00000 ; fi ; run checkrd ; run setbootconf ; run buildargs ; setenv kernel bpi-r4.itb ; run loadkernel ; bootm ${kaddr}${bootconf}
EOF
ls -la "$MNT"
sync
umount "$MNT"
diskutil eject "$DEV"
echo "DONE: boot_silo_once removed, 2s auto-TFTP uEnv.txt written, $DEV ejected!"
