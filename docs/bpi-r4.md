# Silo EL2 on Banana Pi BPI-R4 (MT7988A + MT7996 Wi-Fi 7)

Zero-Linux, Pure-Lean 4 ARM64 EL2 OS & line-rate Dual-ISP Wi-Fi 7 router appliance for the Banana Pi BPI-R4, controlled through **DeskPilot** (`SiloBoard.bpiR4`) and `tools/silo_ctl.py`.

## Build & Verification

```bash
# Build ARM64 PIE ELF64 (Zero-C lean-silicon + lean-bincheck --strict), U-Boot Image, and FIT .itb
bash tools/build_bpi_r4.sh

# Boot build/silo-bpi-r4.Image in 4-core GICv3 QEMU and run all BPI-R4 EL2 self-tests
bash tools/test_bpi_r4_qemu.sh
```

Outputs:
- `build/silo-bpi-r4.elf` — ARM64 PIE ELF64 (audited with `lean-bincheck --strict`)
- `build/silo-bpi-r4.Image` — standard 64-byte `ARM\x64` U-Boot `booti` image
- `build/silo-bpi-r4.itb` — U-Boot FIT image compiled via `dtc`

## Booting on BPI-R4 via U-Boot (UART0 USB-C `115200 8N1`)

Connect a USB-C cable from your Mac to the BPI-R4 debug console port (`/dev/cu.usbmodem*`, Holtek `HT42B534-2`) and power the board via its 12V DC barrel jack.

### Option A: TFTP `booti` (fast iteration)
```text
setenv ipaddr 192.168.77.2
setenv serverip 192.168.77.10
tftpboot 0x44000000 silo-bpi-r4.Image
booti 0x44000000 - $fdtcontroladdr
```

### Option B: Single-file U-Boot FIT (`bootm`)
```text
tftpboot 0x44000000 silo-bpi-r4.itb
bootm 0x44000000#conf-bpi-r4
```

> **BL31 TrustZone Safety**: `Stage2.initEl2MmuCaches` leaves `[0x43000000, 0x43200000)` unmapped to protect MT7988A's TF-A BL31 `no-map` region (`0x43000000..0x43050000`) and maps `[0x54000000, 0x55000000)` as Normal Non-Cacheable (`MAIR Attr2 = 0x44`) for coherent PDMAv3, WFDMA0, and PPE0/1/2 FOE rings.

## Architecture Summary

- **Dual-ISP 8 Gbps WANs (`SiloEl2/MtkEth.lean`, `SiloEl2/MtkPpe.lean`, `SiloEl2/Router.lean`)**:
  - `GDMA2` (10G SFP+0 `WAN0`) and `GDMA3` (10G SFP+1 `WAN1`) run independent ISP configs (DHCPv4, VLAN tags, MTU/MSS clamp, SNAT, DNS).
  - Established flows promote into MT7988A's 3 hardware **NETSYSv3 PPE0/1/2** engines (`0x15100000 + 0x2000/0x2400/0x2800`) + **WED0/1** (`0x15010000`) for 20+ Gbps wire-speed forwarding.
  - **3-Layer WAN Deactivation**: L1 SFP+ carrier (`< 5 ms`), L2 gateway ARP (`3` misses), L3 dual-target probes (`K = 3` both-fail hysteresis, `M = 5` anti-flap recovery). On deactivation, PPE0/1/2 FOE entries for the dead ISP are immediately invalidated and local TCP RSTs are sent to affected LAN/WLAN clients for `< 200 ms` reconnect on the healthy ISP.
- **Single Flat LAN (`192.168.77.0/24`), Seamless Wi-Fi 7 Roaming & 20 Gbps Peer-WAN Transit (`SiloEl2/MeshTransit.lean`, `SiloEl2/MtkPcie.lean`, `SiloEl2/Mt7996.lean`)**:
  - All BPI-R4 nodes bridge `192.168.77.0/24` on `VLAN 100` with Anycast Gateway `192.168.77.1` (`02:53:49:4C:4F:01`) and disjoint DHCP pools.
  - `802.11r` (`MDID`), `802.11k` Neighbor Reports, `802.11v` BSS Transition Management (`< -72 dBm`), and L2 FDB MAC-move announcements keep TCP/QUIC/Beeper/SIP sessions alive across AP hops.
  - Dual 10G SFP+ links (`VLAN 4000` + `VLAN 4001`) provide 20 Gbps zero-double-NAT peer-WAN transit (`MTK_PPE_PKT_TYPE_IPV4_ROUTE` on the origin node + single `IPV4_HNAPT` on the WAN node), backed by `theorem peerTransit_loopFree`.
- **DeskPilot Desktop Control (`~/code/deskpilot`, branch `feat/bpi-r4`)**:
  - Select **Open BPI-R4 Screen** in the `Silo` tab or `BPI-R4` in the live screen window (`QEMU | 9 Pro | 10a | BPI-R4`), or run `silo status --board bpi-r4` / `tools/silo_ctl.py --board bpi-r4`.
