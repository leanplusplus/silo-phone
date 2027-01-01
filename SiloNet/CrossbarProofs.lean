import SiloNet.Crossbar

/-! # SiloNet.CrossbarProofs — Formal Isolation, Memory & Steering Proofs

Zero `sorry`, standard Lean axioms only (`propext`, `Quot.sound`, `Classical.choice`). -/

namespace SiloNet

namespace CrossbarProofs

open SiloNet.Crossbar

/-! ## 1. Cache-Line & Slot Geometry Proofs -/

/-- Producer `head` and consumer `tail` indices occupy distinct 64-byte cache lines,
    and metadata (`magic`/`drops`/`pkts`/`bytes`/`state`) sits on a third cache line. -/
theorem head_tail_separate_cachelines :
    offHead / cacheLineBytes ≠ offTail / cacheLineBytes ∧
    offHead / cacheLineBytes ≠ offMagic / cacheLineBytes ∧
    offTail / cacheLineBytes ≠ offMagic / cacheLineBytes ∧
    offHead + 8 ≤ offTail ∧
    offTail + 8 ≤ offMagic := by
  decide

/-- Every slot address fits within `[base + ringHdrBytes, base + ringTotalBytes)`
    and distinct slot indices modulo `ringSlots` yield pairwise disjoint 2 KiB regions. -/
theorem slot_addrs_disjoint (base i j : Nat) :
    (base + ringHdrBytes ≤ slotAddr base i ∧
      slotAddr base i + slotStride ≤ base + ringTotalBytes) ∧
    (i % ringSlots ≠ j % ringSlots →
      slotAddr base i + slotStride ≤ slotAddr base j ∨
      slotAddr base j + slotStride ≤ slotAddr base i) := by
  unfold slotAddr ringHdrBytes ringSlots slotStride ringTotalBytes
  constructor <;> omega

/-- All six per-VMID rings (NAT, DNS, MON RX/TX) are 4 KiB page-aligned,
    fit within `ringArenaTotalBytes`, and each VMID's RX/TX pair is strictly
    disjoint from every other VMID's pair. -/
theorem vmid_ring_arenas_page_aligned_and_disjoint :
    natRxOff % pageBytes = 0 ∧ natTxOff % pageBytes = 0 ∧
    dnsRxOff % pageBytes = 0 ∧ dnsTxOff % pageBytes = 0 ∧
    monRxOff % pageBytes = 0 ∧ monTxOff % pageBytes = 0 ∧
    natRxOff + ringTotalBytes ≤ natTxOff ∧
    natTxOff + ringTotalBytes ≤ dnsRxOff ∧
    dnsRxOff + ringTotalBytes ≤ dnsTxOff ∧
    dnsTxOff + ringTotalBytes ≤ monRxOff ∧
    monRxOff + ringTotalBytes ≤ monTxOff ∧
    monTxOff + ringTotalBytes ≤ ringArenaTotalBytes ∧
    natRxOff + vmidRingPairBytes ≤ dnsRxOff ∧
    dnsRxOff + vmidRingPairBytes ≤ monRxOff ∧
    monRxOff + vmidRingPairBytes ≤ ringArenaTotalBytes := by
  decide

/-! ## 2. Pure SPSC RingModel Proofs -/

/-- `push` preserves `count ≤ cap` and `pop` preserves `count ≤ cap` while decrementing by 1. -/
theorem ringModel_push_pop_bounded {α : Type} (r : RingModel α) (x : α)
    (hBound : r.count ≤ r.cap) :
    (r.push x).count ≤ r.cap ∧
    (∀ v r', r.pop = some (v, r') → r'.count ≤ r.cap ∧ r'.count + 1 = r.count) := by
  constructor
  · unfold RingModel.push RingModel.count at *
    split
    · next hlt =>
      simp [List.length_append]
      omega
    · exact hBound
  · intro v r' hPop
    unfold RingModel.pop RingModel.count at *
    cases hbuf : r.buf with
    | nil =>
      rw [hbuf] at hPop
      cases hPop
    | cons hd tl =>
      rw [hbuf] at hPop
      cases hPop
      simp [hbuf] at hBound ⊢
      omega

/-- Pushing a single item into an empty ring with positive capacity pops that exact item. -/
theorem ringModel_fifo_single {α : Type} (cap : Nat) (x : α) (hCap : 0 < cap) :
    ((RingModel.empty cap).push x).pop =
      some (x, { cap := cap, head := 1, tail := 1, buf := [] }) := by
  unfold RingModel.empty RingModel.push RingModel.pop
  simp [hCap]

/-! ## 3. Crossbar Steering & Port-Mask Enforcement Proofs -/

/-- When DNS is healthy, LAN IPv4/UDP port 53 frames steer to `dnsVmid` with `flagDnsIntercept`. -/
theorem routeFrame_dns_healthy_steers_to_dns
    (lanPortMask : UInt32) (natVmid dnsVmid : Nat) (inPort : UInt16) (frame : ByteArray)
    (hLan : portInMask lanPortMask inPort = true)
    (hDns : classifyL2UdpDstPort frame = some (0x0800, 17, 53)) :
    routeFrame lanPortMask natVmid dnsVmid true inPort frame =
      .toVmid dnsVmid flagDnsIntercept := by
  unfold routeFrame
  simp [hLan, hDns]

/-- When DNS is unhealthy, LAN IPv4/UDP port 53 frames fail open to `natVmid` with `flagFailOpen`. -/
theorem routeFrame_dns_unhealthy_failopen_to_nat
    (lanPortMask : UInt32) (natVmid dnsVmid : Nat) (inPort : UInt16) (frame : ByteArray)
    (hLan : portInMask lanPortMask inPort = true)
    (hDns : classifyL2UdpDstPort frame = some (0x0800, 17, 53)) :
    routeFrame lanPortMask natVmid dnsVmid false inPort frame =
      .toVmid natVmid flagFailOpen := by
  unfold routeFrame
  simp [hLan, hDns]

/-- Under Host-owned NAT44, non-LAN traffic and non-DNS LAN traffic stay inline on Core 0
    (`.toHostNat 0`) with zero cross-core hop. -/
theorem hostRouteFrame_normal_stays_on_host
    (lanPortMask : UInt32) (dnsVmid : Nat) (dnsHealthy : Bool)
    (inPort : UInt16) (frame : ByteArray)
    (hNotDns : portInMask lanPortMask inPort = false ∨
               classifyL2UdpDstPort frame ≠ some (0x0800, 17, 53)) :
    hostRouteFrame lanPortMask dnsVmid dnsHealthy inPort frame = .toHostNat 0 := by
  unfold hostRouteFrame
  rcases hNotDns with hNoLan | hNoDns
  · simp [hNoLan]
  · cases hLan : portInMask lanPortMask inPort
    · rfl
    · cases hCls : classifyL2UdpDstPort frame with
      | none => rfl
      | some v =>
        rcases v with ⟨eth, proto, dport⟩
        by_cases hMatch : (eth, proto, dport) = ((0x0800 : UInt16), (17 : UInt8), (53 : UInt16))
        · exfalso; apply hNoDns; rw [hCls, hMatch]
        · simp [hMatch]

/-- Under Host-owned NAT44, healthy DNS steers LAN IPv4/UDP port 53 frames to `dnsVmid`
    with `flagDnsIntercept`. -/
theorem hostRouteFrame_dns_healthy_steers_to_dns
    (lanPortMask : UInt32) (dnsVmid : Nat) (inPort : UInt16) (frame : ByteArray)
    (hLan : portInMask lanPortMask inPort = true)
    (hDns : classifyL2UdpDstPort frame = some (0x0800, 17, 53)) :
    hostRouteFrame lanPortMask dnsVmid true inPort frame =
      .toVmid dnsVmid flagDnsIntercept := by
  unfold hostRouteFrame
  simp [hLan, hDns]

/-- Under Host-owned NAT44, unhealthy DNS fails open LAN IPv4/UDP port 53 frames directly
    to Host Core 0's fallback stub (`.toHostNat flagFailOpen`). -/
theorem hostRouteFrame_dns_unhealthy_failopen_to_host
    (lanPortMask : UInt32) (dnsVmid : Nat) (inPort : UInt16) (frame : ByteArray)
    (hLan : portInMask lanPortMask inPort = true)
    (hDns : classifyL2UdpDstPort frame = some (0x0800, 17, 53)) :
    hostRouteFrame lanPortMask dnsVmid false inPort frame =
      .toHostNat flagFailOpen := by
  unfold hostRouteFrame
  simp [hLan, hDns]

/-- `canTx` grants transmit permission if and only if `outPort < 32` and its bit is set
    in `grant.allowTxPortMask`. -/
theorem canTx_enforces_port_mask (grant : PortGrant) (outPort : UInt16) :
    canTx grant outPort = true ↔
      outPort.toNat < 32 ∧ (grant.allowTxPortMask &&& ((1 : UInt32) <<< outPort.toUInt32)) ≠ 0 := by
  unfold canTx portInMask
  simp [Bool.and_eq_true, bne_iff_ne]

end CrossbarProofs

end SiloNet
