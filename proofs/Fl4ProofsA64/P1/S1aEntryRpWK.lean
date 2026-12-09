/-
P1 (aarch64, A64-P1 entry composition, Wave-11 slot 2, Stage (i) spike): **`RpW` with `VKeep`** (prefix `rpwk_`).

**Findings** (the spike's report; each is a file:line fact of this tree).
* `SW` (S1aCSched.lean:136) is exactly `RpW ∧ OSKeep ∧ VKeep`: reused, not duplicated.
* **Buffer ↔ VCPU check: no new disjointness.** Every IPC-buffer word is a word of `Ub` (S1aCBufAt.lean `BufAt.ofS1a`:
  `lookup_bufKC`'s `BufCw` + `DelIn.fu`), and `VcOK.ubv` (QueueVcTy.lean:88) says `Ub` holds no `VcW` word; a write of a
  `UsrW` word that is no VCPU word keeps `VKeep` (QueueUserWr.lean:46 `VKeep.userWr`): **`VKeep.bufWr`** below.
* **Blocker for `SW` itself:** a capability transfer (`XferSlots`, MdbXferQ.lean:419, second disjunct) writes a derived
  cap into an empty `OS` slot, so `OSKeep` (QueueSlotTyDec.lean:90: every `OS` word kept) is false after any
  `do_ipc_transfer`: `receive_from_sender`, `handle_fault`'s fault IPC, `handle_recv` can never end in `SW`. The additive
  bundle for Stage (ii) is therefore **`RpWV := RpW ∧ VKeep`** (no `OSKeep`).
* `DelIn.ofSW` reads `OSKeep` only for `irq` (`IrqN.oka`, QueueZombieS.lean:606) and `keepPost`; everything else comes from
  the `RpW` carry (`xv`, `xc`): **`DelIn.ofRpWV`** takes `IrqN` at the end as the single residual obligation `hirq`: a
  transfer's destination (`XD`, MdbXferL.lean:388: `d ∉ BufS ∧ d ∉ EptS`) is not yet known to be off the IRQ-node slots
  (`IslN`): Stage (ii) must carry it (or `IrqN`) through `do_ipc_transfer`.
* **`VKeep.wrOsNb`**: a write into an `OS` slot off the buffer slots `BufS` keeps `VKeep` (`XD`'s `d ∉ BufS` is exactly
  its hypothesis): the transfer destination's footprint.

Named premises: `hirq` (`IrqN` at the end, discharged in Stage (ii)). No `[J]`/`[W]`. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryStagesB
import Fl4ProofsA64.P1.QueueUserWr

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

variable (st) in
/-- **The Reply walk's bundle with the VCPU frame** (`RpW ∧ VKeep`, no `OSKeep`: a cap transfer fills an `OS` slot). -/
def RpWV (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (Ac : Set U64) (s0 s : S) : Prop :=
  RpW st H Cs OS Vc ia ie Ac s0 s ∧ VKeep st H.tcbs Vc s0 s

theorem RpWV.start {s : S} (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s) :
    RpWV st H Cs OS Vc ia ie Ac s s :=
  ⟨RpW.start B Y h, VKeep.refl s⟩

/-- A walk bundle `SW` is an `RpWV`. -/
theorem SW.toV {s0 s : S} (W : SW st H Cs OS Vc ia ie Ac s0 s) : RpWV st H Cs OS Vc ia ie Ac s0 s := ⟨W.1, W.2.2⟩

/-- **A `DMD p` step keeps `RpWV`** (`SW.dmd` without `OSKeep`). -/
theorem RpWV.dmd {p : U64} {s0 s s' : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs)
    (hks : HeapKsOff H (L.ksb s0)) (W : RpWV st H Cs OS Vc ia ie Ac s0 s)
    (hp : ∀ k, H p = some k → ¬ (ia ≤ p.val ∧ p.val < ie) → ∃ x ∈ OS, NamesA (capA st s x) p k)
    (d : DMD st H Cs p s s') (b : BK s') : RpWV st H Cs OS Vc ia ie Ac s0 s' :=
  have R := W.1.dmdK I.del.heap I.del.os I.del.sca hc0 I.del.vr hks hp d b
  have h := W.1.blk
  ⟨R.1, W.2.trans (VKeep.of_kwd8 I.del.os I.del.vc I.del.sca h.1.choose_spec.choose_spec
    h.2.2.1.1 h.2.2.2.2.sub (fun _ he => he) (I.vty.keep W.2) d.w)⟩

/-- **`DelIn` at the end of an `RpWV` walk** (`DelIn.ofSW` with `vcc` / `fu` / `ty` from the `RpW` carry, `irq` the one
residual obligation). -/
theorem DelIn.ofRpWV {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (W : RpWV st H Cs OS Vc ia ie Ac s0 s)
    (hirq : IrqN st (L.ksb s) s) : DelIn st ar H Cs OS Vc Uq Pt K Ty s := by
  have hk : L.ksb s = L.ksb s0 := W.1.ksb
  have vs : VsKeep st (L.ksb s0) Pt s0 s := W.1.xv.1.2 Uq Pt I.del.vr I.fu
  refine
    { del := ?_
      fin := ?_
      tyk := ?_
      kl := I.kl
      kv := I.kv
      s2 := I.s2
      ts := I.ts
      vty := I.vty.keep W.2
      ty := I.tyk s0 s I.ty vs
      irq := hirq
      vcc := W.1.xc.2.1.1 I.vcc
      fu := W.1.xv.2 Uq I.fu }
  · rw [hk]; exact I.del
  · rw [hk]; exact I.fin
  · rw [hk]; exact I.tyk

/-- **The chain with `DelIn` after an `RpWV` walk** (`S1aChain.ofRpPost` and `DelIn.ofRpWV`). -/
theorem S1aChainD.ofRpWV {s0 s : S}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0)
    (W : RpWV st H Cs OS Vc ia ie Ac s0 s) (hirq : IrqN st (L.ksb s) s) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s :=
  let ⟨Ub', hs, c⟩ := D.ch.ofRpPost W.1.post
  ⟨Ub', hs, ⟨c, D.I.ofRpWV W hirq⟩⟩

/-- **A write of one IPC-buffer word keeps `VKeep`** (module docstring: the word is in `Ub` by `BufAt`'s `BufOK`, no
`VcW` word by `VcOK.ubv`). -/
theorem VKeep.bufWr {s : S} {b : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (hTp : TcbPlaced H.tcbs)
    (hB : BufOK Uq b) (hb0 : b ≠ 0#u64) (i : U64) (hi : i.val < 128) (v : U64) :
    VKeep st H.tcbs Vc s (L.wr s (wa b (core.num.U64.wrapping_mul i 8#u64)) v) :=
  have hm := hB hb0 i hi
  VKeep.userWr I.vty hTp (I.vty.usr _ hm) (I.del.vc.ubv _ hm) v

/-- **A write into an `OS` slot off the buffer slots keeps `VKeep`** (a transfer's destination `d ∉ BufS`, `XD`;
`VKeep.wr_os` without the null-write premises, whose `p = sbWordA t` case is excluded). -/
theorem VKeep.wrOsNb {T Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Cs OS Vc Ub : Set U64} {H : Heap} {X : Set U64}
    {Q : U64 → U64 → List U64} {R : U64 → List U64} {s0 : S}
    (hO : OSOK T Ω Sg OS) (hV : VcOK T Scs Z OS Vc Ub) (q : SchedQueuesInvX st T Cs Ω H X s0 Q R)
    (hal : ∀ b, VcW Vc b → Aligned b) {s : S} {p k v : U64} (hp : p ∈ OS) (hnb : p ∉ BufS T)
    (hk : k.val < 32) (h8 : k.val % 8 = 0) :
    VKeep st T Vc s (L.wr s (wa p k) v) := by
  have ha := hO.al hp hk h8
  have hin : InOS OS (wa p k) := ⟨p, hp, by rw [wv (hO.fit p hp) hk]; omega, by rw [wv (hO.fit p hp) hk]; omega⟩
  have hcw := hO.cw hp hk h8
  have tf : ∀ t ∈ T, ∀ K : U64, 224 ≤ K.val → K.val < 4096 → K.val % 8 = 0 →
      L.mem (L.wr s (wa p k) v) (wa t K) = L.mem s (wa t K) := fun t ht K k1 k2 k3 =>
    L.mem_wr_ne ha (field_aligned (q.tcbs t ht) k2 k3)
      (fun e => capw_ne_hi q hcw ht k1 k2 (UScalar.eq_of_val_eq e))
  refine ⟨L.ksb_wr _ _ _, fun b hb => L.mem_wr_ne ha (hal b hb) (fun e => hV.os b hb ?_),
    fun t ht => tf t ht _ (by simp) (by simp) (by simp), fun t ht => tf t ht 3672#u64 (by simp) (by simp) (by simp),
    fun t ht => Or.inl ?_⟩
  · have e' : wa p k = b := UScalar.eq_of_val_eq e
    rw [← e']; exact hin
  · have hy := hV.bcov t ht
    have ep : p ≠ sbWordA t := fun e => hnb ⟨t, ht, e.symm⟩
    have m : ∀ k' : U64, k'.val < 32 → k'.val % 8 = 0 →
        L.mem (L.wr s (wa p k) v) (wa (sbWordA t) k') = L.mem s (wa (sbWordA t) k') := fun k' a1 a2 =>
      L.mem_wr_ne ha (hO.al hy a1 a2) (os_ne hO hp hy hk a1 (fun e => absurd e ep))
    have m0 := m 0#u64 (by simp) (by simp)
    have m8 := m 8#u64 (by simp) (by simp)
    rw [SFF.wadd0'] at m0
    rw [DPF.slot_cap_dec, DPF.slot_cap_dec, m0, m8]

end Fl4ProofsA64.P1.W7.R.ST
