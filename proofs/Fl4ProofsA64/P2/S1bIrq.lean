/-
# P2 (AArch64, A64-P3 gens 2–4, stage S1b): the timer interrupt's `IrqLay` from A64 P1

`irqLay_of_P1`: `IrqLay` at the layout `layoutA` of `P2/S1bLay.lean` (every slot of `OS`, a TCB's seven slots), from
the S1a interface `EntryInvA` and `PlaceA` [J]. One field stays a hypothesis: `rv` (the current thread runs no VCPU),
a P1 fact (`RunVcpuInv` and the thread state, [J] group J2 / S1a), not a layout fact.

Gen 3 (the Architect's ruling of 2026-11-30 00:08Z, option (b): the A64 TCB-word bound is 224, cherry-picked as
`54d961ab6`): `hv` (the current thread's `HIGH_VSPACE` slot words, TCB offsets 192..208, lie in a TCB slot) is now
discharged from `PlaceA.tslot` (slot 6 is a slot of `OS`), and **`irqLay_vmLayA`**: `VmLayA` and `IrqLay` both hold
at `layoutA`. Gen 2's `hv_false` / `irqLay_not_vmLayA` were stated at the old bound 192 and are false at 224 (the
layout `layoutA` satisfies both); they are dropped.

Gen 4 (the Architect's ruling of 00:45Z): P2-A64S's `RegionOKX` (`P2/SlLay.lean`) moved to the 224 bound (`tcbW`
from offset 224, `tslot` for `i < 7`). Gen 3's finding `regionOKX_not_irqLay` (`RegionOKX K → IrqLay K … → False`,
stated at the old offset-192 `tcbW`) is false now and dropped; **`regionOKX_irqLay`**: `RegionOKX`, `VmLayA` and
`IrqLay` all hold at `layoutA`, so the syscall, VM-fault and timer slots share one execution layout.

`IrqLay.cs` is stated in bytes (`k < 192`, slots 0..5) and `hv` covers slot 6 (`192 ≤ k < 208`), so the seven slots
are already covered on this base; `cs` is not changed.
-/
import Fl4ProofsA64.P2.S1bLay
import Fl4ProofsA64.P2.FootTimerIrqOwn
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.S1b
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout region InNode InW fld TcbSlot LayP fld_val)
open Fl4ProofsA64.P2.PathObl (VmLayA RegionOKX slj_slotIdx_val)
open Fl4ProofsA64.P2 (IrqLay)

noncomputable section
open Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {H : Heap} {Cs OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {s : S} {n : Nat}

theorem state_off_val {irq i : U64} (hb : irq.val < 5376) (h : interrupt.state_off irq = ok i) :
    i.val = 224 + 8 * irq.val := by
  obtain ⟨j, hj, hjv⟩ : ∃ j, interrupt.state_off irq = ok j ∧ j.val = 224 + 8 * irq.val := by
    unfold interrupt.state_off
    simp only [lift, bind_ok]
    rw [eq_of_spec_fd layout.ks.IRQ_STATE.spec]
    simp only [bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits,
      UScalar.size]
    try omega
  rw [← Result.ok_injective (hj.symm.trans h), hjv]

/-- A word of the block below the IRQ node (offset `< 43232`; gen 10: below the nodes the IRQ node's slots are
`OS` slots, `PlaceA.slotKs`): region `.none`, aligned when its offset is, no user word. -/
theorem lowW_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) {o : U64} (ho : o.val < 43232) (h8 : o.val % 8 = 0) :
    Aligned (core.num.U64.wrapping_add (L.ksb s) o) ∧
      region (layoutA H (L.ksb s) n OS U) (core.num.U64.wrapping_add (L.ksb s) o) = .none ∧
      core.num.U64.wrapping_add (L.ksb s) o ∉ U := by
  have hv := ks_off_val E.ksw (o := o) (by omega)
  have hk := E.ksb8
  refine ⟨by unfold Aligned; omega,
    none_of_block P (fun _ h => h) (by omega) (by omega) (fun c ⟨_, g1, _⟩ => ?_)
      (fun x hx ⟨g1, g2⟩ => ?_), fun hu => ?_⟩
  · simp only [layoutAS] at g1; omega
  · rcases (P.slotKs x hx).1 with e | e <;> omega
  · rcases P.userKs _ hu with e | e <;> omega

/-- (gen 3) **The first 16 bytes of each of the current thread's seven slots lie in that TCB slot** at `layoutA`
(`IrqLay.cs` for `k < 192`, `IrqLay.hv` for `192 ≤ k < 208`). -/
theorem curSlot_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) {k : U64} (hk : k.val < 224) (h16 : k.val % 32 < 16) :
    ∃ p, region (layoutA H (L.ksb s) n OS U) (core.num.U64.wrapping_add (L.curW s) k) = .slot p ∧
      TcbSlot (layoutA H (L.ksb s) n OS U) p ∧ (core.num.U64.wrapping_add (L.curW s) k).val - p.val < 16 := by
  have h := layP_of_P1 E P hcs hn (Sl := OS) fun _ h => h
  have hcT : H (L.curW s) = some .tcb := E.sq.choose_spec.choose_spec.curT
  let i : U64 := ⟨BitVec.ofNat 64 (k.val / 32)⟩
  have hiv : i.val = k.val / 32 := by
    show (BitVec.ofNat 64 (k.val / 32)).toNat = _
    simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨hsv, -, hf⟩ := slotIdx_in E hcT (i := i) (by omega)
  obtain ⟨hsl, hts⟩ := tslots_of_P1 (n := n) E P hcT (i := i) (by omega)
  have hkv : (core.num.U64.wrapping_add (L.curW s) k).val = (L.curW s).val + k.val := fld_val (by omega)
  exact ⟨slotIdx (L.curW s) i, h.slj_region_slot hsl ⟨by omega, by omega⟩, hts, by omega⟩

/-- **`IrqLay` of `layoutA`** [J] (module docstring): every layout field discharged (gen 3: `hv` too); `rv` as a
hypothesis. -/
theorem irqLay_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) {irq : U64}
    (hrv : L.mem s (runVcpuA (L.curW s)) = 0#u64) :
    IrqLay (layoutA H (L.ksb s) n OS U) st H.ntfns irq s := by
  have h := layP_of_P1 E P hcs hn (Sl := OS) fun _ h => h
  have hkr : layout.ks.KERNEL_ROOT.val = 48 := by simp [layout.ks.KERNEL_ROOT]
  have wkr := lowW_of_P1 E P hcs hn (o := layout.ks.KERNEL_ROOT) (by omega) (by omega)
  have iqW : irq.val < 5376 → ∀ i, interrupt.state_off irq = ok i →
      Aligned (core.num.U64.wrapping_add (L.ksb s) i) ∧
      region (layoutA H (L.ksb s) n OS U) (core.num.U64.wrapping_add (L.ksb s) i) = .none ∧
      core.num.U64.wrapping_add (L.ksb s) i ∉ U := fun hb i hi => by
    have := state_off_val hb hi
    exact lowW_of_P1 E P hcs hn (by omega) (by omega)
  have tA := asidTab_of_P1 (n := n) (U := U) E P hcs hn (Sl := OS) fun _ h => h
  have pA := asidPool_of_P1 (n := n) (U := U) E P hcs hn (Sl := OS) fun _ h => h
  refine
    { iq := fun hb i hi => ⟨(iqW hb i hi).1, (iqW hb i hi).2.1⟩
      kr := ⟨wkr.1, wkr.2.1⟩
      tab := fun hi hhi => ⟨⟨(tA hi hhi).2, (tA hi hhi).1⟩,
        fun lo hlo h0 => ⟨(pA hi hhi h0 lo hlo).1, (pA hi hhi h0 lo hlo).2.1⟩⟩
      ntw := fun p hp k hk => ?_
      cs := fun k hk h16 => curSlot_of_P1 E P hcs hn (by omega) h16
      hv := fun k h1 h2 => curSlot_of_P1 E P hcs hn (by omega) (by omega)
      rv := hrv
      iqU := fun hb i hi => (iqW hb i hi).2.2
      krU := wkr.2.2
      tabU := fun hi hhi => ⟨(slNUK_of_P1 E P).2.1 hi hhi,
        fun lo hlo h0 => (slNUK_of_P1 E P).2.2 hi hhi h0 lo hlo⟩ }
  have hf := E.heap.fits p _ hp
  simp only [HKind.bits] at hf
  have hv' : (core.num.U64.wrapping_add p k).val = p.val + k.val := fld_val (by omega)
  exact h.region_ntfn hp ⟨by omega, by omega⟩

/-- **(gen 3) `VmLayA` and `IrqLay` hold at one layout**, `layoutA` (replacing gen 2's `irqLay_not_vmLayA`, false
at the ruled bound 224). -/
theorem irqLay_vmLayA (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) {irq : U64}
    (hrv : L.mem s (runVcpuA (L.curW s)) = 0#u64) :
    VmLayA (layoutA H (L.ksb s) n OS U) ∧ IrqLay (layoutA H (L.ksb s) n OS U) st H.ntfns irq s :=
  ⟨vmLayA_of_P1 E P hcs hn, irqLay_of_P1 E P hcs hn hrv⟩

/-- **(gen 4) `RegionOKX`, `VmLayA` and `IrqLay` hold at one layout**, `layoutA` (replacing gen 3's
`regionOKX_not_irqLay`, false at the ruled 224 bound of `RegionOKX`). -/
theorem regionOKX_irqLay (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) {irq : U64}
    (hrv : L.mem s (runVcpuA (L.curW s)) = 0#u64) :
    RegionOKX (layoutA H (L.ksb s) n OS U) ∧ VmLayA (layoutA H (L.ksb s) n OS U) ∧
      IrqLay (layoutA H (L.ksb s) n OS U) st H.ntfns irq s :=
  ⟨regionOKX_of_P1 E P hcs hn, irqLay_vmLayA E P hcs hn hrv⟩

end

end

end Fl4ProofsA64.P2.S1b
