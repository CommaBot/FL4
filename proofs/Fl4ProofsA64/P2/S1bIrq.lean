/-
# P2 (AArch64, A64-P3 gen 2, stage S1b): the timer interrupt's `IrqLay` from A64 P1

`irqLay_of_P1`: every layout field of `IrqLay` (`iq`, `kr`, `tab`, `ntw`, `cs` and the user-word fields) at the layout
`layoutA` of `P2/S1bLay.lean`, from the S1a interface `EntryInvA` and `PlaceA` [J]. Two fields stay hypotheses:

* `rv` (the current thread runs no VCPU): a P1 fact (`RunVcpuInv` and the thread state, [J] group J2 / S1a), not a
  layout fact;
* `hv` (P2-A64T's AArch64 field: the current thread's `HIGH_VSPACE` slot words, TCB offsets 192..208, are a TCB slot
  region). **`hv` is false at every layout satisfying `LayP`** (`hv_false`): `OwnMap.region` gives a TCB's words from
  offset 192 the TCB's region (x86_64's six slots), which `LayP`, `RegionOKX.tcbW` and `VmLayA.tcbw` all state.
  So `IrqLay` contradicts `VmLayA` (`irqLay_not_vmLayA`) for one layout, while `E2EFl4A` asks `VmLayA K` of the VM
  slot and `IrqLay K` inside the timer slot's `IrqEnt` at the same execution layout. A fix needs a ruling (report).
-/
import Fl4ProofsA64.P2.S1bLay
import Fl4ProofsA64.P2.FootTimerIrqOwn
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.S1b
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout region InNode InW fld TcbSlot LayP fld_val)
open Fl4ProofsA64.P2.PathObl (VmLayA slj_slotIdx_val)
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

/-- A word of the block below the nodes (offset `< 223488`): region `.none`, aligned when its offset is, no user
word. -/
theorem lowW_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) {o : U64} (ho : o.val < 223488) (h8 : o.val % 8 = 0) :
    Aligned (core.num.U64.wrapping_add (L.ksb s) o) ∧
      region (layoutA H (L.ksb s) n OS U) (core.num.U64.wrapping_add (L.ksb s) o) = .none ∧
      core.num.U64.wrapping_add (L.ksb s) o ∉ U := by
  have hv := ks_off_val E.ksw (o := o) (by omega)
  have hk := E.ksb8
  refine ⟨by unfold Aligned; omega, none_of_block E P hcs hn (by omega) (by omega) fun c ⟨_, g1, _⟩ => ?_,
    fun hu => ?_⟩
  · simp only [layoutA] at g1; omega
  · rcases P.userKs _ hu with e | e <;> omega

/-- **`hv` is false at a `LayP` layout** (module docstring). -/
theorem hv_false {K : KLayout} (h : LayP K) {t : U64} (ht : K.heap t = some .tcb) :
    ¬ ∃ p, region K (core.num.U64.wrapping_add t 192#u64) = .slot p := by
  rintro ⟨p, hp⟩
  have hf := h.heap.fits t _ ht
  simp only [HKind.bits] at hf
  have hv : (core.num.U64.wrapping_add t 192#u64).val = t.val + 192 := fld_val (by simp; omega)
  rw [h.region_tcb ht ⟨by omega, by omega⟩ (by omega)] at hp
  cases hp

/-- **`IrqLay` and `VmLayA` exclude each other** at a layout whose current thread is a heap TCB. -/
theorem irqLay_not_vmLayA {K : KLayout} (hV : VmLayA K) {Nt : Set U64} {irq : U64}
    (ht : K.heap (L.curW s) = some .tcb) : ¬ IrqLay K st Nt irq s := by
  intro hI
  obtain ⟨p, hp, -⟩ := hI.hv 192#u64 (by simp) (by simp)
  rw [show core.num.U64.wrapping_add (L.curW s) 192#u64 = fld (L.curW s) 192#u64 from rfl,
    hV.tcbw _ ht 192#u64 (by simp) (by simp)] at hp
  cases hp

/-- **`IrqLay` of the layout** [J] (module docstring): every layout field discharged; `hv`, `rv` as hypotheses. -/
theorem irqLay_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) {irq : U64}
    (hv : ∀ k : U64, 192 ≤ k.val → k.val < 208 → ∃ p,
      region (layoutA H (L.ksb s) n OS U) (core.num.U64.wrapping_add (L.curW s) k) = .slot p ∧
      TcbSlot (layoutA H (L.ksb s) n OS U) p ∧ (core.num.U64.wrapping_add (L.curW s) k).val - p.val < 16)
    (hrv : L.mem s (runVcpuA (L.curW s)) = 0#u64) :
    IrqLay (layoutA H (L.ksb s) n OS U) st H.ntfns irq s := by
  have h := layP_of_P1 E P hcs hn
  obtain ⟨Q, R, q⟩ := E.sq
  have hcT : H (L.curW s) = some .tcb := q.curT
  have hkr : layout.ks.KERNEL_ROOT.val = 48 := by simp [layout.ks.KERNEL_ROOT]
  have wkr := lowW_of_P1 E P hcs hn (o := layout.ks.KERNEL_ROOT) (by omega) (by omega)
  have iqW : irq.val < 5376 → ∀ i, interrupt.state_off irq = ok i →
      Aligned (core.num.U64.wrapping_add (L.ksb s) i) ∧
      region (layoutA H (L.ksb s) n OS U) (core.num.U64.wrapping_add (L.ksb s) i) = .none ∧
      core.num.U64.wrapping_add (L.ksb s) i ∉ U := fun hb i hi => by
    have := state_off_val hb hi
    exact lowW_of_P1 E P hcs hn (by omega) (by omega)
  refine
    { iq := fun hb i hi => ⟨(iqW hb i hi).1, (iqW hb i hi).2.1⟩
      kr := ⟨wkr.1, wkr.2.1⟩
      tab := fun hi hhi => ⟨⟨(asidTab_of_P1 E P hcs hn hi hhi).2, (asidTab_of_P1 E P hcs hn hi hhi).1⟩,
        fun lo hlo h0 => ⟨(asidPool_of_P1 E P hcs hn hi hhi h0 lo hlo).1,
          (asidPool_of_P1 E P hcs hn hi hhi h0 lo hlo).2.1⟩⟩
      ntw := fun p hp k hk => ?_
      cs := fun k hk h16 => ?_
      hv := hv
      rv := hrv
      iqU := fun hb i hi => (iqW hb i hi).2.2
      krU := wkr.2.2
      tabU := fun hi hhi => ⟨(slNUK_of_P1 E P hcs hn).2.1 hi hhi,
        fun lo hlo h0 => (slNUK_of_P1 E P hcs hn).2.2 hi hhi h0 lo hlo⟩ }
  · have hf := E.heap.fits p _ hp
    simp only [HKind.bits] at hf
    have hv' : (core.num.U64.wrapping_add p k).val = p.val + k.val := fld_val (by omega)
    exact h.region_ntfn hp ⟨by omega, by omega⟩
  · let i : U64 := ⟨BitVec.ofNat 64 (k.val / 32)⟩
    have hiv : i.val = k.val / 32 := by
      show (BitVec.ofNat 64 (k.val / 32)).toNat = _
      simp only [BitVec.toNat_ofNat]; omega
    have hf := E.heap.fits _ _ hcT
    simp only [HKind.bits] at hf
    have hsl := tslots_of_P1 (n := n) E P (L.curW s) hcT i (by omega)
    have hsv : (slotIdx (L.curW s) i).val = (L.curW s).val + 32 * i.val := slj_slotIdx_val (by omega)
    have hkv : (core.num.U64.wrapping_add (L.curW s) k).val = (L.curW s).val + k.val := fld_val (by omega)
    refine ⟨slotIdx (L.curW s) i, h.slj_region_slot hsl ⟨by omega, by omega⟩,
      ⟨L.curW s, hcT, by omega, by omega⟩, by omega⟩

end

end

end Fl4ProofsA64.P2.S1b
