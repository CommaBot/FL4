/-
P4 (DESIGN.md §9), S4a, x86: **the x86 table accessors** (`getPml4/getPdpt/getPd/getPt`, the four `store*e`) as memberships, and the
clearing of one table entry as a `VsObjShrink` (the x86 twin of the A64 `AcVsPt`/`AcVsAlign`, which are about A64's two PT shapes).

No premises.
-/
import Fl4Proofs.P4.AcVsDel
import Fl4Proofs.P3.UntypedPml4

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

theorem upd_inv_eq {α : Type} (f : BitVec 9 → α) (idx i : BitVec 9) (inv x : α) (hne : inv ≠ x)
    (h : Function.update f idx inv i = x) : f i = x := by
  by_cases hi : i = idx
  · subst hi
    simp only [Function.update_self] at h
    exact absurd h hne
  · simpa [Function.update_of_ne hi] using h

theorem getPml4_mem {σ : State Z} {ptr : ObjRef} {y : (BitVec 9 → PML4E) × State Z}
    (h : y ∈ ((getPml4 ptr : SMonad Z (BitVec 9 → PML4E)) σ).1) :
    σ.kheap ptr = some (.archObj (.pageMapL4 y.1)) ∧ y.2 = σ := by
  unfold Fl4Spec.getPml4 at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ko, hk, rfl⟩ := getObject_memC hy1
  cases ko with
  | archObj a =>
    cases a with
    | pageMapL4 t =>
      have e := pure_mem h1
      subst e
      exact ⟨hk, rfl⟩
    | _ => simp [NonDet.fail] at h1
  | _ => simp [NonDet.fail] at h1

/-- `storePml4e`: the write is of the table at the aligned base of the slot. -/
theorem storePml4e_mem {σ : State Z} {p : ObjRef} {e : PML4E} {x : Unit × State Z}
    (h : x ∈ ((storePml4e p e : SMonad Z Unit) σ).1) :
    ∃ t, σ.kheap (p &&& ~~~(mask pml4Bits)) = some (.archObj (.pageMapL4 t)) ∧
      x = ((), updHeap σ (p &&& ~~~(mask pml4Bits))
        (.archObj (.pageMapL4 (Function.update t (ucast 9 ((p &&& mask pml4Bits) >>> wordSizeBits)) e)))) := by
  unfold Fl4Spec.storePml4e at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨t, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨hk, es3⟩ := getPml4_mem hy3
  dsimp only at hk es3 h3
  subst es3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := pure_mem hy4
  subst e4
  unfold Fl4Spec.setPml4 at h4
  obtain ⟨old, hold, e5⟩ := setObject_memC h4
  exact ⟨t, hk, e5⟩

/-- Clearing one entry of a pageMapL4: `VsObjShrink`. -/
theorem pageMapL4_clear_shrink (f : BitVec 9 → PML4E) (idx : BitVec 9) :
    VsObjShrink (.archObj (.pageMapL4 f)) (.archObj (.pageMapL4 (Function.update f idx .invalidPML4E))) where
  vs := ⟨by simp [IsVsObj], by simp [IsVsObj]⟩
  table := fun q h => by
    obtain ⟨i, t, at', r, hu, hf, hq⟩ := h
    exact ⟨i, t, at', r, hu, upd_inv_eq f idx i _ _ (by intro e; cases e) hf, hq⟩
  frame := fun q n r h => by simp [VsFrame] at h
  poolEnt := fun r h => by simp [PoolEnt] at h
  pool := fun f' f0 h1 h2 => by simp at h1 h2
  isPool := fun f' h => by simp at h


theorem getPdpt_mem {σ : State Z} {ptr : ObjRef} {y : (BitVec 9 → PDPTE) × State Z}
    (h : y ∈ ((getPdpt ptr : SMonad Z (BitVec 9 → PDPTE)) σ).1) :
    σ.kheap ptr = some (.archObj (.pdPointerTable y.1)) ∧ y.2 = σ := by
  unfold Fl4Spec.getPdpt at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ko, hk, rfl⟩ := getObject_memC hy1
  cases ko with
  | archObj a =>
    cases a with
    | pdPointerTable t =>
      have e := pure_mem h1
      subst e
      exact ⟨hk, rfl⟩
    | _ => simp [NonDet.fail] at h1
  | _ => simp [NonDet.fail] at h1

/-- `storePdpte`: the write is of the table at the aligned base of the slot. -/
theorem storePdpte_mem {σ : State Z} {p : ObjRef} {e : PDPTE} {x : Unit × State Z}
    (h : x ∈ ((storePdpte p e : SMonad Z Unit) σ).1) :
    ∃ t, σ.kheap (p &&& ~~~(mask pdptBits)) = some (.archObj (.pdPointerTable t)) ∧
      x = ((), updHeap σ (p &&& ~~~(mask pdptBits))
        (.archObj (.pdPointerTable (Function.update t (ucast 9 ((p &&& mask pdptBits) >>> wordSizeBits)) e)))) := by
  unfold Fl4Spec.storePdpte at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨t, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨hk, es3⟩ := getPdpt_mem hy3
  dsimp only at hk es3 h3
  subst es3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := pure_mem hy4
  subst e4
  unfold Fl4Spec.setPdpt at h4
  obtain ⟨old, hold, e5⟩ := setObject_memC h4
  exact ⟨t, hk, e5⟩

/-- Clearing one entry of a pdPointerTable: `VsObjShrink`. -/
theorem pdPointerTable_clear_shrink (f : BitVec 9 → PDPTE) (idx : BitVec 9) :
    VsObjShrink (.archObj (.pdPointerTable f)) (.archObj (.pdPointerTable (Function.update f idx .invalidPDPTE))) where
  vs := ⟨by simp [IsVsObj], by simp [IsVsObj]⟩
  table := fun q h => by
    obtain ⟨i, t, at', r, hf, hq⟩ := h
    exact ⟨i, t, at', r, upd_inv_eq f idx i _ _ (by intro e; cases e) hf, hq⟩
  frame := fun q n r h => by
    obtain ⟨i, fr, at', hf, hq, hn⟩ := h
    exact ⟨i, fr, at', upd_inv_eq f idx i _ _ (by intro e; cases e) hf, hq, hn⟩
  poolEnt := fun r h => by simp [PoolEnt] at h
  pool := fun f' f0 h1 h2 => by simp at h1 h2
  isPool := fun f' h => by simp at h


theorem getPd_mem {σ : State Z} {ptr : ObjRef} {y : (BitVec 9 → PDE) × State Z}
    (h : y ∈ ((getPd ptr : SMonad Z (BitVec 9 → PDE)) σ).1) :
    σ.kheap ptr = some (.archObj (.pageDirectory y.1)) ∧ y.2 = σ := by
  unfold Fl4Spec.getPd at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ko, hk, rfl⟩ := getObject_memC hy1
  cases ko with
  | archObj a =>
    cases a with
    | pageDirectory t =>
      have e := pure_mem h1
      subst e
      exact ⟨hk, rfl⟩
    | _ => simp [NonDet.fail] at h1
  | _ => simp [NonDet.fail] at h1

/-- `storePde`: the write is of the table at the aligned base of the slot. -/
theorem storePde_mem {σ : State Z} {p : ObjRef} {e : PDE} {x : Unit × State Z}
    (h : x ∈ ((storePde p e : SMonad Z Unit) σ).1) :
    ∃ t, σ.kheap (p &&& ~~~(mask pdBits)) = some (.archObj (.pageDirectory t)) ∧
      x = ((), updHeap σ (p &&& ~~~(mask pdBits))
        (.archObj (.pageDirectory (Function.update t (ucast 9 ((p &&& mask pdBits) >>> wordSizeBits)) e)))) := by
  unfold Fl4Spec.storePde at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨t, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨hk, es3⟩ := getPd_mem hy3
  dsimp only at hk es3 h3
  subst es3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := pure_mem hy4
  subst e4
  unfold Fl4Spec.setPd at h4
  obtain ⟨old, hold, e5⟩ := setObject_memC h4
  exact ⟨t, hk, e5⟩

/-- Clearing one entry of a pageDirectory: `VsObjShrink`. -/
theorem pageDirectory_clear_shrink (f : BitVec 9 → PDE) (idx : BitVec 9) :
    VsObjShrink (.archObj (.pageDirectory f)) (.archObj (.pageDirectory (Function.update f idx .invalidPDE))) where
  vs := ⟨by simp [IsVsObj], by simp [IsVsObj]⟩
  table := fun q h => by
    obtain ⟨i, t, at', r, hf, hq⟩ := h
    exact ⟨i, t, at', r, upd_inv_eq f idx i _ _ (by intro e; cases e) hf, hq⟩
  frame := fun q n r h => by
    obtain ⟨i, fr, at', hf, hq, hn⟩ := h
    exact ⟨i, fr, at', upd_inv_eq f idx i _ _ (by intro e; cases e) hf, hq, hn⟩
  poolEnt := fun r h => by simp [PoolEnt] at h
  pool := fun f' f0 h1 h2 => by simp at h1 h2
  isPool := fun f' h => by simp at h


theorem getPt_mem {σ : State Z} {ptr : ObjRef} {y : (BitVec 9 → PTE) × State Z}
    (h : y ∈ ((getPt ptr : SMonad Z (BitVec 9 → PTE)) σ).1) :
    σ.kheap ptr = some (.archObj (.pageTable y.1)) ∧ y.2 = σ := by
  unfold Fl4Spec.getPt at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ko, hk, rfl⟩ := getObject_memC hy1
  cases ko with
  | archObj a =>
    cases a with
    | pageTable t =>
      have e := pure_mem h1
      subst e
      exact ⟨hk, rfl⟩
    | _ => simp [NonDet.fail] at h1
  | _ => simp [NonDet.fail] at h1

/-- `storePte`: the write is of the table at the aligned base of the slot. -/
theorem storePte_mem {σ : State Z} {p : ObjRef} {e : PTE} {x : Unit × State Z}
    (h : x ∈ ((storePte p e : SMonad Z Unit) σ).1) :
    ∃ t, σ.kheap (p &&& ~~~(mask ptBits)) = some (.archObj (.pageTable t)) ∧
      x = ((), updHeap σ (p &&& ~~~(mask ptBits))
        (.archObj (.pageTable (Function.update t (ucast 9 ((p &&& mask ptBits) >>> wordSizeBits)) e)))) := by
  unfold Fl4Spec.storePte at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨t, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨hk, es3⟩ := getPt_mem hy3
  dsimp only at hk es3 h3
  subst es3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := pure_mem hy4
  subst e4
  unfold Fl4Spec.setPt at h4
  obtain ⟨old, hold, e5⟩ := setObject_memC h4
  exact ⟨t, hk, e5⟩

/-- Clearing one entry of a pageTable: `VsObjShrink`. -/
theorem pageTable_clear_shrink (f : BitVec 9 → PTE) (idx : BitVec 9) :
    VsObjShrink (.archObj (.pageTable f)) (.archObj (.pageTable (Function.update f idx .invalidPTE))) where
  vs := ⟨by simp [IsVsObj], by simp [IsVsObj]⟩
  table := fun q h => by simp [VsTable] at h
  frame := fun q n r h => by
    obtain ⟨i, fr, at', hf, hq, hn⟩ := h
    exact ⟨i, fr, at', upd_inv_eq f idx i _ _ (by intro e; cases e) hf, hq, hn⟩
  poolEnt := fun r h => by simp [PoolEnt] at h
  pool := fun f' f0 h1 h2 => by simp at h1 h2
  isPool := fun f' h => by simp at h

/-! ### The walk -/

/-- The tables a table reached from the ASID table points to are 4 KiB-aligned (l4v `valid_pml4e`/`valid_pdpte`/`valid_pde`, restricted to the reached
tables: P3 relates exactly those, `VsAligned.ofVs` in `AcVsBridge`). -/
def VsAligned (σ : State Z) : Prop :=
  ∀ q ko p, VsReach σ q → σ.kheap q = some ko → VsTable ko p → p.toNat % 4096 = 0

theorem slot_base {b : Nat} (hb : b = pml4Bits) {p i : ObjRef} (hp : p.toNat % 4096 = 0) (hi : i.toNat < 512) :
    (p + (i <<< wordSizeBits)) &&& ~~~(mask b : ObjRef) = p := by
  subst hb
  exact Fl4Proofs.P3.pml4_base hp (by have := p.isLt; omega) (by
    unfold wordSizeBits
    simp only [BitVec.toNat_shiftLeft]
    omega)

theorem shl3_toNat {i : ObjRef} (hi : i.toNat < 512) : (i <<< wordSizeBits).toNat = i.toNat * 8 := by
  unfold wordSizeBits
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by omega)

theorem slot_off {b : Nat} (hb : b = pml4Bits) {p i : ObjRef} (hp : p.toNat % 4096 = 0) (hi : i.toNat < 512) :
    ((p + (i <<< wordSizeBits)) &&& mask b) >>> wordSizeBits = i := by
  subst hb
  have hm : (mask pml4Bits : ObjRef).toNat = 2 ^ 12 - 1 := by decide
  have e : (p + (i <<< wordSizeBits)).toNat = p.toNat + i.toNat * 8 := by
    rw [BitVec.toNat_add, shl3_toNat hi]
    exact Nat.mod_eq_of_lt (by have := p.isLt; omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_and, hm, e, Nat.and_two_pow_sub_one_eq_mod]
  unfold wordSizeBits
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem idx_lt (v : Word) (k : Nat) : (((v >>> k) &&& mask ptTranslationBits : Word)).toNat < 512 := by
  have h : (mask ptTranslationBits : Word).toNat = 511 := by decide
  rw [BitVec.toNat_and]
  exact lt_of_le_of_lt Nat.and_le_right (by omega)

/-- A table of the walk: reached, aligned, and the subject's. -/
theorem owned_child {σ : State Z} (hp : PasRefined aag σ) {q p : ObjRef} {ko : KernelObject} (hr : VsReach σ q)
    (hk : σ.kheap q = some ko) (ht : VsTable ko p) (hq : aag.objAbs q = aag.subject) :
    VsReach σ p ∧ aag.objAbs p = aag.subject := by
  refine ⟨.child q p ko hr hk ht, ?_⟩
  have := hp.objs q .control p (.vref q p .control ⟨ko, hr, hk, Or.inr (Or.inl ⟨p, ht, rfl⟩)⟩)
  rw [hq] at this
  exact (hp.wf.1 _ this).symm

theorem getPml4e_at {σ : State Z} {v i : ObjRef} (hv : v.toNat % 4096 = 0) (hi : i.toNat < 512)
    {y : PML4E × State Z} (h : y ∈ ((getPml4e (v + (i <<< wordSizeBits)) : SMonad Z PML4E) σ).1) :
    y.2 = σ ∧ ∃ f, σ.kheap v = some (.archObj (.pageMapL4 f)) ∧ y.1 = f (ucast 9 i) := by
  unfold Fl4Spec.getPml4e at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨t, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨hk, es3⟩ := getPml4_mem hy3
  dsimp only at hk es3 h3
  subst es3
  have e4 := pure_mem h3
  rw [slot_base (b := pml4Bits) rfl hv hi] at hk
  refine ⟨by rw [e4], t, hk, ?_⟩
  rw [e4]
  dsimp only
  rw [slot_off (b := pml4Bits) rfl hv hi]

theorem getPdpte_at {σ : State Z} {v i : ObjRef} (hv : v.toNat % 4096 = 0) (hi : i.toNat < 512)
    {y : PDPTE × State Z} (h : y ∈ ((getPdpte (v + (i <<< wordSizeBits)) : SMonad Z PDPTE) σ).1) :
    y.2 = σ ∧ ∃ f, σ.kheap v = some (.archObj (.pdPointerTable f)) ∧ y.1 = f (ucast 9 i) := by
  unfold Fl4Spec.getPdpte at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨t, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨hk, es3⟩ := getPdpt_mem hy3
  dsimp only at hk es3 h3
  subst es3
  have e4 := pure_mem h3
  rw [slot_base (b := pdptBits) rfl hv hi] at hk
  refine ⟨by rw [e4], t, hk, ?_⟩
  rw [e4]
  dsimp only
  rw [slot_off (b := pdptBits) rfl hv hi]

theorem getPde_at {σ : State Z} {v i : ObjRef} (hv : v.toNat % 4096 = 0) (hi : i.toNat < 512)
    {y : PDE × State Z} (h : y ∈ ((getPde (v + (i <<< wordSizeBits)) : SMonad Z PDE) σ).1) :
    y.2 = σ ∧ ∃ f, σ.kheap v = some (.archObj (.pageDirectory f)) ∧ y.1 = f (ucast 9 i) := by
  unfold Fl4Spec.getPde at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨t, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨hk, es3⟩ := getPd_mem hy3
  dsimp only at hk es3 h3
  subst es3
  have e4 := pure_mem h3
  rw [slot_base (b := pdBits) rfl hv hi] at hk
  refine ⟨by rw [e4], t, hk, ?_⟩
  rw [e4]
  dsimp only
  rw [slot_off (b := pdBits) rfl hv hi]

theorem getPte_at {σ : State Z} {v i : ObjRef} (hv : v.toNat % 4096 = 0) (hi : i.toNat < 512)
    {y : PTE × State Z} (h : y ∈ ((getPte (v + (i <<< wordSizeBits)) : SMonad Z PTE) σ).1) :
    y.2 = σ ∧ ∃ f, σ.kheap v = some (.archObj (.pageTable f)) ∧ y.1 = f (ucast 9 i) := by
  unfold Fl4Spec.getPte at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨t, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨hk, es3⟩ := getPt_mem hy3
  dsimp only at hk es3 h3
  subst es3
  have e4 := pure_mem h3
  rw [slot_base (b := ptBits) rfl hv hi] at hk
  refine ⟨by rw [e4], t, hk, ?_⟩
  rw [e4]
  dsimp only
  rw [slot_off (b := ptBits) rfl hv hi]

/-- One step of the walk, from a table of the subject (PML4 → PDPT, PDPT → PD, PD → PT): the next table is reached, aligned, the subject's. -/
structure WalkAt (aag : PASX L) (σ : State Z) (t : ObjRef) : Prop where
  reach : VsReach σ t
  al : t.toNat % 4096 = 0
  own : aag.objAbs t = aag.subject

theorem WalkAt.step {σ : State Z} (hp : PasRefined aag σ) (hal : VsAligned σ) {q : ObjRef} (hq : WalkAt aag σ q)
    {ko : KernelObject} {p : ObjRef} (hk : σ.kheap q = some ko) (ht : VsTable ko p) : WalkAt aag σ p :=
  ⟨(owned_child hp hq.reach hk ht hq.own).1, hal q ko p hq.reach hk ht, (owned_child hp hq.reach hk ht hq.own).2⟩

theorem returnOk_bind_mem {ε α β : Type} {a : α} {f : α → NonDetE (State Z) ε β} {σ : State Z}
    {y : Except ε β × State Z} (h : y ∈ ((NonDetE.returnOk a >>= f : NonDetE (State Z) ε β) σ).1) :
    y ∈ ((f a) σ).1 := by
  rcases bindE_mem h with ⟨a', s', h1, h2⟩ | ⟨e, s', h1, rfl⟩
  · obtain ⟨hae, hs⟩ := Prod.mk.inj (returnOkE_mem h1)
    have ha : a' = a := Except.ok.inj hae
    subst ha
    subst hs
    exact h2
  · exact absurd (returnOkE_mem h1) (by intro e; cases e)

/-- **`lookupPdptSlot` from a walked PML4**: the PDPT it names is walked. -/
theorem lookupPdptSlot_walk {σ : State Z} (hp : PasRefined aag σ) (hal : VsAligned σ) {v vptr : ObjRef}
    (hv : WalkAt aag σ v) (hu : UserPml4 (ucast 9 (getPml4Index vptr)))
    {y : Except LookupFailure ObjRef × State Z} (h : y ∈ ((lookupPdptSlot v vptr : LFMonad Z ObjRef) σ).1) :
    y.2 = σ ∧ ∀ slot, y.1 = .ok slot → ∃ t, slot = t + (getPdptIndex vptr <<< wordSizeBits) ∧ WalkAt aag σ t := by
  unfold lookupPdptSlot at h
  rcases bindE_mem h with ⟨a1, s1, h1, h2⟩ | ⟨e, s1, h1, rfl⟩
  · obtain ⟨hae, hs1⟩ := Prod.mk.inj (returnOkE_mem h1)
    have ha1 : a1 = lookupPml4Slot v vptr := Except.ok.inj hae
    subst ha1
    subst hs1
    rcases bindE_mem h2 with ⟨a2, s2, h3, h4⟩ | ⟨e, s2, h3, rfl⟩
    · obtain ⟨pe, s3, h5, e5⟩ := liftE_mem h3
      obtain ⟨he2, hs2⟩ := Prod.mk.inj e5
      have he2' := Except.ok.inj he2
      subst hs2
      subst he2'
      have hi : (getPml4Index vptr).toNat < 512 := idx_lt vptr _
      obtain ⟨hs3, f, hk, hpe⟩ := getPml4e_at (v := v) (i := getPml4Index vptr) hv.al hi h5
      subst hs3
      cases a2 with
      | pdPointerTablePML4E tab at' r =>
        dsimp only at h4
        have h4a := returnOk_bind_mem h4
        have h4b := returnOk_bind_mem h4a
        have h6 := returnOk_bind_mem h4b
        have e6 := returnOkE_mem h6
        rw [e6]
        refine ⟨rfl, fun slot hs => ?_⟩
        have hslot : ptrFromPAddr tab + (getPdptIndex vptr <<< wordSizeBits) = slot := Except.ok.inj hs
        exact ⟨ptrFromPAddr tab, hslot.symm, hv.step hp hal hk ⟨_, tab, at', r, hu, hpe.symm, rfl⟩⟩
      | invalidPML4E =>
        have e6 := throwE_mem h4
        rw [e6]
        exact ⟨rfl, fun _ h => by cases h⟩
    · obtain ⟨a, s', -, e'⟩ := liftE_mem h3
      cases e'
  · exact absurd (returnOkE_mem h1) (by intro e; cases e)

/-- **`lookupPdSlot` from a walked PML4**: the PD it names is walked. -/
theorem lookupPdSlot_walk {σ : State Z} (hp : PasRefined aag σ) (hal : VsAligned σ) {v vptr : ObjRef}
    (hv : WalkAt aag σ v) (hu : UserPml4 (ucast 9 (getPml4Index vptr)))
    {y : Except LookupFailure ObjRef × State Z} (h : y ∈ ((lookupPdSlot v vptr : LFMonad Z ObjRef) σ).1) :
    y.2 = σ ∧ ∀ slot, y.1 = .ok slot → ∃ t, slot = t + (getPdIndex vptr <<< wordSizeBits) ∧ WalkAt aag σ t := by
  unfold lookupPdSlot at h
  rcases bindE_mem h with ⟨a1, s1, h1, h2⟩ | ⟨e, s1, h1, rfl⟩
  · obtain ⟨hs1, hw1⟩ := lookupPdptSlot_walk hp hal hv hu h1
    obtain ⟨t, ht, hwt⟩ := hw1 a1 rfl
    subst ht
    subst hs1
    rcases bindE_mem h2 with ⟨a2, s2, h3, h4⟩ | ⟨e, s2, h3, rfl⟩
    · obtain ⟨pe, s3, h5, e5⟩ := liftE_mem h3
      obtain ⟨he2, hs2⟩ := Prod.mk.inj e5
      have he2' := Except.ok.inj he2
      subst hs2
      subst he2'
      have hi : (getPdptIndex vptr).toNat < 512 := idx_lt vptr _
      obtain ⟨hs3, f, hk, hpe⟩ := getPdpte_at (v := t) (i := getPdptIndex vptr) hwt.al hi h5
      subst hs3
      cases a2 with
      | pageDirectoryPDPTE tab at' r =>
        dsimp only at h4
        have h4a := returnOk_bind_mem h4
        have h4b := returnOk_bind_mem h4a
        have h6 := returnOk_bind_mem h4b
        have e6 := returnOkE_mem h6
        rw [e6]
        refine ⟨rfl, fun slot hs => ?_⟩
        have hslot : ptrFromPAddr tab + (getPdIndex vptr <<< wordSizeBits) = slot := Except.ok.inj hs
        exact ⟨ptrFromPAddr tab, hslot.symm, hwt.step hp hal hk ⟨_, tab, at', r, hpe.symm, rfl⟩⟩
      | _ =>
        first
        | (have e6 := throwE_mem h4
           rw [e6]
           exact ⟨rfl, fun _ h => by cases h⟩)
        | (dsimp only at h4
           have e6 := throwE_mem h4
           rw [e6]
           exact ⟨rfl, fun _ h => by cases h⟩)
    · obtain ⟨a, s', -, e'⟩ := liftE_mem h3
      cases e'
  · exact ⟨(lookupPdptSlot_walk hp hal hv hu h1).1, fun _ h => by cases h⟩

/-- **`lookupPtSlot` from a walked PML4**: the PT it names is walked. -/
theorem lookupPtSlot_walk {σ : State Z} (hp : PasRefined aag σ) (hal : VsAligned σ) {v vptr : ObjRef}
    (hv : WalkAt aag σ v) (hu : UserPml4 (ucast 9 (getPml4Index vptr)))
    {y : Except LookupFailure ObjRef × State Z} (h : y ∈ ((lookupPtSlot v vptr : LFMonad Z ObjRef) σ).1) :
    y.2 = σ ∧ ∀ slot, y.1 = .ok slot → ∃ t, slot = t + (getPtIndex vptr <<< wordSizeBits) ∧ WalkAt aag σ t := by
  unfold lookupPtSlot at h
  rcases bindE_mem h with ⟨a1, s1, h1, h2⟩ | ⟨e, s1, h1, rfl⟩
  · obtain ⟨hs1, hw1⟩ := lookupPdSlot_walk hp hal hv hu h1
    obtain ⟨t, ht, hwt⟩ := hw1 a1 rfl
    subst ht
    subst hs1
    rcases bindE_mem h2 with ⟨a2, s2, h3, h4⟩ | ⟨e, s2, h3, rfl⟩
    · obtain ⟨pe, s3, h5, e5⟩ := liftE_mem h3
      obtain ⟨he2, hs2⟩ := Prod.mk.inj e5
      have he2' := Except.ok.inj he2
      subst hs2
      subst he2'
      have hi : (getPdIndex vptr).toNat < 512 := idx_lt vptr _
      obtain ⟨hs3, f, hk, hpe⟩ := getPde_at (v := t) (i := getPdIndex vptr) hwt.al hi h5
      subst hs3
      cases a2 with
      | pageTablePDE tab at' r =>
        dsimp only at h4
        have h4a := returnOk_bind_mem h4
        have h4b := returnOk_bind_mem h4a
        have h6 := returnOk_bind_mem h4b
        have e6 := returnOkE_mem h6
        rw [e6]
        refine ⟨rfl, fun slot hs => ?_⟩
        have hslot : ptrFromPAddr tab + (getPtIndex vptr <<< wordSizeBits) = slot := Except.ok.inj hs
        exact ⟨ptrFromPAddr tab, hslot.symm, hwt.step hp hal hk ⟨_, tab, at', r, hpe.symm, rfl⟩⟩
      | _ =>
        first
        | (have e6 := throwE_mem h4
           rw [e6]
           exact ⟨rfl, fun _ h => by cases h⟩)
        | (dsimp only at h4
           have e6 := throwE_mem h4
           rw [e6]
           exact ⟨rfl, fun _ h => by cases h⟩)
    · obtain ⟨a, s', -, e'⟩ := liftE_mem h3
      cases e'
  · exact ⟨(lookupPdSlot_walk hp hal hv hu h1).1, fun _ h => by cases h⟩

theorem aligned_mod {r : ObjRef} (h : isAligned r pml4Bits) : r.toNat % 4096 = 0 :=
  Nat.mod_eq_zero_of_dvd (by
    have h12 : 2 ^ pml4Bits = 4096 := by decide
    unfold isAligned at h
    rwa [h12] at h)

/-- **`findVspaceForAsid` of an ASID of the subject** names a walked root: reached from the ASID table, aligned (`RootAlignedA`) and the
subject's (the `lookup` edge of the policy). -/
theorem findVspaceForAsid_walk {σ : State Z} (hp : PasRefined aag σ) (hra : RootAlignedA σ) {asid : Asid}
    (hasid : aag.asidAbs asid = aag.subject) {y : Except LookupFailure ObjRef × State Z}
    (h : y ∈ ((findVspaceForAsid asid : LFMonad Z ObjRef) σ).1) :
    y.2 = σ ∧ ∀ v, y.1 = .ok v → WalkAt aag σ v := by
  unfold findVspaceForAsid at h
  dsimp only at h
  rcases bindE_mem h with ⟨a0, s0, h0, h0'⟩ | ⟨e, s0, h0, rfl⟩
  · obtain ⟨u, s', hu1, e1⟩ := liftE_mem h0
    have hs' : s' = σ := (Prod.mk.inj hu1.2).2
    have hs0 : s0 = σ := (Prod.mk.inj e1).2.trans hs'
    rw [hs0] at h0'
    rcases bindE_mem h0' with ⟨a1, s1, h1, h1'⟩ | ⟨e, s1, h1, rfl⟩
    · obtain ⟨t, s2, hg, e2⟩ := liftE_mem h1
      have hs1 : s1 = σ := (Prod.mk.inj e2).2.trans (Prod.mk.inj hg).2
      have ha1 : a1 = σ.archState.x64AsidTable := (Except.ok.inj (Prod.mk.inj e2).1).trans (Prod.mk.inj hg).1
      rw [hs1] at h1'
      rcases bindE_mem h1' with ⟨a2, s3, h2, h3⟩ | ⟨e, s3, h2, rfl⟩
      · obtain ⟨hae, hs3⟩ := Prod.mk.inj (returnOkE_mem h2)
        have ha2 : a2 = a1 (asidHighBitsOf asid) := Except.ok.inj hae
        rw [hs3] at h3
        cases a2 with
        | none =>
          dsimp only at h3
          rcases bindE_mem h3 with ⟨a4, s4, h4, h4'⟩ | ⟨e, s4, h4, rfl⟩
          · exact absurd (throwE_mem h4) (by intro e; cases e)
          · exact ⟨(Prod.mk.inj (throwE_mem h4)).2, fun _ hh => by cases hh⟩
        | some ptr =>
          dsimp only at h3
          rcases bindE_mem h3 with ⟨a4, s4, h4, h4'⟩ | ⟨e, s4, h4, rfl⟩
          · obtain ⟨pool, s5, h5, e5⟩ := liftE_mem h4
            obtain ⟨hk, hs5⟩ := getAsidPool_mem h5
            have hs4 : s4 = σ := (Prod.mk.inj e5).2.trans hs5
            rw [hs4] at h4'
            rcases bindE_mem h4' with ⟨a6, s6, h6, h7⟩ | ⟨e, s6, h6, rfl⟩
            · obtain ⟨hae6, hs6⟩ := Prod.mk.inj (returnOkE_mem h6)
              have ha6 : a6 = nativeAsidRoot (a4 (asidLowBitsOf asid)) := Except.ok.inj hae6
              have ha4 : a4 = pool := Except.ok.inj (Prod.mk.inj e5).1
              rw [hs6] at h7
              cases a6 with
              | none =>
                have e7 := throwE_mem h7
                rw [e7]
                exact ⟨rfl, fun _ hh => by cases hh⟩
              | some r =>
                have e7 := returnOkE_mem h7
                rw [e7]
                refine ⟨rfl, fun v hv => ?_⟩
                have hvr : r = v := Except.ok.inj hv
                subst hvr
                have htab : σ.archState.x64AsidTable (asidHighBitsOf asid) = some ptr := by rw [← ha1, ← ha2]
                have hnat : nativeAsidRoot (pool (asidLowBitsOf asid)) = some r := by rw [← ha4, ← ha6]
                have hpe : PoolEnt (.archObj (.asidPool pool)) r := ⟨_, hnat⟩
                have hlk := hp.asids _ _ _ (StateAsidsToPolicy.lookup asid ptr r htab ⟨pool, hk, hnat⟩)
                rw [hasid] at hlk
                exact ⟨.root ptr r _ (.pool _ ptr pool htab hk) hk hpe, aligned_mod (hra _ ptr _ r htab hk hpe),
                  (hp.wf.1 _ hlk).symm⟩
            · exact absurd (returnOkE_mem h6) (by intro e; cases e)
          · obtain ⟨a, s', -, e'⟩ := liftE_mem h4
            cases e'
      · exact ⟨(Prod.mk.inj (returnOkE_mem h2)).2, fun _ hh => by cases hh⟩
    · obtain ⟨a, s', -, e'⟩ := liftE_mem h1
      cases e'
  · obtain ⟨a, s', -, e'⟩ := liftE_mem h0
    cases e'

end

end Fl4Proofs.P4
