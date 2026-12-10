/-
P4 (DESIGN.md §9), S4a, AArch64: **the spec's page-table walk stays inside `VsReach`** (the bridge between `ptWalkN` /
`ptLookupSlot` and the closure `VsReach`; the walk half of l4v `pt_walk_is_subject`).

* `ptWalkN_reach`: if the walk starts at a table that is aligned and reached with the shift of its level, the table it
  stops at is aligned and reached with the shift of the level it stops at. The only alignment premise is on the *start*
  (the root the ASID pool names): a child table is aligned by construction (`isAligned_pptrFromPte`).
* `ptsOf_some`: `ptsOf σ b = some pt` ⇒ the object at `b` is that page table.

No premises beyond the alignment of the start table.
-/
import Fl4ProofsA64.P4.AcVsAlign

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {Z : Type}

theorem lookup_bind_eq {ρ α β : Type} (x : Fl4Spec.Lookup ρ α) (f : α → Fl4Spec.Lookup ρ β) (r : ρ) :
    (x >>= f) r = Option.bind (x r) (fun a => f a r) := rfl

theorem ptsOf_some {σ : State Z} {b : ObjRef} {pt : PT} (h : ptsOf σ b = some pt) :
    σ.kheap b = some (.archObj (.pageTable pt)) := by
  unfold ptsOf optMap aobjsOf aobjOf ptOf at h
  unfold optMap at h
  cases hk : σ.kheap b with
  | none => rw [hk] at h; simp at h
  | some ko' =>
    rw [hk] at h
    cases ko' with
    | archObj ao =>
      cases ao with
      | pageTable vv => simp at h; subst h; rfl
      | _ => simp at h
    | _ => simp at h

theorem levelPteOf_some {ptT : PtType} {p : ObjRef} {r : ObjRef → Option PT} {e : PTE}
    (h : levelPteOf ptT p r = some e) : ∃ pt, r (tableBase ptT p) = some pt ∧ ptApply pt (tableIndex ptT p) = e := by
  unfold levelPteOf at h
  by_cases ha : isAligned p pteBits
  · cases hr : r (tableBase ptT p) with
    | none => simp [lookup_bind_eq, Lookup.oassert, Lookup.oreturn, Lookup.ofail, oapply, ha, hr] at h
    | some pt =>
      refine ⟨pt, rfl, ?_⟩
      by_cases hty : ptType pt = ptT
      · simp [lookup_bind_eq, Lookup.oassert, Lookup.oreturn, Lookup.ofail, oapply, ha, hr, hty] at h
        exact h
      · simp [lookup_bind_eq, Lookup.oassert, Lookup.oreturn, Lookup.ofail, oapply, ha, hr, hty] at h
  · simp [lookup_bind_eq, Lookup.oassert, Lookup.oreturn, Lookup.ofail, ha] at h

theorem ptApply_pteIn (pt : PT) (idx : Word) : PteIn (.archObj (.pageTable pt)) (ptApply pt idx) := by
  cases pt <;> exact ⟨_, rfl⟩

theorem ptBitsLeft_val (l : VmLevel) (h : l.val ≤ 3) : ptBitsLeft l = 9 * l.val + 12 := by
  have h4 : l ≠ asidPoolLevel := by
    intro e; subst e; revert h; decide
  unfold ptBitsLeft pageBits
  rw [if_neg h4]
  have : ptTranslationBits .normalPtT = 9 := by unfold ptTranslationBits; simp
  rw [this]

theorem level_pred (l : VmLevel) (h0 : 0 < l.val) (h3 : l.val ≤ 3) :
    (l - 1).val = l.val - 1 ∧ levelType (l - 1) = .normalPtT := by
  revert l; decide

/-- One step of a walk: the entry at the slot of level `level` in the aligned, reached table `ptPtr`, when it points to a
table, gives an aligned, reached child one level down; a property `P` that passes to children does too. -/
theorem walk_step {σ : State Z} {level : VmLevel} {ptPtr : ObjRef} {vptr : VSpaceRef} {pte : PTE}
    (hl : level.val ≤ 3) (h0 : 0 < level.val)
    (hp1 : ptesOf σ (levelType level) (ptSlotOffset level ptPtr vptr) = some pte) (ht : pte.isPageTablePTE = true)
    (hal : isAligned ptPtr (ptBits (levelType level))) (hr : VsReach σ ptPtr (ptBitsLeft level))
    (P : ObjRef → Prop)
    (hP : ∀ q sh ko e, σ.kheap q = some ko → PteIn ko e → e.isPageTablePTE = true → VsReach σ q sh → pageBits < sh →
      P q → P (pptrFromPte e))
    (hq : P ptPtr) :
    (level - 1).val ≤ 3 ∧ isAligned (pptrFromPte pte) (ptBits (levelType (level - 1))) ∧
      VsReach σ (pptrFromPte pte) (ptBitsLeft (level - 1)) ∧ P (pptrFromPte pte) := by
  obtain ⟨hv1, hv2⟩ := level_pred level h0 hl
  unfold ptesOf levelPteOf at hp1
  have hp2 := levelPteOf_some hp1
  obtain ⟨pt, hpt, hpe⟩ := hp2
  rw [tableBase_ptSlotOffset vptr hal] at hpt
  have hk := ptsOf_some hpt
  have hpe' : PteIn (.archObj (.pageTable pt)) pte := hpe ▸ ptApply_pteIn pt _
  have hsh : pageBits < ptBitsLeft level := by
    rw [ptBitsLeft_val level hl]; unfold pageBits; omega
  have hch : VsReach σ (pptrFromPte pte) (ptBitsLeft level - 9) :=
    .child ptPtr (ptBitsLeft level) _ pte _ hr hk hpe' ht hsh rfl
  have hl' : (level - 1).val ≤ 3 := by omega
  have hbl : ptBitsLeft (level - 1) = ptBitsLeft level - 9 := by
    rw [ptBitsLeft_val _ hl', ptBitsLeft_val level hl, hv1]; omega
  have hal' : isAligned (pptrFromPte pte) (ptBits (levelType (level - 1))) := by
    rw [hv2]
    have := isAligned_pptrFromPte ht
    have e12 : ptBits .normalPtT = 12 := by
      unfold ptBits tableSize ptTranslationBits pteBits wordSizeBits; simp
    rw [e12]; exact this
  exact ⟨hl', hal', hbl ▸ hch, hP ptPtr _ _ pte hk hpe' ht hr hsh hq⟩

theorem lt_val_of_lt {l : VmLevel} (h : (0 : VmLevel) < l) : 0 < l.val := by
  have := Fin.lt_def.mp h
  simpa using this

theorem ptWalkN_reachP {σ : State Z} (P : ObjRef → Prop)
    (hP : ∀ q sh ko e, σ.kheap q = some ko → PteIn ko e → e.isPageTablePTE = true → VsReach σ q sh → pageBits < sh →
      P q → P (pptrFromPte e)) : ∀ (n : Nat) (level bot : VmLevel) (ptPtr : ObjRef) (vptr : VSpaceRef)
    (lev' : VmLevel) (p' : ObjRef), level.val ≤ 3 →
    ptWalkN n level bot ptPtr vptr (ptesOf σ) = some (lev', p') →
    isAligned ptPtr (ptBits (levelType level)) → VsReach σ ptPtr (ptBitsLeft level) → P ptPtr →
    lev'.val ≤ 3 ∧ isAligned p' (ptBits (levelType lev')) ∧ VsReach σ p' (ptBitsLeft lev') ∧ P p'
  | 0, level, bot, ptPtr, vptr, lev', p', hl, hw, hal, hr, hq => by
    unfold ptWalkN at hw
    have e : (level, ptPtr) = (lev', p') := Option.some.inj hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨hl, hal, hr, hq⟩
  | n + 1, level, bot, ptPtr, vptr, lev', p', hl, hw, hal, hr, hq => by
    unfold ptWalkN at hw
    by_cases hb : bot < level
    · rw [if_pos hb] at hw
      rw [lookup_bind_eq] at hw
      cases hpte : ptesOf σ (levelType level) (ptSlotOffset level ptPtr vptr) with
      | none =>
        have h2 : oapply2 (levelType level) (ptSlotOffset level ptPtr vptr) (ptesOf σ) = none := hpte
        rw [h2] at hw; simp at hw
      | some pte =>
        have hp1 : ptesOf σ (levelType level) (ptSlotOffset level ptPtr vptr) = some pte := hpte
        have h2 : oapply2 (levelType level) (ptSlotOffset level ptPtr vptr) (ptesOf σ) = some pte := hpte
        rw [h2] at hw
        simp only [Option.bind_some] at hw
        by_cases ht : pte.isPageTablePTE = true
        · have hw' : ptWalkN n (level - 1) bot (pptrFromPte pte) vptr (ptesOf σ) = some (lev', p') := by
            rw [if_pos ht] at hw; exact hw
          have h0 : 0 < level.val := by
            have : level.val ≠ 0 := by
              intro e0
              have : level = 0 := Fin.ext e0
              subst this
              exact absurd hb (by simp [Fin.not_lt_zero])
            omega
          obtain ⟨hl', hal', hch, hPc⟩ := walk_step hl h0 hp1 ht hal hr P hP hq
          exact ptWalkN_reachP P hP n (level - 1) bot (pptrFromPte pte) vptr lev' p' hl' hw' hal' hch hPc
        · have hw' : (level, ptPtr) = (lev', p') := by
            rw [if_neg ht] at hw
            exact Option.some.inj hw
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw'
          exact ⟨hl, hal, hr, hq⟩
    · rw [if_neg hb] at hw
      have e : (level, ptPtr) = (lev', p') := Option.some.inj hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨hl, hal, hr, hq⟩

theorem ptWalkN_reach {σ : State Z} (n : Nat) (level bot : VmLevel) (ptPtr : ObjRef) (vptr : VSpaceRef)
    (lev' : VmLevel) (p' : ObjRef) (hl : level.val ≤ 3)
    (hw : ptWalkN n level bot ptPtr vptr (ptesOf σ) = some (lev', p'))
    (hal : isAligned ptPtr (ptBits (levelType level))) (hr : VsReach σ ptPtr (ptBitsLeft level)) :
    lev'.val ≤ 3 ∧ isAligned p' (ptBits (levelType lev')) ∧ VsReach σ p' (ptBitsLeft lev') := by
  obtain ⟨a, b, c, -⟩ := ptWalkN_reachP (σ := σ) (fun _ => True) (fun _ _ _ _ _ _ _ _ _ _ => trivial) n level bot ptPtr
    vptr lev' p' hl hw hal hr trivial
  exact ⟨a, b, c⟩

end

end Fl4ProofsA64.P4
