/-
P4 (DESIGN.md §9), S4a, AArch64: **`unmapPage` and `unmapPageTable` keep `Integrity` and `PasRefined`** (l4v
`unmap_page_pas_refined`, `unmap_page_table_pas_refined` with the integrity half of `unmap_page_respects`,
`unmap_page_table_respects`).

* `PIVEat`, `catch_pive`: the `NonDetE.catch … return ()` wrapper keeps whatever its body keeps on every outcome.
* `findVspaceForAsid_mem`, `getPte_mem`, `unlessE_bind_mem`: the monadic plumbing.
* `ptLookupSlot_reach`, `ptLookupFromLevelN_reach`: the slot a lookup returns lies in an aligned, `VsReach`ed table that
  inherits any property `P` passing from a table to its children (here: the subject's label).
* `unmapPage_step`, `unmapPageTable_step`: premises `PasRefined`, `RootAlignedA σ` ([J-align]) and that the ASID is the
  subject's.
-/
import Fl4ProofsA64.P4.AcVsAsid
import Fl4ProofsA64.P4.AcUtIVE
import Fl4ProofsA64.P4.AcVsShrink

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- A step that only rewrites VSpace objects and the machine state: same non-VSpace objects (so same caps, TCBs,
thread states), CDT, original-cap flags, IRQ nodes and ASID table. -/
structure VsStep (σ σ' : State Z) : Prop where
  nv : NvEq σ σ'
  cdt : σ'.cdt = σ.cdt
  orig : σ'.isOriginalCap = σ.isOriginalCap
  irq : σ'.interruptIrqNode = σ.interruptIrqNode
  asid : σ'.archState.armAsidTable = σ.archState.armAsidTable
  ra : RootAlignedA σ → RootAlignedA σ'

/-- One object is rewritten: no new pool entry, and an Ext object stays one. -/
theorem RootAlignedA.write {σ : State Z} {p : ObjRef} {old new : KernelObject} (h : σ.kheap p = some old)
    (hpe : ∀ r, PoolEnt new r → PoolEnt old r) (hx : (∃ e, old = .archObj (.ext e)) → ∃ e, new = .archObj (.ext e))
    (A : RootAlignedA σ) : RootAlignedA (updHeap σ p new) := by
  intro hi pl ko r htab hk hp hnx
  have old_of : ∃ ko0, σ.kheap pl = some ko0 ∧ PoolEnt ko0 r := by
    by_cases e : pl = p
    · subst e
      simp only [updHeap, Function.update_self, Option.some.injEq] at hk
      subst hk
      exact ⟨old, h, hpe r hp⟩
    · exact ⟨ko, by simpa [updHeap, Function.update_of_ne e] using hk, hp⟩
  obtain ⟨ko0, hk0, hp0⟩ := old_of
  refine A hi pl ko0 r htab hk0 hp0 (fun x hxr => ?_)
  by_cases e : r = p
  · subst e
    obtain ⟨x', ex⟩ := hx ⟨x, Option.some.inj (h.symm.trans hxr)⟩
    exact hnx x' (by simp [updHeap, ex])
  · exact hnx x (by simpa [updHeap, Function.update_of_ne e] using hxr)

theorem RootAlignedA.shrinkTable {σ σ' : State Z} (hk : σ'.kheap = σ.kheap)
    (ht : ∀ hi pl, σ'.archState.armAsidTable hi = some pl → σ.archState.armAsidTable hi = some pl)
    (A : RootAlignedA σ) : RootAlignedA σ' := fun hi pl ko r htab hko hp hnx =>
  A hi pl ko r (ht hi pl htab) (by rw [← hk]; exact hko) hp (fun x => by rw [← hk]; exact hnx x)

/-- `NvEq`, keeping the ASID roots aligned. -/
def NvRa (σ σ' : State Z) : Prop := NvEq σ σ' ∧ (RootAlignedA σ → RootAlignedA σ')

theorem NvRa.refl (σ : State Z) : NvRa σ σ := ⟨fun _ _ _ => Iff.rfl, id⟩

theorem NvRa.trans {σ σ' σ'' : State Z} (h1 : NvRa σ σ') (h2 : NvRa σ' σ'') : NvRa σ σ'' :=
  ⟨fun q ko hv => (h2.1 q ko hv).trans (h1.1 q ko hv), fun h => h2.2 (h1.2 h)⟩

theorem VsStep.refl (σ : State Z) : VsStep σ σ where
  nv := fun _ _ _ => Iff.rfl
  cdt := rfl
  orig := rfl
  irq := rfl
  asid := rfl
  ra := id

theorem VsStep.trans {σ σ' σ'' : State Z} (h1 : VsStep σ σ') (h2 : VsStep σ' σ'') : VsStep σ σ'' where
  nv := fun q ko hv => (h2.nv q ko hv).trans (h1.nv q ko hv)
  cdt := h2.cdt.trans h1.cdt
  orig := h2.orig.trans h1.orig
  irq := h2.irq.trans h1.irq
  asid := h2.asid.trans h1.asid
  ra h := h2.ra (h1.ra h)

theorem VsStep.of_mOnly {σ σ' : State Z} (h : MOnly σ σ') : VsStep σ σ' := by
  obtain ⟨ms, rfl, -⟩ := h
  exact { nv := fun _ _ _ => Iff.rfl, cdt := rfl, orig := rfl, irq := rfl, asid := rfl, ra := id }

/-- `m` keeps `Integrity`, `PasRefined` and `VsStep` on every outcome from the state `σ`. -/
def PIVEat (aag : PASA L) {ε α : Type} (σ : State Z) (m : NonDetE (State Z) ε α) : Prop :=
  ∀ y ∈ (m σ).1, Integrity aag σ y.2 ∧ PasRefined aag y.2 ∧ VsStep σ y.2

theorem catch_pive {ε : Type} {m : NonDetE (State Z) ε Unit} {σ : State Z} (hm : PIVEat aag σ m) {x : Unit × State Z}
    (h : x ∈ ((NonDetE.catch m (fun _ => return ()) : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ VsStep σ x.2 := by
  unfold NonDetE.catch at h
  obtain ⟨⟨r, s'⟩, hr, h2⟩ := bind_mem h
  have hx : x.2 = s' := by
    cases r with
    | ok a => have : x = (a, s') := h2; rw [this]
    | error e => have : x = ((), s') := h2; rw [this]
  rw [hx]
  exact hm _ hr

theorem bindE_liftE_mem {ε α β : Type} {σ : State Z} {m : SMonad Z α} {f : α → NonDetE (State Z) ε β}
    {y : Except ε β × State Z} (h : y ∈ ((NonDetE.liftE m >>= f : NonDetE (State Z) ε β) σ).1) :
    ∃ a s', (a, s') ∈ (m σ).1 ∧ y ∈ ((f a) s').1 := by
  rcases bindE_mem h with ⟨a, s', h1, h2⟩ | ⟨e, s', h1, -⟩
  · obtain ⟨a', s'', ha, e'⟩ := liftE_mem h1
    have e3 := Except.ok.inj (Prod.mk.inj e').1
    have e4 := (Prod.mk.inj e').2
    subst e3
    subst e4
    exact ⟨a, s', ha, h2⟩
  · obtain ⟨a', s'', -, e'⟩ := liftE_mem h1
    exact absurd (Prod.mk.inj e').1 (by intro x; cases x)

theorem unlessE_bind_mem {ε β : Type} {σ : State Z} {c : Prop} [Decidable c] {e : ε}
    {f : Unit → NonDetE (State Z) ε β} {y : Except ε β × State Z}
    (h : y ∈ ((NonDetE.unlessE c (NonDetE.throwError e) >>= f : NonDetE (State Z) ε β) σ).1) :
    (c ∧ y ∈ ((f ()) σ).1) ∨ (¬ c ∧ y = (Except.error e, σ)) := by
  unfold NonDetE.unlessE at h
  by_cases hc : c
  · rw [if_pos hc] at h
    left
    refine ⟨hc, ?_⟩
    rcases bindE_mem h with ⟨a, s', h1, h2⟩ | ⟨e', s', h1, h2⟩
    · have h1' : (Except.ok a, s') ∈ ((NonDetE.returnOk () : NonDetE (State Z) ε Unit) σ).1 := h1
      have e1 := (Prod.mk.inj (returnOkE_mem h1')).2
      subst e1
      exact h2
    · have h1' : (Except.error e', s') ∈ ((NonDetE.returnOk () : NonDetE (State Z) ε Unit) σ).1 := h1
      exact absurd (Prod.mk.inj (returnOkE_mem h1')).1 (by intro x; cases x)
  · rw [if_neg hc] at h
    right
    refine ⟨hc, ?_⟩
    rcases bindE_mem h with ⟨a, s', h1, h2⟩ | ⟨e', s', h1, h2⟩
    · exact absurd (Prod.mk.inj (throwE_mem h1)).1 (by intro x; cases x)
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (throwE_mem h1)
      cases e1
      cases e2
      exact h2

theorem getsThe_memV {α : Type} {f : State Z → Option α} {σ : State Z} {y : α × State Z}
    (h : y ∈ ((NonDet.getsThe f : SMonad Z α) σ).1) : f σ = some y.1 ∧ y.2 = σ := by
  unfold NonDet.getsThe at h
  cases hf : f σ with
  | none => simp [hf, NonDet.assertOpt, NonDet.fail] at h
  | some a =>
    simp [hf, NonDet.assertOpt, NonDet.pure] at h
    subst h
    exact ⟨rfl, rfl⟩

theorem getPte_mem {σ : State Z} {ptT : PtType} {p : ObjRef} {y : PTE × State Z}
    (h : y ∈ ((getPte ptT p : SMonad Z PTE) σ).1) : ptesOf σ ptT p = some y.1 ∧ y.2 = σ := by
  unfold getPte NonDet.getsMap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (ptesOf σ ptT, σ) := hy1
  subst e1
  cases hh : ptesOf σ ptT p with
  | none => simp [hh, NonDet.assertOpt, NonDet.fail] at h1
  | some v => simp [hh, NonDet.assertOpt, NonDet.pure] at h1; rw [h1]; exact ⟨rfl, rfl⟩

theorem VsStep.storePte {σ : State Z} {ptT : PtType} {p : ObjRef} {pte : PTE} {x : Unit × State Z}
    (h : x ∈ ((storePte ptT p pte : SMonad Z Unit) σ).1) : VsStep σ x.2 := by
  obtain ⟨pt, hk, rfl⟩ := storePte_mem h
  refine { nv := fun q ko hnv => ?_, cdt := rfl, orig := rfl, irq := rfl, asid := rfl
           ra := RootAlignedA.write hk (fun _ h => by simp [PoolEnt] at h) (fun ⟨_, e⟩ => by cases e) }
  by_cases hq : q = tableBase ptT p
  · subst hq
    constructor
    · intro e
      simp only [updHeap, Function.update_self, Option.some.injEq] at e
      subst e
      exact absurd (by simp [IsVsObj]) hnv
    · intro e
      rw [hk] at e
      cases Option.some.inj e
      exact absurd (by simp [IsVsObj]) hnv
  · simp [updHeap, Function.update_of_ne hq]

theorem rootShift_noext {o : Option KernelObject} (h : ∀ e, o ≠ some (.archObj (.ext e))) :
    rootShift o = ptBitsLeft maxPtLevel := by
  rcases o with _ | ko
  · rfl
  · rcases ko with _ | _ | _ | _ | _ | _ | ao
    all_goals try rfl
    cases ao <;> first | rfl | exact absurd rfl (h _)

theorem findVspaceForAsid_mem {σ : State Z} {asid : Asid} {y}
    (h : y ∈ ((findVspaceForAsid asid : LFMonad Z ObjRef) σ).1) :
    y.2 = σ ∧ ∀ r, y.1 = Except.ok r → vspaceForAsid asid σ = some r ∧ ∀ e, σ.kheap r ≠ some (.archObj (.ext e)) := by
  unfold findVspaceForAsid at h
  obtain ⟨vo, s1, h1, h2⟩ := bindE_liftE_mem h
  have e1 : (vo, s1) = (vspaceForAsid asid σ, σ) := h1
  obtain ⟨e1a, e1b⟩ := Prod.mk.inj e1
  have e1b' := e1b.symm
  subst e1b'
  obtain ⟨vo2, s2, h3, h4⟩ := bindE_liftE_mem h2
  have e2 : (vo2, s2) = (vo.filter fun r => match σ.kheap r with | some (.archObj (.ext _)) => false | _ => true, σ) := h3
  obtain ⟨e2a, e2b⟩ := Prod.mk.inj e2
  have e2b' := e2b.symm
  subst e2b'
  rw [e2a] at h4
  cases hv : vo.filter (fun r => match σ.kheap r with | some (.archObj (.ext _)) => false | _ => true) with
  | none =>
    rw [hv] at h4
    have := throwE_mem h4
    subst this
    exact ⟨rfl, fun r hr => by cases hr⟩
  | some r0 =>
    rw [hv] at h4
    have h4' : y ∈ ((NonDetE.returnOk r0 : NonDetE (State Z) LookupFailure ObjRef) σ).1 := h4
    have := returnOkE_mem h4'
    subst this
    refine ⟨rfl, fun r hr => ?_⟩
    have hr0 : r0 = r := Except.ok.inj hr
    subst hr0
    cases hvo : vo with
    | none => rw [hvo] at hv; simp at hv
    | some v =>
      rw [hvo] at hv
      have key : v = r0 ∧ ∀ e, σ.kheap v ≠ some (.archObj (.ext e)) := by
        cases hkv : σ.kheap v with
        | none => exact ⟨by simpa [Option.filter, hkv] using hv, by simp [hkv]⟩
        | some ko =>
          rcases ko with _ | _ | _ | _ | _ | _ | ao
          all_goals try exact ⟨by simpa [Option.filter, hkv] using hv, by simp [hkv]⟩
          cases ao <;> first
            | (exfalso; simp [Option.filter, hkv] at hv; done)
            | exact ⟨by simpa [Option.filter, hkv] using hv, by simp [hkv]⟩
      obtain ⟨hv', hne⟩ := key
      subst hv'
      exact ⟨by rw [← e1a, hvo], fun e he => hne e he⟩

theorem owned_child {σ : State Z} (hp : PasRefined aag σ) {q : ObjRef} {sh : Nat} {ko : KernelObject} {e : PTE}
    (hr : VsReach σ q sh) (hk : σ.kheap q = some ko) (hpe : PteIn ko e) (ht : e.isPageTablePTE = true)
    (hsh : pageBits < sh) (hq : aag.objAbs q = aag.subject) : aag.objAbs (pptrFromPte e) = aag.subject := by
  have hedge : (pptrFromPte e, Auth.control) ∈ stateVrefs σ q :=
    ⟨sh, ko, hr, hk, Or.inr ⟨e, hpe, hsh, Or.inr ⟨ht, by rfl⟩⟩⟩
  have := hp.objs q .control _ (.vref q _ .control hedge)
  rw [hq] at this
  exact (hp.wf.1 _ this).symm

theorem maxPtLevel_val : maxPtLevel.val ≤ 3 := by decide

theorem levelType_max : levelType maxPtLevel = .vsRootPtT := by unfold levelType; simp

theorem ptLookupSlot_reach {σ : State Z} (P : ObjRef → Prop)
    (hP : ∀ q sh ko e, σ.kheap q = some ko → PteIn ko e → e.isPageTablePTE = true → VsReach σ q sh → pageBits < sh →
      P q → P (pptrFromPte e))
    {top : ObjRef} {vptr : VSpaceRef} {lev : VmLevel} {slot : ObjRef}
    (hw : ptLookupSlot top vptr (ptesOf σ) = some (lev, slot))
    (hal : isAligned top (ptBits .vsRootPtT)) (hr : VsReach σ top (ptBitsLeft maxPtLevel)) (hq : P top) :
    ∃ q, tableBase (levelType lev) slot = q ∧ VsReach σ q (ptBitsLeft lev) ∧ P q := by
  unfold ptLookupSlot ptLookupSlotFromLevel at hw
  rw [lookup_bind_eq] at hw
  cases hwk : ptWalk maxPtLevel 0 top vptr (ptesOf σ) with
  | none => rw [hwk] at hw; simp at hw
  | some r =>
    obtain ⟨l', p'⟩ := r
    rw [hwk] at hw
    simp [Lookup.oreturn] at hw
    obtain ⟨rfl, rfl⟩ := hw
    unfold ptWalk at hwk
    rw [← levelType_max] at hal
    obtain ⟨hl, hal', hr', hq'⟩ := ptWalkN_reachP P hP _ _ _ _ _ _ _ maxPtLevel_val hwk hal hr hq
    exact ⟨p', tableBase_ptSlotOffset vptr hal', hr', hq'⟩

theorem ptLookupFromLevelN_reach {σ : State Z} (P : ObjRef → Prop)
    (hP : ∀ q sh ko e, σ.kheap q = some ko → PteIn ko e → e.isPageTablePTE = true → VsReach σ q sh → pageBits < sh →
      P q → P (pptrFromPte e)) :
    ∀ (n : Nat) (level : VmLevel) (ptPtr : ObjRef) (vptr : VSpaceRef) (target : ObjRef)
      (y : Except LookupFailure (Word × VmLevel) × State Z),
      y ∈ ((ptLookupFromLevelN n level ptPtr vptr target : LFMonad Z (Word × VmLevel)) σ).1 →
      level.val ≤ 3 → isAligned ptPtr (ptBits (levelType level)) → VsReach σ ptPtr (ptBitsLeft level) → P ptPtr →
      y.2 = σ ∧ ∀ slot lev', y.1 = Except.ok (slot, lev') →
        ∃ q, slot = ptSlotOffset lev' q vptr ∧ lev'.val ≤ 3 ∧ isAligned q (ptBits (levelType lev')) ∧
          VsReach σ q (ptBitsLeft lev') ∧ P q
  | 0, level, ptPtr, vptr, target, y, h, hl, hal, hr, hq => by
    unfold ptLookupFromLevelN at h
    rcases unlessE_bind_mem h with ⟨-, h1⟩ | ⟨-, h1⟩
    · have := throwE_mem h1
      subst this
      exact ⟨rfl, fun s l hh => by cases hh⟩
    · subst h1
      exact ⟨rfl, fun s l hh => by cases hh⟩
  | n + 1, level, ptPtr, vptr, target, y, h, hl, hal, hr, hq => by
    unfold ptLookupFromLevelN at h
    rcases unlessE_bind_mem h with ⟨hc, h1⟩ | ⟨-, h1⟩
    · rcases bindE_mem h1 with ⟨sl, s1, h2, h3⟩ | ⟨e, s1, h2, h3⟩
      · have h2' : (Except.ok sl, s1) ∈ ((NonDetE.returnOk (ptSlotOffset level ptPtr vptr) : LFMonad Z ObjRef) σ).1 := h2
        have e2 := returnOkE_mem h2'
        obtain ⟨e2a, e2b⟩ := Prod.mk.inj e2
        cases e2a
        have e2b' := e2b.symm
        subst e2b'
        obtain ⟨pte, s2, h4, h5⟩ := bindE_liftE_mem h3
        obtain ⟨hg, hs2⟩ := getsThe_memV h4
        have hs2' := hs2.symm
        subst hs2'
        rcases unlessE_bind_mem h5 with ⟨hpt, h6⟩ | ⟨-, h6⟩
        · have h6' : y ∈ ((NonDetE.returnOk (pptrFromPte pte) >>= fun ptr =>
              if ptr = target then NonDetE.returnOk (ptSlotOffset level ptPtr vptr, level)
              else ptLookupFromLevelN n (level - 1) ptr vptr target : LFMonad Z (Word × VmLevel)) σ).1 := h6
          rcases bindE_mem h6' with ⟨ptr, s3, h7, h8⟩ | ⟨e, s3, h7, h8⟩
          · have h7' : (Except.ok ptr, s3) ∈ ((NonDetE.returnOk (pptrFromPte pte) : LFMonad Z ObjRef) σ).1 := h7
            have e7 := returnOkE_mem h7'
            obtain ⟨e7a, e7b⟩ := Prod.mk.inj e7
            have e7a' := Except.ok.inj e7a
            subst e7a'
            have e7b' := e7b.symm
            subst e7b'
            by_cases hpe : pptrFromPte pte = target
            · rw [if_pos hpe] at h8
              have := returnOkE_mem h8
              subst this
              refine ⟨rfl, fun slot lev' hh => ?_⟩
              have hh' := Except.ok.inj hh
              obtain ⟨e1, e2⟩ := Prod.mk.inj hh'
              subst e1
              subst e2
              exact ⟨ptPtr, rfl, hl, hal, hr, hq⟩
            · rw [if_neg hpe] at h8
              obtain ⟨hl', hal', hch, hPc⟩ := walk_step hl (lt_val_of_lt hc) hg hpt hal hr P hP hq
              exact ptLookupFromLevelN_reach P hP n (level - 1) _ vptr target y h8 hl' hal' hch hPc
          · have h7' : (Except.error e, s3) ∈ ((NonDetE.returnOk (pptrFromPte pte) : LFMonad Z ObjRef) σ).1 := h7
            exact absurd (Prod.mk.inj (returnOkE_mem h7')).1 (by intro x; cases x)
        · subst h6
          exact ⟨rfl, fun s l hh => by cases hh⟩
      · have h2' : (Except.error e, s1) ∈ ((NonDetE.returnOk (ptSlotOffset level ptPtr vptr) : LFMonad Z ObjRef) σ).1 := h2
        exact absurd (Prod.mk.inj (returnOkE_mem h2')).1 (by intro x; cases x)
    · subst h1
      exact ⟨rfl, fun s l hh => by cases hh⟩

theorem invalidateTlbByAsid_mon (asid : Asid) {σ : State Z} {x : Unit × State Z}
    (h : x ∈ ((invalidateTlbByAsid asid : SMonad Z Unit) σ).1) : MOnly σ x.2 := by
  unfold invalidateTlbByAsid loadVmid at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨y0, hy0, h0⟩ := bind_mem hy1
  have e0 : y0 = (asidMap σ, σ) := hy0
  have e1 : y1 = (asidMap σ asid, σ) := by subst e0; exact h0
  subst e1
  cases hm : asidMap σ asid with
  | none =>
    simp only [hm] at h1
    have : x = ((), σ) := h1
    subst this
    exact MOnly.refl _
  | some v =>
    simp only [hm] at h1
    exact doMachineOp_MOnly (machineOpLift_keep _) h1

theorem invalidateTlbByAsidVa_mon (asid : Asid) (va : VSpaceRef) {σ : State Z} {x : Unit × State Z}
    (h : x ∈ ((invalidateTlbByAsidVa asid va : SMonad Z Unit) σ).1) : MOnly σ x.2 := by
  unfold invalidateTlbByAsidVa loadVmid at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨y0, hy0, h0⟩ := bind_mem hy1
  have e0 : y0 = (asidMap σ, σ) := hy0
  have e1 : y1 = (asidMap σ asid, σ) := by subst e0; exact h0
  subst e1
  cases hm : asidMap σ asid with
  | none =>
    simp only [hm] at h1
    have : x = ((), σ) := h1
    subst this
    exact MOnly.refl _
  | some v =>
    simp only [hm] at h1
    exact doMachineOp_MOnly (machineOpLift_keep _) h1

/-- The common tail of an unmap: write an invalid entry into an owned table, clean the cache, flush the TLB. -/
theorem unmapTail_step {σ : State Z} (hp : PasRefined aag σ) {ptT : PtType} {slot : ObjRef}
    (hown : aag.objAbs (tableBase ptT slot) = aag.subject) {tlb : SMonad Z Unit}
    (ht : ∀ s (y : Unit × State Z), y ∈ (tlb s).1 → MOnly s y.2)
    {y : Except LookupFailure Unit × State Z}
    (h : y ∈ ((NonDetE.liftE (storePte ptT slot .invalidPTE) >>= fun _ =>
      NonDetE.liftE (doMachineOp (cleanByVA_PoU slot (addrFromPPtr slot))) >>= fun _ =>
      NonDetE.liftE tlb : NonDetE (State Z) LookupFailure Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 ∧ VsStep σ y.2 := by
  obtain ⟨a, s1, h1, h2⟩ := bindE_liftE_mem h
  obtain ⟨i1, p1⟩ := storePte_invalid_step hp hown h1
  have v1 := VsStep.storePte h1
  obtain ⟨b, s2, h3, h4⟩ := bindE_liftE_mem h2
  have m2 := doMachineOp_MOnly (machineOpLift_keep _) h3
  obtain ⟨i2, p2, -⟩ := MOnly.step p1 m2
  obtain ⟨c, s3, h5, h6⟩ := liftE_mem h4
  have m3 := ht s2 (c, s3) h5
  obtain ⟨i3, p3, -⟩ := MOnly.step p2 m3
  have e : y = (Except.ok c, s3) := h6
  subst e
  exact ⟨Integrity.trans i1 (Integrity.trans i2 i3), p3,
    v1.trans ((VsStep.of_mOnly m2).trans (VsStep.of_mOnly m3))⟩

/-- **`unmapPage` keeps `Integrity` and `PasRefined`** when the ASID is the subject's. -/
theorem unmapPage_step {σ : State Z} (hp : PasRefined aag σ) (hroot : RootAlignedA σ) (pgsz : VMPageSize) (asid : Asid)
    (vptr : VSpaceRef) (pptr : ObjRef) (hasid : aag.asidAbs asid = aag.subject) {x : Unit × State Z}
    (h : x ∈ ((unmapPage pgsz asid vptr pptr : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ VsStep σ x.2 := by
  refine catch_pive (fun y hy => ?_) h
  rcases bindE_mem hy with ⟨top, s1, h1, h2⟩ | ⟨e, s1, h1, e1⟩
  · obtain ⟨hs1, hok⟩ := findVspaceForAsid_mem h1
    simp only at hs1
    have hs1' := hs1.symm
    subst hs1'
    obtain ⟨hv, hnx⟩ := hok top rfl
    obtain ⟨hreach, pl, f, hk, hpe, ht⟩ := vspaceForAsid_reach hv
    have hal := hroot _ pl _ top ht hk hpe (fun e he => hnx e he)
    have hsh := rootShift_noext (fun e he => hnx e he)
    rw [hsh] at hreach
    have hto := vspaceForAsid_owned hp hv hasid
    obtain ⟨⟨lev, slot⟩, s2, h3, h4⟩ := bindE_liftE_mem h2
    obtain ⟨hl, hs2⟩ := getsThe_memV h3
    have hs2' := hs2.symm
    subst hs2'
    obtain ⟨q, hq, -, hP⟩ := ptLookupSlot_reach (fun q => aag.objAbs q = aag.subject)
      (fun q sh ko e hk hpe ht hr hsh hq => owned_child hp hr hk hpe ht hsh hq) hl hal hreach hto
    rcases unlessE_bind_mem h4 with ⟨-, h5⟩ | ⟨-, h5⟩
    · obtain ⟨pte, s3, h6, h7⟩ := bindE_liftE_mem h5
      obtain ⟨-, hs3⟩ := getPte_mem h6
      simp only at hs3
      have hs3' := hs3.symm
      subst hs3'
      rcases unlessE_bind_mem h7 with ⟨-, h8⟩ | ⟨-, h8⟩
      · exact unmapTail_step hp (by rw [hq]; exact hP) (fun s y hy => invalidateTlbByAsidVa_mon asid vptr hy) h8
      · subst h8; exact ⟨Integrity.refl _ _, hp, VsStep.refl _⟩
    · subst h5; exact ⟨Integrity.refl _ _, hp, VsStep.refl _⟩
  · obtain ⟨hs1, -⟩ := findVspaceForAsid_mem h1
    simp only at hs1
    have hs1' := hs1.symm
    subst hs1'
    rw [e1]
    exact ⟨Integrity.refl _ _, hp, VsStep.refl _⟩

/-- **`unmapPageTable` keeps `Integrity` and `PasRefined`** when the ASID is the subject's. -/
theorem unmapPageTable_step {σ : State Z} (hp : PasRefined aag σ) (hroot : RootAlignedA σ) (asid : Asid)
    (vaddr : VSpaceRef) (pt : ObjRef) (hasid : aag.asidAbs asid = aag.subject) {x : Unit × State Z}
    (h : x ∈ ((unmapPageTable asid vaddr pt : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ VsStep σ x.2 := by
  refine catch_pive (fun y hy => ?_) h
  rcases bindE_mem hy with ⟨top, s1, h1, h2⟩ | ⟨e, s1, h1, e1⟩
  · obtain ⟨hs1, hok⟩ := findVspaceForAsid_mem h1
    simp only at hs1
    have hs1' := hs1.symm
    subst hs1'
    obtain ⟨hv, hnx⟩ := hok top rfl
    obtain ⟨hreach, pl, f, hk, hpe, ht⟩ := vspaceForAsid_reach hv
    have hal := hroot _ pl _ top ht hk hpe (fun e he => hnx e he)
    have hsh := rootShift_noext (fun e he => hnx e he)
    rw [hsh] at hreach
    have hto := vspaceForAsid_owned hp hv hasid
    have hal' : isAligned top (ptBits (levelType maxPtLevel)) := by rw [levelType_max]; exact hal
    rcases bindE_mem h2 with ⟨⟨slot, lev⟩, s2, h3, h4⟩ | ⟨e, s2, h3, e3⟩
    · have hr := ptLookupFromLevelN_reach (σ := σ) (fun q => aag.objAbs q = aag.subject)
        (fun q sh ko e hk hpe ht hr hsh hq => owned_child hp hr hk hpe ht hsh hq) _ _ _ _ _ _ h3 maxPtLevel_val hal'
        hreach hto
      obtain ⟨hs2, hres⟩ := hr
      simp only at hs2
      have hs2' := hs2.symm
      subst hs2'
      obtain ⟨q, hslot, hl, hal2, hr2, hP⟩ := hres slot lev rfl
      have htb : tableBase (levelType lev) slot = q := by rw [hslot]; exact tableBase_ptSlotOffset vaddr hal2
      exact unmapTail_step hp (by rw [htb]; exact hP) (fun s y hy => invalidateTlbByAsid_mon asid hy) h4
    · obtain ⟨hr, -⟩ := ptLookupFromLevelN_reach (σ := σ) (fun q => aag.objAbs q = aag.subject)
        (fun q sh ko e hk hpe ht hr hsh hq => owned_child hp hr hk hpe ht hsh hq) _ _ _ _ _ _ h3 maxPtLevel_val hal'
        hreach hto
      simp only at hr
      have hr' := hr.symm
      subst hr'
      rw [e3]
      exact ⟨Integrity.refl _ _, hp, VsStep.refl _⟩
  · obtain ⟨hs1, -⟩ := findVspaceForAsid_mem h1
    simp only at hs1
    have hs1' := hs1.symm
    subst hs1'
    rw [e1]
    exact ⟨Integrity.refl _ _, hp, VsStep.refl _⟩

end

end Fl4ProofsA64.P4
