/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2a, the VSpace unmap witness** (world: `ConfWitVsBaseX`).
`xwv_unmap_witness`: `archPerformInvocation (pageTableUnmap …)` runs on both worlds — `findVspaceForAsid` finds the PML4, the walk reads
the PML4E, PDPTE and PDE, `flushTable` reads the PT, `storePde` clears the PDE, the paging-structure cache is flushed, all 512 PT slots are
written and the cap is rewritten — and `archPerform_rr` applies: entry and exit `PasRefined`, related, different on both sides.
Not covered here: the PT has no valid entry, so `flushTable` reads the PT but issues no single-ASID flush. [P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfWitVsBaseX
import Fl4Proofs.P4.ConfVsInvX
import Fl4Proofs.P4.ConfWitCsRunX
import Fl4Proofs.P4.AcVsWalk

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-! ### The run -/

theorem xwv_ebi {ε α β : Type} {σ : State DetExt} {m : NonDetE (State DetExt) ε α} {f : α → NonDetE (State DetExt) ε β}
    {x : Except ε β × State DetExt} (a : α) (s1 : State DetExt) (h : (Except.ok a, s1) ∈ (m σ).1) (g : x ∈ (f a s1).1) :
    x ∈ ((m >>= f : NonDetE (State DetExt) ε β) σ).1 := ⟨(Except.ok a, s1), h, g⟩

theorem xwv_lift {ε α : Type} {σ s' : State DetExt} {m : SMonad DetExt α} {a : α} (h : (a, s') ∈ (m σ).1) :
    (Except.ok a, s') ∈ ((NonDetE.liftE m : NonDetE (State DetExt) ε α) σ).1 := ⟨(a, s'), h, rfl⟩

/-- A hardware operation has a run, which changes only the machine state. -/
theorem xwv_mop (f : MachineRestMonad Unit) (σ : State DetExt) :
    ∃ ms, ((), { σ with machineState := ms }) ∈ ((doMachineOp (machineOpLift f) : SMonad DetExt Unit) σ).1 := by
  have ex : ∃ r, ((), r) ∈ (ignoreFailure f σ.machineState.machineStateRest).1 := by
    unfold ignoreFailure
    split_ifs with h
    · exact ⟨_, rfl⟩
    · obtain ⟨⟨u, r⟩, hr⟩ := Set.nonempty_iff_ne_empty.mpr h
      exact ⟨r, hr⟩
  obtain ⟨r, hr⟩ := ex
  refine ⟨{ σ.machineState with machineStateRest := r }, ?_⟩
  have hm : ((), { σ.machineState with machineStateRest := r }) ∈ (machineOpLift f σ.machineState).1 :=
    ⟨(σ.machineState.machineStateRest, σ.machineState), rfl, (((), r), σ.machineState), ⟨hr, rfl⟩,
      ((), { σ.machineState with machineStateRest := r }), rfl, rfl⟩
  exact ⟨(σ.machineState, σ), rfl, (((), { σ.machineState with machineStateRest := r }), σ), ⟨hm, rfl⟩,
    ((), { σ with machineState := { σ.machineState with machineStateRest := r } }), rfl, rfl⟩

theorem xwv_mapMx {α : Type} {σ : State DetExt} {f : α → SMonad DetExt Unit} :
    ∀ (xs : List α), (∀ a ∈ xs, ((), σ) ∈ (f a σ).1) → ((), σ) ∈ (NonDet.mapMx f xs σ).1
  | [], _ => rfl
  | a :: xs, h => ⟨((), σ), h a List.mem_cons_self, xwv_mapMx xs fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

/-- Every slot of the PT is invalid already, so clearing one leaves the state unchanged. -/
theorem xwv_clear {σ : State DetExt} (hT : σ.kheap xwv_T = some (.archObj (.pageTable xwv_f1))) {sl : ObjRef}
    (hb : sl &&& ~~~(mask ptBits) = xwv_T) : ((), σ) ∈ ((storePte sl .invalidPTE : SMonad DetExt Unit) σ).1 := by
  unfold storePte
  refine bind_ex (_, σ) rfl (bind_ex (_, σ) rfl ?_)
  rw [hb]
  refine bind_ex (xwv_f1, σ) (bind_ex (_, σ) (getObject_mk hT) rfl) (bind_ex (_, σ) rfl ?_)
  have hu : ∀ i, Function.update xwv_f1 i PTE.invalidPTE = xwv_f1 := fun i => Function.update_eq_self i xwv_f1
  rw [hu]
  have hs := setObject_mk (σ := σ) (ko' := .archObj (.pageTable xwv_f1)) hT rfl
  have e : updHeap σ xwv_T (.archObj (.pageTable xwv_f1)) = σ := by
    have : Function.update σ.kheap xwv_T (some (.archObj (.pageTable xwv_f1))) = σ.kheap := by
      rw [← hT]; exact Function.update_eq_self _ _
    unfold updHeap; rw [this]
  rw [e] at hs
  exact hs

theorem xwv_slots : ∀ sl ∈ uptoEnumStep xwv_T (xwv_T + ((1 : Word) <<< wordSizeBits)) (xwv_T + ((1 : Word) <<< ptBits) - 1),
    sl &&& ~~~(mask ptBits) = xwv_T := by
  intro sl h
  unfold uptoEnumStep at h
  rw [if_neg (by decide)] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  have hb : (xwv_T + ((1 : Word) <<< ptBits) - 1 - xwv_T) / (xwv_T + ((1 : Word) <<< wordSizeBits) - xwv_T) = 511#64 := by decide
  rw [hb] at hx
  unfold uptoEnum at hx
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
  have hn' : n < 512 := by
    have := (List.mem_range'_1.mp hn).2
    simpa using this
  have hs : (xwv_T + ((1 : Word) <<< wordSizeBits) - xwv_T) = 8#64 := by decide
  have hm : BitVec.ofNat 64 n * 8#64 = BitVec.ofNat 64 n <<< wordSizeBits := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl
  rw [hs, hm]
  exact slot_base (b := ptBits) rfl (by decide) (by rw [BitVec.toNat_ofNat]; omega)

theorem xwv_unmapRun (q : Priority) : ∃ ms, ((), xwv_st q .invalidPDE (xwv_cap xwv_mapped) ms) ∈
    ((unmapPageTable 1 0 xwv_T : SMonad DetExt Unit) (xwv_S q)).1 := by
  have hP : (xwv_S q).kheap xwv_P = some xwv_pool := by
    show xwv_heap q xwv_e2 (xwv_cap xwv_mapped) xwv_P = _
    unfold xwv_heap
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  have hR : (xwv_S q).kheap xwv_R = some (.archObj (.pageMapL4 xwv_f4)) := by
    show xwv_heap q xwv_e2 (xwv_cap xwv_mapped) xwv_R = _
    unfold xwv_heap
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  have h1 : (xwv_S q).kheap xwv_D1 = some (.archObj (.pdPointerTable xwv_f3)) := by
    show xwv_heap q xwv_e2 (xwv_cap xwv_mapped) xwv_D1 = _
    unfold xwv_heap
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  have h2 : (xwv_S q).kheap xwv_D2 = some (.archObj (.pageDirectory (xwv_f2 xwv_e2))) := by
    show xwv_heap q xwv_e2 (xwv_cap xwv_mapped) xwv_D2 = _
    unfold xwv_heap
    rw [if_neg (by decide), if_pos rfl]
  have hT : (xwv_S q).kheap xwv_T = some (.archObj (.pageTable xwv_f1)) := by
    show xwv_heap q xwv_e2 (xwv_cap xwv_mapped) xwv_T = _
    unfold xwv_heap
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
  have find : (Except.ok xwv_R, xwv_S q) ∈ ((findVspaceForAsid 1 : LFMonad DetExt ObjRef) (xwv_S q)).1 := by
    unfold findVspaceForAsid
    refine xwv_ebi () (xwv_S q) (xwv_lift ⟨by decide, rfl⟩) (xwv_ebi xwv_tbl (xwv_S q) (xwv_lift rfl) ?_)
    refine xwv_ebi (some xwv_P) (xwv_S q) (show _ from by
      have : xwv_tbl (asidHighBitsOf 1) = some xwv_P := if_pos rfl
      rw [this]; rfl) ?_
    refine xwv_ebi (fun i => if i = asidLowBitsOf 1 then some xwv_R else none) (xwv_S q)
      (xwv_lift (bind_ex (_, _) (getObject_mk hP) rfl)) ?_
    refine xwv_ebi (some xwv_R) (xwv_S q) (show _ from by
      have : nativeAsidRoot (if asidLowBitsOf 1 = asidLowBitsOf 1 then some xwv_R else none) = some xwv_R := by
        rw [if_pos rfl]; exact if_pos (by decide)
      rw [this]; rfl) rfl
  have walk : (Except.ok xwv_D2, xwv_S q) ∈ ((lookupPdSlot xwv_R 0 : LFMonad DetExt ObjRef) (xwv_S q)).1 := by
    have g4 : (xwv_e4, xwv_S q) ∈ ((getPml4e (lookupPml4Slot xwv_R 0) : SMonad DetExt PML4E) (xwv_S q)).1 := by
      unfold Fl4Spec.getPml4e
      have b : lookupPml4Slot xwv_R 0 &&& ~~~(mask pml4Bits) = xwv_R := by decide
      have o : (ucast 9 ((lookupPml4Slot xwv_R 0 &&& mask pml4Bits) >>> wordSizeBits) : BitVec 9) = 0 := by decide
      refine bind_ex (_, _) rfl (bind_ex (_, _) rfl ?_)
      rw [b]
      refine bind_ex (xwv_f4, xwv_S q) (bind_ex (_, _) (getObject_mk hR) rfl) ?_
      rw [o]; rfl
    have s3 : ptrFromPAddr (addrFromPPtr xwv_D1) + (getPdptIndex 0 <<< wordSizeBits) = xwv_D1 := by decide
    have g3 : (xwv_e3, xwv_S q) ∈ ((getPdpte xwv_D1 : SMonad DetExt PDPTE) (xwv_S q)).1 := by
      unfold getPdpte
      have b : xwv_D1 &&& ~~~(mask pdptBits) = xwv_D1 := by decide
      have o : (ucast 9 ((xwv_D1 &&& mask pdptBits) >>> wordSizeBits) : BitVec 9) = 0 := by decide
      refine bind_ex (_, _) rfl (bind_ex (_, _) rfl ?_)
      rw [b]
      refine bind_ex (xwv_f3, xwv_S q) (bind_ex (_, _) (getObject_mk h1) rfl) ?_
      rw [o]; rfl
    have s2 : ptrFromPAddr (addrFromPPtr xwv_D2) + (getPdIndex 0 <<< wordSizeBits) = xwv_D2 := by decide
    have pdpt : (Except.ok xwv_D1, xwv_S q) ∈ ((lookupPdptSlot xwv_R 0 : LFMonad DetExt ObjRef) (xwv_S q)).1 := by
      unfold lookupPdptSlot
      refine xwv_ebi _ (xwv_S q) rfl (xwv_ebi xwv_e4 (xwv_S q) (xwv_lift g4) ?_)
      refine xwv_ebi _ (xwv_S q) rfl (xwv_ebi _ (xwv_S q) rfl (xwv_ebi _ (xwv_S q) rfl ?_))
      rw [s3]; rfl
    unfold lookupPdSlot
    refine xwv_ebi xwv_D1 (xwv_S q) pdpt (xwv_ebi xwv_e3 (xwv_S q) (xwv_lift g3) ?_)
    refine xwv_ebi _ (xwv_S q) rfl (xwv_ebi _ (xwv_S q) rfl (xwv_ebi _ (xwv_S q) rfl ?_))
    rw [s2]; rfl
  have b2 : xwv_D2 &&& ~~~(mask pdBits) = xwv_D2 := by decide
  have o2 : (ucast 9 ((xwv_D2 &&& mask pdBits) >>> wordSizeBits) : BitVec 9) = 0 := by decide
  have g2 : (xwv_e2, xwv_S q) ∈ ((getPde xwv_D2 : SMonad DetExt PDE) (xwv_S q)).1 := by
    unfold getPde
    refine bind_ex (_, _) rfl (bind_ex (_, _) rfl ?_)
    rw [b2]
    refine bind_ex (xwv_f2 xwv_e2, xwv_S q) (bind_ex (_, _) (getObject_mk h2) rfl) ?_
    rw [o2]; rfl
  have flush : ((), xwv_S q) ∈ ((flushTable xwv_R 0 xwv_T 1 : SMonad DetExt Unit) (xwv_S q)).1 := by
    unfold flushTable
    refine bind_ex ((), xwv_S q) ⟨by decide, rfl⟩ (bind_ex (xwv_f1, xwv_S q) (bind_ex (_, _) (getObject_mk hT) rfl) ?_)
    unfold NonDet.forMx
    generalize uptoEnum (0 : BitVec 9) (-1) = xs
    refine xwv_mapMx xs fun i _ => ?_
    exact bind_ex (PTE.invalidPTE, xwv_S q) rfl rfl
  have store : ((), updHeap (xwv_S q) xwv_D2 (.archObj (.pageDirectory (xwv_f2 .invalidPDE)))) ∈
      ((storePde xwv_D2 .invalidPDE : SMonad DetExt Unit) (xwv_S q)).1 := by
    unfold storePde
    refine bind_ex (_, _) rfl (bind_ex (_, _) rfl ?_)
    rw [b2, o2]
    refine bind_ex (xwv_f2 xwv_e2, xwv_S q) (bind_ex (_, _) (getObject_mk h2) rfl) (bind_ex (_, _) rfl ?_)
    have hu : Function.update (xwv_f2 xwv_e2) 0 PDE.invalidPDE = xwv_f2 .invalidPDE := by
      funext i
      unfold xwv_f2
      rw [Function.update_apply]
      split_ifs <;> rfl
    rw [hu]
    exact setObject_mk h2 rfl
  have eS : updHeap (xwv_S q) xwv_D2 (.archObj (.pageDirectory (xwv_f2 .invalidPDE))) =
      xwv_st q .invalidPDE (xwv_cap xwv_mapped) xwv_m0 := by
    have : Function.update (xwv_heap q xwv_e2 (xwv_cap xwv_mapped)) xwv_D2 (some (.archObj (.pageDirectory (xwv_f2 .invalidPDE)))) =
        xwv_heap q .invalidPDE (xwv_cap xwv_mapped) := by
      funext p
      by_cases c : p = xwv_D2
      · subst c
        rw [Function.update_self]
        unfold xwv_heap; rw [if_neg (by decide), if_pos rfl]
      · rw [Function.update_of_ne c]; unfold xwv_heap; simp only [if_neg c]
    unfold updHeap xwv_S xwv_st; simp only [this]
  rw [eS] at store
  obtain ⟨ms, inv⟩ := xwv_mop (invalidateLocalPageStructureCacheASIDImpl (addrFromPPtr xwv_R) (ucast 64 (1 : Asid)))
    (xwv_st q .invalidPDE (xwv_cap xwv_mapped) xwv_m0)
  refine ⟨ms, ?_⟩
  unfold unmapPageTable
  refine ⟨(Except.ok (), xwv_st q .invalidPDE (xwv_cap xwv_mapped) ms), ?_, rfl⟩
  refine xwv_ebi xwv_R (xwv_S q) find (xwv_ebi xwv_D2 (xwv_S q) walk (xwv_ebi xwv_e2 (xwv_S q) (xwv_lift g2) ?_))
  unfold xwv_e2
  dsimp only
  rw [if_pos rfl]
  refine xwv_ebi () (xwv_S q) rfl (xwv_lift ?_)
  exact bind_ex (_, _) flush (bind_ex (_, _) store inv)

/-- The whole invocation: unmap, clear the 512 slots, rewrite the cap. -/
theorem xwv_run (q : Priority) : ∃ ms, (Except.ok [], xwv_st q .invalidPDE (xwv_cap none) ms) ∈
    ((archPerformInvocation (.invokePageTable (.pageTableUnmap (xwv_cap xwv_mapped) xwv_slot)) :
      PMonad DetExt (List Data)) (xwv_S q)).1 := by
  obtain ⟨ms, un⟩ := xwv_unmapRun q
  refine ⟨ms, ?_⟩
  unfold archPerformInvocation
  refine ⟨([], xwv_st q .invalidPDE (xwv_cap none) ms), ?_, rfl⟩
  refine bind_ex ((), xwv_st q .invalidPDE (xwv_cap none) ms) ?_ rfl
  unfold performPageTableInvocation xwv_cap xwv_mapped
  dsimp only
  have ht : (xwv_st q .invalidPDE (xwv_cap xwv_mapped) ms).kheap xwp_t1 = some (.tcb (xwv_tcb (xwv_cap xwv_mapped))) := by
    show xwv_heap q .invalidPDE (xwv_cap xwv_mapped) xwp_t1 = _
    unfold xwv_heap; rw [if_pos rfl]
  have hT : (xwv_st q .invalidPDE (xwv_cap xwv_mapped) ms).kheap xwv_T = some (.archObj (.pageTable xwv_f1)) := by
    show xwv_heap q .invalidPDE (xwv_cap xwv_mapped) xwv_T = _
    unfold xwv_heap; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
  have set := setCap_tcb_mk ht (xwv_cap none) (by decide : 0 < 3)
  have e : updHeap (xwv_st q .invalidPDE (xwv_cap xwv_mapped) ms) xwp_t1 (.tcb (tcbSetField (xwv_tcb (xwv_cap xwv_mapped)) (xwv_cap none) 0)) =
      xwv_st q .invalidPDE (xwv_cap none) ms := by
    have : Function.update (xwv_heap q .invalidPDE (xwv_cap xwv_mapped)) xwp_t1 (some (.tcb (xwv_tcb (xwv_cap none)))) =
        xwv_heap q .invalidPDE (xwv_cap none) := by
      funext p
      by_cases c : p = xwp_t1
      · subst c
        rw [Function.update_self]
        unfold xwv_heap; rw [if_pos rfl]
      · rw [Function.update_of_ne c]; unfold xwv_heap; simp only [if_neg c]
    show { xwv_st q .invalidPDE (xwv_cap xwv_mapped) ms with kheap := (Function.update
        (xwv_heap q .invalidPDE (xwv_cap xwv_mapped)) xwp_t1 (some (.tcb (xwv_tcb (xwv_cap none))))) } = _
    rw [this]; rfl
  rw [e] at set
  refine bind_ex ((), xwv_st q .invalidPDE (xwv_cap xwv_mapped) ms) un (bind_ex (wordSizeBits, _) rfl ?_)
  have hsl := xwv_slots
  dsimp only
  generalize uptoEnumStep xwv_T (xwv_T + ((1 : Word) <<< wordSizeBits)) (xwv_T + ((1 : Word) <<< ptBits) - 1) = sls at hsl ⊢
  refine bind_ex (sls, _) rfl
    (bind_ex ((), xwv_st q .invalidPDE (xwv_cap xwv_mapped) ms) (xwv_mapMx sls fun sl h => xwv_clear hT (hsl sl h)) ?_)
  refine bind_ex (ArchCap.pageTableCap xwv_T xwv_mapped, xwv_st q .invalidPDE (xwv_cap xwv_mapped) ms) ?_ set
  exact bind_ex (_, _) (getCap_tcb_mk ht (by decide : 0 < 6)) rfl

theorem xwv_aligned (q : Priority) : RootAlignedA (xwv_S q) ∧ VsAligned (xwv_S q) := by
  constructor
  · intro hi pl ko r htab hk hpe
    change xwv_tbl hi = some pl at htab
    unfold xwv_tbl at htab
    split_ifs at htab
    obtain rfl := Option.some.inj htab
    have hp : (xwv_S q).kheap xwv_P = some xwv_pool := by
      show xwv_heap q xwv_e2 (xwv_cap xwv_mapped) xwv_P = _
      unfold xwv_heap
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    obtain rfl := Option.some.inj (hp.symm.trans hk)
    obtain ⟨i, h⟩ := hpe
    dsimp only at h
    by_cases c : i = asidLowBitsOf 1
    · rw [if_pos c] at h
      have hr : nativeAsidRoot (some xwv_R) = some xwv_R := if_pos (by decide)
      obtain rfl := Option.some.inj (hr.symm.trans h)
      show 2 ^ pml4Bits ∣ xwv_R.toNat
      decide
    · rw [if_neg c] at h; cases h
  · intro x ko p _ hk ht
    have al : ∀ z ∈ [xwv_D1, xwv_D2, xwv_T], (ptrFromPAddr (addrFromPPtr z)).toNat % 4096 = 0 := by
      intro z hz
      rw [xwv_back]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> decide
    rcases xwv_cases (show xwv_heap q xwv_e2 (xwv_cap xwv_mapped) x = some ko from hk) with
      ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, hm⟩
    · exact ht.elim
    · obtain ⟨i, t, a, rg, hf, rfl⟩ := ht
      simp only [xwv_f2, xwv_e2] at hf
      split_ifs at hf
      cases hf
      exact al xwv_T (by simp)
    · exact ht.elim
    · obtain ⟨i, t, a, rg, hf, rfl⟩ := ht
      simp only [xwv_f3, xwv_e3] at hf
      split_ifs at hf
      cases hf
      exact al xwv_D2 (by simp)
    · obtain ⟨i, t, a, rg, -, hf, rfl⟩ := ht
      simp only [xwv_f4, xwv_e4] at hf
      split_ifs at hf
      cases hf
      exact al xwv_D1 (by simp)
    · exact ht.elim
    · simp only [xww_objs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ht.elim

/-- **The unmap witness**: premises of `archPerform_rr` on a real walk, runs on both sides, exits related, refined and different. -/
theorem xwv_unmap_witness [X86HwP] : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwv_S 0) ∧ PasRefined wAagSX (xwv_S 1) ∧
    xwv_S 0 ≠ xwv_S 1 ∧
    ∃ x y, x ∈ ((archPerformInvocation (.invokePageTable (.pageTableUnmap (xwv_cap xwv_mapped) xwv_slot)) :
        PMonad DetExt (List Data)) (xwv_S 0)).1 ∧
      y ∈ ((archPerformInvocation (.invokePageTable (.pageTableUnmap (xwv_cap xwv_mapped) xwv_slot)) :
        PMonad DetExt (List Data)) (xwv_S 1)).1 ∧
      x.1 = y.1 ∧ ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 ∧
      PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 ∧ x.2 ≠ y.2 := by
  have p : ∀ q, PasRefined wAagSX (xwv_S q) := fun q => xwv_refined q (Or.inl rfl) _ _
  obtain ⟨ms, hx⟩ := xwv_run 0
  obtain ⟨mt, hy⟩ := xwv_run 1
  have ok : ArchConfOk wAagSX (xwv_S 0) (xwv_S 1)
      (.invokePageTable (.pageTableUnmap (xwv_cap xwv_mapped) xwv_slot)) := by
    refine ⟨⟨?_, xwv_lo (p := xwp_t1) (by decide), fun a v h => ?_⟩, xwp_read (p := xwv_T) (by decide)⟩
    · have ht : (xwv_S 0).kheap xwp_t1 = some (.tcb (xwv_tcb (xwv_cap xwv_mapped))) := by
        show xwv_heap 0 xwv_e2 (xwv_cap xwv_mapped) xwp_t1 = _
        unfold xwv_heap; rw [if_pos rfl]
      exact (getCap_memC (getCap_tcb_mk ht (by decide : 0 < 6))).1
    · cases h
      show (ucast 9 (getPml4Index 0) : BitVec 9).toNat < 256
      decide
  have r := archPerform_rr (p 0) (xwv_aligned 0).1 (xwv_aligned 0).2 xwv_equiv.1 xwv_equiv.2 _ ok _ hx _ hy
  exact ⟨xwp_wfNI, p 0, p 1, xwv_ne, _, _, hx, hy, r.1, r.2.1, r.2.2, xwv_refined 0 (Or.inr rfl) _ _,
    xwv_refined 1 (Or.inr rfl) _ _, xwv_ne⟩

end

end Fl4Proofs.P4
