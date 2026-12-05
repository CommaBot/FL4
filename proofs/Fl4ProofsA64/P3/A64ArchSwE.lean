/-
P3 (aarch64, A64-P3 non-vacuity witness 2, line archsw, part 5): **the mapped-`Pml4` arm of `set_vm_root`.**

* spec side: `headWritesA` / `tailWritesA` split `threadRootWritesA` of a thread with no VCPU into the native root writes
  and the guest tail (`threadRootWritesA_unbound`); `fold_global`, `fold_nohigh`, `fold_high` fold the head writes;
* `high_root_corr`: FL4's `high_root_of` against the spec's `highRootA` (HIGH slot cap, `find_high_asid`);
  [J] `hY0`: a high root is not at address 0 (the record does not say so; FL4's `high = 0` test needs it);
* raw side: `raw_nohigh`, `raw_high` (the two orders of `set_vspace` / `set_high_vspace` on the log);
* `head_pml4`: `vmHead` on a mapped `Pml4` cap writes what the spec's `headWritesA` says, in each of the arm's branches
  (`find_vspace_for_asid` `Ok` equal / unequal / `Err`; running a guest or not; with / without a high window), given
  `VsRootOKA` (`vspaceForAsid` of a root cap is Stage 1; ASID ≠ 0) and the kernel-root tie `hk`.

Named premises: [J] `hY0` (record gap, reported), [J] `hk` (F4). New module.
-/
import Fl4ProofsA64.P3.A64ArchSwD
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit2
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section
open Classical

/-! ## Spec side -/

/-- The native writes of `set_vm_root` for a thread with no VCPU (the head of `threadRootWritesA`). -/
def headWritesA (σ : State Unit) (t : ObjRef) : List RootWriteA :=
  match (if (vmRootA σ t).asid.isNone ∨ runningVmA σ t then none else highRootA σ t) with
  | none => [.high none (vmRootA σ t).asid, .stage1 (vmRootA σ t)]
  | some p => [.stage1 (vmRootA σ t), .high (some p) (vmRootA σ t).asid]

/-- The guest tail of `set_vm_root` (the Stage-2 root of the guest a running thread enters). -/
def tailWritesA (σ : State Unit) (t : ObjRef) : List RootWriteA :=
  if runningVmA σ t then
    (match runGuestA σ t with
      | some (_, guest) => [.stage2 (vmS2RootA σ guest)]
      | none => [])
  else []

theorem threadRootWritesA_unbound (σ : State Unit) (t : ObjRef) (h : vcpuOfA σ t = none) :
    threadRootWritesA σ t = headWritesA σ t ++ tailWritesA σ t := by
  simp [threadRootWritesA, headWritesA, tailWritesA, h]
  all_goals first | rfl | (congr 1) | convert rfl

theorem fold_global {σ : State Unit} {t : ObjRef} (hr : vmRootA σ t = ⟨σ.archState.armUsGlobalVspace, none⟩)
    (before : RootViewA) :
    (headWritesA σ t).foldl RootViewA.write before = ⟨⟨σ.archState.armUsGlobalVspace, none⟩, none, before.stage2⟩ := by
  simp [headWritesA, hr, RootViewA.write]

theorem fold_nohigh {σ : State Unit} {t : ObjRef} {P : ObjRef} {A : Asid} (hr : vmRootA σ t = ⟨P, some A⟩)
    (h : runningVmA σ t ∨ highRootA σ t = none) (before : RootViewA) :
    (headWritesA σ t).foldl RootViewA.write before = ⟨⟨P, some A⟩, none, before.stage2⟩ := by
  rcases h with h | h <;> simp [headWritesA, hr, h, RootViewA.write]

theorem fold_high {σ : State Unit} {t : ObjRef} {P p : ObjRef} {A : Asid} (hr : vmRootA σ t = ⟨P, some A⟩)
    (hn : ¬ runningVmA σ t) (hh : highRootA σ t = some p) (before : RootViewA) :
    (headWritesA σ t).foldl RootViewA.write before = ⟨⟨P, some A⟩, some (p, A), before.stage2⟩ := by
  simp [headWritesA, hr, hn, hh, RootViewA.write]

/-- A mapped `Pml4` cap whose ASID's root is the cap's: the spec installs it. -/
theorem vmRoot_pml4_true {σ : State Unit} {t : ObjRef} {ptr asid : U64}
    (hv : vtCapA σ t = some (absCapA (.Pml4 ptr true asid)))
    (hc : vspaceForAsid (asidOfA asid) σ = some (specPtr ptr)) :
    vmRootA σ t = ⟨specPtr ptr, some (asidOfA asid)⟩ := by
  unfold vmRootA; rw [hv]; simp [absCapA, mapDataA, hc]

theorem vmRoot_pml4_false {σ : State Unit} {t : ObjRef} {ptr asid : U64}
    (hv : vtCapA σ t = some (absCapA (.Pml4 ptr true asid)))
    (hc : ¬ vspaceForAsid (asidOfA asid) σ = some (specPtr ptr)) :
    vmRootA σ t = ⟨σ.archState.armUsGlobalVspace, none⟩ := by
  unfold vmRootA; rw [hv]; simp [absCapA, mapDataA, hc]

/-! ## `high_root_of` -/

theorem hro_nonHigh {S : Type} {st : machine.Store S} [L : LawfulStore st] (s : S) (t : U64)
    (h : ∀ p b asid, capA st s (hvA t) ≠ .HighVSpace p b asid) : vspace.high_root_of st s t = ok 0#u64 := by
  unfold vspace.high_root_of
  rw [slot_hv, bind_ok, capA_eq, bind_ok]
  generalize capA st s (hvA t) = c at h ⊢
  cases c <;> first | rfl | exact absurd rfl (h _ _ _)

theorem hro_high {S : Type} {st : machine.Store S} [L : LawfulStore st] (s : S) (t p : U64) (b : Bool) (asid : U64)
    (hc : capA st s (hvA t) = .HighVSpace p b asid) :
    vspace.high_root_of st s t = (if b then (do
      let r ← vspace.find_high_asid st s asid
      match r with
      | core.result.Result.Ok r1 => if r1 = p then ok p else ok 0#u64
      | core.result.Result.Err _ => ok 0#u64) else ok 0#u64) := by
  unfold vspace.high_root_of
  rw [slot_hv, bind_ok, capA_eq, bind_ok, hc]
  try rfl

theorem highRoot_none {ac : Cap} {c : capability.Cap} (h : CapEqA c ac) (hn : ∀ p b asid, c ≠ .HighVSpace p b asid)
    (σ' : State Unit) (t : ObjRef) (hv : highCapA σ' t = some ac) : highRootA σ' t = none := by
  unfold highRootA; rw [hv]
  rcases h.eq_or_pt with e | ⟨p', asid', va', e⟩
  · subst e
    cases c with
    | HighVSpace p b asid => exact absurd rfl (hn _ _ _)
    | Frame p sz r dev m ept asid va => cases ept <;> rfl
    | _ => rfl
  · subst e; rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {AR : WA → HwRootA → Prop} {Z : XSetsA} {s : S} {a : WA} {σ : State Unit} {m : McState} {t : U64}

/-- A TCB slot's cap, related to the spec's. -/
theorem J_tcbCap (J : JAtZAX (L := L) AR Z s a σ m) (ht : t ∈ Z.T) {i : U64} (hi : i.val < 7) :
    ∃ x ac, σ.kheap (specPtr t) = some (.tcb x) ∧ tcbCnodeMap x (tcbCnodeIndex i.val) = some ac ∧
      CapRelA (capA st s (slotIdx t i)) ac := by
  obtain ⟨x, hk, hs⟩ := J.1.st.tcb t ((J.1.thT t).2 ht)
  obtain ⟨ac, e, hrel⟩ := hs i.val (by unfold tcbSlotsA; omega)
  refine ⟨x, ac, hk, e, ?_⟩
  rw [slotIdx_addrA]; exact hrel

theorem J_hcap (J : JAtZAX (L := L) AR Z s a σ m) (ht : t ∈ Z.T) :
    ∃ ac, highCapA σ (specPtr t) = some ac ∧ CapRelA (capA st s (hvA t)) ac := by
  have h6 : layout.tcb.SLOT_HIGH_VSPACE.val = 6 := by unfold layout.tcb.SLOT_HIGH_VSPACE; rfl
  obtain ⟨x, ac, hk, e, hrel⟩ := J_tcbCap J ht (i := layout.tcb.SLOT_HIGH_VSPACE) (by rw [h6]; omega)
  have ev : hvA t = slotIdx t layout.tcb.SLOT_HIGH_VSPACE := okinj ((slot_hv t).symm.trans (tcb_slot_val t _))
  refine ⟨ac, ?_, by rw [ev]; exact hrel⟩
  unfold highCapA; rw [hk]; rw [h6] at e; exact e

/-- **`high_root_of` against `highRootA`** (module docstring). -/
theorem high_root_corr (J : JAtZAX (L := L) AR Z s a σ m) (ht : t ∈ Z.T) (hY0 : ∀ y ∈ Z.Y, y ≠ 0#u64) :
    ∃ hv, vspace.high_root_of st s t = ok hv ∧ (hv = 0#u64 → highRootA σ (specPtr t) = none) ∧
      (hv ≠ 0#u64 → highRootA σ (specPtr t) = some (specPtr hv)) := by
  obtain ⟨ac, hhc, hrel⟩ := J_hcap J ht
  by_cases hH : ∃ p b asid, capA st s (hvA t) = .HighVSpace p b asid
  · obtain ⟨p, b, asid, hc⟩ := hH
    rw [hc] at hrel
    cases b with
    | false =>
      have hac : ac = absCapA (.HighVSpace p false asid) := hrel.2.symm
      refine ⟨0#u64, ?_, fun _ => ?_, fun h => absurd rfl h⟩
      · rw [hro_high s t p false asid hc]; simp
      · unfold highRootA; rw [hhc, hac]; rfl
    | true =>
      have hac : ac = absCapA (.HighVSpace p true asid) := hrel.2.symm
      have h16 : asid.val < 65536 := by simpa [CapWfA] using hrel.1
      obtain ⟨r, hr, hrel2⟩ := spec_existsA (find_high_asidA (L := L) J.1.vs (fun r hr => J.2.2.1.obj r hr) h16)
      have hspec : highRootA σ (specPtr t) =
          if vspaceForAsid (asidOfA asid) σ = some (specPtr p) ∧ rootKindAt σ (specPtr p) = .high then some (specPtr p)
          else none := by
        unfold highRootA; rw [hhc, hac]; simp [absCapA, asidDataA]
      rcases r with r1 | e
      · by_cases he : r1 = p
        · subst he
          obtain ⟨h1, h2, h3⟩ := hrel2
          refine ⟨r1, ?_, fun h => absurd h (hY0 _ h3), fun _ => ?_⟩
          · rw [hro_high s t r1 true asid hc]; simp [hr, bind_ok]
          · rw [hspec, if_pos ⟨h1, h2⟩]
        · refine ⟨0#u64, ?_, fun _ => ?_, fun h => absurd rfl h⟩
          · rw [hro_high s t p true asid hc]; simp [hr, he, bind_ok]
          · rw [hspec, if_neg]
            rintro ⟨h1, -⟩
            have h1' : vspaceForAsid (BitVec.ofNat 16 asid.val) σ = some (specPtr r1) := hrel2.1
            have : specPtr r1 = specPtr p := Option.some.inj (h1'.symm.trans h1)
            exact he (specPtr_inj this)
      · refine ⟨0#u64, ?_, fun _ => ?_, fun h => absurd rfl h⟩
        · rw [hro_high s t p true asid hc]; simp [hr, bind_ok]
        · rw [hspec, if_neg]
          rintro ⟨h1, h2⟩
          exact hrel2 _ h1 h2
  · push_neg at hH
    have hne : ∀ p b asid, capA st s (hvA t) ≠ .HighVSpace p b asid := hH
    exact ⟨0#u64, hro_nonHigh s t hne, fun _ => highRoot_none hrel.2 (fun p b asid => by
      intro h; exact hne p b asid h) σ _ hhc, fun h => absurd rfl h⟩

/-! ## The raw side -/

theorem raw_nohigh (a : WA) (ptr asid : U64) :
    ∃ a1 : WA, (do let a2 ← AR1.set_high_vspace a 0#u64 asid; AR1.set_vspace a2 ptr asid) = ok a1 ∧
      a1.s1 = (ptr, asid) ∧ a1.hi.1 = 0#u64 ∧ a1.s2 = a.s2 := by
  rw [ar1_setHigh, bind_ok, ar1_setVspace]
  by_cases h : ptr = ({ a with hi := (0#u64, asid) } : WA).s1.1 ∧ asid = ({ a with hi := (0#u64, asid) } : WA).s1.2
  · rw [if_pos h]
    exact ⟨_, rfl, Prod.ext h.1.symm h.2.symm, rfl, rfl⟩
  · rw [if_neg h]
    exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem raw_high (a : WA) (ptr asid hv : U64) :
    ∃ a1 : WA, (do let a2 ← AR1.set_vspace a ptr asid; AR1.set_high_vspace a2 hv asid) = ok a1 ∧
      a1.s1 = (ptr, asid) ∧ a1.hi = (hv, asid) ∧ a1.s2 = a.s2 := by
  rw [ar1_setVspace, bind_ok]
  by_cases h : ptr = a.s1.1 ∧ asid = a.s1.2
  · rw [if_pos h, ar1_setHigh]
    exact ⟨_, rfl, Prod.ext h.1.symm h.2.symm, rfl, rfl⟩
  · rw [if_neg h, ar1_setHigh]
    exact ⟨_, rfl, rfl, rfl, rfl⟩

/-! ## The `Pml4` arm -/

/-- **`vmHead` on a mapped `Pml4` cap** (module docstring). -/
theorem head_pml4 (J : JAtZAX (L := L) AR Z s a σ m) (ht : t ∈ Z.T) (hVS : VsRootOKA σ)
    (hY0 : ∀ y ∈ Z.Y, y ≠ 0#u64) (hk : specPtr (L.mem s (krA (st := st) s)) = σ.archState.armUsGlobalVspace)
    {ptr asid : U64} (hc : capA st s (vtA t) = .Pml4 ptr true asid) :
    ∃ a1, vmHead (st := st) AR1 s a t (.Pml4 ptr true asid) = ok (s, a1) ∧
      witView a1 = (headWritesA σ (specPtr t)).foldl RootViewA.write (witView a) := by
  obtain ⟨ac, hvt, hrel⟩ := J_vtcap J ht
  rw [hc] at hrel
  have hac : ac = absCapA (.Pml4 ptr true asid) := hrel.2.symm
  subst hac
  have h16 : asid.val < 65536 := by simpa [CapWfA] using hrel.1
  obtain ⟨r, hr, hrel2⟩ := spec_existsA (find_asid_findA (L := L) J.1.vs (fun r hr => J.2.2.1.obj r hr) h16)
  have hfv : vspace.find_vspace_for_asid st s asid = ok r := hr
  -- the kernel-root outcome, shared by the three branches that fall back to it
  have kern : ¬ vspaceForAsid (asidOfA asid) σ = some (specPtr ptr) →
      ∃ a1, vspace.set_kernel_vm_root st AR1 s a = ok (s, a1) ∧
        witView a1 = (headWritesA σ (specPtr t)).foldl RootViewA.write (witView a) := by
    intro hn
    rw [fold_global (vmRoot_pml4_false hvt hn)]
    refine ⟨_, skvr_res s a, ?_⟩
    simp [witView, decRoot, decAsid, decHigh, decS2, hk]
  rcases r with r1 | e
  · by_cases he : r1 = ptr
    · subst he
      have hcond : vspaceForAsid (asidOfA asid) σ = some (specPtr r1) := hrel2.1
      have hroot := vmRoot_pml4_true hvt hcond
      have hasid : asid ≠ 0#u64 := by
        intro h0
        have hne := hVS.userAsid (specPtr t) (asidOfA asid) (by rw [hroot])
        apply hne
        rw [h0]; rfl
      have hdec : decAsid asid = some (asidOfA asid) := by unfold decAsid; rw [if_neg hasid]
      simp only [vmHead, hfv, bind_ok, ↓reduceIte, eq_self_iff_true]
      by_cases hrun : L.mem s (stA t) = 8#u64
      · obtain ⟨a1, hra, h1, h2, h3⟩ := raw_nohigh a r1 asid
        rw [tcb_state_eq, bind_ok, if_pos (by rw [ts_running_eq]; exact hrun), bind_ok, if_pos rfl, hra, bind_ok]
        refine ⟨a1, rfl, ?_⟩
        rw [fold_nohigh hroot (Or.inl ((J_state J ht).2 hrun))]
        simp [witView, decRoot, h1, h2, h3, decHigh, hdec]
      · obtain ⟨hv, hhv, hz, hnz⟩ := high_root_corr J ht hY0
        have hrun' : ¬ runningVmA σ (specPtr t) := fun h => hrun ((J_state J ht).1 h)
        rw [tcb_state_eq, bind_ok, if_neg (by rw [ts_running_eq]; exact hrun), hhv]
        simp only [bind_ok]
        by_cases hv0 : hv = 0#u64
        · obtain ⟨a1, hra, h1, h2, h3⟩ := raw_nohigh a r1 asid
          rw [if_pos hv0, hra, bind_ok]
          refine ⟨a1, rfl, ?_⟩
          rw [fold_nohigh hroot (Or.inr (hz hv0))]
          simp [witView, decRoot, h1, h2, h3, decHigh, hdec]
        · obtain ⟨a1, hra, h1, h2, h3⟩ := raw_high a r1 asid hv
          rw [if_neg hv0, hra, bind_ok]
          refine ⟨a1, rfl, ?_⟩
          rw [fold_high hroot hrun' (hnz hv0)]
          simp [witView, decRoot, h1, h2, h3, decHigh, hdec, hv0]
    · have hn : ¬ vspaceForAsid (asidOfA asid) σ = some (specPtr ptr) := by
        intro h
        have h1 : vspaceForAsid (BitVec.ofNat 16 asid.val) σ = some (specPtr r1) := hrel2.1
        exact he (specPtr_inj (Option.some.inj ((show vspaceForAsid (asidOfA asid) σ = _ from h1).symm.trans h)))
      simp only [vmHead, hfv, bind_ok, ↓reduceIte, he]
      exact kern hn
  · have hn : ¬ vspaceForAsid (asidOfA asid) σ = some (specPtr ptr) := by
      intro h
      exact hrel2 _ h (hVS.s1 (specPtr t) (specPtr ptr) (asidOfA asid) _ hvt h)
    simp only [vmHead, hfv, bind_ok, ↓reduceIte]
    exact kern hn

end

end

end Fl4ProofsA64.P3.Wit2
