/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4, real `capRevoke` of a slot with a child, part 2: the run** (part 1: `ConfWitRevKidX`).
`capRevoke xwu_slot` in `xwc4w_S q` selects the child (`selectExt` reads the CDT list), runs `capDelete` (finalise = null/null,
`emptySlot` clears the slot and its CDT entry), takes the `returnOk` branch of `preemptionPoint`, and recurses childless. `xwc4w_witness`:
joint pair `q = 0 / 1`, `xwdel_K` and `CdtLab` on both, the child among the descendants, both runs `.ok ()`, the child gone, post-states
different, `ReadsEquivX` and `AffectsEquivX`. Not covered: Zombies, object finalisation, the `throwError` branch of the preemption point.
Premise **[P]** `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfWitRevKidX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-! ### The run -/

theorem xwc4w_capDel {σ s' : State DetExt} {sl : CslotPtr} (hg : (xwu_cap, σ) ∈ ((getCap sl : SMonad DetExt Cap) σ).1)
    (he : ((), s') ∈ ((emptySlot sl .nullCap : SMonad DetExt Unit) σ).1) : (Except.ok (), s') ∈ ((capDelete sl).run σ).1 := by
  have fs : (Except.ok (true, Cap.nullCap), σ) ∈ ((recDel (.finaliseSlotCall sl true)).run σ).1 := by
    refine (lfp_prefixedX (fun r c => recDelF r c) (fun f g h i s => recDelF_mono h i s) (.finaliseSlotCall sl true) _).1 ?_
    show _ ∈ ((recDelF recDel (.finaliseSlotCall sl true)).run σ).1
    simp only [recDelF, withoutPreemption]
    refine xwdel_be (xwdel_le hg) ?_
    rw [if_neg (xwdel_ne.2)]
    refine xwdel_be (a := decide (isFinalCap' xwu_cap σ)) (s1 := σ) (xwdel_le (Set.mem_singleton _)) ?_
    refine xwdel_be (a := (Cap.nullCap, Cap.nullCap)) (s1 := σ) (xwdel_le (pi _)) ?_
    dsimp only
    rw [if_pos (show capRemoveable .nullCap sl from trivial)]
    exact Set.mem_singleton _
  have del : (Except.ok (undefined : Bool × Cap), s') ∈ ((recDel (.cTEDeleteCall sl true)).run σ).1 := by
    refine (lfp_prefixedX (fun r c => recDelF r c) (fun f g h i s => recDelF_mono h i s) (.cTEDeleteCall sl true) _).1 ?_
    show _ ∈ ((recDelF recDel (.cTEDeleteCall sl true)).run σ).1
    simp only [recDelF, withoutPreemption]
    refine xwdel_be fs ?_
    dsimp only
    refine xwdel_be (a := ()) (s1 := s') (xwdel_le ?_) (Set.mem_singleton _)
    unfold NonDet.when
    rw [if_pos (Or.inl rfl)]
    exact he
  show _ ∈ ((capDelete sl : PMonad DetExt Unit) σ).1
  unfold capDelete
  exact xwdel_be del (Set.mem_singleton _)

/-- `emptySlot` of the child: its slot and CDT entry go, the heap changes only in `tcbVtable`. -/
theorem xwc4w_empty (q : Priority) : ∃ s' : State DetExt, ((), s') ∈ ((emptySlot xwc4w_kid .nullCap : SMonad DetExt Unit) (xwc4w_S q)).1 ∧
    s'.kheap = Function.update (xwc4w_S q).kheap xwp_t1 (some (.tcb { xwc4w_tcb with tcbVtable := .nullCap })) ∧
    s'.cdt = (fun _ => none) ∧ s'.exst.workUnitsCompletedInternal = 0 := by
  let σ := xwc4w_S q
  let t : Cdt := Function.update (fun p => if σ.cdt p = some xwc4w_kid then σ.cdt xwc4w_kid else σ.cdt p) xwc4w_kid none
  let s3 : State DetExt := { σ with cdt := t }
  obtain ⟨F, hF⟩ : ∃ F : CdtList → CdtList, ((), cdtListUpdate (fun _ => F (cdtList s3)) s3) ∈
      ((emptySlotExt xwc4w_kid (σ.cdt xwc4w_kid) : NonDet DetState Unit) s3).1 := by
    refine ⟨fun list => match σ.cdt xwc4w_kid with
      | none => Function.update list xwc4w_kid []
      | some p => if p = xwc4w_kid then Function.update list p (listRemove (list p) xwc4w_kid)
        else Function.update (Function.update list p (listReplaceList (list p) xwc4w_kid (list xwc4w_kid))) xwc4w_kid [], ?_⟩
    unfold emptySlotExt
    exact udl s3 _
  let s4 : State DetExt := { s3 with exst := (cdtListUpdate (fun _ => F (cdtList s3)) s3).exst }
  let s5 : State DetExt := { s4 with isOriginalCap := Function.update s4.isOriginalCap xwc4w_kid false }
  have hk5 : s5.kheap xwp_t1 = some (.tcb xwc4w_tcb) := xwc4w_hk q
  have ht : t = fun _ => none := by
    funext p
    by_cases hp : p = xwc4w_kid
    · subst hp; simp [t]
    · simp [t, Function.update_apply, hp, σ, xwc4w_W, xwc4w_cdt]
  refine ⟨updHeap s5 xwp_t1 (.tcb { xwc4w_tcb with tcbVtable := .nullCap }), ?_, rfl, ht, rfl⟩
  unfold emptySlot
  refine bi (xwu_cap, σ) (xwc4w_gc (xwc4w_hk q) (n := 1) (by rw [(xwc4w_map _).2]; rfl)) ?_
  dsimp only
  rw [if_neg (xwdel_ne.2)]
  refine bi (σ.cdt xwc4w_kid, σ) (Set.mem_singleton _) (bi (σ.cdt, σ) (Set.mem_singleton _) (bi (_, σ) (pi _) ?_))
  refine bi ((), s3) (bi (σ, σ) (Set.mem_singleton _) (Set.mem_singleton _)) (bi ((), s4) (deo hF) ?_)
  refine bi ((), s5) (bi (s4.isOriginalCap, s4) (Set.mem_singleton _) (Set.mem_singleton _)) ?_
  exact bi ((), _) (sc1 hk5 .nullCap) (pi _)

/-- `preemptionPoint` takes its `returnOk` branch (the counter is far below the limit). -/
theorem xwc4w_pp {σ : State DetExt} (h : σ.exst.workUnitsCompletedInternal = 0) :
    ∃ s2 : State DetExt, (Except.ok (), s2) ∈ ((preemptionPoint : PMonad DetExt Unit) σ).1 ∧ s2.kheap = σ.kheap ∧ s2.cdt = σ.cdt := by
  have h1 : ((), wuSet σ (σ.exst.workUnitsCompletedInternal + 1)) ∈ ((doExtendedOp updateWorkUnits : SMonad DetExt Unit) σ).1 :=
    deo (σ'' := workUnitsCompletedUpdate (fun _ => workUnitsCompleted σ + 1) σ) (Set.mem_singleton _)
  refine ⟨wuSet σ (σ.exst.workUnitsCompletedInternal + 1), ?_, rfl, rfl⟩
  unfold preemptionPoint
  refine xwdel_be (xwdel_le h1) ?_
  unfold orChoiceE
  refine xwdel_be (a := wuSet σ (σ.exst.workUnitsCompletedInternal + 1)) (s1 := wuSet σ (σ.exst.workUnitsCompletedInternal + 1))
    (xwdel_le (Set.mem_singleton _)) ?_
  refine xwdel_be (a := (false, wuSet σ (σ.exst.workUnitsCompletedInternal + 1))) (s1 := wuSet σ (σ.exst.workUnitsCompletedInternal + 1))
    (xwdel_le ⟨?_, rfl⟩) ?_
  · show _ ∈ (workUnitsLimitReached (wuSet σ (σ.exst.workUnitsCompletedInternal + 1))).1
    refine ⟨(_, wuSet σ (σ.exst.workUnitsCompletedInternal + 1)), Set.mem_singleton _, ?_⟩
    exact Set.mem_singleton_iff.mpr (by simp (config := {decide := true}) [wuSet, h, workUnitsLimit, workUnitsCompleted])
  · dsimp only
    rw [if_neg (by simp)]
    exact Set.mem_singleton _

/-- A childless `capRevoke` of `xwu_slot` returns at once. -/
theorem xwc4w_leaf {σ : State DetExt} (hg : (xwu_cap, σ) ∈ ((getCap xwu_slot : SMonad DetExt Cap) σ).1) (hc : σ.cdt = fun _ => none) :
    (Except.ok (), σ) ∈ ((capRevoke xwu_slot).run σ).1 := by
  refine (lfp_prefixedX (fun r c => capRevokeF r c) (fun f g h i s => capRevokeF_mono h i s) xwu_slot _).1 ?_
  show _ ∈ ((capRevokeF capRevoke xwu_slot).run σ).1
  unfold capRevokeF withoutPreemption
  refine xwdel_be (xwdel_le hg) ?_
  refine xwdel_be (a := σ.cdt) (s1 := σ) (xwdel_le (Set.mem_singleton _)) ?_
  refine xwdel_be (a := descendantsOf xwu_slot σ.cdt) (s1 := σ) (Set.mem_singleton _) ?_
  have none : descendantsOf xwu_slot σ.cdt = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun c hc' => ?_
    have h : Relation.TransGen (fun a b => σ.cdt b = some a) xwu_slot c := hc'
    cases h with
    | single h => simp [hc] at h
    | tail _ h => simp [hc] at h
  unfold NonDetE.whenE
  rw [if_neg (fun h => h.2 none)]
  exact Set.mem_singleton _

theorem xwc4w_run (q : Priority) : ∃ s' : State DetExt, (Except.ok (), s') ∈ ((capRevoke xwu_slot).run (xwc4w_S q)).1 ∧
    s'.cdt = (fun _ => none) ∧ s'.kheap xwp_t2 = (xwc4w_S q).kheap xwp_t2 := by
  obtain ⟨s1, he, hk1, hc1, hw1⟩ := xwc4w_empty q
  obtain ⟨s2, hp, hk2, hc2⟩ := xwc4w_pp hw1
  have hgk := xwc4w_gc (xwc4w_hk q) (n := 1) (by rw [(xwc4w_map _).2])
  have hg0 : (xwu_cap, xwc4w_S q) ∈ ((getCap xwu_slot : SMonad DetExt Cap) (xwc4w_S q)).1 :=
    xwc4w_gc (n := 0) (xwc4w_hk q) (by rw [(xwc4w_map _).1]; rfl)
  have hg2 : (xwu_cap, s2) ∈ ((getCap xwu_slot : SMonad DetExt Cap) s2).1 :=
    xwc4w_gc (n := 0) (T := { xwc4w_tcb with tcbVtable := .nullCap }) (by rw [hk2, hk1]; simp) (by rw [(xwc4w_map _).1]; rfl)
  have hmem : xwc4w_kid ∈ descendantsOf xwu_slot (xwc4w_S q).cdt :=
    Relation.TransGen.single (by show xwc4w_cdt xwc4w_kid = some xwu_slot; simp [xwc4w_cdt])
  have nxt : nextRevokeCap xwu_slot (xwc4w_S q) = xwc4w_kid := by
    simp [nextRevokeCap, nextChild, cdtList, xwc4w_W]
    rfl
  refine ⟨s2, ?_, hc2.trans hc1, ?_⟩
  · refine (lfp_prefixedX (fun r c => capRevokeF r c) (fun f g h i s => capRevokeF_mono h i s) xwu_slot _).1 ?_
    show _ ∈ ((capRevokeF capRevoke xwu_slot).run (xwc4w_S q)).1
    unfold capRevokeF withoutPreemption
    refine xwdel_be (xwdel_le hg0) ?_
    refine xwdel_be (a := (xwc4w_S q).cdt) (s1 := xwc4w_S q) (xwdel_le (Set.mem_singleton _)) ?_
    refine xwdel_be (a := descendantsOf xwu_slot (xwc4w_S q).cdt) (s1 := xwc4w_S q) (Set.mem_singleton _) ?_
    unfold NonDetE.whenE
    rw [if_pos ⟨xwdel_ne.2, fun h => by rw [h] at hmem; exact hmem⟩]
    refine xwdel_be (a := xwc4w_kid) (s1 := xwc4w_S q) (xwdel_le ?_) ?_
    · unfold selectExt
      refine bi (xwc4w_S q, xwc4w_S q) (Set.mem_singleton _) ?_
      dsimp only
      simp only [show StateExt.selectSwitch (xwc4w_S q).exst = true from rfl, if_true]
      refine bi (xwc4w_kid, xwc4w_S q) (by rw [← nxt]; exact pi _) ?_
      exact bi ((), xwc4w_S q) ⟨hmem, rfl⟩ (pi _)
    refine xwdel_be (a := xwu_cap) (s1 := xwc4w_S q) (xwdel_le hgk) ?_
    refine xwdel_be (a := ()) (s1 := xwc4w_S q) (xwdel_le ⟨xwdel_ne.2, rfl⟩) ?_
    refine xwdel_be (a := ()) (s1 := s1) (xwc4w_capDel hgk he) ?_
    refine xwdel_be (a := ()) (s1 := s2) hp ?_
    exact xwc4w_leaf hg2 (hc2.trans hc1)
  · rw [hk2, hk1, Function.update_of_ne (show xwp_t2 ≠ xwp_t1 by decide)]

/-- **Real `capRevoke` run of a slot with a child.** Two related start states; the revocation deletes the child in both (the descendants were
nonempty), returns `.ok ()`, the post-states differ in the hidden thread and are related. -/
theorem xwc4w_witness [X86HwP] : PolicyWfNI wAagSX ∧ ∃ s t : State DetExt, xwe_Joint s t ∧ xwdel_K s ∧ xwdel_K t ∧
    CdtLab wAagSX s ∧ CdtLab wAagSX t ∧
    xwc4w_kid ∈ descendantsOf xwu_slot s.cdt ∧ xwc4w_kid ∈ descendantsOf xwu_slot t.cdt ∧
    ∃ x y : Except Unit Unit × State DetExt, x ∈ ((capRevoke xwu_slot).run s).1 ∧ y ∈ ((capRevoke xwu_slot).run t).1 ∧
      x.1 = .ok () ∧ y.1 = .ok () ∧ x.2.cdt xwc4w_kid = none ∧ y.2.cdt xwc4w_kid = none ∧ x.2 ≠ y.2 ∧
      ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 := by
  obtain ⟨x, hx, cx, kx⟩ := xwc4w_run 0
  obtain ⟨y, hy, cy, ky⟩ := xwc4w_run 1
  obtain ⟨hs, ht, hI, hA, -, -, -⟩ := xwc4w_joint
  have own : wAagSX.objAbs xwu_slot.1 = wAagSX.subject := xwp_lo (by decide)
  have V : RvRX wAagSX ExL.lo xwdel_K xwu_slot (xwc4w_S 0) (xwc4w_S 1) :=
    { rd := hI, af := hA, ps := hs, pt := ht, ks := xwc4w_K 0, kt := xwc4w_K 1, pre := own }
  obtain ⟨-, hr, ha⟩ := capRevoke_rr xwdel_ctx V hx hy
  refine ⟨xwp_wfNI, xwc4w_S 0, xwc4w_S 1, xwc4w_joint, xwc4w_K 0, xwc4w_K 1, xwc4w_cdtLab 0, xwc4w_cdtLab 1,
    Relation.TransGen.single (by show xwc4w_cdt xwc4w_kid = some xwu_slot; simp [xwc4w_cdt]),
    Relation.TransGen.single (by show xwc4w_cdt xwc4w_kid = some xwu_slot; simp [xwc4w_cdt]),
    ((Except.ok (), x)), ((Except.ok (), y)), hx, hy, rfl, rfl, by simp [cx], by simp [cy], fun e => ?_, hr, ha⟩
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  have h := congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e
  simp only [kx, ky] at h
  exact absurd h (by decide)

end

end Fl4Proofs.P4
