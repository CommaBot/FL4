/-
P4 (DESIGN.md §9), S2f, AArch64: **scheduling-context unbinding that the S0 rules cover**: `schedContextUnbindTcb`
and `schedContextSetInactive` of a context of the subject. The bound thread may be foreign: its write is `tcbSc`
(`schedBind`, from the `scTcb` edge). Premise: the PAS flag `aag.mayEditReadyQueues`.

The notification, yield-from and reply-stack unbindings are not here: no S0 constructor covers their writes.
-/
import Fl4ProofsA64.P4.AcFinSched
import Fl4ProofsA64.P4.AcScBase

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- An update of a context of the subject that binds no new thread. -/
theorem updateSc_owned {σ : State Z} {p : ObjRef} {f : SchedContext → SchedContext} {x : Unit × State Z}
    (hp : PasRefined aag σ) (hown : aag.objAbs p = aag.subject)
    (hf : ∀ s, (f s).scTcb = s.scTcb ∨ (f s).scTcb = none)
    (hn : ∀ s, (f s).scNtfn = s.scNtfn) (hr : ∀ s, ∀ r ∈ (f s).scReplies, r ∈ s.scReplies)
    (h : x ∈ ((updateSchedContext p f : SMonad Z Unit) σ).1)
    (hy : ∀ s, (f s).scYieldFrom = s.scYieldFrom ∨ (f s).scYieldFrom = none := by intro s; exact Or.inl rfl) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold updateSchedContext at h
  obtain ⟨⟨ko, s⟩, hz, g⟩ := bind_mem h
  obtain ⟨ko', hk, e⟩ := getObject_memC hz
  cases e
  dsimp only at g
  cases ko with
  | schedContext sc n =>
    dsimp only at g
    unfold setSchedContext at g
    obtain ⟨_, _, e⟩ := setObject_memC g
    subst e
    exact ⟨Integrity.of_ownedUpd _ p _ hown, hp.of_shrink hk (new := .schedContext (f sc) n) ⟨hf sc, hr sc, hy sc⟩⟩
  | _ => simp [NonDet.fail] at g

/-- **`schedContextSetInactive`** of a context of the subject. -/
theorem schedContextSetInactive_fin {σ : State Z} {p : ObjRef} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hown : aag.objAbs p = aag.subject) (h : x ∈ ((schedContextSetInactive p : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold schedContextSetInactive at h
  obtain ⟨⟨u1, s1⟩, h1, g1⟩ := bind_mem h
  obtain ⟨I1, P1⟩ := updateSc_owned (f := scRefillsUpdate fun _ => []) hp hown (fun _ => Or.inl rfl)
    (fun _ => rfl) (fun _ _ h => h) h1
  obtain ⟨⟨u2, s2⟩, h2, g2⟩ := bind_mem g1
  obtain ⟨I2, P2⟩ := updateSc_owned (f := scRefillMaxUpdate fun _ => 0) P1 hown (fun _ => Or.inl rfl)
    (fun _ => rfl) (fun _ _ h => h) h2
  obtain ⟨⟨u3, s3⟩, h3, g3⟩ := bind_mem g2
  obtain ⟨I3, P3⟩ := updateSc_owned (f := scBudgetUpdate fun _ => 0) P2 hown (fun _ => Or.inl rfl)
    (fun _ => rfl) (fun _ _ h => h) h3
  obtain ⟨I4, P4⟩ := updateSc_owned (f := scSporadicUpdate fun _ => false) P3 hown (fun _ => Or.inl rfl)
    (fun _ => rfl) (fun _ _ h => h) g3
  exact ⟨Integrity.trans I1 (Integrity.trans I2 (Integrity.trans I3 I4)), P4⟩

/-- **`schedContextUnbindTcb`** of a context whose label has `schedBind` to the subject (its thread's side is
`tcbScReclaim`). -/
theorem schedContextUnbindTcb_bound_fin (hm : aag.mayEditReadyQueues) {σ : State Z} {scp : ObjRef} {x : Unit × State Z}
    (hp : PasRefined aag σ) (hbs : (aag.objAbs scp, Auth.schedBind, aag.subject) ∈ aag.policy)
    (h : x ∈ ((schedContextUnbindTcb scp : SMonad Z Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold schedContextUnbindTcb at h
  obtain ⟨⟨sc, s0⟩, hz, g⟩ := bind_mem h
  obtain ⟨n, hk, es⟩ : ∃ n, σ.kheap scp = some (.schedContext sc n) ∧ s0 = σ := by
    unfold getSchedContext at hz
    obtain ⟨⟨ko, s⟩, hz1, hz2⟩ := bind_mem hz
    obtain ⟨ko', hk, e⟩ := getObject_memC hz1
    cases e
    dsimp only at hz2
    cases ko with
    | schedContext sc' n =>
      have e := pure_mem hz2
      cases e
      exact ⟨n, hk, rfl⟩
    | _ => simp [NonDet.fail] at hz2
  dsimp only at g
  subst es
  obtain ⟨⟨t, s1⟩, h1, g1⟩ := bind_mem g
  obtain ⟨ht, es1⟩ : sc.scTcb = some t ∧ s1 = s0 := by
    cases hh : sc.scTcb with
    | none => rw [hh] at h1; simp [NonDet.assertOpt, NonDet.fail] at h1
    | some t' =>
      rw [hh] at h1
      have e : (t, s1) = (t', s0) := h1
      cases e
      exact ⟨rfl, rfl⟩
  dsimp only at g1
  subst es1
  have ha : (aag.objAbs scp, Auth.schedBind, aag.objAbs t) ∈ aag.policy := hp.objs _ _ _ (.scTcb scp t ⟨sc, n, hk, ht⟩)
  obtain ⟨y2, hy2, g2⟩ := bind_mem g1
  have e2 : y2 = (s1.curThread, s1) := hy2
  subst e2
  dsimp only at g2
  have leaf : ∀ (m : SMonad Z Unit), SchedLeaf aag m → ∀ (s s' : State Z) (u : Unit), PasRefined aag s →
      (u, s') ∈ (m s).1 → Integrity aag s s' ∧ PasRefined aag s' := by
    intro m hm' s s' u hps hmm
    obtain ⟨I, P, -, -⟩ := hm' s hps _ hmm
    exact ⟨I, P⟩
  obtain ⟨⟨u3, s3⟩, h3, g3⟩ := bind_mem g2
  have F3 : Integrity aag s1 s3 ∧ PasRefined aag s3 := by
    rcases when_mem h3 with h | h
    · exact leaf _ (schedLeaf_of_fc hm _) _ _ _ hp h
    · cases h; exact ⟨Integrity.refl _ _, hp⟩
  obtain ⟨I3, P3⟩ := F3
  obtain ⟨⟨u4, s4⟩, h4, g4⟩ := bind_mem g3
  obtain ⟨I4, P4⟩ := leaf _ (schedLeaf_of_fc hm _) _ _ _ P3 h4
  obtain ⟨⟨u5, s5⟩, h5, g5⟩ := bind_mem g4
  obtain ⟨I5, P5⟩ := leaf _ (schedLeaf_of_fc hm _) _ _ _ P4 h5
  obtain ⟨⟨u6, s6⟩, h6, g6⟩ := bind_mem g5
  unfold setTcbObjRef at h6
  obtain ⟨tc, htc, e6⟩ := threadSet_memF h6
  cases e6
  have I6 : Integrity aag s5 (updHeap s5 t (.tcb (tcbSchedContextUpdate (fun _ => none) tc))) :=
    Integrity.of_finObj htc (by simp) (by simp) (fun _ => rfl)
      (Relation.ReflTransGen.single (.tcbScReclaim tc (aag.objAbs scp) ⟨aag.subject, rfl, hbs⟩ ha))
  have P6 := P5.of_shrink htc (new := .tcb (tcbSchedContextUpdate (fun _ => none) tc))
    ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩
  unfold setScObjRef updateSchedContext at g6
  obtain ⟨⟨ko, s7⟩, hz7, g7⟩ := bind_mem g6
  obtain ⟨ko', hk7, e7⟩ := getObject_memC hz7
  cases e7
  dsimp only at g7
  cases ko with
  | schedContext y7 k7 =>
    dsimp only at g7
    unfold setSchedContext at g7
    obtain ⟨_, _, e8⟩ := setObject_memC g7
    subst e8
    exact ⟨Integrity.trans I3 (Integrity.trans I4 (Integrity.trans I5 (Integrity.trans I6
      (Integrity.of_scUpd _ scp y7 _ k7 hk7 (IntegrityAtomic.scSubjectBound y7 k7 none y7.scYieldFrom y7.scReplies
        aag.subject rfl hbs (Or.inl rfl)))))), P6.of_scPol hk7 (Or.inr rfl) (fun r h => h)⟩
  | _ => simp [NonDet.fail] at g7

/-- **`schedContextUnbindTcb`** of a context of the subject. -/
theorem schedContextUnbindTcb_fin (hm : aag.mayEditReadyQueues) {σ : State Z} {scp : ObjRef} {x : Unit × State Z}
    (hp : PasRefined aag σ) (hown : aag.objAbs scp = aag.subject)
    (h : x ∈ ((schedContextUnbindTcb scp : SMonad Z Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 :=
  schedContextUnbindTcb_bound_fin hm hp (by rw [hown]; exact hp.wf.2.1 _) h

end

end Fl4ProofsA64.P4
