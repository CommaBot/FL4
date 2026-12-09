/-
P4 (DESIGN.md §9), S2f, AArch64: **the scheduling-context unbindings of the final SC-cap arm** for a context of the
subject: `schedContextUnbindAllTcbs`, `schedContextUnbindNtfn` (the notification side is S0 delta 2's `ntfnUnbindSc`, the
context side is `lrefl`; the arm reads the back link `Links.scNtfn`) and `schedContextUnbindReply` (the head Reply's
`replySc` link is `replySetSc`).
-/
import Fl4Proofs.P4.AcFinReply

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L}

theorem schedContextUnbindAllTcbs_fin (hm : aag.mayEditReadyQueues) {σ : State Unit} {sc : ObjRef} {x : Unit × State Unit}
    (hp : PasRefined aag σ) (hown : aag.objAbs sc = aag.subject)
    (h : x ∈ ((schedContextUnbindAllTcbs sc : SMonad Unit Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold schedContextUnbindAllTcbs at h
  obtain ⟨⟨s', σ1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨n, hk, e⟩ := getSchedContext_mem h1
  have e1 : σ1 = σ := e
  rw [e1] at h2
  obtain ⟨⟨isc, σ2⟩, h2a, h2b⟩ := bind_mem h2
  have e2 : (isc, σ2) = (σ.idleSc, σ) := h2a
  cases e2
  rcases when_mem h2b with h3 | e3
  · exact schedContextUnbindTcb_fin hm hp hown h3
  · rw [e3]; exact ⟨Integrity.refl _ _, hp⟩

/-- The notification side of `doUnbindNtfnSc`: the notification names the subject's context. -/
theorem setNtfnScNone_fin {σ : State Unit} {n sc : ObjRef} {x : Unit × State Unit} (hp : PasRefined aag σ)
    (hown : aag.objAbs sc = aag.subject)
    (hlink : ∀ z, σ.kheap n = some (.notification z) → z.ntfnSc = some sc)
    (h : x ∈ ((setNtfnObjRef ntfnScUpdate n none : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold setNtfnObjRef updateSkObjRef at h
  obtain ⟨⟨nt, s1⟩, hz, hs⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getNotification_mem hz
  dsimp only at hk es hs
  rw [es] at hs
  obtain ⟨old, -, e⟩ := setNotification_mem hs
  rw [e]
  exact ⟨Integrity.of_finObj hk (by simp) (by simp) (fun _ => rfl) (Relation.ReflTransGen.single
      (.ntfnUnbindSc nt sc (hlink nt hk) (by rw [hown]; rfl))),
    hp.of_shrink hk (new := .notification (ntfnScUpdate (fun _ => none) nt)) (Or.inr rfl)⟩

theorem schedContextUnbindNtfn_fin {σ : State Unit} {sc : ObjRef} {x : Unit × State Unit} (hp : PasRefined aag σ)
    (hown : aag.objAbs sc = aag.subject)
    (hL : ∀ y k n, σ.kheap sc = some (.schedContext y k) → y.scNtfn = some n →
      ∃ z, σ.kheap n = some (.notification z) ∧ z.ntfnSc = some sc)
    (h : x ∈ ((schedContextUnbindNtfn sc : SMonad Unit Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold schedContextUnbindNtfn at h
  obtain ⟨⟨o, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨y, k, hk, e⟩ := getScObjRef_memC h1
  have eo : o = y.scNtfn := (Prod.mk.inj e).1
  have es : s1 = σ := (Prod.mk.inj e).2
  rw [es] at h2
  rw [eo] at h2
  cases hn : y.scNtfn with
  | none =>
    rw [hn] at h2
    have e2 : x = ((), σ) := h2
    rw [e2]; exact ⟨Integrity.refl _ _, hp⟩
  | some n =>
    rw [hn] at h2
    obtain ⟨z, hz, hzsc⟩ := hL y k n hk hn
    unfold doUnbindNtfnSc at h2
    obtain ⟨⟨u1, s2⟩, h3, h4⟩ := bind_mem h2
    obtain ⟨I1, P1⟩ := setNtfnScNone_fin hp hown (fun z' hz' => by rw [hz] at hz'; cases hz'; exact hzsc) h3
    obtain ⟨I2, P2⟩ := (PIV.updateSc_owned (f := scNtfnUpdate (fun _ => none)) hown (fun _ => Or.inl rfl)
      (fun _ => rfl)) s2 P1 _ h4
    exact ⟨Integrity.trans I1 I2, P2⟩

/-- **`schedContextUnbindReply`** of a context of the subject. -/
theorem schedContextUnbindReply_pik {sc : ObjRef} (hwf : PAS.PolicyWf aag) (hown : aag.objAbs sc = aag.subject) :
    PIK aag (schedContextUnbindReply sc : SMonad Unit Unit) := by
  have hbs : (aag.objAbs sc, Auth.schedBind, aag.subject) ∈ aag.policy := by rw [hown]; exact hwf.2.1 _
  unfold schedContextUnbindReply
  refine PIK.bind_read (E := fun rs => ∀ q ∈ rs, (aag.objAbs sc, Auth.schedBind, aag.objAbs q) ∈ aag.policy)
    (PIK.ro fun s y hy => by obtain ⟨s', n, -, e⟩ := getScReplies_mem hy; rw [e])
    (fun σ hp y hy q hq => ?_) fun rs hE => ?_
  · obtain ⟨s', n, hk, e⟩ := getScReplies_mem hy
    subst e
    exact hp.objs _ _ _ (.scReply sc q ⟨s', n, hk, hq⟩)
  unfold NonDet.unless
  refine PIK.ite _ (fun _ => PIK.pure _) (fun hne => ?_)
  cases rs with
  | nil => exact absurd rfl hne
  | cons a l =>
    refine PIK.bind (setReplySc_pik (Or.inr rfl) hbs (hE a (by simp))) fun _ => ?_
    exact updateSc_bound_pik (f := scRepliesUpdate fun _ => []) hbs
      (fun s => ⟨s.scTcb, [], s.scYieldFrom, by cases s; rfl, Or.inl rfl⟩) (fun s t h => Or.inl h)
      (fun s q hq => absurd hq (by simp [scRepliesUpdate]))

end

end Fl4Proofs.P4
