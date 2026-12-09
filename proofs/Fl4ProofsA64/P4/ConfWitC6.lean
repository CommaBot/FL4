/-
P4 (DESIGN.md §9), confidentiality **C6 witnesses, stage 1** (policy `gD`, `PolicyWfNI`).

`nbrecv_witness`: the non-blocking receive with a Reply cap (`NBRecv`: `receiveIpc … false (replyCap …)`, `ConfTopRecvNb.receiveIpc_reply_nb_inv_reads_respects`) on the pair `jS (fBase o)` (the subject's thread `1`, an idle endpoint `2`, a
free Reply object `3`, no sender): both states `PasRefined`, `EpCapPre`, `RecvReplyNbPreI` (the no-sender branch `NbIdle`), the one outcome of each run is `doNbrecvFailedTransfer` (the receiver's badge register), related and different.
`untyped_witness`: the `invokeUntyped` retype arm (`invokeUntyped_rr`, no reset, a non-architecture type, no destination slots) on `pS o` of `ConfWitUntyped`, with `UtOk`, `CdtLab.ofPas`; outcomes exist, related, different.
Not witnessed: the full `performInvocation_rr3` (its `K` is `RdK`, null / zombie caps only: it fails on a CNode holding an endpoint cap). No premises.
-/
import Fl4ProofsA64.P4.ConfTopRecvNb
import Fl4ProofsA64.P4.ConfWitReplyRecv
import Fl4ProofsA64.P4.ConfInvTopFull2
import Fl4ProofsA64.P4.ConfWitUntyped

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

abbrev aagC : PASA ExL := wAag gD ExL.lo

theorem nb_idle (o : Notification) : NbIdle 1 2 3 (jS (fBase o)) :=
  ⟨⟨_, k1_of _⟩, ⟨.idleEP, k2_of _⟩, fBase_ns o, fBase_quiet o, fun y h => by
    rw [k3_of] at h; simp only [Option.some.injEq, KernelObject.reply.injEq] at h; subst h; rfl, _, k3_of _⟩

/-- The one outcome of `NBRecv` with a Reply cap on a no-sender state: the receiver's badge register is cleared. -/
theorem nb_eval {σ : State Unit} (h : NbIdle 1 2 3 σ) (R m : CapRights) :
    ∃ x, σ.kheap 1 = some (.tcb x) ∧ receiveIpc (Z := Unit) 1 (.endpointCap 2 0 R) false (.replyCap 3 m) σ =
      ({((), updK σ 1 (.tcb (setReg x badge_register 0)))}, False) := by
  obtain ⟨⟨x, hx⟩, ⟨q, hq⟩, hs, hu, hf, y, hy⟩ := h
  refine ⟨x, hx, ?_⟩
  rw [receiveIpc_eq_after_reply hu hx hq (by rw [← hf y hy]; exact getReplyTcb_eq hy)]
  have hb : receiveIpcBlocked (Z := Unit) false 1 2 (some 3) σ = ({((), updK σ 1 (.tcb (setReg x badge_register 0)))}, False) := by
    unfold receiveIpcBlocked doNbrecvFailedTransfer
    rw [if_neg (by decide), nd_bind_one (asUser_setRegister_eq badge_register 0 hx)]
    rfl
  rcases hs q hq with rfl | ⟨ts, rfl⟩ <;> exact hb

theorem k0_ne {Z : Type} {o o' : Notification} (h : o ≠ o') (σ τ : State Z) (hσ : σ.kheap 0 = some (.notification o)) (hτ : τ.kheap 0 = some (.notification o')) : σ ≠ τ :=
  fun e => h (by have := congrArg (fun s : State Z => s.kheap 0) e; simp only [hσ, hτ] at this; simpa using this)

theorem nbrecv_witness :
    PasRefined aagC (jS (fBase nIdle)) ∧ PasRefined aagC (jS (fBase nAct)) ∧
    ReadsEquiv aagC (jS (fBase nIdle)) (jS (fBase nAct)) ∧ AffectsEquiv aagC ExL.lo (jS (fBase nIdle)) (jS (fBase nAct)) ∧
    ∃ x y : Unit × State Unit, x ∈ ((receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) false (.replyCap 3 rwF) : SMonad Unit Unit) (jS (fBase nIdle))).1 ∧
      y ∈ ((receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) false (.replyCap 3 rwF) : SMonad Unit Unit) (jS (fBase nAct))).1 ∧
      x.1 = y.1 ∧ ReadsEquiv aagC x.2 y.2 ∧ AffectsEquiv aagC ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  have pI : PasRefined aagC (jS (fBase nIdle)) := wit_refinedD (jS_witSt (fBase_ok _ (ntfn_ok (Or.inl rfl))))
  have pA : PasRefined aagC (jS (fBase nAct)) := wit_refinedD (jS_witSt (fBase_ok _ (ntfn_ok (Or.inr rfl))))
  obtain ⟨hR, hA, -⟩ := jS_pair_gen aagC ExL.lo rfl gD_hidden (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  replace hR : ReadsEquiv aagC (jS (fBase nIdle)) (jS (fBase nAct)) := hR
  replace hA : AffectsEquiv aagC ExL.lo (jS (fBase nIdle)) (jS (fBase nAct)) := hA
  have eI := jS_epCapPre_gen pI (by simp [aagC, wAag]) (fBase_ok _ (ntfn_ok (Or.inl rfl))) (fBase_q nIdle)
  have eA := jS_epCapPre_gen pA (by simp [aagC, wAag]) (fBase_ok _ (ntfn_ok (Or.inr rfl))) (fBase_q nAct)
  obtain ⟨x1, hx1, ev1⟩ := nb_eval (nb_idle nIdle) rwF rwF
  obtain ⟨x2, hx2, ev2⟩ := nb_eval (nb_idle nAct) rwF rwF
  have hrr := receiveIpc_reply_nb_inv_reads_respects (Z := Unit) aagC ExL.lo 0 rwF rwF 1 2 3 (by simp [aagC, wAag]) (by simp [rwF]) _ _ hR hA
    ⟨eI, Or.inl (Or.inr (nb_idle nIdle))⟩ ⟨eA, Or.inl (Or.inr (nb_idle nAct))⟩ ((), _) (by rw [ev1]; exact Set.mem_singleton _) ((), _)
    (by rw [ev2]; exact Set.mem_singleton _)
  refine ⟨pI, pA, hR, hA, _, _, by rw [ev1]; exact Set.mem_singleton _, by rw [ev2]; exact Set.mem_singleton _, hrr.1, hrr.2.1, hrr.2.2,
    k0_ne pair_ne _ _ ?_ ?_⟩
  all_goals rw [updK_kheap, Function.update_of_ne (by decide)]; simp [jS_kheap, jK, fBase]

abbrev iU : UntypedInvocation := .retype csSlot false 16 16 .endpointObject 0 ([] : List CslotPtr) false

theorem iU_mem {σ s' : State DetExt} (h : ((), s') ∈ (rbS σ).1) :
    ((Except.ok () : Except Unit Unit), s') ∈ ((invokeUntyped iU : PMonad DetExt Unit).run σ).1 := by
  unfold invokeUntyped
  refine mem_bindE_okD (s' := σ) (a := ()) ?_ (mem_liftED h)
  unfold NonDetE.whenE
  rw [if_neg (by simp)]
  exact mem_of_runD (run_returnOkD _ _)

/-- **The `invokeUntyped` retype arm** (`invokeUntyped_rr`, `UtCov`/`UtOk`/`CdtLab.ofPas`) on the pair `pS o`: the outcomes exist, are related and differ; both `PasRefined`. -/
theorem untyped_witness :
    ∃ x y : Except Unit Unit × State DetExt, x ∈ ((invokeUntyped iU : PMonad DetExt Unit) (pS nIdle)).1 ∧ y ∈ ((invokeUntyped iU : PMonad DetExt Unit) (pS nAct)).1 ∧
      x.1 = y.1 ∧ ReadsEquiv aagC x.2 y.2 ∧ AffectsEquiv aagC ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 ∧ PasRefined aagC x.2 ∧ PasRefined aagC y.2 := by
  obtain ⟨hR, hA, -⟩ := jS_pair_gen aagC ExL.lo rfl gD_hidden (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  obtain ⟨hRp, hAp⟩ := rgSt_equiv (ReadsEquiv.emb hR) (AffectsEquiv.emb hA) (NonArch.cnode 1 cuN) [4]
  obtain ⟨c, hs⟩ := rbS_mem (σ := pS nIdle) (pS_k4 _)
  obtain ⟨c', ht⟩ := rbS_mem (σ := pS nAct) (pS_k4 _)
  have pI := pasRefined_emb.2 (wit_refinedD (pK_wit nIdle (Or.inl rfl)))
  have pA := pasRefined_emb.2 (wit_refinedD (pK_wit nAct (Or.inr rfl)))
  have hok : UtOk aagC iU := ⟨canRead_of_owned (by simp [aagC, wAag, csSlot]), fun d hd => by simp at hd⟩
  have rr := invokeUntyped_rr aagC ExL.lo hRp hAp hok (CdtLab.ofPas pI gD_policyWfNI) (CdtLab.ofPas pA gD_policyWfNI) (fun a h => by cases h)
    _ (iU_mem hs) _ (iU_mem ht)
  exact ⟨_, _, iU_mem hs, iU_mem ht, rr.1, rr.2.1, rr.2.2, k0_ne pair_ne _ _ (post_k0 _ _) (post_k0 _ _), post_ref _ (Or.inl rfl) _, post_ref _ (Or.inr rfl) _⟩

end

end Fl4ProofsA64.P4
