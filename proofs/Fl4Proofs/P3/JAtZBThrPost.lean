/-
P3 (line mmuAD, Stage 3, Thread labels, route F): **the label post over `JAtZB` with `NatFoot`, and the caller's
restart in that form**.

* `ThrPost`: what `tcb::decode` at a label leaves, over `JAtZB`: either the error arm (store and arch unchanged, the
  decoder's single outcome a related error) or the decoder's invocation, the spec's caller restart, an `.ok []` outcome
  of the native `invokeTcb`, and `JAtZB` with the native footprint `NatFoot` of the whole call. The VM adapter is
  `VmEptState.thrPost` (P3/VmEntryS3ThrAdapt). None of the route-F labels preempts.
* `JAtZB.restartCallerF`: `JAtZ.restartJ` (`tcb::restart_caller`) over `JAtZB`, from `JAtZB.restartRunJ`.

No premise. New file; no existing statement changed.
-/
import Fl4Proofs.P3.XTopJointBudgetF
import Fl4Proofs.P3.XTopJointTcbInstall
import Fl4Proofs.P3.NatFoot
import Fl4Proofs.P3.XTopJointStep
import Fl4Proofs.P3.XTopJointMRTcbL
import Fl4Proofs.P3.JAtZBThrSched
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- The TCB invocations that install no cap: the extended perform `invokeTcbVF` is the native one on them
(`thrPost`'s adapter proves it). -/
def NativeTcbInv : Fl4Spec.TcbInvocation → Prop
  | .threadControlCaps .. => False
  | .threadControlSched _ _ fh _ _ _ => fh = none
  | _ => True

/-- The post of a route-F Thread label (module docstring). -/
def ThrPost (arI : machine.Arch A) (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap) (Cs : Set U64) (s : S) (a : A)
    (σ : Fl4Spec.State Unit) (m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4Invocation)
    (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  (∃ e, res.1 = .Err e ∧ res.2.1 = s ∧ res.2.2 = a ∧
    ∃ e', m.run σ = ({(.error e', σ)}, False) ∧ ErrRel e e') ∨
  (∃ i : Fl4Spec.TcbInvocation, DecOut m σ (.invokeTCB i) ∧ NativeTcbInv i ∧
    res.1 = .Ok () ∧ ∃ σ1, Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
    ∃ σ', ((.ok [], σ') : Except Unit (List Fl4Spec.Data) × Fl4Spec.State Unit) ∈
        ((Fl4Spec.invokeTcb (Z := Unit) i).run σ1).1 ∧
      ∃ (V : XVs) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        JAtZB (L := L) arI AR (Z.mv Z.G V) H Cs Ac' Lst' D' res.2.1 res.2.2 σ' ∧
        NatFoot (L := L) Z s σ res.2.1 σ')

/-- The post of a route-F Thread label that replies inside the decoder (`ReadRegisters`): the error arm, or the
caller no longer `Restart`, an `.ok rr` outcome of the native `invokeTcb`, the spec's success tail and `JAtZB` with
the native footprint of the whole call. -/
def ThrPostR (arI : machine.Arch A) (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap) (Cs : Set U64) (s : S) (a : A)
    (σ : Fl4Spec.State Unit) (call : Bool) (m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4Invocation) (ct : U64)
    (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  (∃ e, res.1 = .Err e ∧ res.2.1 = s ∧ res.2.2 = a ∧
    ∃ e', m.run σ = ({(.error e', σ)}, False) ∧ ErrRel e e') ∨
  (res.1 = .Ok () ∧ L.mem res.2.1 (stA ct) ≠ sched.TS_RESTART ∧
    ∃ i : Fl4Spec.TcbInvocation, DecOut m σ (.invokeTCB i) ∧ NativeTcbInv i ∧
    ∃ σ1, Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
    ∃ rr σy, ((.ok rr, σy) : Except Unit (List Fl4Spec.Data) × Fl4Spec.State Unit) ∈
        ((Fl4Spec.invokeTcb (Z := Unit) i).run σ1).1 ∧
      ∃ z ∈ (specTail call ct.bv rr σy).1, RelTopM (L := L) res.2.1 z.2 ∧
      ∃ (V : XVs) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        JAtZB (L := L) arI AR (Z.mv Z.G V) H Cs Ac' Lst' D' res.2.1 res.2.2 z.2 ∧
        NatFoot (L := L) Z s σ res.2.1 z.2)

/-- The error arm of `ThrPost`: the state unchanged. -/
theorem ThrPost.err {m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4Invocation} {e : error.Exc} {e' : Fl4Spec.SyscallError}
    (h : m.run σ = ({(.error e', σ)}, False)) (hr : ErrRel e e') :
    ThrPost (L := L) arI AR Z H Cs s a σ m (.Err e, s, a) :=
  Or.inl ⟨e, rfl, rfl, rfl, e', h, hr⟩

/-- `JAtZ.stallT` over `JAtZB`: every thread of `T` is on this core, so its remote stall is the no-op. -/
theorem JAtZB.stallT (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) :
    ∀ q ∈ Z.T, smp.remote_tcb_stall st arI s a q = ok (s, a) :=
  fun _ hq => spec_eq_ok (remote_tcb_stall_id (ar := arI) a J.xtop.fin.1.1.1 hq)

/-- `JAtZ.ne_idle` over `JAtZB`. -/
theorem JAtZB.ne_idle (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {p : U64} (hpI : p ≠ L.idleW s) :
    p.bv ≠ σ.idleThread := by
  have hS := J.xtop.fin.1.1.1
  obtain ⟨Q, R, hc, hs⟩ := hS.lists
  have ei : L.idleW s = nodeW st s Z.c layout.node.IDLE_THREAD := by
    unfold P1.LawfulStore.idleW nodeW; rw [hc.cur]
  intro e
  exact hpI (Eq.symm (by rw [ei]; apply P1.eq_of_bv; rw [← hs.idleTh, ← e]))

/-- **A kheap-preserving scheduler step is a native step** (`SchW` words). -/
theorem JAtZB.schedStepN (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {s' : S} {σ' : Fl4Spec.State Unit}
    (hS : SchedStep (L := L) Z.th s σ s' σ') : NatFoot (L := L) Z s σ s' σ' := by
  have hW := (hS.2.1 Z.N Z.T Z.C Z.c J.thT J.xtop.fin.1.1.1 J.xtop.fin.1.1.2.2.1).2.1
  have hT : P1.TcbPlaced Z.T := J.ip.e.tcb
  refine NatFoot.ofW J.xtop hW (fun _ h => schW_oobj J.xtop.fin.1.1.1.placed.tcb h) (fun _ h => J.schW_nv h)
    (fun b h => ?_) (NatK.of_kheap hS.1.kh)
  rcases h with ⟨y, hy, rfl | rfl | rfl⟩ | h | h
  · have e := tfield_val (hT y hy) (K := 3480#u64) (by simp)
    exact J.tcbW_nh hy (by rw [e]; omega) (by rw [e]; simp)
  · have e := tfield_val (hT y hy) (K := 3488#u64) (by simp)
    exact J.tcbW_nh hy (by rw [e]; omega) (by rw [e]; simp)
  · have e := tfield_val (hT y hy) (K := 3592#u64) (by simp)
    exact J.tcbW_nh hy (by rw [e]; omega) (by rw [e]; simp)
  · exact J.tfoot_nh (Or.inl (Sched.KFoot.of_sfoot (Or.inr ⟨h.1, h.2.1⟩)))
  · obtain ⟨K, hK, eK⟩ := h
    intro e
    have hv : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val J.kern.ksbFit
    rw [e, hv] at eK
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
    omega

/-- **`tcb::restart_caller` over `JAtZB`** (module docstring). -/
theorem JAtZB.restartCallerF (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (hni : Entered σ) {ct : U64}
    (hct : sched.cur_thread st s = ok ct) :
    ∃ s1 σ1 x, tcb.restart_caller st s = ok s1 ∧
      Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      σ.kheap ct.bv = some (.tcb x) ∧ σ.curThread = ct.bv ∧
      σ1 = Notif.stsAct (Notif.updK σ ct.bv (.tcb { x with tcbState := .restart })) ct.bv ∧
      (∀ u, σ1.schedulerAction = .switchThread u → False) ∧ σ1.idleThread = σ.idleThread ∧
      σ1.curThread = σ.curThread ∧ sched.set_thread_state st s ct sched.TS_RESTART = ok s1 ∧
      ∃ (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64), JAtZB (L := L) arI AR Z H Cs Ac' Lst' D' s1 a σ1 ∧
        NatFoot (L := L) Z s σ s1 σ1 := by
  obtain ⟨hcur, x, hk, hrun⟩ := J.curRunnable hni hct
  obtain ⟨s1, σ1, hst, e, hs1, Ac1, Lst1, D1, J1, F1⟩ := J.restartRunJ hct hk hrun
  have hrc : tcb.restart_caller st s = ok s1 := by
    simp [tcb.restart_caller, hct, bind_ok, hs1]
  refine ⟨s1, σ1, x, hrc, hst, hk, hcur, e, ?_, ?_, ?_, hs1, Ac1, Lst1, D1, J1, F1⟩
  · subst e
    intro u e
    unfold Notif.stsAct at e
    split_ifs at e
    all_goals first
      | (have e2 : σ.schedulerAction = .switchThread u := e
         rw [hni.2] at e2; cases e2)
      | cases e
  · subst e; unfold Notif.stsAct; split_ifs <;> rfl
  · subst e; exact (stsAct_fields _ _).2.1

end

end

end Fl4Proofs.P3
