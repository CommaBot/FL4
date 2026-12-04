/-
P3 (line mmuAD, Wave 3 finish-fact families, step (c)): the queue bundle `NQ K` (SpecInvNtfnQ) across the arms of the
extended dispatcher `fl4PerformInvocationVF` (spec only): the TCB and CNode arms over `capDeleteVF` / `capRevokeVF`,
the untyped arm with its VCPU initialisation, the VM signal (`sendSignalVF`: a `runningVM` target is in no queue), the
frame batch over `capDeleteVF`, the VCPU, EPT and SetEPTRoot arms. `nq_fl4PerformInvocationVF` has the native
`nq_fl4PerformInvocation`'s statement (SpecInvNtfnQH2), its decode fact asked of the `.base` invocations only. No
named premise.
-/
import Fl4Proofs.P3.VmFinVF2
import Fl4Proofs.P3.VmFinFamA
import Fl4Proofs.P3.VmSignal
import Fl4Proofs.P3.SpecInvNtfnQH2
import Fl4Proofs.P3.SpecInvFbK
import Fl4Proofs.P3.DelVF
open Classical

namespace Fl4Proofs.P3.SInv
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.VmFin

noncomputable section

set_option maxHeartbeats 4000000

variable {K : List ObjRef}

macro_rules | `(tactic| nq_leaf) => `(tactic| with_reducible exact nq_capDeleteVF _)
macro_rules | `(tactic| nq_leaf) => `(tactic| with_reducible exact nq_capRevokeVF _)
macro_rules | `(tactic| nq_leaf) => `(tactic| with_reducible exact nq_setArchV _ _ _)
macro_rules | `(tactic| nq_leaf) => `(tactic| with_reducible exact nq_vcpuDetachF _)
macro_rules | `(tactic| nq_leaf) => `(tactic| with_reducible exact ik_guestUnmapV (fun p a => nq_setArchV _ p a) _ _ _ _ _)
macro_rules | `(tactic| nq_leaf) => `(tactic| with_reducible exact ik_ioPortRevokeV (fun v g => nq_vcpuUpdateV v g) _)

theorem nq_installTcbCapVF (t : ObjRef) (sl : CslotPtr) (n : Nat) (o : Option (Cap × CslotPtr)) :
    NQKE K (installTcbCapVF (Z := Unit) t sl n o) := by
  unfold installTcbCapVF; nq2_auto
macro_rules | `(tactic| nq_leaf) => `(tactic| with_reducible exact nq_installTcbCapVF _ _ _ _)

theorem nq_installTcbFrameCapVF (t : ObjRef) (sl : CslotPtr) (b : Option (VSpaceRef × Option (Cap × CslotPtr))) :
    NQKE K (installTcbFrameCapVF (Z := Unit) t sl b) := by
  unfold installTcbFrameCapVF; nq2_auto
macro_rules | `(tactic| nq_leaf) => `(tactic| with_reducible exact nq_installTcbFrameCapVF _ _ _)

theorem pj_installTcbCapVF {L : List ObjRef} (t : ObjRef) (sl : CslotPtr) (n : Nat) (o : Option (Cap × CslotPtr)) :
    PJKE L (installTcbCapVF (Z := Unit) t sl n o) := by
  unfold installTcbCapVF
  cases o with
  | none => exact ike_returnOk _
  | some p =>
    obtain ⟨c, src⟩ := p
    refine ike_bind (pj_capDeleteVF _) fun _ => ?_
    pj_auto
macro_rules | `(tactic| pj_leaf) => `(tactic| with_reducible exact pj_installTcbCapVF _ _ _ _)

/-- `invoke_tcb` at the extended dispatcher (the native `nq_invokeTcbK`'s statement). -/
theorem nq_invokeTcbKVF (a0 : TcbInvocation) :
    HKE (fun s => NQ K s ∧ PJ K s) (NQ K) (invokeTcbVF (Z := Unit) a0) := by
  cases a0
  case threadControlCaps target slot fh th cr vr buf =>
    refine fun σ hσ y hy =>
      (?_ : NQKE K (invokeTcbVF (Z := Unit) (.threadControlCaps target slot fh th cr vr buf))) σ hσ.1 y hy
    unfold invokeTcbVF; nq2_auto
  case threadControlSched target slot fh mcp prio sc =>
    cases prio with
    | none =>
      refine fun σ hσ y hy =>
        (?_ : NQKE K (invokeTcbVF (Z := Unit) (.threadControlSched target slot fh mcp none sc))) σ hσ.1 y hy
      simp only [invokeTcbVF, NonDet.maybeM]
      nq2_auto
    | some p =>
      obtain ⟨p1, p2⟩ := p
      simp only [invokeTcbVF, NonDet.maybeM]
      refine hke_bind (hk_of_ik (ik_nqpj (by nq2_auto) (by pj_auto))) (fun _ => ?_) (fun _ h => h.1)
      refine hke_bind (hk_of_ik (ik_nqpj (by nq2_auto) (by pj_auto))) (fun _ => ?_) (fun _ h => h.1)
      refine hke_bind (R := NQ K) (hk_liftE (hk_pre (nq_setPriority_K target p1) fun s h =>
        ⟨h.1, fun ht x hx => pj_epB h.2 ht hx⟩)) (fun _ => hk_of_ik (by nq2_auto)) (fun _ h => h)
  all_goals
    simp only [invokeTcbVF]
    exact nq_invokeTcbK _

theorem nq_invokeCnodeVF (i : CnodeInvocation) : NQKE K (invokeCnodeVF (Z := Unit) i) := by
  cases i <;> first | exact nq_capRevokeVF _ | exact nq_capDeleteVF _ | exact nq_invokeCnode _

theorem nq_sendSignalVF (onCore remoteCur : ObjRef → Bool) (n : ObjRef) (bd : Badge) :
    NQK K (sendSignalVF (Z := Unit) onCore remoteCur n bd) := by
  intro σ hσ y hy
  unfold sendSignalVF at hy
  obtain ⟨z, hz, hy⟩ := hy
  have hz2 : z.2 = σ := (show IK (fun s => s = σ) (getNotification (Z := Unit) n) by
    unfold getNotification; repeat' (first | exact ik_getObject _ | ik_step0 | ik_unfold)) σ rfl z hz
  rw [hz2] at hy
  dsimp only at hy
  cases ho : z.1.ntfnObj <;> cases hbt : z.1.ntfnBoundTcb <;> simp only [ho, hbt] at hy
  case idleNtfn.some tcb =>
    obtain ⟨w, hw, hy⟩ := hy
    obtain ⟨e2, x, hk, e1⟩ := PPS.getThreadState_mem hw
    rw [e2] at hy
    obtain ⟨c, hc⟩ := Fl4Proofs.P3.v3_sigComp_one onCore remoteCur hk
    obtain ⟨u, hu, hy⟩ := hy
    rw [hc] at hu
    obtain rfl := Set.mem_singleton_iff.1 hu
    dsimp only at hy
    by_cases hg : w.1 = .runningVM ∧ c = true
    · rw [if_pos hg] at hy
      have hs : x.tcbState = .runningVM := e1.trans hg.1
      have h1 : NQ (tcb :: K) σ := nq_consR hσ hk (by rw [hs]; simp [isBoN]) (by rw [hs]; simp [epBlocked])
      obtain ⟨v, hv, hy⟩ := hy
      have h2 : NQ K v.2 := nq_tail (nq_vmReportF (K := tcb :: K) tcb bd (List.mem_cons_self ..) σ h1 v hv)
      exact (show NQK K _ by nq2_auto) v.2 h2 y hy
    · rw [if_neg hg] at hy
      exact nq_sendSignal n bd σ hσ y hy
  all_goals exact nq_sendSignal n bd σ hσ y hy

theorem nq_setVcpuV (v : ObjRef) (s : VcpuState) : NQK K (setVcpu (Z := Unit) v s) := by
  unfold setVcpu; exact nq_setArchV _ _ _
macro_rules | `(tactic| nq_leaf) => `(tactic| with_reducible exact nq_setVcpuV _ _)

theorem nq_performVcpuInvocationF (i : VcpuInvocation) : NQK K (performVcpuInvocationF (Z := Unit) i) := by
  cases i <;> unfold performVcpuInvocationF <;> (try unfold associateVcpuTcbF) <;> (try unfold ioPortSetOwner) <;>
    nq_auto

theorem nq_performEptInvocation (i : EptInvocation) : NQK K (performEptInvocation (Z := Unit) i) := by
  cases i <;> unfold performEptInvocation <;> (try unfold storeGuestEntry) <;> nq_auto

theorem nq_invokeSetEptRootF (i : SetEptRootInvocation) : NQKE K (invokeSetEptRootF (Z := Unit) i) := by
  unfold invokeSetEptRootF; nq_auto

theorem nq_performFrameBatchVF (b : Fl4FrameBatchInvocation) : NQK K (performFrameBatchVF (Z := Unit) b) := by
  unfold performFrameBatchVF
  refine ik_performFrameBatchWith (fun w => ?_) (by unfold flushAll; nq_auto)
  refine ik_fbEntryWith b w (fun _ => by unfold fbEntry; nq_auto) (by nq_auto) (fun _ => by nq_auto)
    (fun _ _ _ _ _ _ _ => ik_fbDeferDelete _ _ _ _ _ _ _ _ (fun va => by unfold unmapPageUnflushed; nq_auto)
      (by nq_auto))
    (fun sl => nq_capDeleteVF sl)

/-- The extended dispatcher's untyped arm. -/
theorem nq_fl4InvokeUntypedV (ui : UntypedInvocation) (σ : State Unit) (hI : SInvU.UtInv σ)
    (hok : SInvU.UtRetOK σ ui) (hD : NqDet σ) (hσ : NQ K σ) :
    ∀ y ∈ (ExceptT.run (fl4InvokeUntypedV (Z := Unit) ui) σ).1, NQ K y.2 := by
  intro y hy
  unfold fl4InvokeUntypedV at hy
  rw [ExceptT.run_bind] at hy
  obtain ⟨z, hz, hy⟩ := hy
  have hbz := nq_invokeUntyped (K := K) ui σ hI hok hD hσ z hz
  obtain ⟨r, s1⟩ := z
  cases r with
  | error e =>
    dsimp only at hy
    obtain rfl := Set.mem_singleton_iff.1 hy; exact hbz
  | ok u =>
    dsimp only at hy
    refine (?_ : NQKE K _) s1 hbz y hy
    cases ui <;> nq_auto

/-- **The extended dispatcher keeps `NQ`** (the native `nq_fl4PerformInvocation`'s statement). -/
theorem nq_fl4PerformInvocationVF (onCore remoteCur : ObjRef → Bool) (bl call don : Bool) (inv : Fl4InvocationV) :
    HKE (fun σ => NQ K σ ∧ σ.curThread ∈ K ∧ PJ K σ ∧ (∀ i, inv = .base i → NqDec σ i) ∧ SInvU.UtInv σ ∧ NqDet σ)
      (fun s => NQ [] s ∧ (bl = false → NQ K s))
      (fl4PerformInvocationVF (Z := Unit) onCore remoteCur bl call don inv) := by
  cases inv with
  | base b =>
    have native : HKE (fun σ => NQ K σ ∧ σ.curThread ∈ K ∧ PJ K σ ∧ (∀ i, (Fl4InvocationV.base b) = .base i → NqDec σ i)
        ∧ SInvU.UtInv σ ∧ NqDet σ) (fun s => NQ [] s ∧ (bl = false → NQ K s))
        (fl4PerformInvocation (Z := Unit) bl call don b) :=
      hk_pre (nq_fl4PerformInvocation bl call don b) fun σ h =>
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1 b rfl, h.2.2.2.2.1, h.2.2.2.2.2⟩
    cases b
    case invokeUntyped i =>
      intro σ hσ y hy
      simp only [fl4PerformInvocationVF] at hy
      rw [ExceptT.run_bind] at hy
      obtain ⟨z, hz, hy⟩ := hy
      have hbz := nq_fl4InvokeUntypedV (K := K) i σ hσ.2.2.2.2.1 ((hσ.2.2.2.1 _ rfl).1 i rfl) hσ.2.2.2.2.2 hσ.1 z hz
      obtain ⟨r, s1⟩ := z
      cases r with
      | error e =>
        dsimp only at hy
        obtain rfl := Set.mem_singleton_iff.1 hy; exact nqP_of hbz
      | ok u =>
        dsimp only at hy
        obtain rfl := Set.mem_singleton_iff.1 hy; exact nqP_of hbz
    case invokeNotification n bd =>
      refine fun σ hσ y hy => nqP_of ((?_ : NQKE K _) σ hσ.1 y hy)
      simp only [fl4PerformInvocationVF, withoutPreemption]
      exact ike_bind (ike_liftE (nq_sendSignalVF onCore remoteCur n bd)) fun _ => ike_returnOk _
    case invokeTCB i =>
      simp only [fl4PerformInvocationVF]
      exact fun σ hσ y hy => nqP_of (nq_invokeTcbKVF i σ ⟨hσ.1, hσ.2.2.1⟩ y hy)
    case invokeCNode i =>
      refine fun σ hσ y hy => nqP_of ((?_ : NQKE K _) σ hσ.1 y hy)
      simp only [fl4PerformInvocationVF]
      exact ike_bind (nq_invokeCnodeVF i) fun _ => ike_returnOk _
    case invokeArchObject i =>
      cases i with
      | frameBatch b =>
        refine fun σ hσ y hy => nqP_of ((?_ : NQKE K _) σ hσ.1 y hy)
        simp only [fl4PerformInvocationVF]
        exact ike_liftE (nq_performFrameBatchVF b)
      | _ => exact native
    all_goals exact native
  | vcpu i =>
    refine fun σ hσ y hy => nqP_of ((?_ : NQKE K _) σ hσ.1 y hy)
    simp only [fl4PerformInvocationVF]
    exact ike_liftE (nq_performVcpuInvocationF i)
  | ept i =>
    refine fun σ hσ y hy => nqP_of ((?_ : NQKE K _) σ hσ.1 y hy)
    simp only [fl4PerformInvocationVF]
    exact ike_liftE (ik_bind (nq_performEptInvocation i) fun _ => ik_pure _)
  | setEptRoot i =>
    refine fun σ hσ y hy => nqP_of ((?_ : NQKE K _) σ hσ.1 y hy)
    simp only [fl4PerformInvocationVF]
    exact ike_bind (nq_invokeSetEptRootF i) fun _ => ike_returnOk _

end

end Fl4Proofs.P3.SInv
