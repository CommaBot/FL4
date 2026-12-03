/-
P3 (line mmuAD, Wave 3 finish-fact families, step (c)): `IL K` / `ILP N K` (IfLiveT with the queue bundle and `P3`) across
the overridden arms of the extended dispatcher `fl4PerformInvocationVF` (spec only): the TCB arm over `capDeleteVF`
(`ilp_installTcbCapVF`, `ilp_installTcbFrameCapVF`, `il_invokeTcbVF`), the CNode arm (`il_invokeCnodeVF`), the VM signal
(`il_sendSignalVF` / `iln_sendSignalVF`: a `runningVM` thread is live, so it joins `K`), the untyped arm with its
VCPU initialisation (`il_fl4InvokeUntypedV`) and SetEPTRoot (`il_invokeSetEptRootF`: IL needs no fact about `(t,5)`).
No named premise.
-/
import Fl4Proofs.P3.VmFinArmIlVm
import Fl4Proofs.P3.VmFinArmNq
import Fl4Proofs.P3.SpecInvNtfnQLP
open Classical

namespace Fl4Proofs.P3.VmFin
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.SInv Fl4Proofs.P3.SInvU

noncomputable section

set_option maxHeartbeats 4000000

variable {K : List ObjRef}

/-! ## `P3` across the VM-aware deletions -/

theorem p3_capDeleteVF {N : Irq → ObjRef} (slot : CslotPtr) : IKE (P3 N) (capDeleteVF (Z := Unit) slot) := by
  rw [← capDeleteG_vf]; exact p3_capDeleteG finFacts_VF (fun c b => io_VF N c b) slot

theorem p3_capRevokeVF {N : Irq → ObjRef} (slot : CslotPtr) : IKE (P3 N) (capRevokeVF (Z := Unit) slot) := by
  rw [← capRevokeG_vf, ← capDeleteG_vf]; exact un_capRevokeG finFacts_VF (fun c b => io_VF N c b) slot

theorem p3_installTcbCapVF {N : Irq → ObjRef} (target : ObjRef) (slot : CslotPtr) (n : Nat)
    (slotOpt : Option (Cap × CslotPtr)) (hn : n < 6) : IKE (P3 N) (installTcbCapVF (Z := Unit) target slot n slotOpt) := by
  cases slotOpt with
  | none => exact ike_returnOk _
  | some p =>
    obtain ⟨c, src⟩ := p
    simp only [installTcbCapVF]
    refine ike_bind (p3_capDeleteVF _) fun _ => ?_
    unfold NonDetE.unlessE
    split
    · exact ike_returnOk _
    · exact ike_liftE (p3_checkCapAt_ins c src target slot n hn)

macro_rules | `(tactic| un_leaf) => `(tactic| with_reducible exact p3_capDeleteVF _)

theorem p3_installTcbFrameCapVF {N : Irq → ObjRef} (target : ObjRef) (slot : CslotPtr)
    (buffer : Option (VSpaceRef × Option (Cap × CslotPtr))) :
    IKE (P3 N) (installTcbFrameCapVF (Z := Unit) target slot buffer) := by
  unfold installTcbFrameCapVF; un_auto

/-! ## `ILP` across `installTcbCapVF` / `installTcbFrameCapVF` and `invoke_tcb` -/

theorem ilp_installTcbCapVF (N : Irq → ObjRef) (target : ObjRef) (slot : CslotPtr) (n : Nat)
    (o : Option (Cap × CslotPtr)) (hn : n < 6) : IKE (ILP N []) (installTcbCapVF (Z := Unit) target slot n o) := by
  intro σ hσ y hy
  refine ⟨⟨?_, nq_installTcbCapVF (K := []) target slot n o σ hσ.1.2 y hy⟩,
    p3_installTcbCapVF target slot n o hn σ hσ.2 y hy⟩
  revert y hy
  refine (?_ : HKE (ILP N []) (IL []) (installTcbCapVF (Z := Unit) target slot n o)) σ hσ
  cases o with
  | none => exact fun σ h y hy => ike_returnOk _ σ h.1.1 y hy
  | some p =>
    obtain ⟨c, src⟩ := p
    simp only [installTcbCapVF]
    refine hke_bind (R := IL []) (fun σ h y hy => (ilu_capDeleteVF _ σ (ilp_ilu h) y hy).1.1)
      (fun _ => hk_of_ik ?_) (fun _ h => h)
    unfold NonDetE.unlessE
    split
    · exact ike_returnOk _
    · exact ike_liftE (il_checkCapAt _ _ _ (il_checkCapAt _ _ _ (il_capInsert _ _ _)))

theorem ilp_installTcbFrameCapVF (N : Irq → ObjRef) (target : ObjRef) (slot : CslotPtr)
    (buffer : Option (VSpaceRef × Option (Cap × CslotPtr))) :
    IKE (ILP N []) (installTcbFrameCapVF (Z := Unit) target slot buffer) := by
  intro σ hσ y hy
  refine ⟨⟨?_, nq_installTcbFrameCapVF (K := []) target slot buffer σ hσ.1.2 y hy⟩,
    p3_installTcbFrameCapVF target slot buffer σ hσ.2 y hy⟩
  revert y hy
  refine (?_ : HKE (ILP N []) (IL []) (installTcbFrameCapVF (Z := Unit) target slot buffer)) σ hσ
  cases buffer with
  | none => exact fun σ h y hy => ike_returnOk _ σ h.1.1 y hy
  | some p =>
    obtain ⟨ptr, frame⟩ := p
    simp only [installTcbFrameCapVF]
    exact hke_bind (R := IL []) (fun σ h y hy => (ilu_capDeleteVF _ σ (ilp_ilu h) y hy).1.1)
      (fun _ => hk_of_ik (by il_auto)) (fun _ h => h)

/-- **`invoke_tcb` at the extended dispatcher keeps `IL []`** (the native `il_invokeTcb`'s statement). -/
theorem il_invokeTcbVF (N : Irq → ObjRef) (ti : TcbInvocation) (σ : State Unit) (K : List ObjRef)
    (hσ : ILP N K σ) (hK : ∀ t ∈ tcbRT ti, t ∈ K) :
    ∀ y ∈ ((invokeTcbVF (Z := Unit) ti).run σ).1, IL [] y.2 := by
  have h0 : ILP N [] σ := ⟨⟨il_nil_of hσ.1.1, hσ.1.2⟩, hσ.2⟩
  cases ti
  case threadControlCaps target slot fh th cr vr buf =>
    intro y hy
    have key : IKE (ILP N []) (invokeTcbVF (Z := Unit) (.threadControlCaps target slot fh th cr vr buf)) := by
      simp only [invokeTcbVF]
      exact ike_bind (ilp_installTcbCapVF N _ _ 3 _ (by decide)) fun _ =>
        ike_bind (ilp_installTcbCapVF N _ _ 4 _ (by decide)) fun _ =>
        ike_bind (ilp_installTcbCapVF N _ _ 0 _ (by decide)) fun _ =>
        ike_bind (ilp_installTcbCapVF N _ _ 1 _ (by decide)) fun _ =>
        ike_bind (ilp_installTcbFrameCapVF N _ _ _) fun _ => ike_returnOk _
    exact (key σ h0 y hy).1.1
  case threadControlSched target slot fh mcp prio sc =>
    intro y hy
    have key : HKE (ILP N []) (IL []) (invokeTcbVF (Z := Unit) (.threadControlSched target slot fh mcp prio sc)) := by
      simp only [invokeTcbVF]
      exact hke_bind (R := IL []) (fun σ h y hy => (ilp_installTcbCapVF N _ _ 3 _ (by decide) σ h y hy).1.1)
        (fun _ => hk_of_ik (by il_auto)) (fun _ h => h)
    exact key σ h0 y hy
  all_goals exact il_invokeTcb N _ σ K hσ hK

/-! ## `invoke_cnode` -/

theorem il_invokeCnodeVF (N : Irq → ObjRef) (i : CnodeInvocation) (σ : State Unit) (hσ : ILP N [] σ)
    (hok : CnOKN (uV σ) i) : ∀ y ∈ ((invokeCnodeVF (Z := Unit) i).run σ).1, IL [] y.2 := by
  cases i
  case revokeCall s => exact fun y hy => (ilu_capRevokeVF s σ (ilp_ilu hσ) y hy).1.1
  case deleteCall s => exact fun y hy => (ilu_capDeleteVF s σ (ilp_ilu hσ) y hy).1.1
  all_goals exact il_invokeCnode N _ σ hσ hok

/-! ## The VM signal -/

theorem il_sendSignalVF (onCore remoteCur : ObjRef → Bool) (n : ObjRef) (bd : Badge) :
    HK (ILN K) (IL K) (sendSignalVF (Z := Unit) onCore remoteCur n bd) := by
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
      have h1 : IL (tcb :: K) σ := il_consR hσ.1 hk (by rw [hs]; trivial)
      obtain ⟨v, hv, hy⟩ := hy
      have h2 : IL K v.2 := il_tail (il_vmReportF (K := tcb :: K) tcb bd (List.mem_cons_self ..) σ h1 v hv)
      exact (show ILK K _ by il_auto) v.2 h2 y hy
    · rw [if_neg hg] at hy
      exact il_sendSignal n bd σ hσ y hy
  all_goals exact il_sendSignal n bd σ hσ y hy

theorem iln_sendSignalVF (onCore remoteCur : ObjRef → Bool) (n : ObjRef) (bd : Badge) :
    IK (ILN K) (sendSignalVF (Z := Unit) onCore remoteCur n bd) :=
  iln_of (il_sendSignalVF onCore remoteCur n bd) (nq_sendSignalVF (K := []) onCore remoteCur n bd)

/-! ## The untyped arm and SetEPTRoot -/

theorem il_setVcpuV (v : ObjRef) (s : VcpuState) : ILK K (setVcpu (Z := Unit) v s) := by
  unfold setVcpu; exact il_setArchV _ _ _
macro_rules | `(tactic| il_leaf) => `(tactic| with_reducible exact il_setVcpuV _ _)

/-- The extended dispatcher's untyped arm (the native `il_invokeUntyped`'s statement). -/
theorem il_fl4InvokeUntypedV (ui : UntypedInvocation) (σ : State Unit) (hσ : IL K σ) (hU : UtInv'' σ)
    (hok : UtGapOK (uV σ) ui) :
    ∀ y ∈ (ExceptT.run (fl4InvokeUntypedV (Z := Unit) ui) σ).1, IL K y.2 := by
  intro y hy
  unfold fl4InvokeUntypedV at hy
  rw [ExceptT.run_bind] at hy
  obtain ⟨z, hz, hy⟩ := hy
  have hbz := il_invokeUntyped (Kq := K) ui σ hσ hU hok z hz
  obtain ⟨r, s1⟩ := z
  cases r with
  | error e =>
    dsimp only at hy
    obtain rfl := Set.mem_singleton_iff.1 hy; exact hbz
  | ok u =>
    dsimp only at hy
    refine (?_ : ILKE K _) s1 hbz y hy
    cases ui <;> il_auto

/-- **SetEPTRoot keeps `IL []`**: the delete keeps `ILU` and the insert keeps every `IL`; no fact about `(t,5)`. -/
theorem il_invokeSetEptRootF (i : SetEptRootInvocation) : HKE ILU (IL []) (invokeSetEptRootF (Z := Unit) i) := by
  unfold invokeSetEptRootF
  exact hke_bind (R := IL []) (fun σ h y hy => (ilu_capDeleteVF _ σ h y hy).1.1)
    (fun _ => hk_of_ik (ike_liftE (il_capInsert _ _ _))) (fun _ h => h)

end

end Fl4Proofs.P3.VmFin
