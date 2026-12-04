/-
P3 (line mmuAD, gen 42b79, the Architect's ruling item 2, route (B)): **no thread becomes `runningVM` in the extended
dispatcher** (spec only): every outcome of Ext/VirtKernelF's `fl4PerformInvocationVF onCore remoteCur` is
P3/VmSignal's `RvmSub`-related to its start, so an invocation (preempted or not) leaves its current thread
`runningVM` only if it was at the entry (P3/VmPreempt's `VmEptPre.preemptPathVFk` asks `¬ RunningVM`).

* The frame family is SpecInvAllO1..O6 (generalised in place over the excluded state, gen 42b79) at
  `N := ⟨.runningVM, E, _⟩`: `OIS N σ` says every `runningVM` TCB is one of `E` (the spec writes `runningVM` only in
  `vmEnterF`, which is no invocation).
* The VCPU / EPT leaves of the extended ops at any `N`: `oi_getVcpuV`, `oi_vcpuUpdateV`, `oi_vmReportF` (the report
  writes `Running`), `oi_vcpuDetachF`, `oi_guestUnmapV`, `oi_ioPortRevokeV`, **`oi_finaliseCapVF`** (P3/VmDelFinSpec's
  `relk_finaliseCapVF` at `OIS N σ → OIS N σ'`);
* the deletion loops over a finaliser (P3/DelSpec's `recDelFG`, P3/CnodeRevoke's `capRevokeFG`, by `ik_lfp`):
  `oi_recDelG`, `oi_capDeleteG`, `oi_capRevokeG`, at `finaliseCapVF`: `oi_capDeleteVF`, `oi_capRevokeVF`;
* the arms: `oi_invokeCnodeVF`, `oi_invokeTcbVF`, `oi_sendSignalVF`, `oi_fl4InvokeUntypedV`,
  `oi_performVcpuInvocationF`, `oi_performEptInvocation`, `oi_invokeSetEptRootF`, **`oi_fl4PerformInvocationVF`**
  (the `.base` arms the extended dispatcher does not override are SpecInvAllO6's `oi_fl4PerformInvocation`).
* **`perfRvmVF`**: `RvmSub σ1 y.2` for every outcome `y` from `σ1` (`E` := the `runningVM` TCBs of `σ1`);
  `RunningVM σ` (the current thread is `runningVM`); **`perfCtNVmVF`**: an outcome's current thread is not
  `runningVM` when the start's is not (with P3/VmPerfCur's `perfCurKeepVF`).

No named premise. New file (spec only).
-/
import Fl4Proofs.P3.SpecInvAllO6
import Fl4Proofs.P3.VmPerfCur
import Fl4Proofs.P3.VmSignal
open Classical

namespace Fl4Proofs.P3.SInvAll
open Fl4Spec Fl4Proofs.P3.SInv Fl4Proofs.P3.Vs

noncomputable section

set_option maxHeartbeats 1000000

variable {N : OIx}

open Lean in
/-- SpecInvAllO1's `oi_auto` (`oi_auto` / `oi_leaf` also name SpecInvFoG1's, imported here, so the leaves below give
the node kind). -/
macro "orv_auto" : tactic => pure ⟨(mkNode ``Fl4Proofs.P3.SInvAll.tacticOi_auto #[mkAtom "oi_auto"]).raw⟩

/-! ## The VCPU and EPT leaves -/

theorem oi_getVcpuV (v : ObjRef) : OIK N (getVcpu (Z := Unit) v) := ik_of_keepSt (keepSt_getVcpu v) _
macro_rules (kind := Fl4Proofs.P3.SInvAll.tacticOi_leaf) | `(tactic| oi_leaf) => `(tactic| with_reducible exact oi_getVcpuV _)

theorem oi_vcpuUpdateV (v : ObjRef) (g : VcpuState → VcpuState) : OIK N (vcpuUpdate (Z := Unit) v g) := by
  unfold vcpuUpdate setVcpu; orv_auto
macro_rules (kind := Fl4Proofs.P3.SInvAll.tacticOi_leaf) | `(tactic| oi_leaf) => `(tactic| with_reducible exact oi_vcpuUpdateV _ _)

/-- The report writes `Running` (and registers, message words, the VCPU). -/
theorem oi_vmReportF (t : ObjRef) (badge : Word) : OIK N (vmReportF (Z := Unit) t badge) := by
  unfold vmReportF getTcbVcpu vmFullReply vmFaultIpNext; orv_auto
macro_rules (kind := Fl4Proofs.P3.SInvAll.tacticOi_leaf) | `(tactic| oi_leaf) => `(tactic| with_reducible exact oi_vmReportF _ _)

theorem oi_vcpuDetachF (t : ObjRef) : OIK N (vcpuDetachF (Z := Unit) t) := by
  unfold vcpuDetachF getTcbVcpu; orv_auto
macro_rules (kind := Fl4Proofs.P3.SInvAll.tacticOi_leaf) | `(tactic| oi_leaf) => `(tactic| with_reducible exact oi_vcpuDetachF _)

theorem oi_guestUnmapV (asid : Asid) (gpa : Word) (ptr : ObjRef) (level : Nat) (table : Bool) :
    OIK N (guestUnmap (Z := Unit) asid gpa ptr level table) := by
  unfold guestUnmap
  refine ik_bind (ik_of_keepSt (keepSt_findGuestRoot _) _) fun r => ?_
  rcases r with _ | root
  · exact ik_pure _
  refine ik_bind (ik_of_keepSt (keepSt_guestLookupSlot _ _ _) _) fun t => ?_
  rcases t with _ | tbl
  · exact ik_pure _
  refine ik_bind (ik_of_keepSt (keepSt_getEpt _) _) fun e => ?_
  obtain ⟨_, es⟩ := e
  dsimp only
  apply ik_unless
  unfold storeGuestEntry
  exact ik_bind (ik_of_keepSt (keepSt_getEpt _) _) fun _ => tp_setObject _ _ fun _ ht => by cases ht
macro_rules (kind := Fl4Proofs.P3.SInvAll.tacticOi_leaf) | `(tactic| oi_leaf) => `(tactic| with_reducible exact oi_guestUnmapV _ _ _ _ _)

theorem oi_ioPortRevokeV (c : ArchCap) : OIK N (ioPortRevoke (Z := Unit) c) := by
  unfold ioPortRevoke; orv_auto
macro_rules (kind := Fl4Proofs.P3.SInvAll.tacticOi_leaf) | `(tactic| oi_leaf) => `(tactic| with_reducible exact oi_ioPortRevokeV _)

/-- An `OIK` step is `RelK`-related at `OIS N σ → OIS N σ'`. -/
theorem relk_of_oi {α : Type} {m : NonDet (State Unit) α} (h : OIK N m) :
    RelK (fun σ σ' => OIS N σ → OIS N σ') m := fun σ x hx hP => h σ hP x hx

/-- **`finaliseCapVF`** (P3/VmDelFinSpec's `relk_finaliseCapVF`). -/
theorem oi_finaliseCapVF (c : Cap) (b : Bool) : OIK N (finaliseCapVF (Z := Unit) c b) := fun σ hP x hx =>
  relk_finaliseCapVF (R := fun σ σ' => OIS N σ → OIS N σ') (fun _ h => h) (fun _ _ _ h1 h2 h => h2 (h1 h))
    (fun c b => relk_of_oi (oi_finaliseCap c b)) (fun t => relk_of_oi (oi_vcpuDetachF t))
    (fun v => relk_of_oi (oi_getVcpuV v)) (fun a g p l t => relk_of_oi (oi_guestUnmapV a g p l t))
    (fun c => relk_of_oi (oi_ioPortRevokeV c)) c b σ x hx hP
macro_rules (kind := Fl4Proofs.P3.SInvAll.tacticOi_leaf) | `(tactic| oi_leaf) => `(tactic| with_reducible exact oi_finaliseCapVF _ _)

/-! ## The deletion loops over a finaliser -/

/-- One step of `recDelFG Fn`, `Fn` and the recursive calls `OIK`. -/
theorem oi_recDelFG {Fn : FinFn} (hFn : ∀ c b, OIK N (Fn c b))
    {f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))}
    (hrec : ∀ k, OIK N (f k)) (k : RecDelCall) : OIKE N (recDelFG Fn f k) := by
  have hrec' : ∀ k, OIKE N (ε := Unit) (f k : NonDetE (State Unit) Unit (Bool × Cap)) := hrec
  cases k with
  | cTEDeleteCall sl e => unfold recDelFG withoutPreemption; orv_auto; all_goals exact hrec' _
  | finaliseSlotCall sl e =>
    unfold recDelFG withoutPreemption; orv_auto; all_goals first | apply hFn | apply hrec'
  | reduceZombieCall c sl e =>
    unfold recDelFG withoutPreemption
    split <;> orv_auto
    all_goals first | apply hFn | apply hrec'

theorem oi_recDelG {Fn : FinFn} (hFn : ∀ c b, OIK N (Fn c b)) (c : RecDelCall) : OIKE N (recDelG Fn c) := by
  unfold recDelG
  exact ik_lfp (fun f hf k => oi_recDelFG hFn hf k) c

theorem oi_capDeleteG {Fn : FinFn} (hFn : ∀ c b, OIK N (Fn c b)) (sl : CslotPtr) : OIKE N (capDeleteG Fn sl) := by
  unfold capDeleteG; exact ike_bind (oi_recDelG hFn _) fun _ => ike_returnOk _

/-- One step of `capRevokeFG Dl`, `Dl` and the recursive calls `OIK`. -/
theorem oi_capRevokeFG {Dl : CslotPtr → PMonad Unit Unit} (hDl : ∀ sl, OIKE N (Dl sl))
    {f : CslotPtr → NonDet (State Unit) (Except Unit Unit)} (hrec : ∀ k, OIK N (f k)) (sl : CslotPtr) :
    OIKE N (capRevokeFG Dl f sl) := by
  have hrec' : ∀ k, OIKE N (ε := Unit) (f k : NonDetE (State Unit) Unit Unit) := hrec
  unfold capRevokeFG withoutPreemption selectExt
  orv_auto
  all_goals first | apply hDl | apply hrec'

theorem oi_capRevokeG {Dl : CslotPtr → PMonad Unit Unit} (hDl : ∀ sl, OIKE N (Dl sl)) (sl : CslotPtr) :
    OIKE N (capRevokeG Dl sl) := by
  unfold capRevokeG
  exact ik_lfp (fun f hf k => oi_capRevokeFG hDl hf k) sl

theorem oi_capDeleteVF (sl : CslotPtr) : OIKE N (capDeleteVF (Z := Unit) sl) := oi_capDeleteG oi_finaliseCapVF sl
macro_rules (kind := Fl4Proofs.P3.SInvAll.tacticOi_leaf) | `(tactic| oi_leaf) => `(tactic| with_reducible exact oi_capDeleteVF _)

theorem oi_capRevokeVF (sl : CslotPtr) : OIKE N (capRevokeVF (Z := Unit) sl) := oi_capRevokeG oi_capDeleteVF sl
macro_rules (kind := Fl4Proofs.P3.SInvAll.tacticOi_leaf) | `(tactic| oi_leaf) => `(tactic| with_reducible exact oi_capRevokeVF _)

/-! ## The arms of the extended dispatcher -/

theorem oi_invokeCnodeVF (i : CnodeInvocation) : OIKE N (invokeCnodeVF (Z := Unit) i) := by
  cases i <;> first | exact oi_capRevokeVF _ | exact oi_capDeleteVF _ | exact oi_invokeCnode _

theorem oi_installTcbCapVF (t : ObjRef) (sl : CslotPtr) (n : Nat) (o : Option (Cap × CslotPtr)) :
    OIKE N (installTcbCapVF (Z := Unit) t sl n o) := by
  unfold installTcbCapVF; orv_auto
macro_rules (kind := Fl4Proofs.P3.SInvAll.tacticOi_leaf) | `(tactic| oi_leaf) => `(tactic| with_reducible exact oi_installTcbCapVF _ _ _ _)

theorem oi_installTcbFrameCapVF (t : ObjRef) (sl : CslotPtr) (b : Option (VSpaceRef × Option (Cap × CslotPtr))) :
    OIKE N (installTcbFrameCapVF (Z := Unit) t sl b) := by
  unfold installTcbFrameCapVF; orv_auto
macro_rules (kind := Fl4Proofs.P3.SInvAll.tacticOi_leaf) | `(tactic| oi_leaf) => `(tactic| with_reducible exact oi_installTcbFrameCapVF _ _ _)

theorem oi_invokeTcbVF (i : TcbInvocation) : OIKE N (invokeTcbVF (Z := Unit) i) := by
  cases i <;> unfold invokeTcbVF <;> orv_auto

theorem oi_sendSignalVF (onCore remoteCur : ObjRef → Bool) (n : ObjRef) (b : Badge) :
    OIK N (sendSignalVF (Z := Unit) onCore remoteCur n b) := by
  unfold sendSignalVF vmSignalCompletes getTcbVcpu vmFullReply; orv_auto

theorem oi_fl4InvokeUntypedV (ui : UntypedInvocation) : OIKE N (fl4InvokeUntypedV (Z := Unit) ui) := by
  unfold fl4InvokeUntypedV setVcpu; orv_auto

theorem oi_performVcpuInvocationF (i : VcpuInvocation) : OIK N (performVcpuInvocationF (Z := Unit) i) := by
  cases i <;> unfold performVcpuInvocationF <;> (try unfold associateVcpuTcbF) <;> (try unfold ioPortSetOwner) <;>
    orv_auto

theorem oi_performEptInvocation (i : EptInvocation) : OIK N (performEptInvocation (Z := Unit) i) := by
  cases i <;> unfold performEptInvocation <;> (try unfold storeGuestEntry) <;> orv_auto

theorem oi_invokeSetEptRootF (i : SetEptRootInvocation) : OIKE N (invokeSetEptRootF (Z := Unit) i) := by
  unfold invokeSetEptRootF; orv_auto

/-- **The extended dispatcher** at any `N` (module docstring). -/
theorem oi_fl4PerformInvocationVF (onCore remoteCur : ObjRef → Bool) (blk call don : Bool) (inv : Fl4InvocationV) :
    OIKE N (fl4PerformInvocationVF (Z := Unit) onCore remoteCur blk call don inv) := by
  cases inv with
  | base b =>
    cases b
    case invokeUntyped i => exact ike_bind (oi_fl4InvokeUntypedV i) fun _ => ike_returnOk _
    case invokeNotification n b =>
      exact ike_bind (ike_liftE (oi_sendSignalVF onCore remoteCur n b)) fun _ => ike_returnOk _
    case invokeTCB i => exact oi_invokeTcbVF i
    case invokeCNode i => exact ike_bind (oi_invokeCnodeVF i) fun _ => ike_returnOk _
    case invokeArchObject i =>
      cases i with
      | frameBatch b =>
        apply ike_liftE (ik_performFrameBatchWith ?_ (oi_flushAll _ _))
        intro w
        exact ik_fbEntryWith b w (fun _ => oi_fbEntry b w) (oi_lookupTargetSlot _ _ _) oi_getCap
          (fun _ _ _ _ _ _ _ => ik_fbDeferDelete _ _ _ _ _ _ _ _
            (fun _ => by unfold unmapPageUnflushed; orv_auto) (by orv_auto)) oi_capDeleteVF
      | _ => exact oi_fl4PerformInvocation _ _ _ _
    all_goals exact oi_fl4PerformInvocation _ _ _ _
  | vcpu i => exact ike_liftE (oi_performVcpuInvocationF i)
  | ept i => exact ike_liftE (ik_bind (oi_performEptInvocation i) fun _ => ik_pure _)
  | setEptRoot i => exact ike_bind (oi_invokeSetEptRootF i) fun _ => ike_returnOk _

end

end Fl4Proofs.P3.SInvAll

namespace Fl4Proofs.P3
open Fl4Spec

/-- (gen 42b79) **The current thread is `runningVM`.** -/
def RunningVM (σ : State Unit) : Prop :=
  ∃ xt, σ.kheap σ.curThread = some (.tcb xt) ∧ xt.tcbState = .runningVM

/-- **No thread becomes `runningVM` in the extended dispatcher** (module docstring): every outcome of
`fl4PerformInvocationVF onCore remoteCur` is `RvmSub`-related to its start. -/
theorem perfRvmVF (onCore remoteCur : ObjRef → Bool) (blk call don : Bool) (inv : Fl4InvocationV)
    (σ1 : State Unit) (y : Except Unit (List Data) × State Unit)
    (hy : y ∈ ((fl4PerformInvocationVF (Z := Unit) onCore remoteCur blk call don inv).run σ1).1) :
    RvmSub σ1 y.2 :=
  SInvAll.oi_fl4PerformInvocationVF
    (N := ⟨.runningVM, fun o => ∃ x, σ1.kheap o = some (.tcb x) ∧ x.tcbState = .runningVM, Or.inr rfl⟩)
    onCore remoteCur blk call don inv σ1 (fun _ x hp hs => ⟨x, hp, hs⟩) y hy

/-- **The current thread of an outcome of the extended dispatcher is not `runningVM` when the start's is not**
(`perfCurKeepVF`, `perfRvmVF`); in particular at a preempted outcome (P3/VmPreempt's `VmEptPre.preemptPathVFk`). -/
theorem perfCtNVmVF (onCore remoteCur : ObjRef → Bool) (blk call don : Bool) (inv : Fl4InvocationV)
    (σ1 : State Unit) (y : Except Unit (List Data) × State Unit)
    (hy : y ∈ ((fl4PerformInvocationVF (Z := Unit) onCore remoteCur blk call don inv).run σ1).1)
    (h : ¬ RunningVM σ1) : ¬ RunningVM y.2 := by
  rintro ⟨xt, hk, hr⟩
  rw [perfCurKeepVF onCore remoteCur _ _ _ inv σ1 y hy] at hk
  obtain ⟨x, hx, hrx⟩ := perfRvmVF onCore remoteCur _ _ _ inv σ1 y hy _ xt hk hr
  exact h ⟨x, hx, hrx⟩

end Fl4Proofs.P3
