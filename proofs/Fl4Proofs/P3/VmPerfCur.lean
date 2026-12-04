/-
P3 (line mmuAD, gen 42b68, option (b) step b4, the ruling's item 2): **the extended dispatcher keeps the current
thread** (`perfCurKeepVF`, spec only): every outcome of Ext/VirtKernelF's `fl4PerformInvocationVF onCore remoteCur`
has its start state's `curThread` — HandleTopG's `handle_invocation_refinesMXPG`'s `hPK` at the extended dispatcher
(SpecPerfCur's `perfCurKeep` is the native one).

Each VF arm keeps VsDom's `schedF` (`DK` / `DKE`, the domain schedule and `curThread`), one lemma per spec function by
`dk_auto` (the spec writes `curThread` only in `switchToThread` / `switchToIdleThread`, reached from `schedule` alone):
* the VCPU leaves: `dk_getVcpuV`, `dk_vcpuDetachF` (P3/VmDelFinSpec's `dk_vmReportF`, `dk_vcpuUpdateV`),
  `dk_guestUnmapV` / `dk_ioPortRevokeV` (P3/VmDelFinSpec's `fk_guestUnmap` / `fk_ioPortRevoke` at `dk_setObject`),
  **`dk_finaliseCapVF`** (`relk_finaliseCapVF`);
* the deletion loops over a spec finaliser / deletion (P3/DelSpec's `recDelFG`, P3/CnodeRevoke's `capRevokeFG`):
  **`dk_recDelG`**, `dk_capDeleteG`, **`dk_capRevokeG`** (P3/DomRecDel's `dk_recDel` / `dk_capRevoke` pattern: a
  pre-fixed point of the loop's equation, `lfp_le_prefixed`), at `finaliseCapVF` / `capDeleteVF`: `dk_capDeleteVF`,
  `dk_capRevokeVF` (P3/DelVF's `capDeleteG_vf` / `capRevokeG_vf`, `rfl`);
* the arms: `dke_invokeCnodeVF`, `dke_invokeTcbVF` (`installTcbCapVF`, `installTcbFrameCapVF`), `dk_sendSignalVF`,
  `dke_fl4InvokeUntypedV`, `dk_performVcpuInvocationF`, `dk_performEptInvocation`, `dke_invokeSetEptRootF`;
* **`perfCurKeepVF`**: every `fl4PerformInvocationVF` outcome keeps `curThread` (the `.base` arms the extended
  dispatcher does not override are `perfCurKeep`'s).

No named premise. No existing statement changed. New file (spec only).
-/
import Fl4Proofs.P3.SpecPerfCur
import Fl4Proofs.P3.VmDelFinSpec
import Fl4Proofs.P3.DelVF
import Fl4Proofs.P3.SpecInvFbK
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3.Vs
open Fl4Spec Classical

noncomputable section

/-! ## The VCPU leaves and `finaliseCapVF` -/

theorem dk_getVcpuV (v : ObjRef) : DK (getVcpu (Z := Unit) v) := fk_of_keepSt (keepSt_getVcpu v)
macro_rules | `(tactic| dk_leaf) => `(tactic| with_reducible exact dk_getVcpuV _)
macro_rules | `(tactic| dk_leaf) => `(tactic| with_reducible exact dk_vcpuUpdateV _ _)
macro_rules | `(tactic| dk_leaf) => `(tactic| with_reducible exact dk_vmReportF _ _)

theorem dk_vcpuDetachF (t : ObjRef) : DK (vcpuDetachF (Z := Unit) t) := by
  unfold vcpuDetachF getTcbVcpu; dk_auto
macro_rules | `(tactic| dk_leaf) => `(tactic| with_reducible exact dk_vcpuDetachF _)

theorem dk_guestUnmapV (asid : Asid) (gpa : Word) (ptr : ObjRef) (level : Nat) (table : Bool) :
    DK (guestUnmap (Z := Unit) asid gpa ptr level table) :=
  fk_guestUnmap (fun p _ => dk_setObject p _) asid gpa ptr level table
macro_rules | `(tactic| dk_leaf) => `(tactic| with_reducible exact dk_guestUnmapV _ _ _ _ _)

theorem dk_ioPortRevokeV (c : ArchCap) : DK (ioPortRevoke (Z := Unit) c) :=
  fk_ioPortRevoke (fun p _ => dk_setObject p _) c
macro_rules | `(tactic| dk_leaf) => `(tactic| with_reducible exact dk_ioPortRevokeV _)

theorem dk_getEptV (p : ObjRef) : DK (getEpt (Z := Unit) p) := fk_of_keepSt (keepSt_getEpt p)
macro_rules | `(tactic| dk_leaf) => `(tactic| with_reducible exact dk_getEptV _)

/-- **`finaliseCapVF` keeps the domain schedule and the current thread** (`relk_finaliseCapVF`). -/
theorem dk_finaliseCapVF (c : Cap) (b : Bool) : DK (finaliseCapVF (Z := Unit) c b) :=
  relk_finaliseCapVF (R := fun σ σ' => schedF σ' = schedF σ) (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1)
    dk_finaliseCap dk_vcpuDetachF dk_getVcpuV dk_guestUnmapV (fun c => dk_ioPortRevokeV c) c b

/-! ## The deletion loops over a finaliser -/

/-- One step of `recDelFG Fn` keeps the schedule, `Fn` and the recursive calls keeping it. -/
theorem dk_recDelFG {Fn : FinFn} (hFn : ∀ c b, DK (Fn c b))
    {f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))}
    (hrec : ∀ k, DK (f k)) (k : RecDelCall) : DKE (recDelFG Fn f k) := by
  have hrec' : ∀ k, DKE (ε := Unit) (f k : NonDetE (State Unit) Unit (Bool × Cap)) := hrec
  cases k with
  | cTEDeleteCall sl e => unfold recDelFG withoutPreemption; dk_auto; all_goals exact hrec' _
  | finaliseSlotCall sl e =>
    unfold recDelFG withoutPreemption; dk_auto; all_goals first | apply hFn | apply hrec'
  | reduceZombieCall c sl e =>
    unfold recDelFG withoutPreemption
    split <;> dk_auto
    all_goals first | apply hFn | apply hrec'

/-- **`recDelG Fn` keeps the domain schedule** when `Fn` does. -/
theorem dk_recDelG {Fn : FinFn} (hFn : ∀ c b, DK (Fn c b)) (c : RecDelCall) : DKE (recDelG Fn c) := by
  intro σ x hx
  let f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap)) := fun _ t =>
    ({y | schedF y.2 = schedF t}, True)
  have hf : ∀ k t, RDFG Fn f k t ≤ f k t := fun k t =>
    ⟨fun y hy => dk_recDelFG hFn (f := f) (fun _ _ _ hz => hz) k t y hy, fun _ => trivial⟩
  exact (lfp_le_prefixed (RDFG Fn) f hf c σ).1 hx

theorem dk_capDeleteG {Fn : FinFn} (hFn : ∀ c b, DK (Fn c b)) (sl : CslotPtr) : DKE (capDeleteG Fn sl) := by
  unfold capDeleteG; exact dke_bind (dk_recDelG hFn _) fun _ => dke_returnOk _

/-- One step of `capRevokeFG Dl` keeps the schedule, `Dl` and the recursive calls keeping it. -/
theorem dk_capRevokeFG {Dl : CslotPtr → PMonad Unit Unit} (hDl : ∀ sl, DKE (Dl sl))
    {f : CslotPtr → NonDet (State Unit) (Except Unit Unit)} (hrec : ∀ k, DK (f k)) (sl : CslotPtr) :
    DKE (capRevokeFG Dl f sl) := by
  have hrec' : ∀ k, DKE (ε := Unit) (f k : NonDetE (State Unit) Unit Unit) := hrec
  unfold capRevokeFG withoutPreemption selectExt
  dk_auto
  all_goals first | apply hDl | apply hrec'

/-- **`capRevokeG Dl` keeps the domain schedule** when `Dl` does. -/
theorem dk_capRevokeG {Dl : CslotPtr → PMonad Unit Unit} (hDl : ∀ sl, DKE (Dl sl)) (sl : CslotPtr) :
    DKE (capRevokeG Dl sl) := by
  intro σ x hx
  let f : CslotPtr → NonDet (State Unit) (Except Unit Unit) := fun _ t => ({y | schedF y.2 = schedF t}, True)
  have hf : ∀ k t, (fun r c => capRevokeFG Dl r c) f k t ≤ f k t := fun k t =>
    ⟨fun y hy => dk_capRevokeFG hDl (f := f) (fun _ _ _ hz => hz) k t y hy, fun _ => trivial⟩
  exact (lfp_le_prefixed _ f hf sl σ).1 hx

theorem dk_capDeleteVF (sl : CslotPtr) : DKE (capDeleteVF (Z := Unit) sl) := dk_capDeleteG dk_finaliseCapVF sl
macro_rules | `(tactic| dk_leaf) => `(tactic| with_reducible exact dk_capDeleteVF _)

theorem dk_capRevokeVF (sl : CslotPtr) : DKE (capRevokeVF (Z := Unit) sl) := dk_capRevokeG dk_capDeleteVF sl
macro_rules | `(tactic| dk_leaf) => `(tactic| with_reducible exact dk_capRevokeVF _)

/-! ## The arms of the extended dispatcher -/

theorem dke_invokeCnodeVF (i : CnodeInvocation) : DKE (invokeCnodeVF (Z := Unit) i) := by
  cases i <;> first | exact dk_capRevokeVF _ | exact dk_capDeleteVF _ | exact dke_invokeCnode _

theorem dke_installTcbCapVF (t : ObjRef) (sl : CslotPtr) (n : Nat) (o : Option (Cap × CslotPtr)) :
    DKE (installTcbCapVF (Z := Unit) t sl n o) := by
  unfold installTcbCapVF; dk_auto
macro_rules | `(tactic| dk_leaf) => `(tactic| with_reducible exact dke_installTcbCapVF _ _ _ _)

theorem dke_installTcbFrameCapVF (t : ObjRef) (sl : CslotPtr) (b : Option (VSpaceRef × Option (Cap × CslotPtr))) :
    DKE (installTcbFrameCapVF (Z := Unit) t sl b) := by
  unfold installTcbFrameCapVF; dk_auto
macro_rules | `(tactic| dk_leaf) => `(tactic| with_reducible exact dke_installTcbFrameCapVF _ _ _)

theorem dke_invokeTcbVF (i : TcbInvocation) : DKE (invokeTcbVF (Z := Unit) i) := by
  cases i <;> unfold invokeTcbVF <;> dk_auto

theorem dk_sendSignalVF (onCore remoteCur : ObjRef → Bool) (n : ObjRef) (b : Badge) :
    DK (sendSignalVF (Z := Unit) onCore remoteCur n b) := by
  unfold sendSignalVF vmSignalCompletes getTcbVcpu vmFullReply; dk_auto
macro_rules | `(tactic| dk_leaf) => `(tactic| with_reducible exact dk_sendSignalVF _ _ _ _)

theorem dke_fl4InvokeUntypedV (ui : UntypedInvocation) : DKE (fl4InvokeUntypedV (Z := Unit) ui) := by
  unfold fl4InvokeUntypedV setVcpu; dk_auto

theorem dk_performVcpuInvocationF (i : VcpuInvocation) : DK (performVcpuInvocationF (Z := Unit) i) := by
  cases i <;> unfold performVcpuInvocationF <;> (try unfold associateVcpuTcbF) <;> (try unfold ioPortSetOwner) <;>
    dk_auto

theorem dk_performEptInvocation (i : EptInvocation) : DK (performEptInvocation (Z := Unit) i) := by
  cases i <;> unfold performEptInvocation <;> (try unfold storeGuestEntry) <;> dk_auto

theorem dke_invokeSetEptRootF (i : SetEptRootInvocation) : DKE (invokeSetEptRootF (Z := Unit) i) := by
  unfold invokeSetEptRootF; dk_auto

/-- `DKE` keeps the current thread (`FKE` form). -/
theorem DKE.ctK {ε α : Type} {m : NonDetE (State Unit) ε α} (h : DKE m) :
    FKE (fun σ : State Unit => σ.curThread) m :=
  fun σ x hx => congrArg (fun p => p.2.2) (h σ x hx)

end

end Fl4Proofs.P3.Vs

namespace Fl4Proofs.P3
open Fl4Spec Fl4Proofs.P3.Vs

/-- **The extended dispatcher keeps the current thread** (module docstring): `PerfCurKeep` for
`fl4PerformInvocationVF onCore remoteCur`. -/
theorem perfCurKeepVF (onCore remoteCur : ObjRef → Bool) (blk call don : Bool) (inv : Fl4InvocationV)
    (σ1 : State Unit) (y : Except Unit (List Data) × State Unit)
    (hy : y ∈ ((fl4PerformInvocationVF (Z := Unit) onCore remoteCur blk call don inv).run σ1).1) :
    y.2.curThread = σ1.curThread := by
  have h : FKE (fun σ : State Unit => σ.curThread)
      (fl4PerformInvocationVF (Z := Unit) onCore remoteCur blk call don inv) := by
    cases inv with
    | base b =>
      cases b
      case invokeUntyped i =>
        exact DKE.ctK (dke_bind (dke_fl4InvokeUntypedV i) fun _ => dke_returnOk _)
      case invokeNotification n b =>
        exact DKE.ctK (dke_bind (dke_withoutPreemption' (dk_sendSignalVF onCore remoteCur n b)) fun _ =>
          dke_returnOk _)
      case invokeTCB i => exact DKE.ctK (dke_invokeTcbVF i)
      case invokeCNode i => exact DKE.ctK (dke_bind (dke_invokeCnodeVF i) fun _ => dke_returnOk _)
      case invokeArchObject i =>
        cases i with
        | frameBatch b =>
          apply DKE.ctK (dke_liftE ?_)
          intro s y hy
          have entry (w : Data × Data × Data) : SInv.IKE (fun t => schedF t = schedF s)
              (fbEntryWith (Z := Unit) capDeleteVF b w) :=
            SInv.ik_fbEntryWith b w
              (fun _ t ht x hx => (dk_fbEntry b w t x hx).trans ht)
              (fun t ht x hx => (dk_lookupTargetSlot' _ _ _ t x hx).trans ht)
              (fun sl t ht x hx => (dk_getCap sl t x hx).trans ht)
              (fun sl dev p R mt sz m => SInv.ik_fbDeferDelete b sl dev p R mt sz m
                (fun va t ht x hx => (dk_unmapPageUnflushed sz b.vspace va p t x hx).trans ht)
                (fun t ht x hx => (dk_setCap _ sl t x hx).trans ht))
              (fun sl t ht x hx => (dk_capDeleteVF sl t x hx).trans ht)
          exact SInv.ik_performFrameBatchWith entry
            (fun t ht x hx => (dk_flushAll b.vspace b.asid t x hx).trans ht) s rfl y hy
        | _ => exact fun σ x hx => perfCurKeep blk call don _ σ x hx
      all_goals exact fun σ x hx => perfCurKeep blk call don _ σ x hx
    | vcpu i => exact DKE.ctK (dke_liftE (dk_performVcpuInvocationF i))
    | ept i => exact DKE.ctK (dke_liftE (dk_bind (dk_performEptInvocation i) fun _ => dk_pure _))
    | setEptRoot i => exact DKE.ctK (dke_bind (dke_invokeSetEptRootF i) fun _ => dke_returnOk _)
  exact h σ1 y hy

end Fl4Proofs.P3
