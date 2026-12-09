/-
P3x (aarch64, W10-S5 V2, stage S1): **`NE` (= `NoExtObjects ∧ NoExtCaps`) is kept by the ported and FL4 IPC, fault,
timeout, budget, scheduler, VCPU-switch and interrupt operations** (`PI NeR` instances, V1's calculus plus the frame
bridge of `ExtPresBrA`).

* State-dependent leaves: `epv_curBind` / `epv_tcbBind` (under `NE` the current VCPU and a TCB's VCPU are `none`),
  `epv_when_false`, `epv_getThreadState_pv` (`runningVM` is excluded), `vcpuFlush`, `vcpuSwitch none`,
  `archSwitchToThread`, `vgicMaintenance`, `vppiEvent`, `fl4VcpuCheck`, `fl4Awaken` (timer fires keep `NE`).
* Value tracking: `epv_deriveCap`, `epv_lookupCapAndSlot`, `epv_lookupExtraCaps` (the caps a message carries are not
  extension caps), `epv_resolve` (address resolution is read-only); `epv_tcl` / `epv_transferCaps` (cap transfer).
* The one hypothesis is the class `CapInsertOk` (S2): inserting a non-extension cap with `capInsert` keeps `NE`. Every
  instance that reaches `transferCaps` carries `[CapInsertOk]`; the kernel-step top (S4) discharges it from S2's
  `cteInsert` lemma, so it is no premise of the final theorem.

No sorry; axioms propext / Classical.choice / Quot.sound. No [J], [P] or [W] premise. New module.
-/
import Fl4ProofsA64.P3.ExtPresBrA
import Fl4ProofsA64.P3.ExtPresTopA
open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec
noncomputable section

/-! ## Leaves -/

instance epv_doMachineOp {α : Type} (mop : NonDet MachineState α) : PI NeR (doMachineOp (Z := Unit) mop) :=
  ⟨by unfold doMachineOp; pi⟩


/-- A read of the current VCPU, then a continuation: under `NE` the current VCPU is `none`, so only `k none` runs. -/
theorem epv_curBind' {β : Type} (k : Option (ObjRef × Bool) → SMonad Unit β) (h : PresR NeR (k none)) :
    PresR NeR (NonDet.gets (fun s : State Unit => s.archState.armCurrentVcpu) >>= k) :=
  fun σ x hx hN => by
    obtain ⟨y, hy, hx⟩ := hx
    have e : y = (σ.archState.armCurrentVcpu, σ) := hy
    subst e
    rw [hN.2] at hx
    exact h σ x hx hN

instance (priority := high) epv_curBind {β : Type} (k : Option (ObjRef × Bool) → SMonad Unit β) [h : PI NeR (k none)] :
    PI NeR (NonDet.gets (fun s : State Unit => s.archState.armCurrentVcpu) >>= k) := ⟨epv_curBind' k h.pres⟩

theorem epv_when_false {P : Prop} {d : Decidable P} (h : ¬P) (m : SMonad Unit Unit) :
    PresR NeR (@NonDet.when (State Unit) P d m) := by
  unfold NonDet.when; rw [if_neg h]; exact PresR.pure _

instance epv_modCurNone : PI NeR (NonDet.modify fun s : State Unit =>
    { s with archState := { s.archState with armCurrentVcpu := none } }) :=
  ⟨PresR.modify _ (fun s h => ⟨fun p ko e => h.1 p ko e, rfl⟩)⟩

instance epv_vcpuSave_none : PI NeR (vcpuSave (Z := Unit) none) := ⟨by unfold vcpuSave; exact PresR.fail⟩
instance epv_vcpuInvalidateActive : PI NeR (vcpuInvalidateActive (Z := Unit)) := ⟨by unfold vcpuInvalidateActive; pi⟩
instance epv_vcpuFlush : PI NeR (vcpuFlush (Z := Unit)) :=
  ⟨by unfold vcpuFlush; exact epv_curBind' _ (epv_when_false (fun h => h rfl) _)⟩
instance epv_headInsufficientLoop (p : ObjRef) : PI NeR (headInsufficientLoop (Z := Unit) p) :=
  ⟨by unfold headInsufficientLoop; pi⟩
/-- A TCB read, then a continuation: under `NE` the TCB has no VCPU. -/
theorem epv_tcbBind {β : Type} (t : ObjRef) (k : Tcb → SMonad Unit β)
    (h : ∀ tcb, tcb.tcbArch.tcbVcpu = none → PresR NeR (k tcb)) :
    PresR NeR (NonDet.getsThe (getTcb (Z := Unit) t) >>= k) := by
  intro σ x hx hN
  obtain ⟨y, hy, hx⟩ := hx
  have hy' : y ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy'; exact absurd hy' (Set.notMem_empty _)
  | some tcb =>
    rw [hg] at hy'
    have e1 : y = (tcb, σ) := hy'
    subst e1
    exact h tcb ((hN.1 t _ (getTcb_kheapA hg)).2.2.2 tcb rfl).1 σ x hx hN

instance epv_vcpuSwitch_none : PI NeR (vcpuSwitch (Z := Unit) none) :=
  ⟨by unfold vcpuSwitch; exact epv_curBind' _ (PresR.pure ())⟩

instance epv_archSwitchToThread (t : ObjRef) : PI NeR (archSwitchToThread (Z := Unit) t) :=
  ⟨by unfold archSwitchToThread; exact epv_tcbBind t _ (fun tcb hv => by rw [hv]; pi)⟩

instance epv_handleOverrun (p : ObjRef) (u : Ticks) : PI NeR (handleOverrun (Z := Unit) p u) :=
  ⟨by unfold handleOverrun; pi⟩

instance epv_getIrqState (irq : Irq) : PI NeR (getIrqState (Z := Unit) irq) := ⟨PresR.gets _⟩

/-! ## Scheduler, interrupts -/

instance (cap : Cap) : PI NeR (isFinalCap (Z := Unit) cap) := ⟨by unfold isFinalCap; pi⟩
instance (slot : CslotPtr) (cleanupInfo : Cap) : PI NeR (emptySlot (Z := Unit) slot cleanupInfo) := ⟨emptySlot_ne slot cleanupInfo⟩
set_option maxHeartbeats 1000000 in
instance (candidate : ObjRef) (ct : ObjRef) (ctSchdble : Bool) : PI NeR (scheduleSwitchThreadBranch (Z := Unit) candidate ct ctSchdble) := ⟨by unfold scheduleSwitchThreadBranch; pi⟩
instance : PI NeR (nextDomain (Z := Unit)) := ⟨by unfold nextDomain; pi⟩
instance : PI NeR (scheduleChooseNewThread (Z := Unit)) := ⟨by unfold scheduleChooseNewThread; pi⟩
instance : PI NeR (schedule (Z := Unit)) := ⟨by unfold schedule; pi⟩
instance : PI NeR (vgicMaintenance (Z := Unit)) := ⟨by unfold vgicMaintenance; pi⟩
instance (irq : Irq) : PI NeR (vppiEvent (Z := Unit) irq) := ⟨by unfold vppiEvent; pi⟩
instance (irq : Irq) : PI NeR (handleReservedIrq (Z := Unit) irq) := ⟨by unfold handleReservedIrq; pi⟩
instance (irq : Irq) : PI NeR (handleInterrupt (Z := Unit) irq) := ⟨by unfold handleInterrupt; pi⟩
instance (inKernel : Bool) : PI NeR (maybeHandleInterrupt (Z := Unit) inKernel) := ⟨by unfold maybeHandleInterrupt; pie⟩
instance : PI NeR (preemptionPoint (Z := Unit)) := ⟨by unfold preemptionPoint; pie⟩

/-! ## Value tracking: the caps a message carries are not extension caps -/

theorem epv_he_toE {ε α : Type} {Q : α → Prop} {m : NonDetE (State Unit) ε α} (h : HE Q m) : PresE NeR m :=
  fun σ x hx hN => (h σ hN x hx).1

theorem epv_bindPureE {R : State Unit → State Unit → Prop} [PreO R] {ε α β : Type} {a : α}
    {f : α → NonDetE (State Unit) ε β} (h : PresE R (f a)) :
    PresE R (Pure.pure a >>= f) :=
  PresR.bind_pure (Except.ok a) (ExceptT.bindCont f) h

theorem epv_HE_handleE {ε ε' α : Type} {Q : α → Prop} {m : NonDetE (State Unit) ε α}
    {h : ε → NonDetE (State Unit) ε' α} (hm : HE Q m) (hh : ∀ e, HE Q (h e)) : HE Q (NonDetE.handleE m h) := by
  intro σ hN x hx
  obtain ⟨⟨r, s⟩, hy, hx⟩ := hx
  obtain ⟨hN1, hv⟩ := hm σ hN _ hy
  cases r with
  | ok a =>
    have e : x = (Except.ok a, s) := hx
    subst e
    exact ⟨hN1, fun b hb => by cases hb; exact hv a rfl⟩
  | error e => exact hh e s hN1 x hx

theorem epv_PresV_catch {ε α : Type} {Q : α → Prop} {m : NonDetE (State Unit) ε α} {h : ε → SMonad Unit α}
    (hm : HE Q m) (hh : ∀ e, PresV Q (h e)) : PresV Q (NonDetE.catch m h) := by
  intro σ hN x hx
  obtain ⟨⟨r, s⟩, hy, hx⟩ := hx
  obtain ⟨hN1, hv⟩ := hm σ hN _ hy
  cases r with
  | ok a =>
    have e : x = (a, s) := hx
    subst e
    exact ⟨hN1, hv a rfl⟩
  | error e => exact hh e s hN1 x hx

theorem epv_HE_mapME {ε α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → NonDetE (State Unit) ε β}
    (hf : ∀ a, P a → HE Q (f a)) : ∀ l : List α, (∀ a ∈ l, P a) → HE (fun bs => ∀ b ∈ bs, Q b) (NonDetE.mapME f l)
  | [], _ => by
    unfold NonDetE.mapME
    exact HE.pure (fun b hb => by cases hb)
  | a :: l, hl => by
    unfold NonDetE.mapME
    refine HE.bind (hf a (hl a (List.mem_cons_self ..))) (fun b hb => ?_)
    refine HE.bind (epv_HE_mapME hf l (fun c hc => hl c (List.mem_cons_of_mem _ hc))) (fun bs hbs => ?_)
    exact HE.pure (fun c hc => by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hb
      · exact hbs c hc)

/-! ## Lookups are read-only -/

theorem epv_PresE_handleE {R : State Unit → State Unit → Prop} [PreO R] {ε ε' α : Type}
    {m : NonDetE (State Unit) ε α} {h : ε → NonDetE (State Unit) ε' α}
    (hm : PresE R m) (hh : ∀ e, PresE R (h e)) : PresE R (NonDetE.handleE m h) := by
  show PresR R (NonDet.bind (ExceptT.run m) fun r => match r with
    | .ok a => NonDet.pure (.ok a)
    | .error e => ExceptT.run (h e))
  refine PresR.bind hm ?_
  intro r
  cases r with
  | ok a => exact PresR.pure _
  | error e => exact hh e

/-- `pie` with the `handleE` wrappers (`unifyFailure`, `lookupErrorOnFailure`, `capFaultOnFailure`). -/
macro "epie" : tactic => `(tactic|
  repeat' (first
    | exact PIE.pres
    | exact PI.pres
    | refine epv_PresE_handleE ?_ (fun _ => ?_)
    | refine PresE.bind ?_ (fun _ => ?_)
    | refine PresE.lift ?_
    | refine PresE.ite' ?_ ?_
    | refine PresE.catch' ?_ (fun _ => ?_)
    | exact PresE.throw _
    | exact PresE.throwOpt _ _
    | exact PresE.pure _
    | (simp only [NonDetE.unlessE, NonDetE.whenE, NonDetE.returnOk]; done)
    | simp only [NonDetE.unlessE, NonDetE.whenE]
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | exact PresR.modify _ (fun _ => NeR.of_eq rfl rfl)
    | dsimp only
    | split))

theorem epv_resolve : ∀ (n : Nat) (p : Cap × CapRef), p.2.length = n →
    PresE NeR (resolveAddressBits' (Z := Unit) p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp
    rw [resolveAddressBits']
    split
    · rename_i oref radixBits guard
      split
      · exact PresE.lift PresR.fail
      · rename_i h0
        refine PresE.bind (by pie) (fun _ => ?_)
        refine PresE.bind (by pie) (fun _ => ?_)
        refine epv_bindPureE ?_
        dsimp only
        split
        · exact PresE.pure _
        · rename_i hr
          refine PresE.bind (PresE.lift (by pi)) (fun nextCap => ?_)
          split
          · refine ih _ ?_ _ rfl
            have := List.length_pos_of_ne_nil hr
            simp only [List.length_drop] at this ⊢
            omega
          · exact PresE.pure _
    · exact PresE.throw _

instance epv_resolveAddressBits (p : Cap × CapRef) : PIE NeR (resolveAddressBits (Z := Unit) p) :=
  ⟨epv_resolve _ p rfl⟩
instance epv_lookupSlotForThread (t : ObjRef) (c : CapRef) : PIE NeR (lookupSlotForThread (Z := Unit) t c) :=
  ⟨by unfold lookupSlotForThread; pie⟩
instance epv_lookupCap (t : ObjRef) (c : CapRef) : PIE NeR (lookupCap (Z := Unit) t c) :=
  ⟨by unfold lookupCap; pie⟩
instance epv_lookupSlotForCnodeOp (b : Bool) (r : Cap) (p : CapRef) (d : Nat) :
    PIE NeR (lookupSlotForCnodeOp (Z := Unit) b r p d) := ⟨by unfold lookupSlotForCnodeOp; epie⟩

instance epv_getReceiveSlots (t : ObjRef) (b : Option ObjRef) : PI NeR (getReceiveSlots (Z := Unit) t b) :=
  ⟨by cases b <;> unfold getReceiveSlots <;> epie⟩

/-! ## IPC capability transfer -/

/-- What the IPC cap transfer needs from the cap-slot stage (S2): inserting a non-extension cap keeps `NE`. -/
class CapInsertOk : Prop where
  ok : ∀ (c : Cap) (src dst : CslotPtr), ¬ IsExtCap c → PresR NeR (capInsert (Z := Unit) c src dst)

theorem epv_deriveCap (slot : CslotPtr) (cap : Cap) (hc : ¬ IsExtCap cap) :
    HE (fun c => ¬ IsExtCap c) (deriveCap (Z := Unit) slot cap) := by
  unfold deriveCap
  split
  · unfold archDeriveCap
    split
    all_goals first
      | exact HE.throw _
      | exact HE.pure (by first | exact hc | simp [IsExtCap])
      | (exfalso; exact hc trivial)
  · exact HE.bind (HE.of_pres (by unfold ensureNoChildren; epie)) (fun _ _ => HE.pure hc)
  · exact HE.pure (fun h => h)
  · exact HE.pure (fun h => h)
  · exact HE.pure hc

theorem epv_tcl [CapInsertOk] (ep : Option ObjRef) (rb : ObjRef) :
    ∀ (caps : List (Cap × CslotPtr)) (n : Nat) (slots : List CslotPtr) (mi : MessageInfo),
      (∀ c ∈ caps, ¬ IsExtCap c.1) → PresR NeR (transferCapsLoop (Z := Unit) ep rb n caps slots mi)
  | [], n, slots, mi, _ => by unfold transferCapsLoop; exact PresR.pure _
  | (cap, slot) :: more, n, slots, mi, hc => by
    have hcap : ¬ IsExtCap cap := hc (cap, slot) (List.mem_cons_self ..)
    have ih : ∀ n' s' m', PresR NeR (transferCapsLoop (Z := Unit) ep rb n' more s' m') :=
      fun n' s' m' => epv_tcl ep rb more n' s' m' (fun c h => hc c (List.mem_cons_of_mem _ h))
    unfold transferCapsLoop constOnFailure
    refine PresE.catch' ?_ (fun _ => PresR.pure _)
    refine epv_bindPureE ?_
    try dsimp only
    refine PresE.ite' ?_ (PresE.ite' ?_ ?_)
    · exact PresE.bind (PresE.lift (by pi)) (fun _ => PresE.lift (ih _ _ _))
    · refine epv_he_toE (Q := fun _ => True) (HE.bind (epv_deriveCap slot cap hcap) (fun c' hc' => ?_))
      refine HE.bind (HE.of_pres (by epie)) (fun _ _ => ?_)
      refine HE.bind (HE.lift (PresV.of_R (CapInsertOk.ok c' slot _ hc'))) (fun _ _ => ?_)
      exact HE.of_pres (PresE.lift (ih _ _ _))
    · exact PresE.pure _

theorem epv_transferCaps [CapInsertOk] (info : MessageInfo) (caps : List (Cap × CslotPtr)) (ep : Option ObjRef)
    (rcv : ObjRef) (rb : Option ObjRef) (hc : ∀ c ∈ caps, ¬ IsExtCap c.1) :
    PresR NeR (transferCaps (Z := Unit) info caps ep rcv rb) := by
  unfold transferCaps
  refine PresR.bind PI.pres (fun _ => ?_)
  refine PresR.bind_pure _ _ ?_
  cases rb with
  | none => exact PresR.pure _
  | some b => exact epv_tcl ep b caps 0 _ _ hc

/-! ## `lookup_extra_caps`: the caps it returns are not extension caps -/

instance epv_loadWordOffs (p : ObjRef) (n : Nat) : PI NeR (loadWordOffs (Z := Unit) p n) :=
  ⟨by unfold loadWordOffs; pi⟩

instance epv_getExtraCptrs (b : Option ObjRef) (mi : MessageInfo) : PI NeR (getExtraCptrs (Z := Unit) b mi) :=
  ⟨by
    cases b with
    | none => exact PresR.pure _
    | some buf => exact PresR.bind (PresR.mapM (fun _ => PI.pres) _) (fun _ => PresR.pure _)⟩

theorem epv_lookupCapAndSlot (t : ObjRef) (c : CapRef) :
    HE (fun r : Cap × CslotPtr => ¬ IsExtCap r.1) (lookupCapAndSlot (Z := Unit) t c) := by
  unfold lookupCapAndSlot
  refine HE.bind (HE.of_pres (by epie)) (fun r _ => ?_)
  obtain ⟨slot, cr⟩ := r
  exact HE.bind (HE.lift (getCap_noExt slot)) (fun cap hc => HE.pure hc)

theorem epv_lookupExtraCaps (t : ObjRef) (b : Option Data) (mi : MessageInfo) :
    HE (fun l : List (Cap × CslotPtr) => ∀ c ∈ l, ¬ IsExtCap c.1) (lookupExtraCaps (Z := Unit) t b mi) := by
  unfold lookupExtraCaps
  refine HE.bind (HE.of_pres (PresE.lift PI.pres)) (fun cptrs _ => ?_)
  exact epv_HE_mapME (P := fun _ => True)
    (fun cptr _ => epv_HE_handleE (epv_lookupCapAndSlot t cptr) (fun _ => HE.throw _)) cptrs (fun _ _ => trivial)

/-! ## Message transfer, fault delivery and the IPC operations -/

instance epv_getMessageInfo (t : ObjRef) : PI NeR (getMessageInfo (Z := Unit) t) := ⟨by unfold getMessageInfo; pi⟩
instance epv_getMrs (t : ObjRef) (b : Option ObjRef) (i : MessageInfo) : PI NeR (getMrs (Z := Unit) t b i) :=
  ⟨by unfold getMrs; pi⟩
instance epv_archGetSanitiseRegisterInfo (t : ObjRef) : PI NeR (archGetSanitiseRegisterInfo (Z := Unit) t) :=
  ⟨by unfold archGetSanitiseRegisterInfo; pi⟩
instance epv_handleArchFaultReply (f : ArchFault) (t : ObjRef) (x : Data) (y : List Data) :
    PI NeR (handleArchFaultReply (Z := Unit) f t x y) := ⟨by unfold handleArchFaultReply; pi⟩
instance epv_makeArchFaultMsg (f : ArchFault) (t : ObjRef) : PI NeR (makeArchFaultMsg (Z := Unit) f t) :=
  ⟨by cases f <;> unfold makeArchFaultMsg <;> pi⟩
instance epv_handleFaultReply (f : Fault) (t : ObjRef) (x : Data) (y : List Data) :
    PI NeR (handleFaultReply (Z := Unit) f t x y) := ⟨by cases f <;> unfold handleFaultReply <;> pi⟩

theorem epv_maybeM {α : Type} {f : α → SMonad Unit Unit} (h : ∀ a, PresR NeR (f a)) (o : Option α) :
    PresR NeR (NonDet.maybeM f o) := by
  cases o with
  | none => exact PresR.pure _
  | some a => exact h a

instance epv_copyMrs (s : ObjRef) (sb : Option ObjRef) (r : ObjRef) (rb : Option ObjRef) (n : LengthType) :
    PI NeR (copyMrs (Z := Unit) s sb r rb n) := ⟨by unfold copyMrs; pi⟩
instance epv_getReplyTcb (r : ObjRef) : PI NeR (getReplyTcb (Z := Unit) r) := ⟨by unfold getReplyTcb; pi⟩
instance epv_tcbFaultNone : TcbNeFn (fun tcb : Tcb => { tcb with tcbFault := none }) :=
  ⟨fun _ h => tcb_ok_keep h ⟨rfl, rfl, rfl⟩ rfl⟩

instance epv_notRvm_ite (b : Bool) : NotRvm (if b = true then ThreadState.restart else ThreadState.inactive) :=
  ⟨by split <;> intro h <;> cases h⟩

instance epv_makeFaultMsg (f : Fault) (t : ObjRef) : PI NeR (makeFaultMsg (Z := Unit) f t) :=
  ⟨by cases f <;> unfold makeFaultMsg <;> pi⟩

instance epv_doFaultTransfer (badge : Data) (s r : ObjRef) (buf : Option ObjRef) :
    PI NeR (doFaultTransfer (Z := Unit) badge s r buf) := ⟨by unfold doFaultTransfer; pi⟩

instance epv_doNormalTransfer [CapInsertOk] (sender : ObjRef) (sbuf endpoint : Option ObjRef) (badge : Data)
    (grant : Bool) (receiver : ObjRef) (rbuf : Option ObjRef) :
    PI NeR (doNormalTransfer (Z := Unit) sender sbuf endpoint badge grant receiver rbuf) := ⟨by
  unfold doNormalTransfer
  refine PresV.toR (Q := fun _ => True) ?_
  refine PresV.bindP PI.pres (fun mi => ?_)
  dsimp only
  split
  · refine PresV.bind (P := fun l : List (Cap × CslotPtr) => ∀ c ∈ l, ¬ IsExtCap c.1)
      (epv_PresV_catch (epv_lookupExtraCaps _ _ _) (fun _ => PresV.pure _ (fun c hc => by cases hc)))
      (fun caps hcaps => ?_)
    refine PresV.bindP PI.pres (fun _ => ?_)
    refine PresV.bindP (epv_transferCaps _ _ _ _ _ hcaps) (fun _ => ?_)
    refine PresV.bindP PI.pres (fun _ => ?_)
    exact PresV.of_R PI.pres
  · refine PresV.bind (P := fun l : List (Cap × CslotPtr) => ∀ c ∈ l, ¬ IsExtCap c.1)
      (PresV.pure _ (fun c hc => by cases hc)) (fun caps hcaps => ?_)
    refine PresV.bindP PI.pres (fun _ => ?_)
    refine PresV.bindP (epv_transferCaps _ _ _ _ _ hcaps) (fun _ => ?_)
    refine PresV.bindP PI.pres (fun _ => ?_)
    exact PresV.of_R PI.pres⟩

instance epv_doIpcTransfer [CapInsertOk] (sender : ObjRef) (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (receiver : ObjRef) : PI NeR (doIpcTransfer (Z := Unit) sender ep badge grant receiver) :=
  ⟨by unfold doIpcTransfer; pi⟩

instance [CapInsertOk] (block : Bool) (call : Bool) (badge : Badge) (canGrant : Bool) (canGrantReply : Bool) (canDonate : Bool) (thread : ObjRef) (epptr : ObjRef) : PI NeR (sendIpc (Z := Unit) block call badge canGrant canGrantReply canDonate thread epptr) := ⟨by unfold sendIpc; pi⟩
instance [CapInsertOk] (tptr : ObjRef) (handlerCap : Cap) (fault : Fault) (canDonate : Bool) : PI NeR (sendFaultIpc (Z := Unit) tptr handlerCap fault canDonate) := ⟨by unfold sendFaultIpc; pi⟩
instance [CapInsertOk] (tptr : ObjRef) (ex : Fault) : PI NeR (handleTimeout (Z := Unit) tptr ex) := ⟨by unfold handleTimeout; pi⟩
instance [CapInsertOk] (thread : ObjRef) (ex : Fault) : PI NeR (handleFault (Z := Unit) thread ex) := ⟨by unfold handleFault; pi⟩
instance [CapInsertOk] (canTimeout : Bool) : PI NeR (endTimeslice (Z := Unit) canTimeout) := ⟨by unfold endTimeslice; pi⟩
instance [CapInsertOk] (consumed : Ticks) (canTimeout : Bool) : PI NeR (chargeBudget (Z := Unit) consumed canTimeout) := ⟨by unfold chargeBudget; pi⟩
instance [CapInsertOk] : PI NeR (checkBudget (Z := Unit)) := ⟨by unfold checkBudget; pi⟩
instance [CapInsertOk] : PI NeR (checkBudgetRestart (Z := Unit)) := ⟨by unfold checkBudgetRestart; pi⟩
instance [CapInsertOk] (sender : ObjRef) (reply : ObjRef) (grant : Bool) : PI NeR (doReplyTransfer (Z := Unit) sender reply grant) :=
  ⟨by
    unfold doReplyTransfer
    refine PresR.bind PI.pres (fun recvOpt => ?_)
    exact epv_maybeM (fun receiver => by pi) recvOpt⟩
instance [CapInsertOk] (thread : ObjRef) (cap : Cap) (isBlocking : Bool) (replyCap : Cap) : PI NeR (receiveIpc (Z := Unit) thread cap isBlocking replyCap) := ⟨by unfold receiveIpc; pi⟩
instance [CapInsertOk] : PI NeR (handleYield (Z := Unit)) := ⟨by unfold handleYield; pi⟩

/-! ## FL4's own variants -/

theorem epv_fl4TimerFire {σ σ' : State Unit} (h : fl4TimerFire σ σ') (hN : NE σ) : NE σ' := by
  obtain ⟨σ1, h1, rfl⟩ := h
  have hN1 : NE σ1 := by
    rcases h1 with rfl | ⟨t, tc, n, b, -, -, hs⟩
    · exact hN
    · exact (PI.pres : PresR NeR (sendSignal (Z := Unit) n b)) σ ((), σ1) (by rw [hs]; exact Set.mem_singleton _) hN
  exact (NeR.of_eq (σ := σ1) rfl rfl) hN1

theorem epv_fl4TimerFires {σ σ' : State Unit} (h : fl4TimerFires σ σ') (hN : NE σ) : NE σ' := by
  induction h with
  | refl => exact hN
  | tail _ hs ih => exact epv_fl4TimerFire hs ih

instance epv_fl4Awaken : PI NeR (fl4Awaken (Z := Unit)) := ⟨fun σ x hx hN => epv_fl4TimerFires hx hN⟩

theorem epv_getThreadState_pv (t : ObjRef) : PresV (fun st => st ≠ .ext .runningVM) (getThreadState (Z := Unit) t) := by
  intro σ hN x hx
  unfold getThreadState threadGet at hx
  obtain ⟨y, hy, hx⟩ := hx
  have hy' : y ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy'; exact absurd hy' (Set.notMem_empty _)
  | some tcb =>
    rw [hg] at hy'
    have e1 : y = (tcb, σ) := hy'
    subst e1
    have e : x = (tcb.tcbState, σ) := hx
    subst e
    exact ⟨hN, ((hN.1 t _ (getTcb_kheapA hg)).2.2.2 tcb rfl).2.2⟩

instance epv_fl4VcpuCheck (t : ObjRef) : PI NeR (fl4VcpuCheck (Z := Unit) t) := ⟨by
  unfold fl4VcpuCheck
  refine PresV.toR (Q := fun _ => True) (PresV.bind (P := fun st => st ≠ .ext .runningVM)
    (epv_getThreadState_pv t) (fun st hst => ?_))
  exact PresV.of_R (epv_when_false hst _)⟩

instance epv_fl4MakeFaultMsg (f : Fault) (t : ObjRef) : PI NeR (fl4MakeFaultMsg (Z := Unit) f t) :=
  ⟨by cases f <;> unfold fl4MakeFaultMsg <;> pi⟩
instance epv_fl4DoFaultTransfer (badge : Data) (s r : ObjRef) (buf : Option ObjRef) :
    PI NeR (fl4DoFaultTransfer (Z := Unit) badge s r buf) := ⟨by unfold fl4DoFaultTransfer; pi⟩
instance epv_fl4DoIpcTransfer [CapInsertOk] (sender : ObjRef) (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (receiver : ObjRef) : PI NeR (fl4DoIpcTransfer (Z := Unit) sender ep badge grant receiver) :=
  ⟨by unfold fl4DoIpcTransfer; pi⟩
instance epv_fl4SendIpc [CapInsertOk] (block call : Bool) (badge : Badge) (cg cgr cd : Bool) (thread epptr : ObjRef) :
    PI NeR (fl4SendIpc (Z := Unit) block call badge cg cgr cd thread epptr) := ⟨by unfold fl4SendIpc; pi⟩
instance epv_fl4SendFaultIpc [CapInsertOk] (tptr : ObjRef) (hc : Cap) (f : Fault) (cd : Bool) :
    PI NeR (fl4SendFaultIpc (Z := Unit) tptr hc f cd) := ⟨by unfold fl4SendFaultIpc; pi⟩
instance epv_fl4HandleTimeout [CapInsertOk] (tptr : ObjRef) (ex : Fault) :
    PI NeR (fl4HandleTimeout (Z := Unit) tptr ex) := ⟨by unfold fl4HandleTimeout; pi⟩
instance epv_fl4HandleFaultReply (f : Fault) (t : ObjRef) (x : Data) (y : List Data) :
    PI NeR (fl4HandleFaultReply (Z := Unit) f t x y) := ⟨by cases f <;> unfold fl4HandleFaultReply <;> pi⟩
instance epv_fl4DoReplyTransfer [CapInsertOk] (sender reply : ObjRef) (grant : Bool) :
    PI NeR (fl4DoReplyTransfer (Z := Unit) sender reply grant) :=
  ⟨by
    unfold fl4DoReplyTransfer
    refine PresR.bind PI.pres (fun recvOpt => ?_)
    exact epv_maybeM (fun receiver => by pi) recvOpt⟩
instance epv_fl4ReplyFromKernelError (b : Bool) (t : ObjRef) (x : Data × List Data) :
    PI NeR (fl4ReplyFromKernelError (Z := Unit) b t x) := ⟨by unfold fl4ReplyFromKernelError; pi⟩
instance epv_fl4EndTimeslice [CapInsertOk] (b : Bool) : PI NeR (fl4EndTimeslice (Z := Unit) b) :=
  ⟨by unfold fl4EndTimeslice; pi⟩
instance epv_fl4ChargeHead [CapInsertOk] (c : ObjRef) (u : Ticks) : PI NeR (fl4ChargeHead (Z := Unit) c u) :=
  ⟨by unfold fl4ChargeHead; pi⟩
instance epv_fl4ChargeBudget [CapInsertOk] (u : Ticks) (b : Bool) : PI NeR (fl4ChargeBudget (Z := Unit) u b) :=
  ⟨by unfold fl4ChargeBudget; pi⟩
instance epv_fl4UpdateTimestamp : PI NeR (fl4UpdateTimestamp (Z := Unit)) := ⟨by unfold fl4UpdateTimestamp; pi⟩
instance epv_fl4CheckBudget [CapInsertOk] : PI NeR (fl4CheckBudget (Z := Unit)) := ⟨by unfold fl4CheckBudget; pi⟩
instance epv_fl4CheckBudgetRestart [CapInsertOk] : PI NeR (fl4CheckBudgetRestart (Z := Unit)) :=
  ⟨by unfold fl4CheckBudgetRestart; pi⟩
instance epv_fl4BudgetOk [CapInsertOk] : PI NeR (fl4BudgetOk (Z := Unit)) := ⟨by unfold fl4BudgetOk; pi⟩
instance epv_fl4HandleYield [CapInsertOk] : PI NeR (fl4HandleYield (Z := Unit)) := ⟨by unfold fl4HandleYield; pi⟩
instance epv_fl4SelectAction (limit : Nat) : PI NeR (fl4SelectAction (Z := Unit) limit) :=
  ⟨by unfold fl4SelectAction; pi⟩
instance epv_fl4SelectThread (limit : Nat) : PI NeR (fl4SelectThread (Z := Unit) limit) :=
  ⟨by unfold fl4SelectThread; pi⟩
instance epv_fl4Schedule (limit : Nat) (timer : State Unit → Fl4TimerView) :
    PI NeR (fl4Schedule (Z := Unit) limit timer) := ⟨by unfold fl4Schedule; pi⟩
instance epv_fl4ActivateThread : PI NeR (fl4ActivateThread (Z := Unit)) := ⟨by unfold fl4ActivateThread; pi⟩
instance epv_fl4FinishAfterSchedule : PI NeR (fl4FinishAfterSchedule (Z := Unit)) :=
  ⟨by unfold fl4FinishAfterSchedule; pi⟩
instance epv_fl4ArchMaskIrqSignal (irq : Irq) : PI NeR (fl4ArchMaskIrqSignal (Z := Unit) irq) :=
  ⟨by unfold fl4ArchMaskIrqSignal; pi⟩
instance epv_fl4HandleInterrupt (irq : Irq) : PI NeR (fl4HandleInterrupt (Z := Unit) irq) :=
  ⟨by unfold fl4HandleInterrupt; pi⟩
instance epv_fl4MaybeHandleInterrupt (b : Bool) : PI NeR (fl4MaybeHandleInterrupt (Z := Unit) b) :=
  ⟨by unfold fl4MaybeHandleInterrupt; pi⟩

end

end Fl4ProofsA64.P3.Sched
