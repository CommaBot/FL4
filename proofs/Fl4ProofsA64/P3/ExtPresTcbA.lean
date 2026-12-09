/-
P3x (aarch64, a64p8 W4-p3x V2 S2): **`NE` across the TCB, SchedContext and SchedControl invocations**.

`fl4InvokeTcb` (every arm: suspend, resume, the register transfers, `ThreadControl` caps and scheduling parameters,
notification binding, TLS base, flags), `invokeSchedContext` and `invokeSchedControlConfigureFlags` keep `NE` when the
caps they install are not extension caps.

Named premises: **[S]** `ept_TcbOk i` (the caps a `ThreadControl` installs, from the decode, are not extension caps).
No [J] / [P] / [W]. New module.
-/
import Fl4ProofsA64.P3.ExtPresCapA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section
open Classical

/-! ## Leaves -/

instance (p : Priority) : TcbNeFn (fun tcb : Tcb => { tcb with tcbMcpriority := p }) :=
  ⟨fun _ h => tcb_ok_keep h ⟨rfl, rfl, rfl⟩ rfl⟩
instance (p : Priority) : TcbNeFn (fun tcb : Tcb => { tcb with tcbPriority := p }) :=
  ⟨fun _ h => tcb_ok_keep h ⟨rfl, rfl, rfl⟩ rfl⟩
instance (f : TcbFlags) : TcbNeFn (fun tcb : Tcb => { tcb with tcbFlags := f }) :=
  ⟨fun _ h => tcb_ok_keep h ⟨rfl, rfl, rfl⟩ rfl⟩
instance (e t : ObjRef) : PI NeR (reorderEp (Z := Unit) e t) := ⟨by unfold reorderEp; pi⟩
instance (e t : ObjRef) : PI NeR (reorderNtfn (Z := Unit) e t) := ⟨by unfold reorderNtfn; pi⟩
instance (t : ObjRef) (p : Priority) : PI NeR (threadSetPriority (Z := Unit) t p) :=
  ⟨by unfold threadSetPriority; pi⟩
instance (p : VSpaceRef) : TcbNeFn (fun t : Tcb => { t with tcbIpcBuffer := p }) :=
  ⟨fun _ h => tcb_ok_keep h ⟨rfl, rfl, rfl⟩ rfl⟩
instance (t : ObjRef) : PI NeR (suspend (Z := Unit) t) := ⟨suspend_ne t⟩
instance (t : ObjRef) : PI NeR (testPossibleSwitchTo (Z := Unit) t) := ⟨by unfold testPossibleSwitchTo; pi⟩
instance (sc : ObjRef) : PI NeR (fl4SchedContextResume (Z := Unit) sc) :=
  ⟨by unfold fl4SchedContextResume; pi⟩

theorem epc_getRunVcpu_none (t : ObjRef) {σ : State Unit} (hN : NE σ) :
    ∀ x ∈ (getRunVcpu (Z := Unit) t σ).1, x = (none, σ) := by
  intro x hx
  unfold getRunVcpu threadGet at hx
  obtain ⟨y, hy, hx⟩ := hx
  have hy' : y ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy'; exact absurd hy' (Set.notMem_empty _)
  | some tcb =>
    rw [hg] at hy'
    have e1 : y = (tcb, σ) := hy'
    subst e1
    have e2 := Set.mem_singleton_iff.1 hx
    rw [e2]
    have := ((hN.1 t _ (getTcb_kheapA hg)).2.2.2 tcb rfl).2.1
    simp only [this]

theorem epc_fl4CancelRun (t : ObjRef) : PresR NeR (fl4CancelRun (Z := Unit) t) := by
  intro σ r hr hN
  unfold fl4CancelRun at hr
  obtain ⟨y, hy, hr⟩ := hr
  have e := epc_getRunVcpu_none t hN y hy
  subst e
  have hr' : r = ((), σ) := hr
  rw [hr']; exact hN

instance (t : ObjRef) : PI NeR (fl4CancelRun (Z := Unit) t) := ⟨epc_fl4CancelRun t⟩

instance (t : ObjRef) : PI NeR (fl4TcbRestart (Z := Unit) t) := ⟨by unfold fl4TcbRestart; pi⟩
instance (sc t : ObjRef) : PI NeR (fl4TcbBindSc (Z := Unit) sc t) := ⟨by unfold fl4TcbBindSc; pi⟩
instance (t : ObjRef) : PI NeR (restart (Z := Unit) t) := ⟨by unfold restart; pi⟩
instance (t n : ObjRef) : PI NeR (bindNotification (Z := Unit) t n) := ⟨by unfold bindNotification; pi⟩
instance (t : ObjRef) (p : Word8) : PI NeR (setMcpriority (Z := Unit) t p) := ⟨by unfold setMcpriority; pi⟩
instance (t : ObjRef) (p : Word8) : PI NeR (setPriority (Z := Unit) t p) := ⟨by unfold setPriority; pi⟩
instance (t : ObjRef) : PI NeR (archGetSanitiseRegisterInfo (Z := Unit) t) :=
  ⟨by unfold archGetSanitiseRegisterInfo; pi⟩
instance (a b : ObjRef) : PI NeR (archPostModifyRegisters (Z := Unit) a b) :=
  ⟨by unfold archPostModifyRegisters; pi⟩
instance (t : ObjRef) (f : TcbFlags) : PI NeR (archPostSetFlags (Z := Unit) t f) :=
  ⟨by unfold archPostSetFlags; pi⟩
instance (t : ObjRef) (f : TcbFlags) : PI NeR (Fl4SpecA64.setFlags (Z := Unit) t f) :=
  ⟨by unfold Fl4SpecA64.setFlags; pi⟩
instance (sc t : ObjRef) : PI NeR (schedContextBindTcb (Z := Unit) sc t) :=
  ⟨by unfold schedContextBindTcb; pi⟩
instance (sc n : ObjRef) : PI NeR (schedContextBindNtfn (Z := Unit) sc n) :=
  ⟨by unfold schedContextBindNtfn; pi⟩
instance (sc : ObjRef) : PI NeR (schedContextYieldTo (Z := Unit) sc) := ⟨by unfold schedContextYieldTo; pi⟩
instance (sc : ObjRef) : PI NeR (returnConsumed (Z := Unit) sc) := ⟨by unfold returnConsumed; pi⟩

/-! ## `fl4InvokeTcb` -/

/-- The cap-slot pair of a `ThreadControl` carries no extension cap. -/
def ept_OptCapOk (o : Option (Cap × CslotPtr)) : Prop := ∀ x, o = some x → ¬ IsExtCap x.1

/-- **[S]** the caps a `ThreadControl` installs are not extension caps. -/
def ept_TcbOk : TcbInvocation → Prop
  | .threadControlCaps _ _ f t c v b =>
      ept_OptCapOk f ∧ ept_OptCapOk t ∧ ept_OptCapOk c ∧ ept_OptCapOk v ∧ ∀ p fr, b = some (p, fr) → ept_OptCapOk fr
  | .threadControlSched _ _ f _ _ _ => ept_OptCapOk f
  | _ => True

theorem ept_maybeM {α : Type} {f : α → SMonad Unit Unit} (hf : ∀ a, PresR NeR (f a)) (o : Option α) :
    PresR NeR (NonDet.maybeM f o) := by
  cases o with
  | none => exact PresR.pure _
  | some a => exact hf a

theorem ept_checked (c : Cap) [NotExtC c] (src slot : CslotPtr) (target : ObjRef) (idx : CnodeIndex) :
    PresR NeR (getCap (Z := Unit) src >>= fun live => NonDet.when (fl4TcbSameObject c live)
      (getCap slot >>= fun live' => NonDet.when (fl4TcbSameObject (.threadCap target) live')
        (capInsert c src (target, idx)))) := by pi

theorem ept_install (target : ObjRef) (slot : CslotPtr) (n : Nat) (o : Option (Cap × CslotPtr))
    (h : ept_OptCapOk o) : PresE NeR (fl4InstallTcbCap (Z := Unit) target slot n o) := by
  cases o with
  | none => unfold fl4InstallTcbCap; exact PresE.pure _
  | some x =>
    obtain ⟨c, src⟩ := x
    haveI : NotExtC c := ⟨h _ rfl⟩
    unfold fl4InstallTcbCap
    refine PresE.bind (fl4CapDelete_he _).toPres (fun _ => ?_)
    refine PresE.ite' (PresE.pure _) (PresE.lift ?_)
    exact ept_checked c src slot target _

theorem ept_installFrame (target : ObjRef) (slot : CslotPtr)
    (b : Option (VSpaceRef × Option (Cap × CslotPtr)))
    (h : ∀ p fr, b = some (p, fr) → ept_OptCapOk fr) : PresE NeR (fl4InstallTcbFrameCap (Z := Unit) target slot b) := by
  cases b with
  | none => unfold fl4InstallTcbFrameCap; exact PresE.pure _
  | some x =>
    obtain ⟨p, fr⟩ := x
    have hf := h p fr rfl
    unfold fl4InstallTcbFrameCap
    refine PresE.bind (fl4CapDelete_he _).toPres (fun _ => ?_)
    refine PresE.bind (PresE.lift PI.pres) (fun _ => ?_)
    refine PresE.bind (PresE.lift ?_) (fun _ => ?_)
    · cases fr with
      | none => exact PresR.pure _
      | some y =>
        obtain ⟨c, src⟩ := y
        haveI : NotExtC c := ⟨hf _ rfl⟩
        exact ept_checked c src slot target _
    · pie

theorem ept_fl4InvokeTcb (i : TcbInvocation) (h : ept_TcbOk i) : PresE NeR (fl4InvokeTcb (Z := Unit) i) := by
  cases i with
  | threadControlCaps tg sl f tm c v b =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    unfold fl4InvokeTcb
    refine PresE.bind (ept_install _ _ 3 _ h1) (fun _ => ?_)
    refine PresE.bind (ept_install _ _ 4 _ h2) (fun _ => ?_)
    refine PresE.bind (ept_install _ _ 0 _ h3) (fun _ => ?_)
    refine PresE.bind (ept_install _ _ 1 _ h4) (fun _ => ?_)
    exact PresE.bind (ept_installFrame _ _ _ h5) (fun _ => PresE.pure _)
  | threadControlSched tg sl f mcp pr sc =>
    unfold fl4InvokeTcb
    refine PresE.bind (ept_install _ _ 3 _ h) (fun _ => ?_)
    refine PresE.bind (PresE.lift (ept_maybeM (fun x => ?_) mcp)) (fun _ => ?_)
    · obtain ⟨a, b⟩ := x; pi
    refine PresE.bind (PresE.lift (ept_maybeM (fun x => ?_) pr)) (fun _ => ?_)
    · obtain ⟨a, b⟩ := x; pi
    refine PresE.bind (PresE.lift (ept_maybeM (fun x => ?_) sc)) (fun _ => PresE.pure _)
    cases x <;> pi
  | suspend th => simp only [fl4InvokeTcb, invokeTcb]; pie
  | resume th => simp only [fl4InvokeTcb, invokeTcb]; pie
  | readRegisters a b c d => simp only [fl4InvokeTcb, invokeTcb]; pie
  | copyRegisters a b c d e f g => simp only [fl4InvokeTcb, invokeTcb]; pie
  | writeRegisters a b c d => simp only [fl4InvokeTcb, invokeTcb]; pie
  | notificationControl a b => cases b <;> (simp only [fl4InvokeTcb, invokeTcb]; pie)
  | setTLSBase a b => simp only [fl4InvokeTcb, invokeTcb]; pie
  | setFlags a b c => simp only [fl4InvokeTcb, invokeTcb]; pie

/-! ## SchedContext and SchedControl invocations -/

instance (p : ObjRef) : PI NeR (headInsufficientLoop (Z := Unit) p) := ⟨by unfold headInsufficientLoop; pi⟩
instance (sc : ObjRef) (u : Time) : PI NeR (handleOverrun (Z := Unit) sc u) := ⟨by unfold handleOverrun; pi⟩
instance (sc : ObjRef) (m : Nat) (b p : Ticks) : PI NeR (refillNew (Z := Unit) sc m b p) :=
  ⟨by unfold refillNew; pi⟩
instance (sc : ObjRef) (p b : Ticks) (m : Nat) : PI NeR (refillUpdate (Z := Unit) sc p b m) :=
  ⟨by unfold refillUpdate; pi⟩
instance : PI NeR (commitTime (Z := Unit)) := ⟨by unfold commitTime; pi⟩

theorem ept_invokeSchedContext (iv : SchedContextInvocation) : PresR NeR (invokeSchedContext (Z := Unit) iv) := by
  cases iv with
  | invokeSchedContextConsumed sc => simp only [invokeSchedContext]; pi
  | invokeSchedContextBind sc cap => cases cap <;> simp only [invokeSchedContext] <;> pi
  | invokeSchedContextUnbindObject sc cap => cases cap <;> simp only [invokeSchedContext] <;> pi
  | invokeSchedContextUnbind sc => simp only [invokeSchedContext]; pi
  | invokeSchedContextYieldTo sc => simp only [invokeSchedContext]; pi

theorem ept_invokeSchedControl (iv : SchedControlInvocation) :
    PresR NeR (invokeSchedControlConfigureFlags (Z := Unit) iv) := by
  cases iv with
  | invokeSchedControlConfigureFlags sc b p m badge flag =>
    simp only [invokeSchedControlConfigureFlags]; pi

end

end Fl4ProofsA64.P3.Sched
