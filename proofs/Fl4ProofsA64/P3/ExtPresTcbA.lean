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

/-! ## Leaves -/

instance (p : Priority) : TcbNeFn (fun tcb : Tcb => { tcb with tcbMcpriority := p }) :=
  ⟨fun _ h => tcb_ok_keep h ⟨rfl, rfl, rfl⟩ rfl⟩
instance (p : Priority) : TcbNeFn (fun tcb : Tcb => { tcb with tcbPriority := p }) :=
  ⟨fun _ h => tcb_ok_keep h ⟨rfl, rfl, rfl⟩ rfl⟩
instance (f : TcbFlags) : TcbNeFn (fun tcb : Tcb => { tcb with tcbFlags := f }) :=
  ⟨fun _ h => tcb_ok_keep h ⟨rfl, rfl, rfl⟩ rfl⟩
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

end

end Fl4ProofsA64.P3.Sched
