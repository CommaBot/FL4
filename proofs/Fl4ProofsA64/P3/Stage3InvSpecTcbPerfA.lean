/-
P3 (aarch64, A64-P4 `tcbcfg`, CP5): **`InvSpecA` of a TCB invocation for either outcome of its perform**.

`TcbPerfA done σ' R`: the perform's result set `R` (of `fl4InvokeTcb i` run from the restarted state) contains the end state
`σ'` of the invocation, `ok` with `done = true`, or `error` with `done = false` and `PreExitA σ'` (a preempted
perform). `InvSpecA.ofTcbNilD` is `InvSpecA.ofTcbNil` for both. New module; no premise.
-/
import Fl4ProofsA64.P3.Stage3InvSpecTcbA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- The perform's outcome for `done` (module docstring). -/
def TcbPerfA (done : Bool) (σ' : State Unit) (R : Set (Except Unit (List Data) × State Unit)) : Prop :=
  (done = true ∧ (.ok [], σ') ∈ R) ∨ (done = false ∧ (.error (), σ') ∈ R ∧ PreExitA σ')

/-- `InvSpecA.ofTcbNil` for both outcomes (module docstring). -/
theorem InvSpecA.ofTcbNilD {blk call don done : Bool} {label : Data} {args : List Data} {cptr : CapRef} {sl : CslotPtr}
    {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {σ σ1 σ' : State Unit}
    {i : TcbInvocation}
    (hdec : (.ok (Fl4Invocation.invokeTCB i), σ) ∈
      ((fl4DecodeInvocation (Z := Unit) call false label args cptr sl c excaps buffer).run σ).1)
    (hset : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hrun : fl4PerformInvocation (Z := Unit) blk call don (.invokeTCB i) = fl4InvokeTcb i)
    (hperf : TcbPerfA done σ' ((fl4InvokeTcb (Z := Unit) i).run σ1).1) :
    InvSpecA call blk don done label args cptr sl c excaps buffer σ σ' := by
  rcases hperf with ⟨rfl, h⟩ | ⟨rfl, h, pre⟩
  · exact InvSpecA.ofTcbNil hdec hset hrun h
  · refine ⟨_, σ1, hdec, hset, ?_, fun _ => pre⟩
    unfold PerfSpecA
    rw [if_neg Bool.false_ne_true, hrun]
    exact h

end

end Fl4ProofsA64.P3
