/-
P3 (line mmuAD, Stage 3, `VMidF` producer, plan part (iv); spec only): **the mid state after the first phase of
ReplyRecv / NBSendRecv / NBSendWait at the extended handler** (`vmidF_of_handleInvocationVF`: P3JMidSpec's
`midSpecAt_of` for `fl4HandleInvocationVF`, without `CKI`).

Every `ok` outcome of `fl4HandleInvocationVF onCore remoteCur true false false true true cptr` from a dispatch state
`σ` is a `VMidF` state:
* `ni`, `nq`, `run`, `nsw`: `CQ` (P3/VmMidRunQ's `midRunQ_shellVF`) and the idle thread kept
  (`idk_fl4HandleInvocationVF`);
* `vfh`: `vfh_handleInvocationVF` (P3/VmMidVfh);
* `cho`: P3/VmMidB's `jMidChooseFactVF`.

The entry facts (`CQ`, `NQ`, `CurInv`, `Sched.Inv`, `VfC`, `UtInv''`, a non-idle current thread) are hypotheses: the
dispatch state's record of the Stage-3 start (step 3.4) supplies them.

Named premises: [W] `JMidPerfHypQ`, [W] `JMidPerfHypB`. New file.
-/
import Fl4Proofs.P3.VmMidB
import Fl4Proofs.P3.VmMidVfh
import Fl4Proofs.P3.VmRecvMid
open Classical

namespace Fl4Proofs.P3
open Fl4Spec Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched

noncomputable section

/-- **The `VMidF` producer** (module docstring). -/
theorem vmidF_of_handleInvocationVF (onCore remoteCur : ObjRef → Bool) (cptr : Fl4Spec.CapRef)
    (σ : Fl4Spec.State Unit) (hs : MidRun.CQ σ.curThread σ) (hq : MidRun.NQ σ.curThread σ)
    (hni : σ.curThread ≠ σ.idleThread) (hC : CurInv σ) (hI : Sched.Inv σ) (hV : SInv.VfC σ)
    (hU : SInvU.UtInv'' σ) (hW : MidRun.JMidPerfHypQ true cptr σ) (hWB : MidRun.JMidPerfHypB true cptr σ) :
    ∀ y ∈ ((Fl4Spec.fl4HandleInvocationVF (Z := Unit) onCore remoteCur true false false true true cptr).run σ).1,
      y.1 = .ok () → VMidF y.2 := by
  intro y hy _
  obtain ⟨⟨hcy, hrs⟩, hrq, hsw⟩ :=
    MidRun.midRunQ_shellVF onCore remoteCur true true cptr σ hs hq hW y hy
  have hid : y.2.idleThread = σ.idleThread :=
    SInvG.idk_fl4HandleInvocationVF (N := σ.idleThread) onCore remoteCur true false false true cptr σ rfl y hy
  have hv : SInv.VfC y.2 :=
    SInv.vfh_handleInvocationVF onCore remoteCur true false false true cptr σ hV hU y hy
  have hct : MidRun.CtOK y.2 :=
    MidRun.jMidChooseFactVF onCore remoteCur true true cptr σ hs hq hC hI hW hWB y hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcy, hid]; exact hni
  · rw [hcy]; exact hrq
  · intro x hx
    exact (SInv.vfhV_iff _).1 hv.1 _ x hx
  · intro x hx
    rw [hcy] at hx
    exact (hrs x hx).1
  · rw [hcy]; exact hsw
  · intro _
    rcases hct with h | ⟨x, hk, h0⟩
    · exact Or.inl h
    · right
      intro x' hx'
      rw [hk] at hx'
      cases hx'
      exact h0

end

end Fl4Proofs.P3
