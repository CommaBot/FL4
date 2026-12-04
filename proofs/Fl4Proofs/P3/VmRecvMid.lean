/-
P3 (line mmuAD, Stage 3 step 3.2, matched-prefix `recvMid`, first part): **the receive at a mid state at
`VmEptState`**.

* `VMidF σ`: the spec facts of the mid state after the first phase of ReplyRecv / NBSendRecv / NBSendWait (native
  P3JMidCls `MidStF` without `cki`, plus at a pending reschedule `CurInv` or an SC-less current thread, native
  `MidRun.CtOK`). **[J]** until its producer over `fl4HandleInvocationVF` is written.
* `JAtZB.canBlockMidB` (P3/VmMidBlock has `curScAcB` and `canBlockInvB`): P1's `CanBlock` of the current thread at any `VMidF` state (resumed,
  pending switch, pending reschedule; native `JAtZ.canBlockMid`), at `JAtZB`.
* `VmEptState.handleRecvMidResumedV`: `handle_recv true cr` at a **resumed** mid state (native
  `handle_recvMidSt`): the endpoint sender leaves are fed by `recvSenderPrefixes`.

The pending switch / reschedule receive leaves are not here.

[P] `P0.ArchTotal`, `maxTicksToUs` (`hmax`), `ticks_to_us` (`htu`).
-/
import Fl4Proofs.P3.VmRecvLeaves
import Fl4Proofs.P3.XTopJointRecvMid
import Fl4Proofs.P3.XTopJointKEntry22M
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3

open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

/-- **[J] The spec facts of a mid state the receive reads** (module docstring). -/
structure VMidF (σ : Fl4Spec.State Unit) : Prop where
  ni : σ.curThread ≠ σ.idleThread
  nq : ∀ d p, σ.curThread ∉ σ.readyQueues d p
  vfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler
  run : CurRun σ
  nsw : σ.schedulerAction ≠ .switchThread σ.curThread
  cho : σ.schedulerAction = .chooseNewThread →
    CurInv σ ∨ ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = none

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {V X : Set U64} {XL : U64 → Nat}
variable {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
variable {s : S} {a : A} {σ : Fl4Spec.State Unit}

set_option maxHeartbeats 8000000 in
/-- **P1's `CanBlock` of the current thread at a mid state** (module docstring). -/
theorem JAtZB.canBlockMidB (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {ct : U64} (ht : ct ∈ Z.T)
    (hcur : σ.curThread = ct.bv) {x : Fl4Spec.Tcb} (hk : σ.kheap ct.bv = some (.tcb x)) (hF : VMidF σ) :
    P1.CanBlock st (P1.Heap.tcbs H) Ac s ct := by
  have hk' : σ.kheap σ.curThread = some (.tcb x) := by rw [hcur]; exact hk
  have hrn : Fl4Spec.runnable x.tcbState = true := hF.run x hk'
  have hnq' : ∀ d p, ct.bv ∉ σ.readyQueues d p := by rw [← hcur]; exact hF.nq
  have hsw : ∀ v, σ.schedulerAction = .switchThread v → v ≠ ct.bv := fun v hv e => by
    exact hF.nsw (by rw [hv, e, hcur])
  have hgen : σ.schedulerAction = .resumeCurThread ∨
      (σ.schedulerAction = .chooseNewThread ∧ x.tcbSchedContext = none) → ct.bv ∉ σ.releaseQueue →
      P1.CanBlock st (P1.Heap.tcbs H) Ac s ct := fun hsa hnr =>
    J.canBlockCurG ht hcur hk hrn hF.ni hnr hsa hF.nq
  have hinv : CurInv σ → P1.CanBlock st (P1.Heap.tcbs H) Ac s ct := fun hC =>
    J.canBlockInvB ht hcur hk hC hF.ni hrn hnq' hsw
  cases hsa : σ.schedulerAction with
  | resumeCurThread => exact hinv (J.curInv (by rw [hsa]; intro e; cases e))
  | switchThread u => exact hinv (J.curInv (by rw [hsa]; intro e; cases e))
  | chooseNewThread =>
    rcases hF.cho hsa with hC | h0
    · exact hinv hC
    · exact hgen (Or.inr ⟨hsa, h0 x hk'⟩) (by rw [← hcur]; exact J.inv.notRel_of_noSc hk' (h0 x hk'))

set_option maxHeartbeats 8000000 in
/-- **`handle_recv` at a resumed mid state** (module docstring; native `handle_recvMidSt`). -/
theorem VmEptState.handleRecvMidResumedV [VxE Z] (hAT : P0.ArchTotal arI)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ (a : A) v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hF : VMidF σ)
    (hres : σ.schedulerAction = .resumeCurThread) {ct : U64} (hct : sched.cur_thread st s = ok ct)
    (canReply : Bool) :
    syscall.handle_recv st arI s a true canReply ⦃ r =>
      ∃ z ∈ (Fl4Spec.handleRecv (Z := Unit) true canReply σ).1, VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ :=
  J.handleRecvReachedV hAT ⟨hF.ni, hres⟩ hct hF.nq hF.vfh true canReply
    (fun e b sd g gr rc rc' _ _ _ _ =>
      recvSenderPrefixes hAT hmax htu H Cs s a σ ct e b sd g gr true rc rc')

end

end Fl4Proofs.P3
