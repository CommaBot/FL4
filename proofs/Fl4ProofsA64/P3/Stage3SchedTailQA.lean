/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b, merge of record edit #8c): **the schedule tail keeps the IPC queues**
(`QKeepA`, `P3/Stage3QKeepPresA`): `awaken`, `check_domain_time`, the thread selection and the SC switch with the
timer, for the record across `schedule` (`P3/Stage3KEntrySchedA`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3QKeepPresA
import Fl4ProofsA64.P3.Stage3SchedBindA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Classical Fl4ProofsA64.P3

noncomputable section

instance (eop : DetExtMonad Unit) : QInst (doExtendedOp (Z := Unit) eop) :=
  ⟨by
    unfold doExtendedOp
    exact PresR.bind PresR.get fun _ => PresR.bind (PresR.selectF _) fun _ => QPresA.modify_fix _ fun _ => rfl⟩

instance : QInst (fl4ChooseThread (Z := Unit)) := ⟨by unfold fl4ChooseThread; qpres⟩
instance (t : ObjRef) : QInst (fl4SwitchToThread (Z := Unit) t) := ⟨by unfold fl4SwitchToThread; qpres⟩
instance (limit : Nat) : QInst (fl4NextDomain (Z := Unit) limit) := ⟨by unfold fl4NextDomain; qpres⟩
instance (limit : Nat) : QInst (fl4ChooseNewThread (Z := Unit) limit) := ⟨by unfold fl4ChooseNewThread; qpres⟩
instance (limit : Nat) (c cu i : ObjRef) (d : Domain) (w : Bool) :
    QInst (fl4SelectCandidate (Z := Unit) limit c cu i d w) := ⟨by unfold fl4SelectCandidate; qpres⟩
instance (p : CslotPtr) : QInst (getCap (Z := Unit) p) := ⟨by unfold getCap; qpres⟩
instance (q : List ObjRef) : QInst (fl4ReleaseDeadline (Z := Unit) q) := ⟨by unfold fl4ReleaseDeadline; qpres⟩
instance (timer : State Unit → Fl4TimerView) : QInst (fl4SetNextInterrupt (Z := Unit) timer) :=
  ⟨by unfold fl4SetNextInterrupt; qpres⟩
instance : QInst (tcbReleaseDequeue (Z := Unit)) := ⟨by unfold tcbReleaseDequeue; qpres⟩
instance : QInst (awaken (Z := Unit)) := ⟨by unfold awaken; qpres⟩
instance : QInst (checkDomainTime (Z := Unit)) := ⟨by unfold checkDomainTime; qpres⟩
instance (limit : Nat) : QInst (fl4SelectThread (Z := Unit) limit) :=
  ⟨by unfold fl4SelectThread fl4SelectAction; qpres⟩
instance (p : Option ObjRef) : QInst (ifConstantBandwidthRefillUnblockCheck (Z := Unit) p) :=
  ⟨by unfold ifConstantBandwidthRefillUnblockCheck; qpres⟩
instance : QInst (fl4CommitTime (Z := Unit)) := ⟨by unfold fl4CommitTime; qpres⟩
instance : QInst (fl4SwitchSchedContext (Z := Unit)) := ⟨by unfold fl4SwitchSchedContext; qpres⟩
instance (timer : State Unit → Fl4TimerView) : QInst (fl4ScAndTimer (Z := Unit) timer) :=
  ⟨by unfold fl4ScAndTimer; qpres⟩

/-- **The schedule tail keeps the queues.** -/
theorem schedTail_qkA (limit : Nat) (timer : State Unit → Fl4TimerView) {σ1 τ : State Unit}
    (h : ((), τ) ∈ (SchedTail limit timer σ1).1) : QKeepA σ1 τ := by
  have P : PresR QKeepA (SchedTail limit timer) := by
    unfold SchedTail
    exact PresR.bind (inferInstance : QInst (awaken (Z := Unit))).pres fun _ =>
      PresR.bind (inferInstance : QInst (checkDomainTime (Z := Unit))).pres fun _ =>
        PresR.bind (inferInstance : QInst (fl4SelectThread (Z := Unit) limit)).pres fun _ =>
          (inferInstance : QInst (fl4ScAndTimer (Z := Unit) timer)).pres
  exact P σ1 _ h

end

end Fl4ProofsA64.P3.Sched
