/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b, merge of record edit #8c): **the schedule tail keeps the IPC queues**
(`QKeepA`, `P3/Stage3QKeepPresA`): `awaken`, `check_domain_time`, the thread selection and the SC switch with the
timer, for the record across `schedule` (`P3/Stage3KEntrySchedA`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.ScDomKeepA
import Fl4ProofsA64.P3.Stage3SchedBindA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Classical Fl4ProofsA64.P3

noncomputable section

/-! ## The schedule tail advances the domain: the queue relation without the `dom` field -/

instance : PreO QKeepN := ⟨QKeepN.refl, QKeepN.trans⟩

class QInstN {α : Type} (m : SMonad Unit α) : Prop where
  pres : PresR QKeepN m

instance (priority := low) {α : Type} {m : SMonad Unit α} [h : QInst m] : QInstN m :=
  ⟨fun s x hx => (h.pres s x hx).toN⟩

instance {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} [hm : QInstN m]
    [hf : ∀ a, QInstN (f a)] : QInstN (m >>= f) :=
  ⟨PresR.bind hm.pres fun a => (hf a).pres⟩

instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : QInstN m] :
    QInstN (@NonDet.when (State Unit) P d m) := ⟨PresR.when h.pres⟩

instance {α : Type} {P : Prop} {d : Decidable P} {a b : SMonad Unit α} [ha : QInstN a] [hb : QInstN b] :
    QInstN (@ite _ P d a b) := ⟨PresR.ite' ha.pres hb.pres⟩

macro "qpresN" : tactic => `(tactic|
  repeat' (first
    | exact QInstN.pres
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | exact PresR.pure _
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | dsimp only
    | split))

instance (limit : Nat) : QInstN (fl4NextDomain (Z := Unit) limit) := ⟨by
  unfold fl4NextDomain
  exact PresR.bind (PresR.modify _ fun σ => QKeepN.of_kheap rfl) fun _ => QInstN.pres⟩

instance (limit : Nat) : QInstN (fl4ChooseNewThread (Z := Unit) limit) := ⟨by unfold fl4ChooseNewThread; qpresN⟩
instance (limit : Nat) (c cu i : ObjRef) (d : Domain) (w : Bool) :
    QInstN (fl4SelectCandidate (Z := Unit) limit c cu i d w) := ⟨by unfold fl4SelectCandidate; qpresN⟩
instance (limit : Nat) : QInstN (fl4SelectThread (Z := Unit) limit) :=
  ⟨by unfold fl4SelectThread fl4SelectAction; qpresN⟩

/-- **The schedule tail keeps the queues** (all but the domain schedule, which `next_domain` may advance). -/
theorem schedTail_qnA (limit : Nat) (timer : State Unit → Fl4TimerView) {σ1 τ : State Unit}
    (h : ((), τ) ∈ (SchedTail limit timer σ1).1) : QKeepN σ1 τ := by
  have P : PresR QKeepN (SchedTail limit timer) := by
    unfold SchedTail
    exact PresR.bind (inferInstance : QInstN (awaken (Z := Unit))).pres fun _ =>
      PresR.bind (inferInstance : QInstN (checkDomainTime (Z := Unit))).pres fun _ =>
        PresR.bind (inferInstance : QInstN (fl4SelectThread (Z := Unit) limit)).pres fun _ =>
          (inferInstance : QInstN (fl4ScAndTimer (Z := Unit) timer)).pres
  exact P σ1 _ h

end

end Fl4ProofsA64.P3.Sched
