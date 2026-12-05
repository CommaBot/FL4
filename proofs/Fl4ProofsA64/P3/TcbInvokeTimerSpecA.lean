/-
P3 (AArch64): connect the local Store-only timer operation to the chosen
queue in the FL4 spec and to the existing scheduler REPROGRAM observation.
[J] Read that observation at the actual caller Restart successor.
[S] The previous armed owner is local and the target stall has no effects.
-/
import Fl4ProofsA64.P3.TcbInvokeSetTimerEntryA
import Fl4ProofsA64.P3.DelSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

attribute [local irreducible] fl4SetTcbTimer

/-- Choose the queue represented by the concrete tree at the timer operation. -/
theorem tcbSetTimer_specA (σ : State Unit) (target : ObjRef) (deadline : Time) (badge : Data)
    (queue : List (ObjRef × Fl4TcbTimer)) :
    (.ok [], { σ with reprogramTimer := σ.reprogramTimer ||
      (fl4SetTcbTimer queue target deadline badge).2 }) ∈
      ((invokeFl4Tcb (.setTimer target deadline badge)).run σ).1 := by
  unfold invokeFl4Tcb
  apply mem_liftED
  refine mem_bind_ndD (x := (queue, σ)) ⟨Set.mem_univ _, rfl⟩ ?_
  let flag := (fl4SetTcbTimer queue target deadline badge).2
  let update := fun x : State Unit => { x with reprogramTimer := x.reprogramTimer || flag }
  have hm : ((), update σ) ∈ (Fl4Spec.NonDet.modify update σ).1 := by rfl
  exact mem_bind_ndD hm rfl

private theorem timerReprogram_wordA (old : U64) (earliest : Bool) :
    decide ((if earliest then 1#u64 else old) ≠ 0#u64) =
      (decide (old ≠ 0#u64) || earliest) := by
  cases earliest
  · simp only [Bool.false_eq_true, ite_false, Bool.or_false]
  · simp only [ite_true, Bool.or_true]
    decide

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {T Cs : Set U64}

set_option trace.profiler true in
/-- The accepted Store operation picks its related spec queue and returns
the same scheduler-visible REPROGRAM observation. -/
theorem tcbSetTimer_performA {ar : machine.Arch A} {s sRestart : S} {a : A}
    {σRestart : State Unit} {t d bd : U64} {ctx : tcb.Ctx} {W : TRB.RBT}
    (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hlen : ¬ctx.length < 2#u64) (hd : tcb.arg st s ctx 0#u64 = ok d)
    (hb : tcb.arg st s ctx 1#u64 = ok bd) (hr : tcb.restart_caller st s = ok sRestart)
    (hT : TcbPlaced T) (ht : t ∈ T) (hR : TimerRB st T Cs sRestart)
    (hN : ∀ c ∈ Cs, NodePlaced st T sRestart c) (hcpu : L.cpu sRestart ∈ Cs)
    (hW : CoreTree st T sRestart (L.cpu sRestart) W)
    (hlocal : L.mem sRestart (tdA t) ≠ 0#u64 →
      (L.mem sRestart (thA t)).val >>> 8 = (L.cpu sRestart).val)
    (hprog : σRestart.reprogramTimer =
      decide (L.mem sRestart (L.nodeAt sRestart (L.cpu sRestart) layout.node.REPROGRAM) ≠ 0#u64)) :
    tcb.decode st ar s a fl4_abi.label.TCBSetTimer t ctx ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a ∧
        TcbTimerStorePostA st T sRestart r.2.1
          (fl4SetTcbTimer (tcbTimerQueueOfA st sRestart W) (specPtr t) d.bv bd.bv) ∧
        ∃ σFinal, (.ok [], σFinal) ∈ ((invokeFl4Tcb (.setTimer (specPtr t) d.bv bd.bv)).run σRestart).1 ∧
          σFinal.reprogramTimer =
            decide (L.mem r.2.1 (L.nodeAt r.2.1 (L.cpu sRestart) layout.node.REPROGRAM) ≠ 0#u64) ⦄ := by
  refine WP.spec_mono (tcbSetTimer_queueA hst hlen hd hb hr hT ht hR hN hcpu hW hlocal) ?_
  rintro r ⟨hok, ha, hStore⟩
  refine ⟨hok, ha, hStore, _, tcbSetTimer_specA σRestart (specPtr t) d.bv bd.bv
    (tcbTimerQueueOfA st sRestart W), ?_⟩
  let post := fl4SetTcbTimer (tcbTimerQueueOfA st sRestart W) (specPtr t) d.bv bd.bv
  change (σRestart.reprogramTimer || post.2) = _
  rw [hStore.reprogram, timerReprogram_wordA, hprog]

end
end Fl4ProofsA64.P3
