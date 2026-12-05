/-
P3 (AArch64): the binding operations match the two heap backlink
updates and frame the two concrete Store words after caller Restart.
[J] The target TCB and notification have their typed placement at that state.
[S] The target stall has no effects.
-/
import Fl4ProofsA64.P3.TcbInvokeNtfnA
import Fl4ProofsA64.P3.DelSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Sched

noncomputable section

private theorem tcbNtfnPerformA {σ σ' : State Unit} {op : Fl4Spec.NonDet (State Unit) Unit}
    (h : op σ = ({((), σ')}, False)) :
    (.ok ([] : List Data), σ') ∈
      ((Fl4Spec.NonDetE.liftE (ε := Unit) (op >>= fun _ => Fl4Spec.NonDet.pure [])).run σ).1 := by
  apply mem_liftED
  refine mem_bind_ndD (x := ((), σ')) ?_ rfl
  rw [h]
  rfl

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {T N : Set U64}

private theorem tcbNtfnWriteFrameA {s : S} {t n nt tn : U64}
    (H : Notif.NPlaced T N) (ht : t ∈ T) (hn : n ∈ N) :
    WritesIn st s (L.wr (L.wr s (ntfnBtA n) nt) (boundA t) tn)
      (fun w => w = ntfnBtA n ∨ w = boundA t) := by
  have ha : Aligned (ntfnBtA n) := (Notif.foot_bound H hn).1
  have hb : Aligned (boundA t) := field_aligned (H.tcb t ht) (K := 3368#u64) (by decide) (by decide)
  exact (writesIn_wr ha).trans (writesIn_wr hb)

/-- BindNotification produces the paired abstract backlink updates.
The write footprint contains exactly the two backlink fields. -/
theorem tcbBindNotification_performA {ar : machine.Arch A} {s sRestart : S} {a : A}
    {σRestart : State Unit} {t n ns badge : U64} {send : Bool} {ctx : tcb.Ctx}
    (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (he : tcb.extra ctx 0#usize = ok (some ns)) (htFree : L.mem s (boundA t) = 0#u64)
    (hc : obj.Slot.cap st ns s = ok (.Notification n badge send true))
    (hq : obj.Ntfn.head st n s = ok 0#u64) (hnFree : obj.Ntfn.bound_tcb st n s = ok 0#u64)
    (hr : tcb.restart_caller st s = ok sRestart)
    (H : Notif.NPlaced T N) (ht : t ∈ T) (hn : n ∈ N)
    {x : Notification} {y : Tcb}
    (hk : σRestart.kheap (specPtr n) = some (.notification x))
    (hy : σRestart.kheap (specPtr t) = some (.tcb y)) :
    tcb.decode st ar s a fl4_abi.label.TCBBindNotification t ctx ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a ∧
        r.2.1 = L.wr (L.wr sRestart (ntfnBtA n) t) (boundA t) n ∧
        WritesIn st sRestart r.2.1 (fun w => w = ntfnBtA n ∨ w = boundA t) ∧
        let σFinal := updKSc
          (updKSc σRestart (specPtr n) (.notification { x with ntfnBoundTcb := some (specPtr t) }))
          (specPtr t) (.tcb { y with tcbBoundNotification := some (specPtr n) })
        (.ok [], σFinal) ∈
          ((fl4InvokeTcb (.notificationControl (specPtr t) (some (specPtr n)))).run σRestart).1 ⦄ := by
  rw [tcbBindNotification_exactA hst he htFree hc hq hnFree hr]
  exact (WP.spec_ok _).2 ⟨rfl, rfl, rfl, tcbNtfnWriteFrameA H ht hn,
    tcbNtfnPerformA (tcbBindNotification_specA hk hy)⟩

/-- UnbindNotification clears the two abstract backlinks and frames the
other Store words. It takes the live binding from the state after Restart. -/
theorem tcbUnbindNotification_performA {ar : machine.Arch A} {s sRestart : S} {a : A}
    {σRestart : State Unit} {t n : U64} {ctx : tcb.Ctx}
    (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hpre : L.mem s (boundA t) ≠ 0#u64) (hr : tcb.restart_caller st s = ok sRestart)
    (hnz : n ≠ 0#u64) (hread : L.mem sRestart (boundA t) = n)
    (H : Notif.NPlaced T N) (ht : t ∈ T) (hn : n ∈ N)
    {x : Notification} {y : Tcb}
    (hk : σRestart.kheap (specPtr n) = some (.notification x))
    (hy : σRestart.kheap (specPtr t) = some (.tcb y))
    (hback : y.tcbBoundNotification = some (specPtr n)) :
    tcb.decode st ar s a fl4_abi.label.TCBUnbindNotification t ctx ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a ∧
        r.2.1 = L.wr (L.wr sRestart (ntfnBtA n) 0#u64) (boundA t) 0#u64 ∧
        WritesIn st sRestart r.2.1 (fun w => w = ntfnBtA n ∨ w = boundA t) ∧
        let σFinal := updKSc
          (updKSc σRestart (specPtr n) (.notification { x with ntfnBoundTcb := none }))
          (specPtr t) (.tcb { y with tcbBoundNotification := none })
        (.ok [], σFinal) ∈
          ((fl4InvokeTcb (.notificationControl (specPtr t) none)).run σRestart).1 ⦄ := by
  rw [tcbUnbindNotification_exactA hst hpre hr hnz hread]
  exact (WP.spec_ok _).2 ⟨rfl, rfl, rfl, tcbNtfnWriteFrameA H ht hn,
    tcbNtfnPerformA (tcbUnbindNotification_specA hk hy hback)⟩

end
end
end Fl4ProofsA64.P3
