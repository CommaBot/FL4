/-
P3 (AArch64): successful SC Bind, Unbind and UnbindObject decoder arms.
The branch calculations port x86 ScDecodeSc.bind_branch_refines,
unbind_invoke_refines and unbindobj_branch_refines. The first stall is
kept explicit, including the architecture state it returns.
-/
import Fl4ProofsA64.P3.ScNtfnLinkA
import Fl4ProofsA64.P3.ScUnbObjA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A}
  {s s1 : S} {a a1 : A} {sc t ct : U64} {call : Bool}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

theorem sc_decode_unbind_eqA
    (ht : obj.Sc.tcb st sc s = ok t)
    (hs : (if t != 0#u64 then smp.remote_tcb_stall st ar s a t else ok (s, a)) = ok (s1, a1))
    (hct : sched.cur_thread st s1 = ok ct)
    {t' : U64} (ht' : obj.Sc.tcb st sc s1 = ok t') (hne : t' ≠ ct) :
    schedcontext.decode st ar s a fl4_abi.label.SchedContextUnbind sc call extra = (do
      let s2 ← sched.set_thread_state st s1 ct sched.TS_RESTART
      let (s3, a2) ← schedcontext.unbind_all_tcbs st ar s2 a1 sc
      let s4 ← schedcontext.unbind_ntfn st s3 sc
      let s5 ← schedcontext.unbind_reply st s4 sc
      ok (core.result.Result.Ok (), s5, a2)) := by
  unfold schedcontext.decode
  rw [ht, bind_ok, hs]
  simp (config := { decide := true }) only [hct, ht', bind_ok, uncurry_apply_pair, fl4_abi.label.SchedContextConsumed,
    fl4_abi.label.SchedContextBind, fl4_abi.label.SchedContextUnbindObject, fl4_abi.label.SchedContextUnbind,
    hne, ↓reduceIte]

theorem sc_decode_unbind_object_thread_eqA
    (ht : obj.Sc.tcb st sc s = ok t)
    (hs : (if t != 0#u64 then smp.remote_tcb_stall st ar s a t else ok (s, a)) = ok (s1, a1))
    (hct : sched.cur_thread st s1 = ok ct)
    (he : schedcontext.extra_cap st s1 extra 0#usize = ok (some (.Thread t)))
    (ht' : obj.Sc.tcb st sc s1 = ok t) (hne : t ≠ ct) :
    schedcontext.decode st ar s a fl4_abi.label.SchedContextUnbindObject sc call extra = (do
      let s2 ← sched.set_thread_state st s1 ct sched.TS_RESTART
      let s3 ← schedcontext.unbind_tcb st s2 sc
      ok (core.result.Result.Ok (), s3, a1)) := by
  unfold schedcontext.decode
  rw [ht, bind_ok, hs]
  simp (config := { decide := true }) only [hct, he, ht', bind_ok, uncurry_apply_pair,
    fl4_abi.label.SchedContextConsumed, fl4_abi.label.SchedContextBind, fl4_abi.label.SchedContextUnbindObject,
    bne_self_eq_false, Bool.false_eq_true, hne, ↓reduceIte]

theorem sc_decode_unbind_object_ntfn_eqA
    (ht : obj.Sc.tcb st sc s = ok t)
    (hs : (if t != 0#u64 then smp.remote_tcb_stall st ar s a t else ok (s, a)) = ok (s1, a1))
    (hct : sched.cur_thread st s1 = ok ct) {n badge : U64} {send recv : Bool}
    (he : schedcontext.extra_cap st s1 extra 0#usize = ok (some (.Notification n badge send recv)))
    (hn : obj.Sc.ntfn st sc s1 = ok n) :
    schedcontext.decode st ar s a fl4_abi.label.SchedContextUnbindObject sc call extra = (do
      let s2 ← sched.set_thread_state st s1 ct sched.TS_RESTART
      let s3 ← schedcontext.unbind_ntfn st s2 sc
      ok (core.result.Result.Ok (), s3, a1)) := by
  unfold schedcontext.decode
  rw [ht, bind_ok, hs]
  simp (config := { decide := true }) only [hct, he, hn, bind_ok, uncurry_apply_pair,
    fl4_abi.label.SchedContextConsumed, fl4_abi.label.SchedContextBind, fl4_abi.label.SchedContextUnbindObject,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

theorem sc_decode_bind_ntfn_eqA
    (ht : obj.Sc.tcb st sc s = ok t)
    (hs : (if t != 0#u64 then smp.remote_tcb_stall st ar s a t else ok (s, a)) = ok (s1, a1))
    (hct : sched.cur_thread st s1 = ok ct) {n badge : U64} {send recv : Bool}
    (he : schedcontext.extra_cap st s1 extra 0#usize = ok (some (.Notification n badge send recv)))
    (hn : obj.Sc.ntfn st sc s1 = ok 0#u64) (hn' : obj.Ntfn.sc st n s1 = ok 0#u64) :
    schedcontext.decode st ar s a fl4_abi.label.SchedContextBind sc call extra = (do
      let s2 ← sched.set_thread_state st s1 ct sched.TS_RESTART
      let s3 ← schedcontext.bind_ntfn st s2 sc n
      ok (core.result.Result.Ok (), s3, a1)) := by
  unfold schedcontext.decode
  rw [ht, bind_ok, hs]
  simp (config := { decide := true }) only [hct, he, hn, hn', bind_ok, uncurry_apply_pair,
    fl4_abi.label.SchedContextConsumed, fl4_abi.label.SchedContextBind,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

end

noncomputable section
open Fl4SpecA64 Fl4Spec

theorem decodeUnbind_eqA {σ : State Unit} {sc : ObjRef} {xs : SchedContext} {ns : Nat}
    (hk : σ.kheap sc = some (.schedContext xs ns)) (hne : xs.scTcb ≠ some σ.curThread)
    {label : Data} (hl : genInvocationType label = .schedContextUnbind) (caps : List Cap) :
    (decodeSchedContextInvocation (Z := Unit) label sc caps).run σ =
      ({(.ok (.invokeSchedContextUnbind sc), σ)}, False) := by
  unfold decodeSchedContextInvocation
  rw [hl, run_bind_okA (run_liftEA (getSchedContext_eqA hk))]
  have hget : NonDet.gets (fun s : State Unit => s.curThread) σ = ({(σ.curThread, σ)}, False) := rfl
  rw [run_bind_okA (run_liftEA hget)]
  simp [NonDetE.whenE, hne, NonDetE.returnOk]

theorem decodeBind_ntfn_eqA {σ : State Unit} {sc n : ObjRef}
    {xs : SchedContext} {ns : Nat} {xn : Notification}
    (hks : σ.kheap sc = some (.schedContext xs ns)) (hkn : σ.kheap n = some (.notification xn))
    (hs : xs.scNtfn = none) (hn : xn.ntfnSc = none) (badge : Badge) (rs : CapRights) (rest : List Cap) :
    (decodeSchedContextBind (Z := Unit) sc (.notificationCap n badge rs :: rest)).run σ =
      ({(.ok (.invokeSchedContextBind sc (.notificationCap n badge rs)), σ)}, False) := by
  unfold decodeSchedContextBind
  simp only [List.length_cons, Nat.succ_ne_zero, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA,
    List.head?_cons, the_someA]
  rw [run_bind_okA (run_liftEA (getSchedContext_eqA hks))]
  simp only [hs, ne_eq, not_true_eq_false, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA]
  rw [run_bind_okA (run_liftEA (getNtfnSc_eqSc hkn))]
  simp [NonDetE.whenE, hn, NonDetE.returnOk]

theorem decodeUnbindObject_ntfn_eqA {σ : State Unit} {sc n : ObjRef} {xs : SchedContext} {ns : Nat}
    (hk : σ.kheap sc = some (.schedContext xs ns)) (h : xs.scNtfn = some n)
    (badge : Badge) (rs : CapRights) (rest : List Cap) :
    (decodeSchedContextUnbindObject (Z := Unit) sc (.notificationCap n badge rs :: rest)).run σ =
      ({(.ok (.invokeSchedContextUnbindObject sc (.notificationCap n badge rs)), σ)}, False) := by
  unfold decodeSchedContextUnbindObject
  simp only [List.length_cons, Nat.succ_ne_zero, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA,
    List.head?_cons, the_someA]
  rw [run_bind_okA (run_liftEA (getScNtfn_eqA hk))]
  simp [NonDetE.whenE, h, NonDetE.returnOk]

end

end Fl4ProofsA64.P3.Sched
