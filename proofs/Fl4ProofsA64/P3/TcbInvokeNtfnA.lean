/-
P3 (AArch64): BindNotification and UnbindNotification.
The successful paths write the notification backlink and then the TCB
backlink. Unbind takes its early error before Restart and re-reads the
backlink afterwards. The abstract unbind shares the IRQ finaliser leaf.
-/
import Fl4ProofsA64.P3.TcbInvokeDispatchA
import Fl4ProofsA64.P3.IrqInvokeUnbindA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64 Sched

noncomputable section

set_option Elab.async false
set_option maxRecDepth 768

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}

private theorem tcbBoundReadA (s : S) (t : U64) :
    obj.Tcb.bound_ntfn st t s = ok (L.mem s (boundA t)) := by
  unfold obj.Tcb.bound_ntfn
  simp only [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.BOUND_NTFN.spec,
    bind_ok, lift, L.read_eq, boundA]

/-- The paired Store writes of binding. -/
theorem tcbBindNtfnWritesA (s : S) (t n : U64) :
    notification.bind_notification st s t n = ok (L.wr (L.wr s (ntfnBtA n) t) (boundA t) n) := by
  unfold notification.bind_notification
  rw [eq_of_spec_fd (P1.obj.Ntfn.set_bound_tcb.wr s n t), bind_ok]
  exact eq_of_spec_fd (P1.obj.Tcb.set_bound_ntfn.wr _ t n)

/-- The paired Store writes of unbinding. -/
theorem tcbUnbindNtfnWritesA (s : S) (t n : U64) (hn : n ≠ 0#u64)
    (h : L.mem s (boundA t) = n) :
    notification.unbind_notification st s t =
      ok (L.wr (L.wr s (ntfnBtA n) 0#u64) (boundA t) 0#u64) := by
  unfold notification.unbind_notification
  rw [tcbBoundReadA, h, bind_ok, if_pos (bne_iff_ne.mpr hn),
    eq_of_spec_fd (P1.obj.Ntfn.set_bound_tcb.wr s n 0#u64), bind_ok]
  exact eq_of_spec_fd (P1.obj.Tcb.set_bound_ntfn.wr _ t 0#u64)

theorem tcbBindNotification_exactA {s s1 : S} {a : A} {t n ns badge : U64} {send : Bool}
    {ctx : tcb.Ctx} (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hextra : tcb.extra ctx 0#usize = ok (some ns)) (hbound : L.mem s (boundA t) = 0#u64)
    (hcap : obj.Slot.cap st ns s = ok (.Notification n badge send true))
    (hhead : obj.Ntfn.head st n s = ok 0#u64) (hntfn : obj.Ntfn.bound_tcb st n s = ok 0#u64)
    (hr : tcb.restart_caller st s = ok s1) :
    tcb.decode st ar s a fl4_abi.label.TCBBindNotification t ctx =
      ok (.Ok (), L.wr (L.wr s1 (ntfnBtA n) t) (boundA t) n, a) := by
  rw [tcbBindNotification_programA hst]
  have hlen : ctx.length ≥ 0#u64 := by scalar_tac
  have hx : tcb.extra_with_length ctx 0#usize 0#u64 = ok (.Ok ns) := by
    simp only [tcb.extra_with_length, hextra, bind_ok, hlen, ite_true]
  have hn : tcb.bindable_ntfn st s ns = ok (.Ok n) := by
    simp only [tcb.bindable_ntfn, hcap, bind_ok, ite_true, hhead, hntfn,
      bne_self_eq_false, Bool.false_eq_true, ite_false]
  have branchOk (v : U64) :
      core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result U64 error.Exc) =
        ok (.Continue v) := rfl
  simp only [tcb.decode_bind_notification, hx, hn, branchOk, bind_ok, tcbBoundReadA, hbound,
    bne_self_eq_false, Bool.false_eq_true, ite_false, hr, tcbBindNtfnWritesA, uncurry_apply_pair]

theorem tcbUnbindNotification_exactA {s s1 : S} {a : A} {t n : U64} {ctx : tcb.Ctx}
    (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (h0 : L.mem s (boundA t) ≠ 0#u64)
    (hr : tcb.restart_caller st s = ok s1) (hn : n ≠ 0#u64) (h : L.mem s1 (boundA t) = n) :
    tcb.decode st ar s a fl4_abi.label.TCBUnbindNotification t ctx =
      ok (.Ok (), L.wr (L.wr s1 (ntfnBtA n) 0#u64) (boundA t) 0#u64, a) := by
  rw [tcbUnbindNotification_programA hst, tcbBoundReadA, bind_ok, if_neg h0, hr, bind_ok,
    tcbUnbindNtfnWritesA s1 t n hn h, bind_ok]

theorem tcbUnbindNotification_emptyA {s : S} {a : A} {t : U64} {ctx : tcb.Ctx}
    (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) (h0 : L.mem s (boundA t) = 0#u64) :
    tcb.decode st ar s a fl4_abi.label.TCBUnbindNotification t ctx =
      ok (.Err (.Sys .IllegalOperation), s, a) := by
  rw [tcbUnbindNotification_programA hst, tcbBoundReadA, h0, bind_ok, if_pos rfl]
  simp only [error.illegal, bind_ok]

private theorem tcbNtfnBacklink_eqA {σ : State Unit} {p : ObjRef} {x : Notification}
    (hk : σ.kheap p = some (.notification x)) (target : Option ObjRef) :
    setNtfnObjRef (Z := Unit) ntfnBoundTcbUpdate p target σ =
      ({((), updKSc σ p (.notification { x with ntfnBoundTcb := target }))}, False) := by
  unfold setNtfnObjRef updateSkObjRef
  rw [nd_bind_oneSc (getSimpleKo_ntfnSc hk)]
  unfold setSimpleKo
  rw [nd_bind_oneSc (getObject_eqSc hk)]
  rw [nd_bind_oneSc (show (NonDet.assert (σ := State Unit) (isSimpleType (.notification x))) σ =
    ({((), σ)}, False) by simp [NonDet.assert, isSimpleType, aType])]
  rw [nd_bind_oneSc (show (NonDet.assert (σ := State Unit)
    (partialInv KernelObject.notification (.notification x) ≠ none)) σ = ({((), σ)}, False) by
    simp [NonDet.assert, partialInv_ntfnSc])]
  exact setObject_eqSc hk rfl

private theorem tcbAfterNtfnWriteA {σ : State Unit} {n t : ObjRef} {x : Notification} {y : Tcb}
    (hk : σ.kheap n = some (.notification x)) (ht : σ.kheap t = some (.tcb y))
    (new : Option ObjRef) :
    (updKSc σ n (.notification { x with ntfnBoundTcb := new })).kheap t = some (.tcb y) := by
  have hne : t ≠ n := by
    intro e
    rw [e, hk] at ht
    cases ht
  rw [updKSc_kheap, Function.update_of_ne hne, ht]

theorem tcbBindNotification_specA {σ : State Unit} {n t : U64} {x : Notification} {y : Tcb}
    (hk : σ.kheap (specPtr n) = some (.notification x))
    (ht : σ.kheap (specPtr t) = some (.tcb y)) :
    bindNotification (Z := Unit) (specPtr t) (specPtr n) σ =
      ({((), updKSc (updKSc σ (specPtr n) (.notification { x with ntfnBoundTcb := some (specPtr t) }))
        (specPtr t) (.tcb { y with tcbBoundNotification := some (specPtr n) }))}, False) := by
  unfold bindNotification
  rw [nd_bind_oneSc (tcbNtfnBacklink_eqA hk _)]
  exact threadSet_eqSc _ (tcbAfterNtfnWriteA hk ht _)

/-- TCB and IRQ-node unbinding use the same abstract two-link update. -/
theorem tcbUnbindNotification_specA {σ : State Unit} {n t : U64} {x : Notification} {y : Tcb}
    (hk : σ.kheap (specPtr n) = some (.notification x))
    (ht : σ.kheap (specPtr t) = some (.tcb y)) (hfwd : y.tcbBoundNotification = some (specPtr n)) :
    unbindNotification (Z := Unit) (specPtr t) σ =
      ({((), updKSc (updKSc σ (specPtr n) (.notification { x with ntfnBoundTcb := none }))
        (specPtr t) (.tcb { y with tcbBoundNotification := none }))}, False) := by
  have hn : getTcbObjRef (Z := Unit) Tcb.tcbBoundNotification (specPtr t) σ =
      ({(some (specPtr n), σ)}, False) := by
    unfold getTcbObjRef
    rw [threadGet_eqA _ ht, hfwd]
  unfold unbindNotification
  rw [nd_bind_oneSc hn]
  simp only [NonDet.maybeM, doUnbindNotification]
  rw [nd_bind_oneSc (tcbNtfnBacklink_eqA hk none)]
  exact threadSet_eqSc _ (tcbAfterNtfnWriteA hk ht none)

end
end
end Fl4ProofsA64.P3
