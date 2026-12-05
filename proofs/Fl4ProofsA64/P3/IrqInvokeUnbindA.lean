/-
P3 (AArch64): linked notification objects and CDT transitions for IRQHandler.
-/
import Fl4ProofsA64.P3.NtfnRelA
import Fl4ProofsA64.P3.ScNtfnLinkA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4Spec Fl4SpecA64 Sched

noncomputable section

set_option Elab.async false
set_option maxRecDepth 768
set_option maxHeartbeats 90000
section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

private theorem irqUnbindNotificationSc_programA (s : S) (n : U64) :
    schedcontext.maybe_unbind_ntfn st s n =
      if L.mem s (nScSc n) = 0#u64 then ok s
      else schedcontext.unbind_ntfn st s (L.mem s (nScSc n)) := by
  have hword : obj.Ntfn.sc st n s = ok (L.mem s (nScSc n)) :=
    eq_of_spec_fd (Notif.obj.Ntfn.sc.spec s n)
  unfold schedcontext.maybe_unbind_ntfn
  rw [hword, bind_ok, eq_of_spec_fd (P1.obj.Sc.is_null.spec _), bind_ok]
  by_cases h : L.mem s (nScSc n) = 0#u64
  · rw [if_pos h, decide_eq_true h, if_pos rfl]
  · rw [if_neg h, decide_eq_false h, if_neg Bool.false_ne_true]

private theorem irqUnbindNotificationSc_liveSpecA {σ : State Unit} {p q : ObjRef}
    {n : Notification} {sc : SchedContext} {k : Nat}
    (hn : σ.kheap p = some (.notification n)) (hs : σ.kheap q = some (.schedContext sc k))
    (hns : n.ntfnSc = some q) (hsn : sc.scNtfn = some p) :
    schedContextMaybeUnbindNtfn (Z := Unit) p σ = schedContextUnbindNtfn (Z := Unit) q σ := by
  unfold schedContextMaybeUnbindNtfn schedContextUnbindNtfn
  rw [nd_bind_oneSc (getNtfnSc_eqSc hn), nd_bind_oneSc (getScNtfn_eqA hs), hns, hsn]
  rfl

private theorem irqUnbindNotificationSc_nullSpecA {σ : State Unit} {p : ObjRef}
    {n : Notification} (hn : σ.kheap p = some (.notification n)) (hs : n.ntfnSc = none) :
    schedContextMaybeUnbindNtfn (Z := Unit) p σ = ({((), σ)}, False) := by
  unfold schedContextMaybeUnbindNtfn
  rw [nd_bind_oneSc (getNtfnSc_eqSc hn), hs]
  rfl

/-- Clear the notification and SC backlinks through the existing live
unbinding lemma, with the notification-only store word in its write set. -/
theorem irqUnbindNotificationScA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ) (n : U64)
    (hn0 : n ≠ 0#u64) (hN : NtfnScEqA m n (L.mem s) σ)
    (hal : Aligned (nScSc n)) (hout : ¬ SReadA st Z m s σ (nScSc n))
    (hsc : ∀ sc, L.mem s (nScSc n) = sc → sc ≠ 0#u64 →
      sc ∈ Z.C ∧ L.mem s (scWA sc 40#u64) = n) :
    schedcontext.maybe_unbind_ntfn st s n ⦃ s' => ∃ σ',
      schedContextMaybeUnbindNtfn (Z := Unit) (specPtr n) σ = ({((), σ')}, False) ∧
      SchedSRA st Z m κ s' σ' ∧ NtfnScEqA m n (L.mem s') σ' ∧
      WritesIn st s s' (fun w => MWrA (st := st) Z m σ s w ∨ w = nScSc n) ⦄ := by
  obtain ⟨xn, hkn, hxn⟩ := hN
  let sc := L.mem s (nScSc n)
  rw [irqUnbindNotificationSc_programA]
  by_cases h0 : sc = 0#u64
  · have hn : xn.ntfnSc = none := by
      rw [hxn]
      change optScA m sc = none
      rw [optScA, if_pos h0]
    rw [if_pos h0, WP.spec_ok]
    exact ⟨σ, irqUnbindNotificationSc_nullSpecA hkn hn, H, ⟨xn, hkn, hxn⟩, WritesIn.refl _ _⟩
  · obtain ⟨hc, hback⟩ := hsc sc rfl h0
    obtain ⟨xs, ns, hks, hxs⟩ := H.scr.sc sc hc
    have hxs' : xs.scNtfn = some (specPtr n) := by rw [hxs.ntfn, hback, optRefS_ne hn0]
    have hxn' : xn.ntfnSc = some (scNameA m sc) := by
      rw [hxn]
      change optScA m sc = _
      rw [optScA, if_neg h0]
      rfl
    rw [if_neg h0, irqUnbindNotificationSc_liveSpecA hkn hks hxn' hxs']
    exact sc_unbind_ntfn_someA H hc h0 hn0 hal hout hback hkn

private theorem getNtfnBound_irqA {σ : State Unit} {q : ObjRef} {x : Notification}
    (hk : σ.kheap q = some (.notification x)) :
    getNtfnObjRef (Z := Unit) Notification.ntfnBoundTcb q σ = ({(x.ntfnBoundTcb, σ)}, False) := by
  unfold getNtfnObjRef getSkObjRef
  rw [nd_bind_oneSc (getSimpleKo_ntfnSc hk)]
  rfl

private theorem setNtfnBound_irqA {σ : State Unit} {q : ObjRef} {x : Notification}
    (hk : σ.kheap q = some (.notification x)) :
    setNtfnObjRef (Z := Unit) ntfnBoundTcbUpdate q none σ =
      ({((), updKSc σ q (.notification { x with ntfnBoundTcb := none }))}, False) := by
  unfold setNtfnObjRef updateSkObjRef
  rw [nd_bind_oneSc (getSimpleKo_ntfnSc hk)]
  unfold setSimpleKo
  rw [nd_bind_oneSc (getObject_eqSc hk)]
  rw [nd_bind_oneSc (show (Fl4Spec.NonDet.assert (σ := State Unit) (isSimpleType (.notification x))) σ =
    ({((), σ)}, False) by simp [Fl4Spec.NonDet.assert, isSimpleType, aType])]
  rw [nd_bind_oneSc (show (Fl4Spec.NonDet.assert (σ := State Unit)
    (partialInv KernelObject.notification (.notification x) ≠ none)) σ = ({((), σ)}, False) by
    simp [Fl4Spec.NonDet.assert, partialInv_ntfnSc])]
  exact setObject_eqSc hk rfl

/-- No TCB is bound to this notification, so the two operations are identities. -/
theorem irqUnbindNotificationTcb_nullA {s : S} {σ : State Unit} {n : U64} {x : Notification}
    (hk : σ.kheap (specPtr n) = some (.notification x))
    (hs : x.ntfnBoundTcb = none) (hw : L.mem s (Notif.nBoundA n) = 0#u64) :
    notification.unbind_maybe_notification st s n = ok s ∧
      unbindMaybeNotification (Z := Unit) (specPtr n) σ = ({((), σ)}, False) := by
  constructor
  · unfold notification.unbind_maybe_notification
    rw [eq_of_spec_fd (Notif.obj.Ntfn.bound_tcb.spec s n), bind_ok, hw,
      eq_of_spec_fd (P1.obj.Tcb.is_null.spec _), bind_ok]
    rfl
  · unfold unbindMaybeNotification
    rw [nd_bind_oneSc (getNtfnBound_irqA hk), hs]
    rfl

/-- A bound notification and its TCB each lose their one backlink. -/
theorem irqUnbindNotificationTcb_someA {s : S} {σ : State Unit} {n t : U64}
    {x : Notification} {y : Tcb}
    (hk : σ.kheap (specPtr n) = some (.notification x))
    (ht : σ.kheap (specPtr t) = some (.tcb y)) (ht0 : t ≠ 0#u64)
    (hs : x.ntfnBoundTcb = some (specPtr t)) (hw : L.mem s (Notif.nBoundA n) = t) :
    let s' := L.wr (L.wr s (ntfnBtA n) 0#u64) (boundA t) 0#u64
    let σ' := updKSc (updKSc σ (specPtr n) (.notification { x with ntfnBoundTcb := none }))
      (specPtr t) (.tcb { y with tcbBoundNotification := none })
    notification.unbind_maybe_notification st s n = ok s' ∧
      unbindMaybeNotification (Z := Unit) (specPtr n) σ = ({((), σ')}, False) := by
  dsimp only
  constructor
  · unfold notification.unbind_maybe_notification
    rw [eq_of_spec_fd (Notif.obj.Ntfn.bound_tcb.spec s n), bind_ok, hw,
      eq_of_spec_fd (P1.obj.Tcb.is_null.spec _), bind_ok]
    simp only [decide_eq_false ht0, Bool.false_eq_true, ↓reduceIte]
    rw [eq_of_spec_fd (P1.obj.Ntfn.set_bound_tcb.wr (st := st) s n 0#u64), bind_ok]
    exact eq_of_spec_fd (P1.obj.Tcb.set_bound_ntfn.wr _ t 0#u64)
  · have hp : specPtr t ≠ specPtr n := by
      intro e
      rw [e, hk] at ht
      cases ht
    have hnew : (updKSc σ (specPtr n) (.notification { x with ntfnBoundTcb := none })).kheap (specPtr t) =
        some (.tcb y) := by rw [updKSc_kheap, Function.update_of_ne hp, ht]
    unfold unbindMaybeNotification
    rw [nd_bind_oneSc (getNtfnBound_irqA hk), hs]
    simp only [Fl4Spec.NonDet.maybeM]
    change (setNtfnObjRef (Z := Unit) ntfnBoundTcbUpdate (specPtr n) none >>= fun _ =>
      threadSet (fun tcb => { tcb with tcbBoundNotification := none }) (specPtr t)) σ = _
    rw [nd_bind_oneSc (setNtfnBound_irqA hk)]
    exact threadSet_eqSc _ hnew


end
end
end Fl4ProofsA64.P3
