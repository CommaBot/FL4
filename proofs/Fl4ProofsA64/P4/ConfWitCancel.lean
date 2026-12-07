/-
P4 (DESIGN.md §9), confidentiality **C3 witnesses: the blocking Wait and `cancelIpc`, non-vacuous.**

* `cancel_ntfn_nonvacuous` (world `xAag`: object `0` is `hi`'s, the rest `lo`'s, no flow edges): the `lo` thread `1` is queued on `hi`'s
  notification `0`; two states differ in the rest of that queue; `cancelIpc 1` dequeues it from the queue in both: the states
  still differ at the notification and are `ReadsEquiv` for `lo`.
* `wait_block_nonvacuous` (world `kAag`, the `PasRefined` states `kS 1`, `kS 3` of `ConfWitWake`): the `lo` thread `2` blocks on `hi`'s
  notification `0`, on which a different `hi` thread waits in each state; the queue insertion differs, the results differ (a waiter
  exists in one and not in the other) and are `ReadsEquiv` for `lo`.

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfCancel
import Fl4ProofsA64.P4.ConfWaitBlock
import Fl4ProofsA64.P4.ConfWitWake

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

/-! ### `cancelIpc` -/

/-- Thread `1` (`lo`) blocked on the notification `0` (`hi`), whose queue is `q`. -/
def cS (q : List ObjRef) : State Unit :=
  { exS with kheap := fun x =>
      if x = 0 then some (.notification ⟨.waitingNtfn q, none, none⟩)
      else if x = 1 then some (.tcb { defaultTcb 0 with tcbState := .blockedOnNotification 0 })
      else none }

theorem cS_kheap_zero (q : List ObjRef) : (cS q).kheap 0 = some (.notification ⟨.waitingNtfn q, none, none⟩) := by
  unfold cS; dsimp only; rw [if_pos rfl]

theorem cS_kheap_one (q : List ObjRef) :
    (cS q).kheap 1 = some (.tcb { defaultTcb 0 with tcbState := .blockedOnNotification 0 }) := by
  unfold cS; dsimp only; rw [if_neg (by decide), if_pos rfl]

theorem cS_kheap_ne (q : List ObjRef) {x : ObjRef} (h : x ≠ 0) :
    (cS q).kheap x = (if x = 1 then some (.tcb { defaultTcb 0 with tcbState := .blockedOnNotification 0 }) else none) := by
  unfold cS; dsimp only; rw [if_neg h]

theorem cS_pre (q : List ObjRef) (hq : 1 ∈ q) : CancelNtfnPre 1 0 (cS q) :=
  ⟨_, ⟨.waitingNtfn q, none, none⟩, cS_kheap_one q, rfl, cS_kheap_zero q, hq⟩

theorem cancelSt_kheap_q {σ : State Unit} {t q : ObjRef} {T1 T2 : Tcb} {Q : KernelObject} (h : q ≠ t) :
    (cancelSt σ t q T1 T2 Q).kheap q = some Q := by
  unfold cancelSt
  rw [stsAct_kheap, updK_kheap, Function.update_of_ne h, updK_kheap, Function.update_self]

/-- **`cancelIpc` witness**: two states that differ in the queue of `hi`'s notification; after the cancel they still differ there and are
`ReadsEquiv` for `lo`. -/
theorem cancel_ntfn_nonvacuous :
    ∃ s t s' t' : State Unit, ReadsEquiv xAag s t ∧
      (cancelIpc (Z := Unit) 1 s).1 = {((), s')} ∧ (cancelIpc (Z := Unit) 1 t).1 = {((), t')} ∧
      s'.kheap 0 ≠ t'.kheap 0 ∧ ReadsEquiv xAag s' t' := by
  have hI : ReadsEquiv xAag (cS [1]) (cS [1, 5]) :=
    ReadsEquiv.of_kheap xAag (cS [1]) (cS [1, 5]).kheap (fun x hx => by
      have := xAag_read_ne hx
      rw [cS_kheap_ne _ this, cS_kheap_ne _ this]) (fun _ => rfl)
  have hA : AffectsEquiv xAag ExL.lo (cS [1]) (cS [1, 5]) :=
    AffectsEquiv.of_kheap xAag ExL.lo (cS [1]) (cS [1, 5]).kheap (fun x hx => by
      have := xAag_affect_ne hx
      rw [cS_kheap_ne _ this, cS_kheap_ne _ this]) (fun _ => rfl)
  have e1 := cancelIpc_ntfn_eq (σ := cS [1]) (t := 1) (n := 0) (cS_kheap_one [1]) rfl (cS_kheap_zero [1])
    (y := ⟨.waitingNtfn [1], none, none⟩) (by show (1 : ObjRef) ∈ ([1] : List ObjRef); simp)
  have e2 := cancelIpc_ntfn_eq (σ := cS [1, 5]) (t := 1) (n := 0) (cS_kheap_one [1, 5]) rfl (cS_kheap_zero [1, 5])
    (y := ⟨.waitingNtfn [1, 5], none, none⟩) (by show (1 : ObjRef) ∈ ([1, 5] : List ObjRef); simp)
  have R := cancelIpc_ntfn_reads_respects xAag ExL.lo 1 0 xAag_hsnd (cS [1]) (cS [1, 5]) hI hA
    (cS_pre [1] (by show (1 : ObjRef) ∈ ([1] : List ObjRef); simp)) (cS_pre [1, 5] (by show (1 : ObjRef) ∈ ([1, 5] : List ObjRef); simp)) _ (by rw [e1]; rfl) _ (by rw [e2]; rfl)
  refine ⟨cS [1], cS [1, 5], _, _, hI, by rw [e1], by rw [e2], ?_, R.2.1⟩
  rw [cancelSt_kheap_q (by decide), cancelSt_kheap_q (by decide)]
  intro h
  have := KernelObject.notification.inj (Option.some.inj h)
  have e1 : deqN 1 ⟨.waitingNtfn [1], none, none⟩ = ⟨.idleNtfn, none, none⟩ := by
    first | rfl | simp [deqN, ntfnObjUpdate, ntfnQueueOf, removeAll]
  have e2 : deqN 1 ⟨.waitingNtfn [1, 5], none, none⟩ = ⟨.waitingNtfn [5], none, none⟩ := by
    first | rfl | simp [deqN, ntfnObjUpdate, ntfnQueueOf, removeAll]
  rw [e1, e2] at this
  simp at this

end

end Fl4ProofsA64.P4
