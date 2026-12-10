/-
P4 (DESIGN.md §9), confidentiality **C9-SC W5, `ConfWitScNtfn`**: concrete witnesses of the notification arms (`bind`, `unbindObject`) of `invokeSchedContext`.

`wsnU o` is `yS false o` (`ConfWitInvSc`) with an idle, unbound notification of the subject at `5`; the context `9` has no notification. `wsnB o` is the state after binding them, the entry state of `unbindObject`.
The runs differ only in the hidden notification `3`. `PolicyWfNI`, `PasRefined` of the entry states, the arm preconditions, both outcomes, related and different. No [J]/[P]/[W], no hook.
-/
import Fl4ProofsA64.P4.ConfWitInvSc
import Fl4ProofsA64.P4.AcScInv
import Fl4ProofsA64.P4.AcUtBase

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical
noncomputable section

def wsnN : Notification := { ntfnObj := .idleNtfn, ntfnBoundTcb := none, ntfnSc := none }
def wsnU (o : Notification) : State DetExt := updK (yS false o) 5 (.notification wsnN)
def wsnB (o : Notification) : State DetExt := nbStep (wsnU o) 9 5 (y9 false) 0 wsnN (some 9) (some 5)

theorem wsn_lo5 : wAagS.objAbs 5 = ExL.lo := by
  show (if (5 : ObjRef) = 3 ∨ (5 : ObjRef) = 8 ∨ (5 : ObjRef) = idleThreadPtr ∨ (5 : ObjRef) = idleScPtr then ExL.hi else ExL.lo) = ExL.lo
  exact if_neg (by decide)

theorem wsn_read5 : wAagS.canRead 5 := by
  show SubjectReads wAagS.policy wAagS.subject (wAagS.objAbs 5)
  rw [wsn_lo5]; exact SubjectReads.lrefl

theorem wsn_k5 (o : Notification) : (wsnU o).kheap 5 = some (.notification wsnN) := by simp [wsnU, updK_kheap]
theorem wsn_k9 (o : Notification) : (wsnU o).kheap 9 = some (.schedContext (y9 false) 0) := by
  rw [wsnU, updK_kheap, Function.update_of_ne (by decide)]; exact yS_k9 false o
theorem wsn_b9 (o : Notification) : (wsnB o).kheap 9 = some (.schedContext (scNtfnUpdate (fun _ => some 5) (y9 false)) 0) := by
  simp [wsnB, nbStep, updK_kheap]
theorem wsn_b5 (o : Notification) : (wsnB o).kheap 5 = some (.notification (ntfnScUpdate (fun _ => some 9) wsnN)) := by
  rw [wsnB, nbStep, updK_kheap, Function.update_of_ne (by decide), updK_kheap, Function.update_self]

theorem wsn_refinedU (o : Notification) (ho : o.ntfnSc = none) : PasRefined wAagS (wsnU o) := by
  have ne : ∀ x, (wsnU o).kheap x ≠ (yS false o).kheap x → x = 5 := fun x h => by
    by_contra hx
    exact h (by rw [wsnU, updK_kheap, Function.update_of_ne hx])
  refine PasRefined.of_noEdgeHeap (y_refined false o ho) (fun x h => Or.inl ?_) (fun x t h hk => ?_) rfl rfl rfl
  · rw [ne x h, wsn_k5]
    simp [NoEdgeObj, wsnN, capOf, PteIn, PoolEnt]
  · rw [ne x h, wsn_k5] at hk; cases hk

theorem wsn_refinedB (o : Notification) (ho : o.ntfnSc = none) : PasRefined wAagS (wsnB o) := by
  have mem : ((), wsnB o) ∈ ((schedContextBindNtfn 9 5 : SMonad DetExt Unit) (wsnU o)).1 := by
    unfold schedContextBindNtfn; rw [nbWrites_eq (wsn_k5 o) (wsn_k9 o)]; exact Set.mem_singleton _
  refine (schedContextBindNtfn_step (wsn_refinedU o ho) (y_lo (Or.inr (Or.inr (Or.inr rfl)))) ?_ ?_ mem).2
  · rw [wsn_lo5]; show (ExL.lo, Auth.reset, ExL.lo) ∈ gD; rfl
  · rw [wsn_lo5, y_lo (Or.inr (Or.inr (Or.inr rfl)))]; show (ExL.lo, Auth.sigDonate, ExL.lo) ∈ gD; rfl

theorem wsn_pairU (o o' : Notification) (hne : o ≠ o') : ReadsEquiv wAagS (wsnU o) (wsnU o') ∧ AffectsEquiv wAagS ExL.lo (wsnU o) (wsnU o') :=
  write2_equiv (y_pair false o o' hne).1 (y_pair false o o' hne).2.1 5 (NonArch.notification wsnN) (NonArch.notification wsnN) fun _ => rfl

theorem wsn_k3 (o : Notification) : (wsnU o).kheap 3 = some (.notification o) := by
  rw [wsnU, updK_kheap, Function.update_of_ne (by decide)]; simp [yS, updK_kheap]

theorem wsn_step3 (o : Notification) (σ : State DetExt) (h : σ.kheap 3 = some (.notification o)) (c : SchedContext) (y : Notification) (v w : Option ObjRef) :
    (nbStep σ 9 5 c 0 y v w).kheap 3 = some (.notification o) := by
  rw [nbStep, updK_kheap, Function.update_of_ne (by decide), updK_kheap, Function.update_of_ne (by decide)]; exact h

theorem wsn_ne {o o' : Notification} (hne : o ≠ o') {s t : State DetExt} (hs : s.kheap 3 = some (.notification o)) (ht : t.kheap 3 = some (.notification o')) : s ≠ t :=
  fun h => hne (by rw [h, ht] at hs; cases hs; rfl)

/-- **`bind` (notification arm), witnessed.** -/
theorem scBindNtfn_witness (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PolicyWfNI wAagS ∧ PasRefined wAagS (wsnU o) ∧ PasRefined wAagS (wsnU o') ∧ wsnU o ≠ wsnU o' ∧
    ∃ x y : List Data × State DetExt, x ∈ ((invokeSchedContext (.invokeSchedContextBind 9 (.notificationCap 5 0 ∅)) : SMonad DetExt (List Data)) (wsnU o)).1 ∧
      y ∈ ((invokeSchedContext (.invokeSchedContextBind 9 (.notificationCap 5 0 ∅)) : SMonad DetExt (List Data)) (wsnU o')).1 ∧
      x.1 = y.1 ∧ ReadsEquiv wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  have run : ∀ o, (([] : List Data), wsnB o) ∈ ((invokeSchedContext (.invokeSchedContextBind 9 (.notificationCap 5 0 ∅)) : SMonad DetExt (List Data)) (wsnU o)).1 := fun o => by
    have e : (schedContextBindNtfn (Z := DetExt) 9 5) (wsnU o) = ({((), wsnB o)}, False) := nbWrites_eq (wsn_k5 o) (wsn_k9 o) _ _
    show _ ∈ ((schedContextBindNtfn 9 5 >>= fun _ => pure [] : SMonad DetExt (List Data)) (wsnU o)).1
    rw [nd_bind_one e]; exact Set.mem_singleton _
  have h9 : wAagS.canRead 9 := y_read (Or.inr (Or.inr (Or.inr rfl)))
  have pre : ∀ o, NbPre 9 5 (wsnU o) := fun o => ⟨⟨_, _, wsn_k9 o⟩, _, wsn_k5 o⟩
  have r := invokeSchedContext_rr3 wAagS ExL.lo (wsn_pairU o o' hne).1 (wsn_pairU o o' hne).2 (.invokeSchedContextBind 9 (.notificationCap 5 0 ∅))
    ⟨wsn_read5, h9, pre o⟩ ⟨wsn_read5, h9, pre o'⟩ (run o) (run o')
  exact ⟨wAagS_wfNI, wsn_refinedU o ho, wsn_refinedU o' ho', wsn_ne hne (wsn_k3 o) (wsn_k3 o'), _, _, run o, run o', r.1, r.2.1, r.2.2,
    wsn_ne hne (wsn_step3 o _ (wsn_k3 o) _ _ _ _) (wsn_step3 o' _ (wsn_k3 o') _ _ _ _)⟩

/-- **`unbindObject` (notification arm), witnessed.** -/
theorem scUnbindNtfn_witness (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PolicyWfNI wAagS ∧ PasRefined wAagS (wsnB o) ∧ PasRefined wAagS (wsnB o') ∧ wsnB o ≠ wsnB o' ∧
    ∃ x y : List Data × State DetExt, x ∈ ((invokeSchedContext (.invokeSchedContextUnbindObject 9 (.notificationCap 5 0 ∅)) : SMonad DetExt (List Data)) (wsnB o)).1 ∧
      y ∈ ((invokeSchedContext (.invokeSchedContextUnbindObject 9 (.notificationCap 5 0 ∅)) : SMonad DetExt (List Data)) (wsnB o')).1 ∧
      x.1 = y.1 ∧ ReadsEquiv wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  let C : Notification → State DetExt := fun o => nbStep (wsnB o) 9 5 (scNtfnUpdate (fun _ => some 5) (y9 false)) 0 (ntfnScUpdate (fun _ => some 9) wsnN) none none
  have run : ∀ o, (([] : List Data), C o) ∈ ((invokeSchedContext (.invokeSchedContextUnbindObject 9 (.notificationCap 5 0 ∅)) : SMonad DetExt (List Data)) (wsnB o)).1 := fun o => by
    have e : (schedContextUnbindNtfn (Z := DetExt) 9) (wsnB o) = ({((), C o)}, False) := unbindNtfn_some (wsn_b9 o) (wsn_b5 o) rfl
    show _ ∈ ((schedContextUnbindNtfn 9 >>= fun _ => pure [] : SMonad DetExt (List Data)) (wsnB o)).1
    rw [nd_bind_one e]; exact Set.mem_singleton _
  have h9 : wAagS.canRead 9 := y_read (Or.inr (Or.inr (Or.inr rfl)))
  have pre : ∀ o, UnbNtfnPre wAagS 9 (wsnB o) := fun o => ⟨_, _, wsn_b9 o, fun n h => by
    obtain rfl : (5 : ObjRef) = n := Option.some.inj h
    exact ⟨wsn_read5, _, wsn_b5 o⟩⟩
  have P := nbWrites_equiv (wsn_pairU o o' hne).1 (wsn_pairU o o' hne).2 9 5 (y9 false) 0 wsnN (some 9) (some 5)
  have k3 : ∀ o, (wsnB o).kheap 3 = some (.notification o) := fun o => wsn_step3 o _ (wsn_k3 o) _ _ _ _
  have r := invokeSchedContext_rr3 wAagS ExL.lo P.1 P.2 (.invokeSchedContextUnbindObject 9 (.notificationCap 5 0 ∅)) ⟨h9, pre o⟩ ⟨h9, pre o'⟩ (run o) (run o')
  exact ⟨wAagS_wfNI, wsn_refinedB o ho, wsn_refinedB o' ho', wsn_ne hne (k3 o) (k3 o'), _, _, run o, run o', r.1, r.2.1, r.2.2,
    wsn_ne hne (wsn_step3 o _ (k3 o) _ _ _ _) (wsn_step3 o' _ (k3 o') _ _ _ _)⟩


end
end Fl4ProofsA64.P4
