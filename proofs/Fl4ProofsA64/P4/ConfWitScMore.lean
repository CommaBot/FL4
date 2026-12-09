/-
P4 (DESIGN.md §9), confidentiality **C9-SC W1, `ConfWitScMore`**: concrete witnesses of the `unbind` and `unbindObject` (thread) arms of `invokeSchedContext`.

On `yS false` (`ConfWitInvSc`) the context `9` is bound to the thread `2`, which is not current; it has no notification and no reply. The two runs differ only in the hidden notification `3`.
`PolicyWfNI`, `PasRefined` of both states, the arm preconditions, both outcomes, related and different. No [J]/[P]/[W], no hook.
-/
import Fl4ProofsA64.P4.ConfWitInvSc
import Fl4ProofsA64.P4.ConfInvScUnbind

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical
noncomputable section

/-- The state after unbinding `2` from `9`. -/
def wmU (o : Notification) : State DetExt := scuStep (yS false o) 9 2 (y9 false) 0 y2

theorem wm_ns (o : Notification) : NoSwitch (yS false o) := fun p h => by
  have e : (yS false o).schedulerAction = .resumeCurThread := rfl
  rw [e] at h; cases h

theorem wm_scu (o : Notification) : ScuPre wAagS 9 (yS false o) :=
  ⟨y9 false, 0, 2, y2, yS_k9 _ o, rfl, yS_k2 _ o, y_read (Or.inr (Or.inl rfl)), wm_ns o⟩

theorem wm_tcb (o : Notification) : (schedContextUnbindTcb (Z := DetExt) 9) (yS false o) = ({((), wmU o)}, False) :=
  schedContextUnbindTcb_eq (yS_k9 _ o) rfl (yS_k2 _ o) (wm_ns o)

theorem wm_k9 (o : Notification) : (wmU o).kheap 9 = some (.schedContext (scTcbUpdate (fun _ => none) (y9 false)) 0) := by
  unfold wmU scuStep; rw [updK_kheap, Function.update_self]

theorem wm_k3 (o : Notification) : (wmU o).kheap 3 = some (.notification o) := by
  unfold wmU scuStep
  rw [updK_kheap, Function.update_of_ne (by decide), donMid_kheap, Function.update_of_ne (by decide)]
  simp [yS, updK_kheap]

theorem wm_unbPre (o : Notification) : UnbPre wAagS 9 (yS false o) :=
  ⟨⟨y9 false, 0, yS_k9 _ o, fun n h => (by cases h), fun r h => (by cases h)⟩, fun _ _ _ _ _ => wm_scu o⟩

theorem wm_differ {o o' : Notification} (hne : o ≠ o') : wmU o ≠ wmU o' := fun h => hne (by
  have e : (wmU o).kheap 3 = (wmU o').kheap 3 := congrArg (fun σ : State DetExt => σ.kheap 3) h
  rw [wm_k3, wm_k3] at e; cases e; rfl)

/-- **`unbindObject` (thread arm), witnessed.** -/
theorem scUnbindObj_witness (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PolicyWfNI wAagS ∧ PasRefined wAagS (yS false o) ∧ PasRefined wAagS (yS false o') ∧ yS false o ≠ yS false o' ∧
    ∃ x y : List Data × State DetExt, x ∈ ((invokeSchedContext (.invokeSchedContextUnbindObject 9 (.threadCap 2)) : SMonad DetExt (List Data)) (yS false o)).1 ∧
      y ∈ ((invokeSchedContext (.invokeSchedContextUnbindObject 9 (.threadCap 2)) : SMonad DetExt (List Data)) (yS false o')).1 ∧
      x.1 = y.1 ∧ ReadsEquiv wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  have run : ∀ o, (([] : List Data), wmU o) ∈ ((invokeSchedContext (.invokeSchedContextUnbindObject 9 (.threadCap 2)) : SMonad DetExt (List Data)) (yS false o)).1 := fun o => by
    show _ ∈ ((schedContextUnbindTcb 9 >>= fun _ => pure [] : SMonad DetExt (List Data)) (yS false o)).1
    rw [nd_bind_one (wm_tcb o)]; exact Set.mem_singleton _
  have h9 : wAagS.canRead 9 := y_read (Or.inr (Or.inr (Or.inr rfl)))
  have r := invokeSchedContext_rr3 wAagS ExL.lo (y_pair false o o' hne).1 (y_pair false o o' hne).2.1 (.invokeSchedContextUnbindObject 9 (.threadCap 2))
    ⟨h9, wm_scu o⟩ ⟨h9, wm_scu o'⟩ (run o) (run o')
  exact ⟨wAagS_wfNI, y_refined false o ho, y_refined false o' ho', (y_pair false o o' hne).2.2, _, _, run o, run o', r.1, r.2.1, r.2.2, wm_differ hne⟩

/-- **`unbind`, witnessed**: the thread is unbound; there is no notification and no reply to unbind. -/
theorem scUnbind_witness (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PolicyWfNI wAagS ∧ PasRefined wAagS (yS false o) ∧ PasRefined wAagS (yS false o') ∧ yS false o ≠ yS false o' ∧
    ∃ x y : List Data × State DetExt, x ∈ ((invokeSchedContext (.invokeSchedContextUnbind 9) : SMonad DetExt (List Data)) (yS false o)).1 ∧
      y ∈ ((invokeSchedContext (.invokeSchedContextUnbind 9) : SMonad DetExt (List Data)) (yS false o')).1 ∧
      x.1 = y.1 ∧ ReadsEquiv wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  have run : ∀ o, (([] : List Data), wmU o) ∈ ((invokeSchedContext (.invokeSchedContextUnbind 9) : SMonad DetExt (List Data)) (yS false o)).1 := fun o => by
    have all : (schedContextUnbindAllTcbs (Z := DetExt) 9) (yS false o) = ({((), wmU o)}, False) := by
      unfold schedContextUnbindAllTcbs
      rw [nd_bind_one (getSchedContext_eq' (yS_k9 false o))]
      unfold NonDet.when
      rw [if_pos (show (y9 false).scTcb ≠ none ∧ (9 : ObjRef) ≠ idleScPtr from ⟨by simp [y9], by decide⟩)]
      exact wm_tcb o
    show _ ∈ ((do schedContextUnbindAllTcbs 9; schedContextUnbindNtfn 9; schedContextUnbindReply 9; return [] : SMonad DetExt (List Data)) (yS false o)).1
    rw [nd_bind_one all, nd_bind_one (unbindNtfn_none (wm_k9 o) rfl), nd_bind_one (unbindReply_nil (wm_k9 o) rfl)]
    exact Set.mem_singleton _
  have r := invokeSchedContextUnbind_rr wAagS ExL.lo (y_pair false o o' hne).1 (y_pair false o o' hne).2.1 (y_read (Or.inr (Or.inr (Or.inr rfl))))
    (wm_unbPre o) (wm_unbPre o') (run o) (run o')
  exact ⟨wAagS_wfNI, y_refined false o ho, y_refined false o' ho', (y_pair false o o' hne).2.2, _, _, run o, run o', r.1, r.2.1, r.2.2, wm_differ hne⟩


end
end Fl4ProofsA64.P4
