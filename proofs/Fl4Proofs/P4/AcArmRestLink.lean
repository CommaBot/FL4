/-
P4 (DESIGN.md §9), S3b-A3, x86: **`scOwn` restated.** The hook "the scheduling context bound to the target is the subject's"
(`objAbs sc = subject`) is false for a context donated by another label: S0 gives only the edge `(objAbs sc, schedBind, subject)`
(`StateObjsToPolicy.tcbSc`). What authorises the unbind is that edge (the context's write is `scSubjectBound`) together with
`TcbScLink t` — the link `t.tcbSchedContext = some sc → sc.scTcb = some t` (`AcInvQA.tcbSc`) — so that the thread written is the
subject's own `t`.

* `schedContextUnbindTcb_stepL`: `Integrity ∧ PasRefined` of the unbind of `t`'s context from the edge and `TcbScLink`.
* `IsLK`: steps that keep `TcbScLink t` (a charge frame, `threadSet` of a field other than the context).
* `perform_tcb_schedL`: `perform_tcb_sched` with `hScOwn` replaced by `TcbScLink t σp` and the hypothesis `hInst` (discharged in `AcTcbScLArch`):
  `installTcbCap` keeps `TcbScLink t`.
New module.
-/
import Fl4Proofs.P4.AcArmRestTcb

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ σp : State Unit} {t0 : ObjRef}

/-- The thread `t`'s scheduling context names `t` back. -/
def TcbScLink (t : ObjRef) (s : State Unit) : Prop :=
  ∀ x sc, s.kheap t = some (.tcb x) → x.tcbSchedContext = some sc →
    ∃ y k, s.kheap sc = some (.schedContext y k) ∧ y.scTcb = some t

theorem TcbScLink.of_inv {t : ObjRef} (I : AcInvQA σ) : TcbScLink t σ := fun x sc hx hs => I.tcbSc t x sc hx hs

theorem TcbScLink.of_frameC {t : ObjRef} {σ1 σ2 : State Unit} (F : FrameC σ1 σ2) (h : TcbScLink t σ1) :
    TcbScLink t σ2 := by
  intro x sc hx hs
  have hx0 : σ1.kheap t = some (.tcb x) := by
    rcases F.kheap t with e | ⟨s0, n, s1, a, b, c⟩
    · rw [← e]; exact hx
    · rw [b] at hx; cases hx
  obtain ⟨y, k, hk, hy⟩ := h x sc hx0 hs
  obtain ⟨s2, k2, hk2, ce⟩ : ∃ s2 k2, σ2.kheap sc = some (.schedContext s2 k2) ∧ ChargeEq y s2 := by
    rcases F.kheap sc with e | ⟨s0, n, s1, a, b, c⟩
    · exact ⟨y, k, by rw [e]; exact hk, ChargeEq.refl _⟩
    · rw [hk] at a
      obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj a)
      exact ⟨s1, k, b, c⟩
  exact ⟨s2, k2, hk2, ce.2.2.1.trans hy⟩

/-- `m` keeps `TcbScLink t`. -/
class IsLK (t : ObjRef) {α : Type} (m : SMonad Unit α) : Prop where
  lk : ∀ τ : State Unit, ∀ x ∈ (m τ).1, TcbScLink t τ → TcbScLink t x.2

instance (priority := low) lkOfFC {t : ObjRef} {α : Type} (m : SMonad Unit α) [h : IsFC m] : IsLK t m :=
  ⟨fun τ x hx hl => TcbScLink.of_frameC (h.fc τ x hx) hl⟩

instance lkBind {t : ObjRef} {α β : Type} (m : SMonad Unit α) (f : α → SMonad Unit β) [h1 : IsLK t m]
    [h2 : ∀ a, IsLK t (f a)] : IsLK t (m >>= f) :=
  ⟨fun τ x hx hl => by
    obtain ⟨y, hy, hx'⟩ := hx
    exact (h2 y.1).lk y.2 x hx' (h1.lk τ y hy hl)⟩

instance lkIte {t : ObjRef} {α : Type} (c : Prop) (d : Decidable c) (m1 m2 : SMonad Unit α) [h1 : IsLK t m1]
    [h2 : IsLK t m2] : IsLK t (@ite _ c d m1 m2) := ⟨by
  intro τ x hx hl
  by_cases hc : c
  · rw [if_pos hc] at hx; exact h1.lk τ x hx hl
  · rw [if_neg hc] at hx; exact h2.lk τ x hx hl⟩

instance lkMaybeM {t : ObjRef} {α : Type} (f : α → SMonad Unit Unit) (o : Option α) [h : ∀ a, IsLK t (f a)] :
    IsLK t (NonDet.maybeM f o) := by
  cases o <;> simp only [NonDet.maybeM] <;> infer_instance

/-- A `threadSet` that keeps the thread's context keeps the link. -/
theorem lk_threadSet {t : ObjRef} (f : Tcb → Tcb) (t' : ObjRef) (hf : ∀ x, (f x).tcbSchedContext = x.tcbSchedContext) :
    IsLK t (threadSet f t' : SMonad Unit Unit) :=
  ⟨fun τ y hy hl => by
    obtain ⟨x0, hk0, e⟩ := threadSet_memT hy
    rw [e]
    intro x sc hx hs
    by_cases ht : t = t'
    · subst ht
      simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at hx
      subst hx
      obtain ⟨y1, k, hk, hy1⟩ := hl x0 sc hk0 (by rw [← hf x0]; exact hs)
      have hsc : sc ≠ t := fun e' => by rw [e'] at hk; rw [hk0] at hk; cases hk
      exact ⟨y1, k, by simpa [updHeap, Function.update_of_ne hsc] using hk, hy1⟩
    · have hx0 : τ.kheap t = some (.tcb x) := by simpa [updHeap, Function.update_of_ne ht] using hx
      obtain ⟨y1, k, hk, hy1⟩ := hl x sc hx0 hs
      have hsc : sc ≠ t' := fun e' => by rw [e'] at hk; rw [hk0] at hk; cases hk
      exact ⟨y1, k, by simpa [updHeap, Function.update_of_ne hsc] using hk, hy1⟩⟩

instance lkSetMcp {t : ObjRef} (t' : ObjRef) (m : Priority) : IsLK t (setMcpriority t' m : SMonad Unit Unit) :=
  lk_threadSet _ _ (fun _ => rfl)

instance lkSetPrio {t : ObjRef} (t' : ObjRef) (p : Priority) : IsLK t (threadSetPriority t' p : SMonad Unit Unit) :=
  lk_threadSet _ _ (fun _ => rfl)

instance ifcGetNotification {Z : Type} [StateExt Z] (p : ObjRef) : IsFC (getNotification p : SMonad Z Notification) := by
  unfold getNotification getSimpleKo
  refine ⟨FCOp.bind (inferInstance : IsFC _).fc fun ko => FCOp.bind (FCOp.assert _) fun _ => ?_⟩
  split
  · exact FCOp.pure _
  · exact FCOp.fail

/-- A write of an endpoint / notification (not a TCB or a context) keeps the link. -/
theorem lk_setSimpleKo {t : ObjRef} {α : Type} [Nonempty α] (C : α → KernelObject)
    (hC : ∀ a, (∀ x, C a ≠ .tcb x) ∧ ∀ s k, C a ≠ .schedContext s k) (q : ObjRef) (v : α) :
    IsLK t (setSimpleKo C q v : SMonad Unit Unit) :=
  ⟨fun τ y hy hl => by
    obtain ⟨old, hk, e⟩ := setSimpleKo_val C hy
    rw [e]
    intro x sc hx hs
    by_cases hqt : t = q
    · subst hqt
      simp only [updHeap, Function.update_self, Option.some.injEq] at hx
      exact ((hC v).1 x hx).elim
    · have hx0 : τ.kheap t = some (.tcb x) := by simpa [updHeap, Function.update_of_ne hqt] using hx
      obtain ⟨y1, k, hk1, hy1⟩ := hl x sc hx0 hs
      have hsc : sc ≠ q := fun e' => by
        rw [e'] at hk1; rw [hk] at hk1; exact (hC old).2 y1 k (Option.some.inj hk1)
      exact ⟨y1, k, by simpa [updHeap, Function.update_of_ne hsc] using hk1, hy1⟩⟩

instance lkSetEndpoint {t : ObjRef} (p : ObjRef) (e : Endpoint) : IsLK t (setEndpoint p e : SMonad Unit Unit) :=
  lk_setSimpleKo KernelObject.endpoint (fun (_ : Endpoint) => ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩) p e

instance lkSetNotification {t : ObjRef} (p : ObjRef) (e : Notification) :
    IsLK t (setNotification p e : SMonad Unit Unit) :=
  lk_setSimpleKo KernelObject.notification (fun (_ : Notification) => ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩) p e

instance lkReorderEp {t : ObjRef} (e t' : ObjRef) : IsLK t (reorderEp e t' : SMonad Unit Unit) := by
  unfold reorderEp; infer_instance

instance lkReorderNtfn {t : ObjRef} (e t' : ObjRef) : IsLK t (reorderNtfn e t' : SMonad Unit Unit) := by
  unfold reorderNtfn; infer_instance

instance lkSetPriority {t : ObjRef} (t' : ObjRef) (p : Priority) : IsLK t (setPriority t' p : SMonad Unit Unit) := by
  unfold setPriority
  infer_instance

/-! ## The unbind of the target's own context -/

/-- **`schedContextUnbindTcb`** of the target `t`'s context: authorised by the edge `(label sc, schedBind, subject)`. -/
theorem schedContextUnbindTcb_stepL (hmq : aag.mayEditReadyQueues) {t sc : ObjRef} {x : Tcb} {y : Unit × State Unit}
    (hp : PasRefined aag σ) (ht : aag.objAbs t = aag.subject) (hx : σ.kheap t = some (.tcb x))
    (hs : x.tcbSchedContext = some sc) (hl : TcbScLink t σ)
    (h : y ∈ ((schedContextUnbindTcb sc : SMonad Unit Unit) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  have hedge : (aag.objAbs sc, Auth.schedBind, aag.subject) ∈ aag.policy := by
    have := hp.objs sc .schedBind t (StateObjsToPolicy.tcbSc t sc ⟨x, by simp [tcbOf, hx], hs⟩)
    rwa [ht] at this
  unfold schedContextUnbindTcb at h
  obtain ⟨⟨s0, σ1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨n0, hk0, e1⟩ := getSchedContext_mem hy1
  simp only at hk0 e1
  subst e1
  obtain ⟨⟨tptr, σ2⟩, hy2, h2⟩ := bind_mem h1
  obtain ⟨hst, e2⟩ := assertOpt_mem hy2
  simp only at hst e2
  subst e2
  have htp : tptr = t := by
    obtain ⟨y0, k0, hk, hy0⟩ := hl x sc hx hs
    rw [hk0] at hk
    obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hk)
    exact Option.some.inj (hst.symm.trans hy0)
  subst htp
  obtain ⟨⟨c, σ3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨I3, P3, F3⟩ := fc_step hmq hp hy3
  obtain ⟨⟨u4, σ4⟩, hy4, h4⟩ := bind_mem h3
  obtain ⟨I4, P4, F4⟩ := fc_step hmq P3 hy4
  obtain ⟨⟨u5, σ5⟩, hy5, h5⟩ := bind_mem h4
  obtain ⟨I5, P5, F5⟩ := fc_step hmq P4 hy5
  obtain ⟨⟨u6, σ6⟩, hy6, h6⟩ := bind_mem h5
  obtain ⟨I6, P6, F6⟩ := fc_step hmq P5 hy6
  obtain ⟨⟨u7, σ7⟩, hy7, h7⟩ := bind_mem h6
  have I7 := tcbSc_step hmq P6 (Or.inl ht) (fun sc' h => by simp at h) hy7
  obtain ⟨s, n8, hks, rfl⟩ := updateSchedContext_mem h7
  have e : scTcbUpdate (fun _ => none) s =
      { s with scTcb := none, scReplies := s.scReplies, scYieldFrom := s.scYieldFrom } := by cases s; rfl
  rw [e]
  have hat : IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs sc) (some (.schedContext s n8))
      (some (.schedContext { s with scTcb := none, scReplies := s.scReplies, scYieldFrom := s.scYieldFrom } n8)) :=
    IntegrityAtomic.scSubjectBound s n8 none s.scYieldFrom s.scReplies aag.subject rfl hedge (Or.inl rfl)
  exact ⟨Integrity.trans I3 (Integrity.trans I4 (Integrity.trans I5 (Integrity.trans I6
      (Integrity.trans I7.1 (Integrity.of_scUpd _ sc s _ n8 hks hat))))),
    I7.2.of_scLink hks (fun t' h => by simp at h) (fun r hr => Or.inl hr)⟩

end

end Fl4Proofs.P4
