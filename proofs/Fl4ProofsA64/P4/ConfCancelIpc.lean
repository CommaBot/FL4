/-
P4 (DESIGN.md §9), confidentiality **C3r, the one `cancelIpc` theorem** (l4v `cancel_ipc_reads_respects`).

`cancelIpc t` for a readable thread, by its state: a notification queue (`cancelIpc_ntfn_reads_respects`), an endpoint queue without a Reply object
(`cancelIpc_ep_reads_respects`), an endpoint queue with a Reply object (`cancelIpc_rcv_reads_respects`), a reply (`cancelIpc_reply_reads_respects`), or any
other state (the fault clear alone). The thread's TCB, hence its state and the objects it names, is equal in two related runs, so the case, and the notification /
endpoint / Reply object, are the same in both: the cases are told apart by `cancelTag`. `CancelPre` is their disjunction. No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.ConfInvGenLemmas
import Fl4ProofsA64.P4.ConfReplyRemove

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- The case of a thread state: `0` notification queue, `1` endpoint queue (send, or receive without a Reply object), `2` receive with a Reply object, `3` reply,
`4` anything else. -/
def cancelTag : ThreadState → Nat
  | .blockedOnNotification _ => 0
  | .blockedOnSend _ _ => 1
  | .blockedOnReceive _ none _ => 1
  | .blockedOnReceive _ (some _) _ => 2
  | .blockedOnReply _ => 3
  | _ => 4

theorem cancelIpc_other_eq {σ : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (h4 : cancelTag x.tcbState = 4) :
    cancelIpc t σ = ({((), updK σ t (.tcb { x with tcbFault := none }))}, False) := by
  unfold cancelIpc
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk)]
  generalize x.tcbState = st at h4 ⊢
  cases st <;> first
    | rfl
    | (exfalso; simp [cancelTag] at h4; done)
    | (rename_i e ro d; cases ro <;> simp [cancelTag] at h4)

/-- The precondition of the `cancelIpc` theorem: one case per class. -/
def CancelPre (aag : PASA L) (t : ObjRef) (s : State Z) : Prop :=
  (∃ n, CancelNtfnPre t n s) ∨ (∃ e, CancelEpPre t e s) ∨ (∃ e r, PasRefined aag s ∧ CancelRcvPre t e r s) ∨
  (∃ r, PasRefined aag s ∧ CancelReplyPre t r s) ∨ (∃ x, s.kheap t = some (.tcb x) ∧ cancelTag x.tcbState = 4)

theorem CancelPre.shape {aag : PASA L} {t : ObjRef} {s : State Z} (h : CancelPre aag t s) :
    ∃ x, s.kheap t = some (.tcb x) ∧
      (((∃ n, CancelNtfnPre t n s) ∧ cancelTag x.tcbState = 0) ∨ ((∃ e, CancelEpPre t e s) ∧ cancelTag x.tcbState = 1) ∨
       ((∃ e r, PasRefined aag s ∧ CancelRcvPre t e r s) ∧ cancelTag x.tcbState = 2) ∨
       ((∃ r, PasRefined aag s ∧ CancelReplyPre t r s) ∧ cancelTag x.tcbState = 3) ∨ cancelTag x.tcbState = 4) := by
  rcases h with ⟨n, h⟩ | ⟨e, h⟩ | ⟨e, r, hp, h⟩ | ⟨r, hp, h⟩ | ⟨x, hk, h4⟩
  · obtain ⟨x, y, hk, hs, -⟩ := id h
    exact ⟨x, hk, Or.inl ⟨⟨n, h⟩, by rw [hs]; rfl⟩⟩
  · obtain ⟨x, z, hk, hs, -⟩ := id h
    refine ⟨x, hk, Or.inr (Or.inl ⟨⟨e, h⟩, ?_⟩)⟩
    rcases hs with ⟨p, hs⟩ | ⟨d, hs⟩ <;> rw [hs] <;> rfl
  · obtain ⟨x, z, xr, d, hk, hs, -⟩ := id h
    exact ⟨x, hk, Or.inr (Or.inr (Or.inl ⟨⟨e, r, hp, h⟩, by rw [hs]; rfl⟩))⟩
  · obtain ⟨x, xr, hk, hs, -⟩ := id h
    exact ⟨x, hk, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨r, hp, h⟩, by rw [hs]; rfl⟩)))⟩
  · exact ⟨x, hk, Or.inr (Or.inr (Or.inr (Or.inr h4)))⟩

theorem rr_ex {ι : Type} {aag : PASA L} {l : L} {P : ι → State Z → Prop} {m : NonDet (State Z) Unit}
    (h : ∀ i, ReadsRespects aag l (P i) m)
    (huniq : ∀ s t i j, ReadsEquiv aag s t → AffectsEquiv aag l s t → P i s → P j t → i = j) :
    ReadsRespects aag l (fun s => ∃ i, P i s) m := by
  intro s t hI hA ⟨i, hs⟩ ⟨j, ht⟩ x hx y hy
  obtain rfl := huniq s t i j hI hA hs ht
  exact h i s t hI hA hs ht x hx y hy

/-- The thread's TCB is the same in two related runs (the thread is readable). -/
theorem tcb_same {aag : PASA L} {l : L} {s t : State Z} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {p : ObjRef}
    (hsub : aag.canRead p) {x y : Tcb} (hx : s.kheap p = some (.tcb x)) (hy : t.kheap p = some (.tcb y)) : x = y := by
  have e0 := kheap_eq_of_obs hI hA (Or.inl hsub : aag.canRead p ∨ aag.canAffect l p)
  rw [hx, hy] at e0
  exact KernelObject.tcb.inj (Option.some.inj e0)

/-- **`reads_respects` of `cancelIpc`, for every blocked state.** -/
theorem cancelIpc_reads_respects (aag : PASA L) (l : L) (t : ObjRef) (hsub : aag.canRead t) :
    ReadsRespects aag l (CancelPre aag t) (cancelIpc t : SMonad Z Unit) := by
  have hN : ReadsRespects aag l (fun s => ∃ n, CancelNtfnPre t n s) (cancelIpc t : SMonad Z Unit) := by
    refine rr_ex (fun n => cancelIpc_ntfn_reads_respects aag l t n hsub) ?_
    intro s t' i j hI hA h1 h2
    obtain ⟨x, y, hk, hs, -⟩ := h1
    obtain ⟨x', y', hk', hs', -⟩ := h2
    obtain rfl := tcb_same hI hA hsub hk hk'
    rw [hs] at hs'; injection hs'
  have hE : ReadsRespects aag l (fun s => ∃ e, CancelEpPre t e s) (cancelIpc t : SMonad Z Unit) := by
    refine rr_ex (fun e => cancelIpc_ep_reads_respects aag l t e hsub) ?_
    intro s t' i j hI hA h1 h2
    obtain ⟨x, z, hk, hs, -⟩ := h1
    obtain ⟨x', z', hk', hs', -⟩ := h2
    obtain rfl := tcb_same hI hA hsub hk hk'
    rcases hs with ⟨p, hs⟩ | ⟨d, hs⟩ <;> rcases hs' with ⟨p', hs'⟩ | ⟨d', hs'⟩ <;> rw [hs] at hs' <;> injection hs'
  have hV : ReadsRespects aag l (fun s => ∃ er : ObjRef × ObjRef, PasRefined aag s ∧ CancelRcvPre t er.1 er.2 s) (cancelIpc t : SMonad Z Unit) := by
    refine rr_ex (fun er => cancelIpc_rcv_reads_respects aag l t er.1 er.2 hsub) ?_
    intro s t' i j hI hA h1 h2
    obtain ⟨-, x, z, xr, d, hk, hs, -⟩ := h1
    obtain ⟨-, x', z', xr', d', hk', hs', -⟩ := h2
    obtain rfl := tcb_same hI hA hsub hk hk'
    rw [hs] at hs'
    injection hs' with h1 h2
    exact Prod.ext h1 (Option.some.inj h2)
  have hY : ReadsRespects aag l (fun s => ∃ r, PasRefined aag s ∧ CancelReplyPre t r s) (cancelIpc t : SMonad Z Unit) := by
    refine rr_ex (fun r => cancelIpc_reply_reads_respects aag l t r hsub) ?_
    intro s t' i j hI hA h1 h2
    obtain ⟨-, x, xr, hk, hs, -⟩ := h1
    obtain ⟨-, x', xr', hk', hs', -⟩ := h2
    obtain rfl := tcb_same hI hA hsub hk hk'
    rw [hs] at hs'; injection hs'
  have hO : ReadsRespects aag l (fun s => ∃ x, s.kheap t = some (.tcb x) ∧ cancelTag x.tcbState = 4) (cancelIpc t : SMonad Z Unit) := by
    intro s s' hI hA ⟨x, hk, h4⟩ ⟨x', hk', h4'⟩ a ha a' ha'
    obtain rfl := tcb_same hI hA hsub hk hk'
    rw [cancelIpc_other_eq hk h4] at ha
    rw [cancelIpc_other_eq hk' h4'] at ha'
    obtain rfl := Set.mem_singleton_iff.mp ha
    obtain rfl := Set.mem_singleton_iff.mp ha'
    exact ⟨rfl, hI.write_same t (NonArch.tcb _), hA.write_same t (NonArch.tcb _)⟩
  intro s s' hI hA hs hs' a ha a' ha'
  obtain ⟨x, hk, hcs⟩ := hs.shape
  obtain ⟨x', hk', hct⟩ := hs'.shape
  obtain rfl := tcb_same hI hA hsub hk hk'
  rcases hcs with ⟨hs1, c1⟩ | ⟨hs1, c1⟩ | ⟨⟨e, r, hp⟩, c1⟩ | ⟨hs1, c1⟩ | c1 <;>
  rcases hct with ⟨ht1, c2⟩ | ⟨ht1, c2⟩ | ⟨⟨e', r', hp'⟩, c2⟩ | ⟨ht1, c2⟩ | c2
  all_goals first
    | exact hN s s' hI hA hs1 ht1 a ha a' ha'
    | exact hE s s' hI hA hs1 ht1 a ha a' ha'
    | exact hV s s' hI hA ⟨(e, r), hp⟩ ⟨(e', r'), hp'⟩ a ha a' ha'
    | exact hY s s' hI hA hs1 ht1 a ha a' ha'
    | exact hO s s' hI hA ⟨x, hk, c1⟩ ⟨x, hk', c2⟩ a ha a' ha'
    | (exfalso; omega)

end

end Fl4ProofsA64.P4
