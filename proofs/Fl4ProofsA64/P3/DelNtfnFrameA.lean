/-
P3 (AArch64, delete hooks W3, contract §42-§43): **the spec side of the finaliser frames** shared by the Notification,
IrqHandler, Endpoint and Reply hooks. `NtfnSpecKeepA σ σ'` records what the notification finaliser's spec steps keep
of the objects that `mcp`, `yieldRel` and the reply stacks read; each relation is then framed from it and from the
concrete words it reads. Instance for the bound-TCB unlink. No named premise. New module.
-/
import Fl4ProofsA64.P3.IrqInvokeUnbindA
import Fl4ProofsA64.P3.ScYieldRelA
import Fl4ProofsA64.P3.IpcScPushA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Sched Fl4SpecA64

/-- One object replaced by another that agrees on what the framed relations read. -/
def NtfnObjKeepA : KernelObject → KernelObject → Prop
  | .notification _, o' => ∃ y, o' = .notification y
  | .tcb x, o' => ∃ y, o' = .tcb y ∧ y.tcbMcpriority = x.tcbMcpriority ∧ y.tcbYieldTo = x.tcbYieldTo ∧
      y.tcbFlags = x.tcbFlags
  | .schedContext x n, o' => ∃ y, o' = .schedContext y n ∧ y.scReplies = x.scReplies ∧ y.scYieldFrom = x.scYieldFrom
  | _, _ => False

/-- Heaps related object by object: unchanged, or replaced as `NtfnObjKeepA` allows. -/
def NtfnSpecKeepA (σ σ' : State Unit) : Prop :=
  ∀ p, σ'.kheap p = σ.kheap p ∨ ∃ o o', σ.kheap p = some o ∧ σ'.kheap p = some o' ∧ NtfnObjKeepA o o'

theorem NtfnObjKeepA.trans {a b c : KernelObject} (h1 : NtfnObjKeepA a b) (h2 : NtfnObjKeepA b c) :
    NtfnObjKeepA a c := by
  cases a <;> simp only [NtfnObjKeepA] at h1 ⊢
  · obtain ⟨y, rfl, e1, e2, e3⟩ := h1
    obtain ⟨z, rfl, f1, f2, f3⟩ := h2
    exact ⟨z, rfl, f1.trans e1, f2.trans e2, f3.trans e3⟩
  · obtain ⟨y, rfl⟩ := h1
    exact h2
  · obtain ⟨y, rfl, e1, e2⟩ := h1
    obtain ⟨z, rfl, f1, f2⟩ := h2
    exact ⟨z, rfl, f1.trans e1, f2.trans e2⟩

theorem NtfnSpecKeepA.refl (σ : State Unit) : NtfnSpecKeepA σ σ := fun _ => Or.inl rfl

theorem NtfnSpecKeepA.trans {σ1 σ2 σ3 : State Unit} (h1 : NtfnSpecKeepA σ1 σ2) (h2 : NtfnSpecKeepA σ2 σ3) :
    NtfnSpecKeepA σ1 σ3 := fun p => by
  rcases h1 p with e1 | ⟨a, b, ha, hb, k1⟩ <;> rcases h2 p with e2 | ⟨c, d, hc, hd, k2⟩
  · exact Or.inl (e2.trans e1)
  · exact Or.inr ⟨c, d, e1.symm.trans hc, hd, k2⟩
  · exact Or.inr ⟨a, b, ha, e2.trans hb, k1⟩
  · rw [hb] at hc; cases hc
    exact Or.inr ⟨a, d, ha, hd, k1.trans k2⟩

/-- One object replaced. -/
theorem NtfnSpecKeepA.of_upd {σ σ' : State Unit} {q : ObjRef} {o o' : KernelObject} (hq : σ.kheap q = some o)
    (h : σ'.kheap = Function.update σ.kheap q (some o')) (k : NtfnObjKeepA o o') : NtfnSpecKeepA σ σ' := fun p => by
  by_cases e : p = q
  · subst e
    exact Or.inr ⟨o, o', hq, by rw [h, Function.update_self], k⟩
  · exact Or.inl (by rw [h, Function.update_of_ne e])

namespace NtfnSpecKeepA
variable {σ σ' : State Unit} (H : NtfnSpecKeepA σ σ')
include H

theorem tcb {p : ObjRef} {x : Tcb} (h : σ.kheap p = some (.tcb x)) :
    ∃ y, σ'.kheap p = some (.tcb y) ∧ y.tcbMcpriority = x.tcbMcpriority ∧ y.tcbYieldTo = x.tcbYieldTo ∧
      y.tcbFlags = x.tcbFlags := by
  rcases H p with e | ⟨o, o', e1, e2, k⟩
  · exact ⟨x, e.trans h, rfl, rfl, rfl⟩
  · rw [h] at e1; cases e1
    obtain ⟨y, rfl, k1, k2, k3⟩ := k
    exact ⟨y, e2, k1, k2, k3⟩

theorem sc {p : ObjRef} {x : SchedContext} {n : Nat} (h : σ.kheap p = some (.schedContext x n)) :
    ∃ y, σ'.kheap p = some (.schedContext y n) ∧ y.scReplies = x.scReplies ∧ y.scYieldFrom = x.scYieldFrom := by
  rcases H p with e | ⟨o, o', e1, e2, k⟩
  · exact ⟨x, e.trans h, rfl, rfl⟩
  · rw [h] at e1; cases e1
    obtain ⟨y, rfl, k1, k2⟩ := k
    exact ⟨y, e2, k1, k2⟩

theorem sc_back {p : ObjRef} {y : SchedContext} {n : Nat} (h : σ'.kheap p = some (.schedContext y n)) :
    ∃ x, σ.kheap p = some (.schedContext x n) ∧ y.scReplies = x.scReplies ∧ y.scYieldFrom = x.scYieldFrom := by
  rcases H p with e | ⟨o, o', e1, e2, k⟩
  · exact ⟨y, e.symm.trans h, rfl, rfl⟩
  · rw [h] at e2; cases e2
    cases o <;> simp only [NtfnObjKeepA] at k
    · obtain ⟨z, e, -⟩ := k; cases e
    · obtain ⟨z, e⟩ := k; cases e
    · obtain ⟨z, e, k1, k2⟩ := k
      cases e
      exact ⟨_, e1, k1, k2⟩

theorem reply_back {p : ObjRef} {r : Reply} (h : σ'.kheap p = some (.reply r)) : σ.kheap p = some (.reply r) := by
  rcases H p with e | ⟨o, o', -, e2, k⟩
  · exact e.symm.trans h
  · rw [h] at e2; cases e2
    cases o <;> simp only [NtfnObjKeepA] at k
    · obtain ⟨z, e, -⟩ := k; cases e
    · obtain ⟨z, e⟩ := k; cases e
    · obtain ⟨z, e, -⟩ := k; cases e

end NtfnSpecKeepA

/-- `mcp` across a finaliser step. -/
theorem Sched.McpRelA.ntfnFr {T : Set U64} {m : McState} {mem mem' : U64 → U64} {σ σ' : State Unit}
    (h : McpRelA T m mem σ) (H : NtfnSpecKeepA σ σ')
    (hm : ∀ t ∈ T, mem' (mcpA t) = mem (mcpA t) ∧ mem' (flagsA t) = mem (flagsA t)) : McpRelA T m mem' σ' := by
  intro t ht
  obtain ⟨x, hx, e, hf⟩ := h t ht
  obtain ⟨y, hy, k, -, kf⟩ := H.tcb hx
  exact ⟨y, hy, by rw [(hm t ht).1, k]; exact e, fun g => (hf g).keep (hm t ht).2 kf⟩

/-- `yieldRel` across a finaliser step. -/
theorem Sched.YieldRelA.ntfnFr {T C : Set U64} {m : McState} {mem mem' : U64 → U64} {σ σ' : State Unit}
    (h : YieldRelA T C m mem σ) (H : NtfnSpecKeepA σ σ') (hm : ∀ t ∈ T, mem' (yieldA t) = mem (yieldA t)) :
    YieldRelA T C m mem' σ' := by
  refine ⟨fun t ht => ?_, fun t ht h0 => ?_, fun c hc y n hk p hp => ?_⟩
  · obtain ⟨x, hx, e⟩ := h.tcb t ht
    obtain ⟨y, hy, -, k, -⟩ := H.tcb hx
    exact ⟨y, hy, by rw [hm t ht, k]; exact e⟩
  · rw [hm t ht] at h0 ⊢
    obtain ⟨hc, y, n, hy, e⟩ := h.toSc t ht h0
    obtain ⟨z, hz, -, k⟩ := H.sc hy
    exact ⟨hc, z, n, hz, k.trans e⟩
  · obtain ⟨x, hx, -, k⟩ := H.sc_back hk
    obtain ⟨t, ht, e1, e2⟩ := h.frm c hc x n hx p (k.symm.trans hp)
    exact ⟨t, ht, e1, (hm t ht).trans e2⟩

/-- The reply stacks across a finaliser step. -/
theorem Endp.ReplyStackRelA.ntfnFr {R C : Set U64} {mem mem' : U64 → U64} {σ σ' : State Unit}
    {scRef : U64 → ObjRef} {stack : U64 → List U64} (h : ReplyStackRelA mem R C σ scRef stack)
    (H : NtfnSpecKeepA σ σ')
    (hm : ∀ r ∈ R, mem' (rNextA r) = mem (rNextA r) ∧ mem' (rPrevA r) = mem (rPrevA r)) :
    ReplyStackRelA mem' R C σ' scRef stack :=
  h.frame hm
    (fun _ _ _ n hk => by
      obtain ⟨y, hy, k, -⟩ := H.sc hk
      exact ⟨y, n, hy, k⟩)
    (fun _ _ x hk => ⟨x, H.reply_back hk, rfl⟩)

/-- The bound-TCB unlink (`irqUnbindNotificationTcb_someA`'s successor) is such a step. -/
theorem NtfnSpecKeepA.unbindTcb {σ : State Unit} {n t : ObjRef} {x : Notification} {y : Tcb}
    (hk : σ.kheap n = some (.notification x)) (ht : σ.kheap t = some (.tcb y)) :
    NtfnSpecKeepA σ (updKSc (updKSc σ n (.notification { x with ntfnBoundTcb := none }))
      t (.tcb { y with tcbBoundNotification := none })) := by
  have hne : t ≠ n := by
    intro e
    rw [e, hk] at ht
    cases ht
  refine NtfnSpecKeepA.trans (σ2 := updKSc σ n (.notification { x with ntfnBoundTcb := none }))
    (NtfnSpecKeepA.of_upd hk rfl ⟨_, rfl⟩)
    (NtfnSpecKeepA.of_upd (q := t) (o := .tcb y) ?_ rfl ⟨_, rfl, rfl, rfl, rfl⟩)
  rw [updKSc_kheap, Function.update_of_ne hne]
  exact ht

end Fl4ProofsA64.P3
