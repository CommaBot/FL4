/-
P3 (AArch64, delete hooks W3): **the spec side of the Endpoint finaliser frames**. `EpSpecKeepA σ σ'` records what the
steps of `cancel_all_ipc` keep of the objects the other relations read: notifications are unchanged; an endpoint stays an
endpoint; a reply keeps its SC; a TCB keeps its arch, fault, bound notification, priority, MCP, yield-to and IPC buffer
fields, its state unchanged or (never from `blockedOnNotification`) `restart` / `inactive`; an SC keeps its reply stack
and yield-from link. Frames of `mcp`, `yieldRel` and the reply stacks from it. No named premise. New module.
-/
import Fl4ProofsA64.P3.DelNtfnFrameA
import Fl4ProofsA64.P3.SigTcbKeepA
import Fl4ProofsA64.P3.NtfnSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Sched Fl4SpecA64

/-- What a step of the endpoint loop keeps of one TCB. -/
structure EpKeepTcbA (x y : Tcb) : Prop where
  arch : y.tcbArch = x.tcbArch
  fault : y.tcbFault = x.tcbFault
  bound : y.tcbBoundNotification = x.tcbBoundNotification
  prio : y.tcbPriority = x.tcbPriority
  frame : y.tcbIpcframe = x.tcbIpcframe
  buf : y.tcbIpcBuffer = x.tcbIpcBuffer
  mcp : y.tcbMcpriority = x.tcbMcpriority
  flg : y.tcbFlags = x.tcbFlags
  yld : y.tcbYieldTo = x.tcbYieldTo
  st : y.tcbState = x.tcbState ∨
    ((∀ n, x.tcbState ≠ .blockedOnNotification n) ∧ ∀ r, x.tcbState ≠ .blockedOnReply r) ∧ (y.tcbState = .restart ∨ y.tcbState = .inactive)

theorem EpKeepTcbA.refl (x : Tcb) : EpKeepTcbA x x := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩

theorem EpKeepTcbA.trans {x y z : Tcb} (h1 : EpKeepTcbA x y) (h2 : EpKeepTcbA y z) : EpKeepTcbA x z := by
  refine ⟨h2.arch.trans h1.arch, h2.fault.trans h1.fault, h2.bound.trans h1.bound, h2.prio.trans h1.prio,
    h2.frame.trans h1.frame, h2.buf.trans h1.buf, h2.mcp.trans h1.mcp, h2.flg.trans h1.flg, h2.yld.trans h1.yld, ?_⟩
  rcases h1.st with e1 | ⟨n1, e1⟩ <;> rcases h2.st with e2 | ⟨n2, e2⟩
  · exact Or.inl (e2.trans e1)
  · exact Or.inr ⟨⟨fun n h => n2.1 n (e1.trans h), fun r h => n2.2 r (e1.trans h)⟩, e2⟩
  · refine Or.inr ⟨n1, ?_⟩
    rw [e2]; exact e1
  · exact Or.inr ⟨n1, e2⟩

/-- One object replaced by another that agrees on what the framed relations read. -/
def EpObjKeepA : KernelObject → KernelObject → Prop
  | .endpoint _, o' => ∃ y, o' = .endpoint y
  | .reply x, o' => ∃ y, o' = .reply y ∧ y.replySc = x.replySc
  | .tcb x, o' => ∃ y, o' = .tcb y ∧ EpKeepTcbA x y
  | .schedContext x n, o' => ∃ y, o' = .schedContext y n ∧ y.scReplies = x.scReplies ∧ y.scYieldFrom = x.scYieldFrom
  | _, _ => False

/-- Heaps related object by object: unchanged, or replaced as `EpObjKeepA` allows. -/
def EpSpecKeepA (σ σ' : State Unit) : Prop :=
  ∀ p, σ'.kheap p = σ.kheap p ∨ ∃ o o', σ.kheap p = some o ∧ σ'.kheap p = some o' ∧ EpObjKeepA o o'

theorem EpObjKeepA.trans {a b c : KernelObject} (h1 : EpObjKeepA a b) (h2 : EpObjKeepA b c) : EpObjKeepA a c := by
  cases a <;> simp only [EpObjKeepA] at h1 ⊢
  case endpoint =>
    obtain ⟨y, rfl⟩ := h1
    exact h2
  case reply =>
    obtain ⟨y, rfl, e1⟩ := h1
    obtain ⟨z, rfl, f1⟩ := h2
    exact ⟨z, rfl, f1.trans e1⟩
  case tcb =>
    obtain ⟨y, rfl, k1⟩ := h1
    obtain ⟨z, rfl, k2⟩ := h2
    exact ⟨z, rfl, k1.trans k2⟩
  case schedContext =>
    obtain ⟨y, rfl, e1, e2⟩ := h1
    obtain ⟨z, rfl, f1, f2⟩ := h2
    exact ⟨z, rfl, f1.trans e1, f2.trans e2⟩

theorem EpSpecKeepA.refl (σ : State Unit) : EpSpecKeepA σ σ := fun _ => Or.inl rfl

theorem EpSpecKeepA.trans {σ1 σ2 σ3 : State Unit} (h1 : EpSpecKeepA σ1 σ2) (h2 : EpSpecKeepA σ2 σ3) :
    EpSpecKeepA σ1 σ3 := fun p => by
  rcases h1 p with e1 | ⟨a, b, ha, hb, k1⟩ <;> rcases h2 p with e2 | ⟨c, d, hc, hd, k2⟩
  · exact Or.inl (e2.trans e1)
  · exact Or.inr ⟨c, d, e1.symm.trans hc, hd, k2⟩
  · exact Or.inr ⟨a, b, ha, e2.trans hb, k1⟩
  · rw [hb] at hc; cases hc
    exact Or.inr ⟨a, d, ha, hd, k1.trans k2⟩

theorem EpSpecKeepA.of_kheap {σ σ' : State Unit} (h : σ'.kheap = σ.kheap) : EpSpecKeepA σ σ' :=
  fun p => Or.inl (by rw [h])

/-- One object replaced. -/
theorem EpSpecKeepA.of_upd {σ : State Unit} {q : ObjRef} {o o' : KernelObject} (hq : σ.kheap q = some o)
    (k : EpObjKeepA o o') : EpSpecKeepA σ (updK σ q o') := fun p => by
  by_cases e : p = q
  · subst e
    exact Or.inr ⟨o, o', hq, by rw [updK_kheap, Function.update_self], k⟩
  · exact Or.inl (by rw [updK_kheap, Function.update_of_ne e])

/-- A step that changes only sched contexts and keeps their reply stacks and yield-from links. -/
theorem EpSpecKeepA.of_sc {σ σ' : State Unit} (h : NtfnSpecKeepA σ σ') (s : ScOnlyA σ σ') : EpSpecKeepA σ σ' :=
  fun p => by
  rcases h p with e | ⟨o, o', e1, e2, k⟩
  · exact Or.inl e
  · cases o <;> simp only [NtfnObjKeepA] at k
    · exact Or.inl ((s.1 p _ e1 (fun _ _ e => by cases e)).trans e1.symm)
    · exact Or.inl ((s.1 p _ e1 (fun _ _ e => by cases e)).trans e1.symm)
    · obtain ⟨y, rfl, k1, k2⟩ := k
      exact Or.inr ⟨_, _, e1, e2, y, rfl, k1, k2⟩

/-- **`rescheduleRequired` keeps.** -/
theorem rescheduleRequired_epkA {σ : State Unit} {r : Unit × State Unit}
    (h : r ∈ (rescheduleRequired (Z := Unit) σ).1) : EpSpecKeepA σ r.2 :=
  EpSpecKeepA.of_sc (rescheduleRequired_nkA _ _ h) (rescheduleRequired_tkA _ _ h)

/-- **The spec's restart tail keeps.** -/
theorem specRestartTail_epkA {t : ObjRef} {σ : State Unit} {r : Unit × State Unit}
    (h : r ∈ (specRestartTail t σ).1) : EpSpecKeepA σ r.2 :=
  EpSpecKeepA.of_sc (specRestartTail_nkA _ _ _ h) (specRestartTail_tkA _ _ _ h)

namespace EpSpecKeepA
variable {σ σ' : State Unit} (H : EpSpecKeepA σ σ')
include H

theorem ntfn {p : ObjRef} {x : Notification} (h : σ.kheap p = some (.notification x)) :
    σ'.kheap p = some (.notification x) := by
  rcases H p with e | ⟨o, o', e1, -, k⟩
  · exact e.trans h
  · rw [h] at e1; cases e1
    exact k.elim

theorem tcb {p : ObjRef} {x : Tcb} (h : σ.kheap p = some (.tcb x)) :
    ∃ y, σ'.kheap p = some (.tcb y) ∧ EpKeepTcbA x y := by
  rcases H p with e | ⟨o, o', e1, e2, k⟩
  · exact ⟨x, e.trans h, EpKeepTcbA.refl x⟩
  · rw [h] at e1; cases e1
    obtain ⟨y, rfl, k⟩ := k
    exact ⟨y, e2, k⟩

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
    cases o <;> simp only [EpObjKeepA] at k
    case endpoint => obtain ⟨z, e⟩ := k; cases e
    case reply => obtain ⟨z, e, -⟩ := k; cases e
    case tcb => obtain ⟨z, e, -⟩ := k; cases e
    case schedContext =>
      obtain ⟨z, e, k1, k2⟩ := k
      cases e
      exact ⟨_, e1, k1, k2⟩

theorem reply_back {p : ObjRef} {y : Reply} (h : σ'.kheap p = some (.reply y)) :
    ∃ x, σ.kheap p = some (.reply x) ∧ y.replySc = x.replySc := by
  rcases H p with e | ⟨o, o', e1, e2, k⟩
  · exact ⟨y, e.symm.trans h, rfl⟩
  · rw [h] at e2; cases e2
    cases o <;> simp only [EpObjKeepA] at k
    case endpoint => obtain ⟨z, e⟩ := k; cases e
    case tcb => obtain ⟨z, e, -⟩ := k; cases e
    case schedContext => obtain ⟨z, e, -⟩ := k; cases e
    case reply =>
      obtain ⟨z, e, k1⟩ := k
      cases e
      exact ⟨_, e1, k1⟩

end EpSpecKeepA

/-- `mcp` across the endpoint loop. -/
theorem Sched.McpRelA.epFr {T : Set U64} {m : McState} {mem mem' : U64 → U64} {σ σ' : State Unit}
    (h : McpRelA T m mem σ) (H : EpSpecKeepA σ σ')
    (hm : ∀ t ∈ T, mem' (mcpA t) = mem (mcpA t) ∧ mem' (flagsA t) = mem (flagsA t)) : McpRelA T m mem' σ' := by
  intro t ht
  obtain ⟨x, hx, e, hf⟩ := h t ht
  obtain ⟨y, hy, k⟩ := H.tcb hx
  exact ⟨y, hy, by rw [(hm t ht).1, k.mcp]; exact e, fun g => (hf g).keep (hm t ht).2 k.flg⟩

/-- `yieldRel` across the endpoint loop. -/
theorem Sched.YieldRelA.epFr {T C : Set U64} {m : McState} {mem mem' : U64 → U64} {σ σ' : State Unit}
    (h : YieldRelA T C m mem σ) (H : EpSpecKeepA σ σ') (hm : ∀ t ∈ T, mem' (yieldA t) = mem (yieldA t)) :
    YieldRelA T C m mem' σ' := by
  refine ⟨fun t ht => ?_, fun t ht h0 => ?_, fun c hc y n hk p hp => ?_⟩
  · obtain ⟨x, hx, e⟩ := h.tcb t ht
    obtain ⟨y, hy, k⟩ := H.tcb hx
    exact ⟨y, hy, by rw [hm t ht, k.yld]; exact e⟩
  · rw [hm t ht] at h0 ⊢
    obtain ⟨hc, y, n, hy, e⟩ := h.toSc t ht h0
    obtain ⟨z, hz, -, k⟩ := H.sc hy
    exact ⟨hc, z, n, hz, k.trans e⟩
  · obtain ⟨x, hx, -, k⟩ := H.sc_back hk
    obtain ⟨t, ht, e1, e2⟩ := h.frm c hc x n hx p (k.symm.trans hp)
    exact ⟨t, ht, e1, (hm t ht).trans e2⟩

/-- The reply stacks across the endpoint loop. -/
theorem Endp.ReplyStackRelA.epFr {R C : Set U64} {mem mem' : U64 → U64} {σ σ' : State Unit}
    {scRef : U64 → ObjRef} {stack : U64 → List U64} (h : ReplyStackRelA mem R C σ scRef stack)
    (H : EpSpecKeepA σ σ')
    (hm : ∀ r ∈ R, mem' (rNextA r) = mem (rNextA r) ∧ mem' (rPrevA r) = mem (rPrevA r)) :
    ReplyStackRelA mem' R C σ' scRef stack :=
  h.frame hm
    (fun _ _ _ n hk => by
      obtain ⟨y, hy, k, -⟩ := H.sc hk
      exact ⟨y, n, hy, k⟩)
    (fun _ _ _ hk => H.reply_back hk)

end Fl4ProofsA64.P3
