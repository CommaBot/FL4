/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I4: what the guarded refill unblock check keeps** (needed by the receive side,
where the check runs before the donation): it rewrites only the refills of its context (`scTcb`, `scReplies` and every other
object stay), and keeps the current thread and the scheduler action. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfRefillUnblockX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-- Every outcome rewrites the context at `p` only, keeping its thread and reply stack. -/
def XrdK {α : Type} (p : ObjRef) (m : SMonad DetExt α) : Prop :=
  ∀ (σ : State DetExt) sc n, σ.kheap p = some (.schedContext sc n) → ∀ x ∈ (m σ).1,
    ∃ sc', x.2 = updK σ p (.schedContext sc' n) ∧ sc'.scTcb = sc.scTcb ∧ sc'.scReplies = sc.scReplies

theorem XrdK.ofState {α : Type} {p : ObjRef} {m : SMonad DetExt α} (h : ∀ σ sc n, σ.kheap p = some (.schedContext sc n) →
    ∀ x ∈ (m σ).1, x.2 = σ) : XrdK p m := fun σ sc n hk x hx =>
  ⟨sc, by rw [h σ sc n hk x hx]; exact (updK_same hk).symm, rfl, rfl⟩

theorem XrdK.bind {α β : Type} {p : ObjRef} {m : SMonad DetExt α} {f : α → SMonad DetExt β} (hm : XrdK p m) (hf : ∀ a, XrdK p (f a)) :
    XrdK p (m >>= f) := fun σ sc n hk x hx => by
  obtain ⟨y, hy, hx2⟩ := bind_mem hx
  obtain ⟨c1, e1, a1, b1⟩ := hm σ sc n hk y hy
  obtain ⟨c2, e2, a2, b2⟩ := hf y.1 y.2 c1 n (by rw [e1]; exact updK_self_sc σ p c1 n) x hx2
  exact ⟨c2, by rw [e2, e1, updK_updK_sc], a2.trans a1, b2.trans b1⟩

theorem XrdK.update (p : ObjRef) (f : SchedContext → SchedContext) (h : ∀ c, (f c).scTcb = c.scTcb ∧ (f c).scReplies = c.scReplies) :
    XrdK p (updateSchedContext p f : SMonad DetExt Unit) := fun σ sc n hk x hx => by
  rw [xsc_updSc f hk] at hx
  have e : x = ((), updK σ p (.schedContext (f sc) n)) := Set.mem_singleton_iff.mp hx
  exact ⟨f sc, by rw [e], (h sc).1, (h sc).2⟩

theorem XrdK.whileLoop {α : Type} {p : ObjRef} {cnd : α → State DetExt → Prop} {B : α → SMonad DetExt α} (hB : ∀ a, XrdK p (B a))
    (a0 : α) : XrdK p (NonDet.whileLoop cnd B a0) := fun σ sc n hk x hx => by
  have key : ∀ r0 s0 x, NonDet.WhileResults cnd B r0 s0 x → ∀ sc, s0.kheap p = some (.schedContext sc n) →
      ∃ sc', x.2 = updK s0 p (.schedContext sc' n) ∧ sc'.scTcb = sc.scTcb ∧ sc'.scReplies = sc.scReplies := by
    intro r0 s0 x hw
    induction hw with
    | done _ => intro sc hk; exact ⟨sc, (updK_same hk).symm, rfl, rfl⟩
    | @step r s r' s' x2 _ hb _ ih =>
      intro sc hk
      obtain ⟨c1, e1, a1, b1⟩ := hB r s sc n hk (r', s') hb
      have e1' : s' = updK s p (.schedContext c1 n) := e1
      subst e1'
      obtain ⟨c2, e2, a2, b2⟩ := ih c1 (updK_self_sc s p c1 n)
      exact ⟨c2, by rw [e2, updK_updK_sc], a2.trans a1, b2.trans b1⟩
  exact key a0 σ x hx sc hk

theorem xrd_updHd (p : ObjRef) (f : Refill → Refill) : XrdK p (updateRefillHd p f : SMonad DetExt Unit) := by
  unfold updateRefillHd
  exact XrdK.update p _ fun _ => ⟨rfl, rfl⟩

theorem xrd_popHead (p : ObjRef) : XrdK p (refillPopHead p : SMonad DetExt Refill) := by
  unfold refillPopHead
  refine XrdK.bind (XrdK.ofState fun σ sc n _ x hx => ?_) fun _ =>
    XrdK.bind (XrdK.update p _ fun _ => ⟨rfl, rfl⟩) fun _ => XrdK.ofState fun σ _ _ _ x hx => ?_
  · exact (getsThe_mem' hx).2
  · have e : x = (_, σ) := hx
    rw [e]

theorem xrd_overlapLoop (p : ObjRef) : XrdK p (refillHeadOverlappingLoop p : SMonad DetExt Unit) := by
  unfold refillHeadOverlappingLoop
  refine XrdK.whileLoop (fun _ => ?_) ()
  unfold mergeOverlappingRefills
  exact XrdK.bind (xrd_popHead p) fun _ => xrd_updHd p _

/-- What one run of the guarded check keeps. -/
structure XrdKeep (p : ObjRef) (c : SchedContext) (n : Nat) (σ σ' : State DetExt) : Prop where
  other : ∀ q, q ≠ p → σ'.kheap q = σ.kheap q
  ctx : ∃ c', σ'.kheap p = some (.schedContext c' n) ∧ c'.scTcb = c.scTcb ∧ c'.scReplies = c.scReplies
  act : σ'.schedulerAction = σ.schedulerAction
  cur : σ'.curThread = σ.curThread

theorem xrd_unblock_keep {σ : State DetExt} {p : ObjRef} {c : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext c n))
    {z : Unit × State DetExt} (hz : z ∈ ((refillUnblockCheck p : SMonad DetExt Unit) σ).1) : XrdKeep p c n σ z.2 := by
  have idle : XrdKeep p c n σ σ := ⟨fun _ _ => rfl, ⟨c, hk, rfl, rfl⟩, rfl, rfl⟩
  unfold refillUnblockCheck at hz
  obtain ⟨r1, hr1, h4⟩ := bind_mem hz
  have er1 : r1 = (decide (c.scPeriod = 0), σ) := by
    unfold isRoundRobin at hr1; rw [nd_bind_one (xsc_getSc hk)] at hr1; exact Set.mem_singleton_iff.mp hr1
  rw [er1] at h4
  obtain ⟨r2, hr2, h5⟩ := bind_mem h4
  have hr2b := (getsThe_mem' (show r2 ∈ ((NonDet.getsThe (readScRefillReady p) : SMonad DetExt Bool) σ).1 from hr2)).2
  rw [hr2b] at h5
  dsimp only at h5
  rcases when_memS h5 with ⟨-, hb3⟩ | ⟨-, e⟩
  swap
  · rw [e]; exact idle
  obtain ⟨a4, ha4, h6⟩ := bind_mem hb3
  have e4 : a4 = (σ.curTime, σ) := ha4
  rw [e4] at h6
  dsimp only at h6
  obtain ⟨u, hu, h7⟩ := bind_mem h6
  obtain ⟨c1, eu, a1, b1⟩ := xrd_updHd p _ σ c n hk u hu
  obtain ⟨m, hm, h8⟩ := bind_mem h7
  have em : m = ((), { u.2 with reprogramTimer := true }) := hm
  rw [em] at h8
  dsimp only at h8
  have hk1 : ({ u.2 with reprogramTimer := true } : State DetExt).kheap p = some (.schedContext c1 n) := by rw [eu]; simp [updK]
  obtain ⟨c2, ez, a2, b2⟩ := xrd_overlapLoop p _ c1 n hk1 z h8
  rw [ez, eu]
  exact ⟨fun q hq => by
      show Function.update (Function.update σ.kheap p _) p _ q = _
      rw [Function.update_of_ne hq, Function.update_of_ne hq],
    ⟨c2, updK_self_sc _ _ _ _, a2.trans a1, b2.trans b1⟩, rfl, rfl⟩

theorem xrd_ifCond_keep {σ : State DetExt} {p : ObjRef} {c : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext c n))
    (active asst : Option Bool) {z : Unit × State DetExt}
    (hz : z ∈ ((ifCondRefillUnblockCheck (some p) active asst : SMonad DetExt Unit) σ).1) : XrdKeep p c n σ z.2 := by
  have idle : XrdKeep p c n σ σ := ⟨fun _ _ => rfl, ⟨c, hk, rfl, rfl⟩, rfl, rfl⟩
  unfold ifCondRefillUnblockCheck NonDet.maybeM at hz
  obtain ⟨a1, ha1, h1⟩ := bind_mem hz
  have e1 : a1 = (c, σ) := by rw [xsc_getSc hk] at ha1; exact Set.mem_singleton_iff.mp ha1
  rw [e1] at h1
  obtain ⟨a2, ha2, h2⟩ := bind_mem h1
  have e2 : a2 = (σ.curSc, σ) := ha2
  rw [e2] at h2
  obtain ⟨a3, ha3, h3⟩ := bind_mem h2
  rw [pure_mem ha3] at h3
  dsimp only at h3
  rcases when_memS h3 with ⟨-, hb⟩ | ⟨-, e⟩
  · rcases when_memS hb with ⟨-, hb'⟩ | ⟨-, e⟩
    · exact xrd_unblock_keep hk hb'
    · rw [e]; exact idle
  · rw [e]; exact idle

end

end Fl4Proofs.P4
