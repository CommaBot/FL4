/-
P4 (DESIGN.md §9), S3a-T, AArch64: **the Reply prefix leaves endpoint objects alone** (`EpIff`). The timeout fault of a
replied-to thread is sent at the end of `doReplyTransfer`, after `replyRemove`, the message transfer, and the
caller's state change; whether the thread's handler endpoint then has a waiting receiver is a fact about that later
state, and it is read off the entry state through `EpIff σ σ1` (`σ.kheap q` is an endpoint `e` iff `σ1.kheap q` is).

`EpOp m` (every outcome of `m` is an `EpIff` step) is closed under bind, `when`, and the primitive writes (a thread,
Reply object or scheduling-context write never touches an endpoint). No [J]/[P]/[W] premises.
-/
import Fl4Proofs.P4.AcIpcTmo
import Fl4Proofs.P4.AcVfhSpecA

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {σ σ' σ'' : State Z}

/-- The endpoint objects of two states are the same. -/
def EpIff (σ σ' : State Z) : Prop := ∀ q e, σ.kheap q = some (.endpoint e) ↔ σ'.kheap q = some (.endpoint e)

theorem EpIff.refl (σ : State Z) : EpIff σ σ := fun _ _ => Iff.rfl

theorem EpIff.trans (h1 : EpIff σ σ') (h2 : EpIff σ' σ'') : EpIff σ σ'' := fun q e => (h1 q e).trans (h2 q e)

/-- Writing a non-endpoint object with a non-endpoint object. -/
theorem EpIff.of_upd {q : ObjRef} {old new : KernelObject} (hold : σ.kheap q = some old)
    (ho : ∀ e, old ≠ .endpoint e) (hn : ∀ e, new ≠ .endpoint e) : EpIff σ (updHeap σ q new) := by
  intro q' e
  by_cases h : q' = q
  · subst h
    rw [hold, updHeap_eq]
    exact ⟨fun h => absurd (Option.some.inj h) (ho e), fun h => absurd (Option.some.inj h) (hn e)⟩
  · rw [updHeap_ne h]

theorem EpIff.of_frameC (f : FrameC σ σ') : EpIff σ σ' := by
  intro q e
  rcases f.kheap q with h | ⟨sc, n, sc', a, b, _⟩
  · rw [h]
  · rw [a, b]
    exact ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩

theorem EpIff.of_xfer {recv : ObjRef} {B : Set ObjRef} (x : XferA recv B σ σ') : EpIff σ σ' := by
  intro q e
  rcases x.heap with h | ⟨t, regs, hk, h⟩
  · rw [h]
  · rw [h]
    by_cases hq : q = recv
    · subst hq
      rw [hk, Function.update_self]
      exact ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩
    · rw [Function.update_of_ne hq]

/-- Every outcome of `m` is an `EpIff` step. -/
def EpOp {α : Type} (m : SMonad Z α) : Prop := ∀ σ, ∀ x ∈ (m σ).1, EpIff σ x.2

variable {α β : Type}

theorem EpOp.pure (a : α) : EpOp (Pure.pure a : SMonad Z α) := fun σ x hx => by
  rw [(Prod.mk.inj (pure_mem hx)).2]
  exact EpIff.refl _

theorem EpOp.bind {m : SMonad Z α} {f : α → SMonad Z β} (hm : EpOp m) (hf : ∀ a, EpOp (f a)) :
    EpOp (m >>= f) := fun σ x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact (hm σ y hy).trans (hf y.1 y.2 x hx')

theorem EpOp.of_ro {m : SMonad Z α} [h : IsRO m] : EpOp m := fun σ x hx => by
  rw [h.ro σ x hx]
  exact EpIff.refl _

theorem EpOp.of_fc {m : SMonad Z α} [h : IsFC m] : EpOp m := fun σ x hx => EpIff.of_frameC (h.fc σ x hx)

theorem EpOp.when {c : Prop} {d : Decidable c} {m : SMonad Z Unit} (h : EpOp m) :
    EpOp (@NonDet.when _ c d m) := fun σ x hx => by
  rcases when_memS hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · exact h σ x hx
  · rw [(Prod.mk.inj hx).2]
    exact EpIff.refl _

theorem EpOp.ite {c : Prop} {d : Decidable c} {m1 m2 : SMonad Z α} (h1 : EpOp m1) (h2 : EpOp m2) :
    EpOp (@ite _ c d m1 m2) := by
  by_cases hc : c
  · simp only [hc, if_true]; exact h1
  · simp only [hc, if_false]; exact h2

theorem epOp_threadSet (f : Tcb → Tcb) (t : ObjRef) : EpOp (threadSet f t : SMonad Z Unit) := fun σ x hx => by
  obtain ⟨t', hk, e⟩ := threadSet_memT hx
  rw [e]
  exact EpIff.of_upd hk (fun _ e => by cases e) (fun _ e => by cases e)

theorem epOp_setThreadState (t : ObjRef) (st : ThreadState) : EpOp (setThreadState t st : SMonad Z Unit) := by
  unfold setThreadState
  exact EpOp.bind (epOp_threadSet _ _) fun _ => EpOp.of_fc

theorem epOp_setReplyObjRef (u : (Option ObjRef → Option ObjRef) → Reply → Reply) (r : ObjRef) (new : Option ObjRef) :
    EpOp (setReplyObjRef u r new : SMonad Z Unit) := fun σ x hx => by
  obtain ⟨n, hk, e⟩ := setReplyRef_mem u hx
  rw [e]
  exact EpIff.of_upd hk (fun _ e => by cases e) (fun _ e => by cases e)

theorem epOp_updateSchedContext (q : ObjRef) (f : SchedContext → SchedContext) :
    EpOp (updateSchedContext q f : SMonad Z Unit) := fun σ x hx => by
  obtain ⟨s, n, hk, e⟩ := updateSchedContext_mem hx
  rw [e]
  exact EpIff.of_upd hk (fun _ e => by cases e) (fun _ e => by cases e)

theorem epOp_getReply (r : ObjRef) : EpOp (getReply r : SMonad Z Reply) := fun σ x hx => by
  rw [(getSimpleKo_reply hx).2]
  exact EpIff.refl _

theorem EpOp.assert (c : Prop) : EpOp (NonDet.assert c : SMonad Z Unit) := EpOp.of_ro

theorem epOp_liftSc {γ : Type} (f : SchedContext → γ) (p : ObjRef) :
    EpOp (NonDet.liftM f (getSchedContext p) : SMonad Z γ) := by
  unfold NonDet.liftM
  exact EpOp.bind EpOp.of_ro fun _ => EpOp.pure _

theorem epOp_replyUnlinkTcb (t r : ObjRef) : EpOp (replyUnlinkTcb t r : SMonad Z Unit) := by
  unfold replyUnlinkTcb
  exact EpOp.bind (epOp_getReply _) fun _ => EpOp.bind (EpOp.assert _) fun _ => EpOp.bind EpOp.of_fc fun _ =>
    EpOp.bind (EpOp.assert _) fun _ => EpOp.bind (epOp_setReplyObjRef _ _ _) fun _ => epOp_setThreadState _ _

theorem epOp_replyUnlinkSc (sc r : ObjRef) : EpOp (replyUnlinkSc sc r : SMonad Z Unit) := by
  unfold replyUnlinkSc
  refine EpOp.bind (epOp_liftSc (Z := Z) _ _) fun scReplies => ?_
  refine EpOp.bind (epOp_getReply _) fun reply => ?_
  refine EpOp.ite ?_ ?_
  · refine EpOp.bind (EpOp.assert _) fun _ => EpOp.bind (epOp_updateSchedContext _ _) fun _ => ?_
    dsimp only
    cases scReplies.tail with
    | nil => exact epOp_setReplyObjRef _ _ _
    | cons r' _ => exact EpOp.bind (epOp_setReplyObjRef _ _ _) fun _ => epOp_setReplyObjRef _ _ _
  · exact EpOp.bind (EpOp.assert _) fun _ => epOp_updateSchedContext _ _

theorem epOp_schedContextDonate (sc t : ObjRef) : EpOp (schedContextDonate sc t : SMonad Z Unit) := by
  unfold schedContextDonate
  refine EpOp.bind EpOp.of_ro fun fromOpt => ?_
  refine EpOp.bind (EpOp.when ?_) fun _ => EpOp.bind (epOp_updateSchedContext _ _) fun _ =>
    epOp_threadSet _ _
  exact EpOp.bind EpOp.of_ro fun _ => EpOp.bind EpOp.of_fc fun _ => EpOp.bind EpOp.of_fc fun _ =>
    EpOp.bind (epOp_threadSet _ _) fun _ => EpOp.of_fc

theorem epOp_replyRemove (c r : ObjRef) : EpOp (Fl4Spec.replyRemove c r : SMonad Z Unit) := by
  unfold Fl4Spec.replyRemove
  refine EpOp.bind (epOp_getReply _) fun reply => EpOp.bind (EpOp.assert _) fun _ =>
    EpOp.bind EpOp.of_ro fun rScOpt => ?_
  dsimp only
  cases rScOpt with
  | none => exact epOp_replyUnlinkTcb _ _
  | some scPtr =>
    exact EpOp.bind (epOp_liftSc (Z := Z) _ _) fun replies => EpOp.bind EpOp.of_ro fun callerSc =>
      EpOp.bind (epOp_replyUnlinkSc _ _) fun _ => EpOp.bind (EpOp.when (epOp_schedContextDonate _ _)) fun _ =>
        epOp_replyUnlinkTcb _ _


/-! ### Other threads keep their state and IPC-buffer fields -/

/-- Threads other than `c` keep their state and IPC buffer address, and their IPC-buffer frame cap up to an Untyped cap
becoming another Untyped cap (the receivers waiting at a handler endpoint stay what they are). -/
def TcbKeep (c : ObjRef) (σ σ' : State Z) : Prop :=
  ∀ q t, q ≠ c → σ.kheap q = some (.tcb t) → ∃ t', σ'.kheap q = some (.tcb t') ∧ t'.tcbState = t.tcbState ∧
    t'.tcbIpcBuffer = t.tcbIpcBuffer ∧ (t'.tcbIpcframe = t.tcbIpcframe ∨
      (isUntypedCap t.tcbIpcframe = true ∧ isUntypedCap t'.tcbIpcframe = true))

theorem TcbKeep.refl (c : ObjRef) (σ : State Z) : TcbKeep c σ σ := fun _ t _ h => ⟨t, h, rfl, rfl, Or.inl rfl⟩

theorem TcbKeep.trans {c : ObjRef} (h1 : TcbKeep c σ σ') (h2 : TcbKeep c σ' σ'') : TcbKeep c σ σ'' :=
  fun q t hq hk => by
    obtain ⟨t1, k1, a1, b1, c1⟩ := h1 q t hq hk
    obtain ⟨t2, k2, a2, b2, c2⟩ := h2 q t1 hq k1
    refine ⟨t2, k2, a2.trans a1, b2.trans b1, ?_⟩
    rcases c1 with c1 | ⟨c1, g1⟩
    · rw [← c1]; exact c2
    · rcases c2 with c2 | ⟨_, g2⟩
      · exact Or.inr ⟨c1, c2 ▸ g1⟩
      · exact Or.inr ⟨c1, g2⟩

theorem TcbKeep.of_frameC {c : ObjRef} (f : FrameC σ σ') : TcbKeep c σ σ' :=
  fun _ t _ h => ⟨t, f.keep_obj h (fun _ _ e => by cases e), rfl, rfl, Or.inl rfl⟩

theorem TcbKeep.of_xfer {c : ObjRef} {B : Set ObjRef} (x : XferA c B σ σ') : TcbKeep c σ σ' := by
  intro q t hq hk
  refine ⟨t, ?_, rfl, rfl, Or.inl rfl⟩
  rcases x.heap with h | ⟨t0, regs, _, h⟩
  · rw [h]; exact hk
  · rw [h, Function.update_of_ne hq]; exact hk

/-- A write to `c` itself, or to a non-thread object with a non-thread object. -/
theorem TcbKeep.of_upd {c q : ObjRef} {new : KernelObject} (h : q = c ∨ ((∀ t, σ.kheap q ≠ some (.tcb t)) ∧
    ∀ t, new ≠ .tcb t)) : TcbKeep c σ (updHeap σ q new) := by
  intro q' t hq' hk
  refine ⟨t, ?_, rfl, rfl, Or.inl rfl⟩
  by_cases e : q' = q
  · subst e
    rcases h with h | ⟨h1, _⟩
    · exact absurd h hq'
    · exact absurd hk (h1 t)
  · rw [updHeap_ne e]; exact hk

/-- A thread write that keeps the three fields. -/
theorem TcbKeep.of_upd_tcb {c q : ObjRef} {t0 : Tcb} (hk0 : σ.kheap q = some (.tcb t0)) {t1 : Tcb}
    (h : t1.tcbState = t0.tcbState ∧ t1.tcbIpcBuffer = t0.tcbIpcBuffer ∧ t1.tcbIpcframe = t0.tcbIpcframe) :
    TcbKeep c σ (updHeap σ q (.tcb t1)) := by
  intro q' t hq' hk
  by_cases e : q' = q
  · subst e
    rw [hk0] at hk
    cases hk
    exact ⟨t1, updHeap_eq _ _, h.1, h.2.1, Or.inl h.2.2⟩
  · exact ⟨t, by rw [updHeap_ne e]; exact hk, rfl, rfl, Or.inl rfl⟩

/-- Every outcome of `m` is a `TcbKeep c` step. -/
def TkOp (c : ObjRef) {α : Type} (m : SMonad Z α) : Prop := ∀ σ, ∀ x ∈ (m σ).1, TcbKeep c σ x.2

theorem TkOp.bind {c : ObjRef} {m : SMonad Z α} {f : α → SMonad Z β} (hm : TkOp c m) (hf : ∀ a, TkOp c (f a)) :
    TkOp c (m >>= f) := fun σ x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact (hm σ y hy).trans (hf y.1 y.2 x hx')

theorem TkOp.of_ro {c : ObjRef} {m : SMonad Z α} [h : IsRO m] : TkOp c m := fun σ x hx => by
  rw [h.ro σ x hx]
  exact TcbKeep.refl _ _

theorem TkOp.of_fc {c : ObjRef} {m : SMonad Z α} [h : IsFC m] : TkOp c m := fun σ x hx =>
  TcbKeep.of_frameC (h.fc σ x hx)

theorem TkOp.pure {c : ObjRef} (a : α) : TkOp c (Pure.pure a : SMonad Z α) := fun σ x hx => by
  rw [(Prod.mk.inj (pure_mem hx)).2]
  exact TcbKeep.refl _ _

theorem TkOp.when {c : ObjRef} {p : Prop} {d : Decidable p} {m : SMonad Z Unit} (h : TkOp c m) :
    TkOp c (@NonDet.when _ p d m) := fun σ x hx => by
  rcases when_memS hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · exact h σ x hx
  · rw [(Prod.mk.inj hx).2]
    exact TcbKeep.refl _ _

theorem TkOp.ite {c : ObjRef} {p : Prop} {d : Decidable p} {m1 m2 : SMonad Z α} (h1 : TkOp c m1) (h2 : TkOp c m2) :
    TkOp c (@ite _ p d m1 m2) := by
  by_cases hc : p
  · simp only [hc, if_true]; exact h1
  · simp only [hc, if_false]; exact h2

theorem tkOp_threadSet_self (c : ObjRef) (f : Tcb → Tcb) : TkOp c (threadSet f c : SMonad Z Unit) := fun σ x hx => by
  obtain ⟨t', hk, e⟩ := threadSet_memT hx
  rw [e]
  exact TcbKeep.of_upd (Or.inl rfl)

theorem tkOp_threadSet_keep (c t : ObjRef) (f : Tcb → Tcb)
    (hf : ∀ tcb, (f tcb).tcbState = tcb.tcbState ∧ (f tcb).tcbIpcBuffer = tcb.tcbIpcBuffer ∧
      (f tcb).tcbIpcframe = tcb.tcbIpcframe) : TkOp c (threadSet f t : SMonad Z Unit) := fun σ x hx => by
  obtain ⟨t', hk, e⟩ := threadSet_memT hx
  rw [e]
  exact TcbKeep.of_upd_tcb hk (hf t')

theorem tkOp_setThreadState_self (c : ObjRef) (st : ThreadState) : TkOp c (setThreadState c st : SMonad Z Unit) := by
  unfold setThreadState
  exact TkOp.bind (tkOp_threadSet_self _ _) fun _ => TkOp.of_fc

theorem tkOp_setReplyObjRef (c : ObjRef) (u : (Option ObjRef → Option ObjRef) → Reply → Reply) (r : ObjRef)
    (new : Option ObjRef) : TkOp c (setReplyObjRef u r new : SMonad Z Unit) := fun σ x hx => by
  obtain ⟨n, hk, e⟩ := setReplyRef_mem u hx
  rw [e]
  exact TcbKeep.of_upd (Or.inr ⟨fun t e => (by rw [hk] at e; cases e), fun t e => (by cases e)⟩)

theorem tkOp_updateSchedContext (c : ObjRef) (q : ObjRef) (f : SchedContext → SchedContext) :
    TkOp c (updateSchedContext q f : SMonad Z Unit) := fun σ x hx => by
  obtain ⟨s, n, hk, e⟩ := updateSchedContext_mem hx
  rw [e]
  exact TcbKeep.of_upd (Or.inr ⟨fun t e => (by rw [hk] at e; cases e), fun t e => (by cases e)⟩)

theorem tkOp_getReply (c r : ObjRef) : TkOp c (getReply r : SMonad Z Reply) := fun σ x hx => by
  rw [(getSimpleKo_reply hx).2]
  exact TcbKeep.refl _ _

theorem tkOp_liftSc {γ : Type} (c : ObjRef) (f : SchedContext → γ) (p : ObjRef) :
    TkOp c (NonDet.liftM f (getSchedContext p) : SMonad Z γ) := by
  unfold NonDet.liftM
  exact TkOp.bind TkOp.of_ro fun _ => TkOp.pure _

theorem tkOp_replyUnlinkTcb_self (c r : ObjRef) : TkOp c (replyUnlinkTcb c r : SMonad Z Unit) := by
  unfold replyUnlinkTcb
  exact TkOp.bind (tkOp_getReply _ _) fun _ => TkOp.bind TkOp.of_ro fun _ => TkOp.bind TkOp.of_fc fun _ =>
    TkOp.bind TkOp.of_ro fun _ => TkOp.bind (tkOp_setReplyObjRef _ _ _ _) fun _ => tkOp_setThreadState_self _ _

theorem tkOp_replyUnlinkSc (c sc r : ObjRef) : TkOp c (replyUnlinkSc sc r : SMonad Z Unit) := by
  unfold replyUnlinkSc
  refine TkOp.bind (tkOp_liftSc (Z := Z) _ _ _) fun scReplies => ?_
  refine TkOp.bind (tkOp_getReply _ _) fun reply => ?_
  refine TkOp.ite ?_ ?_
  · refine TkOp.bind TkOp.of_ro fun _ => TkOp.bind (tkOp_updateSchedContext _ _ _) fun _ => ?_
    dsimp only
    cases scReplies.tail with
    | nil => exact tkOp_setReplyObjRef _ _ _ _
    | cons r' _ => exact TkOp.bind (tkOp_setReplyObjRef _ _ _ _) fun _ => tkOp_setReplyObjRef _ _ _ _
  · exact TkOp.bind TkOp.of_ro fun _ => tkOp_updateSchedContext _ _ _

theorem tkOp_schedContextDonate (c sc t : ObjRef) : TkOp c (schedContextDonate sc t : SMonad Z Unit) := by
  unfold schedContextDonate
  refine TkOp.bind TkOp.of_ro fun fromOpt => ?_
  refine TkOp.bind (TkOp.when ?_) fun _ => TkOp.bind (tkOp_updateSchedContext _ _ _) fun _ =>
    tkOp_threadSet_keep _ _ _ (fun _ => ⟨rfl, rfl, rfl⟩)
  exact TkOp.bind TkOp.of_ro fun _ => TkOp.bind TkOp.of_fc fun _ => TkOp.bind TkOp.of_fc fun _ =>
    TkOp.bind (tkOp_threadSet_keep _ _ _ (fun _ => ⟨rfl, rfl, rfl⟩)) fun _ => TkOp.of_fc

theorem tkOp_replyRemove (c r : ObjRef) : TkOp c (Fl4Spec.replyRemove c r : SMonad Z Unit) := by
  unfold Fl4Spec.replyRemove
  refine TkOp.bind (tkOp_getReply _ _) fun reply => TkOp.bind TkOp.of_ro fun _ =>
    TkOp.bind TkOp.of_ro fun rScOpt => ?_
  dsimp only
  cases rScOpt with
  | none => exact tkOp_replyUnlinkTcb_self _ _
  | some scPtr =>
    exact TkOp.bind (tkOp_liftSc (Z := Z) _ _ _) fun replies => TkOp.bind TkOp.of_ro fun callerSc =>
      TkOp.bind (tkOp_replyUnlinkSc _ _ _) fun _ => TkOp.bind (TkOp.when (tkOp_schedContextDonate _ _ _)) fun _ =>
        tkOp_replyUnlinkTcb_self _ _

/-- What a reply needs of the state its caller is resumed in, when the caller then gets a timeout fault: its timeout
handler is valid and a receiver waiting at it is a good receiver. -/
def TmoFacts (σ : State Z) (t : Tcb) (fault : Option Fault) : Prop :=
  (isEpCap t.tcbTimeoutHandler = true ∧ ¬(fault.elim false isTimeoutFault = true)) →
    validFaultHandler t.tcbTimeoutHandler ∧
    ∀ ref badge rights, t.tcbTimeoutHandler = .endpointCap ref badge rights →
      ∀ dest q, σ.kheap ref = some (.endpoint (.recvEP (dest :: q))) → ∃ reply td pl,
        σ.kheap dest = some (.tcb td) ∧ td.tcbState = .blockedOnReceive ref reply pl ∧
        td.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0 ∧
        (∀ dev p R mt sz md, td.tcbIpcframe = .archObjectCap (.pageCap dev p R mt sz md) →
          (vmReadOnly ⊆ R → dev = false) ∧ p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)

/-- No timeout fault follows: nothing is needed. -/
theorem TmoFacts.of_no {t : Tcb} {fault : Option Fault}
    (h : ¬(isEpCap t.tcbTimeoutHandler = true) ∨ fault.elim false isTimeoutFault = true) : TmoFacts σ t fault :=
  fun hc => by rcases h with n | n; exact absurd hc.1 n; exact absurd n hc.2

/-- The facts at the entry state carry over to a later state of the reply: endpoints are the same, other threads keep
their state and IPC buffer, and the caller's timeout handler is the same (when it is an endpoint). -/
theorem TmoFacts.transport {c : ObjRef} {tc t9 : Tcb} {fault : Option Fault} {s9 : State Z}
    (H : TmoFacts σ tc fault) (hE : EpIff σ s9) (hK : TcbKeep c σ s9) (htc : σ.kheap c = some (.tcb tc))
    (hnr : ∀ ep r pl, tc.tcbState ≠ .blockedOnReceive ep r pl)
    (hh : isEpCap t9.tcbTimeoutHandler = true → t9.tcbTimeoutHandler = tc.tcbTimeoutHandler) :
    TmoFacts s9 t9 fault := by
  intro ⟨he, hf⟩
  have e := hh he
  obtain ⟨hv, hw⟩ := H ⟨by rw [← e]; exact he, hf⟩
  refine ⟨by rw [e]; exact hv, fun ref badge rights hcap dest q hep => ?_⟩
  rw [e] at hcap
  obtain ⟨reply, td, pl, hd, hst, hal, hnw⟩ := hw ref badge rights hcap dest q ((hE ref _).2 hep)
  have hne : dest ≠ c := by
    intro e'
    rw [e', htc] at hd
    cases hd
    exact hnr _ _ _ hst
  obtain ⟨td', hd', s', b', f'⟩ := hK dest td hne hd
  exact ⟨reply, td', pl, hd', by rw [s']; exact hst, by rw [b']; exact hal,
    fun dev p R mt sz md h => hnw dev p R mt sz md (by
      rcases f' with f' | ⟨_, g⟩
      · rw [← f']; exact h
      · rw [h] at g; simp [isUntypedCap] at g)⟩

/-- The receiver waiting at the caller's timeout handler, at a later state `s9` of the reply: its heap facts there, and its
thread state and IPC-buffer authority at the entry state (`β2`). -/
theorem tmoWait_of {c : ObjRef} {tc : Tcb} {fault : Option Fault} {σ s9 : State Z}
    (H : TmoFacts σ tc fault) (hE : EpIff σ s9) (hK : TcbKeep c σ s9) (htc : σ.kheap c = some (.tcb tc))
    (hnr : ∀ ep r pl, tc.tcbState ≠ .blockedOnReceive ep r pl)
    (hc : isEpCap tc.tcbTimeoutHandler = true ∧ ¬(fault.elim false isTimeoutFault = true))
    {ref : ObjRef} {badge : Badge} {rights : CapRights} (hcap : tc.tcbTimeoutHandler = .endpointCap ref badge rights)
    {dest : ObjRef} {q : List ObjRef} (hep : s9.kheap ref = some (.endpoint (.recvEP (dest :: q)))) :
    ∃ reply td pl, s9.kheap dest = some (.tcb td) ∧ td.tcbState = .blockedOnReceive ref reply pl ∧
      td.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0 ∧
      (∀ dev p R mt sz md, td.tcbIpcframe = .archObjectCap (.pageCap dev p R mt sz md) →
        (vmReadOnly ⊆ R → dev = false) ∧ p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64) ∧
      (∃ a, tcbStates σ dest = some a ∧ canReceiveIpc a) ∧
      (∀ a, a ∈ authIpcBuffers s9 dest → a ∈ authIpcBuffers σ dest) ∧ c ≠ dest := by
  obtain ⟨_, hw⟩ := H hc
  obtain ⟨reply, td, pl, hd0, hst, hal, hnw⟩ := hw ref badge rights hcap dest q ((hE ref _).2 hep)
  have hne : dest ≠ c := by
    intro e'
    rw [e', htc] at hd0
    cases hd0
    exact hnr _ _ _ hst
  obtain ⟨td', hd', s', b', f'⟩ := hK dest td hne hd0
  refine ⟨reply, td', pl, hd', by rw [s']; exact hst, by rw [b']; exact hal,
    fun dev p R mt sz md h => hnw dev p R mt sz md (by
      rcases f' with f' | ⟨_, g⟩
      · rw [← f']; exact h
      · rw [h] at g; simp [isUntypedCap] at g),
    ⟨td.tcbState, by unfold tcbStates tcbOf; rw [hd0]; rfl, by rw [hst]; exact trivial⟩, ?_, Ne.symm hne⟩
  intro a ha
  unfold authIpcBuffers tcbOf at ha ⊢
  rw [hd'] at ha
  rw [hd0]
  simp only at ha ⊢
  rcases f' with f' | ⟨g0, g1⟩
  · rw [f', b'] at ha
    exact ha
  · revert ha g1
    cases h : td'.tcbIpcframe <;> simp [isUntypedCap]

end

end Fl4Proofs.P4
