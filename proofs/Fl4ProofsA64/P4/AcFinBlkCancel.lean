/-
P4 (DESIGN.md §9), S2f, AArch64: **`BlkQ` across the cancellation steps** (`P4/AcFinBlk`): the scheduler leaves, the
queue-removing steps `tcbEpDequeue` / `tcbNtfnDequeue` followed by an unblocking thread-state write, and `cancelAllIpc`,
`cancelAllSignals`, `cancelIpc`, `suspend`, `replyRemove` keep `BlkQ`. No `FinK`, no premise.

`BlkX σ t` is `BlkQ σ` for every thread but `t`. `KX t m` keeps it; `KF t m` ends in `BlkQ` (the thread-state write that
unblocks `t`); `KQ m` keeps `BlkQ`.
-/
import Fl4ProofsA64.P4.AcFinBlk
import Fl4ProofsA64.P4.AcFinInvSched

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

/-! ## The scheduler -/

theorem BR.of_frameC {σ σ' : State Unit} (f : FrameC σ σ') : BR σ σ' := by
  have same : ∀ q (o : KernelObject), (∀ s n, o ≠ .schedContext s n) →
      (σ'.kheap q = some o ↔ σ.kheap q = some o) := fun q o ho => by
    have ns : ¬ IsSc o := fun ⟨s, n, e⟩ => ho s n e
    exact ⟨fun hk => f.back hk ns, fun hk => f.fwd hk ns⟩
  exact
  { tcb := fun t x' h => ⟨x', (same t _ (by simp)).1 h, rfl⟩
    ep := fun p y h => ⟨y, (same p _ (by simp)).2 h, rfl⟩
    ntfn := fun p y q h e => ⟨y, (same p _ (by simp)).2 h, e⟩ }

theorem BRL.of_frameC {σ σ' : State Unit} (f : FrameC σ σ') : BRL σ σ' := by
  have same : ∀ q (o : KernelObject), (∀ s n, o ≠ .schedContext s n) →
      (σ'.kheap q = some o ↔ σ.kheap q = some o) := fun q o ho => by
    have ns : ¬ IsSc o := fun ⟨s, n, e⟩ => ho s n e
    exact ⟨fun hk => f.back hk ns, fun hk => f.fwd hk ns⟩
  refine
  { toBR := BR.of_frameC f
    sc := fun p y' k' h => ?_
    scF := fun p y k h => ?_
    nt := fun p z' h => ⟨z', (same p _ (by simp)).1 h, rfl⟩
    ntF := fun p z h => ⟨z, (same p _ (by simp)).2 h, rfl⟩
    scY := fun p y' k' h => ?_
    scYF := fun p y k h => ?_
    tcY := fun p x' h => ⟨x', (same p _ (by simp)).1 h, rfl⟩
    tcYF := fun p x h => ⟨x, (same p _ (by simp)).2 h, rfl⟩
    cap := fun c _ ⟨sl, hh, hc⟩ => ?_ }
  · rcases f.kheap p with e | ⟨sc, n, sc', a, b, ce⟩
    · exact ⟨y', k', by rw [← e]; exact h, rfl⟩
    · rw [b] at h
      cases h
      exact ⟨_, _, a, ce.2.2.2.1⟩
  · rcases f.kheap p with e | ⟨sc, n, sc', a, b, ce⟩
    · exact ⟨y, k, by rw [e]; exact h, rfl⟩
    · rw [a] at h
      cases h
      exact ⟨_, _, b, ce.2.2.2.1⟩
  · rcases f.kheap p with e | ⟨sc, n, sc', a, b, ce⟩
    · exact ⟨y', k', by rw [← e]; exact h, rfl⟩
    · rw [b] at h
      cases h
      exact ⟨_, _, a, ce.2.2.2.2.2.1⟩
  · rcases f.kheap p with e | ⟨sc, n, sc', a, b, ce⟩
    · exact ⟨y, k, by rw [e]; exact h, rfl⟩
    · rw [a] at h
      cases h
      exact ⟨_, _, b, ce.2.2.2.2.2.1⟩
  · refine ⟨sl, ?_⟩
    rcases f.kheap sl.1 with e | ⟨sc, n, sc', a, b, -⟩
    · unfold HolderOkA at hh ⊢
      unfold capsOfState at hc ⊢
      rw [e] at hh hc
      exact ⟨hh, hc⟩
    · unfold capsOfState at hc
      rw [b] at hc
      simp [capOf] at hc

/-- The scheduler calls of IPC cancellation keep `BR`. -/
structure SchedKeepB : Prop where
  switch : ∀ t, KB (possibleSwitchTo (Z := Unit) t)
  resched : KB (rescheduleRequired (Z := Unit))
  unblock : ∀ o, KB (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) o)

theorem schedKeepB : SchedKeepB where
  switch t := fun σ x hx => BRL.of_frameC ((inferInstance : IsFC (possibleSwitchTo (Z := Unit) t)).fc σ x hx)
  resched := fun σ x hx => BRL.of_frameC ((inferInstance : IsFC (rescheduleRequired (Z := Unit))).fc σ x hx)
  unblock o := fun σ x hx => BRL.of_frameC
    ((inferInstance : IsFC (ifCondRefillUnblockCheck o (some false) (some true) : SMonad Unit Unit)).fc σ x hx)

theorem KB.resched (hS : SchedKeepB) : KB (rescheduleRequired : SMonad Unit Unit) := hS.resched

/-! ## Leaves (mirroring `KT`) -/

theorem KB.testReschedule (hS : SchedKeepB) (t : ObjRef) : KB (Fl4SpecA64.testReschedule t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.testReschedule
  exact KB.bind (KB.gets _) fun _ => KB.bind (KB.gets _) fun _ => KB.bind (KB.pure _) fun _ =>
    KB.when (KB.resched hS)

theorem KB.schedContextDonate (hS : SchedKeepB) (sc t : ObjRef) :
    KB (Fl4SpecA64.schedContextDonate sc t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextDonate getScObjRef setScObjRef setTcbObjRef
  refine KB.bind (KB.bind (KB.getSchedContext _) fun _ => KB.pure _) fun o => ?_
  refine KB.bind (KB.when ?_) fun _ => KB.bind (KB.updateSchedContext _ _) fun _ =>
    KB.threadSet _ _ (fun _ => rfl)
  exact KB.bind (KB.assertOpt _) fun _ => KB.bind (KB.tcbSchedAction _ _) fun _ =>
    KB.bind (KB.tcbReleaseRemove _) fun _ =>
    KB.bind (KB.threadSet _ _ (fun _ => rfl)) fun _ => KB.testReschedule hS _

theorem KB.replyUnlinkSc (sc r : ObjRef) : KB (Fl4SpecA64.replyUnlinkSc sc r : SMonad Unit Unit) := by
  unfold Fl4SpecA64.replyUnlinkSc NonDet.liftM
  have getR : KB (getReply r : SMonad Unit Reply) := KB.same fun _ _ hx => (getReply_mem hx).2
  refine KB.bind (KB.bind (KB.getSchedContext _) fun _ => KB.pure _) fun l => KB.bind getR fun rep => ?_
  split
  all_goals
    repeat' first
      | exact KB.pure _
      | exact KB.assert _
      | exact KB.setReplySc _ _
      | exact KB.updateSchedContext _ _
      | refine KB.bind ?_ (fun _ => ?_)
      | split
theorem KBb.maybeM {α : Type} {f : α → SMonad Unit Unit} (h : ∀ a, KBb (f a)) (o : Option α) :
    KBb (NonDet.maybeM f o) := by
  unfold NonDet.maybeM
  cases o with
  | none => exact KB.toB (KB.pure _)
  | some a => exact h a

theorem KBb.doUnbindNtfnSc (n sc : ObjRef) : KBb (Fl4SpecA64.doUnbindNtfnSc n sc : SMonad Unit Unit) := by
  unfold Fl4SpecA64.doUnbindNtfnSc setScObjRef
  exact KBb.bind (KBb.setNtfnSc _ _) fun _ => KBb.updateSchedContext _ _

theorem KBb.schedContextMaybeUnbindNtfn (n : ObjRef) :
    KBb (Fl4SpecA64.schedContextMaybeUnbindNtfn n : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextMaybeUnbindNtfn getNtfnObjRef
  exact KBb.bind (KB.toB (KB.getSkObjRef _ _ _)) fun _ => KBb.maybeM (fun _ => KBb.doUnbindNtfnSc _ _) _

theorem KBb.schedContextUnbindNtfn (sc : ObjRef) : KBb (Fl4SpecA64.schedContextUnbindNtfn sc : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextUnbindNtfn getScObjRef
  exact KBb.bind (KB.toB (KB.bind (KB.getSchedContext _) fun _ => KB.pure _)) fun _ =>
    KBb.maybeM (fun _ => KBb.doUnbindNtfnSc _ _) _

theorem KB.schedContextUnbindReply (sc : ObjRef) :
    KB (Fl4SpecA64.schedContextUnbindReply sc : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextUnbindReply NonDet.liftM NonDet.unless setScObjRef
  refine KB.bind (KB.bind (KB.getSchedContext _) fun _ => KB.pure _) fun l => ?_
  split
  · exact KB.pure _
  · exact KB.bind (KB.setReplySc _ _) fun _ => KB.updateSchedContext _ _

theorem KB.schedContextUnbindTcb (hS : SchedKeepB) (sc : ObjRef) :
    KB (Fl4SpecA64.schedContextUnbindTcb sc : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextUnbindTcb setTcbObjRef setScObjRef
  exact KB.bind (KB.getSchedContext _) fun _ => KB.bind (KB.assertOpt _) fun _ => KB.bind (KB.gets _) fun _ =>
    KB.bind (KB.when (KB.resched hS)) fun _ => KB.bind (KB.tcbSchedAction _ _) fun _ =>
    KB.bind (KB.tcbReleaseRemove _) fun _ =>
    KB.bind (KB.threadSet _ _ (fun _ => rfl)) fun _ => KB.updateSchedContext _ _

theorem KB.schedContextUnbindAllTcbs (hS : SchedKeepB) (sc : ObjRef) :
    KB (Fl4SpecA64.schedContextUnbindAllTcbs sc : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextUnbindAllTcbs
  exact KB.bind (KB.getSchedContext _) fun _ => KB.when (KB.schedContextUnbindTcb hS _)

theorem KB.storeWordOffs (p : ObjRef) (o : Nat) (v : Word) :
    KB (Fl4SpecA64.storeWordOffs p o v : SMonad Unit Unit) := by
  unfold Fl4SpecA64.storeWordOffs
  exact KB.bind KB.get fun _ => KB.bind (KB.assert _) fun _ => KB.doMachineOp _


theorem KB.setMrs (t : ObjRef) (buf : Option ObjRef) (msgs : List Message) :
    KB (Fl4SpecA64.setMrs t buf msgs : SMonad Unit LengthType) := by
  intro σ x hx
  unfold Fl4SpecA64.setMrs at hx
  obtain ⟨⟨tc, s0⟩, h1, g1⟩ := bind_mem hx
  obtain ⟨hkt, es⟩ := getsTheTcb_mem h1
  dsimp only at hkt es g1
  subst es
  obtain ⟨y2, h2, g2⟩ := bind_mem g1
  have e2 := pure_mem h2
  subst e2
  obtain ⟨y3, h3, g3⟩ := bind_mem g2
  have e3 := pure_mem h3
  subst e3
  obtain ⟨⟨u4, s4⟩, h4, g4⟩ := bind_mem g3
  obtain ⟨-, -, e4⟩ := setObject_memC h4
  cases e4
  have W := brl_tcb (x' := { tc with tcbArch := archTcbSetRegisters (fun reg =>
      if reg ∈ msg_registers.take msgs.length then the msgs[theIndex msg_registers reg]?
      else archTcbGetRegisters tc.tcbArch reg) tc.tcbArch }) hkt rfl rfl
  have rest : KB (Pure.pure (msgs.drop msg_registers.length) >>= fun remaining =>
      match buf with
      | none => (Pure.pure (natToLen (min msg_registers.length msgs.length)) : SMonad Unit LengthType)
      | some pptr => NonDet.zipWithMx (fun x => Fl4SpecA64.storeWordOffs pptr x)
            (List.range' (msg_registers.length + 1) (msgMaxLength + 1 - (msg_registers.length + 1))) remaining >>=
          fun _ => Pure.pure (natToLen (min msgs.length msgMaxLength))) := by
    refine KB.bind (KB.pure _) fun rem => ?_
    cases buf with
    | none => exact KB.pure _
    | some p =>
      exact KB.bind (KB.zipWithMx (fun _ _ => KB.storeWordOffs _ _ _) _ _) fun _ => KB.pure _
  exact W.trans (rest _ x g4)

theorem KB.replyFromKernel (t : ObjRef) (m : Data × List Data) :
    KB (Fl4SpecA64.replyFromKernel t m : SMonad Unit Unit) := by
  unfold Fl4SpecA64.replyFromKernel lookupIpcBuffer setMessageInfo
  refine KB.bind (KB.pure _) fun p => ?_
  obtain ⟨label, msg⟩ := p
  refine KB.bind (KB.bind (KB.threadGet _ _) fun _ => KB.bind (KB.pure _) fun _ => KB.bind (KB.getCap _) fun c => ?_)
    fun _ => KB.bind (KB.asUser _ _) fun _ => KB.bind (KB.setMrs _ _ _) fun _ => KB.asUser _ _
  repeat' first
    | exact KB.pure _
    | exact KB.fail
    | split

/-- A thread write that keeps the thread's state (any other field). -/
theorem KBb.threadSetAny (f : Tcb → Tcb) (t : ObjRef) (hs : ∀ x, (f x).tcbState = x.tcbState) :
    KBb (Fl4SpecA64.threadSet f t : SMonad Unit Unit) := fun σ x hx => by
  obtain ⟨tc, h, e⟩ := threadSet_memF hx
  rw [e]
  exact br_tcb h (hs _)

/-- **`schedContextCancelYieldTo` changes the yield link**, so it is `KBb` only (its effect on `Links` is
`PL.cancelYieldTo`). -/
theorem KBb.schedContextCancelYieldTo (t : ObjRef) :
    KBb (Fl4SpecA64.schedContextCancelYieldTo t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextCancelYieldTo getTcbObjRef setScObjRef setTcbObjRef
  refine KBb.bind (KB.toB (KB.threadGet _ _)) fun o => KBb.maybeM (fun sc => ?_) o
  refine KBb.bind (KBb.updateSchedContext _ _) fun _ => ?_
  exact KBb.threadSetAny _ _ (fun _ => rfl)

/-- The first half of `completeYieldTo` (the consumed time and the reply message), which keeps the yield link. -/
theorem KB.yieldConsumed (sc t : ObjRef) :
    KB (Fl4SpecA64.setConsumed sc t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.setConsumed
  refine KB.bind ?_ fun _ => KB.replyFromKernel _ _
  unfold Fl4SpecA64.schedContextUpdateConsumed setScObjRef
  refine KB.bind (KB.getSchedContext _) fun _ => KB.bind (KB.pure _) fun _ => ?_
  split
  · exact KB.bind (KB.updateSchedContext _ _) fun _ => KB.pure _
  · exact KB.bind (KB.updateSchedContext _ _) fun _ => KB.pure _

theorem KBb.completeYieldTo (t : ObjRef) : KBb (Fl4SpecA64.completeYieldTo t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.completeYieldTo getTcbObjRef
  refine KBb.bind (KB.toB (KB.threadGet _ _)) fun _ => KBb.maybeM (fun sc => ?_) _
  exact KBb.bind (KB.toB (KB.yieldConsumed _ _)) fun _ => KBb.schedContextCancelYieldTo _

theorem KBb.schedContextUnbindYieldFrom (sc : ObjRef) :
    KBb (Fl4SpecA64.schedContextUnbindYieldFrom sc : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextUnbindYieldFrom
  exact KBb.bind (KB.toB (KB.getSchedContext _)) fun _ => KBb.maybeM (fun _ => KBb.completeYieldTo _) _

theorem KB.schedContextSetInactive (sc : ObjRef) :
    KB (Fl4SpecA64.schedContextSetInactive sc : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextSetInactive
  exact KB.bind (KB.updateSchedContext _ _) fun _ => KB.bind (KB.updateSchedContext _ _) fun _ =>
    KB.bind (KB.updateSchedContext _ _) fun _ => KB.updateSchedContext _ _

theorem KBb.unbindFromSc (hS : SchedKeepB) (t : ObjRef) :
    KBb (Fl4SpecA64.unbindFromSc t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.unbindFromSc getTcbObjRef
  refine KBb.bind (KB.toB (KB.threadGet _ _)) fun o => KBb.bind
    (KBb.maybeM (fun _ => KB.toB (KB.schedContextUnbindTcb hS _)) _) fun _ =>
    KBb.maybeM (fun _ => KBb.bind (KB.toB (KB.getSchedContext _)) fun _ =>
      KBb.maybeM (fun _ => KBb.completeYieldTo _) _) _


/-! ## `BlkX`: `BlkQ` but for one thread -/

/-- Not blocked on an endpoint or a notification. -/
def Unblk (st : ThreadState) : Prop := epBlocked st = none ∧ ∀ n, st ≠ .blockedOnNotification n

theorem unblk_restart : Unblk .restart := ⟨rfl, fun _ e => by cases e⟩
theorem unblk_inactive : Unblk .inactive := ⟨rfl, fun _ e => by cases e⟩
theorem unblk_running : Unblk .running := ⟨rfl, fun _ e => by cases e⟩

/-- `BlkQ` for every thread but `t`. -/
structure BlkX (σ : State Unit) (t : ObjRef) : Prop where
  ep : ∀ u x e, u ≠ t → σ.kheap u = some (.tcb x) → epBlocked x.tcbState = some e →
    ∃ y, σ.kheap e = some (.endpoint y) ∧ u ∈ y.epQueue
  ntfn : ∀ u x n, u ≠ t → σ.kheap u = some (.tcb x) → x.tcbState = .blockedOnNotification n →
    ∃ y q, σ.kheap n = some (.notification y) ∧ y.ntfnObj = .waitingNtfn q ∧ u ∈ q

theorem BlkQ.toX {σ : State Unit} (h : BlkQ σ) (t : ObjRef) : BlkX σ t where
  ep u x e _ hx he := h.ep u x e hx he
  ntfn u x n _ hx he := h.ntfn u x n hx he

theorem BlkX.toQ {σ : State Unit} {t : ObjRef} (h : BlkX σ t) (hu : ∀ x, σ.kheap t = some (.tcb x) → Unblk x.tcbState) :
    BlkQ σ where
  ep u x e hx he := by
    by_cases hut : u = t
    · subst hut
      rw [(hu x hx).1] at he
      cases he
    · exact h.ep u x e hut hx he
  ntfn u x n hx he := by
    by_cases hut : u = t
    · subst hut
      exact absurd he ((hu x hx).2 n)
    · exact h.ntfn u x n hut hx he

theorem BlkX.of_BR {σ σ' : State Unit} {t : ObjRef} (h : BlkX σ t) (r : BR σ σ') : BlkX σ' t where
  ep u x e hne hx he := by
    obtain ⟨x0, h0, es⟩ := r.tcb u x hx
    obtain ⟨y, hy, hq⟩ := h.ep u x0 e hne h0 (es ▸ he)
    obtain ⟨y', hy', eq⟩ := r.ep e y hy
    exact ⟨y', hy', eq ▸ hq⟩
  ntfn u x n hne hx he := by
    obtain ⟨x0, h0, es⟩ := r.tcb u x hx
    obtain ⟨y, q, hy, hq, hm⟩ := h.ntfn u x0 n hne h0 (es ▸ he)
    obtain ⟨y', hy', eq⟩ := r.ntfn n y q hy hq
    exact ⟨y', q, hy', eq, hm⟩

/-- Keeps `BlkX`. -/
def KX (t : ObjRef) {α : Type} (m : SMonad Unit α) : Prop := ∀ σ, BlkX σ t → ∀ x ∈ (m σ).1, BlkX x.2 t
/-- Ends in `BlkQ`: `t` is unblocked on the way. -/
def KF (t : ObjRef) {α : Type} (m : SMonad Unit α) : Prop := ∀ σ, BlkX σ t → ∀ x ∈ (m σ).1, BlkQ x.2
/-- Keeps `BlkQ`. -/
def KQ {α : Type} (m : SMonad Unit α) : Prop := ∀ σ, BlkQ σ → ∀ x ∈ (m σ).1, BlkQ x.2

theorem KX.bind {t : ObjRef} {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : KX t m)
    (h2 : ∀ a, KX t (f a)) : KX t (m >>= f) := fun σ h x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact h2 y.1 y.2 (h1 σ h y hy) x hx'

theorem KF.bindX {t : ObjRef} {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : KX t m)
    (h2 : ∀ a, KF t (f a)) : KF t (m >>= f) := fun σ h x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact h2 y.1 y.2 (h1 σ h y hy) x hx'

theorem KF.bindB {t : ObjRef} {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : KF t m)
    (h2 : ∀ a, KB (f a)) : KF t (m >>= f) := fun σ h x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact (h1 σ h y hy).of_BR (h2 y.1 y.2 x hx').toBR

theorem KB.kx {t : ObjRef} {α : Type} {m : SMonad Unit α} (h : KB m) : KX t m :=
  fun σ hb x hx => hb.of_BR (h σ x hx).toBR

theorem KF.kx {t : ObjRef} {α : Type} {m : SMonad Unit α} (h : KF t m) : KX t m :=
  fun σ hb x hx => (h σ hb x hx).toX t

theorem KBb.kq {α : Type} {m : SMonad Unit α} (h : KBb m) : KQ m :=
  fun σ hb x hx => hb.of_BR (h σ x hx)

theorem KB.kq {α : Type} {m : SMonad Unit α} (h : KB m) : KQ m :=
  fun σ hb x hx => hb.of_BR (h σ x hx).toBR

theorem KF.kq {t : ObjRef} {α : Type} {m : SMonad Unit α} (h : KF t m) : KQ m :=
  fun σ hb x hx => h σ (hb.toX t) x hx

theorem KQ.bind {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : KQ m) (h2 : ∀ a, KQ (f a)) :
    KQ (m >>= f) := fun σ h x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact h2 y.1 y.2 (h1 σ h y hy) x hx'

theorem KQ.mapMx {α β : Type} {f : α → SMonad Unit β} (h : ∀ a, KQ (f a)) : ∀ l, KQ (NonDet.mapMx f l)
  | [] => KB.kq (KB.pure ())
  | a :: l => show KQ (f a >>= fun _ => NonDet.mapMx f l) from KQ.bind (h a) fun _ => KQ.mapMx h l

theorem KQ.when {c : Prop} [Decidable c] {m : SMonad Unit Unit} (h : KQ m) : KQ (NonDet.when c m) := by
  unfold NonDet.when
  split
  · exact h
  · exact KB.kq (KB.pure _)

/-- A thread-state write that unblocks the thread. -/
theorem KF.setState (t : ObjRef) {st : ThreadState} (hu : Unblk st) :
    KF t (setThreadState t st : SMonad Unit Unit) := by
  intro σ h x hx
  unfold setThreadState at hx
  obtain ⟨⟨u, s1⟩, h2, g2⟩ := bind_mem hx
  obtain ⟨tc, hk, e⟩ := threadSet_memF h2
  have e1 : s1 = updHeap σ t (.tcb { tc with tcbState := st }) := (Prod.mk.inj e).2
  subst e1
  have heap : x.2.kheap = (updHeap σ t (.tcb { tc with tcbState := st })).kheap := (setThreadStateAct_kh t _ x g2).1
  have B : BlkQ (updHeap σ t (.tcb { tc with tcbState := st })) := by
    refine ⟨fun u y e hy he => ?_, fun u y n hy he => ?_⟩
    · by_cases hut : u = t
      · subst hut
        rw [upd_eq] at hy
        cases hy
        rw [hu.1] at he
        cases he
      · rw [upd_ne hut] at hy
        obtain ⟨z, hz, hm⟩ := h.ep u y e hut hy he
        have : e ≠ t := by rintro rfl; rw [hk] at hz; cases hz
        exact ⟨z, by rw [upd_ne this]; exact hz, hm⟩
    · by_cases hut : u = t
      · subst hut
        rw [upd_eq] at hy
        cases hy
        exact absurd he (hu.2 n)
      · rw [upd_ne hut] at hy
        obtain ⟨z, q, hz, hq, hm⟩ := h.ntfn u y n hut hy he
        have : n ≠ t := by rintro rfl; rw [hk] at hz; cases hz
        exact ⟨z, q, by rw [upd_ne this]; exact hz, hq, hm⟩
  exact B.of_BR (BR.of_kheap heap)

/-! ## Dequeues -/

theorem KX.epDequeue (t p : ObjRef) : KX t (tcbEpDequeue t p : SMonad Unit Unit) := by
  intro σ h x hx
  unfold tcbEpDequeue at hx
  obtain ⟨⟨ep, s0⟩, hg, d1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getEndpoint_mem hg
  dsimp only at hk es d1
  subst es
  obtain ⟨y2, hy2, d2⟩ := bind_mem d1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, d3⟩ := bind_mem d2
  obtain ⟨hmem, e3⟩ := hy3
  subst e3
  obtain ⟨y4, hy4, d4⟩ := bind_mem d3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨y5, hy5, d5⟩ := bind_mem d4
  have e5 := pure_mem hy5
  subst e5
  dsimp only at hmem d5
  obtain ⟨old, hk', e1⟩ := setEndpoint_mem d5
  cases e1
  set ep' := (match removeAll t ep.epQueue with
    | [] => Endpoint.idleEP
    | _ => updateEpQueue ep (removeAll t ep.epQueue) true) with hep'
  have hkeep : ∀ u ∈ ep.epQueue, u ≠ t → u ∈ ep'.epQueue := by
    intro u hu hne
    have hr : u ∈ removeAll t ep.epQueue := by
      unfold removeAll
      rw [List.mem_filter]
      exact ⟨hu, by simp [Ne.symm hne]⟩
    rw [hep']
    cases hl : removeAll t ep.epQueue with
    | nil => rw [hl] at hr; simp at hr
    | cons a l =>
      rw [hl] at hr
      cases ep <;> simpa [updateEpQueue, Endpoint.epQueue] using hr
  refine ⟨fun u y e hne hy he => ?_, fun u y n hne hy he => ?_⟩
  · by_cases hu : u = p
    · subst hu; rw [upd_eq] at hy; cases hy
    · rw [upd_ne hu] at hy
      obtain ⟨z, hz, hm⟩ := h.ep u y e hne hy he
      by_cases hep : e = p
      · subst hep
        rw [hk] at hz
        cases hz
        exact ⟨ep', upd_eq, hkeep u hm hne⟩
      · exact ⟨z, by rw [upd_ne hep]; exact hz, hm⟩
  · by_cases hu : u = p
    · subst hu; rw [upd_eq] at hy; cases hy
    · rw [upd_ne hu] at hy
      obtain ⟨z, q, hz, hq, hm⟩ := h.ntfn u y n hne hy he
      have hn : n ≠ p := by rintro rfl; rw [hk] at hz; cases hz
      exact ⟨z, q, by rw [upd_ne hn]; exact hz, hq, hm⟩

theorem KX.ntfnDequeue (t n : ObjRef) : KX t (tcbNtfnDequeue t n : SMonad Unit Unit) := by
  intro σ h x hx
  unfold tcbNtfnDequeue at hx
  obtain ⟨⟨nt, s0⟩, hg, d1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getNotification_mem hg
  dsimp only at hk es d1
  subst es
  obtain ⟨y2, hy2, d2⟩ := bind_mem d1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, d3⟩ := bind_mem d2
  obtain ⟨hmem, e3⟩ := hy3
  subst e3
  obtain ⟨y4, hy4, d4⟩ := bind_mem d3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨y5, hy5, d5⟩ := bind_mem d4
  have e5 := pure_mem hy5
  subst e5
  dsimp only at hmem d5
  obtain ⟨old, -, e1⟩ := setNotification_mem d5
  rw [e1]
  have hqof : ∀ q, nt.ntfnObj = .waitingNtfn q → ntfnQueueOf nt = q := fun q hq => by
    show nt.ntfnObj.ntfnQueue = q
    rw [hq]; rfl
  set nt' := ntfnObjUpdate (fun _ => match removeAll t (ntfnQueueOf nt) with
    | [] => Ntfn.idleNtfn
    | _ => Ntfn.waitingNtfn (removeAll t (ntfnQueueOf nt))) nt with hnt'
  have hkeep : ∀ q, nt.ntfnObj = .waitingNtfn q → ∀ u ∈ q, u ≠ t →
      ∃ q', nt'.ntfnObj = .waitingNtfn q' ∧ u ∈ q' := by
    intro q hq u hu hne
    have hr : u ∈ removeAll t (ntfnQueueOf nt) := by
      rw [hqof q hq]
      unfold removeAll
      rw [List.mem_filter]
      exact ⟨hu, by simp [Ne.symm hne]⟩
    refine ⟨removeAll t (ntfnQueueOf nt), ?_, hr⟩
    show (match removeAll t (ntfnQueueOf nt) with
      | [] => Ntfn.idleNtfn
      | _ => Ntfn.waitingNtfn (removeAll t (ntfnQueueOf nt))) = _
    cases hl : removeAll t (ntfnQueueOf nt) with
    | nil => rw [hl] at hr; simp at hr
    | cons a l => rfl
  refine ⟨fun u y e hne hy he => ?_, fun u y m hne hy he => ?_⟩
  · by_cases hu : u = n
    · subst hu; rw [upd_eq] at hy; cases hy
    · rw [upd_ne hu] at hy
      obtain ⟨z, hz, hm⟩ := h.ep u y e hne hy he
      have hn : e ≠ n := by rintro rfl; rw [hk] at hz; cases hz
      exact ⟨z, by rw [upd_ne hn]; exact hz, hm⟩
  · by_cases hu : u = n
    · subst hu; rw [upd_eq] at hy; cases hy
    · rw [upd_ne hu] at hy
      obtain ⟨z, q, hz, hq, hm⟩ := h.ntfn u y m hne hy he
      by_cases hmn : m = n
      · subst hmn
        rw [hk] at hz
        cases hz
        obtain ⟨q', hq', hm'⟩ := hkeep q hq u hm hne
        exact ⟨nt', q', upd_eq, hq', hm'⟩
      · exact ⟨z, q, by rw [upd_ne hmn]; exact hz, hq, hm⟩

end

end Fl4ProofsA64.P4
