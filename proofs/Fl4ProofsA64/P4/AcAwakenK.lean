/-
P4 (DESIGN.md §9), sigK, AArch64: **`sendSignal` and the fired TCB timers keep `K`** (`sendSignal_K`,
`fl4TimerFires_K`), with `BoundSym`.

Only the waiting branch needs a fact about the signalled notification: its queued threads are blocked on it
(`NtfnQueueBlockedA`). The timer induction carries that fact for every bound notification; at the entry it comes from
`sigSet_queueBlocked` (`P4/AcIrqBridge`), so it is not a premise of an entry top. No `PasRefined`.
-/
import Fl4ProofsA64.P4.AcFinInvSched
import Fl4ProofsA64.P4.AcFinInvVcpu
import Fl4ProofsA64.P4.AcNtfn
import Fl4ProofsA64.P4.AcTcbBase
import Fl4ProofsA64.P4.AcScBase
import Fl4ProofsA64.P4.AcWake4
import Fl4ProofsA64.P4.AcVmFacts
import Fl4ProofsA64.P3.Stage3WkKeepA

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

/-- What a signal may do to one object: bound links are fixed, a thread other than `d` keeps its state, a waiting queue
only shrinks. -/
def ObjA (d p : ObjRef) (o o' : KernelObject) : Prop :=
  (∃ x x', o = .tcb x ∧ o' = .tcb x' ∧ x'.tcbBoundNotification = x.tcbBoundNotification ∧
    x'.tcbExt.tcbRunVcpu = x.tcbExt.tcbRunVcpu ∧ (p ≠ d → x'.tcbState = x.tcbState)) ∨
  (∃ y y', o = .notification y ∧ o' = .notification y' ∧ y'.ntfnBoundTcb = y.ntfnBoundTcb ∧
    ∀ q', y'.ntfnObj = .waitingNtfn q' → ∃ q, y.ntfnObj = .waitingNtfn q ∧ ∀ u ∈ q', u ∈ q) ∨
  ((∀ x, o ≠ .tcb x) ∧ (∀ y, o ≠ .notification y) ∧ (∀ x, o' ≠ .tcb x) ∧ (∀ y, o' ≠ .notification y) ∧
    ∀ v, o ≠ .archObj (.vcpu v))

/-- `ObjA` on every TCB and notification, in both directions. -/
structure AK (d : ObjRef) (σ σ' : State Unit) : Prop where
  arch : σ'.archState = σ.archState
  tcbF : ∀ u x, σ.kheap u = some (.tcb x) → ∃ x', σ'.kheap u = some (.tcb x')
  tcb : ∀ u x', σ'.kheap u = some (.tcb x') → ∃ x, σ.kheap u = some (.tcb x) ∧
    x'.tcbBoundNotification = x.tcbBoundNotification ∧ x'.tcbExt.tcbRunVcpu = x.tcbExt.tcbRunVcpu ∧
    (u ≠ d → x'.tcbState = x.tcbState)
  vcpu : ∀ p v, σ.kheap p = some (.archObj (.vcpu v)) → σ'.kheap p = some (.archObj (.vcpu v))
  ntfn : ∀ m y', σ'.kheap m = some (.notification y') → ∃ y, σ.kheap m = some (.notification y) ∧
    y'.ntfnBoundTcb = y.ntfnBoundTcb ∧
    ∀ q', y'.ntfnObj = .waitingNtfn q' → ∃ q, y.ntfnObj = .waitingNtfn q ∧ ∀ u ∈ q', u ∈ q

instance (d : ObjRef) : PreO (AK d) where
  refl _ := ⟨rfl, fun _ x h => ⟨x, h⟩, fun _ x h => ⟨x, h, rfl, rfl, fun _ => rfl⟩, fun _ _ h => h,
    fun _ y h => ⟨y, h, rfl, fun q' hq => ⟨q', hq, fun _ hu => hu⟩⟩⟩
  trans h1 h2 := by
    refine ⟨h2.arch.trans h1.arch, fun u x h => ?_, fun u x'' h => ?_, fun p v h => h2.vcpu p v (h1.vcpu p v h), fun m y'' h => ?_⟩
    · obtain ⟨x', h'⟩ := h1.tcbF u x h
      exact h2.tcbF u x' h'
    · obtain ⟨x', h', b2, r2, s2⟩ := h2.tcb u x'' h
      obtain ⟨x, h0, b1, r1, s1⟩ := h1.tcb u x' h'
      exact ⟨x, h0, b2.trans b1, r2.trans r1, fun n => (s2 n).trans (s1 n)⟩
    · obtain ⟨y', h', b2, s2⟩ := h2.ntfn m y'' h
      obtain ⟨y, h0, b1, s1⟩ := h1.ntfn m y' h'
      refine ⟨y, h0, b2.trans b1, fun q'' hq => ?_⟩
      obtain ⟨q', hq', i2⟩ := s2 q'' hq
      obtain ⟨q, hq0, i1⟩ := s1 q' hq'
      exact ⟨q, hq0, fun u hu => i1 u (i2 u hu)⟩

theorem AK.upd {d p : ObjRef} {σ : State Unit} {o o' : KernelObject} (h : σ.kheap p = some o) (k : ObjA d p o o') :
    AK d σ (updHeap σ p o') := by
  refine ⟨rfl, fun u x hu => ?_, fun u x' hu => ?_, fun u v hu => ?_, fun m y' hm => ?_⟩
  · by_cases c : u = p
    · subst c
      rw [h] at hu; cases hu
      rcases k with ⟨_, x', -, rfl, -⟩ | ⟨_, _, e, -⟩ | ⟨e, -⟩
      · exact ⟨x', upd_eq⟩
      · cases e
      · exact absurd rfl (e x)
    · exact ⟨x, by rw [upd_ne c]; exact hu⟩
  · by_cases c : u = p
    · subst c
      rw [upd_eq] at hu; cases hu
      rcases k with ⟨x, _, rfl, e, b, r, s⟩ | ⟨_, _, -, e, -⟩ | ⟨-, -, e, -⟩
      · cases e; exact ⟨x, h, b, r, s⟩
      · cases e
      · exact absurd rfl (e x')
    · rw [upd_ne c] at hu
      exact ⟨x', hu, rfl, rfl, fun _ => rfl⟩
  · have c : u ≠ p := fun c => by
      rw [c, h] at hu; cases hu
      rcases k with ⟨_, _, e, -⟩ | ⟨_, _, e, -⟩ | ⟨-, -, -, -, e⟩
      · cases e
      · cases e
      · exact e v rfl
    rw [upd_ne c]; exact hu
  · by_cases c : m = p
    · subst c
      rw [upd_eq] at hm; cases hm
      rcases k with ⟨_, _, -, e, -⟩ | ⟨y, _, rfl, e, b, s⟩ | ⟨-, -, -, e⟩
      · cases e
      · cases e; exact ⟨y, h, b, s⟩
      · exact absurd rfl (e.1 y')
    · rw [upd_ne c] at hm
      exact ⟨y', hm, rfl, fun q' hq => ⟨q', hq, fun _ hu => hu⟩⟩

theorem AK.of_kheap {d : ObjRef} {σ σ' : State Unit} (e : σ'.kheap = σ.kheap) (ea : σ'.archState = σ.archState) :
    AK d σ σ' :=
  ⟨ea, fun u x h => ⟨x, by rw [e]; exact h⟩, fun u x h => ⟨x, by rw [← e]; exact h, rfl, rfl, fun _ => rfl⟩,
    fun _ _ h => by rw [e]; exact h,
    fun m y h => ⟨y, by rw [← e]; exact h, rfl, fun q' hq => ⟨q', hq, fun _ hu => hu⟩⟩⟩

theorem AK.of_ts {d : ObjRef} {σ σ' : State Unit} (h : TsOnlyA σ σ') (ea : σ'.archState = σ.archState) :
    AK d σ σ' := by
  refine ⟨ea, fun u x hu => ?_, fun u x' hu => ?_, fun p v hv => h.1 p _ hv (by simp) (by simp), fun m y hm => ?_⟩
  · obtain ⟨y, hy, -⟩ := h.2.2.1 u x hu
    exact ⟨y, hy⟩
  · obtain ⟨x, hx⟩ := h.2.2.2.1 u x' hu
    obtain ⟨y, hy, ey⟩ := h.2.2.1 u x hx
    rw [hu] at hy; cases hy
    exact ⟨x, hx, by rw [ey], by rw [ey], fun _ => by rw [ey]⟩
  · exact ⟨y, h.2.1 m _ hm (by simp) (by simp), rfl, fun q' hq => ⟨q', hq, fun _ hu => hu⟩⟩

theorem ak_ro {d : ObjRef} {α : Type} {m : SMonad Unit α} (h : ∀ σ, ∀ x ∈ (m σ).1, x.2 = σ) : PresR (AK d) m :=
  fun σ x hx => by rw [h σ x hx]; exact PreO.refl _

theorem ak_threadSet {d t : ObjRef} (f : Tcb → Tcb)
    (hf : ∀ x, (f x).tcbBoundNotification = x.tcbBoundNotification ∧ (f x).tcbExt.tcbRunVcpu = x.tcbExt.tcbRunVcpu ∧
      (t ≠ d → (f x).tcbState = x.tcbState)) :
    PresR (AK d) (threadSet (Z := Unit) f t) := fun σ x hx => by
  obtain ⟨x0, h0, e⟩ := threadSet_memT hx
  rw [e]
  exact AK.upd h0 (Or.inl ⟨x0, _, rfl, rfl, (hf x0).1, (hf x0).2.1, (hf x0).2.2⟩)

theorem ak_setState (d : ObjRef) (s : ThreadState) : PresR (AK d) (setThreadState (Z := Unit) d s) := by
  unfold setThreadState
  exact PresR.bind (ak_threadSet _ fun _ => ⟨rfl, rfl, fun n => absurd rfl n⟩) fun _ σ x hx =>
    AK.of_kheap (setThreadStateAct_kh d σ x hx).1 ((inferInstance : IsFC (setThreadStateAct (Z := Unit) d)).fc σ x hx).arch

/-- `cancelIpc` of a receive-blocked thread changes no other thread's state. -/
theorem ak_cancelRecv {d : ObjRef} {σ : State Unit} {tc : Tcb} (htc : σ.kheap d = some (.tcb tc))
    (hr : receiveBlocked tc.tcbState = true) {x : Unit × State Unit}
    (hx : x ∈ ((cancelIpc d : SMonad Unit Unit) σ).1) : AK d σ x.2 := by
  unfold cancelIpc at hx
  obtain ⟨⟨st, s0⟩, w1, v1⟩ := bind_mem hx
  unfold getThreadState at w1
  obtain ⟨tc', htc', e1⟩ := threadGet_memF w1
  rw [htc] at htc'; cases htc'; cases e1
  obtain ⟨⟨u2, s2⟩, w2, v2⟩ := bind_mem v1
  have a1 : AK d σ s2 := ak_threadSet (fun tcb => { tcb with tcbFault := none }) (fun _ => ⟨rfl, rfl, fun _ => rfl⟩) σ _ w2
  cases hs : tc.tcbState <;> rw [hs] at hr v2 <;> simp [receiveBlocked] at hr
  rename_i ep reply data
  have step : PresR (AK d) (blockedCancelIpc (.blockedOnReceive ep reply data) d reply : SMonad Unit Unit) := by
    have dq : ∀ p, PresR (AK d) (tcbEpDequeue d p : SMonad Unit Unit) := fun p => by
      unfold tcbEpDequeue
      refine PresR.bind (ak_ro fun s y hy => (getEndpoint_mem hy).2) fun ep => ?_
      refine PresR.bind (PresR.pure _) fun _ => PresR.bind (PresR.assert _) fun _ => PresR.bind (PresR.pure _)
        fun _ => PresR.bind (PresR.pure _) fun _ => fun s y hy => ?_
      obtain ⟨old, hk, e⟩ := setEndpoint_mem hy
      rw [e]
      exact AK.upd hk (Or.inr (Or.inr ⟨by simp, by simp, by simp, by simp, by simp⟩))
    have ul : ∀ r, PresR (AK d) (replyUnlinkTcb d r : SMonad Unit Unit) := fun r => by
      unfold replyUnlinkTcb setReplyObjRef updateSkObjRef
      refine PresR.bind (ak_ro fun s y hy => (getReply_mem hy).2) fun rp => PresR.bind (PresR.assert _) fun _ =>
        PresR.bind (ak_ro fun s y hy => by unfold getThreadState at hy; obtain ⟨_, -, e⟩ := threadGet_memF hy; rw [e]) fun _ => PresR.bind (PresR.assert _)
          fun _ => PresR.bind (PresR.bind (ak_ro fun s y hy => (getReply_mem hy).2) fun _ => fun s y hy => ?_)
            fun _ => ak_setState d _
      obtain ⟨old, hk, e⟩ := setReply_mem hy
      rw [e]
      exact AK.upd hk (Or.inr (Or.inr ⟨by simp, by simp, by simp, by simp, by simp⟩))
    unfold blockedCancelIpc getBlockingObject
    cases reply with
    | none => exact PresR.bind (PresR.assertOpt _) fun p => PresR.bind (dq p) fun _ => ak_setState d _
    | some r =>
      exact PresR.bind (PresR.assertOpt _) fun p => PresR.bind (dq p) fun _ => PresR.bind (ul r) fun _ =>
        ak_setState d _
  exact PreO.trans a1 (step s2 x v2)

theorem KT.of_KS {α : Type} {m : SMonad Unit α} (h : KS m) : KT m := fun σ hk x hx => by
  obtain ⟨o, a⟩ := h σ x hx
  exact ⟨hk.keep o fun c _ => (a c).1, fun c => (a c).2, o.tcb⟩

theorem KT.maybeDonateSc (t n : ObjRef) : KT (Fl4SpecA64.maybeDonateSc t n : SMonad Unit Unit) := by
  unfold Fl4SpecA64.maybeDonateSc getTcbObjRef getNtfnObjRef getScObjRef NonDet.maybeM
  refine KT.bind (KT.same fun _ _ hx => by obtain ⟨_, -, e⟩ := threadGet_memF hx; rw [e]) fun _ => KT.when ?_
  refine KT.bind (KT.getSkObjRef _ _ _) fun o => ?_
  cases o with
  | none => exact KT.pure _
  | some sc =>
    exact KT.bind (KT.bind (KT.getSchedContext _) fun _ => KT.pure _) fun _ =>
      KT.when (KT.bind (KT.schedContextDonate schedKeepK _ _) fun _ =>
      KT.of_KS (KS.of_frameC (inferInstance : IsFC (schedContextResume (Z := Unit) sc)).fc))

def ArK (σ σ' : State Unit) : Prop := σ'.archState = σ.archState
instance : PreO ArK := ⟨fun _ => rfl, fun h1 h2 => Eq.trans h2 h1⟩
theorem ar_fc {α : Type} {m : SMonad Unit α} [h : IsFC m] : PresR ArK m := fun σ x hx => (h.fc σ x hx).arch
theorem ar_maybeDonateSc (t n : ObjRef) : PresR ArK (maybeDonateSc (Z := Unit) t n) := by
  have ts : ∀ f p, PresR ArK (threadSet (Z := Unit) f p) := fun f p σ x hx => by
    obtain ⟨_, -, e⟩ := threadSet_memT hx; rw [e]; rfl
  have us : ∀ p f, PresR ArK (updateSchedContext p f : SMonad Unit Unit) := fun p f σ x hx => by
    obtain ⟨_, _, -, e⟩ := updateSchedContext_mem hx; rw [e]; rfl
  have gn : PresR ArK (getNtfnObjRef Notification.ntfnSc n : SMonad Unit (Option ObjRef)) := fun σ x hx => by
    obtain ⟨_, -, e⟩ := getNtfnObjRef_mem hx; unfold ArK; rw [e]
  unfold maybeDonateSc getTcbObjRef getScObjRef NonDet.maybeM
  refine PresR.bind ar_fc fun _ => PresR.when (PresR.bind gn fun o => ?_)
  cases o with
  | none => exact PresR.pure _
  | some sc =>
    refine PresR.bind ar_fc fun _ => PresR.when (PresR.bind ?_ fun _ => ar_fc)
    unfold schedContextDonate getScObjRef setScObjRef setTcbObjRef testReschedule
    exact PresR.bind ar_fc fun _ => PresR.bind (PresR.when (PresR.bind ar_fc fun _ => PresR.bind ar_fc fun _ =>
      PresR.bind ar_fc fun _ => PresR.bind (ts _ _) fun _ => ar_fc)) fun _ => PresR.bind (us _ _) fun _ => ts _ _

/-- Waking a thread that is in no queue. -/
theorem wake_K {σ : State Unit} (h : FinK σ) {d n : ObjRef} {b : Badge} (U : Unqueued σ d) {x : Unit × State Unit}
    (hx : x ∈ ((specWake d n b : SMonad Unit Unit) σ).1) : FinK x.2 ∧ AK d σ x.2 := by
  unfold specWake at hx
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem hx
  obtain ⟨K1, -, -⟩ := setThreadState_K h U h1
  have a1 : AK d σ s1 := ak_setState d _ σ _ h1
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem h2
  have K2 := (KT.asUser d _ s1 K1 _ h3).1
  have a2 : AK d s1 s2 := by
    obtain ⟨y, uc, hy, e⟩ := asUser_mem h3
    rw [show s2 = _ from e]
    exact AK.upd hy (Or.inl ⟨y, _, rfl, rfl, rfl, rfl, fun _ => rfl⟩)
  have ts := (specWakeTail_wkA d n s2 x h4).2
  unfold specWakeTail at h4
  obtain ⟨⟨u3, s3⟩, h5, h6⟩ := bind_mem h4
  have K3 := (KT.maybeDonateSc d n s2 K2 _ h5).1
  have fc := (inferInstance : IsFC (NonDet.gets (schedulable d) >>= fun sched =>
    NonDet.when sched (possibleSwitchTo d) >>= fun _ => getTcbObjRef Tcb.tcbSchedContext d >>= fun o =>
      ifSporadicCurScTestRefillUnblockCheck o : SMonad Unit Unit)).fc
  have a3 : AK d s2 x.2 := AK.of_ts ts ((fc s3 x h6).arch.trans (ar_maybeDonateSc d n s2 _ h5))
  have kf := KS.of_frameC fc s3 x h6
  exact ⟨K3.keep kf.1 fun c _ => (kf.2 c).1, PreO.trans a1 (PreO.trans a2 a3)⟩

/-- The result of one signal: `K`, the bound links, and queue-blockedness of any set of notifications. -/
structure SigK (σ σ' : State Unit) : Prop where
  k : FinK σ'
  tcb : ∀ u x', σ'.kheap u = some (.tcb x') → ∃ x, σ.kheap u = some (.tcb x) ∧
    x'.tcbBoundNotification = x.tcbBoundNotification ∧ x'.tcbExt.tcbRunVcpu = x.tcbExt.tcbRunVcpu
  vcpu : ∀ p v, σ.kheap p = some (.archObj (.vcpu v)) → σ'.kheap p = some (.archObj (.vcpu v))
  bound : BoundSym σ → BoundSym σ'
  arch : σ'.archState = σ.archState
  ntfn : ∀ m y', σ'.kheap m = some (.notification y') → ∃ y, σ.kheap m = some (.notification y) ∧
    y'.ntfnBoundTcb = y.ntfnBoundTcb
  qb : ∀ B, NtfnQueueBlockedA B σ → NtfnQueueBlockedA B σ'

theorem SigK.of_ak {d : ObjRef} {σ σ' : State Unit} (k : FinK σ') (a : AK d σ σ')
    (hd : ∀ B, NtfnQueueBlockedA B σ → ∀ m ∈ B, ∀ y q, σ'.kheap m = some (.notification y) →
      y.ntfnObj = .waitingNtfn q → d ∉ q) : SigK σ σ' := by
  refine ⟨k, fun u x' h => ?_, a.vcpu, fun hb m y' t tc' u tu' hu hbn hm ht htc => ?_, a.arch,
    fun m y' hm => (a.ntfn m y' hm).imp fun _ h => ⟨h.1, h.2.1⟩, fun B hq m y' q' hB hm hq' t ht => ?_⟩
  · obtain ⟨x, hx, b, r, -⟩ := a.tcb u x' h
    exact ⟨x, hx, b, r⟩
  · obtain ⟨y, hy, e, -⟩ := a.ntfn m y' hm
    obtain ⟨tc, h0, b, -⟩ := a.tcb t tc' htc
    obtain ⟨tu, hu0, bu, -⟩ := a.tcb u tu' hu
    rw [b]
    exact hb m y t tc u tu hu0 (bu ▸ hbn) hy (e ▸ ht) h0
  · obtain ⟨y, hy, -, s⟩ := a.ntfn m y' hm
    obtain ⟨q, hqq, sub⟩ := s q' hq'
    obtain ⟨x, hx, hs⟩ := hq m y q hB hy hqq t (sub t ht)
    obtain ⟨x', hx'⟩ := a.tcbF t x hx
    obtain ⟨x0, h0, -, -, st⟩ := a.tcb t x' hx'
    rw [hx] at h0; cases h0
    have ne : t ≠ d := fun e => hd B hq m hB y' q' hm hq' (e ▸ ht)
    exact ⟨x', hx', (st ne).trans hs⟩

/-- A notification write that leaves it not waiting. -/
theorem setActive_K {σ : State Unit} (h : FinK σ) {n : ObjRef} {y : Notification} {b : Badge}
    (hk : σ.kheap n = some (.notification y)) {x : Unit × State Unit}
    (hx : x ∈ ((setNotification n (ntfnObjUpdate (fun _ => .activeNtfn b) y) : SMonad Unit Unit) σ).1) :
    SigK σ x.2 := by
  obtain ⟨old, -, e⟩ := setNotification_mem hx
  rw [e]
  have K : FinK (updHeap σ n (.notification (ntfnObjUpdate (fun _ => .activeNtfn b) y))) := by
    refine h.setNtfn hk (fun _ q' h' => by cases h') fun hn v hv => ?_
    obtain ⟨y0, hy0, -, hb0⟩ := h.ofNtfn hn
    rw [hk] at hy0; cases hy0
    exact hb0 v hv
  refine SigK.of_ak (d := n) K (AK.upd hk (Or.inr (Or.inl ⟨y, _, rfl, rfl, rfl, fun q' h' => by cases h'⟩)))
    fun B hq m hB y' q hm hq' hmem => ?_
  by_cases c : m = n
  · subst c
    rw [upd_eq] at hm; cases hm; cases hq'
  · rw [upd_ne c] at hm
    obtain ⟨tc, htc, -⟩ := hq m y' q hB hm hq' n hmem
    rw [hk] at htc; cases htc

/-- The waiting branch's dequeue: the thread was blocked on `n` and is then in no queue. -/
theorem dequeue_K {σ : State Unit} (h : FinK σ) {n t : ObjRef} (hqn : NtfnQueueBlockedA {n} σ)
    {x : Unit × State Unit} (hx : x ∈ ((tcbNtfnDequeue t n : SMonad Unit Unit) σ).1) :
    FinK x.2 ∧ AK t σ x.2 ∧ Unqueued x.2 t ∧ (∃ tc, σ.kheap t = some (.tcb tc) ∧
      tc.tcbState = .blockedOnNotification n) ∧
      ∀ y q, x.2.kheap n = some (.notification y) → y.ntfnObj = .waitingNtfn q → t ∉ q := by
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
  cases e1
  obtain ⟨q, hobj, htq⟩ : ∃ q, nt.ntfnObj = .waitingNtfn q ∧ t ∈ q := by
    have hmem' : t ∈ nt.ntfnObj.ntfnQueue := hmem
    cases e : nt.ntfnObj with
    | waitingNtfn q => rw [e] at hmem'; exact ⟨q, rfl, hmem'⟩
    | idleNtfn => rw [e] at hmem'; simp [Ntfn.ntfnQueue] at hmem'
    | activeNtfn b => rw [e] at hmem'; simp [Ntfn.ntfnQueue] at hmem'
  have hqof : ntfnQueueOf nt = q := by
    show nt.ntfnObj.ntfnQueue = q
    rw [hobj]; rfl
  set nt' := ntfnObjUpdate (fun _ => match removeAll t (ntfnQueueOf nt) with
    | [] => Ntfn.idleNtfn
    | _ => Ntfn.waitingNtfn (removeAll t (ntfnQueueOf nt))) nt with hnt'
  have hrest : ∀ q', nt'.ntfnObj = .waitingNtfn q' → ∀ u ∈ q', u ∈ q ∧ u ≠ t := by
    intro q' h' u hu
    have h'' : (match removeAll t (ntfnQueueOf nt) with
        | [] => Ntfn.idleNtfn
        | _ => Ntfn.waitingNtfn (removeAll t (ntfnQueueOf nt))) = .waitingNtfn q' := h'
    have : q' = removeAll t q := by
      rw [hqof] at h''
      split at h''
      · cases h''
      · exact (Ntfn.waitingNtfn.inj h'').symm
    subst this
    unfold removeAll at hu
    rw [List.mem_filter] at hu
    exact ⟨hu.1, fun e => by simp [e] at hu⟩
  have hq0 := hqn n nt q rfl hk hobj
  obtain ⟨tc, htc, hts⟩ := hq0 t htq
  have K1 : FinK (updHeap s0 n (.notification nt')) := by
    refine h.setNtfn hk (fun _ q' h' u hu => hq0 u (hrest q' h' u hu).1) fun hn v hv => ?_
    obtain ⟨y0, hy0, -, hb0⟩ := h.ofNtfn hn
    rw [hk] at hy0; cases hy0
    exact hb0 v (by rw [hnt'] at hv; exact hv)
  have htc1 : (updHeap s0 n (.notification nt')).kheap t = some (.tcb tc) := tcb_upd_ne hk (fun _ e => by cases e) htc
  have U : Unqueued (updHeap s0 n (.notification nt')) t := by
    refine ⟨fun p y hp hy hm => ?_, fun p y qs hp hy hqs hm => ?_, fun r z hr hz he => ?_⟩
    · obtain ⟨y', hy', hq'⟩ := K1.ofEp hp
      rw [hy] at hy'; cases hy'
      obtain ⟨w, hw, hs⟩ := hq' t hm
      rw [htc1] at hw; cases hw
      rw [hts] at hs
      cases y with
      | idleEP => exact hs
      | sendEP _ => obtain ⟨d, e⟩ := hs; cases e
      | recvEP _ => obtain ⟨r, d, e⟩ := hs; cases e
    · obtain ⟨y', hy', hq', -⟩ := K1.ofNtfn hp
      rw [hy] at hy'; cases hy'
      obtain ⟨w, hw, hs⟩ := hq' qs hqs t hm
      rw [htc1] at hw; cases hw
      rw [hts] at hs
      cases hs
      rw [upd_eq] at hy
      cases hy
      exact (hrest qs hqs t hm).2 rfl
    · obtain ⟨z', hz', hq'⟩ := K1.ofReply hr
      rw [hz] at hz'; cases hz'
      obtain ⟨w, hw, hs⟩ := hq' t he
      rw [htc1] at hw; cases hw
      rw [hts] at hs
      rcases hs with e | ⟨ep, d, e⟩ <;> cases e
  refine ⟨K1, AK.upd hk (Or.inr (Or.inl ⟨nt, nt', rfl, rfl, rfl, fun q' h' =>
    ⟨q, hobj, fun u hu => (hrest q' h' u hu).1⟩⟩)), U, ⟨tc, htc, hts⟩, fun y qs hy hqs hm => ?_⟩
  rw [upd_eq] at hy; cases hy
  exact (hrest qs hqs t hm).2 rfl

/-- **One signal.** Only the waiting branch uses `hqn`. -/
theorem sendSignal_sigK {σ σ' : State Unit} {n : ObjRef} {b : Data} (h : FinK σ) (hqn : NtfnQueueBlockedA {n} σ)
    (hx : ((), σ') ∈ (sendSignal n b σ).1) : SigK σ σ' := by
  unfold sendSignal at hx
  obtain ⟨⟨nt, s0⟩, hg, h1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getNotification_mem hg
  dsimp only at hk es h1
  subst es
  cases hobj : nt.ntfnObj with
  | idleNtfn =>
    cases hbt : nt.ntfnBoundTcb with
    | none => rw [hobj, hbt] at h1; exact setActive_K h hk h1
    | some tcb =>
    rw [hobj, hbt] at h1
    obtain ⟨⟨st, s1⟩, h2, h3⟩ := bind_mem h1
    unfold getThreadState at h2
    obtain ⟨tc, htc, e1⟩ := threadGet_memF h2
    cases e1
    split at h3
    · rename_i hr
      obtain ⟨⟨u, s2⟩, h4, h5⟩ := bind_mem h3
      obtain ⟨K2, y, hy, hf⟩ := cancelIpc_K h h4
      have a1 : AK tcb s0 s2 := ak_cancelRecv htc hr h4
      obtain ⟨K3, a2⟩ := wake_K (n := n) (b := b) K2 (Unqueued.of_free K2 hy hf) (show ((), σ') ∈
        ((specWake tcb n b : SMonad Unit Unit) s2).1 by unfold specWake specWakeTail; exact h5)
      refine SigK.of_ak K3 (PreO.trans a1 a2) fun B hq m hB y' q hm hq' hmem => ?_
      obtain ⟨y0, hy0, -, s⟩ := (PreO.trans a1 a2 : AK tcb s0 σ').ntfn m y' hm
      obtain ⟨q0, hqq, sub⟩ := s q hq'
      obtain ⟨w, hw, hs⟩ := hq m y0 q0 hB hy0 hqq tcb (sub _ hmem)
      rw [htc] at hw; cases hw
      rw [hs] at hr; simp [receiveBlocked] at hr
    · exact setActive_K h hk h3
  | activeNtfn b' => rw [hobj] at h1; exact setActive_K h hk h1
  | waitingNtfn queue =>
    rw [hobj] at h1
    change ((), σ') ∈ ((updateWaitingNtfn n queue b : SMonad Unit Unit) s0).1 at h1
    unfold updateWaitingNtfn at h1
    obtain ⟨⟨u0, s1⟩, h2, h3⟩ := bind_mem h1
    have e1 : s1 = s0 := (Prod.mk.inj h2.2).2
    obtain ⟨⟨dest, s2⟩, h4, h5⟩ := bind_mem h3
    have e2 := pure_mem h4
    cases e2
    obtain ⟨⟨u1, s3⟩, h6, h7⟩ := bind_mem h5
    rw [e1] at h6
    obtain ⟨K1, a1, U, ⟨tc, htc, hts⟩, hout⟩ := dequeue_K h hqn h6
    obtain ⟨K2, a2⟩ := wake_K (n := n) (b := b) K1 U (show ((), σ') ∈
      ((specWake _ n b : SMonad Unit Unit) s3).1 by unfold specWake specWakeTail; exact h7)
    refine SigK.of_ak K2 (PreO.trans a1 a2) fun B hq m hB y' q hm hq' hmem => ?_
    by_cases c : m = n
    · subst c
      obtain ⟨y1, hy1, -, s⟩ := a2.ntfn m y' hm
      obtain ⟨q1, hqq, sub⟩ := s q hq'
      exact hout y1 q1 hy1 hqq (sub _ hmem)
    · obtain ⟨y0, hy0, -, s⟩ := (PreO.trans a1 a2 : AK _ s0 σ').ntfn m y' hm
      obtain ⟨q0, hqq, sub⟩ := s q hq'
      obtain ⟨w, hw, hs⟩ := hq m y0 q0 hB hy0 hqq _ (sub _ hmem)
      rw [htc] at hw; cases hw
      rw [hts] at hs; cases hs; exact c rfl

theorem sendSignal_K {σ σ' : State Unit} {n : ObjRef} {b : Data} (h : FinK σ) (hn : NamedNtfn σ n)
    (hb : BoundSym σ) (hx : ((), σ') ∈ (sendSignal n b σ).1) : FinK σ' ∧ BoundSym σ' := by
  have hqn : NtfnQueueBlockedA {n} σ := fun m x q hm hk hq t ht => by
    obtain rfl : m = n := hm
    obtain ⟨y, hy, hQ, -⟩ := h.ofNtfn hn
    rw [hk] at hy; cases hy
    exact hQ q hq t ht
  have S := sendSignal_sigK h hqn hx
  exact ⟨S.k, S.bound hb⟩

/-- **The fired TCB timers.** `hq` is for the bound notifications of `σ`. -/
theorem fl4TimerFires_K {σ σ' : State Unit} (h : FinK σ) (hb : BoundSym σ)
    (hq : NtfnQueueBlockedA {n | ∃ t tc, σ.kheap t = some (.tcb tc) ∧ tc.tcbBoundNotification = some n} σ)
    (hf : fl4TimerFires σ σ') : FinK σ' ∧ BoundSym σ' ∧
      (∀ u x', σ'.kheap u = some (.tcb x') → ∃ x, σ.kheap u = some (.tcb x) ∧
        x'.tcbBoundNotification = x.tcbBoundNotification ∧ x'.tcbExt.tcbRunVcpu = x.tcbExt.tcbRunVcpu) ∧
      (∀ p v, σ.kheap p = some (.archObj (.vcpu v)) → σ'.kheap p = some (.archObj (.vcpu v))) ∧
      σ'.archState = σ.archState ∧ ∀ m y', σ'.kheap m = some (.notification y') →
        ∃ y, σ.kheap m = some (.notification y) ∧ y'.ntfnBoundTcb = y.ntfnBoundTcb := by
  have step : FinK σ' ∧ BoundSym σ' ∧
      NtfnQueueBlockedA {n | ∃ t tc, σ.kheap t = some (.tcb tc) ∧ tc.tcbBoundNotification = some n} σ' ∧
      (∀ u x', σ'.kheap u = some (.tcb x') → ∃ x, σ.kheap u = some (.tcb x) ∧
        x'.tcbBoundNotification = x.tcbBoundNotification ∧ x'.tcbExt.tcbRunVcpu = x.tcbExt.tcbRunVcpu) ∧
      (∀ p v, σ.kheap p = some (.archObj (.vcpu v)) → σ'.kheap p = some (.archObj (.vcpu v))) ∧
      σ'.archState = σ.archState ∧ ∀ m y', σ'.kheap m = some (.notification y') →
        ∃ y, σ.kheap m = some (.notification y) ∧ y'.ntfnBoundTcb = y.ntfnBoundTcb := by
    induction hf with
    | refl => exact ⟨h, hb, hq, fun _ x' hx => ⟨x', hx, rfl, rfl⟩, fun _ _ h => h, rfl, fun _ y h => ⟨y, h, rfl⟩⟩
    | tail _ one ih =>
      obtain ⟨K, B, Q, T, V, A, N⟩ := ih
      obtain ⟨s1, hs, rfl⟩ := one
      rcases hs with rfl | ⟨t, tc, n, bg, ht, hbn, hsig⟩
      · exact ⟨K.of_kheap rfl rfl, B, Q, T, V, A, N⟩
      · have hn : n ∈ {n | ∃ t tc, σ.kheap t = some (.tcb tc) ∧ tc.tcbBoundNotification = some n} := by
          obtain ⟨x, hx, e, -⟩ := T t tc ht
          exact ⟨t, x, hx, e ▸ hbn⟩
        have S := sendSignal_sigK (b := bg) K (fun m y q hm => Q m y q (by rw [show m = n from hm]; exact hn))
          (by rw [hsig]; exact Set.mem_singleton _)
        refine ⟨S.k.of_kheap rfl rfl, S.bound B, S.qb _ Q, fun u x' hu => ?_, fun p v hv => S.vcpu p v (V p v hv),
          S.arch.trans A, fun m y' hm => let ⟨y1, h1, e1⟩ := S.ntfn m y' hm
            let ⟨y, h0, e0⟩ := N m y1 h1
            ⟨y, h0, e1.trans e0⟩⟩
        obtain ⟨x1, h1, e1, r1⟩ := S.tcb u x' hu
        obtain ⟨x, h0, e0, r0⟩ := T u x1 h1
        exact ⟨x, h0, e1.trans e0, r1.trans r0⟩
  exact ⟨step.1, step.2.1, step.2.2.2⟩

end

end Fl4ProofsA64.P4
