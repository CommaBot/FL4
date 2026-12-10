/-
P4 (DESIGN.md §9), FinInv, AArch64: **`cancelAllSignals` and `cancelAllIpc` keep `K`.** Each queued thread is dequeued
first (the spec asserts it is in the queue), after which no named object refers to it, so its state may change.

`SchedKeepK` lists the scheduler calls these make: they keep everything `K` reads. It is the interface to S1's charge
frames (`IsFC`, not on this base), supplied after the rebase; not a premise of any entry theorem. No premises.
-/
import Fl4Proofs.P4.AcFinInvKeep

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3
open Classical

noncomputable section

/-- `m` keeps what `K` reads and every available cap. -/
def KS {α : Type} (m : SMonad Unit α) : Prop :=
  ∀ σ, ∀ x ∈ (m σ).1, ObjKeep σ x.2 ∧ ∀ c, Avail x.2 c ↔ Avail σ c

/-- The scheduler calls of IPC cancellation (module docstring). -/
structure SchedKeepK : Prop where
  switch : ∀ t, KS (possibleSwitchTo (Z := Unit) t)
  resched : KS (rescheduleRequired (Z := Unit))
  unblock : ∀ o, KS (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) o)

/-- `m` keeps `K` and every available cap. -/
def KN {α : Type} (m : SMonad Unit α) : Prop :=
  ∀ σ, FinK σ → ∀ x ∈ (m σ).1, FinK x.2 ∧ ∀ c, Avail σ c → Avail x.2 c

theorem KN.of_KS {α : Type} {m : SMonad Unit α} (h : KS m) : KN m := fun σ hk x hx => by
  obtain ⟨o, a⟩ := h σ x hx
  exact ⟨hk.keep o fun c _ => (a c).1, fun c => (a c).2⟩

theorem KN.bind {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : KN m) (h2 : ∀ a, KN (f a)) :
    KN (m >>= f) := fun σ hk x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  obtain ⟨k1, a1⟩ := h1 σ hk y hy
  obtain ⟨k2, a2⟩ := h2 y.1 y.2 k1 x hx'
  exact ⟨k2, fun c hc => a2 c (a1 c hc)⟩

/-- A write of a non-CNode object keeps the available caps, in both directions. -/
theorem avail_write_fwd {σ : State Unit} {p : ObjRef} {old new : KernelObject} (hold : σ.kheap p = some old)
    (hc : CapSame old new) (htcb : (∃ t, old = .tcb t) → ∃ t, new = .tcb t) (hocn : ∀ sz cn, old ≠ .cnode sz cn)
    (c : Cap) (h : Avail σ c) : Avail (updHeap σ p new) c := by
  obtain ⟨⟨q, idx⟩, hh, hcap⟩ := h
  by_cases hq : q = p
  · subst hq
    have hcap' : capOf new idx = some c := by
      rw [hc.caps]; simpa [capsOfState, hold] using hcap
    refine ⟨(q, idx), ?_, by simp [capsOfState, updHeap, hcap']⟩
    rcases hh with ⟨t, ht⟩ | ⟨sz, cn, ht, -⟩
    · rw [hold] at ht
      obtain ⟨t', e⟩ := htcb ⟨t, Option.some.inj ht⟩
      exact Or.inl ⟨t', by rw [upd_eq, e]⟩
    · rw [hold] at ht
      exact absurd (Option.some.inj ht) (hocn sz cn)
  · refine ⟨(q, idx), ?_, by simpa [capsOfState, updHeap, Function.update_of_ne hq] using hcap⟩
    simpa [HolderOkA, updHeap, Function.update_of_ne hq] using hh

theorem NamedEp.mono {σ σ' : State Unit} (h : ∀ c, Avail σ c → Avail σ' c) {p : ObjRef} (n : NamedEp σ p) :
    NamedEp σ' p := let ⟨b, r, a⟩ := n; ⟨b, r, h _ a⟩
theorem NamedNtfn.mono {σ σ' : State Unit} (h : ∀ c, Avail σ c → Avail σ' c) {p : ObjRef} (n : NamedNtfn σ p) :
    NamedNtfn σ' p := let ⟨b, r, a⟩ := n; ⟨b, r, h _ a⟩

/-! ## Thread-state writes -/

theorem setThreadStateAct_kh (t : ObjRef) : KH (setThreadStateAct (Z := Unit) t) := by
  unfold setThreadStateAct
  refine KH.bind (KH.gets _) fun _ => KH.bind (KH.gets _) fun _ => KH.bind (KH.gets _) fun _ => ?_
  unfold NonDet.when setSchedulerAction
  exact KH.ite _ (KH.modify _ fun _ => rfl) (KH.pure _)

theorem avail_kh {σ σ' : State Unit} (h : σ'.kheap = σ.kheap) (c : Cap) : Avail σ' c ↔ Avail σ c := by
  unfold Avail HolderOkA capsOfState
  rw [h]

/-- `setThreadState` of a thread no named object refers to. -/
theorem setThreadState_K {σ : State Unit} (h : FinK σ) {t : ObjRef} (u : Unqueued σ t) {st : ThreadState}
    {x : Unit × State Unit} (hx : x ∈ ((setThreadState t st : SMonad Unit Unit) σ).1) :
    FinK x.2 ∧ (∀ c, Avail σ c → Avail x.2 c) ∧ ∃ y, x.2.kheap t = some (.tcb y) ∧ y.tcbState = st := by
  unfold setThreadState at hx
  obtain ⟨⟨v, s1⟩, h1, g⟩ := bind_mem hx
  obtain ⟨y, hy, e⟩ := threadSet_memF h1
  cases e
  have K1 := h.setTcb (x' := { y with tcbState := st }) hy rfl (Or.inr u) (Or.inl rfl)
  have kh := setThreadStateAct_kh t _ x g
  refine ⟨K1.of_kheap kh.1 kh.2, fun c hc => ?_, _, by rw [kh.1]; exact upd_eq, rfl⟩
  rw [avail_kh kh.1]
  exact avail_write_fwd (new := .tcb { y with tcbState := st }) hy ⟨rfl, fun _ => ⟨y, rfl⟩, fun _ _ e => by cases e⟩ (fun _ => ⟨_, rfl⟩)
    (fun _ _ e => by cases e) c hc

/-! ## Notifications -/

/-- One waiter of `cancelAllSignals`. -/
theorem restartNtfnWaiter_K (hS : SchedKeepK) {σ : State Unit} (h : FinK σ) {t n : ObjRef}
    (hn : NamedNtfn σ n) {x : Unit × State Unit}
    (hx : x ∈ ((removeAndRestartNtfnQueuedThread t n : SMonad Unit Unit) σ).1) :
    FinK x.2 ∧ ∀ c, Avail σ c → Avail x.2 c := by
  unfold removeAndRestartNtfnQueuedThread at hx
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem hx
  unfold tcbNtfnDequeue at h1
  obtain ⟨⟨nt, s0⟩, hg, d1⟩ := bind_mem h1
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
  obtain ⟨old, hk', e1⟩ := setNotification_mem d5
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
  obtain ⟨y0, hy0, hq0, hb0⟩ := h.ofNtfn hn
  rw [hk] at hy0; cases hy0
  obtain ⟨tc, htc, hts⟩ := hq0 q hobj t htq
  have K1 : FinK (updHeap s0 n (.notification nt')) := by
    refine h.setNtfn hk (fun _ q' h' u hu => ?_) fun _ v hv => hb0 v (by rw [hnt'] at hv; exact hv)
    exact hq0 q hobj u (hrest q' h' u hu).1
  have A1 : ∀ c, Avail s0 c → Avail (updHeap s0 n (.notification nt')) c :=
    avail_write_fwd hk ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩ (fun ⟨_, e⟩ => by cases e)
      (fun _ _ e => by cases e)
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
      | sendEP _ => simp [EpQueuedSt, epBlocked] at hs
      | recvEP _ => simp [EpQueuedSt, epBlocked] at hs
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
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨K2, A2, -⟩ := setThreadState_K K1 U h3
  have rest : KN (getTcbObjRef Tcb.tcbSchedContext t >>= fun sc =>
      ifSporadicCurScAssertRefillUnblockCheck sc >>= fun _ => (possibleSwitchTo t : SMonad Unit Unit)) := by
    refine KN.bind (fun σ hk x hx => ?_) fun sc => KN.bind (KN.of_KS (hS.unblock sc)) fun _ => KN.of_KS (hS.switch t)
    unfold getTcbObjRef at hx
    obtain ⟨_, -, e⟩ := threadGet_memF hx
    rw [e]; exact ⟨hk, fun _ h => h⟩
  obtain ⟨K3, A3⟩ := rest s2 K2 x h4
  exact ⟨K3, fun c hc => A3 c (A2 c (A1 c hc))⟩

theorem cancelAllSignals_K (hS : SchedKeepK) {σ : State Unit} (h : FinK σ) {n : ObjRef} (hn : NamedNtfn σ n)
    {x : Unit × State Unit} (hx : x ∈ ((cancelAllSignals n : SMonad Unit Unit) σ).1) : FinK x.2 := by
  unfold cancelAllSignals at hx
  obtain ⟨⟨nt, s0⟩, hg, h1⟩ := bind_mem hx
  obtain ⟨-, es⟩ := getNotification_mem hg
  dsimp only at es h1
  subst es
  have loop : ∀ (l : List ObjRef) (s : State Unit) (y : Unit × State Unit), FinK s → NamedNtfn s n →
      y ∈ ((NonDet.mapMx (fun t => removeAndRestartNtfnQueuedThread t n) l : SMonad Unit Unit) s).1 →
      FinK y.2 := by
    intro l
    induction l with
    | nil =>
      intro s y hk _ hy
      have e : y = ((), s) := hy
      subst e
      exact hk
    | cons a rest ih =>
      intro s y hk hns hy
      obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem (show y ∈ ((removeAndRestartNtfnQueuedThread a n >>= fun _ =>
        NonDet.mapMx (fun t => removeAndRestartNtfnQueuedThread t n) rest : SMonad Unit Unit) s).1 from hy)
      obtain ⟨K1, A1⟩ := restartNtfnWaiter_K hS hk hns h1
      exact ih s1 y K1 (hns.mono A1) h2
  have idle : x = ((), s0) → FinK x.2 := by rintro rfl; exact h
  cases e : nt.ntfnObj with
  | waitingNtfn q =>
    rw [e] at h1
    obtain ⟨⟨u, s1⟩, h2, h3⟩ := bind_mem h1
    exact (KN.of_KS hS.resched _ (loop _ _ _ h hn h2) x h3).1
  | idleNtfn => rw [e] at h1; exact idle h1
  | activeNtfn b => rw [e] at h1; exact idle h1

/-! ## Endpoints -/

theorem getEndpoint_mem {σ : State Unit} {p : ObjRef} {y : Endpoint × State Unit}
    (h : y ∈ ((getEndpoint p : SMonad Unit Endpoint) σ).1) : σ.kheap p = some (.endpoint y.1) ∧ y.2 = σ := by
  unfold getEndpoint getSimpleKo at h
  obtain ⟨⟨ko, s⟩, hz, h1⟩ := bind_mem h
  obtain ⟨ko', hk, e⟩ := getObject_memC hz
  cases e
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨-, e2⟩ := hy2
  subst e2
  dsimp only at h2
  cases hn : partialInv KernelObject.endpoint ko with
  | none => rw [hn] at h2; simp [NonDet.fail] at h2
  | some n =>
    rw [hn] at h2
    dsimp only at h2
    have e := pure_mem h2
    subst e
    have hne : partialInv KernelObject.endpoint ko ≠ none := by rw [hn]; simp
    obtain ⟨m, hm⟩ := partialInv_some_of_ne hne
    have : partialInv KernelObject.endpoint ko = some m := by
      rw [← hm]
      unfold partialInv The
      have hu : ∃! y, KernelObject.endpoint y = KernelObject.endpoint m :=
        ⟨m, rfl, fun _ h => KernelObject.endpoint.inj h⟩
      rw [if_pos hu, dif_pos hu]
      exact congrArg some (KernelObject.endpoint.inj hu.choose_spec.1)
    rw [hn] at this
    cases this
    exact ⟨hm ▸ hk, rfl⟩

theorem setEndpoint_mem {σ : State Unit} {p : ObjRef} {n : Endpoint} {x : Unit × State Unit}
    (h : x ∈ ((setEndpoint p n : SMonad Unit Unit) σ).1) :
    ∃ old, σ.kheap p = some (.endpoint old) ∧ x = ((), updHeap σ p (.endpoint n)) := by
  unfold setEndpoint setSimpleKo at h
  obtain ⟨⟨ko, s⟩, hz, h1⟩ := bind_mem h
  obtain ⟨ko', hk, e⟩ := getObject_memC hz
  cases e
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨-, e2⟩ := hy2
  subst e2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨hne, e3⟩ := hy3
  subst e3
  obtain ⟨old, ho⟩ := partialInv_some_of_ne hne
  obtain ⟨_, _, e⟩ := setObject_memC h3
  exact ⟨old, ho ▸ hk, e⟩

theorem getReply_mem {σ : State Unit} {p : ObjRef} {y : Reply × State Unit}
    (h : y ∈ ((getReply p : SMonad Unit Reply) σ).1) : σ.kheap p = some (.reply y.1) ∧ y.2 = σ := by
  unfold getReply getSimpleKo at h
  obtain ⟨⟨ko, s⟩, hz, h1⟩ := bind_mem h
  obtain ⟨ko', hk, e⟩ := getObject_memC hz
  cases e
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨-, e2⟩ := hy2
  subst e2
  dsimp only at h2
  cases hn : partialInv KernelObject.reply ko with
  | none => rw [hn] at h2; simp [NonDet.fail] at h2
  | some n =>
    rw [hn] at h2
    dsimp only at h2
    have e := pure_mem h2
    subst e
    have hne : partialInv KernelObject.reply ko ≠ none := by rw [hn]; simp
    obtain ⟨m, hm⟩ := partialInv_some_of_ne hne
    have : partialInv KernelObject.reply ko = some m := by
      rw [← hm]
      unfold partialInv The
      have hu : ∃! y, KernelObject.reply y = KernelObject.reply m :=
        ⟨m, rfl, fun _ h => KernelObject.reply.inj h⟩
      rw [if_pos hu, dif_pos hu]
      exact congrArg some (KernelObject.reply.inj hu.choose_spec.1)
    rw [hn] at this
    cases this
    exact ⟨hm ▸ hk, rfl⟩

theorem setReply_mem {σ : State Unit} {p : ObjRef} {n : Reply} {x : Unit × State Unit}
    (h : x ∈ ((setSimpleKo KernelObject.reply p n : SMonad Unit Unit) σ).1) :
    ∃ old, σ.kheap p = some (.reply old) ∧ x = ((), updHeap σ p (.reply n)) := by
  unfold setSimpleKo at h
  obtain ⟨⟨ko, s⟩, hz, h1⟩ := bind_mem h
  obtain ⟨ko', hk, e⟩ := getObject_memC hz
  cases e
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨-, e2⟩ := hy2
  subst e2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨hne, e3⟩ := hy3
  subst e3
  obtain ⟨old, ho⟩ := partialInv_some_of_ne hne
  obtain ⟨_, _, e⟩ := setObject_memC h3
  exact ⟨old, ho ▸ hk, e⟩

/-- A thread dequeued from the endpoint it was blocked on, whose reserved Reply object (if any) no longer links it. -/
theorem Unqueued.of_epDequeued {σ : State Unit} (h : FinK σ) {t p : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x))
    (hst : (∃ d, x.tcbState = .blockedOnSend p d) ∨ ∃ r d, x.tcbState = .blockedOnReceive p r d)
    (hq : ∀ y, σ.kheap p = some (.endpoint y) → t ∉ y.epQueue)
    (hr : ∀ r d z, x.tcbState = .blockedOnReceive p (some r) d → σ.kheap r = some (.reply z) → z.replyTcb ≠ some t) :
    Unqueued σ t where
  ep p' y hn hy hm := by
    obtain ⟨y', hy', hq'⟩ := h.ofEp hn
    rw [hy] at hy'; cases hy'
    obtain ⟨w, hw, hs⟩ := hq' t hm
    rw [hk] at hw; cases hw
    have e : p' = p := by
      cases y with
      | idleEP => exact hs.elim
      | sendEP _ | recvEP _ =>
        rcases hst with ⟨d', e'⟩ | ⟨r, d', e'⟩ <;> rw [e'] at hs <;> simp [EpQueuedSt, epBlocked] at hs <;>
          first | exact hs.symm | exact hs
    subst e
    exact hq y hy hm
  ntfn p' y q hn hy hqs hm := by
    obtain ⟨y', hy', hq', -⟩ := h.ofNtfn hn
    rw [hy] at hy'; cases hy'
    obtain ⟨w, hw, hs⟩ := hq' q hqs t hm
    rw [hk] at hw; cases hw
    rcases hst with ⟨d, e⟩ | ⟨r, d, e⟩ <;> rw [e] at hs <;> cases hs
  reply r z hn hz he := by
    obtain ⟨z', hz', hq'⟩ := h.ofReply hn
    rw [hz] at hz'; cases hz'
    obtain ⟨w, hw, hs⟩ := hq' t he
    rw [hk] at hw; cases hw
    rcases hs with e | ⟨ep, d, e⟩
    · rcases hst with ⟨d, e'⟩ | ⟨r', d, e'⟩ <;> rw [e'] at e <;> cases e
    · rcases hst with ⟨d', e'⟩ | ⟨r', d', e'⟩
      · rw [e'] at e; cases e
      · rw [e'] at e
        cases e
        exact hr r _ z e' hz he

/-- `restartThreadIfNoFault` of a thread no named object refers to. -/
theorem restartThreadIfNoFault_K (hS : SchedKeepK) {σ : State Unit} (h : FinK σ) {t : ObjRef}
    (u : Unqueued σ t) {x : Unit × State Unit}
    (hx : x ∈ ((restartThreadIfNoFault t : SMonad Unit Unit) σ).1) :
    FinK x.2 ∧ ∀ c, Avail σ c → Avail x.2 c := by
  unfold restartThreadIfNoFault at hx
  obtain ⟨⟨f, s0⟩, h1, g⟩ := bind_mem hx
  obtain ⟨_, -, e⟩ := threadGet_memF h1
  cases e
  dsimp only at g
  split at g
  · obtain ⟨⟨v, s1⟩, h2, g2⟩ := bind_mem g
    obtain ⟨K1, A1, -⟩ := setThreadState_K h u h2
    have rest : KN (getTcbObjRef Tcb.tcbSchedContext t >>= fun sc =>
        ifSporadicCurScAssertRefillUnblockCheck sc >>= fun _ => (possibleSwitchTo t : SMonad Unit Unit)) := by
      refine KN.bind (fun σ hk x hx => ?_) fun sc => KN.bind (KN.of_KS (hS.unblock sc)) fun _ => KN.of_KS (hS.switch t)
      unfold getTcbObjRef at hx
      obtain ⟨_, -, e⟩ := threadGet_memF hx
      rw [e]; exact ⟨hk, fun _ h => h⟩
    obtain ⟨K2, A2⟩ := rest s1 K1 x g2
    exact ⟨K2, fun c hc => A2 c (A1 c hc)⟩
  · obtain ⟨K1, A1, -⟩ := setThreadState_K h u g
    exact ⟨K1, A1⟩

/-- One waiter of `cancelAllIpc`. -/
theorem restartEpWaiter_K (hS : SchedKeepK) {σ : State Unit} (h : FinK σ) {t p : ObjRef} (hp : NamedEp σ p)
    {x : Unit × State Unit} (hx : x ∈ ((removeAndRestartEpQueuedThread t p : SMonad Unit Unit) σ).1) :
    FinK x.2 ∧ ∀ c, Avail σ c → Avail x.2 c := by
  unfold removeAndRestartEpQueuedThread at hx
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem hx
  unfold tcbEpDequeue at h1
  obtain ⟨⟨ep, s0⟩, hg, d1⟩ := bind_mem h1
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
  obtain ⟨y0, hy0, hq0⟩ := h.ofEp hp
  rw [hk] at hy0; cases hy0
  obtain ⟨tc, htc, hts⟩ := hq0 t hmem
  have hst : (∃ d, tc.tcbState = .blockedOnSend p d) ∨ ∃ r d, tc.tcbState = .blockedOnReceive p r d := by
    have hts' : epBlocked tc.tcbState = some p := by
      cases ep with
      | idleEP => exact hts.elim
      | sendEP _ => exact hts
      | recvEP _ => exact hts
    generalize tc.tcbState = st at hts' ⊢
    cases st with
    | blockedOnSend q d => simp [epBlocked] at hts'; subst hts'; exact Or.inl ⟨d, rfl⟩
    | blockedOnReceive q r d => simp [epBlocked] at hts'; subst hts'; exact Or.inr ⟨r, d, rfl⟩
    | _ => simp [epBlocked] at hts'
  have hform : (removeAll t ep.epQueue = [] ∧ ep' = Endpoint.idleEP) ∨
      ep' = updateEpQueue ep (removeAll t ep.epQueue) true := by
    rw [hep']
    cases hr : removeAll t ep.epQueue with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons a l => exact Or.inr rfl
  have hsub : ∀ u ∈ ep'.epQueue, u ∈ ep.epQueue ∧ u ≠ t := by
    intro u hu
    have : u ∈ removeAll t ep.epQueue := by
      rcases hform with ⟨-, e⟩ | e
      · rw [e] at hu; simp [Endpoint.epQueue] at hu
      · rw [e] at hu
        cases ep <;> simpa [updateEpQueue, Endpoint.epQueue] using hu
    unfold removeAll at this
    rw [List.mem_filter] at this
    exact ⟨this.1, fun e => by simp [e] at this⟩
  have hshape : ∀ u ∈ ep'.epQueue, ∀ st, EpQueuedSt ep p st → EpQueuedSt ep' p st := by
    intro u hu st hs
    rcases hform with ⟨-, e⟩ | e
    · rw [e] at hu; simp [Endpoint.epQueue] at hu
    · rw [e]
      cases ep with
      | idleEP => exact hs.elim
      | sendEP _ => exact hs
      | recvEP _ => exact hs
  have K1 : FinK (updHeap s0 p (.endpoint ep')) := by
    refine h.setEp hk fun _ u hu => ?_
    obtain ⟨w, hw, hs⟩ := hq0 u (hsub u hu).1
    exact ⟨w, hw, hshape u hu _ hs⟩
  have A1 : ∀ c, Avail s0 c → Avail (updHeap s0 p (.endpoint ep')) c :=
    avail_write_fwd hk ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩ (fun ⟨_, e⟩ => by cases e)
      (fun _ _ e => by cases e)
  have htc1 : (updHeap s0 p (.endpoint ep')).kheap t = some (.tcb tc) := tcb_upd_ne hk (fun _ e => by cases e) htc
  have hq1 : ∀ y, (updHeap s0 p (.endpoint ep')).kheap p = some (.endpoint y) → t ∉ y.epQueue := by
    intro y hy hm
    rw [upd_eq] at hy
    cases hy
    exact (hsub t hm).2 rfl
  obtain ⟨⟨st, s2⟩, h3, g3⟩ := bind_mem h2
  unfold getThreadState at h3
  obtain ⟨tc', htc', e⟩ := threadGet_memF h3
  cases htc1.symm.trans htc'
  cases e
  obtain ⟨y6, hy6, g4⟩ := bind_mem g3
  have e6 := pure_mem hy6
  subst e6
  obtain ⟨⟨u7, s3⟩, h7, g7⟩ := bind_mem g4
  dsimp only at h7
  have mid : FinK s3 ∧ (∀ c, Avail (updHeap s0 p (.endpoint ep')) c → Avail s3 c) ∧ Unqueued s3 t := by
    -- the reserved Reply object, if any
    have noReply : (∀ r d, tc.tcbState ≠ .blockedOnReceive p (some r) d) → s3 = updHeap s0 p (.endpoint ep') →
        FinK s3 ∧ (∀ c, Avail (updHeap s0 p (.endpoint ep')) c → Avail s3 c) ∧ Unqueued s3 t := by
      rintro hno rfl
      exact ⟨K1, fun _ h => h, Unqueued.of_epDequeued K1 htc1 hst hq1 fun r d _ e => absurd e (hno r d)⟩
    by_cases hrecv : isBlockedOnReceive tc.tcbState
    swap
    · rw [if_neg hrecv] at h7
      have e : (u7, s3) = ((), updHeap s0 p (.endpoint ep')) := h7
      exact noReply (fun r d e' => hrecv ⟨p, some r, d, e'⟩) (congrArg Prod.snd e)
    rw [if_pos hrecv] at h7
    cases hro : replyObject tc.tcbState with
    | none =>
      rw [hro] at h7
      have e : (u7, s3) = ((), updHeap s0 p (.endpoint ep')) := h7
      refine noReply (fun r d e' => ?_) (congrArg Prod.snd e)
      rw [e'] at hro
      cases hro
    | some r =>
      rw [hro] at h7
      change (u7, s3) ∈ ((replyUnlinkTcb t r : SMonad Unit Unit) _).1 at h7
      have hrr : ∀ r' d, tc.tcbState = .blockedOnReceive p (some r') d → r' = r := by
        intro r' d e
        rw [e] at hro
        exact (Option.some.inj hro)
      unfold replyUnlinkTcb setReplyObjRef updateSkObjRef at h7
      obtain ⟨⟨rep, t1⟩, w1, v1⟩ := bind_mem h7
      have e1 : t1 = updHeap s0 p (.endpoint ep') ∧ (updHeap s0 p (.endpoint ep')).kheap r = some (.reply rep) := by
        obtain ⟨hk1, es1⟩ := getReply_mem w1
        exact ⟨es1, hk1⟩
      obtain ⟨rfl, hrk⟩ := e1
      obtain ⟨y8, w2, v2⟩ := bind_mem v1
      obtain ⟨-, e8⟩ := w2
      subst e8
      obtain ⟨⟨st9, t9⟩, w3, v3⟩ := bind_mem v2
      unfold getThreadState at w3
      obtain ⟨_, -, e9⟩ := threadGet_memF w3
      cases e9
      obtain ⟨y10, w4, v4⟩ := bind_mem v3
      obtain ⟨-, e10⟩ := w4
      subst e10
      obtain ⟨⟨u11, t11⟩, w5, v5⟩ := bind_mem v4
      obtain ⟨⟨rep2, t12⟩, w6, v6⟩ := bind_mem w5
      obtain ⟨hk2, es2⟩ := getReply_mem w6
      dsimp only at hk2 es2 v6
      subst es2
      cases hrk.symm.trans hk2
      obtain ⟨_, -, e11⟩ := setReply_mem v6
      cases e11
      have K2 := K1.setReply (z' := replyTcbUpdate (fun _ => none) rep) hrk (fun _ v hv => by cases hv)
      have A2 : ∀ c, Avail (updHeap s0 p (.endpoint ep')) c →
          Avail (updHeap (updHeap s0 p (.endpoint ep')) r (.reply (replyTcbUpdate (fun _ => none) rep))) c :=
        avail_write_fwd hrk ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩ (fun ⟨_, e⟩ => by cases e)
          (fun _ _ e => by cases e)
      have htc2 : (updHeap (updHeap s0 p (.endpoint ep')) r (.reply (replyTcbUpdate (fun _ => none) rep))).kheap t =
          some (.tcb tc) := tcb_upd_ne hrk (fun _ e => by cases e) htc1
      have hpr : p ≠ r := by
        rintro rfl
        rw [upd_eq] at hrk
        cases hrk
      have U2 : Unqueued (updHeap (updHeap s0 p (.endpoint ep')) r (.reply (replyTcbUpdate (fun _ => none) rep))) t := by
        refine Unqueued.of_epDequeued K2 htc2 hst (fun y hy => hq1 y (by rwa [upd_ne hpr] at hy))
          fun r' d z e hz he => ?_
        have := hrr r' d e
        subst this
        rw [upd_eq] at hz
        cases hz
        cases he
      obtain ⟨K3, A3, y3, hy3, hs3⟩ := setThreadState_K K2 U2 v5
      refine ⟨K3, fun c hc => A3 c (A2 c hc), Unqueued.of_free K3 hy3 ?_⟩
      rw [hs3]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> intro e <;> cases e
  obtain ⟨K3, A3, U3⟩ := mid
  obtain ⟨K4, A4⟩ := restartThreadIfNoFault_K hS K3 U3 g7
  exact ⟨K4, fun c hc => A4 c (A3 c (A1 c hc))⟩

theorem cancelAllIpc_K (hS : SchedKeepK) {σ : State Unit} (h : FinK σ) {p : ObjRef} (hp : NamedEp σ p)
    {x : Unit × State Unit} (hx : x ∈ ((cancelAllIpc p : SMonad Unit Unit) σ).1) : FinK x.2 := by
  unfold cancelAllIpc at hx
  obtain ⟨⟨ep, s0⟩, hg, h1⟩ := bind_mem hx
  obtain ⟨-, es⟩ := getEndpoint_mem hg
  dsimp only at es h1
  subst es
  have loop : ∀ (l : List ObjRef) (s : State Unit) (y : Unit × State Unit), FinK s → NamedEp s p →
      y ∈ ((NonDet.mapMx (fun t => removeAndRestartEpQueuedThread t p) l : SMonad Unit Unit) s).1 →
      FinK y.2 := by
    intro l
    induction l with
    | nil =>
      intro s y hk _ hy
      have e : y = ((), s) := hy
      subst e
      exact hk
    | cons a rest ih =>
      intro s y hk hns hy
      obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem (show y ∈ ((removeAndRestartEpQueuedThread a p >>= fun _ =>
        NonDet.mapMx (fun t => removeAndRestartEpQueuedThread t p) rest : SMonad Unit Unit) s).1 from hy)
      obtain ⟨K1, A1⟩ := restartEpWaiter_K hS hk hns h1
      exact ih s1 y K1 (hns.mono A1) h2
  have go : ∀ (q : List ObjRef), x ∈ ((NonDet.mapMx (fun t => removeAndRestartEpQueuedThread t p) q >>= fun _ =>
      rescheduleRequired : SMonad Unit Unit) s0).1 → FinK x.2 := by
    intro q hq
    obtain ⟨⟨u, s1⟩, h2, h3⟩ := bind_mem hq
    exact (KN.of_KS hS.resched _ (loop _ _ _ h hp h2) x h3).1
  cases ep with
  | idleEP =>
    have e : x = ((), s0) := h1
    rw [e]; exact h
  | sendEP q =>
    obtain ⟨y, hy, h⟩ := bind_mem h1
    have e := pure_mem hy
    subst e
    exact go q h
  | recvEP q =>
    obtain ⟨y, hy, h⟩ := bind_mem h1
    have e := pure_mem hy
    subst e
    exact go q h

end

end Fl4Proofs.P4
