/-
P4 (DESIGN.md §9), FinInv, AArch64: **`cancelIpc`, `replyRemove`, the scheduling-context unbindings and `suspend` keep
`K`.** `KT m`: `m` keeps `K`, the available caps and every thread's state and binding; reply-stack, scheduling-context,
yield and register writes are `KT`. The thread-state writes are of dequeued or unblocked threads. Tags: the
`SchedKeepK` interface (`P4/AcFinInvIpc`). No premises.
-/
import Fl4ProofsA64.P4.AcFinInvIpc

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

/-- `m` keeps `K`, the available caps and the states and bindings of threads. -/
def KT {α : Type} (m : SMonad Unit α) : Prop :=
  ∀ σ, FinK σ → ∀ x ∈ (m σ).1, FinK x.2 ∧ (∀ c, Avail σ c → Avail x.2 c) ∧
    ∀ t tc, σ.kheap t = some (.tcb tc) → ∃ tc', x.2.kheap t = some (.tcb tc') ∧ tc'.tcbState = tc.tcbState ∧
      tc'.tcbBoundNotification = tc.tcbBoundNotification

theorem KT.bind {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : KT m) (h2 : ∀ a, KT (f a)) :
    KT (m >>= f) := fun σ hk x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  obtain ⟨k1, a1, t1⟩ := h1 σ hk y hy
  obtain ⟨k2, a2, t2⟩ := h2 y.1 y.2 k1 x hx'
  refine ⟨k2, fun c hc => a2 c (a1 c hc), fun t tc h => ?_⟩
  obtain ⟨tc1, h1', e1, b1⟩ := t1 t tc h
  obtain ⟨tc2, h2', e2, b2⟩ := t2 t tc1 h1'
  exact ⟨tc2, h2', e2.trans e1, b2.trans b1⟩

/-- An operation that leaves the heap. -/
theorem KT.ofKH {α : Type} {m : SMonad Unit α} (h : KH m) : KT m := fun σ hk x hx => by
  have e := (h σ x hx).1
  exact ⟨hk.of_kheap e (h σ x hx).2, fun c => (avail_kh e c).2, fun t tc ht => ⟨tc, by rw [e]; exact ht, rfl, rfl⟩⟩

theorem KT.pure {α : Type} (a : α) : KT (Pure.pure a : SMonad Unit α) := KT.ofKH (KH.pure a)
theorem KT.gets {α : Type} (f : State Unit → α) : KT (NonDet.gets f : SMonad Unit α) := KT.ofKH (KH.gets f)
theorem KT.modify (f : State Unit → State Unit) (h : ∀ s, (f s).kheap = s.kheap)
    (a : ∀ s, (f s).archState.armAsidTable = s.archState.armAsidTable := by intro; rfl) :
    KT (NonDet.modify f : SMonad Unit Unit) := KT.ofKH (KH.modify f h a)
theorem KT.doMachineOp {α : Type} (m : NonDet MachineState α) : KT (Fl4SpecA64.doMachineOp m : SMonad Unit α) :=
  KT.ofKH (KH.doMachineOp m)
theorem KT.same {α : Type} {m : SMonad Unit α} (h : ∀ σ, ∀ x ∈ (m σ).1, x.2 = σ) : KT m :=
  KT.ofKH fun σ x hx => by rw [h σ x hx]; exact HeapSame.refl _
theorem KT.assert (c : Prop) : KT (NonDet.assert c : SMonad Unit Unit) := KT.same fun σ x hx => by
  obtain ⟨-, e⟩ := hx
  rw [e]
theorem KT.get : KT (NonDet.get : SMonad Unit (State Unit)) := KT.same fun σ x hx => by
  have e : x = (σ, σ) := hx
  rw [e]
theorem KT.fail {α : Type} : KT (NonDet.fail : SMonad Unit α) := fun σ _ x hx => by simp [NonDet.fail] at hx
theorem KT.assertOpt {α : Type} (o : Option α) : KT (NonDet.assertOpt o : SMonad Unit α) := by
  cases o with
  | none => exact KT.fail
  | some a => exact KT.pure a
theorem KT.when {c : Prop} [Decidable c] {m : SMonad Unit Unit} (h : KT m) : KT (NonDet.when c m) := by
  unfold NonDet.when
  split
  · exact h
  · exact KT.pure _
theorem KT.maybeM {α : Type} {f : α → SMonad Unit Unit} (h : ∀ a, KT (f a)) (o : Option α) :
    KT (NonDet.maybeM f o) := by
  unfold NonDet.maybeM
  cases o with
  | none => exact KT.pure _
  | some a => exact h a
theorem KT.mapMx {α β : Type} {f : α → SMonad Unit β} (h : ∀ a, KT (f a)) : ∀ l, KT (NonDet.mapMx f l)
  | [] => KT.pure ()
  | a :: l => show KT (f a >>= fun _ => NonDet.mapMx f l) from KT.bind (h a) fun _ => KT.mapMx h l

theorem KT.zipWithMx {α β γ : Type} {f : α → β → SMonad Unit γ} (h : ∀ a b, KT (f a b)) :
    ∀ l1 l2, KT (NonDet.zipWithMx f l1 l2)
  | a :: l, b :: l' => show KT (f a b >>= fun _ => NonDet.zipWithMx f l l') from
      KT.bind (h a b) fun _ => KT.zipWithMx h l l'
  | [], _ => KT.pure ()
  | _ :: _, [] => KT.pure ()

theorem KT.getsTheTcb (p : ObjRef) : KT (NonDet.getsThe (getTcb p) : SMonad Unit Tcb) := KT.ofKH (KH.getsThe _)
theorem KT.threadGet {α : Type} (f : Tcb → α) (p : ObjRef) : KT (Fl4SpecA64.threadGet f p : SMonad Unit α) := by
  unfold Fl4SpecA64.threadGet
  exact KT.bind (KT.getsTheTcb _) fun _ => KT.pure _
theorem KT.getObject (p : ObjRef) : KT (Fl4SpecA64.getObject p : SMonad Unit KernelObject) :=
  KT.same fun σ x hx => by
    obtain ⟨_, -, e⟩ := getObject_memC hx
    rw [e]
theorem KT.getCap (sl : CslotPtr) : KT (Fl4SpecA64.getCap sl : SMonad Unit Cap) :=
  KT.same fun _ _ hx => (getCap_memC hx).2
theorem KT.getSchedContext (p : ObjRef) : KT (Fl4SpecA64.getSchedContext p : SMonad Unit SchedContext) := by
  unfold Fl4SpecA64.getSchedContext
  refine KT.bind (KT.getObject _) fun o => ?_
  cases o <;> first | exact KT.pure _ | exact KT.fail
theorem KT.getSkObjRef {α : Type} [Nonempty α] (C : α → KernelObject) (f : α → Option ObjRef) (p : ObjRef) :
    KT (Fl4SpecA64.getSkObjRef C f p : SMonad Unit (Option ObjRef)) := by
  unfold Fl4SpecA64.getSkObjRef getSimpleKo
  refine KT.bind (KT.bind (KT.getObject _) fun o => KT.bind (KT.assert _) fun _ => ?_) fun _ => KT.pure _
  split
  · exact KT.pure _
  · exact KT.fail

/-! ## Writes -/

/-- A TCB write keeping state, binding and cap slots. -/
theorem kt_tcb {σ : State Unit} (hk : FinK σ) {t : ObjRef} {x x' : Tcb} (h : σ.kheap t = some (.tcb x))
    (hs : x'.tcbState = x.tcbState) (hb : x'.tcbBoundNotification = x.tcbBoundNotification)
    (hc : capOf (.tcb x') = capOf (.tcb x)) :
    FinK (updHeap σ t (.tcb x')) ∧ (∀ c, Avail σ c → Avail (updHeap σ t (.tcb x')) c) ∧
      ∀ u tc, σ.kheap u = some (.tcb tc) → ∃ tc', (updHeap σ t (.tcb x')).kheap u = some (.tcb tc') ∧
        tc'.tcbState = tc.tcbState ∧ tc'.tcbBoundNotification = tc.tcbBoundNotification := by
  obtain ⟨o, c⟩ := kv_tcb h hs hb hc
  refine ⟨hk.keep o c, ?_, fun u tc hu => o.tcb u tc hu⟩
  exact avail_write_fwd h ⟨hc, fun _ => ⟨x, rfl⟩, fun _ _ e => by cases e⟩ (fun _ => ⟨_, rfl⟩) (fun _ _ e => by cases e)

theorem KT.threadSet (f : Tcb → Tcb) (t : ObjRef) (hs : ∀ x, (f x).tcbState = x.tcbState)
    (hb : ∀ x, (f x).tcbBoundNotification = x.tcbBoundNotification) (hc : ∀ x, capOf (.tcb (f x)) = capOf (.tcb x)) :
    KT (Fl4SpecA64.threadSet f t : SMonad Unit Unit) := fun σ hk x hx => by
  obtain ⟨tc, h, e⟩ := threadSet_memF hx
  rw [e]
  exact kt_tcb hk h (hs _) (hb _) (hc _)

theorem KT.asUser {α : Type} (t : ObjRef) (f : UserMonad α) : KT (Fl4SpecA64.asUser t f : SMonad Unit α) := by
  intro σ hk x hx
  obtain ⟨o, c⟩ := FKV.asUser t f σ x hx
  refine ⟨hk.keep o c, ?_, fun u tc hu => o.tcb u tc hu⟩
  unfold Fl4SpecA64.asUser at hx
  obtain ⟨⟨tc, s0⟩, h1, g1⟩ := bind_mem hx
  obtain ⟨hkt, es⟩ := getsTheTcb_mem h1
  dsimp only at hkt es g1
  subst es
  obtain ⟨y2, h2, g2⟩ := bind_mem g1
  have e2 := pure_mem h2
  subst e2
  obtain ⟨⟨⟨a, uc'⟩, s3⟩, h3, g3⟩ := bind_mem g2
  have es3 : s3 = s0 := by
    unfold NonDet.selectF at h3
    exact h3.2
  subst es3
  obtain ⟨y4, h4, g4⟩ := bind_mem g3
  have e4 := pure_mem h4
  subst e4
  obtain ⟨⟨u, s5⟩, h5, g5⟩ := bind_mem g4
  obtain ⟨-, -, e5⟩ := setObject_memC h5
  cases e5
  have e6 := pure_mem g5
  rw [e6]
  exact (kt_tcb (x' := { tc with tcbArch := archTcbContextSet uc' tc.tcbArch }) hk hkt rfl rfl rfl).2.1

theorem KT.updateSchedContext (p : ObjRef) (f : SchedContext → SchedContext) :
    KT (Fl4SpecA64.updateSchedContext p f : SMonad Unit Unit) := by
  intro σ hk x hx
  unfold Fl4SpecA64.updateSchedContext at hx
  obtain ⟨y, hy, g⟩ := bind_mem hx
  obtain ⟨ko, h, e⟩ := getObject_memC hy
  subst e
  cases ko with
  | schedContext sc n =>
    obtain ⟨-, -, e⟩ := setObject_memC g
    rw [e]
    have cs : CapSame (.schedContext sc n) (.schedContext (f sc) n) :=
      ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩
    have ne : ∀ q (o : KernelObject), (∀ s k, o ≠ .schedContext s k) →
        ((updHeap σ p (.schedContext (f sc) n)).kheap q = some o ↔ σ.kheap q = some o) := by
      intro q o ho
      by_cases hq : q = p
      · subst hq
        rw [upd_eq, h]
        exact ⟨fun e => absurd (Option.some.inj e).symm (ho _ _), fun e => absurd (Option.some.inj e).symm (ho _ _)⟩
      · rw [upd_ne hq]
    have o : ObjKeep σ (updHeap σ p (.schedContext (f sc) n)) :=
      { ra := RootAlignedA.upd h (by simp [IsVsObj]) (by simp [IsVsObj])
        ep := fun q y => ne q _ (by simp), ntfn := fun q y => ne q _ (by simp)
        reply := fun q y => ne q _ (by simp), tcb := fun t y hy => ⟨y, (ne t _ (by simp)).2 hy, rfl, rfl⟩ }
    exact ⟨hk.keep o fun c _ => avail_write h cs c,
      avail_write_fwd h cs (fun ⟨_, e⟩ => by cases e) (fun _ _ e => by cases e), fun u tc hu => o.tcb u tc hu⟩
  | _ => simp [NonDet.fail] at g

/-- Changing a notification's bound scheduling context. -/
theorem KT.setNtfnSc (p : ObjRef) (v : Option ObjRef) :
    KT (setNtfnObjRef ntfnScUpdate p v : SMonad Unit Unit) := by
  intro σ hk x hx
  unfold setNtfnObjRef updateSkObjRef at hx
  obtain ⟨⟨nt, s0⟩, hg, g⟩ := bind_mem hx
  obtain ⟨h, es⟩ := getNotification_mem hg
  dsimp only at h es g
  subst es
  obtain ⟨_, -, e⟩ := setNotification_mem g
  rw [e]
  refine ⟨hk.setNtfn h (fun hn q hq u hu => ?_) (fun hn t ht => ?_), ?_,
    fun u tc hu => ⟨tc, tcb_upd_ne h (fun _ e => by cases e) hu, rfl, rfl⟩⟩
  · obtain ⟨y, hy, h1, -⟩ := hk.ofNtfn hn
    cases h.symm.trans hy
    exact h1 q hq u hu
  · obtain ⟨y, hy, -, h2⟩ := hk.ofNtfn hn
    cases h.symm.trans hy
    exact h2 t ht
  · exact avail_write_fwd h ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩ (fun ⟨_, e⟩ => by cases e)
      (fun _ _ e => by cases e)

/-- Changing a Reply object's scheduling-context link. -/
theorem KT.setReplySc (p : ObjRef) (v : Option ObjRef) :
    KT (setReplyObjRef replyScUpdate p v : SMonad Unit Unit) := by
  intro σ hk x hx
  unfold setReplyObjRef updateSkObjRef at hx
  obtain ⟨⟨rep, s0⟩, hg, g⟩ := bind_mem hx
  obtain ⟨h, es⟩ := getReply_mem hg
  dsimp only at h es g
  subst es
  obtain ⟨_, -, e⟩ := setReply_mem g
  rw [e]
  refine ⟨hk.setReply h (fun hn t ht => ?_), ?_,
    fun u tc hu => ⟨tc, tcb_upd_ne h (fun _ e => by cases e) hu, rfl, rfl⟩⟩
  · obtain ⟨z, hz, h1⟩ := hk.ofReply hn
    cases h.symm.trans hz
    exact h1 t ht
  · exact avail_write_fwd h ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩ (fun ⟨_, e⟩ => by cases e)
      (fun _ _ e => by cases e)

theorem KT.tcbSchedAction (a : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) :
    KT (Fl4SpecA64.tcbSchedAction a t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.tcbSchedAction getTcbQueue setTcbQueue
  exact KT.bind (KT.threadGet _ _) fun _ => KT.bind (KT.threadGet _ _) fun _ =>
    KT.bind (KT.bind (KT.gets _) fun _ => KT.pure _) fun _ => KT.bind (KT.pure _) fun _ => KT.modify _ fun _ => rfl

theorem KT.tcbReleaseRemove (t : ObjRef) : KT (Fl4SpecA64.tcbReleaseRemove t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.tcbReleaseRemove setReleaseQueue
  exact KT.bind (KT.gets _) fun _ => KT.bind (KT.when (KT.modify _ fun _ => rfl)) fun _ =>
    KT.bind (KT.pure _) fun _ => KT.modify _ fun _ => rfl

theorem KT.resched (hS : SchedKeepK) : KT (rescheduleRequired : SMonad Unit Unit) := fun σ hk x hx => by
  obtain ⟨o, a⟩ := hS.resched σ x hx
  exact ⟨hk.keep o fun c _ => (a c).1, fun c => (a c).2, fun u tc hu => o.tcb u tc hu⟩

theorem KT.testReschedule (hS : SchedKeepK) (t : ObjRef) : KT (Fl4SpecA64.testReschedule t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.testReschedule
  exact KT.bind (KT.gets _) fun _ => KT.bind (KT.gets _) fun _ => KT.bind (KT.pure _) fun _ =>
    KT.when (KT.resched hS)

theorem KT.schedContextDonate (hS : SchedKeepK) (sc t : ObjRef) :
    KT (Fl4SpecA64.schedContextDonate sc t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextDonate getScObjRef setScObjRef setTcbObjRef
  refine KT.bind (KT.bind (KT.getSchedContext _) fun _ => KT.pure _) fun o => ?_
  refine KT.bind (KT.when ?_) fun _ => KT.bind (KT.updateSchedContext _ _) fun _ =>
    KT.threadSet _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  exact KT.bind (KT.assertOpt _) fun _ => KT.bind (KT.tcbSchedAction _ _) fun _ =>
    KT.bind (KT.tcbReleaseRemove _) fun _ =>
    KT.bind (KT.threadSet _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) fun _ => KT.testReschedule hS _

theorem KT.replyUnlinkSc (sc r : ObjRef) : KT (Fl4SpecA64.replyUnlinkSc sc r : SMonad Unit Unit) := by
  unfold Fl4SpecA64.replyUnlinkSc NonDet.liftM
  have getR : KT (getReply r : SMonad Unit Reply) := KT.same fun _ _ hx => (getReply_mem hx).2
  refine KT.bind (KT.bind (KT.getSchedContext _) fun _ => KT.pure _) fun l => KT.bind getR fun rep => ?_
  split
  all_goals
    repeat' first
      | exact KT.pure _
      | exact KT.assert _
      | exact KT.setReplySc _ _
      | exact KT.updateSchedContext _ _
      | refine KT.bind ?_ (fun _ => ?_)
      | split

/-- One `KT` step before a continuation that needs the thread still waiting for the reply. -/
theorem kt_step {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (hm : KT m) {t r : ObjRef}
    {P : State Unit → Prop}
    (hf : ∀ a (s : State Unit), FinK s → (∃ y, s.kheap t = some (.tcb y) ∧ y.tcbState = .blockedOnReply r) →
      ∀ x ∈ (f a s).1, P x.2)
    (s : State Unit) (hk : FinK s) (hb : ∃ y, s.kheap t = some (.tcb y) ∧ y.tcbState = .blockedOnReply r) :
    ∀ x ∈ ((m >>= f) s).1, P x.2 := by
  intro x hx
  obtain ⟨y, hy, hys⟩ := hb
  obtain ⟨z, hz, hx'⟩ := bind_mem hx
  obtain ⟨k, -, T⟩ := hm s hk z hz
  obtain ⟨y', hy', es, -⟩ := T t y hy
  exact hf z.1 z.2 k ⟨y', hy', es.trans hys⟩ x hx'

/-! ## Dequeues -/

theorem epDequeue_K {σ : State Unit} (h : FinK σ) {t p : ObjRef} {x : Unit × State Unit}
    (hx : x ∈ ((tcbEpDequeue t p : SMonad Unit Unit) σ).1) :
    FinK x.2 ∧ (∀ u tc, σ.kheap u = some (.tcb tc) → x.2.kheap u = some (.tcb tc)) ∧
      ∀ y, x.2.kheap p = some (.endpoint y) → t ∉ y.epQueue := by
  unfold tcbEpDequeue at hx
  obtain ⟨⟨ep, s0⟩, hg, d1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getEndpoint_mem hg
  dsimp only at hk es d1
  subst es
  obtain ⟨y2, hy2, d2⟩ := bind_mem d1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, d3⟩ := bind_mem d2
  obtain ⟨-, e3⟩ := hy3
  subst e3
  obtain ⟨y4, hy4, d4⟩ := bind_mem d3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨y5, hy5, d5⟩ := bind_mem d4
  have e5 := pure_mem hy5
  subst e5
  dsimp only at d5
  obtain ⟨old, -, e1⟩ := setEndpoint_mem d5
  rw [e1]
  set ep' := (match removeAll t ep.epQueue with
    | [] => Endpoint.idleEP
    | _ => updateEpQueue ep (removeAll t ep.epQueue) true) with hep'
  have hform : ep' = Endpoint.idleEP ∨ ep' = updateEpQueue ep (removeAll t ep.epQueue) true := by
    rw [hep']
    cases removeAll t ep.epQueue with
    | nil => exact Or.inl rfl
    | cons a l => exact Or.inr rfl
  have hsub : ∀ u ∈ ep'.epQueue, u ∈ ep.epQueue ∧ u ≠ t := by
    intro u hu
    have : u ∈ removeAll t ep.epQueue := by
      rcases hform with e | e
      · rw [e] at hu; simp [Endpoint.epQueue] at hu
      · rw [e] at hu
        cases ep <;> simpa [updateEpQueue, Endpoint.epQueue] using hu
    unfold removeAll at this
    rw [List.mem_filter] at this
    exact ⟨this.1, fun e => by simp [e] at this⟩
  have hshape : ∀ u ∈ ep'.epQueue, ∀ st, EpQueuedSt ep p st → EpQueuedSt ep' p st := by
    intro u hu st hs
    rcases hform with e | e
    · rw [e] at hu; simp [Endpoint.epQueue] at hu
    · rw [e]
      cases ep with
      | idleEP => exact hs.elim
      | sendEP _ => exact hs
      | recvEP _ => exact hs
  refine ⟨h.setEp hk fun hn u hu => ?_, fun u tc hu => tcb_upd_ne hk (fun _ e => by cases e) hu, fun y hy hm => ?_⟩
  · obtain ⟨y, hy, hq⟩ := h.ofEp hn
    cases hk.symm.trans hy
    obtain ⟨w, hw, hs⟩ := hq u (hsub u hu).1
    exact ⟨w, hw, hshape u hu _ hs⟩
  · rw [upd_eq] at hy
    cases hy
    exact (hsub t hm).2 rfl

theorem ntfnDequeue_K {σ : State Unit} (h : FinK σ) {t n : ObjRef} {x : Unit × State Unit}
    (hx : x ∈ ((tcbNtfnDequeue t n : SMonad Unit Unit) σ).1) :
    FinK x.2 ∧ (∀ u tc, σ.kheap u = some (.tcb tc) → x.2.kheap u = some (.tcb tc)) ∧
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
  rw [e1]
  obtain ⟨q, hobj⟩ : ∃ q, nt.ntfnObj = .waitingNtfn q := by
    have hmem' : t ∈ nt.ntfnObj.ntfnQueue := hmem
    cases e : nt.ntfnObj with
    | waitingNtfn q => exact ⟨q, rfl⟩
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
  refine ⟨h.setNtfn hk (fun hn q' h' u hu => ?_) (fun hn v hv => ?_),
    fun u tc hu => tcb_upd_ne hk (fun _ e => by cases e) hu, fun y q' hy hq' hm => ?_⟩
  · obtain ⟨y, hy, h1, -⟩ := h.ofNtfn hn
    cases hk.symm.trans hy
    exact h1 q hobj u (hrest q' h' u hu).1
  · obtain ⟨y, hy, -, h2⟩ := h.ofNtfn hn
    cases hk.symm.trans hy
    exact h2 v hv
  · rw [upd_eq] at hy
    cases hy
    exact (hrest q' hq' t hm).2 rfl

theorem Unqueued.of_ntfnDequeued {σ : State Unit} (h : FinK σ) {t n : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (hst : x.tcbState = .blockedOnNotification n)
    (hq : ∀ y q, σ.kheap n = some (.notification y) → y.ntfnObj = .waitingNtfn q → t ∉ q) : Unqueued σ t where
  ep p y hn hy hm := by
    obtain ⟨y', hy', hq'⟩ := h.ofEp hn
    cases hy.symm.trans hy'
    obtain ⟨w, hw, hs⟩ := hq' t hm
    cases hk.symm.trans hw
    rw [hst] at hs
    cases y with
    | idleEP => exact hs
    | sendEP _ => obtain ⟨d, e⟩ := hs; cases e
    | recvEP _ => obtain ⟨r, d, e⟩ := hs; cases e
  ntfn p y q hn hy hqs hm := by
    obtain ⟨y', hy', hq', -⟩ := h.ofNtfn hn
    cases hy.symm.trans hy'
    obtain ⟨w, hw, hs⟩ := hq' q hqs t hm
    cases hk.symm.trans hw
    rw [hst] at hs
    cases hs
    exact hq y q hy hqs hm
  reply r z hn hz he := by
    obtain ⟨z', hz', hq'⟩ := h.ofReply hn
    cases hz.symm.trans hz'
    obtain ⟨w, hw, hs⟩ := hq' t he
    cases hk.symm.trans hw
    rw [hst] at hs
    rcases hs with e | ⟨ep, d, e⟩ <;> cases e

theorem freeSt_inactive : FreeSt .inactive := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> intro e <;> cases e

/-- `replyUnlinkTcb` of a thread waiting for the reply, or receiving with the Reply object reserved and already
dequeued. -/
theorem replyUnlinkTcb_K {σ : State Unit} (h : FinK σ) {t r : ObjRef} {x : Unit × State Unit}
    (hq : ∀ tc, σ.kheap t = some (.tcb tc) → ∀ p d, tc.tcbState = .blockedOnReceive p (some r) d →
      ∀ y, σ.kheap p = some (.endpoint y) → t ∉ y.epQueue)
    (hx : x ∈ ((replyUnlinkTcb t r : SMonad Unit Unit) σ).1) :
    FinK x.2 ∧ ∃ tc, x.2.kheap t = some (.tcb tc) ∧ FreeSt tc.tcbState := by
  unfold replyUnlinkTcb setReplyObjRef updateSkObjRef at hx
  obtain ⟨⟨rep, s0⟩, w1, v1⟩ := bind_mem hx
  obtain ⟨hrk, es⟩ := getReply_mem w1
  dsimp only at hrk es v1
  subst s0
  obtain ⟨y2, w2, v2⟩ := bind_mem v1
  obtain ⟨-, e2⟩ := w2
  subst e2
  obtain ⟨⟨st, s1⟩, w3, v3⟩ := bind_mem v2
  unfold getThreadState at w3
  obtain ⟨tc, htc, e3⟩ := threadGet_memF w3
  cases e3
  obtain ⟨y4, w4, v4⟩ := bind_mem v3
  obtain ⟨hst, e4⟩ := w4
  subst e4
  dsimp only at hst
  obtain ⟨⟨u5, s5⟩, w5, v5⟩ := bind_mem v4
  obtain ⟨⟨rep2, s6⟩, w6, v6⟩ := bind_mem w5
  obtain ⟨hrk2, es6⟩ := getReply_mem w6
  dsimp only at hrk2 es6 v6
  subst s6
  cases hrk.symm.trans hrk2
  obtain ⟨_, -, e5⟩ := setReply_mem v6
  cases e5
  have K2 := h.setReply (z' := replyTcbUpdate (fun _ => none) rep) hrk (fun _ v hv => by cases hv)
  have htc2 := tcb_upd_ne (new := .reply (replyTcbUpdate (fun _ => none) rep)) hrk (fun _ e => by cases e) htc
  have U : Unqueued (updHeap σ r (.reply (replyTcbUpdate (fun _ => none) rep))) t := by
    have back : ∀ p y, (updHeap σ r (.reply (replyTcbUpdate (fun _ => none) rep))).kheap p = some (.endpoint y) →
        σ.kheap p = some (.endpoint y) := by
      intro p y hy
      by_cases e : p = r
      · subst e; rw [upd_eq] at hy; cases hy
      · rwa [upd_ne e] at hy
    refine ⟨fun p y hn hy hm => ?_, fun p y q hn hy hqs hm => ?_, fun r' z hn hz he => ?_⟩
    · obtain ⟨y', hy', hq'⟩ := K2.ofEp hn
      cases hy.symm.trans hy'
      obtain ⟨w, hw, hs⟩ := hq' t hm
      cases htc2.symm.trans hw
      cases y with
      | idleEP => exact hs
      | sendEP _ =>
        obtain ⟨d, e⟩ := hs
        rcases hst with e' | ⟨ep, d', e'⟩ <;> rw [e'] at e <;> cases e
      | recvEP _ =>
        obtain ⟨rr, d, e⟩ := hs
        rcases hst with e' | ⟨ep, d', e'⟩
        · rw [e'] at e; cases e
        · rw [e'] at e
          cases e
          exact hq tc htc _ _ e' _ (back _ _ hy) hm
    · obtain ⟨y', hy', hq', -⟩ := K2.ofNtfn hn
      cases hy.symm.trans hy'
      obtain ⟨w, hw, hs⟩ := hq' q hqs t hm
      cases htc2.symm.trans hw
      rcases hst with e' | ⟨ep, d', e'⟩ <;> rw [e'] at hs <;> cases hs
    · obtain ⟨z', hz', hq'⟩ := K2.ofReply hn
      cases hz.symm.trans hz'
      obtain ⟨w, hw, hs⟩ := hq' t he
      cases htc2.symm.trans hw
      have : r' = r := by
        rcases hs with e | ⟨ep, d, e⟩
        · rcases hst with e' | ⟨ep', d', e'⟩
          · rw [e'] at e; cases e; rfl
          · rw [e'] at e; cases e
        · rcases hst with e' | ⟨ep', d', e'⟩
          · rw [e'] at e; cases e
          · rw [e'] at e; cases e; rfl
      subst this
      rw [upd_eq] at hz
      cases hz
      cases he
  obtain ⟨K3, -, y3, hy3, hs3⟩ := setThreadState_K K2 U v5
  exact ⟨K3, y3, hy3, hs3 ▸ freeSt_inactive⟩

/-! ## `cancelIpc` -/

/-- The result of cancelling: `K`, and the thread is not blocked. -/
def Cancelled (t : ObjRef) (σ : State Unit) : Prop :=
  FinK σ ∧ ∃ tc, σ.kheap t = some (.tcb tc) ∧ FreeSt tc.tcbState

theorem inactive_K {σ : State Unit} (h : FinK σ) {t : ObjRef} (u : Unqueued σ t) {x : Unit × State Unit}
    (hx : x ∈ ((setThreadState t .inactive : SMonad Unit Unit) σ).1) : Cancelled t x.2 := by
  obtain ⟨K, -, y, hy, hs⟩ := setThreadState_K h u hx
  exact ⟨K, y, hy, hs ▸ freeSt_inactive⟩

theorem replyRemoveTcb_K {σ : State Unit} (h : FinK σ) {t r : ObjRef} {x : Unit × State Unit}
    (hx : x ∈ ((replyRemoveTcb t r : SMonad Unit Unit) σ).1) : Cancelled t x.2 := by
  unfold replyRemoveTcb at hx
  obtain ⟨⟨st, s0⟩, w1, v1⟩ := bind_mem hx
  unfold getThreadState at w1
  obtain ⟨tc, htc, e1⟩ := threadGet_memF w1
  cases e1
  obtain ⟨y2, w2, v2⟩ := bind_mem v1
  obtain ⟨hst, e2⟩ := w2
  subst e2
  dsimp only at hst
  obtain ⟨⟨o, s1⟩, w3, v3⟩ := bind_mem v2
  have e3 : (o, s1) = (scWithReply r σ, σ) := w3
  cases e3
  have fin : ∀ (s : State Unit), FinK s → (∃ y, s.kheap t = some (.tcb y) ∧ y.tcbState = .blockedOnReply r) →
      ∀ x ∈ ((replyUnlinkTcb t r : SMonad Unit Unit) s).1, Cancelled t x.2 := by
    intro s hk ⟨y, hy, hys⟩ x hx
    exact replyUnlinkTcb_K hk (fun tc' h' p d e => by
      cases hy.symm.trans h'
      rw [hys] at e
      cases e) hx
  have hb : ∃ y, σ.kheap t = some (.tcb y) ∧ y.tcbState = .blockedOnReply r := ⟨tc, htc, hst⟩
  cases ho : scWithReply r σ with
  | none =>
    rw [ho] at v3
    first
    | exact fin σ h hb x v3
    | (obtain ⟨z, hz, g⟩ := bind_mem v3
       have e := pure_mem hz
       subst e
       exact fin σ h hb x g)
  | some sc =>
    rw [ho] at v3
    dsimp only at v3
    unfold NonDet.liftM at v3
    refine kt_step (P := Cancelled t) (KT.bind (KT.getSchedContext _) fun _ => KT.pure _) (fun _ => ?_) σ h hb x v3
    refine kt_step (KT.getSkObjRef _ _ _) fun _ => ?_
    refine kt_step (KT.assert _) fun _ => ?_
    refine kt_step (KT.updateSchedContext _ _) fun _ => ?_
    refine kt_step (KT.setReplySc _ _) fun _ => ?_
    exact fin

theorem cancelIpc_K {σ : State Unit} (h : FinK σ) {t : ObjRef} {x : Unit × State Unit}
    (hx : x ∈ ((cancelIpc t : SMonad Unit Unit) σ).1) : Cancelled t x.2 := by
  unfold cancelIpc at hx
  obtain ⟨⟨st, s0⟩, w1, v1⟩ := bind_mem hx
  unfold getThreadState at w1
  obtain ⟨tc, htc, e1⟩ := threadGet_memF w1
  cases e1
  obtain ⟨⟨u2, s2⟩, w2, v2⟩ := bind_mem v1
  obtain ⟨K2, -, T2⟩ := KT.threadSet (fun tcb => { tcb with tcbFault := none }) t (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) σ h _ w2
  obtain ⟨tc2, htc2, es2, -⟩ := T2 t tc htc
  have blocked : ∀ (rp : Option ObjRef), ((∃ p d, tc.tcbState = .blockedOnSend p d) ∧ rp = none) ∨
      (∃ p d, tc.tcbState = .blockedOnReceive p rp d) →
      x ∈ ((blockedCancelIpc tc.tcbState t rp : SMonad Unit Unit) s2).1 → Cancelled t x.2 := by
    intro rp hshape hb
    unfold blockedCancelIpc getBlockingObject at hb
    obtain ⟨⟨p, s3⟩, w3, v3⟩ := bind_mem hb
    have hp : epBlocked tc.tcbState = some p ∧ s3 = s2 := by
      cases he : epBlocked tc.tcbState with
      | none => rw [he] at w3; simp [NonDet.assertOpt, NonDet.fail] at w3
      | some q =>
        rw [he] at w3
        have e : (p, s3) = (q, s2) := w3
        cases e
        exact ⟨rfl, rfl⟩
    obtain ⟨hp, e3⟩ := hp
    subst e3
    have hst : (∃ d, tc.tcbState = .blockedOnSend p d) ∨ ∃ r d, tc.tcbState = .blockedOnReceive p r d := by
      rcases hshape with ⟨⟨q, d, e⟩, -⟩ | ⟨q, d, e⟩
      · rw [e] at hp; cases hp; exact Or.inl ⟨d, e⟩
      · rw [e] at hp; cases hp; exact Or.inr ⟨rp, d, e⟩
    obtain ⟨⟨u4, s4⟩, w4, v4⟩ := bind_mem v3
    obtain ⟨K4, same4, hq4⟩ := epDequeue_K K2 w4
    have htc4 := same4 t tc2 htc2
    have hst4 : (∃ d, tc2.tcbState = .blockedOnSend p d) ∨ ∃ r d, tc2.tcbState = .blockedOnReceive p r d := es2 ▸ hst
    cases rp with
    | none =>
      have v5 : x ∈ ((setThreadState t .inactive : SMonad Unit Unit) s4).1 := by
        first
        | exact v4
        | (obtain ⟨z, hz, g⟩ := bind_mem v4
           have e := pure_mem hz
           subst e
           exact g)
      refine inactive_K K4 (Unqueued.of_epDequeued K4 htc4 hst4 hq4 fun r d _ e => ?_) v5
      rcases hshape with ⟨⟨q, d', e'⟩, -⟩ | ⟨q, d', e'⟩
      · rw [es2, e'] at e; cases e
      · rw [es2, e'] at e; cases e
    | some r =>
      obtain ⟨⟨u5, s5⟩, w5, v5⟩ := bind_mem v4
      change (u5, s5) ∈ ((replyUnlinkTcb t r : SMonad Unit Unit) s4).1 at w5
      obtain ⟨K5, tc5, htc5, hf5⟩ := replyUnlinkTcb_K K4 (fun tc' h' p' d' e y hy => by
        cases htc4.symm.trans h'
        have : p' = p := by
          rcases hst4 with ⟨d, e'⟩ | ⟨r', d, e'⟩ <;> rw [e'] at e <;> cases e
          rfl
        subst this
        exact hq4 y hy) w5
      exact inactive_K K5 (Unqueued.of_free K5 htc5 hf5) v5
  have other : FreeSt tc.tcbState → x = ((), s2) → Cancelled t x.2 := by
    rintro hf rfl
    exact ⟨K2, tc2, htc2, es2 ▸ hf⟩
  have free : ∀ st : ThreadState, (∀ p d, st ≠ .blockedOnSend p d) → (∀ p r d, st ≠ .blockedOnReceive p r d) →
      (∀ n, st ≠ .blockedOnNotification n) → (∀ r, st ≠ .blockedOnReply r) → FreeSt st :=
    fun _ a b c d => ⟨a, b, c, d⟩
  dsimp only at v2
  cases hs : tc.tcbState with
  | blockedOnSend p d =>
    rw [hs] at v2
    exact blocked none (Or.inl ⟨⟨p, d, hs⟩, rfl⟩) (hs ▸ v2)
  | blockedOnReceive p rp d =>
    rw [hs] at v2
    exact blocked rp (Or.inr ⟨p, d, hs⟩) (hs ▸ v2)
  | blockedOnNotification n =>
    rw [hs] at v2
    change x ∈ ((cancelSignal t n : SMonad Unit Unit) s2).1 at v2
    unfold cancelSignal at v2
    obtain ⟨⟨u3, s3⟩, w3, v3⟩ := bind_mem v2
    obtain ⟨K3, same3, hq3⟩ := ntfnDequeue_K K2 w3
    exact inactive_K K3 (Unqueued.of_ntfnDequeued K3 (same3 t tc2 htc2) (es2.trans hs) hq3) v3
  | blockedOnReply r =>
    rw [hs] at v2
    exact replyRemoveTcb_K K2 v2
  | _ =>
    rw [hs] at v2
    refine other ?_ v2
    rw [hs]
    refine free _ ?_ ?_ ?_ ?_ <;> intros <;> intro e <;> cases e

/-- `replyRemove` of a thread waiting for the reply. -/
theorem replyRemove_K (hS : SchedKeepK) {σ : State Unit} (h : FinK σ) {t r : ObjRef} {tc : Tcb}
    (htc : σ.kheap t = some (.tcb tc)) (hs : tc.tcbState = .blockedOnReply r) {x : Unit × State Unit}
    (hx : x ∈ ((replyRemove t r : SMonad Unit Unit) σ).1) : FinK x.2 := by
  unfold replyRemove at hx
  have fin : ∀ (s : State Unit), FinK s → (∃ y, s.kheap t = some (.tcb y) ∧ y.tcbState = .blockedOnReply r) →
      ∀ x ∈ ((replyUnlinkTcb t r : SMonad Unit Unit) s).1, FinK x.2 := by
    intro s hk ⟨y, hy, hys⟩ x hx
    exact (replyUnlinkTcb_K hk (fun tc' h' p d e => by
      cases hy.symm.trans h'
      rw [hys] at e
      cases e) hx).1
  have getR : KT (getReply r : SMonad Unit Reply) := KT.same fun _ _ hx => (getReply_mem hx).2
  have hb : ∃ y, σ.kheap t = some (.tcb y) ∧ y.tcbState = .blockedOnReply r := ⟨tc, htc, hs⟩
  refine kt_step (P := FinK) getR (fun rep => ?_) σ h hb x hx
  refine kt_step (KT.assert _) fun _ => ?_
  refine kt_step (KT.gets _) fun o => ?_
  cases o with
  | none =>
    intro s hk hbs x hx
    first
    | exact fin s hk hbs x hx
    | (obtain ⟨z, hz, g⟩ := bind_mem hx
       have e := pure_mem hz
       subst e
       exact fin s hk hbs x g)
  | some sc =>
    dsimp only
    unfold NonDet.liftM getTcbObjRef
    refine kt_step (KT.bind (KT.getSchedContext _) fun _ => KT.pure _) fun _ => ?_
    refine kt_step (KT.threadGet _ _) fun _ => ?_
    refine kt_step (KT.replyUnlinkSc _ _) fun _ => ?_
    refine kt_step (KT.when (KT.schedContextDonate hS _ _)) fun _ => ?_
    exact fin

/-! ## Scheduling-context unbindings -/

theorem KT.doUnbindNtfnSc (n sc : ObjRef) : KT (Fl4SpecA64.doUnbindNtfnSc n sc : SMonad Unit Unit) := by
  unfold Fl4SpecA64.doUnbindNtfnSc setScObjRef
  exact KT.bind (KT.setNtfnSc _ _) fun _ => KT.updateSchedContext _ _

theorem KT.schedContextMaybeUnbindNtfn (n : ObjRef) :
    KT (Fl4SpecA64.schedContextMaybeUnbindNtfn n : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextMaybeUnbindNtfn getNtfnObjRef
  exact KT.bind (KT.getSkObjRef _ _ _) fun _ => KT.maybeM (fun _ => KT.doUnbindNtfnSc _ _) _

theorem KT.schedContextUnbindNtfn (sc : ObjRef) : KT (Fl4SpecA64.schedContextUnbindNtfn sc : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextUnbindNtfn getScObjRef
  exact KT.bind (KT.bind (KT.getSchedContext _) fun _ => KT.pure _) fun _ =>
    KT.maybeM (fun _ => KT.doUnbindNtfnSc _ _) _

theorem KT.schedContextUnbindReply (sc : ObjRef) :
    KT (Fl4SpecA64.schedContextUnbindReply sc : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextUnbindReply NonDet.liftM NonDet.unless setScObjRef
  refine KT.bind (KT.bind (KT.getSchedContext _) fun _ => KT.pure _) fun l => ?_
  split
  · exact KT.pure _
  · exact KT.bind (KT.setReplySc _ _) fun _ => KT.updateSchedContext _ _

theorem KT.schedContextUnbindTcb (hS : SchedKeepK) (sc : ObjRef) :
    KT (Fl4SpecA64.schedContextUnbindTcb sc : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextUnbindTcb setTcbObjRef setScObjRef
  exact KT.bind (KT.getSchedContext _) fun _ => KT.bind (KT.assertOpt _) fun _ => KT.bind (KT.gets _) fun _ =>
    KT.bind (KT.when (KT.resched hS)) fun _ => KT.bind (KT.tcbSchedAction _ _) fun _ =>
    KT.bind (KT.tcbReleaseRemove _) fun _ =>
    KT.bind (KT.threadSet _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) fun _ => KT.updateSchedContext _ _

theorem KT.schedContextUnbindAllTcbs (hS : SchedKeepK) (sc : ObjRef) :
    KT (Fl4SpecA64.schedContextUnbindAllTcbs sc : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextUnbindAllTcbs
  exact KT.bind (KT.getSchedContext _) fun _ => KT.when (KT.schedContextUnbindTcb hS _)

theorem KT.storeWordOffs (p : ObjRef) (o : Nat) (v : Word) :
    KT (Fl4SpecA64.storeWordOffs p o v : SMonad Unit Unit) := by
  unfold Fl4SpecA64.storeWordOffs
  exact KT.bind KT.get fun _ => KT.bind (KT.assert _) fun _ => KT.doMachineOp _

theorem KT.setMrs (t : ObjRef) (buf : Option ObjRef) (msgs : List Message) :
    KT (Fl4SpecA64.setMrs t buf msgs : SMonad Unit LengthType) := by
  intro σ hk x hx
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
  have W := kt_tcb (x' := { tc with tcbArch := archTcbSetRegisters (fun reg =>
      if reg ∈ msg_registers.take msgs.length then the msgs[theIndex msg_registers reg]?
      else archTcbGetRegisters tc.tcbArch reg) tc.tcbArch }) hk hkt rfl rfl rfl
  have rest : KT (Pure.pure (msgs.drop msg_registers.length) >>= fun remaining =>
      match buf with
      | none => (Pure.pure (natToLen (min msg_registers.length msgs.length)) : SMonad Unit LengthType)
      | some pptr => NonDet.zipWithMx (fun x => Fl4SpecA64.storeWordOffs pptr x)
            (List.range' (msg_registers.length + 1) (msgMaxLength + 1 - (msg_registers.length + 1))) remaining >>=
          fun _ => Pure.pure (natToLen (min msgs.length msgMaxLength))) := by
    refine KT.bind (KT.pure _) fun rem => ?_
    cases buf with
    | none => exact KT.pure _
    | some p =>
      exact KT.bind (KT.zipWithMx (fun _ _ => KT.storeWordOffs _ _ _) _ _) fun _ => KT.pure _
  obtain ⟨k, a, T⟩ := rest _ W.1 x g4
  refine ⟨k, fun c hc => a c (W.2.1 c hc), fun u y hy => ?_⟩
  obtain ⟨y1, hy1, e1, b1⟩ := W.2.2 u y hy
  obtain ⟨y2, hy2, e2, b2⟩ := T u y1 hy1
  exact ⟨y2, hy2, e2.trans e1, b2.trans b1⟩

theorem KT.replyFromKernel (t : ObjRef) (m : Data × List Data) :
    KT (Fl4SpecA64.replyFromKernel t m : SMonad Unit Unit) := by
  unfold Fl4SpecA64.replyFromKernel lookupIpcBuffer setMessageInfo
  refine KT.bind (KT.pure _) fun p => ?_
  obtain ⟨label, msg⟩ := p
  refine KT.bind (KT.bind (KT.threadGet _ _) fun _ => KT.bind (KT.pure _) fun _ => KT.bind (KT.getCap _) fun c => ?_)
    fun _ => KT.bind (KT.asUser _ _) fun _ => KT.bind (KT.setMrs _ _ _) fun _ => KT.asUser _ _
  repeat' first
    | exact KT.pure _
    | exact KT.fail
    | split

theorem KT.schedContextCancelYieldTo (t : ObjRef) :
    KT (Fl4SpecA64.schedContextCancelYieldTo t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextCancelYieldTo getTcbObjRef setScObjRef setTcbObjRef
  refine KT.bind (KT.threadGet _ _) fun o => KT.maybeM (fun sc => ?_) o
  refine KT.bind (KT.updateSchedContext _ _) fun _ => ?_
  exact KT.threadSet _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem KT.completeYieldTo (t : ObjRef) : KT (Fl4SpecA64.completeYieldTo t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.completeYieldTo getTcbObjRef setConsumed schedContextUpdateConsumed setScObjRef
  refine KT.bind (KT.threadGet _ _) fun _ => KT.maybeM (fun sc => ?_) _
  refine KT.bind (KT.bind ?_ fun _ => KT.replyFromKernel _ _) fun _ => KT.schedContextCancelYieldTo _
  refine KT.bind (KT.getSchedContext _) fun _ => KT.bind (KT.pure _) fun _ => ?_
  split
  · exact KT.bind (KT.updateSchedContext _ _) fun _ => KT.pure _
  · exact KT.bind (KT.updateSchedContext _ _) fun _ => KT.pure _

theorem KT.schedContextUnbindYieldFrom (sc : ObjRef) :
    KT (Fl4SpecA64.schedContextUnbindYieldFrom sc : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextUnbindYieldFrom
  exact KT.bind (KT.getSchedContext _) fun _ => KT.maybeM (fun _ => KT.completeYieldTo _) _

theorem KT.schedContextSetInactive (sc : ObjRef) :
    KT (Fl4SpecA64.schedContextSetInactive sc : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextSetInactive
  exact KT.bind (KT.updateSchedContext _ _) fun _ => KT.bind (KT.updateSchedContext _ _) fun _ =>
    KT.bind (KT.updateSchedContext _ _) fun _ => KT.updateSchedContext _ _

theorem KT.unbindFromSc (hS : SchedKeepK) (t : ObjRef) : KT (Fl4SpecA64.unbindFromSc t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.unbindFromSc getTcbObjRef
  refine KT.bind (KT.threadGet _ _) fun o => KT.bind (KT.maybeM (fun _ => KT.schedContextUnbindTcb hS _) _) fun _ =>
    KT.maybeM (fun _ => KT.bind (KT.getSchedContext _) fun _ => KT.maybeM (fun _ => KT.completeYieldTo _) _) _

/-! ## `suspend` -/

theorem suspend_K {σ : State Unit} (h : FinK σ) {t : ObjRef} {x : Unit × State Unit}
    (hx : x ∈ ((suspend t : SMonad Unit Unit) σ).1) : FinK x.2 := by
  unfold suspend at hx
  obtain ⟨⟨u1, s1⟩, w1, v1⟩ := bind_mem hx
  obtain ⟨K1, tc, htc, hf⟩ := cancelIpc_K h w1
  have rest : KT (getThreadState t >>= fun state => NonDet.when (state = .running) (updateRestartPc t) >>= fun _ =>
      Fl4SpecA64.tcbSchedAction tcbSchedDequeue t >>= fun _ => Fl4SpecA64.tcbReleaseRemove t >>= fun _ =>
      (Fl4SpecA64.schedContextCancelYieldTo t : SMonad Unit Unit)) := by
    unfold getThreadState updateRestartPc
    exact KT.bind (KT.threadGet _ _) fun _ => KT.bind (KT.when (KT.asUser _ _)) fun _ =>
      KT.bind (KT.tcbSchedAction _ _) fun _ => KT.bind (KT.tcbReleaseRemove _) fun _ =>
      KT.schedContextCancelYieldTo _
  have hv : x ∈ (((getThreadState t >>= fun state => NonDet.when (state = .running) (updateRestartPc t) >>= fun _ =>
      Fl4SpecA64.tcbSchedAction tcbSchedDequeue t >>= fun _ => Fl4SpecA64.tcbReleaseRemove t >>= fun _ =>
      (Fl4SpecA64.schedContextCancelYieldTo t : SMonad Unit Unit)) >>= fun _ => setThreadState t .inactive) s1).1 := by
    obtain ⟨a, ha, g⟩ := bind_mem v1
    obtain ⟨b, hb, g2⟩ := bind_mem g
    obtain ⟨c, hc, g3⟩ := bind_mem g2
    obtain ⟨d, hd, g4⟩ := bind_mem g3
    obtain ⟨e, he, g5⟩ := bind_mem g4
    exact ⟨e, ⟨a, ha, b, hb, c, hc, d, hd, he⟩, g5⟩
  obtain ⟨⟨u2, s2⟩, w2, v2⟩ := bind_mem hv
  obtain ⟨K2, -, T2⟩ := rest s1 K1 _ w2
  obtain ⟨tc2, htc2, es2, -⟩ := T2 t tc htc
  exact (inactive_K K2 (Unqueued.of_free K2 htc2 (es2 ▸ hf)) v2).1

end

end Fl4ProofsA64.P4
