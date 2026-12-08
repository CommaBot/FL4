/-
P4 (DESIGN.md §9), confidentiality **C5 Slice C, stage C3a2: the `schedule` arms** (`ConfSchedTop` has `chooseThread`, `scheduleChooseNewThread`).

`QDom` (every queued thread is a TCB of its queue's domain: l4v `valid_queues`) derives `PickDom` (`setMax_mem`), so `ChQ` (`ChIn` over `QDom`) survives a ready-queue change that adds or removes
only a thread of its own domain (`ChQ.rqMap`): that is what the `chooseNewThread` arm needs before it calls `scheduleChooseNewThread`.
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- Every queued thread is a TCB of its queue's domain. -/
def QDom (σ : State DetExt) : Prop := ∀ d p t, t ∈ σ.readyQueues d p → ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbDomain = d

/-- `Max` of a non-empty set of priorities is in the set. -/
theorem setMax_mem (S : Set Priority) (h : S.Nonempty) : setMax S ∈ S := by
  haveI : Finite Priority := Finite.of_injective (fun v : Priority => (⟨v.toNat, v.isLt⟩ : Fin (2 ^ 8)))
    (fun a b hab => BitVec.eq_of_toNat_eq (by simpa using congrArg Fin.val hab))
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image S BitVec.toNat (Set.toFinite S) h
  have hu : ∃! x, x ∈ S ∧ ∀ y ∈ S, y ≤ x := by
    refine ⟨m, ⟨hm, fun y hy => (BitVec.le_def).2 (hmax y hy)⟩, fun z hz => ?_⟩
    exact BitVec.eq_of_toNat_eq (le_antisymm (hmax z hz.1) ((BitVec.le_def).1 (hz.2 m hm)))
  unfold setMax The
  rw [dif_pos hu]
  exact (Classical.choose_spec hu).1.1

theorem pickDom_of_qdom {σ : State DetExt} (h : QDom σ) (d : Domain) : PickDom σ d := by
  intro hne
  push_neg at hne
  obtain ⟨p0, hp0⟩ := hne
  have hm := setMax_mem {prio | σ.readyQueues d prio ≠ []} ⟨p0, hp0⟩
  have hne' : σ.readyQueues d (setMax {prio | σ.readyQueues d prio ≠ []}) ≠ [] := hm
  have hq : maxNonEmptyQueue (σ.readyQueues d) = σ.readyQueues d (setMax {prio | σ.readyQueues d prio ≠ []}) := rfl
  obtain ⟨hd, tl, e⟩ := List.exists_cons_of_ne_nil hne'
  rw [hq, e]
  exact h d _ hd (by rw [e]; simp)

/-- `ChIn` with the queue-domain invariant in place of the derived `PickDom`. -/
structure ChQ (aag : PASA L) (l : L) (σ : State DetExt) : Prop where
  dom : ∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain
  qdom : QDom σ
  sw : σ.archState.armCurrentVcpu = none ∧ ∀ a x, σ.kheap a = some (.tcb x) → x.tcbArch.tcbVcpu = none ∧ TcbFlag.fpuDisabled ∈ x.tcbFlags
  fpu : FpuDom σ
  idle : Silent aag l σ.idleThread

theorem ChQ.toChIn {aag : PASA L} {l : L} {σ : State DetExt} (h : ChQ aag l σ) : ChIn aag l σ :=
  ⟨h.dom, pickDom_of_qdom h.qdom, h.sw, h.fpu, h.idle⟩

/-- A change of one ready queue that adds or removes only the thread `t` (a TCB of the queue's domain) keeps `ChQ`. -/
theorem ChQ.rqMap {aag : PASA L} {l : L} {σ : State DetExt} (h : ChQ aag l σ) {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (f : ReadyQueue → ReadyQueue) (hf : ∀ q z, z ∈ f q → z ∈ q ∨ z = t) : ChQ aag l (Fl4ProofsA64.P4.rqMap σ x.tcbDomain x.tcbPriority f) :=
  { h with
    qdom := fun d p z hz => by
      have hz2 : z ∈ (if d = x.tcbDomain ∧ p = x.tcbPriority then f (σ.readyQueues x.tcbDomain x.tcbPriority) else σ.readyQueues d p) := by
        unfold Fl4ProofsA64.P4.rqMap at hz
        rw [rqUpd_eq] at hz
        exact hz
      by_cases hc : d = x.tcbDomain ∧ p = x.tcbPriority
      · rw [if_pos hc] at hz2
        rcases hf _ _ hz2 with hzq | rfl
        · obtain ⟨y, hy, hdy⟩ := h.qdom x.tcbDomain x.tcbPriority z hzq
          exact ⟨y, hy, by rw [hdy, hc.1]⟩
        · exact ⟨x, hk, hc.1.symm⟩
      · rw [if_neg hc] at hz2
        exact h.qdom d p z hz2 }

/-! ### The enqueue of the current thread in the `chooseNewThread` arm -/

theorem enq_sub {t z : ObjRef} {q : List ObjRef} (h : z ∈ tcbSchedEnqueue t q) : z ∈ q ∨ z = t := by
  unfold tcbSchedEnqueue at h
  split_ifs at h
  · exact Or.inl h
  · rcases List.mem_cons.mp h with e | e
    · exact Or.inr e
    · exact Or.inl e

/-- A silent thread's enqueue is invisible: each run is `SchedEq`/`AffectsEquiv` to its own start, and `ChQ` is kept. -/
theorem enq_silent (aag : PASA L) (l : L) (f : ObjRef → List ObjRef → List ObjRef) (hf : ∀ c q z, z ∈ f c q → z ∈ q ∨ z = c) {σ : State DetExt} (hQ : ChQ aag l σ) (hd : aag.DomainsDistinct) {c : ObjRef} {x : Tcb}
    (hk : σ.kheap c = some (.tcb x)) (hs : Silent aag l c) :
    SchedEq aag σ (rqMap σ x.tcbDomain x.tcbPriority (f c)) ∧ AffectsEquiv aag l σ (rqMap σ x.tcbDomain x.tcbPriority (f c)) ∧
      ChQ aag l (rqMap σ x.tcbDomain x.tcbPriority (f c)) := by
  obtain ⟨hr, ha⟩ := silent_domain (σ := σ) hQ.dom hd hk hs
  obtain ⟨a, b⟩ := rqMap_silent (aag := aag) (l := l) (σ := σ) hr ha x.tcbPriority (f c)
  exact ⟨a, b, hQ.rqMap hk _ (fun q z hz => hf c q z hz)⟩

/-- The `when b (tcbSchedAction f c)` step (`f` enqueue/append) in two runs: lock-step for a readable thread (equal decision `bs = bt`, equal TCB), each run to its own start for a silent one. -/
theorem enq_rr (aag : PASA L) (l : L) (f : ObjRef → List ObjRef → List ObjRef) (hf : ∀ c q z, z ∈ f c q → z ∈ q ∨ z = c) {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hQs : ChQ aag l s)
    (hQt : ChQ aag l t) (hd : aag.DomainsDistinct) {c : ObjRef} {xs xt : Tcb} (hks : s.kheap c = some (.tcb xs)) (hkt : t.kheap c = some (.tcb xt))
    {bs bt : Bool} (hcl : (aag.canRead c ∧ bs = bt ∧ xs = xt) ∨ Silent aag l c)
    {e e' : Unit × State DetExt} (he : e ∈ ((NonDet.when (bs = true) (tcbSchedAction f c) : SMonad DetExt Unit) s).1)
    (he' : e' ∈ ((NonDet.when (bt = true) (tcbSchedAction f c) : SMonad DetExt Unit) t).1) :
    SchedEq aag e.2 e'.2 ∧ AffectsEquiv aag l e.2 e'.2 ∧ ChQ aag l e.2 ∧ ChQ aag l e'.2 ∧ e.2.idleThread = s.idleThread ∧ e'.2.idleThread = t.idleThread := by
  rcases when_memS he with ⟨hb, h1⟩ | ⟨hb, e1⟩ <;> rcases when_memS he' with ⟨hb', h2⟩ | ⟨hb', e2⟩
  · rw [tcbSchedAction_eq _ hks] at h1
    rw [tcbSchedAction_eq _ hkt] at h2
    rw [Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp h2]
    have q1 := hQs.rqMap hks (f c) (fun q z hz => hf c q z hz)
    have q2 := hQt.rqMap hkt (f c) (fun q z hz => hf c q z hz)
    rcases hcl with ⟨-, -, hx⟩ | hsil
    · subst hx
      exact ⟨fun c0 a0 => (rqMap_equiv (hS c0 a0) (hA.setCA c0 a0) xs.tcbDomain xs.tcbPriority (f c)).1,
        hA.rqMapA _ _ _, q1, q2, rfl, rfl⟩
    · obtain ⟨a1, b1, -⟩ := enq_silent aag l f hf hQs hd hks hsil
      obtain ⟨a2, b2, -⟩ := enq_silent aag l f hf hQt hd hkt hsil
      exact ⟨(a1.symm.trans hS).trans a2, (b1.symm.trans hA).trans b2, q1, q2, rfl, rfl⟩
  · rcases hcl with ⟨-, hbb, -⟩ | hsil
    · exact absurd (hbb ▸ hb) hb'
    · rw [tcbSchedAction_eq _ hks] at h1
      rw [Set.mem_singleton_iff.mp h1, e2]
      obtain ⟨a1, b1, c1⟩ := enq_silent aag l f hf hQs hd hks hsil
      exact ⟨a1.symm.trans hS, b1.symm.trans hA, c1, hQt, rfl, rfl⟩
  · rcases hcl with ⟨-, hbb, -⟩ | hsil
    · exact absurd (hbb ▸ hb') hb
    · rw [tcbSchedAction_eq _ hkt] at h2
      rw [Set.mem_singleton_iff.mp h2, e1]
      obtain ⟨a2, b2, c2⟩ := enq_silent aag l f hf hQt hd hkt hsil
      exact ⟨hS.trans a2, hA.trans b2, hQs, c2, rfl, rfl⟩
  · rw [e1, e2]
    exact ⟨hS, hA, hQs, hQt, rfl, rfl⟩

/-- The `chooseNewThread` arm (equal actions): enqueue the current thread when schedulable, then `scheduleChooseNewThread`. -/
theorem choose_arm_rr (aag : PASA L) (l : L) {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hQs : ChQ aag l s)
    (hQt : ChQ aag l t) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) (hidle : s.idleThread = t.idleThread)
    {c : ObjRef} {xs xt : Tcb} (hks : s.kheap c = some (.tcb xs)) (hkt : t.kheap c = some (.tcb xt)) {bs bt : Bool}
    (hcl : (aag.canRead c ∧ bs = bt ∧ xs = xt) ∨ Silent aag l c) {e e' f g : Unit × State DetExt}
    (he : e ∈ ((NonDet.when (bs = true) (tcbSchedAction tcbSchedEnqueue c) : SMonad DetExt Unit) s).1)
    (he' : e' ∈ ((NonDet.when (bt = true) (tcbSchedAction tcbSchedEnqueue c) : SMonad DetExt Unit) t).1)
    (h2 : f ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) e.2).1) (g2 : g ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) e'.2).1) :
    SchedEq aag f.2 g.2 ∧ AffectsEquiv aag l f.2 g.2 ∧ CtOut aag l f.2.curThread g.2.curThread ∧ f.2.schedulerAction = .resumeCurThread ∧
      g.2.schedulerAction = .resumeCurThread := by
  obtain ⟨a, b, q1, q2, i1, i2⟩ := enq_rr aag l tcbSchedEnqueue (fun _ _ _ hz => enq_sub hz) hS hA hQs hQt hd hks hkt hcl he he'
  obtain ⟨f1, f2, ct, sa1, sa2, -⟩ := scn_rr aag l a b q1.toChIn q2.toChIn hd hcls (by rw [i1, i2]; exact hidle) h2 g2
  exact ⟨f1, f2, ct, sa1, sa2⟩

/-- The action dispatch of `schedule`, with the rest of the program `k` (here `scAndTimer`) as its continuation. -/
def armK (k : Unit → SMonad DetExt Unit) (ct : ObjRef) (sch : Bool) (act : SchedulerAction) : SMonad DetExt Unit :=
  match act with
  | .resumeCurThread => k ()
  | .chooseNewThread => do
      NonDet.when sch (tcbSchedAction tcbSchedEnqueue ct)
      let r ← scheduleChooseNewThread
      k r
  | .switchThread candidate => do
      let r ← scheduleSwitchThreadBranch candidate ct sch
      k r

theorem schedule_split {σ : State DetExt} {x : Unit × State DetExt} (hx : x ∈ ((schedule : SMonad DetExt Unit) σ).1) :
    ∃ a ∈ ((awaken : SMonad DetExt Unit) σ).1, ∃ c ∈ ((checkDomainTime : SMonad DetExt Unit) a.2).1,
      x ∈ (armK (fun _ => scAndTimer) c.2.curThread (schedulable c.2.curThread c.2) c.2.schedulerAction c.2).1 := by
  unfold schedule at hx
  obtain ⟨a, ha, h1⟩ := bind_mem hx
  obtain ⟨c, hc, h2⟩ := bind_mem h1
  obtain ⟨g1, hg1, h3⟩ := bind_mem h2
  obtain ⟨g2, hg2, h4⟩ := bind_mem h3
  obtain ⟨g3, hg3, h5⟩ := bind_mem h4
  have e1 : g1 = (c.2.curThread, c.2) := hg1
  subst e1
  have e2 : g2 = (schedulable c.2.curThread c.2, c.2) := hg2
  subst e2
  have e3 : g3 = (c.2.schedulerAction, c.2) := hg3
  subst e3
  exact ⟨a, ha, c, hc, h5⟩

/-! ### The assembly (equal actions after `checkDomainTime`, no `switchThread`) -/

/-- [S] The `checkDomainTime` premises on the results of `awaken`. -/
def ChkPre (aag : PASA L) (l : L) (u v : State DetExt) : Prop :=
  (∀ p x, u.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) ∧
  (∀ p x, v.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) ∧
  (∀ p, u.schedulerAction = .switchThread p → aag.canRead p ∨ Silent aag l p) ∧
  (∀ p x sc, u.schedulerAction = .switchThread p → u.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)

/-- [S] The `scAndTimer` premises (those of `scAndTimer_rr`). -/
def ScPre (aag : PASA L) (l : L) (u v : State DetExt) : Prop :=
  ∃ (xs xt : Tcb) (scp scp' : ObjRef), u.kheap u.curThread = some (.tcb xs) ∧ v.kheap v.curThread = some (.tcb xt) ∧
    xs.tcbSchedContext = some scp ∧ xt.tcbSchedContext = some scp' ∧
    ((u.curThread = v.curThread ∧ aag.canRead u.curThread ∧ aag.canRead scp) ∨
      (Silent aag l u.curThread ∧ Silent aag l v.curThread ∧ Silent aag l scp ∧ Silent aag l scp')) ∧
    ((aag.canRead u.curSc ∧ u.curSc = v.curSc) ∨ (Silent aag l u.curSc ∧ Silent aag l v.curSc)) ∧
    (scp ≠ u.curSc → ∀ sc n, u.kheap scp = some (.schedContext sc n) → sc.scSporadic = true) ∧
    (scp' ≠ v.curSc → ∀ sc n, v.kheap scp' = some (.schedContext sc n) → sc.scSporadic = true) ∧
    ((u.reprogramTimer = true ∨ scp ≠ u.curSc) ↔ (v.reprogramTimer = true ∨ scp' ≠ v.curSc))

/-- [S] What the dispatch needs after `checkDomainTime`: equal actions, no `switchThread`, a readable-or-silent current thread. -/
structure ArmPre (aag : PASA L) (l : L) (u v : State DetExt) : Prop where
  act : u.schedulerAction = v.schedulerAction
  nsw : ∀ p, u.schedulerAction ≠ .switchThread p
  ct : CtOut aag l u.curThread v.curThread
  qs : ChQ aag l u
  qt : ChQ aag l v
  idle : u.idleThread = v.idleThread
  cur : ∃ (xs xt : Tcb), u.kheap u.curThread = some (.tcb xs) ∧ v.kheap u.curThread = some (.tcb xt) ∧
    ((aag.canRead u.curThread ∧ schedulable u.curThread u = schedulable u.curThread v ∧ xs = xt) ∨ Silent aag l u.curThread)

theorem schedule_eq_rr (aag : PASA L) (l : L) {s t : State DetExt} (hR : AwRel aag l s t) (hd : aag.DomainsDistinct)
    (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    (hChk : ∀ u ∈ ((awaken : SMonad DetExt Unit) s).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) t).1, ChkPre aag l u.2 v.2)
    (hArm : ∀ u ∈ ((awaken : SMonad DetExt Unit) s).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) t).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1, ArmPre aag l u'.2 v'.2)
    (hSc : ∀ u ∈ ((awaken : SMonad DetExt Unit) s).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) t).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) u'.2.curThread (schedulable u'.2.curThread u'.2) u'.2.schedulerAction u'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) v'.2.curThread (schedulable v'.2.curThread v'.2) v'.2.schedulerAction v'.2).1, ScPre aag l z.2 z'.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((schedule : SMonad DetExt Unit) s).1) (hy : y ∈ ((schedule : SMonad DetExt Unit) t).1) :
    SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ x.2.schedulerAction = .resumeCurThread ∧ y.2.schedulerAction = .resumeCurThread ∧
      CtOut aag l x.2.curThread y.2.curThread := by
  obtain ⟨a, ha, c, hc, h⟩ := schedule_split hx
  obtain ⟨b, hb, d, hdd, h'⟩ := schedule_split hy
  have hAw := awaken_rr aag l hR hd ha hb
  obtain ⟨c1, c2, c3, c4⟩ := hChk a ha b hb
  have hRc := checkDomainTime_rr aag l hAw.toSchedRel c1 c2 hd c3 c4 hc hdd
  have pre := hArm a ha b hb c hc d hdd
  have fin : ∀ u v : Unit × State DetExt, ScPre aag l u.2 v.2 → SchedEq aag u.2 v.2 → AffectsEquiv aag l u.2 v.2 → CtOut aag l u.2.curThread v.2.curThread →
      u.2.schedulerAction = .resumeCurThread → v.2.schedulerAction = .resumeCurThread → ∀ x y : Unit × State DetExt,
      x ∈ ((scAndTimer : SMonad DetExt Unit) u.2).1 → y ∈ ((scAndTimer : SMonad DetExt Unit) v.2).1 →
      SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ x.2.schedulerAction = .resumeCurThread ∧ y.2.schedulerAction = .resumeCurThread ∧
        CtOut aag l x.2.curThread y.2.curThread := fun u v hP e1 e2 e3 e4 e5 x y hx hy => by
    obtain ⟨xs, xt, scp, scp', k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hP
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := scAndTimer_rr aag l e1 e2 k1 k2 k3 k4 k5 k6 k7 k8 k9 hx hy
    exact ⟨r1, r2, r5.trans e4, r6.trans e5, by rw [r3, r4]; exact e3⟩
  have hcc : ∀ p, c.2.schedulerAction ≠ .switchThread p := pre.nsw
  cases hca : c.2.schedulerAction with
  | resumeCurThread =>
    have hda : d.2.schedulerAction = .resumeCurThread := by rw [← pre.act, hca]
    rw [hca] at h
    rw [hda] at h'
    exact fin c d (hSc a ha b hb c hc d hdd ((), c.2) (by rw [hca]; exact Set.mem_singleton _) ((), d.2) (by rw [hda]; exact Set.mem_singleton _)) hRc.eq hRc.aff pre.ct hca hda x y h h'
  | chooseNewThread =>
    have hda : d.2.schedulerAction = .chooseNewThread := by rw [← pre.act, hca]
    rw [hca] at h
    rw [hda] at h'
    have h0 : x ∈ ((NonDet.when (schedulable c.2.curThread c.2 = true) (tcbSchedAction tcbSchedEnqueue c.2.curThread) >>=
        fun _ => (scheduleChooseNewThread >>= fun r : Unit => scAndTimer) : SMonad DetExt Unit) c.2).1 := h
    have h0' : y ∈ ((NonDet.when (schedulable d.2.curThread d.2 = true) (tcbSchedAction tcbSchedEnqueue d.2.curThread) >>=
        fun _ => (scheduleChooseNewThread >>= fun r : Unit => scAndTimer) : SMonad DetExt Unit) d.2).1 := h'
    obtain ⟨e, he, h1⟩ := bind_mem h0
    obtain ⟨f, hf, h2⟩ := bind_mem h1
    obtain ⟨e', he'o, h1'⟩ := bind_mem h0'
    obtain ⟨g, hg, h2'⟩ := bind_mem h1'
    have he' : e' ∈ ((NonDet.when (schedulable c.2.curThread d.2 = true) (tcbSchedAction tcbSchedEnqueue c.2.curThread) : SMonad DetExt Unit) d.2).1 := by
      rw [hRc.ct]; exact he'o
    obtain ⟨xs, xt, hks, hkt, hcl⟩ := pre.cur
    obtain ⟨f1, f2, ct, sa1, sa2⟩ := choose_arm_rr aag l hRc.eq hRc.aff pre.qs pre.qt hd hcls pre.idle hks hkt hcl he he' hf hg
    have mf : f ∈ (armK (fun _ => pure ()) c.2.curThread (schedulable c.2.curThread c.2) c.2.schedulerAction c.2).1 := by
      rw [hca]; exact ⟨e, he, f, hf, rfl⟩
    have mg : g ∈ (armK (fun _ => pure ()) d.2.curThread (schedulable d.2.curThread d.2) d.2.schedulerAction d.2).1 := by
      rw [hda]; exact ⟨e', he'o, g, hg, rfl⟩
    exact fin f g (hSc a ha b hb c hc d hdd f mf g mg) f1 f2 ct sa1 sa2 x y h2 h2'
  | switchThread p => exact absurd hca (hcc p)
end

end Fl4ProofsA64.P4
