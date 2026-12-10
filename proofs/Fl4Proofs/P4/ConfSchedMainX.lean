/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2f: `schedule` in two runs** (A64 `ConfSchedMain`, second half): `awaken`, `checkDomainTime`, the action dispatch
(equal actions, no `switchThread`), then `scAndTimer`. The premises on the intermediate states are explicit ([S] `ChkPre`, `ArmPre`, `ScPre`).
Named premise: [P] `X86HwP`.
-/
import Fl4Proofs.P4.ConfSchedQDomX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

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

/-- [S] The `checkDomainTime` premises on the results of `awaken`. -/
def ChkPreX (aag : PASX L) (l : L) (u v : State DetExt) : Prop :=
  (∀ p x, u.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) ∧
  (∀ p x, v.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) ∧
  (∀ p, u.schedulerAction = .switchThread p → aag.canRead p ∨ SilentX aag l p) ∧
  (∀ p x sc, u.schedulerAction = .switchThread p → u.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)

/-- [S] The `scAndTimer` premises (those of `scAndTimer_rr`). -/
def ScPreX (aag : PASX L) (l : L) (u v : State DetExt) : Prop :=
  ∃ (xs xt : Tcb) (scp scp' : ObjRef), u.kheap u.curThread = some (.tcb xs) ∧ v.kheap v.curThread = some (.tcb xt) ∧
    xs.tcbSchedContext = some scp ∧ xt.tcbSchedContext = some scp' ∧
    ((u.curThread = v.curThread ∧ aag.canRead u.curThread ∧ aag.canRead scp) ∨
      (SilentX aag l u.curThread ∧ SilentX aag l v.curThread ∧ SilentX aag l scp ∧ SilentX aag l scp')) ∧
    ((aag.canRead u.curSc ∧ u.curSc = v.curSc) ∨ (SilentX aag l u.curSc ∧ SilentX aag l v.curSc)) ∧
    ((u.reprogramTimer = true ∨ scp ≠ u.curSc) ↔ (v.reprogramTimer = true ∨ scp' ≠ v.curSc))

/-- [S] What the dispatch needs after `checkDomainTime`: equal actions, no `switchThread`, a readable-or-silent current thread. -/
structure ArmPreX (aag : PASX L) (l : L) (u v : State DetExt) : Prop where
  act : u.schedulerAction = v.schedulerAction
  nsw : ∀ p, u.schedulerAction ≠ .switchThread p
  ct : CtOutX aag l u.curThread v.curThread
  qs : ChQX aag l u
  qt : ChQX aag l v
  idle : u.idleThread = v.idleThread
  cur : ∃ (xs xt : Tcb), u.kheap u.curThread = some (.tcb xs) ∧ v.kheap u.curThread = some (.tcb xt) ∧
    ((aag.canRead u.curThread ∧ schedulable u.curThread u = schedulable u.curThread v ∧ xs = xt) ∨ SilentX aag l u.curThread)

theorem schedule_eq_rrX [X86HwP] (aag : PASX L) (l : L) {s t : State DetExt} (hR : AwRelX aag l s t) (hd : aag.DomainsDistinct)
    (hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d)
    (hChk : ∀ u ∈ ((awaken : SMonad DetExt Unit) s).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) t).1, ChkPreX aag l u.2 v.2)
    (hArm : ∀ u ∈ ((awaken : SMonad DetExt Unit) s).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) t).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1, ArmPreX aag l u'.2 v'.2)
    (hSc : ∀ u ∈ ((awaken : SMonad DetExt Unit) s).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) t).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) u'.2.curThread (schedulable u'.2.curThread u'.2) u'.2.schedulerAction u'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) v'.2.curThread (schedulable v'.2.curThread v'.2) v'.2.schedulerAction v'.2).1, ScPreX aag l z.2 z'.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((schedule : SMonad DetExt Unit) s).1) (hy : y ∈ ((schedule : SMonad DetExt Unit) t).1) :
    SchedEqX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ x.2.schedulerAction = .resumeCurThread ∧ y.2.schedulerAction = .resumeCurThread ∧
      CtOutX aag l x.2.curThread y.2.curThread := by
  obtain ⟨a, ha, c, hc, h⟩ := schedule_split hx
  obtain ⟨b, hb, d, hdd, h'⟩ := schedule_split hy
  have hAw := awaken_rrX aag l hR hd ha hb
  obtain ⟨c1, c2, c3, c4⟩ := hChk a ha b hb
  have hRc := checkDomainTime_rrX aag l hAw.toSchedRel c1 c2 hd c3 c4 hc hdd
  have pre := hArm a ha b hb c hc d hdd
  have fin : ∀ u v : Unit × State DetExt, ScPreX aag l u.2 v.2 → SchedEqX aag u.2 v.2 → AffectsEquivX aag l u.2 v.2 →
      CtOutX aag l u.2.curThread v.2.curThread → u.2.schedulerAction = .resumeCurThread → v.2.schedulerAction = .resumeCurThread →
      ∀ x y : Unit × State DetExt, x ∈ ((scAndTimer : SMonad DetExt Unit) u.2).1 → y ∈ ((scAndTimer : SMonad DetExt Unit) v.2).1 →
      SchedEqX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ x.2.schedulerAction = .resumeCurThread ∧
        y.2.schedulerAction = .resumeCurThread ∧ CtOutX aag l x.2.curThread y.2.curThread :=
    fun u v hP e1 e2 e3 e4 e5 x y hx hy => by
      obtain ⟨xs, xt, scp, scp', k1, k2, k3, k4, k5, k6, k7⟩ := hP
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := scAndTimer_rr aag l e1 e2 k1 k2 k3 k4 k5 k6 k7 hx hy
      exact ⟨r1, r2, r5.trans e4, r6.trans e5, by rw [r3, r4]; exact e3⟩
  have hcc : ∀ p, c.2.schedulerAction ≠ .switchThread p := pre.nsw
  cases hca : c.2.schedulerAction with
  | resumeCurThread =>
    have hda : d.2.schedulerAction = .resumeCurThread := by rw [← pre.act, hca]
    rw [hca] at h
    rw [hda] at h'
    exact fin c d (hSc a ha b hb c hc d hdd ((), c.2) (by rw [hca]; exact Set.mem_singleton _) ((), d.2)
      (by rw [hda]; exact Set.mem_singleton _)) hRc.eq hRc.aff pre.ct hca hda x y h h'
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
    have he' : e' ∈ ((NonDet.when (schedulable c.2.curThread d.2 = true) (tcbSchedAction tcbSchedEnqueue c.2.curThread) :
        SMonad DetExt Unit) d.2).1 := by
      rw [hRc.ct]; exact he'o
    obtain ⟨xs, xt, hks, hkt, hcl⟩ := pre.cur
    obtain ⟨f1, f2, ct, sa1, sa2⟩ := choose_arm_rrX aag l hRc.eq hRc.aff pre.qs pre.qt hd hcls pre.idle hks hkt hcl he he' hf hg
    have mf : f ∈ (armK (fun _ => pure ()) c.2.curThread (schedulable c.2.curThread c.2) c.2.schedulerAction c.2).1 := by
      rw [hca]; exact ⟨e, he, f, hf, rfl⟩
    have mg : g ∈ (armK (fun _ => pure ()) d.2.curThread (schedulable d.2.curThread d.2) d.2.schedulerAction d.2).1 := by
      rw [hda]; exact ⟨e', he'o, g, hg, rfl⟩
    exact fin f g (hSc a ha b hb c hc d hdd f mf g mg) f1 f2 ct sa1 sa2 x y h2 h2'
  | switchThread p => exact absurd hca (hcc p)

end

end Fl4Proofs.P4
