/-
P4 (DESIGN.md §9), confidentiality **C4, `rescheduleRequired` without `NoSwitch`** (for the `cancelAllIpc` / `cancelAllSignals` loops of `FcArms`).

**Scope premise [S] `SwOk aag σ`**: if `schedulerAction = switchThread p` then `p` is readable. It is **weaker than `NoSwitch`** (`NoSwitch.swOk`), and unlike `NoSwitch` it is an invariant of the `cancelAll*` loops: the first restarted thread `t₁` may make the
action `switchThread t₁` (`possibleSwitchTo`), and every thread of the queue of a readable endpoint is readable. C5 is expected to derive it from the scheduler invariant.

`rescheduleRequired` with `switchThread p` reads `p`'s TCB, its scheduling context's refill (`getScRefillSufficient`, `getScRefillReady`) and enqueues `p`; for a readable `p` whose scheduling context is readable all of that is
the same in two related runs (`rescheduleRequired_rr`).
No [J]/[P]/[W]; the readability of the switch target's scheduling context is the hypothesis `hsc` (`PasRefined.canRead_sc`).
-/
import Fl4ProofsA64.P4.ConfInvSetDomain
import Fl4ProofsA64.P4.ConfInvPreempt

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- **[S] `SwOk`** (module docstring): a pending switch targets a readable thread. -/
def SwOk (aag : PASA L) {Z : Type} (σ : State Z) : Prop := ∀ p, σ.schedulerAction = .switchThread p → aag.canRead p

theorem NoSwitch.swOk {aag : PASA L} {σ : State DetExt} (h : NoSwitch σ) : SwOk aag σ := fun p hp => absurd hp (h p)

theorem getTcb_kheapZ {σ : State DetExt} {t : ObjRef} {x : Tcb} (h : getTcb (Z := DetExt) t σ = some x) : σ.kheap t = some (.tcb x) := by
  unfold getTcb readObject at h
  cases hk : σ.kheap t with
  | none => rw [hk] at h; cases h
  | some o =>
    rw [hk] at h
    cases o <;> simp at h
    rw [h]

theorem threadGet_memZ {α : Type} {f : Tcb → α} {p : ObjRef} {σ : State DetExt} {a : α × State DetExt}
    (h : a ∈ ((threadGet f p : SMonad DetExt α) σ).1) : ∃ x, σ.kheap p = some (.tcb x) ∧ a = (f x, σ) := by
  unfold threadGet at h
  obtain ⟨y, hy, h2⟩ := bind_mem h
  obtain ⟨hg, hs⟩ := getsThe_mem' hy
  have e : a = (f y.1, y.2) := pure_mem h2
  exact ⟨y.1, getTcb_kheapZ hg, by rw [e, hs]⟩

theorem assertOpt_memZ {α : Type} {o : Option α} {σ : State DetExt} {a : α × State DetExt}
    (h : a ∈ ((NonDet.assertOpt o : SMonad DetExt α) σ).1) : o = some a.1 ∧ a.2 = σ := by
  cases o with
  | none => exact absurd (show a ∈ (∅ : Set (α × State DetExt)) from h) (Set.notMem_empty _)
  | some v =>
    have e : a = (v, σ) := h
    rw [e]
    exact ⟨rfl, rfl⟩

/-- **`rescheduleRequired` under `SwOk`**: both runs make the action `chooseNewThread`, after (when the action is a switch to a schedulable `p`) the same refill test and the same enqueue of `p`. -/
theorem rescheduleRequired_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : SwOk aag s)
    (hsc : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    {x y : Unit × State DetExt} (hx : x ∈ ((rescheduleRequired : SMonad DetExt Unit) s).1) (hy : y ∈ ((rescheduleRequired : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ x.2.kheap = s.kheap ∧ y.2.kheap = t.kheap ∧
      x.2.schedulerAction = .chooseNewThread ∧ y.2.schedulerAction = .chooseNewThread := by
  have ha : s.schedulerAction = t.schedulerAction := hI.schedulerAction
  unfold rescheduleRequired at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  have e1 : y1 = (s.schedulerAction, s) := hy1
  have f1 : z1 = (t.schedulerAction, t) := hz1
  rw [e1] at h1
  rw [f1] at g1
  dsimp only at h1 g1
  cases hact : s.schedulerAction with
  | resumeCurThread =>
    have hact' : t.schedulerAction = .resumeCurThread := ha.symm.trans hact
    rw [hact] at h1
    rw [hact'] at g1
    dsimp only at h1 g1
    have ex : x = ((), { s with schedulerAction := .chooseNewThread }) := h1
    have ey : y = ((), { t with schedulerAction := .chooseNewThread }) := g1
    rw [ex, ey]
    exact ⟨hI.schedUpd_same _, hA.schedUpd_any _ _, rfl, rfl, rfl, rfl⟩
  | chooseNewThread =>
    have hact' : t.schedulerAction = .chooseNewThread := ha.symm.trans hact
    rw [hact] at h1
    rw [hact'] at g1
    dsimp only at h1 g1
    have ex : x = ((), { s with schedulerAction := .chooseNewThread }) := h1
    have ey : y = ((), { t with schedulerAction := .chooseNewThread }) := g1
    rw [ex, ey]
    exact ⟨hI.schedUpd_same _, hA.schedUpd_any _ _, rfl, rfl, rfl, rfl⟩
  | switchThread p =>
    have hact' : t.schedulerAction = .switchThread p := ha.symm.trans hact
    rw [hact] at h1
    rw [hact'] at g1
    dsimp only at h1 g1
    have hp : aag.canRead p := hs p hact
    have hkh : s.kheap p = t.kheap p := kheap_eq_of_obs hI hA (Or.inl hp)
    have hsch : schedulable p s = schedulable p t := by
      cases hk : s.kheap p with
      | none =>
        have hk' : t.kheap p = none := by rw [← hkh]; exact hk
        unfold schedulable
        simp [optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, Fl4SpecA64.tcbOf, hk, hk']
      | some ko =>
        cases ko with
        | tcb xt =>
          have hk' : t.kheap p = some (.tcb xt) := by rw [← hkh]; exact hk
          exact schedulable_agree hI hA hp hk hk' (fun sc hx => hsc p xt sc hact hk hx)
        | _ =>
          have hk' : t.kheap p = s.kheap p := hkh.symm
          unfold schedulable
          simp [optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, Fl4SpecA64.tcbOf, hk, hk', hkh]
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    obtain ⟨z2, hz2, g2⟩ := bind_mem g1
    have e2 : y2 = (schedulable p s, s) := hy2
    have f2 : z2 = (schedulable p t, t) := hz2
    rw [e2] at h2
    rw [f2] at g2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    obtain ⟨z3, hz3, g3⟩ := bind_mem g2
    have ex : x = ((), { y3.2 with schedulerAction := .chooseNewThread }) := h3
    have ey : y = ((), { z3.2 with schedulerAction := .chooseNewThread }) := g3
    suffices h : ReadsEquiv aag y3.2 z3.2 ∧ AffectsEquiv aag l y3.2 z3.2 ∧ y3.2.kheap = s.kheap ∧ z3.2.kheap = t.kheap by
      rw [ex, ey]
      exact ⟨h.1.schedUpd_same _, h.2.1.schedUpd_any _ _, h.2.2.1, h.2.2.2, rfl, rfl⟩
    rcases when_memS hy3 with ⟨hc, h4⟩ | ⟨hc, e4⟩ <;> rcases when_memS hz3 with ⟨hc', g4⟩ | ⟨hc', f4⟩
    · obtain ⟨a1, ha1, h5⟩ := bind_mem h4
      obtain ⟨b1, hb1, g5⟩ := bind_mem g4
      obtain ⟨xs, hks, ea1⟩ := threadGet_memZ ha1
      obtain ⟨xt, hkt, eb1⟩ := threadGet_memZ hb1
      have hxx : xs = xt := by
        have c := hkh
        rw [hks, hkt] at c
        exact KernelObject.tcb.inj (Option.some.inj c)
      subst hxx
      dsimp only at ea1 eb1
      obtain ⟨a2, ha2, h6⟩ := bind_mem h5
      obtain ⟨b2, hb2, g6⟩ := bind_mem g5
      obtain ⟨hsc1, hsc2⟩ := assertOpt_memZ ha2
      obtain ⟨hsd1, hsd2⟩ := assertOpt_memZ hb2
      rw [ea1] at hsc1 hsc2
      rw [eb1] at hsd1 hsd2
      dsimp only at hsc1 hsc2 hsd1 hsd2
      obtain ⟨a3, ha3, h7⟩ := bind_mem h6
      obtain ⟨b3, hb3, g7⟩ := bind_mem g6
      obtain ⟨-, hs3⟩ := getsThe_mem' ha3
      obtain ⟨-, hs3'⟩ := getsThe_mem' hb3
      obtain ⟨a4, ha4, h8⟩ := bind_mem h7
      obtain ⟨b4, hb4, g8⟩ := bind_mem g7
      obtain ⟨-, hs4⟩ := getsThe_mem' ha4
      obtain ⟨-, hs4'⟩ := getsThe_mem' hb4
      obtain ⟨a5, ha5, h9⟩ := bind_mem h8
      obtain ⟨b5, hb5, g9⟩ := bind_mem g8
      have e5 : a5 = ((), a4.2) := ha5.2
      have f5 : b5 = ((), b4.2) := hb5.2
      have sa : a5.2 = s := by rw [e5]; exact hs4.trans (hs3.trans hsc2)
      have sb : b5.2 = t := by rw [f5]; exact hs4'.trans (hs3'.trans hsd2)
      rw [sa, tcbSchedAction_eq _ hks] at h9
      rw [sb, tcbSchedAction_eq _ hkt] at g9
      have ey3 := Set.mem_singleton_iff.mp h9
      have ez3 := Set.mem_singleton_iff.mp g9
      rw [ey3, ez3]
      exact ⟨(rqMap_equiv hI hA _ _ _).1, (rqMap_equiv hI hA _ _ _).2, rfl, rfl⟩
    · exact absurd (hsch ▸ hc) hc'
    · exact absurd (hsch ▸ hc') hc
    · rw [e4, f4]
      exact ⟨hI, hA, rfl, rfl⟩


/-- **The subject reads the scheduling context of a thread it reads** (`PasRefined.canRead_sc` of `ConfSendDonate` at `DetExt`: the context's `schedBind` edge to its thread, then the policy's read rule). -/
theorem PasRefined.canRead_scZ {aag : PASA L} {σ : State DetExt} (hp : PasRefined aag σ) {t sc : ObjRef} {x : Tcb}
    (hx : σ.kheap t = some (.tcb x)) (hsc : x.tcbSchedContext = some sc) (ht : aag.canRead t) : aag.canRead sc :=
  .schedBind ht (hp.objs sc .schedBind t (.tcbSc t sc ⟨x, by simp [Fl4ProofsA64.P4.tcbOf, hx], hsc⟩))

/-- **`possibleSwitchTo` of a readable thread without `NoSwitch`**: the same equivalence, and `SwOk` is kept (a new switch target is the readable thread itself). -/
theorem possibleSwitchTo_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : SwOk aag s)
    (hsc : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    {target : ObjRef} (hp : aag.canRead target) {xs : Tcb} (hks : s.kheap target = some (.tcb xs)) (hkt : t.kheap target = some (.tcb xs))
    {x y : Unit × State DetExt} (hx : x ∈ ((possibleSwitchTo target : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((possibleSwitchTo target : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ SwOk aag x.2 ∧ SwOk aag y.2 := by
  have ha : s.schedulerAction = t.schedulerAction := hI.schedulerAction
  have ht : SwOk aag t := fun q hq => hs q (ha.trans hq)
  have hm := releaseQueue_mem_equiv hI hp
  have hinq : inReleaseQueue target s = inReleaseQueue target t := by
    unfold inReleaseQueue
    exact decide_eq_decide.mpr hm
  unfold possibleSwitchTo at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  obtain ⟨xs1, hk1, e1⟩ := threadGet_memZ hy1
  obtain ⟨xt1, hk1', f1⟩ := threadGet_memZ hz1
  have c1 : xs1 = xs := by rw [hks] at hk1; exact KernelObject.tcb.inj (Option.some.inj hk1.symm)
  have c1' : xt1 = xs := by rw [hkt] at hk1'; exact KernelObject.tcb.inj (Option.some.inj hk1'.symm)
  subst xs1 xt1
  rw [e1] at h1
  rw [f1] at g1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨z2, hz2, g2⟩ := bind_mem g1
  have e2 : y2 = (inReleaseQueue target s, s) := hy2
  have f2 : z2 = (inReleaseQueue target t, t) := hz2
  rw [e2] at h2
  rw [f2] at g2
  have hcond : (xs.tcbSchedContext ≠ none ∧ ¬ inReleaseQueue target s = true) ↔ (xs.tcbSchedContext ≠ none ∧ ¬ inReleaseQueue target t = true) := by
    rw [hinq]
  have hdom : s.curDomain = t.curDomain := hI.curDomain
  rcases when_memS h2 with ⟨hc, h3⟩ | ⟨hc, e3⟩ <;> rcases when_memS g2 with ⟨hc', g3⟩ | ⟨hc', f3⟩
  · obtain ⟨c1, hc1, h4⟩ := bind_mem h3
    obtain ⟨d1, hd1, g4⟩ := bind_mem g3
    have ec1 : c1 = (s.curDomain, s) := hc1
    have fd1 : d1 = (t.curDomain, t) := hd1
    rw [ec1] at h4
    rw [fd1] at g4
    obtain ⟨c2, hc2, h5⟩ := bind_mem h4
    obtain ⟨d2, hd2, g5⟩ := bind_mem g4
    obtain ⟨xs2, hk2, ec2⟩ := threadGet_memZ hc2
    obtain ⟨xt2, hk2', fd2⟩ := threadGet_memZ hd2
    have c2' : xs2 = xs := by rw [hks] at hk2; exact KernelObject.tcb.inj (Option.some.inj hk2.symm)
    have d2' : xt2 = xs := by rw [hkt] at hk2'; exact KernelObject.tcb.inj (Option.some.inj hk2'.symm)
    subst xs2 xt2
    rw [ec2] at h5
    rw [fd2] at g5
    obtain ⟨c3, hc3, h6⟩ := bind_mem h5
    obtain ⟨d3, hd3, g6⟩ := bind_mem g5
    have ec3 : c3 = (s.schedulerAction, s) := hc3
    have fd3 : d3 = (t.schedulerAction, t) := hd3
    rw [ec3] at h6
    rw [fd3] at g6
    dsimp only at h6 g6
    by_cases h1c : xs.tcbDomain ≠ s.curDomain
    · have h1c' : xs.tcbDomain ≠ t.curDomain := hdom ▸ h1c
      rw [if_pos h1c] at h6
      rw [if_pos h1c'] at g6
      rw [tcbSchedAction_eq _ hks] at h6
      rw [tcbSchedAction_eq _ hkt] at g6
      have ex := Set.mem_singleton_iff.mp h6
      have ey := Set.mem_singleton_iff.mp g6
      rw [ex, ey]
      exact ⟨(rqMap_equiv hI hA _ _ _).1, (rqMap_equiv hI hA _ _ _).2, fun q hq => hs q hq, fun q hq => ht q hq⟩
    · have h1c' : ¬ xs.tcbDomain ≠ t.curDomain := fun h => h1c (hdom ▸ h)
      rw [if_neg h1c] at h6
      rw [if_neg h1c'] at g6
      by_cases h2c : s.schedulerAction ≠ .resumeCurThread
      · have h2c' : t.schedulerAction ≠ .resumeCurThread := ha ▸ h2c
        rw [if_pos h2c] at h6
        rw [if_pos h2c'] at g6
        obtain ⟨d4, hd4, h7⟩ := bind_mem h6
        obtain ⟨e4, he4, g7⟩ := bind_mem g6
        obtain ⟨hI1, hA1, hk1, hk1', hact1, hact1'⟩ := rescheduleRequired_rr aag l hI hA hs hsc hd4 he4
        have hks' : d4.2.kheap target = some (.tcb xs) := by rw [hk1]; exact hks
        have hkt' : e4.2.kheap target = some (.tcb xs) := by rw [hk1']; exact hkt
        rw [tcbSchedAction_eq _ hks'] at h7
        rw [tcbSchedAction_eq _ hkt'] at g7
        have ex := Set.mem_singleton_iff.mp h7
        have ey := Set.mem_singleton_iff.mp g7
        rw [ex, ey]
        refine ⟨(rqMap_equiv hI1 hA1 _ _ _).1, (rqMap_equiv hI1 hA1 _ _ _).2, fun q hq => ?_, fun q hq => ?_⟩
        · have h : d4.2.schedulerAction = .switchThread q := hq
          rw [hact1] at h
          cases h
        · have h : e4.2.schedulerAction = .switchThread q := hq
          rw [hact1'] at h
          cases h
      · have h2c' : ¬ t.schedulerAction ≠ .resumeCurThread := fun h => h2c (ha ▸ h)
        rw [if_neg h2c] at h6
        rw [if_neg h2c'] at g6
        have ex : x = ((), { s with schedulerAction := .switchThread target }) := h6
        have ey : y = ((), { t with schedulerAction := .switchThread target }) := g6
        rw [ex, ey]
        refine ⟨hI.schedUpd_same _, hA.schedUpd_any _ _, fun q hq => ?_, fun q hq => ?_⟩
        · have h : SchedulerAction.switchThread target = .switchThread q := hq
          injection h with e
          rw [← e]; exact hp
        · have h : SchedulerAction.switchThread target = .switchThread q := hq
          injection h with e
          rw [← e]; exact hp
  · exact absurd (hcond.1 hc) hc'
  · exact absurd (hcond.2 hc') hc
  · have ex : x = ((), s) := e3
    have ey : y = ((), t) := f3
    rw [ex, ey]
    exact ⟨hI, hA, hs, ht⟩

end

end Fl4ProofsA64.P4
