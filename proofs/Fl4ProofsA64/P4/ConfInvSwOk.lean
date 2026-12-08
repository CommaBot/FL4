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
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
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
    exact ⟨hI.schedUpd_same _, hA.schedUpd_any _ _⟩
  | chooseNewThread =>
    have hact' : t.schedulerAction = .chooseNewThread := ha.symm.trans hact
    rw [hact] at h1
    rw [hact'] at g1
    dsimp only at h1 g1
    have ex : x = ((), { s with schedulerAction := .chooseNewThread }) := h1
    have ey : y = ((), { t with schedulerAction := .chooseNewThread }) := g1
    rw [ex, ey]
    exact ⟨hI.schedUpd_same _, hA.schedUpd_any _ _⟩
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
    suffices h : ReadsEquiv aag y3.2 z3.2 ∧ AffectsEquiv aag l y3.2 z3.2 by
      rw [ex, ey]
      exact ⟨h.1.schedUpd_same _, h.2.schedUpd_any _ _⟩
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
      exact rqMap_equiv hI hA _ _ _
    · exact absurd (hsch ▸ hc) hc'
    · exact absurd (hsch ▸ hc') hc
    · rw [e4, f4]
      exact ⟨hI, hA⟩

end

end Fl4ProofsA64.P4
