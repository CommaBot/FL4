/-
P4 (DESIGN.md §9), AArch64 confidentiality **W11-S5, stage S1 probe: FL4's TCB timer step `fl4Awaken` and the shape of `fl4ScheduleRest`.**

`fl4Awaken` is the relation `fl4TimerFires` (`Ext/Timer`: any finite sequence of fired TCB timers, each signalling the bound
notification of some thread), so two arbitrary runs are not related. Under `cfl4_NoBound` [S] (no thread has a bound notification)
no firing can signal, and a firing only sets `reprogramTimer`, which no equivalence compares (`ConfEquiv`, C0 ruling 1):
* `cfl4_fires_cases`, `cfl4_awaken_outs`: every outcome of `fl4Awaken` from `s` is `s` or `s` with `reprogramTimer := true`;
* `cfl4_awaken_rr`: two runs of `fl4Awaken` from `ReadsEquiv` / `AffectsEquiv` states with `cfl4_NoBound` at both entries stay
  `ReadsEquiv` / `AffectsEquiv` (`ReadsEquiv.rtSet`).

**Probe result on `fl4ScheduleRest` (not proved here, recorded for the Architect).** `fl4ScheduleRest` does not reduce to l4v's `schedule`
(and so not to `scheduleV_rr2`) even modulo the machine state: l4v's `switchToThread` runs `archSwitchToThread`
(`vcpuSwitch`, `setVmRoot`, `lazyFpuRestore`: `lazyFpuRestore` / `switchLocalFpuOwner` change `armCurrentFpuOwner` and, through
`saveFpuState`, the previous owner's TCB in `kheap`), and `scheduleChooseNewThread` runs `archPrepareNextDomain` on a domain switch;
FL4's `fl4SwitchToThread` and `fl4NextDomain` do neither (`Ext/SchedTail`). `AffectsEquiv` / `ReadsEquiv` compare `fpu` and the heap, so
the outcomes differ outside `reprogramTimer` / the machine state rest.

Named premises: [S] `cfl4_NoBound` at the entry of `fl4Awaken`. No [J]/[P]/[W]. New module.
-/
import Fl4ProofsA64.P4.ConfSchedEntryV
import Fl4ProofsA64.P4.ConfTime

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

/-- **[S] No thread has a bound notification**: no TCB timer can signal. -/
def cfl4_NoBound {Z : Type} [StateExt Z] (s : State Z) : Prop :=
  ∀ t tc, s.kheap t = some (.tcb tc) → tc.tcbBoundNotification = none

/-- Under `cfl4_NoBound`, a firing sequence from `s` ends at `s` or at `s` with the reprogram flag set. -/
theorem cfl4_fires_cases {Z : Type} [StateExt Z] {s t : State Z} (h : cfl4_NoBound s) (hf : fl4TimerFires s t) :
    t = s ∨ t = { s with reprogramTimer := true } := by
  induction hf with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
    rename_i m _
    obtain ⟨σ1, h1, rfl⟩ := hstep
    have hkm : ∀ t tc, m.kheap t = some (.tcb tc) → tc.tcbBoundNotification = none := by
      intro t tc ht
      rcases ih with e | e <;> (subst e; exact h t tc ht)
    have hσ : σ1 = m := by
      rcases h1 with h1 | ⟨t, tc, n, b, hk, hb, -⟩
      · exact h1
      · rw [hkm t tc hk] at hb; cases hb
    subst hσ
    rcases ih with e | e <;> (subst e; exact Or.inr rfl)

/-- The outcomes of `fl4Awaken` under `cfl4_NoBound`. -/
theorem cfl4_awaken_outs {Z : Type} [StateExt Z] {s : State Z} (h : cfl4_NoBound s) {x : Unit × State Z}
    (hx : x ∈ ((fl4Awaken : SMonad Z Unit) s).1) : x.2 = s ∨ x.2 = { s with reprogramTimer := true } :=
  cfl4_fires_cases h hx

/-- **`fl4Awaken` respects the equivalence** from states with no bound notification. -/
theorem cfl4_awaken_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hs : cfl4_NoBound s) (ht : cfl4_NoBound t) {x y : Unit × State DetExt}
    (hx : x ∈ ((fl4Awaken : SMonad DetExt Unit) s).1) (hy : y ∈ ((fl4Awaken : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have key : ∀ b b' : Bool, ReadsEquiv aag { s with reprogramTimer := b } { t with reprogramTimer := b' } ∧
      AffectsEquiv aag l { s with reprogramTimer := b } { t with reprogramTimer := b' } :=
    fun b b' => ⟨hI.rtSet b b', hA.rtSet b b'⟩
  rcases cfl4_awaken_outs hs hx with e | e <;> rcases cfl4_awaken_outs ht hy with e' | e' <;> rw [e, e']
  · exact key s.reprogramTimer t.reprogramTimer
  · exact key s.reprogramTimer true
  · exact key true t.reprogramTimer
  · exact key true true

end

end Fl4ProofsA64.P4
