/-
P4 (DESIGN.md §9), x86_64 confidentiality **W23 S2 (4/4): the `SysCall` event combinators, parametrised by the body** (`ConfEntryScCapEventX`, over `ConfEntryCallX`; prefix `cwe_`).

`cewc_run_mem` / `cewc_event` / `cewc_call` / `cewc_pair_all` (`ConfEntryCallRX`, `ConfEntryCallX`) fix the body of `SysCall` to the root's error reply `cewc_rep` and the state predicate to `cewt_J`.
**This module repeats their structure** with the body an arbitrary state map `B` and the state predicate an arbitrary `J`, both given through the named-field record `CweBody J B`
(the body's one outcome, `J` along `updateTimeStamp` and the lockstep relation, `B` keeps `cewx2_R`, `cewu_E` and the reprogram flag); merge with the originals is deferred to rule R.
* `cwe_run_mem`, `cwe_event`, `cwe_call`: as the originals;
* `cwe_pair_all`: all pairs of spec outcomes of `fl4KernelEntrySyscall true .sysCall` from two lockstep worlds `s0`, `t0` (flag set, `cewu_E s0`, `J` after the `FaultIP` write) are `ReadsEquivX ∧ AffectsEquivX lo`.
Named premises: the clock premise `hSuf` as in `cewc_pair_all`. No [J]/[S]/[W]. New module.
-/
import Fl4Proofs.P4.ConfEntryCallX

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

/-- **What the event combinators need of the body** (module docstring): `B σ` is the one outcome of `fl4HandleSyscall true .sysCall` at a `J`-state. -/
structure CweBody (J : State Unit → Prop) (B : State Unit → State Unit) : Prop where
  body : ∀ σ, J σ → ∀ y ∈ ((fl4HandleSyscall (Z := Unit) true .sysCall : PMonad Unit Unit) σ).1, y = (Except.ok (), B σ)
  kc : ∀ s s' : State Unit, s'.kheap = s.kheap → s'.curThread = s.curThread → J s → J s'
  rel : ∀ s t : State Unit, cewx2_R s t → J s → J t
  bR : ∀ s t : State Unit, cewx2_R s t → J s → cewx2_R (B s) (B t)
  bE : ∀ σ : State Unit, cewu_E σ → J σ → cewu_E (B σ)
  bFlag : ∀ σ : State Unit, J σ → (B σ).reprogramTimer = σ.reprogramTimer

variable {J : State Unit → Prop} {B : State Unit → State Unit}

theorem cwe_J_ts (hb : CweBody J B) (hnd : numDomains = 1) {s : State Unit} (hJ : J s) :
    ∀ x ∈ (updateTimeStamp s).1, J x.2 := by
  intro x hx
  obtain ⟨ms, c, k, e⟩ := cewu_ts_out hnd s x hx
  exact hb.kc s _ (by rw [e]) (by rw [e]) hJ

theorem cwe_run_mem (hb : CweBody J B) (hnd : numDomains = 1) {s : State Unit} (hJ : J s) {x : Except Unit Unit × State Unit}
    (hx : x ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent .sysCall))
      (fun _ => withoutPreemption preemptionPath)) s).1) :
    ∃ x1 ∈ (updateTimeStamp s).1, ∃ x2 ∈ (checkBudgetRestart x1.2).1,
      (x2.1 = true ∧ x2.2 = x1.2 ∧ x = (Except.ok (), B x2.2)) ∨ (x2.1 = false ∧ x = (Except.ok (), x2.2)) := by
  unfold NonDetE.handleE at hx
  obtain ⟨y1, hy1, hx⟩ := hx
  unfold fl4HandleEvent at hy1
  rcases bindE_mem hy1 with ⟨a1, s1, h1, h1'⟩ | ⟨e, s1, h1, e1⟩
  swap
  · obtain ⟨a, s', -, e'⟩ := liftE_mem h1
    cases (Prod.mk.inj e').1
  obtain ⟨u1, s1, hts, e1⟩ := liftE_mem h1
  obtain ⟨-, rfl⟩ := Prod.mk.inj e1
  rcases bindE_mem h1' with ⟨restart, s2, h2, h2'⟩ | ⟨e, s2, h2, e2⟩
  swap
  · obtain ⟨a, s', -, e'⟩ := liftE_mem h2
    cases (Prod.mk.inj e').1
  obtain ⟨r1, s2, hcb, e2⟩ := liftE_mem h2
  obtain ⟨er, rfl⟩ := Prod.mk.inj e2
  have er' : restart = r1 := Except.ok.inj er
  subst er'
  refine ⟨(u1, s1), hts, (restart, s2), hcb, ?_⟩
  by_cases hr : restart = true
  · left
    have hs2 : s2 = s1 := Fl4Proofs.P3.SInvB.checkBudgetRestart_true_eq (x := (restart, s2)) hcb hr
    refine ⟨hr, hs2, ?_⟩
    unfold NonDetE.whenE at h2'
    rw [if_pos hr] at h2'
    have hJ1 : J s1 := cwe_J_ts hb hnd hJ (u1, s1) hts
    have hJ2 : J s2 := by rw [hs2]; exact hJ1
    have e3 := hb.body s2 hJ2 y1 h2'
    rw [e3] at hx
    exact Set.mem_singleton_iff.1 hx
  · right
    have hr' : restart = false := by simpa using hr
    refine ⟨hr', ?_⟩
    unfold NonDetE.whenE at h2'
    rw [if_neg hr] at h2'
    have e3 : y1 = (Except.ok (), s2) := h2'
    rw [e3] at hx
    exact Set.mem_singleton_iff.1 hx

/-- The precondition of the event: `cewu_P`, `J`, the flag. -/
def cwe_P (J : State Unit → Prop) (s : State Unit) : Prop := cewu_P s ∧ J s ∧ s.reprogramTimer = true

theorem cwe_event (hb : CweBody J B) (hnd : numDomains = 1) :
    Rl (cwe_P J) (fun _ s => cewx4_K s ∧ s.reprogramTimer = true)
      (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent .sysCall))
        (fun _ => withoutPreemption preemptionPath))) := by
  intro s t hR hP x hx y hy
  obtain ⟨hPE, hJ, hrt⟩ := hP
  obtain ⟨x1, hx1, x2, hx2, hxx⟩ := cwe_run_mem hb hnd hJ hx
  obtain ⟨y1, hy1, y2, hy2, hyy⟩ := cwe_run_mem hb hnd (hb.rel s t hR hJ) hy
  obtain ⟨-, hR1, hE1, hS1⟩ := cewu_stepA hnd s t hR hPE x1 hx1 y1 hy1
  obtain ⟨hxy, hR2, hr, hE2⟩ := cewu_stepBR hnd x1.2 y1.2 hR1 ⟨hE1, hS1⟩ x2 hx2 y2 hy2
  rcases hxx with ⟨-, e2, ex⟩ | ⟨hf, -⟩
  swap
  · exact absurd hr (by rw [hf]; decide)
  rcases hyy with ⟨-, e2', ey⟩ | ⟨hf, -⟩
  swap
  · exact absurd (hxy ▸ hr) (by rw [hf]; decide)
  subst ex
  subst ey
  obtain ⟨ms, c, k, e⟩ := cewu_ts_out hnd s x1 hx1
  have hJ1 : J x1.2 := cwe_J_ts hb hnd hJ x1 hx1
  have hJ2 : J x2.2 := by rw [e2]; exact hJ1
  have hE2' : cewu_E x2.2 := hE2
  have hEr := hb.bE _ hE2' hJ2
  refine ⟨rfl, hb.bR _ _ hR2 hJ2, hEr.K, ?_⟩ -- audit:anon-ok (a conjunction)
  rw [hb.bFlag _ hJ2, e2, e]; exact hrt

theorem cwe_call (hb : CweBody J B) (hnd : numDomains = 1) :
    Rl (cwe_P J) (fun _ s => cewx4_K s) (fl4CallKernel true (.syscallEvent .sysCall) : SMonad Unit Unit) := by
  unfold fl4CallKernel
  refine Rl.bind (cwe_event hb hnd) fun _ => ?_
  exact Rl.bind cewx4_stepD fun _ => Rl.bind (cewx4_stepE hnd) fun _ => cewx4_stepG

/-- **All pairs of spec outcomes** of `SysCall` from two lockstep worlds are `ReadsEquivX ∧ AffectsEquivX lo` (module docstring). -/
theorem cwe_pair_all (hb : CweBody J B) (hnd : numDomains = 1) {s0 t0 : State Unit} (hR : cewx2_R s0 t0) (hE : cewu_E s0)
    (hflag : s0.reprogramTimer = true) (hfip : ∀ w ∈ (fl4SyscallFaultIP s0.curThread s0).1, J w.2)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP s0.curThread s0).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    ∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall s0).1,
      ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall t0).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt) := by
  intro a ho₁ b ho₂
  unfold fl4KernelEntrySyscall at ho₁ ho₂
  obtain ⟨y1, hy1, w, hw, ho₁⟩ := ho₁
  obtain ⟨y2, hy2, w', hw', ho₂⟩ := ho₂
  obtain rfl := Set.mem_singleton_iff.1 hy1
  obtain rfl := Set.mem_singleton_iff.1 hy2
  obtain ⟨hRw, hEw⟩ := cewk_fip_pair hR hE w hw w' hw'
  obtain ⟨T, hk, hc3⟩ := hE.root
  have hk' : s0.kheap s0.curThread = some (.tcb T) := by rw [hE.cur]; exact hk
  have ew := cewk_fip_out hk' w hw
  have hrw : w.2.reprogramTimer = true := by rw [ew]; exact hflag
  obtain ⟨-, hR', hK⟩ := cwe_call hb hnd w.2 w'.2 hRw ⟨⟨hEw, hSuf w hw⟩, hfip w hw, hrw⟩ a ho₁ b ho₂
  exact ⟨cewxc_reads hR' xExt hK.2.2.1, cewxc_affects hR' xExt hK.2.2.1⟩

end

end Fl4Proofs.P4
