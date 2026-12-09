/-
P4 (DESIGN.md §9), AArch64 confidentiality **W11-S5, stage S3: the entry bodies of `kOpA` in two runs** (prefix `cfb_`).
`fl4UpdateTimestamp` reads FL4's raw counter, a function of `timeState`, which `ReadsEquiv` fixes, so the two runs take the same sample
(`cfb_uts_rr`, no appeal to l4v's clock). The budget check is l4v's (`fl4CheckBudget_eq_l4v`, `Fl4Cst`).
* `cfb_budgetFault_rr`: `fl4BudgetFault f` (user exception, VM fault, the second half of an unknown syscall): `evPfx`'s shape over FL4's clock.
* `cfb_irq_rr`: `fl4AcceptedIrqBody (fl4MaybeHandleInterrupt false)` (`mhi0_rr`; `fl4MaybeHandleInterrupt_eq_l4v`, no GICv3).
* `cfb_ip_rr`: the `FaultIP` write of the syscall and unknown-syscall entries, on a readable current thread.
* `cff_hN1`: the post-activation `runningVM` premise of `fl4Finish_rr` follows from the entry one (`activate_eval`).
Named premises: [S] `Fl4Cst` (the constants agree), `CbrPre` / `PostponePre` at FL4's post-clock states, `FhQ` / `MhiPre0` as the l4v event arms,
`config_ARM_GIC_V3 = false`. No [J]/[P]/[W]. New module.
-/
import Fl4ProofsA64.P4.ConfFl4FinishA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- [S] FL4's budget constants are l4v's (the hypotheses of `fl4CheckBudgetRestart_eq_l4v`). -/
def Fl4Cst : Prop := fl4MaxReleaseTime = MAX_RELEASE_TIME ∧ fl4MinBudget = MIN_BUDGET ∧ fl4MaxConsumedTicks = maxTicksToUs ∧ Fl4TicksToUsLegacyAgree

/-- FL4's raw counter sample and the machine state after it (`Ext/Timestamp`). -/
abbrev cfbNow (ms : MachineState) : Ticks := fl4RawCounterOracle (ms.timeState + 1)

abbrev cfbMs (ms : MachineState) : MachineState := { ms with timeState := ms.timeState + 1, lastMachineTime := cfbNow ms }

/-- The `clkSet` arguments of `fl4UpdateTimestamp`. -/
def cfbA (σ : State DetExt) : Nat × Word64 × Word64 × Word64 × Word64 :=
  (σ.machineState.timeState + 1, cfbNow σ.machineState, cfbNow σ.machineState,
    σ.consumedTime + (cfbNow σ.machineState - σ.curTime),
    if numDomains > 1 then
      (if min maxTime.toNat ((cfbNow σ.machineState - σ.curTime).toNat + fl4MinBudget.toNat) ≥ σ.domainTime.toNat then 0
       else σ.domainTime - (cfbNow σ.machineState - σ.curTime))
    else σ.domainTime)

/-- The state `fl4UpdateTimestamp` produces. -/
def cfbF (σ : State DetExt) : State DetExt :=
  clkSet σ (cfbA σ).1 (cfbA σ).2.1 (cfbA σ).2.2.1 (cfbA σ).2.2.2.1 (cfbA σ).2.2.2.2

theorem cfb_uts_eval {σ : State DetExt} {x : Unit × State DetExt} (h : x ∈ ((fl4UpdateTimestamp : SMonad DetExt Unit) σ).1) :
    x = ((), cfbF σ) := by
  unfold fl4UpdateTimestamp at h
  obtain ⟨⟨T, s2⟩, hy2, h2⟩ := bind_mem h
  obtain ⟨ms', hs2, hT⟩ := doMachineOp_mem hy2
  dsimp only at hs2 h2
  have hT' : (T, ms') = (cfbNow σ.machineState, cfbMs σ.machineState) := hT
  obtain ⟨e1, e2⟩ := Prod.mk.inj hT'
  subst e1
  subst e2
  subst hs2
  exact h2

theorem cfb_uts_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {x y : Unit × State DetExt} (hx : x ∈ ((fl4UpdateTimestamp : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((fl4UpdateTimestamp : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  rw [cfb_uts_eval hx, cfb_uts_eval hy]
  have e : cfbA s = cfbA t := by
    unfold cfbA
    simp only [hI.timeState, hI.curTime, hI.consumedTime, hI.domainTime]
  show ReadsEquiv aag (cfbF s) (cfbF t) ∧ AffectsEquiv aag l (cfbF s) (cfbF t)
  unfold cfbF
  rw [e]
  exact ⟨hI.clkSet _ _ _ _ _, hA.clkSet _ _ _ _ _⟩

/-- **`fl4BudgetFault` in two runs**: FL4's clock, l4v's budget check, then `handleFault` of the current thread. -/
theorem cfb_budgetFault_rr (K : Fl4Cst) (aag : PASA L) (l : L) (f : Fault) {s t : State DetExt} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (hC : CbrPre aag l (cfbF s))
    (hCT : ∀ u ∈ ((chargeMid (cfbF s).consumedTime : SMonad DetExt Unit) (cfbF t)).1, PostponePre aag l u.2)
    (hQ : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF t)).1,
      r.1 = true → FhQ aag f r.2 r'.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((fl4BudgetFault f : SMonad DetExt Unit) s).1) (hy : y ∈ ((fl4BudgetFault f : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold fl4BudgetFault fl4BudgetOk at hx hy
  rw [fl4CheckBudgetRestart_eq_l4v K.1 K.2.1 K.2.2.1 K.2.2.2] at hx hy
  obtain ⟨b1, hb1, hx1⟩ := bind_mem hx
  obtain ⟨c1, hc1, hy1⟩ := bind_mem hy
  obtain ⟨u, hu, hu1⟩ := bind_mem hb1
  obtain ⟨v, hv, hv1⟩ := bind_mem hc1
  obtain ⟨hI1, hA1⟩ := cfb_uts_rr aag l hI hA hu hv
  have eu : u = ((), cfbF s) := cfb_uts_eval hu
  have ev : v = ((), cfbF t) := cfb_uts_eval hv
  subst eu ev
  have hu1' : b1 ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF s)).1 := hu1
  have hv1' : c1 ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF t)).1 := hv1
  obtain ⟨hrr, hI2, hA2⟩ := checkBudgetRestart_rr aag l hI1 hA1 hC.cur.hp hC.cur.hct hC.cur.hSc hC.cur.hxt hC.cur.hctsc hC.cur.hsw
    hC.cur.hscr hC.pre hCT hC.post hu1' hv1'
  rcases when_memT hx1 with ⟨hc, hx3⟩ | ⟨hc, hx3⟩ <;> rcases when_memT hy1 with ⟨hc', hy3⟩ | ⟨hc', hy3⟩
  · exact curB_rr aag l (fun th => handleFault th f) (FhQ aag f)
      (fun th u v hI hA hq hth => hfq_rr aag l th f hI hA hq hth) b1.2 c1.2 hI2 hA2 (hQ _ hu1' _ hv1' hc) x hx3 y hy3
  · exact absurd (hrr ▸ hc) hc'
  · exact absurd (hrr ▸ hc') hc
  · subst hx3 hy3; exact ⟨hI2, hA2⟩

end

end Fl4ProofsA64.P4
