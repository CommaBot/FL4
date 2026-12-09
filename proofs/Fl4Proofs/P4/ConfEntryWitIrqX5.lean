/-
P4 (DESIGN.md §9), x86_64 confidentiality **W11 S4: the witness pair with the timer line open** (`ConfEntryWitIrqX5`, over `ConfEntryWitIrqX4`).

`initIrqMasks` masks every line, so the root-thread witness `σ1` cannot take a timer interrupt. The pair here is `σ1` / `σ1h` with the machine's IRQ mask of line 125
(the timer, `ipiIS 125 = irqTimer`) cleared and nothing else changed: `cewx5_s0`, `cewx5_t0`.
* `cewx5_R`: the two worlds are `R`-related (they differ only in the idle thread's `FAULT_IP` word); `cewx5_K`: `cewx4_K` at `cewx5_s0`;
  `cewx5_refined`: `PasRefined aagWX` (lifted); `cewx5_masks`: line 125 is open (so `¬ cewxc_masked` is *derived* from the oracle premise, not assumed).
* `cewx5_closed`: **every pair of outcomes of `fl4CallKernel true .interrupt` from the two worlds is `ReadsEquivX` and `AffectsEquivX` for `aagWX`**,
  under the [P] premise that after the clock read the budget is sufficient and the oracle's line is the timer line (`cewx4_Hyp`'s second conjunct).
Named premises: [P] the clock/IRQ premise (twin of A64 `WClock`/`hL`), `numDomains = 1`. No [J]/[W]. The Rust-run wiring (`IrqHw`, `JReachU40` at these worlds) is not in this module.
-/
import Fl4Proofs.P4.ConfEntryWitIrqX4

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-- The machine state with the timer line (125) unmasked. -/
def cewx5_ms : MachineState :=
  { JBootQ.σ1.machineState with irqMasks := Function.update JBootQ.σ1.machineState.irqMasks 125 false }

def cewx5_s0 : State Unit := { JBootQ.σ1 with machineState := cewx5_ms }
def cewx5_t0 : State Unit := { σ1h with machineState := cewx5_ms }

theorem cewx5_masks : cewx5_ms.irqMasks 125 = false := by simp [cewx5_ms]

theorem cewx5_R : cewx2_R cewx5_s0 cewx5_t0 := by
  have hk : cewx5_s0.kheap idT.bv = some (.tcb idleTcbV) := σ1_idleTcb
  refine ⟨(setReg idleTcbV .faultIP (idleTcbV.tcbArch.tcbContext.userRegs .nextIP - 2)).tcbArch,
    JBootQ.σ1.machineState.machineStateRest, ?_⟩
  unfold cewx2_Ψ
  rw [cewx2_arch_tcb hk]
  rfl

theorem cewx5_K : cewx4_K cewx5_s0 :=
  ⟨rfl, rfl, rfl, fun q tc h => cewx1_cw.bd q tc h, rootTcbV, kh1_rT, rfl, rfl⟩

theorem cewx5_refined : PasRefined aagWX (liftX cewx5_s0 xExt) :=
  cewx1_pasRefined
    { cap := cewx1_cw.cap, st := cewx1_cw.st, bd := cewx1_cw.bd, tsc := cewx1_cw.tsc, sc := cewx1_cw.sc, obj := cewx1_cw.obj,
      cdt := cewx1_cw.cdt, asid := cewx1_cw.asid, irq := cewx1_cw.irq }

/-- **The closed spec-level two-run theorem** (module docstring). -/
theorem cewx5_closed (hnd : numDomains = 1)
    (hP : ∀ x ∈ (updateTimeStamp cewx5_s0).1, cewx4_Suf x.2 ∧ cewx4_Irq x.2) :
    ∀ a ∈ ((fl4CallKernel true .interrupt : SMonad Unit Unit) cewx5_s0).1,
      ∀ b ∈ ((fl4CallKernel true .interrupt : SMonad Unit Unit) cewx5_t0).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt) :=
  cewx4_pair_conf hnd cewx5_R ⟨cewx5_K, hP⟩ xExt

/-! ### The IRQ premise from the oracle -/

theorem cewx5_A_keeps (hnd : numDomains = 1) (s : State Unit) :
    ∀ x ∈ (updateTimeStamp s).1, x.2.machineState.irqState = s.machineState.irqState ∧
      x.2.machineState.irqMasks = s.machineState.irqMasks ∧ x.2.interruptStates = s.interruptStates := by
  intro x hx
  unfold updateTimeStamp at hx
  obtain ⟨y1, hy1, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hy1
  obtain ⟨y2, hy2, hx⟩ := hx
  obtain ⟨ms', hm, hy2'⟩ := cewx2_dmo_mem hy2
  have ht := cewxc_time_out hm
  obtain ⟨y3, hy3, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hy3
  obtain ⟨y4, hy4, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hy4
  obtain ⟨y5, hy5, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hy5
  have hc : ¬ (numDomains > 1) := by rw [hnd]; decide
  simp only [NonDet.when, if_neg hc] at hx
  obtain ⟨y6, hy6, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hy6
  obtain rfl := Set.mem_singleton_iff.1 hx
  have e1 : ms' = _ := (Prod.mk.inj ht).2
  simp [hy2', e1]

theorem cewx5_irq_ok (hnd : numDomains = 1) (hL : ∀ n, irqOracle n = 125) :
    ∀ x ∈ (updateTimeStamp cewx5_s0).1, cewx4_Irq x.2 := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := cewx5_A_keeps hnd cewx5_s0 x hx
  unfold cewx4_Irq cewxc_masked
  rw [h1, h2, h3, hL]
  refine ⟨?_, ?_, ?_⟩
  · simp [cewx5_s0, cewx5_ms, cewx5_masks]
  · simp [cewx5_s0, JBootQ.σ1, fInitASt, ipiIS]
  · simp [maxIRQ]

/-- **The closed spec-level two-run theorem, premises discharged to the oracle and the clock**: with line 125 open, `irqOracle ≡ 125` and a sufficient budget. -/
theorem cewx5_closed' (hnd : numDomains = 1) (hL : ∀ n, irqOracle n = 125)
    (hSuf : ∀ x ∈ (updateTimeStamp cewx5_s0).1, cewx4_Suf x.2) :
    ∀ a ∈ ((fl4CallKernel true .interrupt : SMonad Unit Unit) cewx5_s0).1,
      ∀ b ∈ ((fl4CallKernel true .interrupt : SMonad Unit Unit) cewx5_t0).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt) :=
  cewx5_closed hnd fun x hx => ⟨hSuf x hx, cewx5_irq_ok hnd hL x hx⟩

end

end Fl4Proofs.P4
