/-
P4 (DESIGN.md §9), x86_64 confidentiality **W12 S2: the Rust run of the interrupt entry at the unmasked pair** (`ConfEntryWitIrqX6`, over `ConfEntryWitIrqX5`).

* `xfer`: a structure-splitting tactic (the joint invariant `JAtZ` is a deep tree of structures over the spec state, so Lean cannot move it from `σ1` to
  `cewx5_s0 = {σ1 with machineState := …}` by `exact`); it splits the goal structure field by field and closes each non-structure leaf by `isDefEq` against
  the projections of the given facts. The only leaf that depends on the changed field (`irqMasks`) is `ValidIrqMasks`, proved (`cewx6_vim`): line 125 is
  `irqTimer`, never `irqInactive`.
* `cewx6_reach_s0` / `cewx6_reach_t0`: `JReachU40` (P3's `u40_w1I1` start rule) at the two **different Rust stores** `w1` / `w1h` with the machine state
  `cewx5_ms` (line 125 open) and the spec worlds `cewx5_s0` / `cewx5_t0`.
* `cewx6_irqHw`: `IrqHw wAR ipiMR` at `w = 125`; `line` *derived* from `[P] irqOracle ≡ 125` and `cewx5_masks` (`cewx6_notMasked`: `¬ cewxc_masked`).
* `cewx6_run`: P3's `kernel_entry_reachU45nv` interrupt clause: `handle_interrupt_entry` returns `ok` and ends at an `EvOut false .interrupt` outcome.
* **`witPair_closed_x`**: two different Rust stores, both runs `ok`, and every pair of outputs `ReadsEquivX aagWX ∧ AffectsEquivX aagWX lo` (`cewx5_closed'`).
Named premises: [P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4`, `irqOracle ≡ 125`, the budget premise `hSuf` (as `cewx5_closed'`). No [J]/[W].
-/
import Fl4Proofs.P4.ConfEntryWitIrqX5

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open Lean Meta Elab Tactic in
/-- Split the goal structure field by field, in parallel with the projections of the fact `f`; a leaf is closed by an override
(`ovr`, tried first) or by `isDefEq` with the matching projection. The goals left are returned. -/
partial def xfSolve (ovr : Array Expr) (f : Expr) (g : MVarId) : MetaM (Array MVarId) := g.withContext do
  let gt ← g.getType
  for o in ovr do
    if (← isDefEq (← inferType o) gt) then
      g.assign o
      return #[]
  let gt' ← whnfD gt
  let env ← getEnv
  let isSt := match gt'.getAppFn with | .const n _ => isStructure env n | _ => false
  if isSt then
    try
      let gs ← (← g.replaceTargetDefEq gt').constructor
      let mut out := #[]
      for g' in gs do
        let n := (← g'.getTag).eraseMacroScopes.componentsRev.head!
        match (← try some <$> mkProjection f n catch _ => pure none) with
        | some f' => out := out ++ (← xfSolve ovr f' g')
        | none => out := out.push g'
      return out
    catch _ => return #[g]
  if (← isDefEq (← inferType f) gt) then
    g.assign f
    return #[]
  return #[g]

open Lean Meta Elab Tactic in
elab "xfer " t:term " with " ovr:term,* : tactic => withMainContext do
  let f ← Tactic.elabTerm t none
  let os ← ovr.getElems.mapM fun x => Tactic.elabTerm x none
  replaceMainGoal (← xfSolve os f (← getMainGoal)).toList

open Lean Meta Elab Tactic in
elab "xfer " t:term : tactic => withMainContext do
  replaceMainGoal (← xfSolve #[] (← Tactic.elabTerm t none) (← getMainGoal)).toList

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-! ## The invariants move to the unmasked machine state -/

/-- Line 125 is `irqTimer`, and every other line stays masked: `ValidIrqMasks` at both worlds. -/
theorem cewx6_vim_aux : ∀ i, JBootQ.σ1.interruptStates i = .irqInactive → cewx5_ms.irqMasks i = true := by
  intro i hi
  by_cases h : i = 125#8
  · subst h; simp [JBootQ.σ1, fInitASt, ipiIS] at hi
  · simp [cewx5_ms, Function.update, h, JBootQ.σ1, fInitASt, initASt, initMachineState, initIrqMasks]

theorem cewx6_vim_s0 : SInvV.ValidIrqMasks cewx5_s0 := cewx6_vim_aux
theorem cewx6_vim_t0 : SInvV.ValidIrqMasks cewx5_t0 := cewx6_vim_aux

theorem cewx6_X_s0 : SInvX cewx5_s0 := by xfer σ1_sinvX with cewx6_vim_s0
theorem cewx6_X_t0 : SInvX cewx5_t0 := by xfer σ1h_sinvX with cewx6_vim_t0

theorem cewx6_ipiMR : ipiMR cewx5_ms cewx5_ms :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, by simpa [cewx5_ms] using ipiMR_σ1Q.2.1, by simpa [cewx5_ms] using ipiMR_σ1Q.2.2⟩

/-- **`JReachU40` at the Rust store `w1` and the unmasked spec world `cewx5_s0`** (arch = `cewx5_ms`). -/
theorem cewx6_reach_s0 : JReachU40 (L := wL) JBoot.warI1 wAR ipiMR w1 cewx5_ms cewx5_s0 := by
  have : VxE Zw1 := Zw1_vx
  have J : JAtZ (L := wL) JBoot.warI1 wAR Zw1 Hw1 Csw C1 (fun _ => []) Dw w1 cewx5_ms cewx5_s0 := by
    xfer (jAtZ_w1I1 cewx5_ms)
    case xtop.fin.left.left.left.lists =>
      obtain ⟨Q, R, h1, h2⟩ := (jAtZ_w1I1 cewx5_ms).xtop.fin.left.left.left.lists
      exact ⟨Q, R, h1, by xfer (h2)⟩
    case jpl =>
      obtain ⟨Tr, Cq, h⟩ := (jAtZ_w1I1 cewx5_ms).jpl
      exact ⟨Tr, Cq, by xfer (h)⟩
    case utc =>
      intro sl p sb fi dev hs h hd
      xfer ((jAtZ_w1I1 cewx5_ms).utc sl p sb fi dev hs h hd)
    case inv.sorted => exact (Sched.Inv.congr (σ' := cewx5_s0) (jAtZ_w1I1 cewx5_ms).inv rfl rfl rfl rfl).sorted
    case cur =>
      rcases (jAtZ_w1I1 cewx5_ms).cur with h | h
      · exact Or.inl h
      · exact Or.inr (by xfer (h))
  exact ⟨⟨⟨.start J inferInstance cewx6_X_s0 (by xfer (σ1_sinvIP)) cewx6_ipiMR (by xfer (σ1_utPgR)),
    σ1_gpmOut, σ1_idleVtS, σ1_devRangeS⟩, σ1_irqCarry⟩, warI1_ioaRelQ1⟩

/-- **`JReachU40` at the Rust store `w1h` and the unmasked hidden world `cewx5_t0`**. -/
theorem cewx6_reach_t0 : JReachU40 (L := wL) JBoot.warI1 wAR ipiMR w1h cewx5_ms cewx5_t0 := by
  obtain ⟨V, J0⟩ := w1h_jAtZ cewx5_ms
  have : VxE Zw1 := Zw1_vx
  have J : JAtZ (L := wL) JBoot.warI1 wAR (Zw1.mv Zw1.G V) Hw1 Csw C1 (fun _ => []) Dw w1h cewx5_ms cewx5_t0 := by
    xfer (J0)
    case xtop.fin.left.left.left.lists =>
      obtain ⟨Q, R, h1, h2⟩ := J0.xtop.fin.left.left.left.lists
      exact ⟨Q, R, h1, by xfer (h2)⟩
    case jpl =>
      obtain ⟨Tr, Cq, h⟩ := J0.jpl
      exact ⟨Tr, Cq, by xfer (h)⟩
    case utc =>
      intro sl p sb fi dev hs h hd
      xfer (J0.utc sl p sb fi dev hs h hd)
    case inv.sorted => exact (Sched.Inv.congr (σ' := cewx5_t0) J0.inv rfl rfl rfl rfl).sorted
    case cur =>
      rcases J0.cur with h | h
      · exact Or.inl h
      · exact Or.inr (by xfer (h))
  exact ⟨⟨⟨.start J inferInstance cewx6_X_t0 (by xfer (σ1h_sinvIP)) cewx6_ipiMR (by xfer (σ1h_utPgR)),
    σ1h_gpmOut, σ1h_idleVtS, σ1h_devRangeS⟩, σ1h_irqCarry⟩, warI1_ioaRelQ1.frame rfl⟩

/-! ## The hardware interrupt, derived from the oracle -/

/-- **`¬ cewxc_masked`, derived**: the oracle's line 125 is unmasked (`cewx5_masks`) and is not `0xFF`. -/
theorem cewx6_notMasked (hL : ∀ n, irqOracle n = 125) : ¬ cewxc_masked false cewx5_ms := by
  simp [cewxc_masked, hL]
  exact cewx5_masks

/-- **`IrqHw` at the line 125**, from `[P] irqOracle ≡ 125` and `cewx5_masks`; the arch after the vector is `gaiState`. -/
theorem cewx6_irqHw (hL : ∀ n, irqOracle n = 125) {σ : State Unit} (hσ : σ.machineState = cewx5_ms) :
    IrqHw wAR ipiMR cewx5_ms (gaiState cewx5_ms) σ 125#u64 where
  line := by
    refine ⟨125, ?_, by decide⟩
    rw [hσ]
    unfold gaiLine
    rw [if_neg (by simpa [cewxc_masked, hL] using cewx6_notMasked hL)]
    simp [hL]
  lt := by decide
  n126 := by decide
  n127 := by decide
  mr := by rw [hσ]; exact ⟨⟨rfl, rfl, rfl, rfl⟩, cewx6_ipiMR.2.1, cewx6_ipiMR.2.2⟩
  ar := fun _ _ => trivial

/-! ## The Rust runs -/

/-- **A Rust run of `handle_interrupt_entry`** at any `JReachU40` world of the witness platform (`kernel_entry_reachU45nv`, `NoVirt`). -/
theorem cewx6_run (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    {s : WSt} {σ : State Unit} (hJ : JReachU40 (L := wL) JBoot.warI1 wAR ipiMR s σ.machineState σ)
    (hI : IrqHw wAR ipiMR σ.machineState (gaiState σ.machineState) σ 125#u64) :
    ∃ r σ', syscall.handle_interrupt_entry wst JBoot.warI1 s (gaiState σ.machineState) 125#u64 = ok r ∧
      EvOut false .interrupt σ σ' ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, -⟩ := u40_w1I1 O
  obtain ⟨Z, H, Cs, Ac, Lst, D, J, hX, hCB, hW, hI', hN, hR, hFl, hPg, hSys, hIrq, hUs, hVm, hTr, hSU⟩ :=
    kernel_entry_reachU45nv JBoot.warI1 wAR ipiMR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 hFpu hFW hCfg
      noVirt_warI1 hJ
  obtain ⟨r, hr, σ', ho, hrj, -⟩ := outOf_spec (hIrq 125#u64 (gaiState σ.machineState) hI)
  exact ⟨r, σ', hr, ho, hrj⟩

/-- **FL4's first closed three-label, 0-`[J]` Rust-level two-run non-interference theorem for x86_64** (module docstring): two different Rust stores
(`w1 ≠ w1h`) run `handle_interrupt_entry` on the vector 125 and both return `ok`; each ends at a spec outcome of `fl4CallKernel true .interrupt`
(`EvOut`), and any such pair of outputs is `ReadsEquivX` and `AffectsEquivX` for `aagWX`. -/
theorem witPair_closed_x (hL : ∀ n, irqOracle n = 125) (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet)
    (hCfg : KCfgFL4) (hSuf : ∀ x ∈ (updateTimeStamp cewx5_s0).1, cewx4_Suf x.2) :
    ∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_interrupt_entry wst JBoot.warI1 JBootQ.w1 (gaiState cewx5_ms) 125#u64 = ok r₁ ∧
      syscall.handle_interrupt_entry wst JBoot.warI1 w1h (gaiState cewx5_ms) 125#u64 = ok r₂ ∧
      EvOut false .interrupt cewx5_s0 σ₁' ∧ EvOut false .interrupt cewx5_t0 σ₂' ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂' ∧
      ReadsEquivX aagWX (liftX σ₁' xExt) (liftX σ₂' xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX σ₁' xExt) (liftX σ₂' xExt) ∧
      w1h ≠ JBootQ.w1 := by
  obtain ⟨r₁, σ₁', hr₁, ho₁, hj₁⟩ := cewx6_run (σ := cewx5_s0) O hFpu hFW hCfg cewx6_reach_s0 (cewx6_irqHw hL (σ := cewx5_s0) rfl)
  obtain ⟨r₂, σ₂', hr₂, ho₂, hj₂⟩ := cewx6_run (σ := cewx5_t0) O hFpu hFW hCfg cewx6_reach_t0 (cewx6_irqHw hL (σ := cewx5_t0) rfl)
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  obtain ⟨hR, hA⟩ := cewx5_closed' hnd hL hSuf ((), σ₁') ho₁ ((), σ₂') ho₂
  exact ⟨r₁, r₂, σ₁', σ₂', hr₁, hr₂, ho₁, ho₂, hj₁, hj₂, hR, hA, w1h_ne⟩

end

end Fl4Proofs.P4
