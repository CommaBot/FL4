/-
P3 (aarch64, A64-P3 non-vacuity witness 2, part 1): **a model `machine.Arch` for the Stage-3 syscall top**.

The first witness's `witAr` returned a default everywhere, so it violated `FaultEnvA.htu` / `hmb` (`ticks_to_us ≡ 0`,
`kernel_wcet_ticks ≡ 0`) and could not carry `NowAgreeA`; this module replaces it.

* `WA`: the arch state of the model. `ms` is the machine state (the arch's clock *is* the spec's: `now` reads
  `fl4RawCounterOracle (ms.timeState + 1)` and advances `ms` exactly as `rawStateA`), `dl` / `dlO` the programmed
  deadline of core 0 and a constant view of every other core, `s1` / `hi` / `s2` the last raw arguments of
  `set_vspace` / `set_high_vspace` / `set_stage2_vspace` (what `ArchSwFA`'s root log will be decoded from),
  `fpu` / `vcpu` the per-core FPU and VCPU views (unused by the operations yet; they are `ArchSwFA`'s data).
* `witArA`: the arch. Timer conversions, WCET, period and `max_spi` are the spec's / the platform's; `take_pending_irq`
  never takes an interrupt; `set_vspace` clears the high window when the Stage-1 root changes (`RootViewA.write`).
* `OpaqueWA` [P]: the facts about `opaque` spec constants the top asks (no Lean term proves or refutes them; any
  value of the constant's type is a model): one domain, `maxTicksToUs = U64::MAX`, WCET 10 µs, `fl4MinBudget`,
  `fl4MaxReleaseTime` and the tick conversions agree with l4v's, the period fits, the IRQ oracle only yields the
  VGIC maintenance line (a non-kernel IRQ: `getActiveIRQ true` never reports one), GICv2, `numNodes = 1`.
* Proved at `w1Ar witArA`: `ArchTotal`, `MaxSpi`, `ArchPlat`, `NowAgreeA` (at `WClock`), the budget / conversion
  agreements (`Fl4MinBudgetAgreeA`, `Fl4TicksToUsAgreeA`, `ScCfgTimeAgreeA`, `sporadic.max_release_time`),
  `IrqArchA`, `SniHypA`, `ArRootKeepA`, `FinPlatA`, `FaultEnvA`.
Not here: `IrqPlatA` (dedupe / F1 change it), `PollAgreeA` and `HPreEnvA` (dedupe C), `ArchSwFA`.

Named premises: [P] `OpaqueWA`. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.Stage3SysSendA
import Fl4ProofsA64.P3.VcpuPremisesA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit2
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section
open Classical

/-! ## The arch -/

/-- **The model arch state** (module docstring). -/
structure WA where
  ms : MachineState
  dl : DeadlineViewA
  dlO : DeadlineViewA
  s1 : U64 × U64
  hi : U64 × U64
  s2 : U64 × U64
  fpu : Nat → FpuCoreA
  vcpu : Nat → VcpuCoreViewA

/-- **The model arch** (module docstring). -/
def witArA : machine.Arch WA where
  private_device_frame := fun _ _ => ok false
  dma_ram := fun _ _ _ => ok false
  dma_frame := fun a _ _ _ => ok a
  virtualization := fun _ => ok 0#u64
  vcpu_capability := fun _ _ => ok 0#u64
  vcpu_barrier := fun a => ok a
  vcpu_sync := fun a _ _ => ok a
  vcpu_release := fun a _ => ok a
  invalidate_ept := fun a _ _ => ok a
  tdx_active := fun _ => ok false
  tdx_report := fun a _ _ _ _ _ _ _ _ _ => ok (0#u64, a)
  tdx_extend_rtmr := fun a _ _ _ _ _ _ _ => ok (0#u64, a)
  tdx_get_quote := fun a _ _ => ok (0#u64, a)
  now := fun a => ok (⟨fl4RawCounterOracle (a.ms.timeState + 1)⟩, { a with ms := rawStateA a.ms })
  set_deadline := fun a d => ok { a with dl := ⟨a.dl.backend, d.bv, fl4ProgrammedDeadline d.bv⟩ }
  us_to_ticks := fun _ u => ok ⟨fl4UsToTicks u.bv⟩
  ticks_to_us := fun _ v => ok ⟨ticksToUs v.bv⟩
  max_us := fun _ => ok ⟨fl4MaxPeriodUs * 8#64⟩
  kernel_wcet_ticks := fun _ => ok ⟨kernelWCETTicks⟩
  irq_pending := fun a => ok (false, a)
  take_pending_irq := fun a => ok (syscall.NO_IRQ, a)
  mask_irq := fun a _ _ => ok a
  ack_irq := fun a _ => ok a
  irq_free := fun a _ => ok a
  set_vspace := fun a r i =>
    ok (if r = a.s1.1 ∧ i = a.s1.2 then a else { a with s1 := (r, i), hi := (0#u64, 0#u64) })
  invalidate_page := fun a _ _ => ok a
  invalidate_asid := fun a _ => ok a
  invalidate_page_structures := fun a _ => ok a
  ioapic_map := fun a _ _ _ _ _ => ok (false, a)
  ioapic_map_remapped := fun a _ _ _ _ _ _ => ok (false, a)
  num_ioapics := fun _ => ok 0#u64
  ioapic_pins := fun _ _ => ok 0#u64
  port_in := fun a _ _ => ok (0#u64, a)
  port_out := fun a _ _ _ => ok a
  fpu_flush := fun a _ => ok a
  fpu_sanitise := fun a _ => ok a
  fpu_reload := fun a _ => ok a
  fpu_release := fun a _ => ok a
  remote_stall := fun a _ => ok a
  send_reschedule := fun a _ => ok a
  cache_op := fun a _ _ _ _ _ _ => ok a
  hw_access_flag := fun _ => ok fl4A64Platform.hwAccessFlag
  max_spi := fun _ => ok ⟨fl4A64Platform.maxSpi⟩
  configure_irq := fun a _ _ _ => ok a
  msi_map := fun a _ _ _ _ => ok (0#u64, a)
  s2_ipa_bits := fun _ => ok 40#u64
  set_stage2_vspace := fun a r i => ok { a with s2 := (r, i) }
  invalidate_stage2_page := fun a _ _ => ok a
  invalidate_stage2_vmid := fun a _ => ok a
  vcpu_flush := fun a _ => ok a
  vcpu_flush_state := fun a _ _ => ok a
  vcpu_vgic_vtr := fun _ => ok ⟨fl4A64Platform.vgicVtr⟩
  vcpu_gic_version := fun _ => ok 0#u64
  vcpu_midr := fun _ => ok ⟨fl4A64Platform.vcpuMidr⟩
  has_pauth := fun _ => ok fl4A64Platform.hasPauth
  next_pac_epoch := fun a => ok (0#u64, a)
  kernel_ttbr1_entry := fun _ _ _ => ok 0#u64
  set_high_vspace := fun a r i => ok { a with hi := (r, i) }
  invalidate_high_page := fun a _ => ok a
  invalidate_high_vspace := fun a _ => ok a
  putc := fun a _ => ok a
  get_char := fun a => ok (0#u64, a)
  halt := fun a => ok a

/-- **The arch of the witness**: the model with one kernel TTBR1 table (as `w1_stage3_one`). -/
abbrev AR1 : machine.Arch WA := w1Ar witArA

/-- The clock relation of the model: the arch state's machine state is the spec's. -/
def WClock (a : WA) (ms : MachineState) : Prop := a.ms = ms

/-- The deadline view of the model: core 0 is `dl`, every other core `dlO`. -/
def witTm (a : WA) (c : Nat) : DeadlineViewA := if c = 0 then a.dl else a.dlO

/-- **[W] The spec's clock and the raw counter agree** at a state whose last observation is the next raw sample. A witness-world fact about
two `opaque` oracles (both `0` there); a separate named premise, carried as the field `OpaqueWA.hNow`. -/
def WitClockAgree : Prop := ∀ ms : MachineState, ms.lastMachineTime = fl4RawCounterOracle (ms.timeState + 1) →
  fl4ReadRawCounter ms = getCurrentTime ms

/-- **The facts about `opaque` constants the witness world needs** [P] (module docstring). Only independent facts, one per
constant (a value of the constant's type is a model: `P3/A64Wit2PlatA`); `hag`, `hconv`, `hlimit`, `maxP` and `v2` are
*derived* below from the real definitions (`fl4MinBudget`, `MIN_BUDGET`, `fl4TicksToUs`, ...). `irq` is a property of
the witness world, not of FL4's platform: the oracle never yields a kernel-visible line (it will be listed in §9). -/
structure OpaqueWA : Prop where
  /-- one scheduling domain (`opaque kernelConfig`) -/
  nd : numDomains = 1
  /-- `maxIRQ = 5375` (`opaque kernelConfig`; `HPreEnvA.hMax`) -/
  maxIRQ : kernelConfig.maxIRQ = 5375
  /-- GICv2 (`opaque kernelConfig`) -/
  gic : kernelConfig.configArmGicV3 = false
  /-- `numNodes = 1` (`opaque fl4A64Platform`; [P]) -/
  nodes : fl4A64Platform.numNodes = 1
  /-- the reset chunk size is 16 bits (`opaque kernelConfig`; the Untyped reset arm's `hchunk`) -/
  chunk : resetChunkBits = 16
  /-- the Stage-2 IPA width is 40 (`opaque fl4A64Platform`; `ar1_plat`'s width; the Untyped reset arm's `hIpa`) -/
  ipaBits : fl4A64Platform.s2IpaBits = 40
  /-- `maxTicksToUs = U64::MAX` (`opaque maxTicksToUs`) -/
  max : maxTicksToUs = core.num.U64.MAX.bv
  /-- kernel WCET 10 µs (`opaque timeConsts`; FL4's build) -/
  wcetUs : kernelWCETUs = 10
  /-- 1000 ticks per timer unit (`opaque timeConsts`) -/
  tpt : ticksPerTimerUnit = 1000
  /-- timer unit 1 (`opaque timeConsts`) -/
  tu : timerUnit = 1
  /-- a 10^9 Hz counter (`opaque fl4TimerFrequencyHz`) -/
  freq : fl4TimerFrequencyHz = 1000000000
  /-- `fl4MaxPeriodUs = MAX_PERIOD_US` (`opaque fl4MaxPeriodUs`) -/
  period : fl4MaxPeriodUs = MAX_PERIOD_US
  /-- the raw counter oracle is monotone (`opaque fl4RawCounterOracle`) -/
  hC : ∀ i, fl4RawCounterOracle i ≤ fl4RawCounterOracle (i + 1)
  /-- **[W]** `WitClockAgree` (`opaque timeOracle`, `opaque fl4RawCounterOracle`; `KEntryFaultInA.hNow`) -/
  hNow : WitClockAgree

theorem wConvA (t : Word64) : BitVec.ofNat 64 (t.toNat * 1000000 / 1000000000) = t / (1000 / 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_udiv]
  have h1 : t.toNat * 1000000 / 1000000000 = t.toNat / 1000 := by omega
  have h2 : ((1000 : Word64) / 1).toNat = 1000 := rfl
  rw [h1, h2]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) t.isLt)

/-- GICv2. -/
theorem OpaqueWA.v2 (O : OpaqueWA) : config_ARM_GIC_V3 = false := O.gic

/-- **`fl4MinBudget = MIN_BUDGET`**, from the real definitions. -/
theorem OpaqueWA.hag (O : OpaqueWA) : fl4MinBudget = MIN_BUDGET := by
  unfold fl4MinBudget MIN_BUDGET kernelWCETTicks usToTicks fl4UsToTicks
  rw [O.wcetUs, O.tpt, O.tu, O.freq]
  first | decide | rfl

/-- **`fl4TicksToUs = ticksToUs`**, from the real definitions. -/
theorem OpaqueWA.hconv (O : OpaqueWA) : Fl4TicksToUsLegacyAgree := by
  intro t
  unfold fl4TicksToUs ticksToUs
  rw [O.tpt, O.tu, O.freq]
  exact wConvA t

/-- **`fl4MaxReleaseTime = MAX_RELEASE_TIME`**, from the real definitions. -/
theorem OpaqueWA.hlimit (O : OpaqueWA) : fl4MaxReleaseTime = MAX_RELEASE_TIME := by
  unfold fl4MaxReleaseTime MAX_RELEASE_TIME MAX_PERIOD usToTicks fl4UsToTicks
  rw [O.period, O.tpt, O.tu, O.freq]
  first | decide | rfl

/-- `fl4MaxPeriodUs · 8` fits a `u64`. -/
theorem OpaqueWA.maxP (O : OpaqueWA) : fl4MaxPeriodUs.toNat < 2 ^ 61 := by
  rw [O.period]; first | decide | rfl

/-! ## Totality and the platform facts -/

theorem ar1_total : P0.ArchTotal AR1 := by
  constructor <;> intros <;> first
    | exact (WP.spec_ok _).2 trivial
    | (simp only [AR1, w1Ar]; split <;> exact (WP.spec_ok _).2 trivial)

theorem ar1_spi : MaxSpi AR1 := fun _ => (WP.spec_ok _).2 (by
  have h := BitVec.le_def.1 fl4A64Platform.maxSpi_le
  have e : (1019 : BitVec 64).toNat = 1019 := rfl
  show fl4A64Platform.maxSpi.toNat ≤ 1019
  omega)

theorem ar1_plat : ArchPlat AR1 := ⟨⟨40#u64, fun _ => rfl⟩, fun _ => rfl⟩

/-- **`NowAgreeA` at `WClock`.** -/
theorem ar1_now : NowAgreeA AR1 WClock := by
  intro a ms h
  subst h
  exact (WP.spec_ok _).2 ⟨rfl, rfl⟩

theorem ar1_minBudget (a : WA) : sporadic.min_budget AR1 a ⦃ mb => mb.bv = MIN_BUDGET ⦄ := by
  unfold sporadic.min_budget
  show (do let i ← (ok ⟨kernelWCETTicks⟩ : Result U64); ok (core.num.U64.wrapping_mul i 2#u64)) ⦃ _ ⦄
  simp only [bind_ok]
  rw [WP.spec_ok, core.num.U64.wrapping_mul_bv_eq]
  show kernelWCETTicks * 2 = MIN_BUDGET
  exact BitVec.mul_comm _ _

theorem ar1_fl4MinBudget (O : OpaqueWA) : ∀ a, Fl4MinBudgetAgreeA AR1 a := fun a =>
  WP.spec_mono (ar1_minBudget a) fun _ h => h.trans O.hag.symm

theorem ar1_ticksToUs : ∀ a v, AR1.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄ :=
  fun _ _ => (WP.spec_ok _).2 rfl

theorem ar1_toUs (O : OpaqueWA) : ∀ a, Fl4TicksToUsAgreeA AR1 a :=
  fun _ v => (WP.spec_ok _).2 (O.hconv v.bv).symm

theorem ar1_usToTicks (a : WA) : ∀ us, AR1.us_to_ticks a us ⦃ v => v.bv = fl4UsToTicks us.bv ⦄ :=
  fun _ => (WP.spec_ok _).2 rfl

/-- `max_period_us` returns `fl4MaxPeriodUs`. -/
theorem ar1_maxPeriod' (O : OpaqueWA) (a : WA) :
    sporadic.max_period_us AR1 a ⦃ v => v.bv = fl4MaxPeriodUs ⦄ := by
  unfold sporadic.max_period_us
  show (do let i ← (ok (⟨fl4MaxPeriodUs * 8#64⟩ : U64) : Result U64); i / 8#u64) ⦃ _ ⦄
  simp only [bind_ok]
  refine WP.spec_mono (U64.div_spec (x := ⟨fl4MaxPeriodUs * 8#64⟩) (y := 8#u64) (by decide)) ?_
  intro z hz
  have hM := O.maxP
  have h1 : (⟨fl4MaxPeriodUs * 8#64⟩ : U64).val = fl4MaxPeriodUs.toNat * 8 := by
    show (fl4MaxPeriodUs * 8#64).toNat = _
    rw [BitVec.toNat_mul]
    have e8 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [e8]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hM (by decide)) (by norm_num))
  have h8 : (8#u64 : U64).val = 8 := rfl
  rw [h1, h8, Nat.mul_div_cancel _ (by decide : 0 < 8)] at hz
  exact BitVec.eq_of_toNat_eq hz

/-- **`ScCfgTimeAgreeA` at the model arch.** -/
theorem ar1_cfgTime (O : OpaqueWA) (a : WA) : ScCfgTimeAgreeA AR1 a where
  maxPeriod := by
    obtain ⟨v, hv, e⟩ := spec_existsA (ar1_maxPeriod' O a)
    exact ⟨v, hv, e⟩
  usToTicks := ar1_usToTicks a
  minBudget := WP.spec_mono (ar1_minBudget a) fun _ h => h.trans O.hag.symm
  wcetUs := O.wcetUs

/-- `max_release_time` is the spec's limit (the `hLimit` of `HPreEnvA`). -/
theorem ar1_limit (O : OpaqueWA) (a : WA) :
    sporadic.max_release_time AR1 a ⦃ v => v.bv = fl4MaxReleaseTime ⦄ :=
  (ar1_cfgTime O a).maxRelease

/-- **`IrqArchA` at the model arch** (`AR0 = MR = True`). -/
theorem ar1_irqArch (O : OpaqueWA) : IrqArchA AR1 (fun _ _ => True) (fun _ _ => True) where
  maskKeep _ _ _ _ _ := (WP.spec_ok _).2 trivial
  ackKeep _ _ _ _ := (WP.spec_ok _).2 trivial
  mask _ ms irq b _ _ := (WP.spec_ok _).2
    ⟨{ ms with irqMasks := Function.update ms.irqMasks (BitVec.ofNat 13 irq.val) b },
      by first | exact Set.mem_singleton _ | simp [maskInterrupt, NonDet.modify], trivial⟩
  ack _ _ _ _ := (WP.spec_ok _).2 trivial
  signalMask h := by rw [O.v2] at h; cases h

/-- **`SniHypA` at the model arch** (core 0, the one core). -/
theorem ar1_sni (a : WA) : SniHypA AR1 witTm a 0 where
  precision := ⟨⟨fl4UsToTicks (1#u64).bv⟩, rfl, rfl⟩
  program d := (WP.spec_ok _).2 ⟨rfl, rfl, rfl, fun c hc => by simp [witTm, hc]⟩

/-- **`ArRootKeepA` at the model arch** (the trivial relation). -/
theorem ar1_rootKeep : ArRootKeepA AR1 (fun (_ : WA) (_ : HwRootA) => True) where
  set_vspace _ _ _ c _ := by
    refine (WP.spec_ok _).2 ⟨c, trivial⟩
  set_stage2_vspace _ _ _ c _ := (WP.spec_ok _).2 ⟨c, trivial⟩
  set_high_vspace _ _ _ c _ := (WP.spec_ok _).2 ⟨c, trivial⟩
  set_deadline _ _ c _ := (WP.spec_ok _).2 ⟨c, trivial⟩
  send_reschedule _ _ c _ := (WP.spec_ok _).2 ⟨c, trivial⟩

/-- **`FinPlatA` at the model arch** (the trivial relation). -/
theorem ar1_finPlat (O : OpaqueWA) : FinPlatA AR1 (fun (_ : WA) (_ : HwRootA) => True) where
  h1 := O.nodes
  arK := ar1_rootKeep
  toUs := ar1_toUs O
  hmax := O.max
  htu := ar1_ticksToUs
  vcpuPlat := { midr := fun _ => rfl, vtr := fun _ => rfl, gic := fun _ => ⟨0#u64, rfl, by rw [O.v2]; decide⟩ }
  vcpuKeeps :=
    { vcpu_flush := by intros; exact (WP.spec_ok _).2 trivial
      vcpu_flush_state := by intros; exact (WP.spec_ok _).2 trivial
      fpu_flush := by intros; exact (WP.spec_ok _).2 trivial
      fpu_release := by intros; exact (WP.spec_ok _).2 trivial
      mask_irq := by intros; exact (WP.spec_ok _).2 trivial }
  vcpuVmRoot := fun {S} st _ =>
    { set_vm_root := fun s a h t _ =>
        WP.spec_mono (vspace.set_vm_root.same ar1_total s a t) fun r e => ⟨e, h, trivial⟩ }

/-- **`FaultEnvA` at the model arch**, over any store and ghost sets whose cores are in range. -/
theorem ar1_faultEnv {S : Type} {st : machine.Store S} [LawfulStore st] (O : OpaqueWA) (Z : XSetsA)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) : FaultEnvA st AR1 Z where
  hA := ar1_total
  hCs := hCs
  h1 := O.nodes
  hmb := ar1_minBudget
  hmax := O.max
  htu := ar1_ticksToUs

end

end Fl4ProofsA64.P3.Wit2
