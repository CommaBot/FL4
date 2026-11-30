/-
FL4 difference (Fl4SpecA64/PORTING.md, "Ext boundary"): **the values FL4's
AArch64 kernel reads at boot** that its invocations test, which l4v's
AArch64 spec does not have (it fixes a platform in `Kernel_Config`).

* `Fl4A64Platform`: the highest SPI's INTID (`Arch::max_spi`, from the GIC's
  `GICD_TYPER`), the number of cores running the kernel (`ks::NUM_NODES`), and
  whether the CPU has pointer authentication (`Arch::has_pauth`) and hardware
  access-flag updates (`Arch::hw_access_flag`, `TCR_EL1.HA`), the Stage-2 IPA
  size (`Arch::s2_ipa_bits`), the VGIC's `VTR` (`Arch::vcpu_vgic_vtr`) and the
  CPU's `MIDR_EL1` (`Arch::vcpu_midr`; the last three for `Ext/Stage2` and
  `Ext/ARMVCPURun`);
* `fl4A64Platform`: one such value, unspecified (an opaque constant, as l4v's
  `Kernel_Config`), with its facts (`maxSpi ≤ 1019`, `0 < numNodes ≤ 128`: the
  GIC architecture's SPI range and `irq::BANKED_CORES`);
* FL4's IRQ numbers (`crates/fl4-core/src/arch/aarch64/layout.rs` `irq`):
  `fl4IrqOf id cpu` (`irq::of`): an SGI/PPI (`id < 32`) is banked per core at
  `1024 + 32 * (cpu % 128) + id`, an LPI (`id ≥ 8192`) at `5120 + (id - 8192)`
  (at most 256), an SPI is its INTID; `fl4LpiBase`, `fl4NumLpis`.

The values are FL4's boot-time facts: a refinement takes the kernel's
values as these (platform facts, `[P]`), as the x86 port's `x64Plat`.

The ported modules are not changed.
-/
import Fl4SpecA64.Machine

namespace Fl4SpecA64

open Fl4Spec

/-- FL4's AArch64 boot-time platform values (the module docstring). -/
structure Fl4A64Platform where
  /-- the highest SPI's INTID (`Arch::max_spi`) -/
  maxSpi : Word
  /-- the cores running the kernel (`ks::NUM_NODES`) -/
  numNodes : Nat
  /-- pointer authentication (`Arch::has_pauth`) -/
  hasPauth : Bool
  /-- hardware access-flag updates (`Arch::hw_access_flag`) -/
  hwAccessFlag : Bool
  /-- the Stage-2 IPA size in bits (`Arch::s2_ipa_bits`, from the PA range) -/
  s2IpaBits : Nat
  /-- the VGIC's `ICH_VTR_EL2` / `GICH_VTR` (`Arch::vcpu_vgic_vtr`) -/
  vgicVtr : Word
  /-- `MIDR_EL1`, a new VCPU's `VPIDR_EL2` (`Arch::vcpu_midr`) -/
  vcpuMidr : Word
  maxSpi_le : maxSpi ≤ 1019
  numNodes_pos : 0 < numNodes
  numNodes_le : numNodes ≤ 128

instance : Inhabited Fl4A64Platform :=
  ⟨{ maxSpi := 1019, numNodes := 1, hasPauth := false, hwAccessFlag := false,
     s2IpaBits := 40, vgicVtr := 0, vcpuMidr := 0,
     maxSpi_le := by decide, numNodes_pos := by decide, numNodes_le := by decide }⟩

/-- FL4's AArch64 platform values (unspecified). -/
opaque fl4A64Platform : Fl4A64Platform

/-- `irq::NUM_BANKED`: the banked SGIs and PPIs of a core. -/
def fl4NumBanked : Word := 32
/-- `irq::BANKED_BASE`. -/
def fl4BankedBase : Word := 1024
/-- `irq::BANKED_CORES`. -/
def fl4BankedCores : Word := 128
/-- `irq::LPI_BASE` (`1024 + 128 * 32`). -/
def fl4LpiBase : Word := 5120
/-- `irq::NUM_LPIS`. -/
def fl4NumLpis : Word := 256
/-- `irq::LPI_ID_BASE`: the first LPI's GIC interrupt ID. -/
def fl4LpiIdBase : Word := 8192

/-- FL4's `irq::of`: the IRQ of interrupt `id` as core `cpu` takes it. -/
def fl4IrqOf (id cpu : Word) : Word :=
  if id ≥ fl4LpiIdBase then fl4LpiBase + (if id - fl4LpiIdBase ≤ fl4NumLpis then id - fl4LpiIdBase else fl4NumLpis)
  else if id < fl4NumBanked then fl4BankedBase + (cpu % fl4BankedCores) * fl4NumBanked + id
  else id

end Fl4SpecA64
