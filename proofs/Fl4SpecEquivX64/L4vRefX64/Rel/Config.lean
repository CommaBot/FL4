import Fl4Spec.Machine
import L4vRefX64.Spec.Kernel_Config

namespace L4vRefX64.Rel

open L4vRefX64.Spec

/-- The fields present in the frozen Lean config and the generated PC99 config. -/
structure KernelConfigMatches (cfg : Fl4Spec.KernelConfig) : Prop where
  numDomains_eq : cfg.numDomains = Kernel_Config.numDomains
  resetChunkBits_eq : cfg.resetChunkBits = Kernel_Config.resetChunkBits
  retypeFanOutLimit_eq : cfg.retypeFanOutLimit = Kernel_Config.retypeFanOutLimit

/-- [P] The fixed Lean kernel configuration corresponds to the checked PC99 MCS configuration. -/
abbrev ConfigRel : Prop := KernelConfigMatches Fl4Spec.kernelConfig

end L4vRefX64.Rel
