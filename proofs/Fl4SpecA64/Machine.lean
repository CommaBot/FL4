/-
The machine interface of the seL4 abstract specification, AArch64 (hypervisor
mode), MCS. l4v `rt` @ f44de69 (Fl4SpecA64/PORTING.md).

Ports, in this order:
- the parts of l4v `lib/Word_Lib` and `lib/Lib` the spec relies on (word
  operations, `undefined`, `the`, `THE`, `partial_inv`, list helpers): a
  near-copy of the x86 port's `Fl4Spec/Machine.lean` section (PORTING.md);
- the generated `Kernel_Config` constants the AArch64 spec uses, with the facts
  `spec/machine/Kernel_Config_Lemmas` and
  `spec/machine/AARCH64/Arch_Kernel_Config_Lemmas` state of them;
- `spec/machine/AARCH64/Platform`;
- `spec/machine/Time` (generic; near-copy of the x86 port's, without its
  `MAX_PERIOD_US` deviation);
- `spec/design/m-skel/AARCH64/MachineTypes` (with the Haskell parts it
  includes: `SEL4/Machine/RegisterSet/AARCH64.hs`, `VPPIEventIRQ` of
  `SEL4/Object/Structures/AARCH64.hs`, and the listed declarations of
  `SEL4/Machine/Hardware/AARCH64.hs`);
- `spec/machine/MachineMonad` (generic);
- `spec/machine/AARCH64/MachineOps`;
- `spec/machine/MachineExports` (only requalifications; nothing to port);
- `spec/abstract/AARCH64/Machine_A` and `spec/abstract/MiscMachine_A`.

The AArch64 theories of l4v `rt` are MCS already (unlike X64): nothing here is
taken from another architecture.
-/
import Fl4Spec.Monad
import Fl4SpecA64.Ext.UserTop
import Mathlib.Logic.Function.Basic

namespace Fl4SpecA64

open Fl4Spec
open Classical

noncomputable section

/-! ## Lib and Word_Lib helpers -/

/-- l4v `machine_word` / `word64`. -/
abbrev Word := BitVec 64
/-- l4v `word8`. -/
abbrev Word8 := BitVec 8
/-- l4v `word16`. -/
abbrev Word16 := BitVec 16
/-- l4v `word32`. -/
abbrev Word32 := BitVec 32
/-- l4v `word64`. -/
abbrev Word64 := BitVec 64

/-- l4v: Word_Lib.word_bits (`LENGTH(machine_word_len)`). -/
def wordBits : Nat := 64
/-- l4v: Word_Lib.word_size (bytes in a machine word). -/
def wordSize : Nat := 8
/-- l4v: Word_Lib.word_size_bits. -/
def wordSizeBits : Nat := 3

/-- l4v: Word_Lib.mask, `2 ^ n - 1` (all ones when `n ≥ w`). -/
def mask {w : Nat} (n : Nat) : BitVec w := (1 <<< n) - 1

/-- l4v: Word_Lib.ucast, unsigned cast between word lengths. -/
abbrev ucast {v : Nat} (w : Nat) (x : BitVec v) : BitVec w := x.setWidth w

/-- l4v: Word_Lib.alignUp (More_Word_Operations), `x + 2 ^ n - 1 AND NOT
(2 ^ n - 1)`: round up to a multiple of `2 ^ n`. -/
def alignUp {w : Nat} (x : BitVec w) (n : Nat) : BitVec w :=
  (x + BitVec.ofNat w (2 ^ n) - 1) &&& ~~~(BitVec.ofNat w (2 ^ n) - 1)

/-- l4v: Word_Lib.unat. -/
abbrev unat {w : Nat} (x : BitVec w) : Nat := x.toNat

/-- l4v: Word_Lib.test_bit (infix `!!`). -/
abbrev testBit {w : Nat} (x : BitVec w) (n : Nat) : Bool := x.getLsbD n

/-- l4v: Word_Lib.to_bl, the bits of a word, most significant first. -/
def toBl {w : Nat} (x : BitVec w) : List Bool := (List.range w).reverse.map x.getLsbD

/-- l4v: Word_Lib.of_bl, a word from a bit list, most significant first
(truncated to the word length). -/
def ofBl {w : Nat} (bs : List Bool) : BitVec w :=
  bs.foldl (fun acc b => (acc <<< 1) ||| (if b then 1 else 0)) 0

/-- l4v: Word_Lib.word_rcat, concatenate words, most significant first. -/
def wordRcat {m n : Nat} (ws : List (BitVec m)) : BitVec n :=
  ws.foldl (fun acc b => (acc <<< m) ||| b.setWidth n) 0

/-- l4v: Word_Lib.word_rsplit, split a word into words of length `m`, most
significant first. -/
def wordRsplit {n m : Nat} (w : BitVec n) : List (BitVec m) :=
  (List.range ((n + m - 1) / m)).reverse.map fun k => (w >>> (k * m)).setWidth m

/-- l4v: Word_Lib.upto_enum on words (`[a .e. b]`), in the form of l4v's
lemma `upto_enum_word`: `map of_nat [unat a ..< Suc (unat b)]`. -/
def uptoEnum {w : Nat} (a b : BitVec w) : List (BitVec w) :=
  (List.range' a.toNat (b.toNat + 1 - a.toNat)).map (BitVec.ofNat w)

/-- l4v: Word_Lib.upto_enum_step (`[a, b .e. c]`). -/
def uptoEnumStep {w : Nat} (a b c : BitVec w) : List (BitVec w) :=
  if c < a then [] else (uptoEnum 0 ((c - a) / (b - a))).map fun x => a + x * (b - a)

/-- l4v: Enumeration.enum for words: every value, in increasing order. -/
def wordEnum (w : Nat) : List (BitVec w) := (List.range (2 ^ w)).map (BitVec.ofNat w)

/-- l4v: Enumeration.assocs on a word domain. -/
def assocs {w : Nat} {β : Type} (f : BitVec w → β) : List (BitVec w × β) :=
  (wordEnum w).map fun x => (x, f x)

/-- l4v `[i..j]` on `int`. -/
def intUpto (i j : Int) : List Int := (List.range (j - i + 1).toNat).map fun k : Nat => i + (k : Int)

/-- l4v: Word_Lib.More_Word_Operations.ptr_add. -/
def ptrAdd {w : Nat} (ptr : BitVec w) (n : Nat) : BitVec w := ptr + BitVec.ofNat w n

/-- l4v: Word_Lib.Aligned.is_aligned (`2 ^ n dvd unat w`). -/
def isAligned {w : Nat} (x : BitVec w) (n : Nat) : Prop := 2 ^ n ∣ x.toNat

/-- Isabelle/HOL `undefined`: an unspecified value of a (nonempty) type. -/
def undefined {α : Sort _} [h : Nonempty α] : α := Classical.choice h

/-- Isabelle/HOL `the`: the content of `Some`, `undefined` for `None`. -/
def the {α : Type} [Nonempty α] : Option α → α
  | some x => x
  | none => undefined

/-- Isabelle/HOL `THE x. P x`: the unique value satisfying `P` (an
unspecified value if there is none or more than one). -/
def The {α : Type} [Nonempty α] (P : α → Prop) : α :=
  if h : ∃! x, P x then Classical.choose h else undefined

/-- l4v: Lib.partial_inv. -/
def partialInv {α β : Type} [Nonempty α] (f : α → β) (x : β) : Option α :=
  if ∃! y, f y = x then some (The fun y => f y = x) else none

/-- Isabelle/HOL `Max` on a finite set: its greatest element (an
unspecified value for the empty set, as in Isabelle). -/
def setMax {α : Type} [LE α] [Nonempty α] (S : Set α) : α :=
  The fun m => m ∈ S ∧ ∀ x ∈ S, x ≤ m

/-- l4v: Word_Lib.Enumeration.the_index (`primrec (nonexhaustive)`): the
position of the first occurrence of `y` in a list. -/
def theIndex {α : Type} [DecidableEq α] : List α → α → Nat
  | [], _ => undefined
  | x :: xs, y => if x = y then 0 else theIndex xs y + 1

/-- Isabelle/HOL `dom` of a partial map. -/
def dom {α β : Type} (m : α → Option β) : Set α := {a | m a ≠ none}

/-- Isabelle/HOL `ran` of a partial map. -/
def ran {α β : Type} (m : α → Option β) : Set β := {b | ∃ a, m a = some b}

/-! ## Kernel_Config

`Kernel_Config` is generated from the C kernel's build configuration. Its
constants stay unspecified here, constrained by exactly the facts that
`Kernel_Config_Lemmas` and `AARCH64/Arch_Kernel_Config_Lemmas` prove of them
(by unfolding the generated values). FL4's values are platform facts for the
refinement, not part of the port. -/

/-- The unspecified constants of `Kernel_Config` used by the AArch64 spec, with
the facts that `Kernel_Config_Lemmas` and `Arch_Kernel_Config_Lemmas` prove of
them. -/
structure KernelConfig where
  numDomains : Nat
  numDomains_not_zero : 0 < numDomains
  numDomains_fits_domainBits : numDomains ≤ 2 ^ 8
  /-- `CONFIG_RESET_CHUNK_BITS` (no lemmas about it in l4v) -/
  resetChunkBits : Nat
  /-- `CONFIG_RETYPE_FAN_OUT_LIMIT` (no lemmas about it in l4v) -/
  retypeFanOutLimit : Word64
  /-- `maxIRQ`, the largest interrupt number -/
  maxIRQ : Nat
  /-- l4v Arch_Kernel_Config_Lemmas `maxIRQ_less_2p_irqBits` (`irqBits` is the
  concrete `13`, see `irqBits`) -/
  maxIRQ_less_2p_irqBits : maxIRQ < 2 ^ 13
  /-- l4v Arch_Kernel_Config_Lemmas `irqVTimerEvent_le_maxIRQ` (`irqVTimerEvent = 27`) -/
  irqVTimerEvent_le_maxIRQ : 27 ≤ maxIRQ
  /-- `physBase`, the physical address the kernel image is loaded relative to -/
  physBase : Word64
  /-- `config_ARM_GIC_V3` -/
  configArmGicV3 : Bool
  /-- `config_DISABLE_WFI_WFE_TRAPS` -/
  configDisableWfiWfeTraps : Bool
  /-- `CONFIG_L1_CACHE_LINE_SIZE_BITS` -/
  l1CacheLineSizeBits : Nat
  /-- l4v Arch_Kernel_Config_Lemmas `cacheLineBits_sanity` -/
  cacheLineBits_sanity : 2 ≤ l1CacheLineSizeBits ∧ l1CacheLineSizeBits ≤ 12

instance : Inhabited KernelConfig :=
  ⟨{ numDomains := 1, numDomains_not_zero := by decide, numDomains_fits_domainBits := by decide,
     resetChunkBits := 8, retypeFanOutLimit := 256,
     maxIRQ := 383, maxIRQ_less_2p_irqBits := by decide,
     irqVTimerEvent_le_maxIRQ := by decide,
     physBase := 0x40000000, configArmGicV3 := true,
     configDisableWfiWfeTraps := false,
     l1CacheLineSizeBits := 6, cacheLineBits_sanity := by decide }⟩

/-- The build configuration (stands for the generated `Kernel_Config`). -/
opaque kernelConfig : KernelConfig

/-- l4v: Kernel_Config.numDomains (generated; unspecified here). -/
def numDomains : Nat := kernelConfig.numDomains

/-- l4v: Kernel_Config_Lemmas.numDomains_not_zero. -/
theorem numDomains_not_zero : 0 < numDomains := kernelConfig.numDomains_not_zero

/-- l4v: Kernel_Config_Lemmas.domainBits. -/
def domainBits : Nat := 8

/-- l4v: Kernel_Config_Lemmas.numDomains_fits_domainBits. -/
theorem numDomains_fits_domainBits : numDomains ≤ 2 ^ domainBits :=
  kernelConfig.numDomains_fits_domainBits

/-- l4v: Kernel_Config.resetChunkBits (generated from `CONFIG_RESET_CHUNK_BITS`;
unspecified here). -/
def resetChunkBits : Nat := kernelConfig.resetChunkBits

/-- l4v: Kernel_Config.retypeFanOutLimit (generated from
`CONFIG_RETYPE_FAN_OUT_LIMIT`; unspecified here). -/
def retypeFanOutLimit : Word64 := kernelConfig.retypeFanOutLimit

/-- l4v: Kernel_Config.irqBits (generated). A concrete width, not part of the
opaque `kernelConfig` (PORTING.md, "Concrete widths"): `13`, the width of FL4's
AArch64 IRQ numbers (`fl4-core` `arch/aarch64/layout.rs` `irq`: SPIs up to
1019, each core's banked SGIs/PPIs at `1024 + 32 * core` for 128 cores, then 256
LPIs; `MAX = 5375 < 2 ^ 13`). Only the value `maxIRQ` stays configured. -/
def irqBits : Nat := 13

/-- l4v: Kernel_Config.physBase (generated; unspecified here). -/
def physBase : Word64 := kernelConfig.physBase

/-- l4v: Kernel_Config.config_ARM_PA_SIZE_BITS_40 (generated). Concrete
`false` (PORTING.md, "Concrete widths"): it selects the type widths
`vs_index` (9 bits), `vm_level` (5 levels: four page-table levels and the ASID
pool level) and `ppn`, which match FL4's fixed 4 KiB-granule, 4-level VSpace
with a 512-entry top-level table. -/
def config_ARM_PA_SIZE_BITS_40 : Bool := false

/-- l4v: Kernel_Config.config_ARM_GIC_V3 (generated; unspecified here). -/
def config_ARM_GIC_V3 : Bool := kernelConfig.configArmGicV3

/-- l4v: Kernel_Config.config_DISABLE_WFI_WFE_TRAPS (generated; Haskell
`isabelleOp`; unspecified here). -/
def config_DISABLE_WFI_WFE_TRAPS : Bool := kernelConfig.configDisableWfiWfeTraps

/-- l4v: Kernel_Config.CONFIG_L1_CACHE_LINE_SIZE_BITS (generated; unspecified
here). -/
def CONFIG_L1_CACHE_LINE_SIZE_BITS : Nat := kernelConfig.l1CacheLineSizeBits

/-- l4v: Kernel_Config.config_HAVE_FPU. Always set on AArch64 (every AArch64
seL4 configuration selects `CONFIG_HAVE_FPU`). -/
def config_HAVE_FPU : Bool := true

/-! ## Platform (spec/machine/AARCH64/Platform) -/

/-- l4v: Platform.int_word (`32 signed word`, C int literals). -/
abbrev IntWord := BitVec 32

/-- l4v: Platform.AARCH64.irq_len (`value_type irq_len = Kernel_Config.irqBits`). -/
abbrev irqLen : Nat := irqBits
/-- l4v: Platform.AARCH64.irq (`irq_len word`). -/
abbrev Irq := BitVec irqLen

/-- l4v: Platform.AARCH64.maxIRQ (`Kernel_Config.maxIRQ`, a generic numeral: here
at every word length). -/
def maxIRQ {w : Nat} : BitVec w := BitVec.ofNat w kernelConfig.maxIRQ

/-- l4v: Arch_Kernel_Config_Lemmas.maxIRQ_less_2p_irqBits. -/
theorem maxIRQ_less_2p_irqBits : kernelConfig.maxIRQ < 2 ^ irqBits :=
  kernelConfig.maxIRQ_less_2p_irqBits

/-- l4v: Platform.AARCH64.numSGIs_bits. -/
def numSGIsBits : Nat := 4
/-- l4v: Platform.AARCH64.numSGIs. -/
def numSGIs : Nat := 2 ^ numSGIsBits

/-- l4v: Platform.AARCH64.gicNumTargets_bits. -/
def gicNumTargetsBits : Nat := if config_ARM_GIC_V3 then 32 else 3
/-- l4v: Platform.AARCH64.gicNumTargets. -/
def gicNumTargets : Nat := 2 ^ gicNumTargetsBits

/-- l4v: Platform.AARCH64.sgi_irq (`sgi_irq_len word`, `sgi_irq_len = numSGIs_bits`). -/
abbrev SgiIrq := BitVec numSGIsBits
/-- l4v: Platform.AARCH64.sgi_target (`sgi_target_len word`,
`sgi_target_len = gicNumTargets_bits`). Encoding (PORTING.md, "Concrete
widths"): the width is the concrete `32`, l4v's under GICv3, because the GIC
version is a value FL4 reads at boot. Under GICv2 (`gicNumTargets_bits = 3`) the
values agree: `decode_sgi_signal_invocation` checks `target < gicNumTargets`
before the cast. -/
abbrev SgiTarget := BitVec 32

/-- l4v: Platform.AARCH64.paddr. -/
abbrev Paddr := Word64

/-- l4v: Platform.AARCH64.toPAddr. -/
abbrev toPAddr (x : Word) : Paddr := x
/-- l4v: Platform.AARCH64.fromPAddr. -/
abbrev fromPAddr (x : Paddr) : Word := x

/-- l4v: Platform.AARCH64.canonical_bit. -/
def canonicalBit : Nat := 47

/-- l4v: Platform.AARCH64.cacheLineBits. -/
def cacheLineBits : Nat := CONFIG_L1_CACHE_LINE_SIZE_BITS

/-- l4v: Arch_Kernel_Config_Lemmas.cacheLineBits_sanity. -/
theorem cacheLineBits_sanity : 2 ≤ cacheLineBits ∧ cacheLineBits ≤ 12 :=
  kernelConfig.cacheLineBits_sanity

/-- l4v: Platform.AARCH64.kdevBase. -/
def kdevBase : Word := 0x000000FFFFE00000

/-- l4v: Platform.AARCH64.kernelELFBase (`2^40 - 2^30`). -/
def kernelELFBase : Word := 0x000000ffc0000000

/-- l4v: Platform.AARCH64.kernelELFPAddrBase. -/
def kernelELFPAddrBase : Word := physBase

/-- l4v: Platform.AARCH64.kernelELFBaseOffset. -/
def kernelELFBaseOffset : Word := kernelELFBase - kernelELFPAddrBase

/-- l4v: Platform.AARCH64.pptrBase (`0x8000000000`, 2^39). -/
def pptrBase : Word := 0x8000000000

/-- l4v: Platform.AARCH64.pptrUserTop. -/
def pptrUserTop : Word := mask (if config_ARM_PA_SIZE_BITS_40 then 40 else 44)

/-- l4v: Platform.AARCH64.pptrTop (`2^40 - 2^30`). -/
def pptrTop : Word := 0x000000ffc0000000

/-- l4v: Platform.AARCH64.paddrBase. -/
def paddrBase : Word := 0

/-- l4v: Platform.AARCH64.pptrBaseOffset. -/
def pptrBaseOffset : Word := pptrBase - paddrBase

/-- l4v: Platform.AARCH64.paddrTop. -/
def paddrTop : Word := pptrTop - pptrBaseOffset

/-- l4v: Platform.AARCH64.ptrFromPAddr. -/
def ptrFromPAddr (paddr : Paddr) : Word := paddr + pptrBaseOffset

/-- l4v: Platform.AARCH64.addrFromPPtr. -/
def addrFromPPtr (pptr : Word) : Paddr := pptr - pptrBaseOffset

/-- l4v: Platform.AARCH64.addrFromKPPtr. -/
def addrFromKPPtr (pptr : Word) : Paddr := pptr - kernelELFBaseOffset

/-- l4v: Platform.AARCH64.minIRQ. -/
def minIRQ : Irq := 0

/-- l4v: Platform.AARCH64.timerIRQ. -/
def timerIRQ : Irq := maxIRQ

/-- l4v: Platform.AARCH64.irqVGICMaintenance. -/
def irqVGICMaintenance : Irq := 25

/-- l4v: Platform.AARCH64.irqVTimerEvent. -/
def irqVTimerEvent : Irq := 27

/-- l4v: Arch_Kernel_Config_Lemmas.irqVTimerEvent_le_maxIRQ (on the numbers). -/
theorem irqVTimerEvent_le_maxIRQ : 27 ≤ kernelConfig.maxIRQ :=
  kernelConfig.irqVTimerEvent_le_maxIRQ

/-- l4v: Platform.AARCH64.vs_index_bits. -/
def vsIndexBits : Nat := if config_ARM_PA_SIZE_BITS_40 then 10 else 9

/-- l4v: Platform.AARCH64.vs_index_len (a `typedef` of `vs_index_bits`
elements, `LENGTH(vs_index_len) = vs_index_bits`). -/
abbrev vsIndexLen : Nat := vsIndexBits
/-- l4v: Platform.AARCH64.vs_index. -/
abbrev VsIndex := BitVec vsIndexLen

/-- l4v: Platform.AARCH64.pt_index_len. -/
abbrev ptIndexLen : Nat := 9
/-- l4v: Platform.AARCH64.pt_index. -/
abbrev PtIndex := BitVec ptIndexLen

/-- l4v: Platform.AARCH64.pt_array_len (`value_type`, `2 ^ LENGTH(pt_index_len)`). -/
def ptArrayLen : Nat := 2 ^ ptIndexLen
/-- l4v: Platform.AARCH64.vs_array_len (`value_type`, `2 ^ vs_index_bits`). -/
def vsArrayLen : Nat := 2 ^ vsIndexBits

/-! ## Time (spec/machine/Time) -/

/-- l4v: Time.maxTimer_us (unconstrained constant). -/
opaque maxTimerUs : Word64
/-- l4v: Time.max_ticks_to_us (unconstrained constant). -/
opaque maxTicksToUs : Word64
/-- l4v: Time.max_us_to_ticks (unconstrained constant). -/
opaque maxUsToTicks : Word64

/-- l4v: Time.ticks (`ticks_len word`, `ticks_len = 64`). -/
abbrev Ticks := BitVec 64
/-- l4v: Time.time. -/
abbrev Time := BitVec 64

/-- l4v: Time.max_time (`max_word`). -/
abbrev maxTime : Time := BitVec.allOnes 64

/-- l4v: Time.μs_in_ms. -/
def μsInMs : Word64 := 1000

/-- l4v: Time.MAX_PERIOD_US (one hour in microseconds). -/
def MAX_PERIOD_US : Word64 := 60 * 60 * 1000 * 1000

/-- The unspecified timer constants of l4v `Time` (`kernelWCET_us`,
`ticks_per_timer_unit`, `timer_unit`) bundled with the axioms Time.thy states
about them (`axiomatization where ...`). The witness in the `Inhabited`
instance is the one of Time.thy's consistency `notepad` (100, 50, 1). -/
structure TimeConsts where
  kernelWCETUs : Ticks
  ticksPerTimerUnit : Ticks
  timerUnit : Ticks
  kernelWCET_us_pos2 : 0 < 2 * kernelWCETUs
  MIN_BUDGET_le_MAX_PERIOD : 2 * kernelWCETUs ≤ MAX_PERIOD_US
  ticks_per_timer_unit_non_zero : ticksPerTimerUnit ≠ 0
  MIN_BUDGET_bound : 2 * unat kernelWCETUs * unat ticksPerTimerUnit < unat maxTime
  getCurrentTime_buffer_bound : 5 * unat MAX_PERIOD_US * unat ticksPerTimerUnit < unat maxTime
  kernelWCET_pos' : 0 < (kernelWCETUs * ticksPerTimerUnit) / timerUnit
  MIN_BUDGET_pos' : 0 < 2 * ((kernelWCETUs * ticksPerTimerUnit) / timerUnit)
  init_domain_time_pos : 0 < ((15 * μsInMs) * ticksPerTimerUnit) / timerUnit
  init_domain_time_bound : 15 * unat μsInMs * unat ticksPerTimerUnit < unat maxTime
  getCurrentTime_buffer_pos : 0 < 5 * ((MAX_PERIOD_US * ticksPerTimerUnit) / timerUnit)

instance : Inhabited TimeConsts :=
  ⟨{ kernelWCETUs := 100, ticksPerTimerUnit := 50, timerUnit := 1,
     kernelWCET_us_pos2 := by decide
     MIN_BUDGET_le_MAX_PERIOD := by decide
     ticks_per_timer_unit_non_zero := by decide
     MIN_BUDGET_bound := by decide
     getCurrentTime_buffer_bound := by decide
     kernelWCET_pos' := by decide
     MIN_BUDGET_pos' := by decide
     init_domain_time_pos := by decide
     init_domain_time_bound := by decide
     getCurrentTime_buffer_pos := by decide }⟩

/-- The timer constants of the machine (stands for Time.thy's `consts` and
`axiomatization`). -/
opaque timeConsts : TimeConsts

/-- l4v: Time.kernelWCET_us. -/
def kernelWCETUs : Ticks := timeConsts.kernelWCETUs
/-- l4v: Time.ticks_per_timer_unit. -/
def ticksPerTimerUnit : Ticks := timeConsts.ticksPerTimerUnit
/-- l4v: Time.timer_unit. -/
def timerUnit : Ticks := timeConsts.timerUnit

/-- l4v: Time.us_to_ticks. -/
def usToTicks (us : Ticks) : Ticks := (us * ticksPerTimerUnit) / timerUnit

/-- l4v: Time.ticks_to_us. -/
def ticksToUs (ticks : Ticks) : Ticks := ticks / (ticksPerTimerUnit / timerUnit)

/-- l4v: Time.kernelWCET_us_pos2 (axiom). -/
theorem kernelWCET_us_pos2 : 0 < 2 * kernelWCETUs := timeConsts.kernelWCET_us_pos2
/-- l4v: Time.MIN_BUDGET_le_MAX_PERIOD (axiom). -/
theorem MIN_BUDGET_le_MAX_PERIOD : 2 * kernelWCETUs ≤ MAX_PERIOD_US :=
  timeConsts.MIN_BUDGET_le_MAX_PERIOD
/-- l4v: Time.ticks_per_timer_unit_non_zero (axiom). -/
theorem ticks_per_timer_unit_non_zero : ticksPerTimerUnit ≠ 0 :=
  timeConsts.ticks_per_timer_unit_non_zero
/-- l4v: Time.MIN_BUDGET_bound (axiom). -/
theorem MIN_BUDGET_bound : 2 * unat kernelWCETUs * unat ticksPerTimerUnit < unat maxTime :=
  timeConsts.MIN_BUDGET_bound
/-- l4v: Time.getCurrentTime_buffer_bound (axiom). -/
theorem getCurrentTime_buffer_bound :
    5 * unat MAX_PERIOD_US * unat ticksPerTimerUnit < unat maxTime :=
  timeConsts.getCurrentTime_buffer_bound
/-- l4v: Time.kernelWCET_pos' (axiom). -/
theorem kernelWCET_pos' : 0 < usToTicks kernelWCETUs := timeConsts.kernelWCET_pos'
/-- l4v: Time.MIN_BUDGET_pos' (axiom). -/
theorem MIN_BUDGET_pos' : 0 < 2 * usToTicks kernelWCETUs := timeConsts.MIN_BUDGET_pos'
/-- l4v: Time.init_domain_time_pos (axiom). -/
theorem init_domain_time_pos : 0 < usToTicks (15 * μsInMs) := timeConsts.init_domain_time_pos
/-- l4v: Time.init_domain_time_bound (axiom). -/
theorem init_domain_time_bound : 15 * unat μsInMs * unat ticksPerTimerUnit < unat maxTime :=
  timeConsts.init_domain_time_bound
/-- l4v: Time.getCurrentTime_buffer_pos (axiom). -/
theorem getCurrentTime_buffer_pos : 0 < 5 * usToTicks MAX_PERIOD_US :=
  timeConsts.getCurrentTime_buffer_pos

/-- l4v: Time.MAX_PERIOD. -/
def MAX_PERIOD : Ticks := usToTicks MAX_PERIOD_US

/-- l4v: Time.kernelWCET_ticks. -/
def kernelWCETTicks : Ticks := usToTicks kernelWCETUs

/-- l4v: Time.time_buffer_const. -/
abbrev timeBufferConst : Ticks := 5

/-- l4v: Time.getCurrentTime_buffer. -/
abbrev getCurrentTimeBuffer : Ticks := timeBufferConst * MAX_PERIOD

/-- l4v: Time.MAX_RELEASE_TIME. -/
def MAX_RELEASE_TIME : Time := maxTime - 5 * MAX_PERIOD

/-! ## MachineTypes (spec/design/m-skel/AARCH64/MachineTypes)

### Register set (Haskell SEL4/Machine/RegisterSet/AARCH64.hs) -/

/-- l4v: MachineTypes.AARCH64.register (Haskell `Register`). Aliases: `NextIP`
is `ELR_EL1`, `X30` is `LR`, `TPIDR_EL0` is `TLS_BASE`. -/
inductive Register where
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9
  | x10 | x11 | x12 | x13 | x14 | x15 | x16 | x17 | x18 | x19
  | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 | x28 | x29 | x30
  | spEl0 | nextIP | spsrEl1 | faultIP | tpidrEl0 | tpidrroEl0
deriving DecidableEq, Repr, Inhabited

open Register in
/-- Haskell `[X0 .. X8]` (the derived `Enum` range). -/
def Register.x0ToX8 : List Register := [x0, x1, x2, x3, x4, x5, x6, x7, x8]

open Register in
/-- Haskell `[X0 .. X7]`. -/
def Register.x0ToX7 : List Register := [x0, x1, x2, x3, x4, x5, x6, x7]

open Register in
/-- Haskell `[X2 .. X5]`. -/
def Register.x2ToX5 : List Register := [x2, x3, x4, x5]

open Register in
/-- Haskell `[X9 .. X15]`. -/
def Register.x9ToX15 : List Register := [x9, x10, x11, x12, x13, x14, x15]

open Register in
/-- Haskell `[X19 .. X28]`. -/
def Register.x19ToX28 : List Register := [x19, x20, x21, x22, x23, x24, x25, x26, x27, x28]

open Register in
/-- Haskell `[X0 .. X30]`. -/
def Register.x0ToX30 : List Register :=
  [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19,
   x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30]

/-- l4v: MachineTypes.AARCH64.capRegister. -/
def capRegister : Register := .x0
/-- l4v: MachineTypes.AARCH64.msgInfoRegister. -/
def msgInfoRegister : Register := .x1
/-- l4v: MachineTypes.AARCH64.msgRegisters (`[X2 .. X5]`). -/
def msgRegisters : List Register := Register.x2ToX5
/-- l4v: MachineTypes.AARCH64.badgeRegister. -/
def badgeRegister : Register := .x0
/-- l4v: MachineTypes.AARCH64.frameRegisters
(`FaultIP : SP_EL0 : SPSR_EL1 : [X0 .. X8] ++ [X16, X17, X18, X29, X30]`). -/
def frameRegisters : List Register :=
  .faultIP :: .spEl0 :: .spsrEl1 :: (Register.x0ToX8 ++ [.x16, .x17, .x18, .x29, .x30])
/-- l4v: MachineTypes.AARCH64.gpRegisters
(`[X9 .. X15] ++ [X19 .. X28] ++ [TPIDR_EL0, TPIDRRO_EL0]`). -/
def gpRegisters : List Register :=
  Register.x9ToX15 ++ Register.x19ToX28 ++ [.tpidrEl0, .tpidrroEl0]
/-- l4v: MachineTypes.AARCH64.replyRegister. -/
def replyRegister : Register := .x6
/-- l4v: MachineTypes.AARCH64.nbsendRecvDest. -/
def nbsendRecvDest : Register := .x8
/-- l4v: MachineTypes.AARCH64.exceptionMessage. -/
def exceptionMessage : List Register := [.faultIP, .spEl0, .spsrEl1]
/-- l4v: MachineTypes.AARCH64.syscallMessage
(`[X0 .. X7] ++ [FaultIP, SP_EL0, NextIP, SPSR_EL1]`). -/
def syscallMessage : List Register := Register.x0ToX7 ++ [.faultIP, .spEl0, .nextIP, .spsrEl1]
/-- l4v: MachineTypes.AARCH64.tlsBaseRegister. -/
def tlsBaseRegister : Register := .tpidrEl0
/-- l4v: MachineTypes.AARCH64.timeoutMessage
(`[FaultIP, SP_EL0, SPSR_EL1] ++ [X0 .. X30]`). -/
def timeoutMessage : List Register := [.faultIP, .spEl0, .spsrEl1] ++ Register.x0ToX30
/-- l4v: MachineTypes.AARCH64.pstateUser (C `PSTATE_USER`). -/
def pstateUser : Word := 0x140
/-- l4v: MachineTypes.AARCH64.initContext. -/
def initContext : List (Register × Word) := [(.spsrEl1, pstateUser)]
/-- l4v: MachineTypes.AARCH64.faultRegister. -/
def faultRegister : Register := .faultIP
/-- l4v: MachineTypes.AARCH64.nextInstructionRegister. -/
def nextInstructionRegister : Register := .nextIP

/-- l4v: MachineTypes.AARCH64.vcpureg (Haskell `VCPUReg`, the VCPU-saved
registers). -/
inductive VCPUReg where
  | vcpuRegSCTLR
  | vcpuRegCPACR
  | vcpuRegTCR
  | vcpuRegTTBR0
  | vcpuRegTTBR1
  | vcpuRegMAIR
  | vcpuRegAMAIR
  | vcpuRegCIDR
  | vcpuRegAFSR0
  | vcpuRegAFSR1
  | vcpuRegESR
  | vcpuRegFAR
  | vcpuRegPAR
  | vcpuRegVBAR
  | vcpuRegTPIDR_EL1
  | vcpuRegVMPIDR_EL2
  | vcpuRegSP_EL1
  | vcpuRegELR_EL1
  | vcpuRegSPSR_EL1
  | vcpuRegCSSELR_EL1
  | vcpuRegVDISR_EL2
  | vcpuRegCNTV_CTL
  | vcpuRegCNTV_CVAL
  | vcpuRegCNTVOFF
  | vcpuRegCNTKCTL_EL1
deriving DecidableEq, Repr, Inhabited

open VCPUReg in
/-- Haskell derived `Enum` order of `VCPUReg` (`[minBound .. maxBound]`). -/
def VCPUReg.enum : List VCPUReg :=
  [vcpuRegSCTLR, vcpuRegCPACR, vcpuRegTCR, vcpuRegTTBR0, vcpuRegTTBR1, vcpuRegMAIR, vcpuRegAMAIR,
   vcpuRegCIDR, vcpuRegAFSR0, vcpuRegAFSR1, vcpuRegESR, vcpuRegFAR, vcpuRegPAR, vcpuRegVBAR,
   vcpuRegTPIDR_EL1, vcpuRegVMPIDR_EL2, vcpuRegSP_EL1, vcpuRegELR_EL1, vcpuRegSPSR_EL1,
   vcpuRegCSSELR_EL1, vcpuRegVDISR_EL2, vcpuRegCNTV_CTL, vcpuRegCNTV_CVAL, vcpuRegCNTVOFF,
   vcpuRegCNTKCTL_EL1]

/-- Haskell derived `fromEnum` on `VCPUReg`. -/
def VCPUReg.fromEnum (r : VCPUReg) : Nat := VCPUReg.enum.idxOf r

/-- l4v: MachineTypes.AARCH64.vcpuRegSaveRangeStart. -/
def vcpuRegSaveRangeStart : VCPUReg := .vcpuRegTTBR0
/-- l4v: MachineTypes.AARCH64.vcpuRegSaveRangeEnd. -/
def vcpuRegSaveRangeEnd : VCPUReg := .vcpuRegVDISR_EL2
/-- l4v: MachineTypes.AARCH64.vcpuRegNum (`fromEnum (maxBound :: VCPUReg)`; Haskell
`Int`, here `Nat`). -/
def vcpuRegNum : Nat := VCPUReg.fromEnum .vcpuRegCNTKCTL_EL1

/-- l4v: MachineTypes.AARCH64.vcpuRegSavedWhenDisabled. -/
def vcpuRegSavedWhenDisabled : VCPUReg → Bool
  | .vcpuRegSCTLR => true
  | .vcpuRegCPACR => true
  | .vcpuRegTCR => true
  | .vcpuRegCNTV_CTL => true
  | .vcpuRegCNTV_CVAL => true
  | .vcpuRegCNTVOFF => true
  | .vcpuRegCNTKCTL_EL1 => true
  | _ => false

-- Haskell `FPUState`, `UserContext`, `newContext`, `newFPUState`, `getRegister`,
-- `setRegister`, `getFPUState`, `setFPUState` are excluded by MachineTypes'
-- `#INCLUDE_HASKELL ... NOT ...`; their Isabelle versions follow (fpu_state
-- below, the rest in MachineOps and Machine_A).

/-- l4v: MachineTypes.AARCH64.vppievent_irq (Haskell `VPPIEventIRQ`,
SEL4/Object/Structures/AARCH64.hs). -/
inductive VPPIEventIRQ where
  | vppiEventIRQ_VTimer
deriving DecidableEq, Repr, Inhabited

/-! ### Machine state -/

/-- Carrier of `MachineStateRest`: some nonempty type (Isabelle `typedecl`
types are nonempty). -/
opaque MachineStateRestType : {α : Type // Nonempty α} := ⟨PUnit, ⟨⟨⟩⟩⟩

/-- l4v: MachineTypes.AARCH64.machine_state_rest (`typedecl`): the
underspecified rest of the machine state. -/
def MachineStateRest : Type := MachineStateRestType.1

instance : Nonempty MachineStateRest := MachineStateRestType.2

/-- l4v: MachineTypes.AARCH64.virq. -/
abbrev Virq := Word

/-- l4v: MachineTypes.AARCH64.fpu_regs (the numeral type `64`). -/
abbrev fpuRegsLen : Nat := 64

/-- l4v: MachineTypes.AARCH64.fpu_state (`FPUState fpuRegs fpuSr fpuCr`; the
Haskell names are kept by l4v). -/
structure FpuState where
  fpuRegs : Fin fpuRegsLen → Word64
  fpuSr : Word32
  fpuCr : Word32

instance : Inhabited FpuState := ⟨⟨fun _ => 0, 0, 0⟩⟩

/-- l4v: MachineTypes.AARCH64.gic_vcpu_interface. -/
structure GicVcpuInterface where
  vgicHcr : Word32
  vgicVmcr : Word32
  vgicApr : Word32
  vgicLr : Nat → Virq

instance : Inhabited GicVcpuInterface := ⟨⟨0, 0, 0, fun _ => 0⟩⟩

/-- l4v: MachineTypes.AARCH64.vcpu_state. -/
structure VcpuState where
  vcpuVgic : GicVcpuInterface
  vcpuRegs : VCPUReg → Word

instance : Inhabited VcpuState := ⟨⟨default, fun _ => 0⟩⟩

/-- l4v: MachineTypes.AARCH64.machine_state. -/
structure MachineState where
  irqMasks : Irq → Bool
  irqState : Nat
  /-- position in the time oracle -/
  timeState : Nat
  /-- value read from the timer device -/
  lastMachineTime : Word64
  underlyingMemory : Word → Word8
  deviceState : Word → Option Word8
  vcpuState : VcpuState
  fpuState : FpuState
  fpuEnabled : Bool
  machineStateRest : MachineStateRest

instance : Nonempty MachineState :=
  ⟨⟨fun _ => false, 0, 0, 0, fun _ => 0, fun _ => none, default, default, false, undefined⟩⟩

/-- l4v: MachineTypes.AARCH64.irq_oracle with its `axiomatization`
(`irq_oracle_max_irq`), bundled. -/
structure IrqOracle where
  oracle : Nat → Irq
  irq_oracle_max_irq : ∀ n, oracle n ≤ maxIRQ

instance : Inhabited IrqOracle := ⟨⟨fun _ => 0, by intro n; simp [BitVec.le_def]⟩⟩

/-- Stands for MachineTypes' `axiomatization irq_oracle`. -/
opaque irqOracleAx : IrqOracle

/-- l4v: MachineTypes.AARCH64.irq_oracle. -/
def irqOracle : Nat → Irq := irqOracleAx.oracle

/-- l4v: MachineTypes.AARCH64.irq_oracle_max_irq (axiom). -/
theorem irq_oracle_max_irq : ∀ n, irqOracle n ≤ maxIRQ := irqOracleAx.irq_oracle_max_irq

/-- l4v: MachineTypes.AARCH64.time_oracle (an unconstrained `axiomatization`):
how much time passed since the last query. -/
opaque timeOracle : Nat → Nat

/-- l4v: MachineTypes.AARCH64.machine_monad. -/
abbrev MachineMonad (α : Type) := NonDet MachineState α

/-! ### Hardware types (Haskell SEL4/Machine/Hardware/AARCH64.hs)

`vmFaultTypeFSR` is in MachineTypes' `ONLY` list but not defined in the
Haskell at this commit; nothing to port. -/

/-- l4v: MachineTypes.AARCH64.pt_type (Haskell `PT_Type`). -/
inductive PtType where
  | vsRootPtT
  | normalPtT
deriving DecidableEq, Repr, Inhabited

/-- l4v: MachineTypes.AARCH64.vmfault_type (Haskell `VMFaultType`). -/
inductive VMFaultType where
  | armDataAbort
  | armPrefetchAbort
deriving DecidableEq, Repr, Inhabited

/-- l4v: MachineTypes.AARCH64.hyp_fault_type (Haskell `HypFaultType`; the
argument is the HSR). -/
inductive HypFaultType where
  | armVCPUFault (hsr : Word32)
deriving DecidableEq, Repr, Inhabited

/-- l4v: MachineTypes.AARCH64.vmpage_size (Haskell `VMPageSize`; 4K, 2M and 1G
pages). -/
inductive VMPageSize where
  | armSmallPage
  | armLargePage
  | armHugePage
deriving DecidableEq, Repr, Inhabited

/-- l4v: MachineTypes.AARCH64.pageBits. -/
def pageBits : Nat := 12

/-- l4v: MachineTypes.AARCH64.ptTranslationBits: 9 bits per table, 10 for a
top-level table when `config_ARM_PA_SIZE_BITS_40`. -/
def ptTranslationBits (ptT : PtType) : Nat :=
  if ptT = .vsRootPtT ∧ config_ARM_PA_SIZE_BITS_40 = true then 10 else 9

/-- l4v: MachineTypes.AARCH64.pageBitsForSize. -/
def pageBitsForSize : VMPageSize → Nat
  | .armSmallPage => pageBits
  | .armLargePage => pageBits + ptTranslationBits .normalPtT
  | .armHugePage => pageBits + ptTranslationBits .normalPtT + ptTranslationBits .normalPtT

/-- l4v: MachineTypes.AARCH64.hcrCommon (C `HCR_COMMON`: VM, AMO, IMO, FMO,
TSC, TIDCP, TACR, SWIO, RW, TLOR, TERR, TID5). -/
def hcrCommon : Word :=
  ((1 : Word) <<< 0) ||| ((1 : Word) <<< 5) ||| ((1 : Word) <<< 4) ||| ((1 : Word) <<< 3) |||
  ((1 : Word) <<< 19) ||| ((1 : Word) <<< 20) ||| ((1 : Word) <<< 21) ||| ((1 : Word) <<< 1) |||
  ((1 : Word) <<< 31) ||| ((1 : Word) <<< 35) ||| ((1 : Word) <<< 36) ||| ((1 : Word) <<< 58)

/-- l4v: MachineTypes.AARCH64.hcrTWE. -/
def hcrTWE : Word := (1 : Word) <<< 14
/-- l4v: MachineTypes.AARCH64.hcrTWI. -/
def hcrTWI : Word := (1 : Word) <<< 13

/-- l4v: MachineTypes.AARCH64.hcrVCPU (C `HCR_VCPU`). -/
def hcrVCPU : Word :=
  if config_DISABLE_WFI_WFE_TRAPS then hcrCommon else hcrCommon ||| hcrTWE ||| hcrTWI

/-- l4v: MachineTypes.AARCH64.hcrNative (C `HCR_NATIVE`: `HCR_COMMON` with DC,
TTLB, TVM, TRVM, TGE). -/
def hcrNative : Word :=
  hcrCommon ||| ((1 : Word) <<< 12) ||| ((1 : Word) <<< 25) ||| ((1 : Word) <<< 26) |||
  ((1 : Word) <<< 30) ||| ((1 : Word) <<< 27)

/-- l4v: MachineTypes.AARCH64.sctlrEL1VM (C `SCTLR_EL1_VM`). -/
def sctlrEL1VM : Word := 0x34d58820
/-- l4v: MachineTypes.AARCH64.sctlrDefault (C `SCTLR_DEFAULT`). -/
def sctlrDefault : Word := 0x34d59824
/-- l4v: MachineTypes.AARCH64.tcrEL1Native (C `TCR_EL1_NATIVE`). -/
def tcrEL1Native : Word := 0
/-- l4v: MachineTypes.AARCH64.vgicHCREN (C `VGIC_HCR_EN`). -/
def vgicHCREN : Word32 := 0x1

/-- l4v: MachineTypes.AARCH64.vgicHCRTALL0 (C `VGIC_HCR_TALL0`: trap VCPU access
to group 0 registers on GICv3, nothing on GICv2). -/
def vgicHCRTALL0 : Word32 := if config_ARM_GIC_V3 then (1 : Word32) <<< 11 else 0

/-- l4v: MachineTypes.AARCH64.gicVCPUMaxNumLR (Haskell `Int`). -/
def gicVCPUMaxNumLR : Nat := 64

/-- l4v: MachineTypes.AARCH64.vcpuBits. -/
def vcpuBits : Nat := 12

/-- l4v: MachineTypes.AARCH64.init_irq_masks: after kernel initialisation all
IRQs are masked. -/
def initIrqMasks : Irq → Bool := fun _ => true

/-- l4v: MachineTypes.AARCH64.init_underlying_memory. -/
def initUnderlyingMemory : Word → Word8 := fun _ => 0

/-- l4v: MachineTypes.AARCH64.default_gic_vcpu_interface. Named with the
`MachineTypes` prefix: Arch_Structs_A defines another `default_gic_vcpu_interface`
(`defaultGicVcpuInterface`, AARCH64/Structs), the one the abstract spec uses. -/
def MachineTypes.defaultGicVcpuInterface : GicVcpuInterface :=
  { vgicHcr := vgicHCREN, vgicVmcr := 0, vgicApr := 0, vgicLr := fun _ => 0 }

/-- l4v: MachineTypes.AARCH64.default_vcpu_state. -/
def defaultVcpuState : VcpuState :=
  { vcpuVgic := MachineTypes.defaultGicVcpuInterface,
    vcpuRegs := Function.update (fun _ => 0) .vcpuRegSCTLR sctlrEL1VM }

/-- l4v: MachineTypes.AARCH64.init_machine_state. -/
def initMachineState : MachineState :=
  { irqMasks := initIrqMasks,
    irqState := 0,
    timeState := 0,
    lastMachineTime := 0,
    underlyingMemory := initUnderlyingMemory,
    deviceState := fun _ => none,
    vcpuState := defaultVcpuState,
    fpuState := ⟨fun _ => 0, 0, 0⟩,
    fpuEnabled := false,
    machineStateRest := undefined }

/-! ## MachineMonad (spec/machine/MachineMonad) -/

/-- l4v: MachineMonad.machine_rest_monad. -/
abbrev MachineRestMonad (α : Type) := NonDet MachineStateRest α

/-- l4v: MachineMonad.machine_rest_lift. -/
def machineRestLift {α : Type} (f : MachineRestMonad α) : MachineMonad α := do
  let mr ← NonDet.gets MachineState.machineStateRest
  let (r, mr') ← NonDet.selectF (f mr)
  NonDet.modify fun s => { s with machineStateRest := mr' }
  return r

/-- l4v: MachineMonad.ignore_failure. -/
def ignoreFailure {σ : Type} (f : NonDet σ Unit) : NonDet σ Unit := fun s =>
  if (f s).1 = ∅ then ({((), s)}, False) else ((f s).1, False)

/-- l4v: MachineMonad.machine_op_lift. -/
def machineOpLift (f : MachineRestMonad Unit) : MachineMonad Unit :=
  machineRestLift (ignoreFailure f)

/-! ## MachineOps (spec/machine/AARCH64/MachineOps) -/

/-! ### Memory -/

/-- l4v: MachineOps.AARCH64.loadWord. -/
def loadWord (p : Word) : MachineMonad Word := do
  let m ← NonDet.gets MachineState.underlyingMemory
  NonDet.assert (p &&& mask 3 = 0)
  return wordRcat ((intUpto 0 7).map fun i => m (p + (7 - BitVec.ofInt 64 i)))

/-- l4v: MachineOps.AARCH64.storeWord. -/
def storeWord (p : Word) (w : Word) : MachineMonad Unit := do
  NonDet.assert (p &&& mask 3 = 0)
  NonDet.modify fun s =>
    let mem := (intUpto 0 7).foldl
      (fun m i => Function.update m (p + BitVec.ofInt 64 i)
        ((wordRsplit w : List Word8).getD (7 - i.toNat) 0))
      s.underlyingMemory
    { s with underlyingMemory := mem }

/-- l4v: MachineOps.AARCH64.memory_regions (`consts'`). -/
opaque memoryRegions : List (Paddr × Paddr)

/-- l4v: MachineOps.AARCH64.getMemoryRegions. -/
def getMemoryRegions : MachineMonad (List (Paddr × Paddr)) := return memoryRegions

/-- l4v: MachineOps.AARCH64.storeWordVM (simulator only). -/
def storeWordVM (_w _p : Word) : MachineMonad Unit := return ()

/-! ### Timer -/

/-- l4v: MachineOps.AARCH64.configureTimer_impl (`consts'`). -/
opaque configureTimerImpl : MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.configureTimer_val (`consts'`). -/
opaque configureTimerVal : MachineState → Irq

/-- l4v: MachineOps.AARCH64.configureTimer. -/
def configureTimer : MachineMonad Irq := do
  machineOpLift configureTimerImpl
  NonDet.gets configureTimerVal

/-- l4v: MachineOps.AARCH64.getCurrentTime: time increases monotonically and the
64-bit time does not overflow during the lifetime of the system. -/
def getCurrentTime : MachineMonad Word64 := do
  NonDet.modify fun s => { s with timeState := s.timeState + 1 }
  let passed ← NonDet.gets (timeOracle ∘ MachineState.timeState)
  let last' ← NonDet.gets MachineState.lastMachineTime
  let last ← pure (unat last')
  let current ← pure (min (unat (-(getCurrentTimeBuffer + 1))) (last + passed))
  NonDet.modify fun s => { s with lastMachineTime := BitVec.ofNat 64 current }
  return (BitVec.ofNat 64 current)

/-- l4v: MachineOps.AARCH64.setDeadline_impl (`consts'`). -/
opaque setDeadlineImpl : Word64 → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.setDeadline. -/
def setDeadline (d : Word64) : MachineMonad Unit := machineOpLift (setDeadlineImpl d)

/-- l4v: MachineOps.AARCH64.initTimer_impl (`consts'`). -/
opaque initTimerImpl : MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.initTimer. -/
def initTimer : MachineMonad Unit := machineOpLift initTimerImpl

/-- l4v: MachineOps.AARCH64.resetTimer_impl (`consts'`). -/
opaque resetTimerImpl : MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.resetTimer. -/
def resetTimer : MachineMonad Unit := machineOpLift resetTimerImpl

/-! ### Debug -/

/-- l4v: MachineOps.AARCH64.debugPrint. -/
def debugPrint (_message : List Unit) : MachineMonad Unit := return ()

/-! ### Interrupt controller -/

/-- l4v: MachineOps.AARCH64.IRQ (Haskell IRQ wrapper, `id`). -/
def IRQ (x : Irq) : Irq := x

/-- l4v: MachineOps.AARCH64.theIRQ (Haskell IRQ wrapper, `id`). -/
def theIRQ (x : Irq) : Irq := x

/-- l4v: MachineOps.AARCH64.setIRQTrigger_impl (`consts'`). -/
opaque setIRQTriggerImpl : Irq → Bool → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.setIRQTrigger. -/
def setIRQTrigger (irq : Irq) (trigger : Bool) : MachineMonad Unit :=
  machineOpLift (setIRQTriggerImpl irq trigger)

/-- l4v: MachineOps.AARCH64.non_kernel_IRQs: interrupts that cannot occur while
the kernel runs (at preemption points), only from user mode. -/
def nonKernelIRQs : Set Irq := {irqVGICMaintenance, irqVTimerEvent}

/-- l4v: MachineOps.AARCH64.getActiveIRQ. -/
def getActiveIRQ (in_kernel : Bool) : MachineMonad (Option Irq) := do
  let is_masked ← NonDet.gets MachineState.irqMasks
  NonDet.modify fun s => { s with irqState := s.irqState + 1 }
  let active_irq ← NonDet.gets (irqOracle ∘ MachineState.irqState)
  if is_masked active_irq ∨ (in_kernel ∧ active_irq ∈ nonKernelIRQs)
  then return none
  else return (some active_irq)

/-- l4v: MachineOps.AARCH64.maskInterrupt. -/
def maskInterrupt (m : Bool) (irq : Irq) : MachineMonad Unit :=
  NonDet.modify fun s => { s with irqMasks := Function.update s.irqMasks irq m }

/-- l4v: MachineOps.AARCH64.ackInterrupt. -/
def ackInterrupt (_irq : Irq) : MachineMonad Unit := return ()

/-- l4v: MachineOps.AARCH64.deadlineIRQ (`consts'`). -/
opaque deadlineIRQ : Irq

/-- l4v: MachineOps.AARCH64.ackDeadlineIRQ. -/
def ackDeadlineIRQ : MachineMonad Unit := ackInterrupt deadlineIRQ

/-- l4v: MachineOps.AARCH64.setInterruptMode. -/
def setInterruptMode (_irq : Irq) (_levelTrigger _polarityLow : Bool) : MachineMonad Unit :=
  return ()

/-- l4v: MachineOps.AARCH64.sendSGI_impl (`consts'`). -/
opaque sendSGIImpl : Word → Word → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.sendSGI. -/
def sendSGI (sgi_irq target : Word) : MachineMonad Unit :=
  machineOpLift (sendSGIImpl sgi_irq target)

/-- l4v: MachineOps.AARCH64.deactivateInterrupt: only on GICv3; modelled as
unmasking for the interrupt oracle. -/
def deactivateInterrupt (irq : Irq) : MachineMonad Unit := do
  NonDet.assert (config_ARM_GIC_V3 = true)
  maskInterrupt false irq

/-! ### User monad and registers -/

/-- l4v: MachineOps.AARCH64.user_regs. -/
abbrev UserRegs := Register → Word

/-- l4v: MachineOps.AARCH64.user_context (`UserContext user_fpu_state user_regs`). -/
structure UserContext where
  userFpuState : FpuState
  userRegs : UserRegs

instance : Inhabited UserContext := ⟨⟨default, fun _ => 0⟩⟩

/-- l4v: MachineOps.AARCH64.user_monad. -/
abbrev UserMonad (α : Type) := NonDet UserContext α

/-- l4v: MachineOps.AARCH64.getRegister. -/
def getRegister (r : Register) : UserMonad Word := NonDet.gets fun s => s.userRegs r

/-- l4v: MachineOps.AARCH64.modify_registers. -/
def modifyRegisters (f : UserRegs → UserRegs) (uc : UserContext) : UserContext :=
  ⟨uc.userFpuState, f uc.userRegs⟩

/-- l4v: MachineOps.AARCH64.setRegister. -/
def setRegister (r : Register) (v : Word) : UserMonad Unit :=
  NonDet.modify fun s => ⟨s.userFpuState, Function.update s.userRegs r v⟩

/-- l4v: MachineOps.AARCH64.getRestartPC. -/
def getRestartPC : UserMonad Word := getRegister .faultIP

/-- l4v: MachineOps.AARCH64.setNextPC. -/
def setNextPC : Word → UserMonad Unit := setRegister .nextIP

/-! ### FPU -/

/-- l4v: MachineOps.AARCH64.getFPUState. -/
def getFPUState : UserMonad FpuState := NonDet.gets UserContext.userFpuState

/-- l4v: MachineOps.AARCH64.setFPUState. -/
def setFPUState (fc : FpuState) : UserMonad Unit := NonDet.modify fun s => ⟨fc, s.userRegs⟩

/-- l4v: MachineOps.AARCH64.enableFpuEL01_impl (`consts'`). -/
opaque enableFpuEL01Impl : MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.enableFpuEL01_val (`consts'`). -/
opaque enableFpuEL01Val : Word → Word

/-- l4v: MachineOps.AARCH64.enableFpuEL01: writes CPACR_EL1 (normally the VM's)
to enable the FPU for EL0 and EL1. -/
def enableFpuEL01 : MachineMonad Unit := do
  NonDet.modify fun s =>
    { s with vcpuState := { s.vcpuState with
        vcpuRegs := Function.update s.vcpuState.vcpuRegs .vcpuRegCPACR
          (enableFpuEL01Val (s.vcpuState.vcpuRegs .vcpuRegCPACR)) } }
  machineOpLift enableFpuEL01Impl

/-- l4v: MachineOps.AARCH64.readFpuState. -/
def readFpuState : MachineMonad FpuState := do
  NonDet.stateAssert fun s => s.fpuEnabled = true
  NonDet.gets MachineState.fpuState

/-- l4v: MachineOps.AARCH64.writeFpuState_impl (`consts'`). -/
opaque writeFpuStateImpl : FpuState → MachineRestMonad Unit

/-- l4v: MachineOps.AARCH64.writeFpuState. -/
def writeFpuState (fpu : FpuState) : MachineMonad Unit := do
  NonDet.stateAssert fun s => s.fpuEnabled = true
  NonDet.modify fun s => { s with fpuState := fpu }
  machineOpLift (writeFpuStateImpl fpu)

/-- l4v: MachineOps.AARCH64.enableFpu_impl (`consts'`). -/
opaque enableFpuImpl : MachineRestMonad Unit

/-- l4v: MachineOps.AARCH64.enableFpu. -/
def enableFpu : MachineMonad Unit := do
  machineOpLift enableFpuImpl
  NonDet.modify fun s => { s with fpuEnabled := true }

/-- l4v: MachineOps.AARCH64.disableFpu_impl (`consts'`). -/
opaque disableFpuImpl : MachineRestMonad Unit

/-- l4v: MachineOps.AARCH64.disableFpu. -/
def disableFpu : MachineMonad Unit := do
  machineOpLift disableFpuImpl
  NonDet.modify fun s => { s with fpuEnabled := false }

/-- l4v: MachineOps.AARCH64.isFpuEnable. -/
def isFpuEnable : MachineMonad Bool := NonDet.gets MachineState.fpuEnabled

/-! ### Fault registers -/

/-- l4v: MachineOps.AARCH64.FAR_val (`consts'`). -/
opaque FARVal : MachineState → Word
/-- l4v: MachineOps.AARCH64.getFAR. -/
def getFAR : MachineMonad Word := NonDet.gets FARVal

/-- l4v: MachineOps.AARCH64.DFSR_val (`consts'`). -/
opaque DFSRVal : MachineState → Word
/-- l4v: MachineOps.AARCH64.getDFSR. -/
def getDFSR : MachineMonad Word := NonDet.gets DFSRVal

/-- l4v: MachineOps.AARCH64.IFSR_val (`consts'`). -/
opaque IFSRVal : MachineState → Word
/-- l4v: MachineOps.AARCH64.getIFSR. -/
def getIFSR : MachineMonad Word := NonDet.gets IFSRVal

/-! ### Control registers -/

/-- l4v: MachineOps.AARCH64.HSR_val (`consts'`). -/
opaque HSRVal : MachineState → Word
/-- l4v: MachineOps.AARCH64.getHSR. -/
def getHSR : MachineMonad Word := NonDet.gets HSRVal

/-- l4v: MachineOps.AARCH64.ESR_val (`consts'`). -/
opaque ESRVal : MachineState → Word
/-- l4v: MachineOps.AARCH64.getESR. -/
def getESR : MachineMonad Word := NonDet.gets ESRVal

/-- l4v: MachineOps.AARCH64.SCTLR_val (`consts'`). -/
opaque SCTLRVal : MachineState → Word
/-- l4v: MachineOps.AARCH64.getSCTLR. -/
def getSCTLR : MachineMonad Word := NonDet.gets SCTLRVal

/-- l4v: MachineOps.AARCH64.setHCR_impl (`consts'`). -/
opaque setHCRImpl : Word → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.setHCR. -/
def setHCR (w : Word) : MachineMonad Unit := machineOpLift (setHCRImpl w)

/-- l4v: MachineOps.AARCH64.setSCTLR_impl (`consts'`). -/
opaque setSCTLRImpl : Word → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.setSCTLR_val (`consts'`). -/
opaque setSCTLRVal : Word → Word
/-- l4v: MachineOps.AARCH64.setSCTLR. -/
def setSCTLR (w : Word) : MachineMonad Unit := do
  NonDet.modify fun s =>
    { s with vcpuState := { s.vcpuState with
        vcpuRegs := Function.update s.vcpuState.vcpuRegs .vcpuRegSCTLR (setSCTLRVal w) } }
  machineOpLift (setSCTLRImpl w)

/-- l4v: MachineOps.AARCH64.writeTCR_impl (`consts'`). -/
opaque writeTCRImpl : Word → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.writeTCR_val (`consts'`). -/
opaque writeTCRVal : Word → Word
/-- l4v: MachineOps.AARCH64.writeTCR. -/
def writeTCR (w : Word) : MachineMonad Unit := do
  NonDet.modify fun s =>
    { s with vcpuState := { s.vcpuState with
        vcpuRegs := Function.update s.vcpuState.vcpuRegs .vcpuRegTCR (writeTCRVal w) } }
  machineOpLift (writeTCRImpl w)

/-- l4v: MachineOps.AARCH64.addressTranslateS1_impl (`consts'`). -/
opaque addressTranslateS1Impl : Word → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.addressTranslateS1_val (`consts'`). -/
opaque addressTranslateS1Val : Word → MachineState → Word
/-- l4v: MachineOps.AARCH64.addressTranslateS1. -/
def addressTranslateS1 (w : Word) : MachineMonad Word := do
  machineOpLift (addressTranslateS1Impl w)
  NonDet.gets (addressTranslateS1Val w)

/-! ### GIC VCPU interface -/

/-- l4v: MachineOps.AARCH64.get_gic_vcpu_ctrl_hcr. -/
def getGicVcpuCtrlHcr : MachineMonad Word32 :=
  NonDet.gets fun ms => ms.vcpuState.vcpuVgic.vgicHcr

/-- l4v: MachineOps.AARCH64.set_gic_vcpu_ctrl_hcr_impl (`consts'`). -/
opaque setGicVcpuCtrlHcrImpl : Word32 → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.set_gic_vcpu_ctrl_hcr. -/
def setGicVcpuCtrlHcr (w : Word32) : MachineMonad Unit := do
  NonDet.modify fun s =>
    { s with vcpuState := { s.vcpuState with
        vcpuVgic := { s.vcpuState.vcpuVgic with vgicHcr := w } } }
  machineOpLift (setGicVcpuCtrlHcrImpl w)

/-- l4v: MachineOps.AARCH64.get_gic_vcpu_ctrl_vmcr. -/
def getGicVcpuCtrlVmcr : MachineMonad Word32 :=
  NonDet.gets fun ms => ms.vcpuState.vcpuVgic.vgicVmcr

/-- l4v: MachineOps.AARCH64.set_gic_vcpu_ctrl_vmcr_impl (`consts'`). -/
opaque setGicVcpuCtrlVmcrImpl : Word32 → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.set_gic_vcpu_ctrl_vmcr. -/
def setGicVcpuCtrlVmcr (w : Word32) : MachineMonad Unit := do
  NonDet.modify fun s =>
    { s with vcpuState := { s.vcpuState with
        vcpuVgic := { s.vcpuState.vcpuVgic with vgicVmcr := w } } }
  machineOpLift (setGicVcpuCtrlVmcrImpl w)

/-- l4v: MachineOps.AARCH64.get_gic_vcpu_ctrl_apr. -/
def getGicVcpuCtrlApr : MachineMonad Word32 :=
  NonDet.gets fun ms => ms.vcpuState.vcpuVgic.vgicApr

/-- l4v: MachineOps.AARCH64.set_gic_vcpu_ctrl_apr_impl (`consts'`). -/
opaque setGicVcpuCtrlAprImpl : Word32 → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.set_gic_vcpu_ctrl_apr. -/
def setGicVcpuCtrlApr (w : Word32) : MachineMonad Unit := do
  NonDet.modify fun s =>
    { s with vcpuState := { s.vcpuState with
        vcpuVgic := { s.vcpuState.vcpuVgic with vgicApr := w } } }
  machineOpLift (setGicVcpuCtrlAprImpl w)

/-- l4v: MachineOps.AARCH64.gic_vcpu_ctrl_vtr_val (`consts'`). -/
opaque gicVcpuCtrlVtrVal : MachineState → Word32
/-- l4v: MachineOps.AARCH64.get_gic_vcpu_ctrl_vtr. -/
def getGicVcpuCtrlVtr : MachineMonad Word32 := NonDet.gets gicVcpuCtrlVtrVal

/-- l4v: MachineOps.AARCH64.set_gic_vcpu_ctrl_vtr_impl (`consts'`). -/
opaque setGicVcpuCtrlVtrImpl : Word32 → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.set_gic_vcpu_ctrl_vtr. -/
def setGicVcpuCtrlVtr (w : Word32) : MachineMonad Unit := machineOpLift (setGicVcpuCtrlVtrImpl w)

/-- l4v: MachineOps.AARCH64.gic_vcpu_ctrl_misr_val (`consts'`). -/
opaque gicVcpuCtrlMisrVal : MachineState → Word32
/-- l4v: MachineOps.AARCH64.get_gic_vcpu_ctrl_misr. -/
def getGicVcpuCtrlMisr : MachineMonad Word32 := NonDet.gets gicVcpuCtrlMisrVal

/-- l4v: MachineOps.AARCH64.gic_vcpu_ctrl_eisr0_val (`consts'`). -/
opaque gicVcpuCtrlEisr0Val : MachineState → Word32
/-- l4v: MachineOps.AARCH64.get_gic_vcpu_ctrl_eisr0. -/
def getGicVcpuCtrlEisr0 : MachineMonad Word32 := NonDet.gets gicVcpuCtrlEisr0Val

/-- l4v: MachineOps.AARCH64.gic_vcpu_ctrl_eisr1_val (`consts'`). -/
opaque gicVcpuCtrlEisr1Val : MachineState → Word32
/-- l4v: MachineOps.AARCH64.get_gic_vcpu_ctrl_eisr1. -/
def getGicVcpuCtrlEisr1 : MachineMonad Word32 := NonDet.gets gicVcpuCtrlEisr1Val

/-- l4v: MachineOps.AARCH64.get_gic_vcpu_ctrl_lr_impl (`consts'`). -/
opaque getGicVcpuCtrlLrImpl : Word → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.get_gic_vcpu_ctrl_lr. -/
def getGicVcpuCtrlLr (n : Word) : MachineMonad Word := do
  machineOpLift (getGicVcpuCtrlLrImpl n)
  NonDet.gets fun ms => ms.vcpuState.vcpuVgic.vgicLr (unat n)

/-- l4v: MachineOps.AARCH64.set_gic_vcpu_ctrl_lr_impl (`consts'`). -/
opaque setGicVcpuCtrlLrImpl : Word → Word → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.set_gic_vcpu_ctrl_lr. -/
def setGicVcpuCtrlLr (n w : Word) : MachineMonad Unit := do
  NonDet.modify fun s =>
    { s with vcpuState := { s.vcpuState with
        vcpuVgic := { s.vcpuState.vcpuVgic with
          vgicLr := Function.update s.vcpuState.vcpuVgic.vgicLr (unat n) w } } }
  machineOpLift (setGicVcpuCtrlLrImpl n w)

/-! ### Virtual timer interface -/

/-- l4v: MachineOps.AARCH64.check_export_arch_timer_impl (`consts'`). -/
opaque checkExportArchTimerImpl : MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.check_export_arch_timer_val (`consts'`). -/
opaque checkExportArchTimerVal : Word
/-- l4v: MachineOps.AARCH64.check_export_arch_timer. -/
def checkExportArchTimer : MachineMonad Unit := do
  NonDet.modify fun s =>
    { s with vcpuState := { s.vcpuState with
        vcpuRegs := Function.update s.vcpuState.vcpuRegs .vcpuRegCNTKCTL_EL1
          checkExportArchTimerVal } }
  machineOpLift checkExportArchTimerImpl

/-! ### Hypervisor banked registers -/

/-- l4v: MachineOps.AARCH64.readVCPUHardwareReg. -/
def readVCPUHardwareReg (reg : VCPUReg) : MachineMonad Word :=
  NonDet.gets fun ms => ms.vcpuState.vcpuRegs reg

/-- l4v: MachineOps.AARCH64.writeVCPUHardwareReg_impl (`consts'`). -/
opaque writeVCPUHardwareRegImpl : VCPUReg → Word → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.writeVCPUHardwareReg. -/
def writeVCPUHardwareReg (reg : VCPUReg) (val : Word) : MachineMonad Unit := do
  NonDet.modify fun s =>
    { s with vcpuState := { s.vcpuState with
        vcpuRegs := Function.update s.vcpuState.vcpuRegs reg val } }
  machineOpLift (writeVCPUHardwareRegImpl reg val)

/-! ### Caches, barriers and flushing -/

/-- l4v: MachineOps.AARCH64.initL2Cache_impl (`consts'`). -/
opaque initL2CacheImpl : MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.initL2Cache. -/
def initL2Cache : MachineMonad Unit := machineOpLift initL2CacheImpl

/-- l4v: MachineOps.AARCH64.isb_impl (`consts'`). -/
opaque isbImpl : MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.isb. -/
def isb : MachineMonad Unit := machineOpLift isbImpl

/-- l4v: MachineOps.AARCH64.dsb_impl (`consts'`). -/
opaque dsbImpl : MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.dsb. -/
def dsb : MachineMonad Unit := machineOpLift dsbImpl

/-- l4v: MachineOps.AARCH64.invalidateTranslationASID_impl (`consts'`). -/
opaque invalidateTranslationASIDImpl : Word → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.invalidateTranslationASID. -/
def invalidateTranslationASID (asid : Word) : MachineMonad Unit :=
  machineOpLift (invalidateTranslationASIDImpl asid)

/-- l4v: MachineOps.AARCH64.invalidateTranslationSingle_impl (`consts'`). -/
opaque invalidateTranslationSingleImpl : Word → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.invalidateTranslationSingle. -/
def invalidateTranslationSingle (r : Word) : MachineMonad Unit :=
  machineOpLift (invalidateTranslationSingleImpl r)

/-- l4v: MachineOps.AARCH64.cleanByVA_PoU_impl (`consts'`). -/
opaque cleanByVA_PoUImpl : Word → Word → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.cleanByVA_PoU. -/
def cleanByVA_PoU (vaddr paddr : Word) : MachineMonad Unit :=
  machineOpLift (cleanByVA_PoUImpl vaddr paddr)

/-- l4v: MachineOps.AARCH64.cleanInvalidateCacheRange_RAM_impl (`consts'`). -/
opaque cleanInvalidateCacheRange_RAMImpl : Word → Word → Word → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.cleanInvalidateCacheRange_RAM. -/
def cleanInvalidateCacheRange_RAM (vstart vend pstart : Word) : MachineMonad Unit :=
  machineOpLift (cleanInvalidateCacheRange_RAMImpl vstart vend pstart)

/-- l4v: MachineOps.AARCH64.cleanCacheRange_RAM_impl (`consts'`). -/
opaque cleanCacheRange_RAMImpl : Word → Word → Word → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.cleanCacheRange_RAM. -/
def cleanCacheRange_RAM (vstart vend pstart : Word) : MachineMonad Unit :=
  machineOpLift (cleanCacheRange_RAMImpl vstart vend pstart)

/-- l4v: MachineOps.AARCH64.cleanCacheRange_PoU_impl (`consts'`). -/
opaque cleanCacheRange_PoUImpl : Word → Word → Word → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.cleanCacheRange_PoU. -/
def cleanCacheRange_PoU (vstart vend pstart : Word) : MachineMonad Unit :=
  machineOpLift (cleanCacheRange_PoUImpl vstart vend pstart)

/-- l4v: MachineOps.AARCH64.invalidateCacheRange_RAM_impl (`consts'`). -/
opaque invalidateCacheRange_RAMImpl : Word → Word → Word → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.invalidateCacheRange_RAM. -/
def invalidateCacheRange_RAM (vstart vend pstart : Word) : MachineMonad Unit :=
  machineOpLift (invalidateCacheRange_RAMImpl vstart vend pstart)

/-- l4v: MachineOps.AARCH64.invalidateCacheRange_I_impl (`consts'`). -/
opaque invalidateCacheRange_IImpl : Word → Word → Word → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.invalidateCacheRange_I. -/
def invalidateCacheRange_I (vstart vend pstart : Word) : MachineMonad Unit :=
  machineOpLift (invalidateCacheRange_IImpl vstart vend pstart)

/-- l4v: MachineOps.AARCH64.invalidate_I_PoU_impl (`consts'`). -/
opaque invalidate_I_PoUImpl : MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.invalidate_I_PoU. -/
def invalidate_I_PoU : MachineMonad Unit := machineOpLift invalidate_I_PoUImpl

/-- l4v: MachineOps.AARCH64.branchFlushRange_impl (`consts'`). -/
opaque branchFlushRangeImpl : Word → Word → Word → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.branchFlushRange. -/
def branchFlushRange (vstart vend pstart : Word) : MachineMonad Unit :=
  machineOpLift (branchFlushRangeImpl vstart vend pstart)

/-! ### Clearing memory -/

/-- l4v: MachineOps.AARCH64.clearMemory: clear memory to recycle it as user
memory (the cache is not flushed yet). -/
def clearMemory (ptr : Word) (bytelength : Nat) : MachineMonad Unit :=
  NonDet.mapMx (fun p => storeWord p 0)
    (uptoEnumStep ptr (ptr + BitVec.ofNat 64 wordSize) (ptr + BitVec.ofNat 64 bytelength - 1))

/-- l4v: MachineOps.AARCH64.clearMemoryVM (simulator stub). -/
def clearMemoryVM (_ptr : Word) (_bits : Nat) : MachineMonad Unit := return ()

/-- l4v: MachineOps.AARCH64.initMemory (`abbreviation`). -/
abbrev initMemory : Word → Nat → MachineMonad Unit := clearMemory

/-- l4v: MachineOps.AARCH64.freeMemory. -/
def freeMemory (ptr : Word) (bits : Nat) : MachineMonad Unit :=
  NonDet.mapMx (fun p => storeWord p 0)
    (uptoEnumStep ptr (ptr + BitVec.ofNat 64 wordSize) (ptr + 2 ^ bits - 1))

/-! ### Virtual memory -/

/-- l4v: MachineOps.AARCH64.setVSpaceRoot_impl (`consts'`). -/
opaque setVSpaceRootImpl : Paddr → Word → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.setVSpaceRoot. -/
def setVSpaceRoot (pt : Paddr) (asid : Word) : MachineMonad Unit :=
  machineOpLift (setVSpaceRootImpl pt asid)

/-! ### Secure monitor calls (SMC) -/

/-- l4v: MachineOps.AARCH64.numSMCRegs. -/
def numSMCRegs : Nat := 8

/-- l4v: MachineOps.AARCH64.eight_tuple. -/
abbrev EightTuple (α : Type) := α × α × α × α × α × α × α × α

/-- l4v: MachineOps.AARCH64.doSMC_mop_impl (`consts'`). -/
opaque doSMC_mopImpl : EightTuple Word → MachineRestMonad Unit
/-- l4v: MachineOps.AARCH64.doSMC_mop_val (`consts'`). -/
opaque doSMC_mopVal : EightTuple Word → MachineState → EightTuple Word
/-- l4v: MachineOps.AARCH64.doSMC_mop: the secure monitor is assumed to change
only `machine_state_rest`. -/
def doSMC_mop (args : EightTuple Word) : MachineMonad (EightTuple Word) := do
  machineOpLift (doSMC_mopImpl args)
  NonDet.gets (doSMC_mopVal args)

/-! ## Machine_A (spec/abstract/AARCH64/Machine_A) -/

/-- l4v: Machine_A.AARCH64_A.obj_ref. -/
abbrev ObjRef := Word
/-- l4v: Machine_A.AARCH64_A.vspace_ref. -/
abbrev VSpaceRef := Word
/-- l4v: Machine_A.AARCH64_A.data. -/
abbrev Data := Word
/-- l4v: Machine_A.AARCH64_A.cap_ref. -/
abbrev CapRef := List Bool
/-- l4v: Machine_A.AARCH64_A.length_type. -/
abbrev LengthType := Word

/-- l4v: Machine_A.AARCH64_A.asid_low_len. -/
abbrev asidLowLen : Nat := 9
/-- l4v: Machine_A.AARCH64_A.asid_low_index. -/
abbrev AsidLowIndex := BitVec asidLowLen
/-- l4v: Machine_A.AARCH64_A.asid_high_len. -/
abbrev asidHighLen : Nat := 7
/-- l4v: Machine_A.AARCH64_A.asid_high_index. -/
abbrev AsidHighIndex := BitVec asidHighLen
/-- l4v: Machine_A.AARCH64_A.asid_len. -/
abbrev asidLen : Nat := 16
/-- l4v: Machine_A.AARCH64_A.asid_rep_len (`asid_len`). -/
abbrev asidRepLen : Nat := asidLen
/-- l4v: Machine_A.AARCH64_A.asid. -/
abbrev Asid := BitVec asidRepLen

/-- l4v: Machine_A.AARCH64_A.vmid_len. -/
abbrev vmidLen : Nat := 8
/-- l4v: Machine_A.AARCH64_A.vmid. -/
abbrev Vmid := BitVec vmidLen

/-- l4v: Machine_A.AARCH64_A.vmid_reserved. -/
def vmidReserved : Vmid := 0
/-- l4v: Machine_A.AARCH64_A.vmid_min. -/
def vmidMin : Vmid := 1

/-- l4v: Machine_A.AARCH64_A.oref_to_data. -/
def orefToData (x : ObjRef) : Data := x
/-- l4v: Machine_A.AARCH64_A.data_to_oref. -/
def dataToOref (x : Data) : ObjRef := x
/-- l4v: Machine_A.AARCH64_A.vref_to_data. -/
def vrefToData (x : VSpaceRef) : Data := x
/-- l4v: Machine_A.AARCH64_A.data_to_vref. -/
def dataToVref (x : Data) : VSpaceRef := x
/-- l4v: Machine_A.AARCH64_A.nat_to_len. -/
def natToLen (n : Nat) : LengthType := BitVec.ofNat 64 n
/-- l4v: Machine_A.AARCH64_A.data_to_nat. -/
def dataToNat (x : Data) : Nat := unat x
/-- l4v: Machine_A.AARCH64_A.data_to_16. -/
def dataTo16 (x : Data) : BitVec 16 := ucast 16 x
/-- l4v: Machine_A.AARCH64_A.data_to_cptr. -/
def dataToCptr (x : Data) : CapRef := toBl x
/-- l4v: Machine_A.AARCH64_A.combine_ntfn_badges. -/
def combineNtfnBadges (a b : Data) : Data := a ||| b
/-- l4v: Machine_A.AARCH64_A.combine_ntfn_msgs. -/
def combineNtfnMsgs (a b : Data) : Data := a ||| b

/-- l4v: Machine_A.AARCH64_A.slot_bits. -/
def slotBits : Nat := 5
/-- l4v: Machine_A.AARCH64_A.msg_label_bits. -/
def msgLabelBits : Nat := 52

/-- l4v: Machine_A.AARCH64_A.new_context. -/
def newContext : UserContext :=
  ⟨⟨fun _ => 0, 0, 0⟩, Function.update (fun _ => 0) .spsrEl1 pstateUser⟩

/-- l4v: Machine_A.AARCH64_A.pptr_base: the lowest virtual address in the
kernel window. -/
def pptr_base : Word := pptrBase
/-- l4v: Machine_A.AARCH64_A.user_vtop: the virtual address space available to
users. -/
def userVtop : Word := fl4UserVtop -- FL4 hook (generation 7): FL4's EL1 `USER_TOP` (2^47 - 1), not l4v's `pptrUserTop` (Ext/UserTop)
/-- l4v: Machine_A.AARCH64_A.kdev_base: the start of the kernel device mapping
region in the highest 1GiB. -/
def kdev_base : Word := kdevBase
/-- l4v: Machine_A.AARCH64_A.kernel_elf_base: where the kernel code is mapped. -/
def kernel_elf_base : VSpaceRef := kernelELFBase
/-- l4v: Machine_A.AARCH64_A.idle_thread_ptr (an arbitrary aligned address). -/
def idleThreadPtr : VSpaceRef := pptr_base + 0x1000
/-- l4v: Machine_A.AARCH64_A.idle_sc_ptr (an arbitrary aligned address). -/
def idleScPtr : VSpaceRef := pptr_base + 0x3000

/-- l4v: Machine_A.AARCH64_A.nat_to_cref. -/
def natToCref (len n : Nat) : CapRef := (toBl (BitVec.ofNat 64 n)).drop (wordBits - len)

/-- l4v: Machine_A.AARCH64_A.msg_info_register. -/
def msg_info_register : Register := msgInfoRegister
/-- l4v: Machine_A.AARCH64_A.msg_registers. -/
def msg_registers : List Register := msgRegisters
/-- l4v: Machine_A.AARCH64_A.cap_register. -/
def cap_register : Register := capRegister
/-- l4v: Machine_A.AARCH64_A.badge_register. -/
def badge_register : Register := badgeRegister
/-- l4v: Machine_A.AARCH64_A.frame_registers. -/
def frame_registers : List Register := frameRegisters
/-- l4v: Machine_A.AARCH64_A.gp_registers. -/
def gp_registers : List Register := gpRegisters
/-- l4v: Machine_A.AARCH64_A.exception_message. -/
def exception_message : List Register := exceptionMessage
/-- l4v: Machine_A.AARCH64_A.syscall_message. -/
def syscall_message : List Register := syscallMessage

/-- l4v: Machine_A.AARCH64_A.arch_fault. -/
inductive ArchFault where
  | vmFault (vmFaultAddress : VSpaceRef) (vmFaultArchData : List Word)
  | vcpuFault (vcpuHsr : Data)
  | vppiEvent (vppiIrq : Irq)
  | vgicMaintenance (vgicMaintenanceData : Option Data)
deriving DecidableEq, Repr, Inhabited

/-! ## MiscMachine_A (spec/abstract/MiscMachine_A) -/

/-- l4v: MiscMachine_A.asid_high_bits. -/
def asidHighBits : Nat := asidHighLen
/-- l4v: MiscMachine_A.asid_low_bits. -/
def asidLowBits : Nat := asidLowLen
/-- l4v: MiscMachine_A.asid_bits. -/
def asidBits : Nat := asidLen

/-- l4v: MiscMachine_A.ipa_size. -/
def ipaSize : Nat := if config_ARM_PA_SIZE_BITS_40 then 40 else 44

/-! ### Concrete widths (Step 0 of the port; PORTING.md, "Concrete widths")

The type widths reduce definitionally to numerals, so that the refinement can
match them with `fl4-core`'s fixed AArch64 widths. -/

example : irqLen = 13 := rfl
example : vsIndexLen = 9 := rfl
example : ptIndexLen = 9 := rfl
example : ipaSize = 44 := rfl
example : (Irq : Type) = BitVec 13 := rfl
example : (VsIndex : Type) = BitVec 9 := rfl

end

end Fl4SpecA64
