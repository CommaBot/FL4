/-
P1 (aarch64, A64-P1 Wave-20 integration): **the first non-vacuous witness of an A64 calling-arm entry theorem** (prefix `s2top_`).

`syscall.syscall.sendC.entK` (`S1aKsbGen`; the `Send` / `NBSend` arms over a CNode cap) is instantiated at the concrete root-current state `S2 = witS r wNow mt sl uw`
(A64-P3: `w1` with the root TCB current and `WitMsg.copy`, a CNode Copy of the root CNode cap's slot 2, in its registers), over the concrete arch `AR1`
(`P3/A64Wit2ArchA`), for `NBSend` (`blk = false`). **Every per-run premise of `sendC.entK` is discharged**; nothing is left as a free `∀ σ` hook:
* `hA` = `ar1_total`; `D` (the chain with `DelIn`) = `s2_chainAR1` (W19/W20-S2: `s2_s1aChainD` at `AR1`);
* `Pz : SysPlace` = `s2_sysPlace` (W20-S1: `witExtra` the extra caps, `SL2` the root CNode's slot 2); `hU : UserOK` = `s2_decPre.user`;
* `hpre : SnPreC` = W20-S2's `s2_prefix` (the `FAULT_IP` write and `update_timestamp` are the identity at `S2`, `BudgetSuff` closed) with the innermost `SnQC`:
  the `CAP` register reads 2 (`s2_cap_two` / `wit_capWord`), `SnDecC` = `s2_snDecC` (W20-S1: `SnArmC`, `DecPre`, `SysPlace`, `hNI` = `w20_hNI`),
  `SnFlt` vacuous (`blk = false`), `SnRun` = `s2_snRun_final` (W20-S4).
* **`s2_sendC_nb_entK`**: the entry theorem at `S2` with only the witness-parameter premises below. **`s2_sendC_nb_entK_ex`**: the closed corollary: parameters
  `r mt sl uw` exist (`wit_r_ex`, `witParams_ex`) such that for every arch state `a` of the clock the conclusion holds; **`s2_sendC_nb_entK_closed`**: the same with `a` existential.

What this is, and is not. It shows `sendC.entK`'s premise set is jointly satisfiable and its conclusion holds at one concrete state: the `NBSend` of a CNode
Copy that succeeds. It is **not** a witness of any other arm or entry theorem. The arch `AR1` is the model arch, a concrete one (not every arch).

Remaining premises (none is a [J]/[S] hook):
* [P] `Wit2.OpaqueWA`: P3's bundle of independent facts about the `opaque` constants (`numNodes = 1`, GICv2, WCET 10 µs, tick rates, ...), a hypothesis of
  `s2_sendC_nb_entK`, not an axiom.
* [W] `WitUw uw`: the two IPC-buffer words of the message (word 122 = 2, word 5 = 15); inhabited by `witUw_ex`.
* witness parameters: `MIN_BUDGET ≤ sl.bv` and `specPtr r = armGlobalPtPtr` (both inhabited, `witParams_ex` / `wit_r_ex`); `now := wNow` (the first raw-counter
  sample); `a : WA` with `WClock a (witSAc … wNow mt sl uw).machineState`. Such an `a` exists (`wa_clock_ex`: the model arch state with that machine state and
  default data in its other fields), so **`s2_sendC_nb_entK_closed`** has no witness-parameter premise at all: `∃ r mt sl uw a`, premise `[P] OpaqueWA` only.
  `OpaqueWA` is consistent with the types of the constants it constrains (`P3/A64Wit2PlatA`: values for `kernelConfig`, `timeConsts`, the oracles, `fl4A64Platform`;
  no Lean term proves or refutes a property of an `opaque` constant, so this is the strongest statement available).
New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW20S2Dec
import Fl4ProofsA64.P1.S1aEntryW20S2RunQ
import Fl4ProofsA64.P1.S1aEntryW20S2Pre
import Fl4ProofsA64.P1.S1aEntryW19S2Chain
import Fl4ProofsA64.P1.S1aKsbGen
import Fl4ProofsA64.P3.A64Wit2EntryA
import Fl4ProofsA64.P3.A64Wit2TierA
import Fl4ProofsA64.P3.A64WitTopA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r now mt sl uw
local notation "H1" => w1H KB IB 1
local notation "SL2" => (bwv (RRb + 64))

/-- **`SnQC` at `(S2, a)`**: the `CAP` register reads 2, then `s2_snDecC`, the vacuous `SnFlt` and `s2_snRun_final`. -/
theorem s2_snQC (U : WitUw uw) (a : WA) :
    SnQC bst AR1 H1 (bootCs 1) (w1OS KB IB 1) w1U (H1).scs witExtra SL2 false S2 a := by
  intro cptr hc
  have h2 : cptr = 2#u64 := by
    rw [tcb_reg_eqA, curW2, wit_capWord] at hc
    exact (ok_inj_ff hc).symm
  subst h2
  exact ⟨s2_snDecC U, fun h => absurd h (by simp), s2_snRun_final U a⟩

/-- **The assembled entry**, with the prefix shell (`SnPreC`) as a premise. -/
theorem s2_sendC_nb_of_pre (a : WA)
    (hpre : SnPreC bst AR1 H1 (bootCs 1) (w1OS KB IB 1) w1U (H1).scs witExtra SL2 false S2 a) :
    syscall.syscall bst AR1 S2 a fl4_abi.syscall.SysNBSend false ⦃ _ s' _ =>
      S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨Ub', -, D⟩ := s2_chainAR1 (c0 := WitMsg.copy) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  exact syscall.syscall.sendC.entK Wit2.ar1_total a (Or.inr ⟨rfl, rfl⟩) D s2_sysPlace hpre s2_decPre.user

/-- **`syscall.syscall.sendC.entK` at the root-current state `S2`** (module docstring). -/
theorem s2_sendC_nb_entK (O : Wit2.OpaqueWA) (U : WitUw uw) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) :
    syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysNBSend false ⦃ _ s' _ =>
      S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨a1, -, hp⟩ := s2_prefix (c0 := WitMsg.copy) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  refine s2_sendC_nb_of_pre a ?_
  exact hp (fun s a2 => SnQC bst AR1 H1 (bootCs 1) (w1OS KB IB 1) w1U (H1).scs witExtra SL2 false s a2)
    (s2_snQC U a1)

/-- **The closed corollary**: witness parameters exist for which `s2_sendC_nb_entK` holds for every arch state of the clock. -/
theorem s2_sendC_nb_entK_ex (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64), WitUw uw ∧ Fl4SpecA64.MIN_BUDGET ≤ sl.bv ∧
      specPtr r = Fl4SpecA64.armGlobalPtPtr ∧
      ∀ a : WA, Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState →
        syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysNBSend false ⦃ _ s' _ =>
          S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨sl, uw, hsl, U⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  exact ⟨r, 0#u64, sl, uw, U, hsl, hr, fun a ha => s2_sendC_nb_entK O U hsl hr a ha⟩

/-- The model arch state's other fields: all defaults. -/
def waFpu : Sched.FpuCoreA where
  owner := none
  saved := fun _ => default
  live := default
  uses := fun _ => 0
  trap := Sched.FpuTrapA.enabled
  guestTrap := false

def waVcpu : Sched.VcpuCoreViewA where
  owner := none
  active := false
  saved := fun _ => default
  live := default
  guestHcr := none
  maskVgic := false
  maskVtimer := false

def waDl : Sched.DeadlineViewA where
  backend := Sched.A64ReturnModeA.el1
  logical := 0
  physical := 0

/-- **An arch state of any clock exists**: the model arch state with machine state `ms` and default data in the other fields. -/
theorem wa_clock_ex (ms : Fl4SpecA64.MachineState) : ∃ a : WA, Wit2.WClock a ms :=
  ⟨{ ms := ms, dl := waDl, dlO := waDl, s1 := (0#u64, 0#u64), hi := (0#u64, 0#u64), s2 := (0#u64, 0#u64),
     fpu := fun _ => waFpu, vcpu := fun _ => waVcpu }, rfl⟩

/-- **The closed entry witness**: parameters and an arch state exist for which `sendC.entK`'s conclusion holds; only `[P] OpaqueWA`. -/
theorem s2_sendC_nb_entK_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysNBSend false ⦃ _ s' _ =>
        S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨r, mt, sl, uw, -, -, -, h⟩ := s2_sendC_nb_entK_ex O
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow mt sl uw).machineState
  exact ⟨r, mt, sl, uw, a, h a ha⟩

end

end Fl4ProofsA64.P3.Wit
