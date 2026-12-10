/-
P1 (aarch64, A64-P1 Wave-21 slot 2, part 5): **the `SysCall` witness of the entry theorem** (prefix `s2call_`).

`syscall.syscall.callC3.entK` (`S1aKsbWire`; the `SysCall` entry over the CNode `Copy` / `Mint` / `Move` / `Mutate` / `Rotate` arms, `CaPreG` over `SnDecC3`) at the concrete root-current state
`S2 = witS r wNow mt sl uw` (A64-P3: the root TCB current, `WitMsg.copy`, a CNode Copy of the root CNode cap's slot 2, in its registers), over the concrete arch `AR1`: the companion of
`S1aEntryW21S2Send` (`SysSend`) and W20-S2's `s2_sendC_nb_entK` (`SysNBSend`). Every premise is discharged:
* the prefix, `D`, `Pz`, `hU` are W20's (`s2_prefix`, `s2_chainAR1`, `s2_sysPlace`, `s2_decPre.user`);
* **`SnDecC3`** at `S2` (`s2_snDecC3`): `s2_snDecC`'s first three conjuncts, `hNI` = `w20_hNI`, and the `CNodeRotate`-gated `hNIp` is vacuous (the label is Copy);
* **`SnFlt`** = `s2_snFlt` (`S1aEntryW21S2Flt`);
* **`CaRun`** (`s2_caRun`): `handle_invocation … true true true false` at `S2` is `s2_hPg` at `call = blk = don = true` (the caller is `TS_RESTART` after the Copy, so `reply_success_empty` runs; it keeps
  `SysPlace`, `BlkOK`, the `RUN_VCPU` words and the caller's `STATE`: `msg.reply_success_empty.sysPlace`, `S1aReplyEmptyKeep`), the `Err` arm is vacuous (`wit_notPreempted`), `after_invocation` is the identity.

Results: **`s2_call_entK`**, **`s2_call_entK_ex`**, **`s2_call_entK_closed`** (premise `[P] Wit2.OpaqueWA` only).

Remaining premises: [P] `Wit2.OpaqueWA`; [W] `WitUw uw` (inhabited by `witUw_ex`). No `[J]`, no `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW21S2Send
import Fl4ProofsA64.P1.S1aKsbWire

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r now mt sl uw
local notation "H1" => w1H KB IB 1
local notation "SL2" => (bwv (RRb + 64))

/-- **`SnDecC3` at the root-current state `S2` for the CNode Copy message** (module docstring). -/
theorem s2_snDecC3 (U : WitUw uw) :
    SnDecC3 bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (H1).scs S2 2#u64 := by
  intro r1 cap buf info e hl hc hm hb he
  rw [curW2] at hl hm hb he
  rw [wit_lookupSlot (cptr := 2#u64) (by simp) (slot := SL2) (by rw [sl2v]; simp)] at hl
  have e1 := ok_inj_ff hl
  injection e1 with e1
  subst e1
  change obj.Slot.cap bst SL2 S2 = ok cap at hc
  rw [capA_eq, sl2_cap] at hc
  have e2 := ok_inj_ff hc
  subst e2
  have eI := ok_inj_ff (hm.symm.trans wit_msgInfo)
  have eB := ok_inj_ff (hb.symm.trans wit_ipcBuffer)
  subst eI eB
  have eE := ok_inj_ff (he.symm.trans (wit_extraCaps U))
  injection eE with eE
  subst eE
  refine ⟨Or.inr ⟨_, _, _, _, rfl, Or.inl (by simp [fl4_abi.label.CNodeCopy])⟩, s2_decPre, s2_sysPlace, ?_⟩
  intro p r' g b _
  refine ⟨fun i d => w20_hNI S2 rfl (fun x k hk hx => capS2_rs hk hx) i d, fun hlab => ?_⟩
  exact absurd hlab (by simp [fl4_abi.label.CNodeCopy, fl4_abi.label.CNodeRotate])

/-- **`CaRun` at `(S2, a)` for the CNode Copy message** (module docstring). -/
theorem s2_caRun (U : WitUw uw) (a : WA) :
    CaRun bst AR1 H1 (bootCs 1) (w1OS KB IB 1) (H1).scs witExtra SL2 S2 a 2#u64 := by
  obtain ⟨⟨r1, s1, a1⟩, he, hSP, hRv⟩ := spec_existsA (s2_hPg U a true true true)
  have hc : bL.mem S2 (regWA (bL.curW S2) layout.reg.CAP) = 2#u64 := by
    rw [curW2]; exact wit_capWord
  have hnerr : ∀ x, r1 ≠ core.result.Result.Err x := fun x hx => by
    subst hx
    refine wit_notPreempted (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (a := a) U (call := true) (blk := true)
      (don := true) (x := x) (s' := s1) (a' := a1) ?_
    rw [hc]; exact he
  have hok : r1 = core.result.Result.Ok () := by
    rcases r1 with u | x
    · cases u; rfl
    · exact absurd rfl (hnerr x)
  subst hok
  unfold CaRun
  rw [he]
  refine (WP.spec_ok _).2 ⟨hSP, fun x h => absurd h (hnerr x), ?_⟩
  unfold syscall.after_invocation
  refine (WP.spec_ok _).2 ?_
  intro t ht hne
  exact absurd (by rw [hRv t ht, s2_runVcpu_zero ht]) hne

/-- **`CaQG` at `(S2, a)`**: the `CAP` register reads 2, then `s2_snDecC3`, `s2_snFlt` and `s2_caRun`. -/
theorem s2_caQG (U : WitUw uw) (a : WA) :
    CaQG bst AR1 (fun s c => SnDecC3 bst H1 (bootCs 1) (w1OS KB IB 1) w1U (H1).scs s c) H1 (bootCs 1) (w1OS KB IB 1)
      (H1).scs witExtra SL2 S2 a := by
  intro cptr hc
  have h2 : cptr = 2#u64 := by
    rw [tcb_reg_eqA, curW2, wit_capWord] at hc
    exact (ok_inj_ff hc).symm
  subst h2
  exact ⟨s2_snDecC3 U, s2_snFlt, s2_caRun U a⟩

/-- **The assembled entry for `SysCall`**, with the prefix shell (`CaPreG`) as a premise. -/
theorem s2_call_of_pre (a : WA)
    (hpre : CaPreG bst AR1 (fun s c => SnDecC3 bst H1 (bootCs 1) (w1OS KB IB 1) w1U (H1).scs s c) H1 (bootCs 1)
      (w1OS KB IB 1) (H1).scs witExtra SL2 S2 a) :
    syscall.syscall bst AR1 S2 a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
      S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨Ub', -, D⟩ := s2_chainAR1 (c0 := WitMsg.copy) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  exact syscall.syscall.callC3.entK Wit2.ar1_total a D s2_sysPlace hpre s2_decPre.user

/-- **`syscall.syscall.callC3.entK` for `SysCall` at the root-current state `S2`** (module docstring). -/
theorem s2_call_entK (O : Wit2.OpaqueWA) (U : WitUw uw) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) :
    syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
      S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨a1, -, hp⟩ := s2_prefix (c0 := WitMsg.copy) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  refine s2_call_of_pre a ?_
  exact hp (fun s a2 => CaQG bst AR1 (fun s c => SnDecC3 bst H1 (bootCs 1) (w1OS KB IB 1) w1U (H1).scs s c) H1
    (bootCs 1) (w1OS KB IB 1) (H1).scs witExtra SL2 s a2) (s2_caQG U a1)

/-- **The closed corollary**: witness parameters exist for which `s2_call_entK` holds for every arch state of the clock. -/
theorem s2_call_entK_ex (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64), WitUw uw ∧ Fl4SpecA64.MIN_BUDGET ≤ sl.bv ∧
      specPtr r = Fl4SpecA64.armGlobalPtPtr ∧
      ∀ a : WA, Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState →
        syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
          S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨sl, uw, hsl, U⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  exact ⟨r, 0#u64, sl, uw, U, hsl, hr, fun a ha => s2_call_entK O U hsl hr a ha⟩

/-- **The closed entry witness for `SysCall`**: parameters and an arch state exist for which `callC3.entK`'s conclusion holds; only `[P] OpaqueWA`. -/
theorem s2_call_entK_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
        S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨r, mt, sl, uw, -, -, -, h⟩ := s2_call_entK_ex O
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow mt sl uw).machineState
  exact ⟨r, mt, sl, uw, a, h a ha⟩

end

end Fl4ProofsA64.P3.Wit
