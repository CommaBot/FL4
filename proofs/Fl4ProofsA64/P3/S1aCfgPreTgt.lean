import Fl4ProofsA64.P3.S1aCfgPreMsg

/-!
P3 (aarch64, W36 slot 4): **the target facts of the ConfigureFlags after the user step** (`cfg_tgt`): `CfgTgt` at `rcPre (cfgS4 bud y) RT` for the new Scheduling Context `UTb` (size `2^7`) and the root SC `SCb`.

`CfgY y` bundles what the Retype exit state `y` gives (`ut_postSc`): `RunCtx`, the kernel base and core, the zero window of the new SC, the root SC's words (`rscW`), `CONSUMED = 0`.
* `keep4`: a word that is not written (`¬ AW`) is the same at `y` and at `rcPre (cfgS4 bud y) RT`;
* `cfg_runCtx`: `RunCtx` holds at `rcPre (cfgS4 bud y) RT` (the buffer words are no footprint word, registers never are, the prefix writes a register);
* `cfg_tgt`: `CfgTgt`.
Premises: hypotheses only (`CfgY`). No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}
local notation "RT" => (bwv RTb)
local notation "wa" => core.num.U64.wrapping_add

/-- **What the Retype exit state `y` gives the second entry** (module docstring). -/
structure CfgY (y : BS) (wNow sl : U64) : Prop where
  R : RunCtx bst (HK).tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) y
  ky : bL.ksb y = KB
  cy : bL.cpu y = 0#u64
  win : ∀ b : U64, Aligned b → UTb ≤ b.val → b.val < UTb + 128 → bL.mem y b = 0#u64
  rsc : ∀ K : U64, K.val < 128 → K.val % 8 = 0 → bL.mem y (wa (bwv SCb) K) = rscW wNow sl K.val
  cons : bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.CONSUMED) = 0#u64

theorem vUT : (bwv UTb).val = UTb := bwv_val (by norm_num)

/-- A word off the saved registers of the root thread and off the IPC-buffer page is not written. -/
theorem notAW {b : U64} (h1 : b.val < IPb ∨ IPb + 4096 ≤ b.val) (h2 : b.val < RTb + 256 ∨ RTb + 256 + 8 * 37 ≤ b.val) : ¬ AW b := by
  rintro (rfl | rfl | ⟨x, hx, rfl⟩)
  · rw [vUW1] at h1; omega
  · rw [vUW5] at h1; omega
  · rw [ut_regVal x hx] at h2; omega

theorem keep4 {bud : U64} {y : BS} (hT : TcbAddr RT) {b : U64} (hb : Aligned b) (h : ¬ AW b) :
    bL.mem (rcPre (cfgS4 bud y) RT) b = bL.mem y b :=
  ((cfg_writes hT).mem_eq hb h).symm.symm

theorem cfg_runCtx {bud wNow sl : U64} {y : BS} (Y : CfgY y wNow sl) :
    RunCtx bst (HK).tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) (rcPre (cfgS4 bud y) RT) := by
  have hTP : TcbPlaced (HK).tcbs := Y.R.placed.tcbs
  have R1 := Y.R.usrBuf (bl := cfgBl) cfg_bl_al (fun p hp hF => by
    simp only [cfgBl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (AW_far Y.R Y.ky Y.cy (fun t ht => hTP t ht |>.fits |> fun _ => hTP t ht) (Or.inl rfl)).2.2 hF
    · exact (AW_far Y.R Y.ky Y.cy (fun t ht => hTP t ht) (Or.inr (Or.inl rfl))).2.2 hF)
  exact (R1.usrReg hTP cfg_rl_lt).wrFip _

end

end Fl4ProofsA64.P3.Wit
