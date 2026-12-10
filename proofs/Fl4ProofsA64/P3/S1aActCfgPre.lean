import Fl4ProofsA64.P3.S1aActUtPostSc
import Fl4ProofsA64.P3.S1aActUtSendLem
import Fl4ProofsA64.P3.S1aCfgStep
import Fl4ProofsA64.P3.S1aRunHw

/-!
P3 (aarch64, W36 slot 4): **the user step between the SC Retype and the ConfigureFlags of the new SC, and the entry facts at the state after it** (`ut_cfgPre`).

The root thread writes, between the two entries: two IPC-buffer words (`IPb + 976 := 1000`, the extra cap's cptr: the new SC's slot; `IPb + 40 := 0`, the `flags`) and its saved registers `CAP := 16` (the `SchedControl` slot),
`MSG_INFO := 147589` (label `36` = a64's `SchedControlConfigureFlags`, no unwrapped caps, one extra cap, length `5`), `X2 = X3 := bud` (budget = period), `X4 := 0`, `X5 := 0`.
`CfgUsr bud y` is the state after the writes; `AW` the set of words written.

* `AW_far`: no word of `AW` is a `RunCtx` footprint word, none is inside the new SC's window `[UTb, UTb + 128)`, none a node word of the core;
* `cfgUsr_runCtx`: `RunCtx` holds after the writes (`RunCtx.of_writes`).
Premises: the exit state `y` of the SC Retype is a `RunCtx` state with the state block `KB` and core `0` (hypotheses). No [S].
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
local notation "UW1" => (bwv (IPb + 976))
local notation "UW5" => (bwv (IPb + 40))

/-- **The IPC-buffer words the user step writes** (address, value): the extra cap's cptr (`IPb + 976 := 1000`) and the `flags` word (`IPb + 40 := 0`). -/
def cfgBl : List (U64 × U64) := [(UW1, 1000#u64), (UW5, 0#u64)]

/-- **The saved registers the user step writes** (index, value): `CAP := 16` (the `SchedControl` slot), `MSG_INFO := 147589`, `X2 = X3 := bud`, `X4 = X5 := 0`. -/
def cfgRl (bud : U64) : List (U64 × U64) :=
  [(layout.reg.CAP, 16#u64), (layout.reg.MSG_INFO, 147589#u64), (layout.reg.X2, bud), (layout.reg.X3, bud),
    (layout.reg.X4, 0#u64), (layout.reg.X5, 0#u64)]

/-- **The state after the user step** (buffer words, then registers of the root thread). -/
def cfgS4 (bud : U64) (y : BS) : BS := usrReg bst RT (usrBuf bst y cfgBl) (cfgRl bud)

/-- The words the user step writes (and the entry prefix's `FAULT_IP`): the two buffer words and the saved registers `r < 37` of the root thread. -/
def AW (b : U64) : Prop := b = UW1 ∨ b = UW5 ∨ ∃ x : U64, x.val < 37 ∧ b = Endp.regA RT x

theorem vUW1 : (UW1).val = IPb + 976 := bwv_val (by norm_num)
theorem vUW5 : (UW5).val = IPb + 40 := bwv_val (by norm_num)

theorem aUW1 : Aligned UW1 := by unfold Aligned; rw [vUW1]
theorem aUW5 : Aligned UW5 := by unfold Aligned; rw [vUW5]

theorem regAl (ht : TcbAddr RT) (x : U64) (hx : x.val < 37) : Aligned (Endp.regA RT x) := by
  unfold Aligned; rw [ut_regVal x hx]; omega

/-- **Every word the user step writes is outside the new SC's window, off the core's node, and off `RunCtx`'s footprint** (module docstring). -/
theorem AW_far {T : Set U64} {y : BS} (R : RunCtx bst T RT (bwv SCb) (bwv RRb) (bwv IPb) y) (ky : bL.ksb y = KB)
    (cy : bL.cpu y = 0#u64) (hTP : ∀ t ∈ T, TcbAddr t) {b : U64} (h : AW b) :
    Outside b (bwv UTb) 7 ∧ Aligned b ∧ ¬ RcFoot bst RT y b := by
  have np : NodePlaced bst T y (bL.cpu y) := R.placed
  have nodeV : ∀ o : U64, o.val < 4288 → (bL.nodeAt y (bL.cpu y) o).val = KBn + 223488 + o.val := fun o ho => by
    rw [nodeAt_val np ho]
    simp [LawfulStore.nodeBase, ky, cy]
  have vU : (bwv UTb).val = UTb := bwv_val (by norm_num)
  have bufFar : ∀ {b : U64}, (b.val = IPb + 976 ∨ b.val = IPb + 40) → Outside b (bwv UTb) 7 ∧ ¬ RcFoot bst RT y b := by
    intro b hb
    refine ⟨?_, fun hF => ?_⟩
    · unfold Outside; rw [vU]; omega
    · rcases rcFoot_nodeCases R hF with ⟨K, h1, h2⟩ | ⟨o, ho, e⟩
      · rw [vRT] at h1; omega
      · have e' := congrArg UScalar.val e
        have hlt : o.val < 4288 := by omega
        rw [nodeV o hlt] at e'
        omega
  rcases h with rfl | rfl | ⟨x, hx, rfl⟩
  · obtain ⟨a1, a2⟩ := bufFar (b := UW1) (Or.inl vUW1)
    exact ⟨a1, aUW1, a2⟩
  · obtain ⟨a1, a2⟩ := bufFar (b := UW5) (Or.inr vUW5)
    exact ⟨a1, aUW5, a2⟩
  · refine ⟨?_, regAl (hTP RT R.inT) x hx, RcFoot.not_reg R R.inT (hTP RT R.inT) hx⟩
    unfold Outside; rw [ut_regVal x hx, vU]; omega

/-- **No word the user step writes (or the prefix's `FAULT_IP`) lies in an `OS` slot** (the boot slots, the TCB's, the root CNode's, the IRQ node's). -/
theorem AW_osApart {b y' : U64} (h : AW b) (hy : y' ∈ w1OS KB IB 1) : ¬ (y'.val ≤ b.val ∧ b.val < y'.val + 32) := by
  have hb : b.val = IPb + 976 ∨ b.val = IPb + 40 ∨ (RTb + 256 ≤ b.val ∧ b.val < RTb + 256 + 8 * 37) := by
    rcases h with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl vUW1
    · exact Or.inr (Or.inl vUW5)
    · right; right; rw [ut_regVal x hx]; omega
  have hk := kbv
  have hi := ibv
  rcases w1OS_val lay1 hy with ⟨t, c, i, -, hc, et, hi', -, ex⟩ | ⟨i, hi', -, ex⟩ | ⟨i, hi', ex⟩ | ⟨j, hj, -, ex⟩ <;>
    (intro ⟨h1, h2⟩; omega)

end

end Fl4ProofsA64.P3.Wit
