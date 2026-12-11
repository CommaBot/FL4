import Fl4ProofsA64.P3.S1aActUtPreStep3
import Fl4ProofsA64.P3.S1aMainInv
import Fl4ProofsA64.P3.S1aCfgStep
import Fl4ProofsA64.P3.S1aRunUser2

/-!
P3 (aarch64, W36 slot 4): **`main_run_3`: main-line step 3 as one more entry of the run** (the Retype of the new TCB), with `Step3Stmt` as the hypothesis (S1 proves it; the form is S1's `S1aActUtPreStep3`).

Shape of `rc_cfg_run`: `prev` is a run to the exit state `s1` of `g1`; the user step (`hW`, `w`, `hP`, `u`, `uv`) leads to `s4`, the state the entry starts from; `Step3Stmt` at `s4` gives one `S1aStepG` entry (which changes the quantities: `g1 → g'`).
The conclusion extends the run (`S1aRunG.next … k`), gives its exit state (`S1aStepG.exit`), the `RunCtx` over the grown TCB set, `Post3`, and the write set `W3`.
Premises: `Step3Stmt` (S1's leaf) and the user-step / message hypotheses of the caller. No [S]/[J]/[W] of its own.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

theorem main_run_3 {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    (hyp : Step3Stmt Kt Re KLv n0 ia ie K)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {g g1 : S1aG BS} {s s1 s2 s3 s4 : BS} {W : Set U64}
    (prev : S1aRunG bst AR1 Kt Re KLv n0 ia ie K g s g1 s1)
    (exit : S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty s1)
    (ni : bL.idleW s1 ≠ bL.curW s1) (hW : ∀ b ∈ W, b ∈ g1.Uq ∧ FrBw g1.H g1.OS b ∧ FrCw bst g1.OS s1 b)
    (w : WritesIn bst s1 s2 (fun b => b ∈ W))
    (hP : SysPlace bst g1.H g1.Cs g1.H.frame g1.H.replies g1.H.ntfns g1.OS s2 extra slot)
    (u : UserRegs bst g1.H.tcbs s2 s3) (uv : UserVcpu bst g1.Vc s3 s4)
    {a : WA} {c sc cn ib UT nfi t hi amt : U64}
    (R : RunCtx bst g1.H.tcbs c sc cn ib s4) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64)
    (M : TcbMsg (rcPre s4 c) c cn ib UT nfi) (G : TcbTgt (rcPre s4 c) cn UT nfi t)
    (clk : ClockStill (st := bst) AR1 a (rcPre s4 c)) (hhd : bL.rhead (rcPre s4 c) sc = hi)
    (ha : bL.mem (rcPre s4 c) (raA sc hi) = amt)
    (hbud : BudArchOK a (rcPre s4 c) (fun mb => (bL.mem (rcPre s4 c) (bL.nodeA (rcPre s4 c) layout.node.CONSUMED)).val ≤ amt.val ∧
      mb.val ≤ amt.val - (bL.mem (rcPre s4 c) (bL.nodeA (rcPre s4 c) layout.node.CONSUMED)).val)) :
    ∃ (g' : S1aG BS) (y : BS) (a' : WA),
      S1aRunG bst AR1 Kt Re KLv n0 ia ie K g s g' y ∧
      S1aExitState bst AR1 g'.H g'.Cs g'.OS g'.Vc g'.Uq g'.Pt g'.Pp g'.Tb g'.Hr g'.Te Kt g'.U g'.Lv Re g'.bits KLv n0 ia ie K g'.Ty y ∧
      syscall.syscall bst AR1 s4 a fl4_abi.syscall.SysSend false = ok (false, y, a') ∧
      WritesIn bst (rcPre s4 c) y (W3 s4 c cn t g1.H) ∧ RunCtx bst g'.H.tcbs c sc cn ib y ∧
      Post3 g1 g' s4 y extra cn UT nfi t := by
  have E0 := S1aExitState.user exit ni hW w hP
  have E1 := (S1aEntryState.userRegs E0 u).1
  have E2 := (S1aEntryState.userVcpu E1 uv).1
  obtain ⟨g', y, a', k, hsys, hwr, hR, hpost⟩ := hyp (g := g1) (extra := extra) (slot := slot) (T := g1.H.tcbs) (c := c) (sc := sc)
    (cn := cn) (ib := ib) (UT := UT) (nfi := nfi) (t := t) (hi := hi) (amt := amt) (s := s4) (a := a)
    E2 R rfl hcn M G clk hhd ha hbud
  exact ⟨g', y, a', S1aRunG.next prev ni hW w hP u uv k, S1aStepG.exit Wit2.ar1_total E2 k, hsys, hwr, hR, hpost⟩

end

end Fl4ProofsA64.P3
