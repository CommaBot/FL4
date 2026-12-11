import Fl4ProofsA64.P3.S1aMainExit11

/-! P3 (aarch64, W36 slot 5): **the message registers of `t` after entry 11's user step**: `X2..X5` hold `m0..m3` at `x := rcPre (usrS4 c y [] (rl11 …)) c`. Hypotheses only. -/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3 Fl4ProofsA64.P0.Consts

noncomputable section

theorem rl11_regs {c : U64} (hT : TcbAddr c) (y : BS) (wi m0 m1 m2 m3 : U64) :
    bL.mem (rcPre (usrS4 c y [] (rl11 wi m0 m1 m2 m3)) c) (Endp.regA c layout.reg.X2) = m0 ∧
    bL.mem (rcPre (usrS4 c y [] (rl11 wi m0 m1 m2 m3)) c) (Endp.regA c layout.reg.X3) = m1 ∧
    bL.mem (rcPre (usrS4 c y [] (rl11 wi m0 m1 m2 m3)) c) (Endp.regA c layout.reg.X4) = m2 ∧
    bL.mem (rcPre (usrS4 c y [] (rl11 wi m0 m1 m2 m3)) c) (Endp.regA c layout.reg.X5) = m3 := by
  have key : ∀ r v, (r, v) ∈ rl11 wi m0 m1 m2 m3 → bL.mem (rcPre (usrS4 c y [] (rl11 wi m0 m1 m2 m3)) c) (Endp.regA c r) = v :=
    fun r v h => usr_regRd hT (rl11_lt wi m0 m1 m2 m3)
      (by simp [rl11, layout.reg.CAP, layout.reg.MSG_INFO, layout.reg.X2, layout.reg.X3, layout.reg.X4, layout.reg.X5])
      (by intro q hq; simp only [rl11, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [layout.reg.CAP, layout.reg.MSG_INFO, layout.reg.X2, layout.reg.X3, layout.reg.X4, layout.reg.X5]) y h
  exact ⟨key _ _ (by simp [rl11]), key _ _ (by simp [rl11]), key _ _ (by simp [rl11]), key _ _ (by simp [rl11])⟩

end

end Fl4ProofsA64.P3.Wit
