import Fl4ProofsA64.P3.S1aMainRun11
import Fl4ProofsA64.P3.S1aMainConsts
import Fl4ProofsA64.P3.S1aMainRun4

/-!
P3 (aarch64, W36 slot 5): **entries 9–11 of the main line chained** (`main_run_9_11_of`). Entries 9 and 10 come in as the conclusion `P10` of
`main_run_10_of` (which runs `main_run_9_step` itself); entry 11 is `main_run_11_of`, with its four premises discharged here:
the parameter literals by the definition of the parameters (`lit11_main`), `ClockStill` from the `CUR_TIME` word and the witness clock,
`MIN_BUDGET ≤ a0` from `minBudget_le_20000`, and the user message by the tag word `4` (four registers, any values `m0..m3`).

Premises: `P10` (the conclusion of `main_run_10_of`, to be substituted); **[P]** the witness clock `WClock`, `OpaqueWA`. No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "EP" => (bwv (UTb + 8192))
-- the parameters at the exit of entry 10: no thread is ready at priority 255
set_option quotPrecheck false in
local notation "P10p" sl:max y5:max => (MainP.withV (mainP8 sl y5) { MainP.vals (mainP8 sl y5) with vQ255 := 0#u64 })

/-- The parameters at the exit of entry 10 have the main-line literals. -/
theorem lit11_main (sl : U64) (y5 : BS) : Lit11 (P10p sl y5) :=
  { r := rfl, t := rfl, rsc := rfl, sc := rfl, idl := rfl, cn := rfl, cp := rfl, a0 := rfl }

/-- The tag word `4`: label `0`, no caps, four message registers. -/
theorem tag4_read : msginfo.MessageInfo.from_word_clamped 4#u64 =
    ok { label := 0#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 4#u64 } := by
  have s12 : (4#u64 >>> 12#i32 : Result U64) = ok 0#u64 := by rfl
  have s9 : (4#u64 >>> 9#i32 : Result U64) = ok 0#u64 := by rfl
  have s7 : (4#u64 >>> 7#i32 : Result U64) = ok 0#u64 := by rfl
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  simp only [s12, s9, s7, lift, bind_ok]
  simp only [fl4_abi.consts.MSG_MAX_LENGTH]
  rfl

theorem tag4_write : msginfo.MessageInfo.to_word { label := 0#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 4#u64 } =
    ok 4#u64 := by
  have a1 : (0#u64 &&& 4503599627370495#u64 : U64) = 0#u64 := by rfl
  have a2 : (0#u64 &&& 7#u64 : U64) = 0#u64 := by rfl
  have a3 : (0#u64 &&& 3#u64 : U64) = 0#u64 := by rfl
  have s12 : (0#u64 <<< 12#i32 : Result U64) = ok 0#u64 := by rfl
  have s9 : (0#u64 <<< 9#i32 : Result U64) = ok 0#u64 := by rfl
  have s7 : (0#u64 <<< 7#i32 : Result U64) = ok 0#u64 := by rfl
  unfold msginfo.MessageInfo.to_word
  simp only [a1, a2, a3, s12, s9, s7, lift, bind_ok]
  rfl

/-- **Entries 9–11 of the main line** (module docstring): `y10` the exit of entry 10, `z` the exit of entry 11. -/
theorem main_run_9_11_of {r mt sl : U64} {uw : U64 → U64} {Re bits : U64 → Nat} {a : WA} {Pp : Set U64} {y5 : BS}
    (P10 : ∃ (g9 : S1aG BS) (y9 y10 : BS), MainRun10Post r mt sl uw Re bits a Pp g9 (P10p sl y5) EP y9 y10)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState)
    (O : Fl4ProofsA64.P3.Wit2.OpaqueWA) (m0 m1 m2 m3 : U64) :
    ∃ (g9 : S1aG BS) (y9 y10 z : BS),
      MainRun10Post r mt sl uw Re bits a Pp g9 (P10p sl y5) EP y9 y10 ∧
      MainRun11Post r mt sl uw Re bits a Pp g9 (P10p sl y5) EP 4#u64 m0 m1 m2 m3 4#u64 4#u64 y10 z := by
  obtain ⟨g9, y9, y10, P⟩ := P10
  have m := P.2.2.2.2.2
  have clk : ClockStill (st := bst) AR1 a y10 := by
    unfold ClockStill
    refine ⟨{ a with ms := Sched.rawStateA a.ms }, ?_⟩
    have e : bL.mem y10 (bL.nodeAt y10 (bL.cpu y10) layout.node.CUR_TIME) = wNow := m.old.curTime
    show AR1.now a = ok (bL.mem y10 (bL.nodeAt y10 (bL.cpu y10) layout.node.CUR_TIME), _)
    rw [e]; exact main_now a ha
  obtain ⟨z, Q⟩ := main_run_11_of (lit11_main sl y5) P clk (minBudget_le_20000 O) (m0 := m0) (m1 := m1) (m2 := m2) (m3 := m3)
    tag4_read (by simp) tag4_write
  exact ⟨g9, y9, y10, z, P, Q⟩

end

end Fl4ProofsA64.P3.Wit
