import Fl4ProofsA64.P3.S1aMainRun10Closed
import Fl4ProofsA64.P3.S1aMainRun11
import Fl4ProofsA64.P3.S1aMainConsts

/-!
P3 (aarch64, W36 slot 5): **`main_run_11`: the eleven-step main line** from the boot state (`main_run_10`, then entry 11, `main_run_11_of`): the new thread sends four message registers
(any values `m0..m3`, tag word `4`) to the root thread waiting on the endpoint the run created.
The premises of `main_run_11_of` are discharged here: the parameter literals by definition (`lit11_main`), `ClockStill` from the `CUR_TIME` word and
the witness clock, `MIN_BUDGET ≤ a0` from `minBudget_le_20000`, the user message by the tag word (`tag4_read`, `tag4_write`).

Premises: those of `main_run_7`: [P] `OpaqueWA`; [W] `OpaqueUtWA`, `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`; `WClock`. No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "EP" => (bwv (UTb + 8192))

/-- The parameters at the exit of entry 10 have the main-line literals. -/
theorem lit11_main (sl : U64) (y5 : BS) : Lit11 (mainP10 sl y5) :=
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

variable {r mt sl : U64} {uw : U64 → U64}

/-- **The eleven-step main line**: `y9`, `y10`, `z11` the exits of entries 9, 10, 11 (module docstring). -/
theorem main_run_11 (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (Re bits : U64 → Nat) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) (m0 m1 m2 m3 : U64) :
    ∃ (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS)
      (a' a1 a2 : WA) (y2 : BS) (a4 : WA) (g3 : S1aG BS) (y3 : BS) (a5 : WA) (q3 : BS) (H3 : Heap) (a6 a7 : WA) (y4 y5 z y y8 : BS)
      (g9 : S1aG BS) (y9 : BS) (a9 : WA) (y10 z11 : BS),
      MainRun9Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5 z y y8 g9 y9 a9 ∧
      MainRun10Post r mt sl uw Re bits a Pp g9 (mainP10 sl y5) EP y9 y10 ∧
      MainRun11Post r mt sl uw Re bits a Pp g9 (mainP10 sl y5) EP 4#u64 m0 m1 m2 m3 4#u64 4#u64 y10 z11 := by
  obtain ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, g3, y3, a5, q3, H3, a6, a7, y4, y5, z, y, y8, g9, y9, a9, y10, P9, P10⟩ :=
    main_run_10 (r := r) (mt := mt) (sl := sl) (uw := uw) O OU U hsl hr Re bits a ha
  have m := P10.2.2.2.2.2
  have clk : ClockStill (st := bst) AR1 a y10 := by
    unfold ClockStill
    refine ⟨{ a with ms := Sched.rawStateA a.ms }, ?_⟩
    have e : bL.mem y10 (bL.nodeAt y10 (bL.cpu y10) layout.node.CUR_TIME) = wNow := m.old.curTime
    show AR1.now a = ok (bL.mem y10 (bL.nodeAt y10 (bL.cpu y10) layout.node.CUR_TIME), _)
    rw [e]; exact main_now a ha
  obtain ⟨z11, P11⟩ := main_run_11_of (lit11_main sl y5) P10 clk (minBudget_le_20000 O) (m0 := m0) (m1 := m1) (m2 := m2) (m3 := m3)
    tag4_read (by simp) tag4_write
  exact ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, g3, y3, a5, q3, H3, a6, a7, y4, y5, z, y, y8, g9, y9, a9, y10, z11, P9, P10, P11⟩

end

end Fl4ProofsA64.P3.Wit
