import Fl4ProofsA64.P3.S1aMainRun11Chain
import Fl4ProofsA64.P3.S1aMainRun8

/-!
P3 (aarch64, W36 slot 5): **`main_run_11`: the eleven-step main line** from the boot state (`main_run_8`, then entries 9–11): the new thread sends four message registers
(any values `m0..m3`, tag word `4`) to the root thread waiting on the endpoint the run created.

Premises: those of `main_run_7`: [P] `OpaqueWA`; [W] `OpaqueUtWA`, `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`; `WClock`. No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "EP" => (bwv (UTb + 8192))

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
  obtain ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, g3, y3, a5, q3, H3, a6, a7, y4, y5, z, y, y8, P⟩ :=
    main_run_8 (r := r) (mt := mt) (sl := sl) (uw := uw) O OU U hsl hr Re bits a ha
  obtain ⟨g9, y9, a9, y10, z11, Q⟩ := main_run_9_11_of P hsl ha O m0 m1 m2 m3
  exact ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, g3, y3, a5, q3, H3, a6, a7, y4, y5, z, y, y8,
    g9, y9, a9, y10, z11, Q⟩

end

end Fl4ProofsA64.P3.Wit
