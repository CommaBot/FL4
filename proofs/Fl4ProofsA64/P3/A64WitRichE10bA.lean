/-
P3 (aarch64, A64 P8, line `hFin`): **the guest-B entry hypotheses at `w1r`, with no [J] binder left.**

`hFin` of `VcpuFaultEntryHyps` / `VgicEntryHyps` / `VppiBoundEntryHyps` now receives `Sched.BodyOKA τ m` (it used to receive
only `SwA τ`, although the tops hold the body record). With it, `FinishAtA` is `SchedGapFreeA` at the body's end record:

* `finishAt_ofBody`: `FinishAtA` at the model arch `AR1`, from `BodyOKA τ m` and the body run equation, by
  `schedGapFreeA_recA` and `SchedGapFreeA.toGap` (as `wit2b_hGapA`), at the timer view `gapViewA` of the body;
* `rich_vcpuHyps_full`, `rich_vgicHyps_full`, `rich_vppiHyps_full`: the `E10` hypotheses with `hFin` discharged
  (`tm := witTm`, `view := gapViewA` of the entry's body).

Named premises: [P] `OpaqueWA`, `ArchSwFA` (`witArchSwOf`). New module; the `hFin` binder of the three tops changed.
-/
import Fl4ProofsA64.P3.A64WitRichE10A
import Fl4ProofsA64.P3.A64Wit2bGapA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit.RE
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section
open Classical

open Fl4ProofsA64.P3.Wit2 (WA AR1 WClock OpaqueWA witTm)

/-- **`FinishAtA` at the model arch from the body record** (module docstring). -/
theorem finishAt_ofBody (O : OpaqueWA) (arch : ArchSwFA bst AR1) {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {κ : U64 → U64}
    {m : Fl4SpecA64.McState} (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    {body : Result (BS × WA)} {s' : BS} {a' : WA} {τ : Fl4SpecA64.State Unit}
    (hb : body = ok (s', a')) (B : BodyOKA τ m) :
    FinishAtA bst AR1 (fun _ _ => True) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m witTm (gapViewA bst AR1 body)
      Wit2.ar1_plat s' a' τ := by
  intro stack Q Rl curOf curScOf J
  have hCs' : ∀ c ∈ ({ Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } : XSetsA).Cs,
      c.val < Fl4SpecA64.fl4A64Platform.numNodes := hCs
  exact ⟨(Sched.schedGapFreeA_recA Wit2.ar1_total Wit2.ar1_plat arch hCs' O.nodes O.nd O.hag (Wit2.ar1_cfgTime O) O.max
    Wit2.ar1_ticksToUs Wit2.ar1_sni hb
    ⟨{ Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf }, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf,
      stack, κ, rfl, J, B⟩).toGap _ κ⟩

variable {c0 : WitMsg} {r mt sl : U64} {uw : U64 → U64}
local notation "S2" => richWS c0 1 r wNow mt sl uw
local notation "σ2" => richWSA c0 KB IB 1 wNow mt sl uw

/-- **`VcpuFaultEntryHyps` at `w1r`, no [J] binder left.** -/
def rich_vcpuHyps_full (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) (ha : WClock a (σ2).machineState) :
    VcpuFaultEntryHyps bst AR1 (fun _ _ => True) (fun _ _ => True) (richWZA KB IB 1) (KtH (richH KB IB 1) {bwv KTb})
      (richOS KB IB 1) w1U (richH KB IB 1).scs w1Pp richTbS richLvS (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA
      (fun _ => []) (w1SchedScCoreA IB) (richMA IB 1) WClock S2 a σ2 witTm
      (gapViewA bst AR1 (kGuestBodyA bst AR1 S2 a (.vcpuFault 0#u64))) 0#u64 :=
  rich_vcpuHyps (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha (tm := witTm)
    (view := gapViewA bst AR1 (kGuestBodyA bst AR1 S2 a (.vcpuFault 0#u64)))
    (fun _ _ _ hb _ B => finishAt_ofBody O Wit2.witArchSwOf (rich_hCs O) hb B)

/-- **`VgicEntryHyps` at `w1r`, no [J] binder left.** -/
def rich_vgicHyps_full (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) (ha : WClock a (σ2).machineState) :
    VgicEntryHyps bst AR1 (fun _ _ => True) (fun _ _ => True) (richWZA KB IB 1) (KtH (richH KB IB 1) {bwv KTb})
      (richOS KB IB 1) w1U (richH KB IB 1).scs w1Pp richTbS richLvS (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA
      (fun _ => []) (w1SchedScCoreA IB) (richMA IB 1) WClock S2 a σ2 witTm
      (gapViewA bst AR1 (kGuestBodyA bst AR1 S2 a (.vgic 1#u64))) 1#u64 :=
  rich_vgicHyps (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha (tm := witTm)
    (view := gapViewA bst AR1 (kGuestBodyA bst AR1 S2 a (.vgic 1#u64)))
    (fun _ _ _ hb _ B => finishAt_ofBody O Wit2.witArchSwOf (rich_hCs O) hb B)

/-- **`VppiBoundEntryHyps` at `w1r`, no [J] binder left.** -/
def rich_vppiHyps_full (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) (ha : WClock a (σ2).machineState) :
    VppiBoundEntryHyps bst AR1 (fun _ _ => True) (fun _ _ => True) (richWZA KB IB 1) (KtH (richH KB IB 1) {bwv KTb})
      (richOS KB IB 1) w1U (richH KB IB 1).scs w1Pp richTbS richLvS (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA
      (fun _ => []) (w1SchedScCoreA IB) (richMA IB 1) WClock S2 a σ2 witTm
      (gapViewA bst AR1 (kGuestBodyA bst AR1 S2 a (.vppi 27#u64))) 27#u64 :=
  rich_vppiHyps (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha (tm := witTm)
    (view := gapViewA bst AR1 (kGuestBodyA bst AR1 S2 a (.vppi 27#u64)))
    (fun _ _ _ hb _ B => finishAt_ofBody O Wit2.witArchSwOf (rich_hCs O) hb B)

end

end Fl4ProofsA64.P3.Wit.RE
