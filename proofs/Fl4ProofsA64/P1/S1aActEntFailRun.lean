import Fl4ProofsA64.P1.S1aActEntFailS2
import Fl4ProofsA64.P1.S1aActCloseK

/-!
P1 (aarch64, Wave 36 slot 1): **the closed failing-`Send` and failing-`Call` witnesses as one-entry runs** (`S1aStepAny.invFail`, `S1aRunK`).

`s2c_invFail_step`: for any message `c0` whose `Send` / `NBSend` / `Call` fails at every arch state, the entry from `witSc c0` is an `S1aStepAny.invFail` step and a
one-entry run (`S1aRunK.first`).  `s2_nullSend_step` (decode-`Err`) and `s2_lookupFail_step` (lookup failure) instantiate it for `Send`;
`s2_nullCall_step` is the decode-`Err` branch of a failing `Call` (`reply_error`). Only `syscall … = ok` and the one-entry run are stated, not the error reply
the caller receives. The arch-cap family of `DecStay`, the extra-cap-lookup failure and a `Call` whose lookup fails have no witness.

Premises: [P] `Wit2.OpaqueWA`. No `[J]` / `[S]`.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

/-- **The entry `s → s'` of a failing `Send` is an `invFail` step and a one-entry run** (the records of `S2Run`). -/
def InvFailStep (number : Std.I64) (r mt sl : U64) (uw : U64 → U64) (a : WA) (s s' : BS) : Prop :=
  (∃ x a', syscall.syscall bst AR1 s a number false = ok (x, s', a')) ∧
  S1aStepAny bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
    (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) ipc.NO_EXTRA_CAPS (bwv (RRb + 64)) s s' ∧
  S1aRunK bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
    (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s s'

/-- **The step at `witSc c0`** for any message `c0` whose `Send` / `NBSend` / `Call` fails at every arch state (module docstring). -/
theorem s2c_invFail_step {c0 : WitMsg} (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) (ha : Wit2.WClock a (witSAc c0 wNow mt sl uw).machineState)
    {number : Std.I64} {blk call : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true ∧ call = false) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false ∧ call = false) ∨
      (number = fl4_abi.syscall.SysCall ∧ blk = true ∧ call = true))
    (hF : ∀ a1, InvFail bst AR1 (witSc c0 r wNow mt sl uw) a1 blk call) :
    ∃ s' : BS, InvFailStep number r mt sl uw a (witSc c0 r wNow mt sl uw) s' := by
  have dp := s2c_decPre (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    (cap := capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64) (extra := ipc.NO_EXTRA_CAPS) capOK_rc
    (fun _ _ x hx hne => absurd (noExtra_zero hx) hne)
  have Pz := s2c_sysPlace (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    (extra := ipc.NO_EXTRA_CAPS) (slot := bwv (RRb + 64)) (fun x hx hne => absurd (noExtra_zero hx) hne) sl2_mem
    (rr_capSlotW lay1 (i := 2) (by norm_num) sl2v)
  obtain ⟨a1, -, hp⟩ := s2_prefix (c0 := c0) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  have hCs : ∀ c ∈ bootCs 1, c.val < Fl4SpecA64.fl4A64Platform.numNodes := fun c hc => by rw [O.nodes]; exact hc
  obtain ⟨⟨x, s', a'⟩, e, -⟩ := spec_exists_u (P := fun _ => True)
    (WP.spec_mono (s2c_invFail_run O hsl hr a ha hnum hF) fun _ _ => trivial)
  have step := S1aStepAny.invFail (st := bst) (ar := AR1) (H := w1H KB IB 1) (Cs := bootCs 1) (OS := w1OS KB IB 1) (Vc := ∅)
    (Uq := w1Ub) (Pt := w1Pt) (Pp := Set.univ) (Tb := w1Tb) (Hr := ∅) (Te := ∅) (Kt := ∅) (U := w1U) (Lv := w1Lv)
    (Re := fun _ => 0) (bits := fun _ => 0) (KLv := fun _ => 0) (n := 0#u64) (ia := (IB : U64).val)
    (ie := (IB : U64).val + 1 * 8192) (K := S2Q) (Ty := s2entK r mt sl uw (fun _ => 0) (fun _ => 0))
    (extra := ipc.NO_EXTRA_CAPS) (slot := bwv (RRb + 64)) (blk := blk) (call := call)
    hnum dp.nvm (hp _ (hF a1)) hCs O.nodes e
  exact ⟨s', ⟨x, a', e⟩, step, S1aRunK.first Pz step⟩

/-- **Closed**: the decode-`Err` branch of a failing `Send` (cptr `0`, a `Null` cap) is a step of the run. -/
theorem s2_nullSend_step (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA) (s' : BS), InvFailStep fl4_abi.syscall.SysSend r mt sl uw a (witSc WitMsg.nullSend r wNow mt sl uw) s' := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.nullSend wNow 0#u64 sl uw).machineState
  obtain ⟨s', h⟩ := s2c_invFail_step O hsl hr a ha (Or.inl ⟨rfl, rfl, rfl⟩) fun a1 => (s2_nullSend_invFail a1).2.2
  exact ⟨r, 0#u64, sl, uw, a, s', h⟩

/-- **Closed**: the lookup-failure branch of a failing `Send` (cptr `8192`, `handle_fault`) is a step of the run. -/
theorem s2_lookupFail_step (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA) (s' : BS), InvFailStep fl4_abi.syscall.SysSend r mt sl uw a (witSc WitMsg.fail r wNow mt sl uw) s' := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.fail wNow 0#u64 sl uw).machineState
  obtain ⟨s', h⟩ := s2c_invFail_step O hsl hr a ha (Or.inl ⟨rfl, rfl, rfl⟩) fun a1 => (s2_lookupFail_invFail a1).2
  exact ⟨r, 0#u64, sl, uw, a, s', h⟩

/-- **Closed**: the decode-`Err` branch of a failing `Call` (cptr `0`, a `Null` cap; `reply_error`) is a step of the run. -/
theorem s2_nullCall_step (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA) (s' : BS),
      InvFailStep fl4_abi.syscall.SysCall r mt sl uw a (witSc WitMsg.nullSend r wNow mt sl uw) s' := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.nullSend wNow 0#u64 sl uw).machineState
  obtain ⟨s', h⟩ := s2c_invFail_step O hsl hr a ha (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) fun a1 => (s2_nullSend_invFail a1).2.2
  exact ⟨r, 0#u64, sl, uw, a, s', h⟩

end

end Fl4ProofsA64.P3.Wit
