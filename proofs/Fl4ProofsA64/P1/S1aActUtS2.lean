import Fl4ProofsA64.P1.S1aActG2S2
import Fl4ProofsA64.P3.A64WitUtMsgA

/-!
P1 (aarch64, Wave 32 slot 4, stage A): **the input side of the `UntypedRetype` arm at the root-current state `witSc (WitMsg.retypeN mn mu) …`** (prefix `ut_`).

`(WitMsg.retypeN mn mu)` (P3 `A64WitUtMsgA`): the root thread invokes its RAM Untyped (root CNode slot 53, free index 0) with `UntypedRetype` (an Endpoint, destination the root CNode, `node_offset = 1000`).

* **`UtArm`**: the invocation's lookups succeed and give an `Untyped` cap (the arm predicate the Untyped arm of `S1aEntryOK` would carry; no such constructor exists yet).
* **`ut_utArm`**: `UtArm` at the state, cptr 53, from P3's `wit_slotU` / `wit_capU` / `wit_msgInfoU` / `wit_extraCapsU` [W] `UtUw`.
* **`ut_decPre`**, **`ut_sysPlace`**: `DecPre` at the `Untyped` cap with extra caps `witExtra`, and `SysPlace` at root slot 53 (`s2c_decPre`, `s2c_sysPlace`).
* **`ut_entryState`**: `S1aEntryState` at the state (`s2c_entryState`).
* **`ut_pre`**: the per-run prefix with the `CAP` register `53` and `UtArm`.

This is the input side only: no run theorem. `S1aExitState` is for one fixed heap and the Untyped arm posts `∃ H' …` (`untypedExactR2`), so the arm is not an `S1aEntryOK` constructor.
Premises: [P] `Wit2.OpaqueWA`; [W] `UtUw uw` (the three IPC-buffer words of the Retype message). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {mn mu r mt sl : U64} {uw : U64 → U64}

local notation "wa" => core.num.U64.wrapping_add
local notation "H1" => w1H KB IB 1
local notation "RT" => (bwv RTb)
local notation "SL2" => (bwv (RRb + 64))
local notation "SLU" => (bwv (RRb + 32 * 53))
local notation "SU" => witSuN mn mu r wNow mt sl uw

variable (st : machine.Store BS) in
/-- **The Untyped arm**: the invocation's lookups succeed and give an `Untyped` cap. -/
def UtArm (s : BS) (cptr : U64) : Prop :=
  ∃ r1 p sb fi dev buf info e, cspace.lookup_slot st s (bL.curW s) cptr = ok (core.result.Result.Ok r1) ∧
    obj.Slot.cap st r1.slot s = ok (.Untyped p sb fi dev) ∧ msg.msg_info st s (bL.curW s) = ok info ∧
    msg.lookup_ipc_buffer st s false (bL.curW s) = ok buf ∧
    ipc.lookup_extra_caps st s (bL.curW s) buf info = ok (core.result.Result.Ok e)

theorem slu_v : (SLU).val = RRb + 32 * 53 := bwv_val (by omega)

theorem slu_mem : SLU ∈ w1OS KB IB 1 := Or.inr ⟨53, by norm_num, slu_v⟩

/-- **`UtArm` at the Retype state** (module docstring). -/
theorem ut_utArm (U : UtUw uw) : UtArm bst SU 53#u64 := by
  refine ⟨{ slot := SLU, bits_left := 0#u64 }, bwv UTb, 20#u64, 0#u64, false, bwv IPb,
    { label := 1#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 6#u64 }, witExtra,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [curW2]; exact wit_slotU
  · change obj.Slot.cap bst SLU _ = _
    rw [capA_eq, wit_capU]
  · rw [curW2]; exact wit_msgInfoU
  · rw [curW2]; exact wit_ipcBuffer
  · rw [curW2]; exact wit_extraCapsU U

/-- **The `Untyped` cap is typed.** -/
theorem capOK_ut {s : BS} {p sb fi : U64} {dev : Bool} :
    CapOK bst (H1).tcbs (H1).replies (H1).scs (H1).ntfns (H1) s (.Untyped p sb fi dev) := by
  unfold CapOK CapTyped
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> contradiction

/-- A root CNode slot word is not a current-core node word (`rc_notNode` at the Retype state). -/
theorem ut_notNode {x : U64} (hx : RRb ≤ x.val ∧ x.val < RRb + 688256) : ¬ NodeW bst SU x := by
  rintro ⟨o, ho, -, -, e⟩
  rw [cpu2, nodeAt21] at e
  have v := nodeV (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) (c := 0#u64) (o := o)
    (by simp) ho
  rw [← e] at v
  simp at v
  omega

/-- **The extra cap's `CapOK`, also after writes of the current core's node words** (`s2_extra` at the Retype state). -/
theorem ut_extra : ∀ s', WritesIn bst SU s' (NodeW bst SU) → ∀ x ∈ witExtra.val, x ≠ 0#u64 →
    obj.Slot.cap bst x s' ⦃ c => CapOK bst (H1).tcbs (H1).replies (H1).scs (H1).ntfns (H1) s' c ⦄ := by
  intro s' hw x hx hne
  change x ∈ ([SL2, 0#u64, 0#u64] : List U64) at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h
  · subst h
    rw [capA_eq]
    refine (WP.spec_ok _).2 ?_
    have h8 : (wa SL2 8#u64).val = RRb + 64 + 8 := by rw [wa_valm, bwv_val (by omega)]; simp
    have v : (bwv (RRb + 64)).val = RRb + 64 := bwv_val (by omega)
    have e0 : bL.mem s' SL2 = bL.mem SU SL2 :=
      hw.2.2 _ (by unfold Aligned; omega) (ut_notNode ⟨by omega, by omega⟩)
    have e8 : bL.mem s' (wa SL2 8#u64) = bL.mem SU (wa SL2 8#u64) :=
      hw.2.2 _ (by unfold Aligned; omega) (ut_notNode ⟨by omega, by omega⟩)
    have c : capA bst s' SL2 = capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64 := by
      rw [← sl2_cap (c0 := WitMsg.retypeN mn mu) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)]
      unfold capA
      rw [e0, e8]
    rw [c]
    exact capOK_rc
  · exact absurd h hne
  · exact absurd h hne

/-- **`DecPre` at the Retype state** (module docstring). -/
theorem ut_decPre : DecPre bst (H1).tcbs (bootCs 1) (H1).omega (H1) (H1).frame (H1).replies (H1).scs (H1).ntfns
    (H1).scBits w1U (H1).scs SU (.Untyped (bwv UTb) 20#u64 0#u64 false) witExtra :=
  s2c_decPre (c0 := WitMsg.retypeN mn mu) capOK_ut ut_extra

/-- **`SysPlace` at the Retype state** (module docstring). -/
theorem ut_sysPlace :
    SysPlace bst (H1) (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) SU witExtra SLU := by
  have hext : ∀ x ∈ witExtra.val, x ≠ 0#u64 → x ∈ w1OS KB IB 1 := by
    intro x hx hne
    change x ∈ ([SL2, 0#u64, 0#u64] : List U64) at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · rw [h]; exact sl2_mem
    · exact absurd h hne
    · exact absurd h hne
  exact s2c_sysPlace (c0 := WitMsg.retypeN mn mu) hext slu_mem (rr_capSlotW lay1 (i := 53) (by norm_num) slu_v)

/-- **`S1aEntryState` at the Retype state** (module docstring). -/
theorem ut_entryState (Re bits KLv : U64 → Nat) (n : U64) :
    S1aEntryState bst AR1 (H1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv Re bits KLv n
      (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q (s2entK r mt sl uw Re bits) witExtra SLU SU :=
  s2c_entryState (c0 := WitMsg.retypeN mn mu) ut_decPre ut_sysPlace Re bits KLv n

/-- **The per-run prefix of an Untyped invocation at the Retype state** (module docstring). -/
theorem ut_pre (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN mn mu) wNow mt sl uw).machineState) (U : UtUw uw) :
    S1aPre bst AR1 SU a (S1aCapArm bst fun s c => UtArm bst s c) := by
  obtain ⟨a1, -, hp⟩ := s2_prefix (c0 := WitMsg.retypeN mn mu) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  refine hp (fun s2 a2 => S1aCapArm bst (fun s c => UtArm bst s c) s2 a2) ?_
  intro cptr h
  rw [s2_cap_reg (c0 := WitMsg.retypeN mn mu) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)] at h
  have e := ok_inj_ff h
  subst e
  exact ut_utArm U

/-- **The Retype state is satisfiable**: an entry state, the prefix and `UtArm` hold together for some parameters. -/
theorem ut_inputs (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA), UtUw uw ∧
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) witExtra SLU (witSuN mn mu r wNow mt sl uw) ∧
      UtArm bst (witSuN mn mu r wNow mt sl uw) 53#u64 ∧
      S1aPre bst AR1 (witSuN mn mu r wNow mt sl uw) a (S1aCapArm bst fun s c => UtArm bst s c) := by
  obtain ⟨uw0, U⟩ := utUw_ex
  obtain ⟨sl, -, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc (WitMsg.retypeN mn mu) wNow 0#u64 sl uw0).machineState
  exact ⟨r, 0#u64, sl, uw0, a, U, ut_entryState _ _ _ _, ut_utArm U, ut_pre O hsl hr a ha U⟩

end

end Fl4ProofsA64.P3.Wit
