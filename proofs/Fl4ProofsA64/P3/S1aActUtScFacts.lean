import Fl4ProofsA64.P3.S1aActUtExitSc2
import Fl4ProofsA64.P3.S1aActUtPreFi
import Fl4ProofsA64.P1.QueueReset

/-!
P3 (aarch64, Wave 36 slot 1): **the explicit decode parameters of the SC Retype witness, and the facts they give** (`sc_args6`, `sc_decode_params`; step (a) of the closed witness's write set).

The decode of the witness's Retype message reads the six arguments `[5, 7, 0, 0, 1000, 1]`, the root CNode cap in the first extra slot, and ends in the retype `untyped.retype … false UTb 5 7 RRb 1000 1 false`. These lemmas state every datum `untyped.decode.okR0` needs at `witSuN 5 7`
(the arguments, the object size, the destination CNode, the empty destination, the aligned base) so the retype's word-level frame and free index (`untyped.retype.factsR0`) are stated at explicit values.

Premises: [W] `UtUw uw`. No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

variable {r mt sl : U64} {uw : U64 → U64}

local notation "SU" => witSuN 5#u64 7#u64 r wNow mt sl uw
local notation "RT" => (bwv RTb)
local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}

/-- **The six message arguments of the SC Retype**: `[5, 7, 0, 0, 1000, 1]`. -/
theorem sc_args6 (U : UtUw uw) :
    msg.syscall_arg bst SU RT (bwv IPb) 0#u64 = ok 5#u64 ∧ msg.syscall_arg bst SU RT (bwv IPb) 1#u64 = ok 7#u64 ∧
    msg.syscall_arg bst SU RT (bwv IPb) 2#u64 = ok 0#u64 ∧ msg.syscall_arg bst SU RT (bwv IPb) 3#u64 = ok 0#u64 ∧
    msg.syscall_arg bst SU RT (bwv IPb) 4#u64 = ok 1000#u64 ∧ msg.syscall_arg bst SU RT (bwv IPb) 5#u64 = ok 1#u64 := by
  have arg : ∀ (i k : U64), i.val < 4 → msg.msg_register i = ok k → k.val < 6 →
      msg.syscall_arg bst SU RT (bwv IPb) i = ok (witRtW (WitMsg.retypeN 5#u64 7#u64) (256 + 8 * k.val)) := fun i k hi e hk => by
    unfold msg.syscall_arg
    have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
    rw [n, if_pos (by scalar_tac), e, bind_ok, regW2 (c0 := WitMsg.retypeN 5#u64 7#u64) k hk]
  have ne : (bwv IPb) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vIP] at this
    simp at this
  have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [arg 0#u64 2#u64 (by simp) (by simp [msg.msg_register, layout.reg.X2]) (by simp)]
    simp [witRtW, WitMsg.retypeN]
  · rw [arg 1#u64 3#u64 (by simp) (by simp [msg.msg_register, layout.reg.X3]) (by simp)]
    simp [witRtW, WitMsg.retypeN]
  · rw [arg 2#u64 4#u64 (by simp) (by simp [msg.msg_register, layout.reg.X4]) (by simp)]
    simp [witRtW, WitMsg.retypeN]
  · rw [arg 3#u64 5#u64 (by simp) (by simp [msg.msg_register, layout.reg.X5]) (by simp)]
    simp [witRtW, WitMsg.retypeN]
  · have v : (bwv (IPb + 40)).val = IPb + 40 := bwv_val (by omega)
    unfold msg.syscall_arg
    rw [n, if_neg (by scalar_tac), if_pos (by simpa using ne)]
    simp only [lift, bind_ok]
    rw [show core.num.U64.wrapping_add 4#u64 1#u64 = 5#u64 from rfl,
      bufGet (c0 := WitMsg.retypeN 5#u64 7#u64) (k := 5#u64) (b := bwv (IPb + 40)) (by simp) (by rw [v]; simp), U.off _ v]
  · have v : (bwv (IPb + 48)).val = IPb + 48 := bwv_val (by omega)
    unfold msg.syscall_arg
    rw [n, if_neg (by scalar_tac), if_pos (by simpa using ne)]
    simp only [lift, bind_ok]
    rw [show core.num.U64.wrapping_add 5#u64 1#u64 = 6#u64 from rfl,
      bufGet (c0 := WitMsg.retypeN 5#u64 7#u64) (k := 6#u64) (b := bwv (IPb + 48)) (by simp) (by rw [v]; simp), U.win _ v]

/-- **`retype_dest` on a root CNode cap, at explicit parameters**: with depth `0`, the root slot holding `CNode dest radix _ _`, offset `off` inside the node, a window `1 ≤ win ≤ 256` that fits, the call returns `Ok dest`. -/
theorem retype_dest_okCn {S : Type _} {st : machine.Store S} {s : S} {x : obj.Slot} {idx off win dest radix g b : U64}
    (hc : obj.Slot.cap st x s = ok (.CNode dest radix g b)) (hr : radix.val < 64)
    (h1 : off.val < 2 ^ radix.val) (h2 : 1 ≤ win.val) (h3 : win.val ≤ 256) (h4 : off.val + win.val ≤ 2 ^ radix.val) :
    untyped.retype_dest st s x idx 0#u64 off win = ok (core.result.Result.Ok dest) := by
  obtain ⟨ns, hns, hv⟩ := Fl4ProofsA64.P1.spec_exists_u (Fl4ProofsA64.P1.shl1_val hr)
  have hn : ns.val ≤ 2 ^ 63 := by rw [hv]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hs1 : (core.num.U64.wrapping_sub ns 1#u64).val = ns.val - 1 := by
    have : 1 ≤ ns.val := by rw [hv]; exact Nat.one_le_two_pow
    simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
  have hso : (core.num.U64.wrapping_sub ns off).val = ns.val - off.val := by
    simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
  have hL : untyped.RETYPE_FAN_OUT_LIMIT.val = 256 := by unfold untyped.RETYPE_FAN_OUT_LIMIT; rfl
  have key : (do
      let node_size ← (1#u64 <<< (radix &&& 63#u64) : Result U64)
      if off > core.num.U64.wrapping_sub node_size 1#u64 then
        error.range U64 0#u64 (core.num.U64.wrapping_sub node_size 1#u64)
      else
        if win < 1#u64 then error.range U64 1#u64 untyped.RETYPE_FAN_OUT_LIMIT
        else
          if win > untyped.RETYPE_FAN_OUT_LIMIT then error.range U64 1#u64 untyped.RETYPE_FAN_OUT_LIMIT
          else
            if win > core.num.U64.wrapping_sub node_size off then
              error.range U64 1#u64 (core.num.U64.wrapping_sub node_size off)
            else ok (core.result.Result.Ok dest) : Result (core.result.Result U64 error.Exc)) =
      ok (core.result.Result.Ok dest) := by
    rw [hns, bind_ok]
    rw [if_neg (by intro h; have : (core.num.U64.wrapping_sub ns 1#u64).val < off.val := h; omega),
      if_neg (by intro h; have : win.val < (1#u64).val := h; simp at this; omega),
      if_neg (by intro h; have : untyped.RETYPE_FAN_OUT_LIMIT.val < win.val := h; omega),
      if_neg (by intro h; have : (core.num.U64.wrapping_sub ns off).val < win.val := h; omega)]
  unfold untyped.retype_dest
  rw [if_pos rfl, hc]
  simp only [bind_ok, untyped.cnode_of, lift]
  exact key

/-- **The destination: root CNode slot `2` is the root CNode cap, so `retype_dest` returns the root CNode.** -/
theorem sc_dest : untyped.retype_dest bst SU (bwv (RRb + 64)) 0#u64 0#u64 1000#u64 1#u64 =
    ok (core.result.Result.Ok (bwv RRb)) := by
  have v2 : (bwv (RRb + 64)).val = RRb + 64 := bwv_val (by omega)
  have hcn : obj.Slot.cap bst (bwv (RRb + 64)) SU = ok (.CNode (bwv RRb) 13#u64 51#u64 0#u64) := by
    refine (capA_eq _ _).trans (congrArg ok ?_)
    rw [capS2_rs (c0 := WitMsg.retypeN 5#u64 7#u64) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) (i := 2) (by norm_num)
      (by rw [v2])]
    rfl
  exact retype_dest_okCn hcn (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The invoking thread**: `cur_thread` of the witness state is the root thread. -/
theorem sc_cur : sched.cur_thread bst SU = ok RT := by
  rw [cur_thread_ok]
  exact congrArg ok curW2

/-- **The object size**: `retype_size 5 7` (a SchedContext of size bits `7`) is `Ok 7`. -/
theorem sc_ers : untyped.retype_size 5#u64 7#u64 = ok (core.result.Result.Ok 7#u64) := by
  simp (config := { decide := true }) [untyped.retype_size, objects.object_size]
  have hsc : (5#u64 = fl4_abi.consts.object.SchedContext) := by unfold fl4_abi.consts.object.SchedContext; rfl
  rw [if_pos hsc]
  simp only [bind_ok]
  rw [if_neg (by decide)]

/-- **The first extra capability slot**: the root CNode cap's slot `RRb + 64`, nonzero. -/
theorem sc_hx : Aeneas.Std.Array.index_usize witExtra 0#usize = ok (bwv (RRb + 64)) := by
  first | rfl | simp [witExtra, Aeneas.Std.Array.index_usize, Aeneas.Std.Array.make]

theorem sc_hx0 : (bwv (RRb + 64) : U64) ≠ 0#u64 := fun h => by
  have := congrArg UScalar.val h
  rw [bwv_val (by omega)] at this
  simp at this

/-- **The free-space arithmetic of the Untyped `2^20`**: `1 << 20 = 1048576`, `1048576 >> 7 = 8192` (window `1` fits). -/
theorem sc_e2 : (1#u64 <<< (20#u64 &&& 63#u64) : Result U64) = ok 1048576#u64 := by rfl

theorem sc_e4 : (core.num.U64.wrapping_sub 1048576#u64 0#u64 >>> (7#u64 &&& 63#u64) : Result U64) = ok 8192#u64 := by rfl

theorem sc_hwin : (1#u64 : U64).val ≤ (8192#u64 : U64).val := by decide

/-- **The aligned base**: `UTb` is `2^7`-aligned, so the object starts at `UTb`. -/
theorem sc_eal : untyped.align_up (core.num.U64.wrapping_add (bwv UTb) 0#u64) 7#u64 = ok (bwv UTb) := by
  have e7 : (1#u64 <<< (7#u64 &&& 63#u64) : Result U64) = ok 128#u64 := by rfl
  unfold untyped.align_up
  simp only [lift, bind_ok]
  rw [e7]
  simp only [bind_ok]
  rfl

/-- **The SC Retype's decode, at explicit parameters: its end state `q`, the retype's word-level frame, and the source's new free index `128`.** The decode of the witness (`ut_exitSc`'s `hdec`: the same equation, so the same `q`) runs `untyped.retype … false UTb 5 7 RRb 1000 1 false` from `s2` (the restart); its frame is `RFw'` at the explicit values and the source slot `53` holds `Untyped UTb 20 nfi false` with `nfi = 128`.
Premises (evaluations at the literal state `SU`, each a closed fact): `ere` (the destination slot `1000` is empty), `ern` (slot `53` has no CDT child), `hst` (the restart), `hc` (slot `53`'s cap at `s2`). -/
theorem ut_scFacts (U : UtUw uw) (a1 : WA) {s2 : BS}
    (ere : untyped.ensure_empty_slots bst SU (bwv RRb) 1000#u64 (core.num.U64.wrapping_add 1000#u64 1#u64) =
      ok (core.result.Result.Ok ()))
    (ern : cdt.ensure_no_children bst SU (bwv (RRb + 32 * 53)) = ok (core.result.Result.Ok ()))
    (hst : sched.set_thread_state bst SU RT sched.TS_RESTART = ok s2)
    (hc : obj.Slot.cap bst (bwv (RRb + 32 * 53)) s2 = ok (.Untyped (bwv UTb) 20#u64 0#u64 false)) :
    ∃ (q : BS) (ad : WA),
      untyped.decode bst AR1 SU a1 1#u64 6#u64 (bwv (RRb + 32 * 53)) (.Untyped (bwv UTb) 20#u64 0#u64 false)
        (bwv IPb) witExtra = ok (core.result.Result.Ok (), q, ad) ∧
      WritesIn bst s2 q (RFw' bst HK s2 (WKA 5#u64) (bwv (RRb + 32 * 53)) (nxA bst s2 (bwv (RRb + 32 * 53)))
        (bwv UTb) (zA (5#u64).val 7#u64) (djA (bwv RRb) 1000#u64) (1#u64).val) ∧
      ∃ nfi : U64, nfi.val = 128 ∧ capA bst q (bwv (RRb + 32 * 53)) = .Untyped (bwv UTb) 20#u64 nfi false := by
  obtain ⟨_, _, _, D⟩ := ut_chainK (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) 0#u64
  have P := ut_sysPlaceK (mn := 5#u64) (mu := 7#u64) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have Dp := ut_decPreK (mn := 5#u64) (mu := 7#u64) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have source : obj.Slot.cap bst (bwv (RRb + 32 * 53)) SU = ok (.Untyped (bwv UTb) 20#u64 0#u64 false) :=
    (capA_eq _ _).trans (congrArg ok wit_capU)
  have e : sched.set_thread_state bst SU (bL.curW SU) sched.TS_RESTART = ok s2 := by rw [curW2]; exact hst
  obtain ⟨a0, a1', a2, a3, a4, a5⟩ := sc_args6 (r := r) (mt := mt) (sl := sl) U
  have args : UtArgs bst SU witExtra (bwv (RRb + 32 * 53)) (bwv UTb) 20#u64 0#u64 false true (bwv UTb) 5#u64 7#u64
      (bwv RRb) 1000#u64 1#u64 :=
    ⟨bwv (RRb + 64), by simp [witExtra], sc_hx0, 0#u64, 0#u64, 7#u64, sc_ers, by decide, sc_dest, ere,
      ⟨fun _ => ⟨(), ern⟩, fun _ => rfl⟩, by simpa using sc_eal, ⟨_, _, sc_e2, by simpa using sc_e4, sc_hwin⟩, fun h => nomatch h⟩
  have hnv : (5#u64 : U64) ≠ fl4_abi.consts.object.ArmVcpu := by
    first | decide | (unfold fl4_abi.consts.object.ArmVcpu; decide)
  have hns : (5#u64 : U64) ≠ fl4_abi.consts.object.ArmStage2VSpace := by
    first | decide | (unfold fl4_abi.consts.object.ArmStage2VSpace; decide)
  have hlbl : (1#u64 : U64) = fl4_abi.label.UntypedRetype := by
    first | rfl | (unfold fl4_abi.label.UntypedRetype; rfl)
  obtain ⟨q, ad, run, dec⟩ := untyped.decode.okR0 (st := bst) (s := SU) (extra := witExtra) Wit2.ar1_total a1 1#u64 6#u64 (bwv IPb)
    hlbl (by decide) sc_hx sc_hx0 sc_cur a0 a1' a2 a3 a4 a5 hnv hns sc_ers (by decide) sc_dest ere ern sc_e2
    (by simpa using sc_e4) (by simpa using sc_hwin) (by simpa using sc_eal) hst hc
  obtain ⟨W, nfi, hnfi, hcap⟩ := untyped.retype.factsR0 Wit2.ar1_total Dp P D.ch.sys source e args run
  refine ⟨q, ad, dec, W, nfi, ?_, hcap⟩
  have hz : zA (5#u64).val 7#u64 = 7#u64 := by first | rfl | (simp [zA]) | (unfold zA; simp)
  have e1 : (1#u64 : U64).val = 1 := rfl
  have e7 : (7#u64 : U64).val = 7 := rfl
  rw [hnfi, hz, e1, e7]
  omega

end

end Fl4ProofsA64.P3.Wit
