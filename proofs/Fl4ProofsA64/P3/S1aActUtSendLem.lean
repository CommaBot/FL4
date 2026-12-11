import Fl4ProofsA64.P3.S1aActUtEp3Closed
import Fl4ProofsA64.P1.S1aActSendEEnt

/-!
P3 (aarch64, Wave 35 slot 1): **helper lemmas of `ut_retype_then_send`** (split out of `P3/S1aActUtThenSend` to keep both files under 450 lines; the names,
the namespace and the statements are unchanged).

`utEmptyInfo` (the empty message info), `ut_stsState` (`set_thread_state` leaves `v` in the `STATE` word and writes at most that word and `SCHED_ACTION`),
`ut_emptyMsg`, `ut_noExtra` (no extra caps for the empty message), `ut_sendIdle` (a non-blocking send on an idle endpoint writes nothing), `ut_regVal`
(address of a saved register) and `UtOff` (a word above the state block and off the root TCB's saved registers and `STATE` word).

Premises: none beyond the hypotheses of each lemma. No [S]/[J]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts Fl4ProofsA64.P2.PathObl

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}
local notation "RT" => (bwv RTb)
local notation "SL" => (bwv (RRb + 32 * 1000))
local notation "EP" => (bwv UTb)
local notation "wa" => core.num.U64.wrapping_add

/-- The message info of the empty message (the word `0`). -/
def utEmptyInfo : msginfo.MessageInfo := { label := 0#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 0#u64 }

/-- **`set_thread_state t v`** leaves `v` in `t`'s `STATE` word, and writes at most that word and `SCHED_ACTION`. -/
theorem ut_stsState {T : Set U64} (s : BS) (t v : U64) (hN : NodePlaced bst T s (bL.cpu s)) (ht : TcbAddr t) (hm : t ∈ T) :
    sched.set_thread_state bst s t v ⦃ s' =>
      WritesIn bst s s' (fun b => b = stA t ∨ b = bL.nodeAt s (bL.cpu s) layout.node.SCHED_ACTION) ∧
      bL.mem s' (stA t) = v ⦄ := by
  have ha : Aligned (stA t) := by
    rw [stA_eq]
    exact field_aligned ht (by simp) (by simp)
  have h16 : layout.node.SCHED_ACTION.val < 4288 := by simp
  have h8 : layout.node.SCHED_ACTION.val % 8 = 0 := by simp
  have ne : stA t ≠ bL.nodeAt s (bL.cpu s) layout.node.SCHED_ACTION := fun e => by
    rw [stA_eq] at e
    exact node_ne_field hN h16 hm ht (by simp) e.symm
  have fine := sts_fine (st := bst) (T := T) s t v hN ht
  unfold sched.set_thread_state at fine ⊢
  refine WP.spec_and fine ?_
  refine WP.spec_bind (obj.Tcb.set_state.spec s t v) fun s1 e1 => ?_
  subst e1
  have v1 : bL.mem (bL.wr s (stA t) v) (stA t) = v := LawfulStore.mem_wr_on ha
  have hN1 : NodePlaced bst T (bL.wr s (stA t) v) (bL.cpu (bL.wr s (stA t) v)) := by
    rw [LawfulStore.cpu_wr]
    exact hN.ksb (bL.ksb_wr _ _ _)
  unfold sched.schedule_tcb
  refine WP.spec_bind (sched.cur_thread.spec _) fun t1 _ => ?_
  refine WP.spec_bind (tcb_eq.blk t t1) fun b _ => ?_
  split
  · refine WP.spec_bind (sched.action.spec _) fun i _ => ?_
    split
    · refine WP.spec_bind (sched.is_schedulable.spec _ t) fun b1 _ => ?_
      split
      · exact (WP.spec_ok _).2 v1
      · refine WP.spec_mono (sched.set_action.spec _ _) fun s' e => ?_
        subst e
        refine (LawfulStore.mem_wr_off (nodeAt_aligned hN1 h16 h8) ha ?_).trans v1
        rw [LawfulStore.cpu_wr, nodeAt_of_ksb (bL.ksb_wr _ _ _)]
        exact ne
    · exact (WP.spec_ok _).2 v1
  · exact (WP.spec_ok _).2 v1

theorem ut_emptyMsg (z : BS) (h : bL.mem z (regWA RT layout.reg.MSG_INFO) = 0#u64) :
    msg.msg_info bst z RT = ok utEmptyInfo := by
  have s12 : (0#u64 : U64) >>> 12#i32 = ok 0#u64 := by rfl
  have s9 : (0#u64 : U64) >>> 9#i32 = ok 0#u64 := by rfl
  have s7 : (0#u64 : U64) >>> 7#i32 = ok 0#u64 := by rfl
  have m7 : (0#u64 : U64) &&& 7#u64 = 0#u64 := by rfl
  have m3 : (0#u64 : U64) &&& 3#u64 = 0#u64 := by rfl
  have m127 : (0#u64 : U64) &&& 127#u64 = 0#u64 := by rfl
  have le : ¬ (0#u64 : U64) > fl4_abi.consts.MSG_MAX_LENGTH := by simp [fl4_abi.consts.MSG_MAX_LENGTH]
  unfold msg.msg_info
  rw [tcb_reg_eqA, h, bind_ok]
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  rw [s12, bind_ok, s9, bind_ok]
  simp only [lift, bind_ok]
  rw [s7, bind_ok]
  simp only [bind_ok, m7, m3, m127]
  rw [ite_eq_right le]
  rfl

theorem ut_noExtra (z : BS) (buf : U64) :
    ipc.lookup_extra_caps bst z RT buf utEmptyInfo = ok (.Ok ipc.NO_EXTRA_CAPS) := by
  have b0 : ipc.lookup_extra_caps_loop.body bst z RT buf 0#u64 ipc.NO_EXTRA_CAPS 0#u64 =
      ok (ControlFlow.done (.Ok ipc.NO_EXTRA_CAPS)) := by
    unfold ipc.lookup_extra_caps_loop.body
    rw [ite_eq_right (by simp)]
  unfold ipc.lookup_extra_caps utEmptyInfo
  by_cases e : buf = 0#u64
  · rw [ite_eq_left e]
  · rw [ite_eq_right e]
    unfold ipc.lookup_extra_caps_loop
    rw [loop.eq_def]
    simp only [b0, bind_ok]

/-- **A non-blocking send on an idle endpoint** returns with nothing written. -/
theorem ut_sendIdle (z : BS) (a : WA) (h : bL.mem z (wa EP 8#u64) = 0#u64) :
    endpoint.send_ipc bst AR1 z a false false 0#u64 true true false RT EP = ok (z, a) := by
  have off : layout.ep.TAIL_STATE = 8#u64 := UScalar.eq_of_val_eq (by simp)
  have idle : (0#u64 : U64) &&& 3#u64 = obj.EP_IDLE := by
    unfold obj.EP_IDLE
    rfl
  have st : obj.Ep.state bst EP z = ok obj.EP_IDLE := by
    unfold obj.Ep.state obj.Ep.tail_state
    rw [off]
    simp only [lift, bind_ok, bL.read_eq, h, idle]
  unfold endpoint.send_ipc
  rw [st, bind_ok, ite_eq_left rfl]
  simp

theorem ut_regVal (r : U64) (hr : r.val < 37) : (Endp.regA RT r).val = RTb + 256 + 8 * r.val := by
  have m : (core.num.U64.wrapping_mul r 8#u64).val = r.val * 8 := by
    simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  have g : layout.tcb.REGS.val = 256 := by simp
  unfold Endp.regA
  rw [wa_valm, wa_valm, vRT, m, g, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- A word above the state block and off the root TCB's saved registers and `STATE` word. -/
def UtOff (b : U64) : Prop :=
  KBn + 788736 ≤ b.val ∧ (b.val < RTb + 256 ∨ (RTb + 552 ≤ b.val ∧ b.val ≠ RTb + 3328))

end

end Fl4ProofsA64.P3.Wit
