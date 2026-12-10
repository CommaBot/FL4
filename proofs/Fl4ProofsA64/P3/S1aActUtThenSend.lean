import Fl4ProofsA64.P3.S1aActUtEp3Closed
import Fl4ProofsA64.P1.S1aActSendEEnt

/-!
P3 (aarch64, Wave 34 slot 4): **the witness's Retype, then a second syscall on the new endpoint** (`ut_retype_then_send`), at the level of states.

1. `Send` of `Untyped_Retype` from the witness state ends in `y` (`ut_exit_closed`).
2. User step: two saved-register writes of the root thread (`UserRegs`), `CAP := 1000` (the slot holding the new Endpoint cap) and `MSG_INFO := 0` (the empty message), giving `u`.
3. `NBSend` from `u`. The syscall writes `FAULT_IP` (state `f`), runs `update_timestamp` (it succeeds, giving `t`) and then `check_budget_restart`.
   * **Budget sufficient** (`check_budget_restart t = (true, t)`): the lookup finds the new cap, the decode restarts the thread and calls `send_ipc`, which finds the endpoint idle with no receiver and, not blocking,
     **returns without any write** (`(s1, a3)`); `handle_invocation` sets the thread `Running`. The syscall is `finish` of that state `X`, where the root thread is current and `Running` and the endpoint is still `FreshEp`.
   * **Budget insufficient** (`(false, t', a4)`): the syscall is `finish t' a4`; no lookup or send happens. Nothing else is said about `t'`.

**Which of the two branches the witness takes is not decided here**: it depends on what `update_timestamp` reads from the arch clock.
Not covered here: the state after the second `finish`; the run relation (`S1aRunG`: `ut_retype_send_run`, `S1aActUtSendRun`, for which the entry facts at `u` and `t` are also stated).

Premises: those of `ut_exit_closed` ([P] `Wit2.OpaqueWA`; [W] `OpaqueUtWA`; [W] `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`; the witness arch clock `WClock`). The two budget cases are antecedents inside the conclusion. No [S]. New file only.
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
  have ha : Aligned (stA t) := by rw [stA_eq]; exact field_aligned ht (by simp) (by simp)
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
  have hN1 : NodePlaced bst T (bL.wr s (stA t) v) (bL.cpu (bL.wr s (stA t) v)) := by rw [LawfulStore.cpu_wr]; exact hN.ksb (bL.ksb_wr _ _ _)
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
  have idle : (0#u64 : U64) &&& 3#u64 = obj.EP_IDLE := by unfold obj.EP_IDLE; rfl
  have st : obj.Ep.state bst EP z = ok obj.EP_IDLE := by
    unfold obj.Ep.state obj.Ep.tail_state
    rw [off]
    simp only [lift, bind_ok, bL.read_eq, h, idle]
  unfold endpoint.send_ipc
  rw [st, bind_ok, ite_eq_left rfl]
  simp

theorem ut_regVal (r : U64) (hr : r.val < 37) : (Endp.regA RT r).val = RTb + 256 + 8 * r.val := by
  have m : (core.num.U64.wrapping_mul r 8#u64).val = r.val * 8 := by simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
  have g : layout.tcb.REGS.val = 256 := by simp
  unfold Endp.regA
  rw [wa_valm, wa_valm, vRT, m, g, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- A word above the state block and off the root TCB's saved registers and `STATE` word. -/
def UtOff (b : U64) : Prop :=
  KBn + 788736 ≤ b.val ∧ (b.val < RTb + 256 ∨ (RTb + 552 ≤ b.val ∧ b.val ≠ RTb + 3328))

set_option maxHeartbeats 8000000 in
/-- **Closed**: Retype, user step, `NBSend` on the new endpoint, by budget case (module docstring). -/
theorem ut_retype_then_send (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.retype wNow mt sl uw).machineState) :
    ∃ (a' : WA) (y u : BS),
      syscall.syscall bst AR1 (witSu r wNow mt sl uw) a fl4_abi.syscall.SysSend false = ok (false, y, a') ∧
      UserRegs bst (HK).tcbs y u ∧ bL.curW u = RT ∧
      bL.mem u (regWA RT layout.reg.CAP) = 1000#u64 ∧ msg.msg_info bst u RT = ok utEmptyInfo ∧
      FreshEp bst SL EP u ∧ bL.mem u (stA RT) = sched.TS_RUNNING ∧
      ∀ a2 : WA, ∃ (t : BS) (a3 : WA),
        sched.update_timestamp bst AR1 (bL.wr u (Endp.regA RT layout.reg.FAULT_IP)
          (core.num.U64.wrapping_sub (bL.mem u (regWA RT layout.reg.NEXT_IP)) 4#u64)) a2 = ok (t, a3) ∧
        bL.mem (bL.wr u (Endp.regA RT layout.reg.FAULT_IP) (core.num.U64.wrapping_sub (bL.mem u (regWA RT layout.reg.NEXT_IP)) 4#u64))
          (wa RT 3456#u64) = 0#u64 ∧
        bL.curW t = RT ∧ obj.Tcb.reg bst RT t layout.reg.CAP = ok 1000#u64 ∧ EpArm bst t 1000#u64 ∧
        (∀ (t' : BS) (a4 : WA), sched.check_budget_restart bst AR1 t a3 = ok (false, t', a4) →
          syscall.syscall bst AR1 u a2 fl4_abi.syscall.SysNBSend false =
            (do let (y2, a5) ← syscall.finish bst AR1 t' a4; ok (false, y2, a5))) ∧
        (sched.check_budget_restart bst AR1 t a3 = ok (true, t, a3) →
          ∃ s1 X : BS,
            sched.set_thread_state bst t RT sched.TS_RESTART = ok s1 ∧
            endpoint.send_ipc bst AR1 s1 a3 false false 0#u64 true true false RT EP = ok (s1, a3) ∧
            syscall.dispatch_syscall bst AR1 t a3 fl4_abi.syscall.SysNBSend = ok (X, a3) ∧
            syscall.syscall bst AR1 u a2 fl4_abi.syscall.SysNBSend false =
              (do let (y2, a4) ← syscall.finish bst AR1 X a3; ok (false, y2, a4)) ∧
            bL.curW X = RT ∧ bL.mem X (stA RT) = sched.TS_RUNNING ∧ FreshEp bst SL EP X) := by
  obtain ⟨-, -, a', -, y, -, -, -, esys, cury, sty, fly, fry, -, rooty, ky, cy⟩ := ut_exit_closed O OU U hsl hr a ha
  obtain ⟨_, _, _, D0⟩ := ut_chainK (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) 0#u64
  have q0 := D0.ch.blk.1.choose_spec.choose_spec
  have cur0 : bL.curW (witSu r wNow mt sl uw) = RT := curW2
  have hcT : RT ∈ (HK).tcbs := cur0 ▸ q0.curT
  have ht : TcbAddr RT := q0.tcbs _ hcT
  have kS : bL.ksb (witSu r wNow mt sl uw) = KB := rfl
  have cS : bL.cpu (witSu r wNow mt sl uw) = 0#u64 := cpu2
  have ky' : bL.ksb y = KB := ky.trans kS
  have cy' : bL.cpu y = 0#u64 := cy.trans cS
  have np : NodePlaced bst (HK).tcbs y (bL.cpu y) := by rw [cy]; exact (q0.nodes _ q0.cur).ksb ky
  have nodeV : ∀ o : U64, o.val < 4288 → (bL.nodeAt y (bL.cpu y) o).val = KBn + 223488 + o.val := fun o ho => by
    rw [nodeAt_val np ho]
    simp [LawfulStore.nodeBase, ky', cy']
  have fv : ∀ K : U64, K.val < 4096 → (wa RT K).val = RTb + K.val := fun K h => by rw [field_val ht h, vRT]
  -- the user step
  have capR : layout.reg.CAP.val = 0 := by simp
  have infoR : layout.reg.MSG_INFO.val = 1 := by simp
  have faultR : layout.reg.FAULT_IP.val = 34 := by simp
  have regAl : ∀ x : U64, x.val < 37 → Aligned (Endp.regA RT x) := fun x hx => by
    unfold Aligned; rw [ut_regVal x hx]; omega
  have aC := regAl layout.reg.CAP (by omega)
  have aI := regAl layout.reg.MSG_INFO (by omega)
  have aF := regAl layout.reg.FAULT_IP (by omega)
  set y1 : BS := bL.wr y (Endp.regA RT layout.reg.CAP) 1000#u64 with hy1
  set u : BS := bL.wr y1 (Endp.regA RT layout.reg.MSG_INFO) 0#u64 with hu
  have user : UserRegs bst (HK).tcbs y u :=
    UserRegs.step (UserRegs.step (UserRegs.refl y) hcT (r := layout.reg.CAP) (by omega) (ut_set_regA y RT _ 1000#u64))
      hcT (r := layout.reg.MSG_INFO) (by omega) (ut_set_regA y1 RT _ 0#u64)
  set f : BS := bL.wr u (Endp.regA RT layout.reg.FAULT_IP)
    (core.num.U64.wrapping_sub (bL.mem u (regWA RT layout.reg.NEXT_IP)) 4#u64) with hf
  have wu : WritesIn bst y u (fun b => b = Endp.regA RT layout.reg.CAP ∨ b = Endp.regA RT layout.reg.MSG_INFO) := (writesIn_wr aC).trans (writesIn_wr aI)
  have wf : WritesIn bst u f (fun b => b = Endp.regA RT layout.reg.FAULT_IP) := writesIn_wr aF
  have capU : bL.mem u (regWA RT layout.reg.CAP) = 1000#u64 := by
    change bL.mem u (Endp.regA RT layout.reg.CAP) = 1000#u64
    rw [hu, LawfulStore.mem_wr_off aI aC (fun e => ?_), hy1, LawfulStore.mem_wr_on aC]
    have h := congrArg UScalar.val e
    rw [ut_regVal _ (by omega), ut_regVal _ (by omega)] at h
    omega
  have infoU : bL.mem u (regWA RT layout.reg.MSG_INFO) = 0#u64 := by
    change bL.mem u (Endp.regA RT layout.reg.MSG_INFO) = 0#u64
    rw [hu, LawfulStore.mem_wr_on aI]
  -- words off every write below
  have notReg : ∀ (b x : U64), UtOff b → x.val < 37 → b ≠ Endp.regA RT x := fun b x o hx e => by
    have h := congrArg UScalar.val e
    rw [ut_regVal x hx] at h
    unfold UtOff at o
    omega
  have notNode : ∀ (b o : U64), UtOff b → o.val < 4288 → b ≠ bL.nodeAt y (bL.cpu y) o := fun b o hb ho e => by
    have h := congrArg UScalar.val e
    rw [nodeV o ho] at h
    unfold UtOff at hb
    omega
  have offU : ∀ b, Aligned b → UtOff b → bL.mem u b = bL.mem y b := fun b al o => wu.mem_eq al fun h => h.elim (notReg b _ o (by omega)) (notReg b _ o (by omega))
  have offF : ∀ b, Aligned b → UtOff b → bL.mem f b = bL.mem y b := fun b al o => (wf.mem_eq al (notReg b _ o (by omega))).trans (offU b al o)
  have n0 : layout.node.CUR_THREAD.val = 0 := by simp
  have n16 : layout.node.SCHED_ACTION.val = 16 := by simp
  have n48 : layout.node.CUR_TIME.val = 48 := by simp
  have n40 : layout.node.CONSUMED.val = 40 := by simp
  have aN : Aligned (bL.nodeAt y (bL.cpu y) layout.node.CUR_THREAD) := nodeAt_aligned np (by omega) (by omega)
  have curReg : ∀ x : U64, x.val < 37 → bL.nodeAt y (bL.cpu y) layout.node.CUR_THREAD ≠ Endp.regA RT x := fun x hx e => by
    have h := congrArg UScalar.val e
    rw [nodeV _ (by omega), ut_regVal x hx] at h
    omega
  have kf : bL.ksb f = bL.ksb y := wf.1.trans wu.1
  have cf : bL.cpu f = bL.cpu y := wf.2.1.trans wu.2.1
  have curF : bL.mem f (bL.nodeAt y (bL.cpu y) layout.node.CUR_THREAD) = RT := by
    rw [wf.mem_eq aN (curReg _ (by omega)), wu.mem_eq aN fun h => h.elim (curReg _ (by omega)) (curReg _ (by omega))]
    exact cury
  have curAt : ∀ z : BS, bL.ksb z = bL.ksb y → bL.cpu z = bL.cpu y →
      bL.curW z = bL.mem z (bL.nodeAt y (bL.cpu y) layout.node.CUR_THREAD) := fun z k c => by
    unfold LawfulStore.curW
    rw [c, nodeAt_of_ksb k]
  have curu : bL.curW u = RT := by
    rw [curAt u wu.1 wu.2.1, wu.mem_eq aN fun h => h.elim (curReg _ (by omega)) (curReg _ (by omega))]
    exact cury
  -- the words of the new cap, the endpoint, the root CNode cap and the flags
  have vSL : (SL).val = RRb + 32 * 1000 := bwv_val (by omega)
  have vEP : (EP).val = UTb := bwv_val (by norm_num)
  have vSL8 : (wa SL 8#u64).val = RRb + 32 * 1000 + 8 := by rw [wa_valm, vSL]; simp
  have vEP8 : (wa EP 8#u64).val = UTb + 8 := by rw [wa_valm, vEP]; simp
  have oSL : Aligned SL ∧ UtOff SL := ⟨by unfold Aligned; rw [vSL], by unfold UtOff; rw [vSL]; omega⟩
  have oSL8 : Aligned (wa SL 8#u64) ∧ UtOff (wa SL 8#u64) := ⟨by unfold Aligned; rw [vSL8], by unfold UtOff; rw [vSL8]; omega⟩
  have oEP8 : Aligned (wa EP 8#u64) ∧ UtOff (wa EP 8#u64) := ⟨by unfold Aligned; rw [vEP8], by unfold UtOff; rw [vEP8]; omega⟩
  have inEP8 : InObj EP .ep (wa EP 8#u64) := by
    simp only [InObj, HKind.bits]
    rw [vEP8, vEP]
    omega
  have fresh : ∀ z : BS, (∀ b, Aligned b → UtOff b → bL.mem z b = bL.mem y b) → FreshEp bst SL EP z := by
    intro z k
    refine ⟨?_, fun b al inside => ?_⟩
    · have h := fry.1
      unfold capA at h ⊢
      rw [k _ oSL.1 oSL.2, k _ oSL8.1 oSL8.2]
      exact h
    · have o : UtOff b := by
        simp only [InObj, HKind.bits] at inside
        rw [vEP] at inside
        unfold UtOff
        omega
      rw [k b al o]
      exact fry.2 b al inside
  have v0 : (slotIdx RT 0#u64) = wa RT 0#u64 := by
    unfold slotIdx
    rw [show core.num.U64.wrapping_mul 0#u64 32#u64 = 0#u64 by rfl]
  have v8 : (wa (wa RT 0#u64) 8#u64) = wa RT 8#u64 := by
    refine UScalar.eq_of_val_eq ?_
    rw [wa_valm, fv 0#u64 (by simp), fv 8#u64 (by simp)]
    simp
  have rootAt : ∀ z : BS, (∀ b, Aligned b → UtOff b → bL.mem z b = bL.mem y b) →
      capA bst z (slotIdx RT 0#u64) = .CNode (bwv RRb) 13#u64 51#u64 0#u64 := by
    intro z k
    have h := rooty
    have o : ∀ K : U64, K.val < 256 → K.val % 8 = 0 → bL.mem z (wa RT K) = bL.mem y (wa RT K) := fun K h1 h2 =>
      k _ (field_aligned ht (by omega) h2) (by unfold UtOff; rw [fv K (by omega)]; omega)
    rw [v0] at h ⊢
    unfold capA at h ⊢
    rw [v8] at h ⊢
    rw [o 0#u64 (by simp) (by simp), o 8#u64 (by simp) (by simp)]
    exact h
  have flAt : ∀ z : BS, (∀ b, Aligned b → UtOff b → bL.mem z b = bL.mem y b) → bL.mem z (wa RT 3456#u64) = 0#u64 := by
    intro z k
    have e : (wa RT 3456#u64).val = RTb + 3456 := by rw [fv _ (by simp)]; simp
    rw [k _ (field_aligned ht (by simp) (by simp)) (by unfold UtOff; rw [e]; omega)]
    exact fly
  have stV : (stA RT).val = RTb + 3328 := by rw [stA_eq, fv _ (by simp)]; simp
  have stU : bL.mem u (stA RT) = sched.TS_RUNNING := by
    have al : Aligned (stA RT) := by rw [stA_eq]; exact field_aligned ht (by simp) (by simp)
    have ne : ∀ x : U64, x.val < 37 → stA RT ≠ Endp.regA RT x := fun x hx e => by
      have h := congrArg UScalar.val e
      rw [stV, ut_regVal x hx] at h
      omega
    exact (wu.mem_eq al fun h => h.elim (ne _ (by omega)) (ne _ (by omega))).trans sty
  refine ⟨a', y, u, esys, user, curu, capU, ut_emptyMsg u infoU, fresh u offU, stU, fun a2 => ?_⟩
  have npf : NodePlaced bst (HK).tcbs f (bL.cpu f) := by rw [cf]; exact np.ksb kf
  obtain ⟨⟨t, a3⟩, eut, wt⟩ := specEx (sched.update_timestamp.w (st := bst) Wit2.ar1_total f a2 npf)
  change WritesIn bst f t (PPW bst f) at wt
  -- `update_timestamp` writes only `WORK_UNITS`, `CUR_TIME` and `CONSUMED`
  have ppw : ∀ b, PPW bst f b → b.val = KBn + 40 ∨ b.val = KBn + 223536 ∨ b.val = KBn + 223528 := by
    intro b h
    have nA : ∀ o : U64, bL.nodeA f o = bL.nodeAt y (bL.cpu y) o := fun o => by
      unfold LawfulStore.nodeA; rw [cf, nodeAt_of_ksb kf]
    rcases h with h | h | h
    · left
      have w : layout.ks.WORK_UNITS.val = 40 := by simp
      rw [h, wa_valm, kf, ky', kbv, w]; norm_num
    · right; left; rw [h, nA, nodeV _ (by omega), n48]
    · right; right; rw [h, nA, nodeV _ (by omega), n40]
  have kt : bL.ksb t = bL.ksb y := wt.1.trans kf
  have ct : bL.cpu t = bL.cpu y := wt.2.1.trans cf
  have offT : ∀ b, Aligned b → UtOff b → bL.mem t b = bL.mem y b := fun b al o =>
    (wt.mem_eq al fun h => by
      have := ppw b h
      unfold UtOff at o
      omega).trans (offF b al o)
  have curT : bL.curW t = RT := by
    rw [curAt t kt ct]
    refine (wt.mem_eq aN fun h => ?_).trans curF
    have := ppw _ h
    rw [nodeV _ (by omega), n0] at this
    omega
  have regT : ∀ x : U64, x.val < 34 → bL.mem t (Endp.regA RT x) = bL.mem u (Endp.regA RT x) := fun x hx => by
    have al := regAl x (by omega)
    refine (wt.mem_eq al fun h => ?_).trans (wf.mem_eq al fun e => ?_)
    · have := ppw _ h
      rw [ut_regVal x (by omega)] at this
      omega
    · have h := congrArg UScalar.val e
      rw [ut_regVal x (by omega), ut_regVal _ (by omega)] at h
      omega
  have cap1000 : (1000#u64 : U64).val = 1000 := by simp
  have look := ut_lookupAny t (rootAt t offT) (cptr := 1000#u64) (by omega) (slot := SL) (by rw [vSL, cap1000])
  have cap : obj.Slot.cap bst SL t = ok (.Endpoint EP 0#u64 true true true true) := by rw [capA_eq, (fresh t offT).1]
  obtain ⟨buf, ebuf, -⟩ := specEx (P0.msg.lookup_ipc_buffer.p0 bst t false RT bL.total)
  have einfo : msg.msg_info bst t RT = ok utEmptyInfo := ut_emptyMsg t ((regT _ (by omega)).trans infoU)
  have creg : obj.Tcb.reg bst RT t layout.reg.CAP = ok 1000#u64 := by
    rw [tcb_reg_eqA]
    exact congrArg ok ((regT _ (by omega)).trans capU)
  have arm : EpArm bst t 1000#u64 :=
    ⟨{ slot := SL, bits_left := 0#u64 }, EP, 0#u64, true, true, true, buf, utEmptyInfo, ipc.NO_EXTRA_CAPS, by rw [curT]; exact look,
      cap, by rw [curT]; exact einfo, by rw [curT]; exact ebuf, by rw [curT]; exact ut_noExtra t buf⟩
  -- the syscall up to `budget_ok`
  have trap0 : ((0#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = false := by simp only [fl4_abi.consts.tcb_flag.TRAP_SYSCALLS]; rfl
  have mn : ¬ fl4_abi.syscall.SysNBSend < fl4_abi.syscall.SYSCALL_MIN := by simp [fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SYSCALL_MIN]
  have mx : ¬ fl4_abi.syscall.SysNBSend > fl4_abi.syscall.SYSCALL_MAX := by simp [fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SYSCALL_MAX]
  have pre : syscall.syscall bst AR1 u a2 fl4_abi.syscall.SysNBSend false =
      (do
        let (b, s2, a1) ← syscall.budget_ok bst AR1 f a2
        if b then do
          let (s3, a4) ← syscall.dispatch_syscall bst AR1 s2 a1 fl4_abi.syscall.SysNBSend
          let (s4, a5) ← syscall.finish bst AR1 s3 a4
          ok (false, s4, a5)
        else do
          let (s3, a4) ← syscall.finish bst AR1 s2 a1
          ok (false, s3, a4)) := by
    unfold syscall.syscall
    rw [cur_thread_ok, curu, bind_ok, tcb_reg_eqA, bind_ok]
    simp only [lift, bind_ok]
    rw [ut_set_regA, bind_ok, ← hf, flags_ok, bind_ok, flAt f offF]
    simp only [trap0, Bool.false_eq_true, ite_false, ite_eq_right mn, ite_eq_right mx]
  have bud : ∀ (b : Bool) (t' : BS) (a4 : WA), sched.check_budget_restart bst AR1 t a3 = ok (b, t', a4) →
      syscall.budget_ok bst AR1 f a2 = ok (b, t', a4) := fun b t' a4 h => by
    unfold syscall.budget_ok
    rw [eut, bind_ok]
    exact h
  refine ⟨t, a3, eut, flAt f offF, curT, creg, arm, fun t' a4 h => ?_, fun h => ?_⟩
  · rw [pre, bud _ _ _ h, bind_ok]
    simp only [uncurry_apply_pair, Bool.false_eq_true, ite_false]
  have npt : NodePlaced bst (HK).tcbs t (bL.cpu t) := by rw [ct]; exact np.ksb kt
  obtain ⟨s1, ests, w1, st1⟩ := specEx (ut_stsState t RT sched.TS_RESTART npt ht hcT)
  have k1 : bL.ksb s1 = bL.ksb y := w1.1.trans kt
  have c1 : bL.cpu s1 = bL.cpu y := w1.2.1.trans ct
  have nps : NodePlaced bst (HK).tcbs s1 (bL.cpu s1) := by rw [c1]; exact np.ksb k1
  obtain ⟨X, eX, wX, stX⟩ := specEx (ut_stsState s1 RT sched.TS_RUNNING nps ht hcT)
  have stsOff : ∀ (z z' : BS), bL.ksb z = bL.ksb y → bL.cpu z = bL.cpu y →
      WritesIn bst z z' (fun b => b = stA RT ∨ b = bL.nodeAt z (bL.cpu z) layout.node.SCHED_ACTION) →
      (∀ b, Aligned b → UtOff b → bL.mem z' b = bL.mem z b) ∧
      bL.mem z' (bL.nodeAt y (bL.cpu y) layout.node.CUR_THREAD) =
        bL.mem z (bL.nodeAt y (bL.cpu y) layout.node.CUR_THREAD) := by
    intro z z' k c w
    have na : bL.nodeAt z (bL.cpu z) layout.node.SCHED_ACTION = bL.nodeAt y (bL.cpu y) layout.node.SCHED_ACTION := by rw [c, nodeAt_of_ksb k]
    refine ⟨fun b al o => w.mem_eq al ?_, w.mem_eq aN ?_⟩
    · rintro (e | e)
      · have h := congrArg UScalar.val e
        rw [stV] at h
        unfold UtOff at o
        omega
      · exact notNode b _ o (by omega) (e.trans na)
    · rintro (e | e)
      · have h := congrArg UScalar.val e
        rw [stV, nodeV _ (by omega)] at h
        omega
      · have h := congrArg UScalar.val (e.trans na)
        rw [nodeV _ (by omega), nodeV _ (by omega)] at h
        omega
  have m1 := stsOff t s1 kt ct w1
  have mX := stsOff s1 X k1 c1 wX
  have off1 : ∀ b, Aligned b → UtOff b → bL.mem s1 b = bL.mem y b := fun b al o => (m1.1 b al o).trans (offT b al o)
  have offX : ∀ b, Aligned b → UtOff b → bL.mem X b = bL.mem y b := fun b al o => (mX.1 b al o).trans (off1 b al o)
  have kX : bL.ksb X = bL.ksb y := wX.1.trans k1
  have cX : bL.cpu X = bL.cpu y := wX.2.1.trans c1
  have curX : bL.curW X = RT := by
    rw [curAt X kX cX, mX.2, m1.2, ← curAt t kt ct]
    exact curT
  have send : endpoint.send_ipc bst AR1 s1 a3 false false 0#u64 true true false RT EP = ok (s1, a3) := ut_sendIdle s1 a3 ((off1 _ oEP8.1 oEP8.2).trans (fry.2 _ oEP8.1 inEP8))
  have elen : (if utEmptyInfo.length > msg.N_MSG_REGISTERS then
      if buf = 0#u64 then ok msg.N_MSG_REGISTERS else ok utEmptyInfo.length
      else ok utEmptyInfo.length) = ok 0#u64 := by
    have n : ¬ utEmptyInfo.length > msg.N_MSG_REGISTERS := by
      have h : msg.N_MSG_REGISTERS.val = 4 := by simp
      unfold utEmptyInfo
      scalar_tac
    rw [ite_eq_right n]
    rfl
  have edec : syscall.decode_invocation bst AR1 t a3 utEmptyInfo.label 0#u64 SL
      (.Endpoint EP 0#u64 true true true true) false false false false buf ipc.NO_EXTRA_CAPS =
      ok (.Ok (), s1, a3) := by
    unfold syscall.decode_invocation
    rw [cur_thread_ok, curT, bind_ok]
    simp only [↓reduceIte]
    rw [ests, bind_ok, send, bind_ok]
    simp only [uncurry_apply_pair]
  have state : obj.Tcb.state bst RT s1 = ok sched.TS_RESTART := by
    obtain ⟨i, ei, hi⟩ := specEx (obj.Tcb.state.spec (st := bst) s1 RT)
    rw [ei, hi, st1]
  have hand : syscall.handle_invocation bst AR1 t a3 false false false false 1000#u64 = ok (.Ok (), X, a3) := by
    unfold syscall.handle_invocation
    rw [cur_thread_ok, curT, bind_ok, einfo, bind_ok, look, bind_ok]
    dsimp only
    rw [cap, bind_ok, ebuf, bind_ok, ut_noExtra t buf, bind_ok]
    dsimp only
    rw [elen, bind_ok, edec, bind_ok]
    simp only [uncurry_apply_pair]
    rw [state, bind_ok]
    simp only [ite_true, Bool.false_eq_true, ite_false, bind_ok]
    rw [eX, bind_ok]
  have dsp : syscall.dispatch_syscall bst AR1 t a3 fl4_abi.syscall.SysNBSend = ok (X, a3) := by
    have n1 : fl4_abi.syscall.SysNBSend ≠ fl4_abi.syscall.SysSend := by simp [fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysSend]
    unfold syscall.dispatch_syscall
    rw [cur_thread_ok, curT, bind_ok, creg, bind_ok, tcb_reg_eqA, bind_ok, ite_eq_right n1, ite_eq_left rfl, hand, bind_ok]
    have e : syscall.after_invocation bst AR1 X a3 (core.result.Result.Ok ()) = ok (true, X, a3) := rfl
    show (syscall.after_invocation bst AR1 X a3 (core.result.Result.Ok ()) >>= fun x => ok (x.2.1, x.2.2)) = ok (X, a3)
    rw [e]
    simp only [bind_tc_ok]
  refine ⟨s1, X, ests, send, dsp, ?_, curX, stX, fresh X offX⟩
  rw [pre, bud _ _ _ h, bind_ok]
  simp only [uncurry_apply_pair, ite_true]
  rw [dsp, bind_ok]
  simp only [uncurry_apply_pair]

end

end Fl4ProofsA64.P3.Wit
