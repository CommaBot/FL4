import Fl4ProofsA64.P3.S1aSendWake
import Fl4ProofsA64.P1.S1aTcbSendSkel
import Fl4ProofsA64.P1.S1aSchedWrRegs
import Fl4ProofsA64.P1.QueueRestart
import Fl4ProofsA64.P1.S1aSchedYieldEnt

/-!
P3 (aarch64, W36 slot 5): **`dispatch_syscall` of a short `Send` to the one receiver waiting on an endpoint** (c3, mainline step 11).
The sender `t` is current; `dispatch_syscall.sendWake` gives the state: `t` is `Restart` while `send_ipc` runs (`endpoint.send_ipc.wake`), then `Running` again,
and the scheduler action is the receiver `r`.

Premises: hypotheses only. The word facts are at `s2`, the state with `t`'s state word set to `Restart`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4SpecA64

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {A : Type} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add

/-- A saved register of `r` is a word of the TCB `r`. -/
theorem regA_field {r i : U64} (hr : TcbAddr r) (hi : i.val < 37) : ∃ K : U64, K.val < 4096 ∧ Endp.regA r i = wa r K := by
  have kv : (wa 256#u64 (core.num.U64.wrapping_mul i 8#u64)).val = 256 + 8 * i.val := by
    have hs : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
    rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq]
    have h1 : (256#u64 : U64).val = 256 := rfl
    have h2 : (8#u64 : U64).val = 8 := rfl
    simp only [h1, h2, U64.size_def, U64.numBits, hs]
    omega
  have hK : (wa 256#u64 (core.num.U64.wrapping_mul i 8#u64)).val < 4096 := by rw [kv]; omega
  exact ⟨_, hK, UScalar.eq_of_val_eq (by rw [regA_val hr hi, field_val hr hK, kv]; omega)⟩

/-- Two different TCBs share no word. -/
theorem regA_ne_field {r t i K : U64} (hr : TcbAddr r) (ht : TcbAddr t) (hne : t ≠ r) (hi : i.val < 37) (hK : K.val < 4096) :
    wa t K ≠ Endp.regA r i := by
  obtain ⟨K', hK', e⟩ := regA_field hr hi
  rw [e]
  exact fun h => tcb_fields_ne ht hr hne hK hK' (congrArg UScalar.val h)

set_option maxHeartbeats 8000000 in
/-- **The value of `dispatch_syscall SysSend` on a waited-on endpoint** (module docstring). -/
theorem syscall.dispatch_syscall.sendWake {x s2 : S} (a : A) {e r t osc c cptr bl slot lb n w bd rb : U64} {rv cg cgr : Bool}
    (hP : TcbPlaced T) (htT : t ∈ T) (hrT : r ∈ T) (hne : t ≠ r) (hn : n.val ≤ 4)
    (hs2 : s2 = L.wr x (stA t) sched.TS_RESTART)
    -- the entry reads
    (hcur : L.curW x = t) (hcap : obj.Tcb.reg st t x layout.reg.CAP = ok cptr)
    (hmi : msg.msg_info st x t = ok { label := lb, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n })
    (hlk : cspace.lookup_slot st x t cptr = ok (.Ok { slot := slot, bits_left := bl }))
    (hc : obj.Slot.cap st slot x = ok (.Endpoint e bd true rv cg cgr))
    (hbuf : msg.lookup_ipc_buffer st x false t = ok 0#u64)
    -- the sender
    (hcur2 : L.curW s2 = t) (hact2 : L.actionW s2 = sched.ACTION_RESUME_CURRENT)
    (hsc2 : L.mem s2 (scA t) = c) (hc0 : c ≠ 0#u64) (hrm2 : L.rmax s2 c ≠ 0#u64)
    (hq2 : L.mem s2 (inqA t) &&& sched.Q_RELEASE = 0#u64)
    -- the endpoint and the receiver
    (hE : EpPlaced T e) (hN : NodePlaced st T s2 (L.cpu s2)) (hW : EpWaiter st e r s2)
    (hrb : msg.lookup_ipc_buffer st
      (L.wr (L.wr (L.wr (L.wr s2 (nextA .Ep r) 0#u64) (prevA .Ep r) 0#u64) (epHeadA e) 0#u64) (epTSA e) 0#u64) true r = ok rb)
    (hsb : msg.lookup_ipc_buffer st
      (L.wr (L.wr (L.wr (L.wr s2 (nextA .Ep r) 0#u64) (prevA .Ep r) 0#u64) (epHeadA e) 0#u64) (epTSA e) 0#u64) false t = ok 0#u64)
    (hmi2 : msg.msg_info st
      (L.wr (L.wr (L.wr (L.wr s2 (nextA .Ep r) 0#u64) (prevA .Ep r) 0#u64) (epHeadA e) 0#u64) (epTSA e) 0#u64) t =
        ok { label := lb, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n })
    (hw : msginfo.MessageInfo.to_word { label := lb, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n } = ok w)
    (hft : L.mem s2 (faultA t) = fl4_abi.consts.fault.NullFault)
    (hsc : L.mem s2 (scA r) = osc) (hosc0 : osc ≠ 0#u64) (hspor : L.mem s2 (sporA osc) = 0#u64)
    (haff : L.mem s2 (affA r) = L.cpu s2)
    (hdom : L.mem s2 (wa (L.ksb s2) layout.ks.CUR_DOMAIN) = L.mem s2 (domA r))
    (aSp : Aligned (sporA osc)) (aKs : Aligned (wa (L.ksb s2) layout.ks.CUR_DOMAIN))
    (oSp : OutsideEpTcb e r (sporA osc)) (oKs : OutsideEpTcb e r (wa (L.ksb s2) layout.ks.CUR_DOMAIN))
    (oCur : OutsideEpTcb e r (L.nodeAt s2 (L.cpu s2) layout.node.CUR_THREAD))
    (oAct : OutsideEpTcb e r (L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION)) :
    ∃ s3 : S, syscall.dispatch_syscall st ar x a fl4_abi.syscall.SysSend = ok (L.wr s3 (stA t) sched.TS_RUNNING, a) ∧
      (∀ reg ∈ msg_registers.take n.val, L.mem s3 (Endp.regA r (regIdxA reg)) = L.mem s2 (Endp.regA t (regIdxA reg))) ∧
      L.mem s3 (Endp.regA r layout.reg.MSG_INFO) = w ∧ L.mem s3 (Endp.regA r layout.reg.BADGE) = bd ∧
      L.mem s3 (stA r) = sched.TS_RUNNING ∧ L.mem s3 (L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION) = r ∧
      L.mem s3 (epHeadA e) = 0#u64 ∧ L.mem s3 (epTSA e) = 0#u64 ∧
      L.mem s3 (nextA .Ep r) = 0#u64 ∧ L.mem s3 (prevA .Ep r) = 0#u64 ∧
      L.mem s3 (stA t) = sched.TS_RESTART ∧ WritesIn st s2 s3 (SendIpcW st s2 e r) ∧
      syscall.decode_invocation st ar x a lb n slot (.Endpoint e bd true rv cg cgr) true false false false 0#u64
        ipc.NO_EXTRA_CAPS = ok (.Ok (), s3, a) := by
  have hta := hP t htT
  have hra := hP r hrT
  have aSt : Aligned (stA t) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  have aStr : Aligned (stA r) := by rw [stA_eq]; exact field_aligned hra (by simp) (by simp)
  have ct : sched.cur_thread st x = ok t := by rw [cur_thread_ok, hcur]
  have eqt : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t t = ok true := by
    unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq; simp
  have set1 : sched.set_thread_state st x t sched.TS_RESTART = ok s2 := by
    have sch : sched.is_schedulable st s2 t = ok true :=
      Fl4ProofsA64.P1.sched.is_schedulable.true_of (L := L) s2 t
        (by rw [hs2, wr_on aSt]; exact Fl4ProofsA64.P1.runnable_restart) (by rw [hsc2]; exact hc0)
        (by rw [hsc2]; exact hrm2) hq2
    have eac : sched.action st s2 = ok sched.ACTION_RESUME_CURRENT :=
      eq_of_spec_fd (WP.spec_mono (sched.action.spec s2) fun _ h => h.trans hact2)
    unfold sched.set_thread_state sched.schedule_tcb
    rw [eq_of_spec_fd (WP.spec_mono (obj.Tcb.set_state.spec x t _) fun _ h => h.trans hs2.symm), bind_ok, cur_thread_ok,
      bind_ok, hcur2]
    simp only [eqt, eac, sch, bind_ok, ↓reduceIte]
  have W := endpoint.send_ipc.wake (ar := ar) (st := st) hP s2 a (e := e) (r := r) (t := t) (osc := osc) (rb := rb) (lb := lb)
    (n := n) (w := w) (bd := bd) (blk := true) (cg := cg) (cgr := cgr) htT hrT hne hE hN hW hn hrb hsb hmi2 hw hft hcur2 hact2
    hsc hosc0 hspor haff hdom aSp aKs oSp oKs oCur oAct
  obtain ⟨⟨s3, a3⟩, esend, hp⟩ := W7.R.ST.specEx W
  simp only [WP.uncurry'_pair] at hp
  obtain ⟨ha, regs, mi, bdg, str, act3, eh, et, nx, pv, wr3⟩ := hp
  rw [ha] at esend
  -- `t`'s state word is not written by `send_ipc`
  have stOff : ¬ SendIpcW st s2 e r (stA t) := by
    have hd := hE.disj t htT
    have tv : (stA t).val = t.val + 3328 := by rw [stA_eq]; exact field_val hta (by simp)
    have noEp : stA t ≠ epHeadA e ∧ stA t ≠ epTSA e := by
      constructor <;> intro h <;> have := congrArg UScalar.val h <;> rw [tv] at this
      · rw [epHeadA_val] at this; omega
      · rw [epTSA_val hE] at this; omega
    have noR : ∀ K : U64, K.val < 4096 → stA t ≠ wa r K := fun K hK h => by
      rw [stA_eq] at h
      exact tcb_fields_ne hta hra hne (by simp) hK (congrArg UScalar.val h)
    rintro (h | h | h | h | h | h | h)
    · exact noEp.1 h
    · exact noEp.2 h
    · rcases h with h | h | h
      · obtain ⟨reg, -, h⟩ := h
        rw [stA_eq] at h
        exact regA_ne_field hra hta hne (regIdxA_lt reg) (K := 3328#u64) (by simp) (UScalar.eq_of_val_eq h)
      · rw [stA_eq] at h
        exact regA_ne_field hra hta hne (by simp [layout.reg.MSG_INFO, layout.reg.X1]) (K := 3328#u64) (by simp) h
      · rw [stA_eq] at h
        exact regA_ne_field hra hta hne (by simp [layout.reg.BADGE, layout.reg.X0]) (K := 3328#u64) (by simp) h
    · exact noR 3496#u64 (by simp) h
    · exact noR 3504#u64 (by simp) h
    · rw [stA_eq r] at h; exact noR 3328#u64 (by simp) h
    · rw [stA_eq] at h
      exact node_ne_field hN (o := layout.node.SCHED_ACTION) (by simp [layout.node.SCHED_ACTION]) htT hta (K := 3328#u64)
        (by simp) h.symm
  have st3 : L.mem s3 (stA t) = sched.TS_RESTART := by
    rw [wr3.mem_eq aSt stOff, hs2, wr_on aSt]
  have k3 : L.ksb s3 = L.ksb s2 := wr3.1
  have c3 : L.cpu s3 = L.cpu s2 := wr3.2.1
  have di : syscall.decode_invocation st ar x a lb n slot (.Endpoint e bd true rv cg cgr) true false false false 0#u64
      ipc.NO_EXTRA_CAPS = ok (.Ok (), s3, a) := by
    unfold syscall.decode_invocation
    rw [ct, bind_ok]
    simp only [↓reduceIte, set1, bind_ok]
    rw [esend]
    simp only [bind_ok, uncurry_apply_pair]
  refine ⟨s3, ?_, regs, mi, bdg, str, act3, eh, et, nx, pv, st3, wr3, di⟩
  -- the write back to `Running`
  have actS3 : L.actionW s3 = r := by
    unfold LawfulStore.actionW; rw [c3, nodeAt_of_ksb k3]; exact act3
  have r0 : r ≠ sched.ACTION_RESUME_CURRENT := by
    intro h
    exact hra.ne0 (by rw [h]; simp [sched.ACTION_RESUME_CURRENT])
  have cur3 : L.curW (L.wr s3 (stA t) sched.TS_RUNNING) = t := by
    have aC : Aligned (L.nodeAt s2 (L.cpu s2) layout.node.CUR_THREAD) :=
      nodeAt_aligned hN (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
    have cOff : ¬ SendIpcW st s2 e r (L.nodeAt s2 (L.cpu s2) layout.node.CUR_THREAD) := by
      rintro (h | h | h | h | h | h | h)
      · exact oCur.1 h
      · exact oCur.2.1 h
      · have reg_off : ∀ i : U64, i.val < 37 → L.nodeAt s2 (L.cpu s2) layout.node.CUR_THREAD ≠ Endp.regA r i := by
          intro i hi h
          obtain ⟨K, hK, e⟩ := regA_field hra hi
          exact oCur.2.2 K hK (h.trans e)
        rcases h with h | h | h
        · obtain ⟨reg, -, h⟩ := h
          exact reg_off _ (regIdxA_lt reg) (UScalar.eq_of_val_eq h)
        · exact reg_off _ (by simp [layout.reg.MSG_INFO, layout.reg.X1]) h
        · exact reg_off _ (by simp [layout.reg.BADGE, layout.reg.X0]) h
      · exact oCur.2.2 3496#u64 (by simp) h
      · exact oCur.2.2 3504#u64 (by simp) h
      · rw [stA_eq] at h; exact oCur.2.2 3328#u64 (by simp) h
      · have hh := congrArg UScalar.val h
        rw [nodeAt_val hN (by simp [layout.node.CUR_THREAD]), nodeAt_val hN (by rw [act_val]; omega), act_val] at hh
        have z : layout.node.CUR_THREAD.val = 0 := by simp [layout.node.CUR_THREAD]
        omega
    have e1 : L.mem s3 (L.nodeAt s2 (L.cpu s2) layout.node.CUR_THREAD) = t := (wr3.mem_eq aC cOff).trans hcur2
    unfold LawfulStore.curW
    rw [L.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _), c3, nodeAt_of_ksb k3]
    refine (wr_off aSt aC ?_).trans e1
    intro h
    rw [stA_eq] at h
    exact node_ne_field hN (o := layout.node.CUR_THREAD) (by simp [layout.node.CUR_THREAD]) htT hta (K := 3328#u64)
      (by simp) h
  have set2 : sched.set_thread_state st s3 t sched.TS_RUNNING = ok (L.wr s3 (stA t) sched.TS_RUNNING) := by
    have eac : sched.action st (L.wr s3 (stA t) sched.TS_RUNNING) = ok r := by
      have : L.actionW (L.wr s3 (stA t) sched.TS_RUNNING) = r := by
        have aA : Aligned (L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION) :=
          nodeAt_aligned hN (by rw [act_val]; omega) (by rw [act_val])
        unfold LawfulStore.actionW
        rw [L.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _), c3, nodeAt_of_ksb k3]
        refine (wr_off aSt aA ?_).trans act3
        intro h
        rw [stA_eq] at h
        exact node_ne_field hN (o := layout.node.SCHED_ACTION) (by simp [layout.node.SCHED_ACTION]) htT hta (K := 3328#u64)
          (by simp) h
      exact eq_of_spec_fd (WP.spec_mono (sched.action.spec _) fun _ h => h.trans this)
    unfold sched.set_thread_state sched.schedule_tcb
    rw [eq_of_spec_fd (WP.spec_mono (obj.Tcb.set_state.spec s3 t _) fun _ h => h), bind_ok, cur_thread_ok, bind_ok, cur3]
    simp only [eqt, eac, r0, bind_ok, ↓reduceIte]
  have hex : ipc.lookup_extra_caps st x t 0#u64 { label := lb, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n } =
      ok (.Ok ipc.NO_EXTRA_CAPS) := Fl4ProofsA64.P2.PathObl.ipc.lookup_extra_caps.zero st x t _ rfl
  have hl4 : ¬ n > msg.N_MSG_REGISTERS := by
    have : msg.N_MSG_REGISTERS.val = 4 := by simp [msg.N_MSG_REGISTERS]
    scalar_tac
  have hi : syscall.handle_invocation st ar x a false true false false cptr =
      ok (.Ok (), L.wr s3 (stA t) sched.TS_RUNNING, a) := by
    have state : obj.Tcb.state st t s3 = ok sched.TS_RESTART := by rw [rd_state, st3]
    unfold syscall.handle_invocation
    rw [ct, bind_ok, hmi, bind_ok, hlk, bind_ok]
    try simp only
    rw [hc, bind_ok, hbuf, bind_ok, hex, bind_ok]
    try simp only
    rw [if_neg hl4, bind_ok]
    try simp only
    rw [di, bind_ok]
    simp [state, set2]
  have creg : obj.Tcb.reg st t x layout.reg.REPLY = ok (L.mem x (wa (wa t layout.tcb.REGS)
      (core.num.U64.wrapping_mul layout.reg.REPLY 8#u64))) := by
    unfold obj.Tcb.reg; simp only [lift, bind_ok, L.read_eq]
  unfold syscall.dispatch_syscall
  rw [ct, bind_ok, hcap, bind_ok, creg, bind_ok, if_pos rfl, hi, bind_ok]
  have ai : syscall.after_invocation st ar (L.wr s3 (stA t) sched.TS_RUNNING) a (core.result.Result.Ok ()) =
      ok (true, L.wr s3 (stA t) sched.TS_RUNNING, a) := by
    unfold syscall.after_invocation; rfl
  show (do let (_, s2, a2) ← syscall.after_invocation st ar (L.wr s3 (stA t) sched.TS_RUNNING) a (core.result.Result.Ok ()); ok (s2, a2)) = ok (L.wr s3 (stA t) sched.TS_RUNNING, a)
  rw [ai, bind_ok]
  first | done | rfl

end

end Fl4ProofsA64.P3
