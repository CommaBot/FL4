import Fl4ProofsA64.P3.S1aSendWake
import Fl4ProofsA64.P1.S1aSchedWrRegs
import Fl4ProofsA64.P1.QueueBlock
import Fl4ProofsA64.P1.S1aSchedSwitchVal

/-!
P3 (aarch64, W36 slot 1): **`SysWait` on an idle endpoint, as a value** (c3, mainline step 10).

`syscall.dispatch_syscall.waitBlock`: the current thread `r`, with no bound notification, receives on an empty endpoint `e` (head and tail word `0`);
`dispatch_syscall SysWait` is `wait_for_sender`: `r` becomes `BlockedOnReceive` on `e` with no reply object, the scheduler action becomes
choose-new, and `r` is the only element of `e`'s queue.  The write set is `WaitIpcW`.  The scheduler invariant of the state after is
`endpoint.wait_for_sender.inv` at the same queues (not restated here).

Premises: hypotheses only (word facts at the entry state). Not covered: a bound notification, a waiting sender, `NBWait`, `Recv` with a reply object.
New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {A : Type} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add

/-- The words `SysWait` writes when it blocks: `r`'s state, block object, reply object and endpoint links, the scheduler action, `e`'s head and tail. -/
def WaitIpcW (st : machine.Store S) [L : LawfulStore st] (s : S) (e r b : U64) : Prop :=
  b = stA r ∨ b = wa r 3336#u64 ∨ b = wa r 3360#u64 ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION ∨ b = nextA .Ep r ∨
    b = prevA .Ep r ∨ b = epHeadA e ∨ b = epTSA e

theorem obj.Tcb.set_block_obj.eqw (s : S) (t v : U64) : obj.Tcb.set_block_obj st t s v = ok (L.wr s (wa t 3336#u64) v) := by
  have o : layout.tcb.BLOCK_OBJ = ok 3336#u64 := by unfold layout.tcb.BLOCK_OBJ layout.tcb.F; rfl
  unfold obj.Tcb.set_block_obj
  simp only [o, bind_ok, lift, L.write_eq]

theorem obj.Tcb.set_reply_obj.eqw (s : S) (t v : U64) : obj.Tcb.set_reply_obj st t s v = ok (L.wr s (wa t 3360#u64) v) := by
  have o : layout.tcb.REPLY_OBJ = ok 3360#u64 := by unfold layout.tcb.REPLY_OBJ layout.tcb.F; rfl
  unfold obj.Tcb.set_reply_obj
  simp only [o, bind_ok, lift, L.write_eq]

set_option maxHeartbeats 8000000 in
/-- **`SysWait` on an idle endpoint** (module docstring). -/
theorem syscall.dispatch_syscall.waitBlock {x : S} (a : A) {e r cptr slot bl bd : U64} {sd cg cgr : Bool}
    (hP : TcbPlaced T) (hrT : r ∈ T) (hE : EpPlaced T e) (hN : NodePlaced st T x (L.cpu x))
    (heN : ∀ o : U64, o.val < 4288 → L.nodeAt x (L.cpu x) o ≠ epHeadA e ∧ L.nodeAt x (L.cpu x) o ≠ epTSA e)
    (hcur : L.curW x = r) (hcap : obj.Tcb.reg st r x layout.reg.CAP = ok cptr)
    (hlk : cspace.lookup_slot st x r cptr = ok (.Ok { slot := slot, bits_left := bl }))
    (hc : obj.Slot.cap st slot x = ok (.Endpoint e bd sd true cg cgr))
    (hbn : L.mem x (boundA r) = 0#u64) (hhd : L.mem x (epHeadA e) = 0#u64) (hts : L.mem x (epTSA e) = 0#u64)
    (hact : L.actionW x = sched.ACTION_RESUME_CURRENT) :
    ∃ z : S, endpoint.wait_for_sender st x r e true 0#u64 = ok z ∧
      syscall.dispatch_syscall st ar x a fl4_abi.syscall.SysWait = ok (z, a) ∧
      L.mem z (stA r) = sched.TS_BLOCKED_ON_RECV ∧ L.mem z (wa r 3336#u64) = e ∧ L.mem z (wa r 3360#u64) = 0#u64 ∧
      L.mem z (L.nodeAt x (L.cpu x) layout.node.SCHED_ACTION) = sched.ACTION_CHOOSE_NEW ∧
      L.mem z (nextA .Ep r) = 0#u64 ∧ L.mem z (prevA .Ep r) = 0#u64 ∧ L.mem z (epHeadA e) = r ∧
      L.mem z (epTSA e) = r ||| 2#u64 ∧ WritesIn st x z (WaitIpcW st x e r) := by
  have hra := hP r hrT
  have hr4 : r.val % 4 = 0 := by have := hra.align; omega
  have fa : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → Aligned (wa r K) := fun K hK h8 => field_aligned hra hK h8
  have fv : ∀ K : U64, K.val < 4096 → (wa r K).val = r.val + K.val := fun K hK => field_val hra hK
  have aSt : Aligned (stA r) := by rw [stA_eq]; exact fa _ (by simp) (by simp)
  have aBl : Aligned (wa r 3336#u64) := fa _ (by simp) (by simp)
  have aRp : Aligned (wa r 3360#u64) := fa _ (by simp) (by simp)
  have aAct : Aligned (L.nodeAt x (L.cpu x) layout.node.SCHED_ACTION) :=
    nodeAt_aligned hN (by rw [act_val]; omega) (by rw [act_val])
  have aCur : Aligned (L.nodeAt x (L.cpu x) layout.node.CUR_THREAD) :=
    nodeAt_aligned hN (by rw [curth0]; omega) (by rw [curth0])
  set s1 := L.wr x (stA r) sched.TS_BLOCKED_ON_RECV with es1
  set s2 := L.wr s1 (wa r 3336#u64) e with es2
  set s3 := L.wr s2 (wa r 3360#u64) 0#u64 with es3
  set s4 := L.wr s3 (L.nodeAt x (L.cpu x) layout.node.SCHED_ACTION) sched.ACTION_CHOOSE_NEW with es4
  set s5 := L.wr (L.wr s4 (nextA .Ep r) 0#u64) (prevA .Ep r) 0#u64 with es5
  set z := L.wr (L.wr s5 (epHeadA e) r) (epTSA e) (r ||| 2#u64) with ez
  have k3 : L.ksb s3 = L.ksb x := by simp [es3, es2, es1]
  have c3 : L.cpu s3 = L.cpu x := by simp [es3, es2, es1]
  have w3 : WritesIn st x s3 (fun b => b = stA r ∨ b = wa r 3336#u64 ∨ b = wa r 3360#u64) := by
    refine ((writesIn_wr aSt).trans ((writesIn_wr aBl).trans (writesIn_wr aRp))).mono fun b hb => ?_
    exact hb
  have nodeF : ∀ (o K : U64), o.val < 4288 → K.val < 4096 → L.nodeAt x (L.cpu x) o ≠ wa r K := fun o K ho hK =>
    node_ne_field hN ho hrT hra hK
  have off3 : ∀ (o : U64), o.val < 4288 → o.val % 8 = 0 → L.mem s3 (L.nodeAt x (L.cpu x) o) = L.mem x (L.nodeAt x (L.cpu x) o) := by
    intro o ho h8
    refine w3.mem_eq (nodeAt_aligned hN ho h8) ?_
    rintro (h | h | h)
    · rw [stA_eq] at h; exact nodeF o _ ho (by simp) h
    · exact nodeF o _ ho (by simp) h
    · exact nodeF o _ ho (by simp) h
  have cur3 : L.curW s3 = r := by
    unfold LawfulStore.curW
    rw [c3, nodeAt_of_ksb k3, off3 _ (by rw [curth0]; omega) (by rw [curth0])]
    exact hcur
  have act3 : L.actionW s3 = sched.ACTION_RESUME_CURRENT := by
    unfold LawfulStore.actionW
    rw [c3, nodeAt_of_ksb k3, off3 _ (by rw [act_val]; omega) (by rw [act_val])]
    exact hact
  have st3 : L.mem s3 (stA r) = sched.TS_BLOCKED_ON_RECV := by
    have n1 : (stA r).val ≠ (wa r 3336#u64).val := by rw [stA_eq, fv _ (by simp), fv _ (by simp)]; simp
    have n2 : (stA r).val ≠ (wa r 3360#u64).val := by rw [stA_eq, fv _ (by simp), fv _ (by simp)]; simp
    rw [es3, L.mem_wr_ne aRp aSt (Ne.symm n2), es2, L.mem_wr_ne aBl aSt (Ne.symm n1), es1, L.mem_wr_same aSt]
  have notRun : ¬ Runnable (sched.TS_BLOCKED_ON_RECV : U64) := by
    unfold Runnable sched.TS_BLOCKED_ON_RECV sched.TS_RUNNING sched.TS_RESTART sched.TS_RUNNING_VM
    simp
  have sch3 : sched.is_schedulable st s3 r = ok false := by
    obtain ⟨b, eb, hb⟩ := spec_ex_rr (sched.is_runnable.spec (L := L) s3 r)
    have hb' : b = false := by rw [hb, st3]; exact decide_eq_false notRun
    unfold sched.is_schedulable
    rw [eb, bind_ok, hb']
    rfl
  have head : wfsHead st x r e 0#u64 = ok s4 := by
    have eac : sched.action st s3 = ok sched.ACTION_RESUME_CURRENT :=
      eq_of_spec_fd (WP.spec_mono (sched.action.spec s3) fun _ h => h.trans act3)
    have eset : sched.set_action st s3 sched.ACTION_CHOOSE_NEW = ok s4 := by
      refine eq_of_spec_fd (WP.spec_mono (sched.set_action.spec s3 _) fun _ h => ?_)
      rw [h, c3, nodeAt_of_ksb k3]
    have eqt : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq r r = ok true := by
      unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq; simp
    unfold wfsHead
    rw [eq_of_spec_fd (WP.spec_mono (obj.Tcb.set_state.spec x r sched.TS_BLOCKED_ON_RECV) fun _ h => h.trans es1.symm), bind_ok,
      obj.Tcb.set_block_obj.eqw, bind_ok, obj.Tcb.set_reply_obj.eqw, bind_ok]
    rw [← es2, ← es3]
    unfold sched.schedule_tcb
    rw [cur_thread_ok, bind_ok, cur3]
    simp only [eqt, eac, sch3, eset, bind_ok, ↓reduceIte, Bool.false_eq_true, not_false_eq_true]
  -- the endpoint words at the head of the append
  have hd := hE.disj r hrT
  have hvH : (epHeadA e).val = e.val := epHeadA_val
  have hvT : (epTSA e).val = e.val + 8 := epTSA_val hE
  have aH : Aligned (epHeadA e) := by unfold Aligned; rw [hvH]; exact hE.align
  have aT : Aligned (epTSA e) := by unfold Aligned; rw [hvT]; have := hE.align; omega
  have w4 : WritesIn st x s4 (fun b => b = stA r ∨ b = wa r 3336#u64 ∨ b = wa r 3360#u64 ∨
      b = L.nodeAt x (L.cpu x) layout.node.SCHED_ACTION) := by
    refine (w3.trans (writesIn_wr aAct)).mono fun b hb => ?_
    rcases hb with (h | h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have epOff : ∀ b : U64, Aligned b → e.val ≤ b.val → b.val < e.val + 16 → (b = epHeadA e ∨ b = epTSA e) → L.mem s4 b = L.mem x b := by
    intro b ab h1 h2 hb
    have ne_f : ∀ K : U64, K.val < 4096 → b ≠ wa r K := fun K hK h => by
      have := congrArg UScalar.val h
      rw [fv K hK] at this
      omega
    refine w4.mem_eq ab ?_
    rintro (h | h | h | h)
    · rw [stA_eq] at h; exact ne_f _ (by simp) h
    · exact ne_f _ (by simp) h
    · exact ne_f _ (by simp) h
    · rcases hb with hb | hb
      · exact (heN _ (by rw [act_val]; omega)).1 (h.symm.trans hb)
      · exact (heN _ (by rw [act_val]; omega)).2 (h.symm.trans hb)
  have q4 : L.epQ s4 e = ⟨0#u64, 0#u64⟩ := by
    have h1 : L.mem s4 (epHeadA e) = 0#u64 := (epOff _ aH (by omega) (by omega) (Or.inl rfl)).trans hhd
    have h2 : L.mem s4 (epTSA e) = 0#u64 := (epOff _ aT (by omega) (by omega) (Or.inr rfl)).trans hts
    have z0 : (0#u64 : U64) &&& ~~~3#u64 = 0#u64 := by
      apply eq_of_bv; simp only [UScalar.bv_and]; rfl
    simp only [LawfulStore.epQ, h1, h2, z0]
  have app : endpoint.ep_append st s4 e r obj.EP_RECV = ok z := by
    have empt : tcbqueue.Queue.is_empty ⟨0#u64, 0#u64⟩ = ok true := by
      simp [tcbqueue.Queue.is_empty, obj.Tcb.is_null]
    have pre : tcbqueue.prepend st s4 .Ep ⟨0#u64, 0#u64⟩ r = ok (⟨r, r⟩, s5) := by
      unfold tcbqueue.prepend
      rw [empt, bind_ok, if_pos rfl,
        eq_of_spec_fd (WP.spec_mono (tcbqueue.set_next.spec s4 .Ep r 0#u64) fun _ h => h), bind_ok,
        eq_of_spec_fd (WP.spec_mono (tcbqueue.set_prev.spec _ .Ep r 0#u64) fun _ h => h.trans es5.symm), bind_ok]
    have apb : tcbqueue.append_by_prio st s4 .Ep ⟨0#u64, 0#u64⟩ r = ok (⟨r, r⟩, s5) := by
      unfold tcbqueue.append_by_prio
      obtain ⟨p, ep, -⟩ := spec_ex_rr (P0.obj.Tcb.prio.p0 st r s4 L.total)
      rw [ep, bind_ok, empt, bind_ok, if_pos rfl, pre]
    unfold endpoint.ep_append
    rw [eq_of_spec_fd (WP.spec_mono (endpoint.get_queue.spec (st := st) s4 e) fun _ h => h.trans q4), bind_ok, apb, bind_ok]
    simp only [uncurry_apply_pair]
    refine eq_of_spec_fd (WP.spec_mono (endpoint.set_queue.spec (st := st) s5 e _ _) fun _ h => ?_)
    have m : (r &&& ~~~3#u64) ||| (obj.EP_RECV &&& 3#u64) = r ||| 2#u64 := by
      have b : (obj.EP_RECV : U64) &&& 3#u64 = 2#u64 := by
        unfold obj.EP_RECV; apply eq_of_bv; simp only [UScalar.bv_and]; rfl
      rw [b, mask_of_aligned hr4]
    rw [h, ez]
    simp only [m]
  have wfs : endpoint.wait_for_sender st x r e true 0#u64 = ok z := by
    rw [wait_for_sender.head_eq]
    simp only [↓reduceIte, head, bind_ok]
    simp only [ne_eq, not_true_eq_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
    exact app
  have disp : syscall.dispatch_syscall st ar x a fl4_abi.syscall.SysWait = ok (z, a) := by
    have ct : sched.cur_thread st x = ok r := by rw [cur_thread_ok, hcur]
    have creg : obj.Tcb.reg st r x layout.reg.REPLY = ok (L.mem x (wa (wa r layout.tcb.REGS)
        (core.num.U64.wrapping_mul layout.reg.REPLY 8#u64))) := by
      unfold obj.Tcb.reg; simp only [lift, bind_ok, L.read_eq]
    have lc : cspace.lookup_cap st x r cptr = ok (.Ok (.Endpoint e bd sd true cg cgr)) := by
      unfold cspace.lookup_cap
      rw [hlk, bind_ok]
      simp only
      rw [hc, bind_ok]
    have bn : obj.Tcb.bound_ntfn st r x = ok 0#u64 :=
      eq_of_spec_fd (WP.spec_mono (obj.Tcb.bound_ntfn.val (st := st) x r) fun _ h => h.trans hbn)
    have es : obj.Ep.state st e x = ok obj.EP_IDLE := by
      refine eq_of_spec_fd (WP.spec_mono (obj.Ep.state.spec (st := st) x e) fun _ h => ?_)
      rw [h]
      unfold LawfulStore.epState obj.EP_IDLE
      rw [hts]
      apply eq_of_bv; simp only [UScalar.bv_and]; rfl
    have rc : endpoint.receive_ipc st ar x a r (.Endpoint e bd sd true cg cgr) true .Null = ok (z, a) := by
      unfold endpoint.receive_ipc
      have cp : capability.Cap.ptr (.Endpoint e bd sd true cg cgr) = ok e := rfl
      have tr : endpoint.take_reply st ar x a r .Null = ok (0#u64, x, a) := rfl
      rw [cp, bind_ok, tr, bind_ok]
      simp only [uncurry_apply_pair]
      rw [bn, bind_ok]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
      rw [es, bind_ok]
      simp only [↓reduceIte]
      rw [wfs, bind_ok]
    have hr_ : syscall.handle_recv st ar x a true false = ok (z, a) := by
      unfold syscall.handle_recv
      rw [ct, bind_ok, hcap, bind_ok, lc, bind_ok]
      simp only [↓reduceIte, Bool.false_eq_true]
      exact rc
    unfold syscall.dispatch_syscall
    rw [ct, bind_ok, hcap, bind_ok, creg, bind_ok]
    simpa [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
      fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait] using hr_
  -- the values at `z`
  have en : nextA .Ep r = wa r 3496#u64 := rfl
  have ep_ : prevA .Ep r = wa r 3504#u64 := rfl
  have aN : Aligned (nextA .Ep r) := en ▸ fa _ (by simp) (by simp)
  have aP : Aligned (prevA .Ep r) := ep_ ▸ fa _ (by simp) (by simp)
  have w5 : WritesIn st x z (WaitIpcW st x e r) := by
    have w45 : WritesIn st s4 z (fun b => b = nextA .Ep r ∨ b = prevA .Ep r ∨ b = epHeadA e ∨ b = epTSA e) := by
      refine ((writesIn_wr aN).trans ((writesIn_wr aP).trans ((writesIn_wr aH).trans (writesIn_wr aT)))).mono fun b hb => ?_
      exact hb
    refine (w4.trans w45).mono fun b hb => ?_
    unfold WaitIpcW
    rcases hb with (h | h | h | h) | (h | h | h | h) <;> simp [h]
  have ff : ∀ K K' : U64, K.val < 4096 → K'.val < 4096 → K.val ≠ K'.val → (wa r K).val ≠ (wa r K').val := fun K K' h h' ne => by
    rw [fv K h, fv K' h']; omega
  have hf : ∀ K : U64, K.val < 4096 → (epHeadA e).val ≠ (wa r K).val ∧ (epTSA e).val ≠ (wa r K).val := fun K hK => by
    rw [fv K hK, hvH, hvT]; omega
  have nf : ∀ K : U64, K.val < 4096 → (L.nodeAt x (L.cpu x) layout.node.SCHED_ACTION).val ≠ (wa r K).val := fun K hK h =>
    nodeF _ K (by rw [act_val]; omega) hK (UScalar.eq_of_val_eq h)
  have hn : (epHeadA e).val ≠ (L.nodeAt x (L.cpu x) layout.node.SCHED_ACTION).val ∧
      (epTSA e).val ≠ (L.nodeAt x (L.cpu x) layout.node.SCHED_ACTION).val :=
    ⟨fun h => (heN _ (by rw [act_val]; omega)).1 (UScalar.eq_of_val_eq h.symm),
      fun h => (heN _ (by rw [act_val]; omega)).2 (UScalar.eq_of_val_eq h.symm)⟩
  have hHT : (epTSA e).val ≠ (epHeadA e).val := by rw [hvH, hvT]; omega
  -- a TCB word of `r` other than its links reads as at `s3`
  have R : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 → L.mem z (wa r K) = L.mem s3 (wa r K) := by
    intro K hK h8 n96 n104
    have aK := fa K hK h8
    rw [ez, L.mem_wr_ne aT aK (hf K hK).2, L.mem_wr_ne aH aK (hf K hK).1, es5,
      L.mem_wr_ne aP aK (by rw [ep_]; exact ff _ _ (by simp) hK (by simp; omega)),
      L.mem_wr_ne aN aK (by rw [en]; exact ff _ _ (by simp) hK (by simp; omega)), es4, L.mem_wr_ne aAct aK (nf K hK)]
  have vSt : L.mem z (stA r) = sched.TS_BLOCKED_ON_RECV := by
    have h := R 3328#u64 (by simp) (by simp) (by simp) (by simp)
    rw [← stA_eq] at h
    exact h.trans st3
  have vBl : L.mem z (wa r 3336#u64) = e := by
    rw [R _ (by simp) (by simp) (by simp) (by simp), es3, L.mem_wr_ne aRp aBl (ff _ _ (by simp) (by simp) (by simp)), es2,
      L.mem_wr_same aBl]
  have vRp : L.mem z (wa r 3360#u64) = 0#u64 := by
    rw [R _ (by simp) (by simp) (by simp) (by simp), es3, L.mem_wr_same aRp]
  have vAct : L.mem z (L.nodeAt x (L.cpu x) layout.node.SCHED_ACTION) = sched.ACTION_CHOOSE_NEW := by
    rw [ez, L.mem_wr_ne aT aAct hn.2, L.mem_wr_ne aH aAct hn.1, es5,
      L.mem_wr_ne aP aAct (by rw [ep_]; exact (nf _ (by simp)).symm),
      L.mem_wr_ne aN aAct (by rw [en]; exact (nf _ (by simp)).symm), es4, L.mem_wr_same aAct]
  have vN : L.mem z (nextA .Ep r) = 0#u64 := by
    rw [ez, L.mem_wr_ne aT aN (by rw [en]; exact (hf _ (by simp)).2), L.mem_wr_ne aH aN (by rw [en]; exact (hf _ (by simp)).1), es5,
      L.mem_wr_ne aP aN (by rw [en, ep_]; exact ff _ _ (by simp) (by simp) (by simp)), L.mem_wr_same aN]
  have vP : L.mem z (prevA .Ep r) = 0#u64 := by
    rw [ez, L.mem_wr_ne aT aP (by rw [ep_]; exact (hf _ (by simp)).2), L.mem_wr_ne aH aP (by rw [ep_]; exact (hf _ (by simp)).1), es5,
      L.mem_wr_same aP]
  have vH : L.mem z (epHeadA e) = r := by
    rw [ez, L.mem_wr_ne aT aH hHT, L.mem_wr_same aH]
  have vT : L.mem z (epTSA e) = r ||| 2#u64 := by rw [ez, L.mem_wr_same aT]
  exact ⟨z, wfs, disp, vSt, vBl, vRp, vAct, vN, vP, vH, vT, w5⟩

end

end Fl4ProofsA64.P3
