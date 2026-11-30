/-
# P2 (AArch64): the VM fault fast path's write part `faultTailG` on the guarded store

AArch64's own text, generic over any `GRd gS st R` / `GWr gS st W`, over P1's split of the tail
(`P1/FastFault.lean`: `faultTailG_eq` to the end of the endpoint dequeue `epFast`, `faultTail2G_eq` to the
handler made `Running`, then `faultTail3`). `P2/VmDec.lean`'s `vm_fault_gs_of` / `vm_local_gs_of` reduce the
whole VM-fault local path to its tail; this module gives the tail:

* `faultTailG.guard_pre`: `set_fault` (any fault: `FaultWr`), the endpoint's `TAIL_STATE` read and `HEAD` /
  `TAIL_STATE` written, the handler's `EP_NEXT` read and its queue links written, and (when the handler is
  not the queue's tail) its successor's `EP_PREV`: the guarded `faultTailG` is the guarded `faultTail2G` at
  the real dequeue's state;
* `faultTail2G.guard_vm`: from there, for a sender whose fault type is `VMFault` (`hty`, a case fact at the
  dequeue's state): the buffer lookup, `set_mrs_fault` (`AccessFault`'s `guard_vm`: no IPC-buffer word),
  `MSG_INFO`, `BADGE`, the reply's `TCB`, the three state writes (`SWr`) and `REPLY_OBJ`: the guarded
  `faultTail3` at the real state with the handler `Running`;
* `t3Pre` (the part of `faultTail3` before `switch_to`), `faultTail3_pre`, `t3Pre.guard` (the handler's `SC`,
  its SC's `SPORADIC` word, the node's `CUR_SC`, `unblock_check` as a hypothesis at its state, the handler's
  scheduler links), `faultTail3.guard_eq` (with `switch_to` agreeing at the real pre-switch state, e.g. from
  `P2/AccessSwitchTo.lean`'s `fastpath.switch_to.guard`);
* `vm_headRd_acc`: the handler an accepted run dequeues is homed here (`schedulable_here` passed), so
  `HeadRd (VmRS s)` holds after the entry's `update_timestamp`.

No premises.
-/
import Fl4ProofsA64.P2.AccessSwitchTo
import Fl4ProofsA64.P2.AccessFault
import Fl4ProofsA64.P2.VmDec
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts

/-! ## `faultTail3` before `switch_to`, on any store -/

section
variable {S : Type}

/-- `faultTail3` up to the handler's scheduler links (the state `switch_to` starts from). -/
def t3Pre (m : machine.Store S) (s14 : S) (dest : U64) : Result S := do
  let i6 ← obj.Tcb.sc m dest s14
  let b2 ← sporadic.sc_sporadic m s14 i6
  let s15 ←
    if b2 then do
      let c ← sched.cur_sc m s14
      let b3 ← core.cmp.PartialEq.ne.trait_default obj.Sc.Insts.CoreCmpPartialEqSc i6 c
      if b3 then sporadic.unblock_check m s14 i6 else ok s14
    else ok s14
  let s16 ← obj.Tcb.set_sched_next m dest s15 0#u64
  obj.Tcb.set_sched_prev m dest s16 0#u64

theorem faultTail3_pre {A : Type} (m : machine.Store S) (ar : machine.Arch A) (s14 : S) (a : A) (dest : U64) :
    faultTail3 m ar s14 a dest =
      (do
        let s17 ← t3Pre m s14 dest
        let (s18, a1) ← fastpath.switch_to m ar s17 a dest
        ok (true, s18, a1)) := by
  unfold faultTail3 t3Pre
  simp only [Std.bind_assoc]

end

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A)

/-! ## To the end of the dequeue -/

/-- **`faultTailG` on `gS` to the end of the endpoint dequeue** (`faultTailG_eq` on the guarded store). -/
theorem faultTailG.guard_pre (s : S) (a : A) (t : obj.Tcb) (f : error.Fault) (ty ptr badge dest r : U64)
    {s2 : S} (h2 : faults.set_fault st s t f = ok s2) (hf : FaultWr W t)
    (hts : R (core.num.U64.wrapping_add ptr layout.ep.TAIL_STATE))
    (hwh : W (core.num.U64.wrapping_add ptr layout.ep.HEAD))
    (hwt : W (core.num.U64.wrapping_add ptr layout.ep.TAIL_STATE))
    (hnx : R (core.num.U64.wrapping_add dest 3496#u64))
    (hpv : (L.epQ s2 ptr).end ≠ dest →
      W (core.num.U64.wrapping_add (L.mem s2 (nextA .Ep dest)) 3504#u64))
    (hdn : W (core.num.U64.wrapping_add dest 3496#u64)) (hdp : W (core.num.U64.wrapping_add dest 3504#u64)) :
    faultTailG gS ar s a t f ty ptr badge dest r =
      faultTail2G gS ar (epFast (L := L) s2 ptr dest) a t ty dest r badge := by
  have eQ : ∀ X hd tl q, obj.Ep.set_queue gS ptr X hd tl q = obj.Ep.set_queue st ptr X hd tl q :=
    fun X _ _ _ => obj.Ep.set_queue.guard (gS := gS) ptr X _ _ _ hwh hwt
  have eN : ∀ X v, obj.Tcb.set_ep_next gS dest X v = obj.Tcb.set_ep_next st dest X v :=
    fun X v => obj.Tcb.set_ep_next.guard (gS := gS) dest X v hdn
  have eP : ∀ X v, obj.Tcb.set_ep_prev gS dest X v = obj.Tcb.set_ep_prev st dest X v :=
    fun X v => obj.Tcb.set_ep_prev.guard (gS := gS) dest X v hdp
  unfold faultTailG
  rw [faults.set_fault.guard (gS := gS) s t f hf, h2, bind_ok,
    obj.Ep.tail.guard (gS := gS) ptr s2 hts, obj.Ep.tail.ok, bind_ok]
  by_cases htl : (L.epQ s2 ptr).end = dest
  · simp only [if_pos htl, eQ, obj.Ep.set_queue.ok, bind_ok, eN, obj.Tcb.set_ep_next.ok, eP,
      obj.Tcb.set_ep_prev.ok]
    unfold epFast; simp only [htl, ↓reduceIte]; rfl
  · rw [if_neg htl, obj.Tcb.ep_next.guard (gS := gS) dest s2 hnx, obj.Tcb.ep_next.ok, bind_ok,
      obj.Tcb.set_ep_prev.guard (gS := gS) _ s2 _ (hpv htl)]
    simp only [obj.Tcb.set_ep_prev.ok, bind_ok, eQ, obj.Ep.set_queue.ok, eN, obj.Tcb.set_ep_next.ok, eP]
    unfold epFast; simp only [htl, ↓reduceIte]; rfl

/-! ## From the dequeue to the handler running -/

/-- **`faultTail2G` on `gS` for a VM fault, to the handler `Running`** (`faultTail2G_eq` on the guarded
store). -/
theorem faultTail2G.guard_vm (X : S) (a : A) (t : obj.Tcb) (ty dest r badge : U64)
    {rb sent : U64} {S6 S7 S8 : S} {mi : msginfo.MessageInfo}
    (hbuf : msg.lookup_ipc_buffer st X true dest = ok rb)
    (hmrs : faults.set_mrs_fault st ar X a t dest rb = ok (sent, S6))
    (hmi : msginfo.MessageInfo.new ty 0#u64 0#u64 sent = ok mi)
    (hS7 : msg.set_msg_info st S6 dest mi = ok S7)
    (hS8 : obj.Tcb.set_reg st dest S7 layout.reg.BADGE badge = ok S8)
    (hib : R (core.num.U64.wrapping_add dest 3512#u64))
    (hbs : ∀ sl, obj.Tcb.slot dest layout.tcb.SLOT_BUFFER = ok sl → R sl ∧ R (core.num.U64.wrapping_add sl 8#u64))
    (hty : obj.Tcb.fault_type st t X = ok fl4_abi.consts.fault.VMFault)
    (r0 : R (core.num.U64.wrapping_add t 3376#u64)) (r1 : R (core.num.U64.wrapping_add t 3384#u64))
    (r2 : R (core.num.U64.wrapping_add t 3392#u64)) (r3 : R (core.num.U64.wrapping_add t 3400#u64))
    (rip : R (regA t layout.reg.FAULT_IP))
    (hmr : ∀ i q : U64, i.val < 4 → msg.msg_register i = ok q → W (regA dest q))
    (hmw : W (regA dest layout.reg.MSG_INFO)) (hbd : W (regA dest layout.reg.BADGE))
    (hrt : W (core.num.U64.wrapping_add r layout.reply.TCB))
    (hsd : ∀ v, (v = sched.TS_INACTIVE ∨ v = sched.TS_RUNNING) → SWr gS st dest v)
    (hst : SWr gS st t sched.TS_BLOCKED_ON_REPLY)
    (hrp : W (core.num.U64.wrapping_add t 3360#u64)) :
    faultTail2G gS ar X a t ty dest r badge =
      faultTail3 gS ar (L.wr (fS13 (L := L) (fS10 (L := L) S8 dest r) t r) (stA dest) sched.TS_RUNNING) a dest := by
  have eR : ∀ Y v, obj.Reply.set_tcb gS r Y v = ok (L.wr Y (rTcbA r) v) := fun Y v => by
    rw [obj.Reply.set_tcb.guard (gS := gS) r Y v hrt]; exact eq_of_spec_fd (obj.Reply.set_tcb.spec (L := L) Y r v)
  have eSi : ∀ Y, obj.Tcb.set_state gS dest Y sched.TS_INACTIVE = ok (L.wr Y (stA dest) sched.TS_INACTIVE) :=
    fun Y => by
      rw [obj.Tcb.set_state.guardV dest Y _ (hsd _ (Or.inl rfl))]
      exact eq_of_spec_fd (obj.Tcb.set_state.spec (L := L) Y dest _)
  have eSr : ∀ Y, obj.Tcb.set_state gS dest Y sched.TS_RUNNING = ok (L.wr Y (stA dest) sched.TS_RUNNING) :=
    fun Y => by
      rw [obj.Tcb.set_state.guardV dest Y _ (hsd _ (Or.inr rfl))]
      exact eq_of_spec_fd (obj.Tcb.set_state.spec (L := L) Y dest _)
  have eSt : ∀ Y, obj.Tcb.set_state gS t Y sched.TS_BLOCKED_ON_REPLY =
      ok (L.wr Y (stA t) sched.TS_BLOCKED_ON_REPLY) := fun Y => by
    rw [obj.Tcb.set_state.guardV t Y _ hst]; exact eq_of_spec_fd (obj.Tcb.set_state.spec (L := L) Y t _)
  have eRo : ∀ Y v, obj.Tcb.set_reply_obj gS t Y v = ok (L.wr Y (replyA t) v) := fun Y v => by
    rw [obj.Tcb.set_reply_obj.guard (gS := gS) t Y v hrp]
    exact eq_of_spec_fd (obj.Tcb.set_reply_obj.wr (L := L) Y t v)
  unfold faultTail2G
  rw [msg.lookup_ipc_buffer.guard (gS := gS) X true dest hib hbs, hbuf, bind_ok,
    faults.set_mrs_fault.guard_vm (gS := gS) ar X a t dest rb hty r0 r1 r2 r3 rip hmr, hmrs]
  simp only [bind_ok, uncurry_apply_pair]
  rw [hmi, bind_ok, msg.set_msg_info.guard (gS := gS) S6 dest mi hmw, hS7, bind_ok,
    obj.Tcb.set_reg.guard (gS := gS) dest S7 _ _ hbd, hS8, bind_ok]
  simp only [eR, eSi, eSr, eSt, eRo, bind_ok]
  unfold faultTail3 fS13 fS10; rfl

/-! ## From the handler running -/

/-- **`t3Pre` on `gS`**: `dest`'s `SC`, its SC's `SPORADIC` word, the node's `CUR_SC`, `unblock_check` (a
hypothesis at the state it runs from, when the SC is sporadic), `dest`'s scheduler links. -/
theorem t3Pre.guard (s14 : S) (dest : U64) (hsc : R (scA dest))
    (hsp : R (sporA (L.mem s14 (scA dest)))) (hcs : R (L.nodeAt s14 (L.cpu s14) layout.node.CUR_SC))
    (hub : sporadic.sc_sporadic st s14 (L.mem s14 (scA dest)) = ok true →
      sporadic.unblock_check gS s14 (L.mem s14 (scA dest)) = sporadic.unblock_check st s14 (L.mem s14 (scA dest)))
    (hsn : W (core.num.U64.wrapping_add dest 3480#u64)) (hspv : W (core.num.U64.wrapping_add dest 3488#u64)) :
    t3Pre gS s14 dest = t3Pre st s14 dest := by
  have eN : ∀ Y v, obj.Tcb.set_sched_next gS dest Y v = obj.Tcb.set_sched_next st dest Y v :=
    fun Y v => obj.Tcb.set_sched_next.guard (gS := gS) dest Y v hsn
  have eP : ∀ Y v, obj.Tcb.set_sched_prev gS dest Y v = obj.Tcb.set_sched_prev st dest Y v :=
    fun Y v => obj.Tcb.set_sched_prev.guard (gS := gS) dest Y v hspv
  unfold t3Pre
  rw [obj.Tcb.sc.guard (gS := gS) dest s14 hsc, eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s14 dest), bind_ok, bind_ok,
    sporadic.sc_sporadic.guard (gS := gS) s14 _ hsp, sched.cur_sc.guard (gS := gS) s14 hcs]
  simp only [eN, eP]
  refine bind_guard_congr rfl fun b2 hb2 => ?_
  by_cases hb : b2 = true
  · subst hb; rw [hub hb2]
  · rw [if_neg hb, if_neg hb]

/-- **`faultTail3` on `gS`** is the real one, given `t3Pre` agrees and `switch_to` agrees at the real
pre-switch state. -/
theorem faultTail3.guard_eq (s14 : S) (a : A) (dest : U64) (hpre : t3Pre gS s14 dest = t3Pre st s14 dest)
    (hsw : ∀ s17, t3Pre st s14 dest = ok s17 →
      fastpath.switch_to gS ar s17 a dest = fastpath.switch_to st ar s17 a dest) :
    faultTail3 gS ar s14 a dest = faultTail3 st ar s14 a dest := by
  rw [faultTail3_pre, faultTail3_pre, hpre]
  exact bind_guard_congr rfl fun s17 h17 => by rw [hsw s17 h17]

end

/-! ## The queue head of an accepted run -/

section acc
open Fl4ProofsA64.P2.OwnMap (KLayout GateField TimerField GField)
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {ar : machine.Arch A}
variable {K : KLayout} {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {Locks : S → U64 → Prop}

/-- **The handler an accepted run dequeues is homed here**: its `REPLY_OBJ` and `IN_QUEUES` are in the entry
state's read set, i.e. `HeadRd (VmRS s)` after the entry's `update_timestamp` (`vm_local_gs_of`'s `hH`). -/
theorem vm_headRd_acc (hA : P0.ArchTotal ar) {s : S} (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
    {a : A} {addr code : U64} {s' : S} {a' : A}
    (h : syscall.handle_vm_fault_local st ar s a addr code = ok (true, s', a')) :
    ∀ X1 a1, sched.update_timestamp st ar s a = ok (X1, a1) →
      HeadRd (st := st) (VmRS (st := st) K Locks s) X1 := by
  intro X1 a1 eu
  obtain ⟨X, a2, b, eu', -, hb0, hb1⟩ := vm_local_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff (eu.symm.trans eu'))
  have hb : b = true := by
    cases b
    · have := hb0 rfl; simp at this
    · rfl
  obtain ⟨_, _, f, -, -, -, hv⟩ := hb1 hb
  obtain ⟨ptr, badge, dest, rr, C, -⟩ := vm_fault_acc st ar hv
  have D := vm_rdOf hA P eu
  intro sl ptr' badge' x' y' g' gr' hsl hcap hst
  obtain ⟨sl0, x, y, g, gr, hsl0, hcap0, -⟩ := C.cap
  obtain rfl : sl = sl0 := ok_inj_ff (hsl.symm.trans hsl0)
  have ec := ok_inj_ff (hcap.symm.trans hcap0)
  injection ec with e1
  subst e1
  have hdT := (D.ep sl ptr' badge' x' y' g' gr' hsl hcap).2.2 hst
  have hhd := C.head
  rw [ep_head_ok] at hhd
  have edest := ok_inj_ff hhd
  rw [edest] at hdT ⊢
  have haff := (here_facts (L := L) C.here).aff
  exact ⟨D.home dest hdT haff 3360#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
      (by simp [GField]),
    D.home dest hdT haff 3592#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
      (by simp [GField])⟩

end acc

end Fl4ProofsA64.P2.PathObl
