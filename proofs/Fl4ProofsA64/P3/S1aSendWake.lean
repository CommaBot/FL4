import Fl4ProofsA64.P3.EpCopyMrsA
import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4ProofsA64.P2.VrunAWalk
import Fl4ProofsA64.P1.QueueEp

/-!
P3 (aarch64, W36 slot 5): **the parts of a `Send` that wakes the one waiting receiver** (c3, mainline steps 10–11).

* `EpWaiter st e r s`: the endpoint `e` is receiving, its only waiter is `r`, and `r` is blocked on `e` (what step 10 concludes and step 11 assumes).
* `endpoint.ep_dequeue.single`: removing the only waiter leaves the endpoint idle.
* `ipc.do_ipc_transfer.short`: a message of at most four registers, no extra caps, a sender without an IPC buffer: the registers, `MSG_INFO` and the badge of the receiver.

Premises: hypotheses only. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P3.Endp Fl4SpecA64

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T : Set U64}

local notation "wa" => core.num.U64.wrapping_add

/-- **`r` is the only waiter of the endpoint `e`, blocked in a receive.** Offsets of `r`: `3328` state, `3336` block object, `3360` reply object, `3592` queue flags. -/
structure EpWaiter (st : machine.Store S) [L : LawfulStore st] (e r : U64) (s : S) : Prop where
  head : L.mem s (epHeadA e) = r
  tail : L.mem s (epTSA e) = r ||| 2#u64
  next : L.mem s (nextA .Ep r) = 0#u64
  prev : L.mem s (prevA .Ep r) = 0#u64
  state : L.mem s (stA r) = sched.TS_BLOCKED_ON_RECV
  block : L.mem s (core.num.U64.wrapping_add r 3336#u64) = e
  reply : L.mem s (core.num.U64.wrapping_add r 3360#u64) = 0#u64
  inq : L.mem s (inqA r) = 0#u64

/-- The tail word of a one-waiter receive queue splits into the end `r` and the state `2`. -/
theorem tail_recv {r : U64} (h : r.val % 4 = 0) :
    (r ||| 2#u64) &&& ~~~3#u64 = r ∧ (r ||| 2#u64) &&& 3#u64 = 2#u64 := by
  have e2 : (2#u64 : U64) = 2#u64 &&& 3#u64 := by
    apply eq_of_bv; simp only [UScalar.bv_and]; rfl
  have er : r = r &&& ~~~3#u64 := (mask_of_aligned h).symm
  constructor
  · conv_lhs => rw [er, e2]
    rw [ts_end, mask_of_aligned h]
  · conv_lhs => rw [er, e2]
    rw [ts_state]; exact e2.symm

/-- **Removing the only waiter** empties the queue (`HEAD = 0`, `TAIL_STATE = 0`) and clears the waiter's links. -/
theorem endpoint.ep_dequeue.single (s : S) {e r : U64} (hr4 : r.val % 4 = 0)
    (hh : L.mem s (epHeadA e) = r) (ht : L.mem s (epTSA e) = r ||| 2#u64) :
    endpoint.ep_dequeue st s e r ⦃ s' => s' =
      L.wr (L.wr (L.wr (L.wr s (nextA .Ep r) 0#u64) (prevA .Ep r) 0#u64) (epHeadA e) 0#u64) (epTSA e) 0#u64 ⦄ := by
  obtain ⟨te, -⟩ := tail_recv hr4
  have hq : L.epQ s e = ⟨r, r⟩ := by simp only [LawfulStore.epQ, hh, ht, te]
  unfold endpoint.ep_dequeue
  refine WP.spec_bind (endpoint.get_queue.spec (st := st) s e) ?_
  intro q hq'
  rw [hq] at hq'
  subst hq'
  refine WP.spec_bind (obj.Ep.state.spec (st := st) s e) ?_
  intro v _
  refine WP.spec_bind (tcbqueue.remove.eq (st := st) s .Ep ⟨r, r⟩ r) ?_
  rintro ⟨q1, s1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  have hrm : removeF st s .Ep ⟨r, r⟩ r = (⟨0#u64, 0#u64⟩, L.wr (L.wr s (nextA .Ep r) 0#u64) (prevA .Ep r) 0#u64) := by
    simp [removeF]
  rw [hrm] at h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  have he : tcbqueue.Queue.is_empty ⟨0#u64, 0#u64⟩ = ok true := by
    simp [tcbqueue.Queue.is_empty, obj.Tcb.is_null]
  simp only [uncurry_apply_pair, he, bind_ok, ↓reduceIte]
  refine WP.spec_mono (endpoint.set_queue.spec (st := st) _ e _ _) fun s' h => ?_
  rw [h]
  simp [obj.EP_IDLE]

/-- The words `do_ipc_transfer` writes in the short case: the message registers, `MSG_INFO` and the badge of the receiver. -/
def XferW (r b : U64) : Prop :=
  RcvMRA r b ∨ b = Endp.regA r layout.reg.MSG_INFO ∨ b = Endp.regA r layout.reg.BADGE

/-- **A short message from a sender without an IPC buffer** (at most four registers, no extra caps). -/
theorem ipc.do_ipc_transfer.short {A : Type} {ar : machine.Arch A} (hP : TcbPlaced T) (s : S) (a : A)
    {t r e bd rb lb n w : U64} {grant : Bool} (htT : t ∈ T) (hrT : r ∈ T) (hne : t ≠ r) (hn : n.val ≤ 4)
    (hrb : msg.lookup_ipc_buffer st s true r = ok rb)
    (hft : obj.Tcb.fault_type st t s = ok fl4_abi.consts.fault.NullFault)
    (hsb : msg.lookup_ipc_buffer st s false t = ok 0#u64)
    (hmi : msg.msg_info st s t = ok { label := lb, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n })
    (hw : msginfo.MessageInfo.to_word { label := lb, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n } = ok w) :
    ipc.do_ipc_transfer st ar s a t e bd grant r ⦃ s' =>
      (∀ reg ∈ msg_registers.take n.val, L.mem s' (Endp.regA r (regIdxA reg)) = L.mem s (Endp.regA t (regIdxA reg))) ∧
      L.mem s' (Endp.regA r layout.reg.MSG_INFO) = w ∧ L.mem s' (Endp.regA r layout.reg.BADGE) = bd ∧
      WritesIn st s s' (XferW r) ⦄ := by
  have hE : EPlaced T (∅ : Set U64) ∅ (∅ : Set (U64 × Word)) :=
    { tcb := hP, ep := by simp, rep := by simp, et := by simp, rt := by simp, er := by simp,
      balign := by rintro b ⟨bp, h, -⟩; exact absurd h (by simp),
      bt := by rintro b ⟨bp, h, -⟩; exact absurd h (by simp),
      be := by simp, br := by simp, binj := by simp }
  have hra := hP r hrT
  unfold ipc.do_ipc_transfer
  rw [hrb, bind_ok, hft, bind_ok, if_pos rfl, hsb, bind_ok]
  unfold ipc.do_normal_transfer
  rw [hmi, bind_ok]
  have hlk := Fl4ProofsA64.P2.PathObl.ipc.lookup_extra_caps.zero st s t 0#u64
    (info := { label := lb, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n }) rfl
  cases grant <;> simp only [Bool.false_eq_true, ↓reduceIte, hlk, bind_ok]
  all_goals
    unfold msg.copy_mrs
    rw [Std.bind_assoc]
    refine WP.spec_bind (copy_mrs_loop0_specA (L := L) hE s htT hrT hne n) ?_
    rintro ⟨s1, i⟩ ⟨hi, hregs, hag, hwr⟩
    simp only at hi hregs hag hwr
    have hin : i = n := UScalar.eq_of_val_eq (by omega)
    simp only [uncurry_apply_pair, ↓reduceIte, ite_self, bind_ok]
    have htc : ipc.transfer_caps st s1 { label := lb, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n }
        ipc.NO_EXTRA_CAPS e r rb =
        ok ({ label := lb, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n }, s1) := by
      simp [ipc.transfer_caps, msginfo.MessageInfo.new, ipc.NO_EXTRA_CAPS, Array.index_usize, Array.make, obj.Slot.is_null]
    rw [htc, bind_ok]
    simp only [uncurry_apply_pair]
    subst hin
    unfold msg.set_msg_info
    rw [hw, bind_ok, set_reg_eqA, bind_ok, set_reg_eqA]
    simp only [WP.spec_ok]
    have iMI : layout.reg.MSG_INFO.val < 37 := by simp [layout.reg.MSG_INFO, layout.reg.X1]
    have iBD : layout.reg.BADGE.val < 37 := by simp [layout.reg.BADGE, layout.reg.X0]
    have aMI : Aligned (Endp.regA r layout.reg.MSG_INFO) := (regA_tf hra iMI).1
    have aBD : Aligned (Endp.regA r layout.reg.BADGE) := (regA_tf hra iBD).1
    have ne_of : ∀ {i j : U64}, i.val < 37 → j.val < 37 → i.val ≠ j.val → (Endp.regA r i).val ≠ (Endp.regA r j).val := by
      intro i j h1 h2 h3
      rw [regA_val hra h1, regA_val hra h2]; omega
    have hMB : layout.reg.MSG_INFO.val ≠ layout.reg.BADGE.val := by
      simp [layout.reg.MSG_INFO, layout.reg.BADGE, layout.reg.X0, layout.reg.X1]
    refine ⟨fun reg hreg => ?_, ?_, L.mem_wr_same aBD, ?_⟩
    · have h1 : (regIdxA reg).val ≠ layout.reg.MSG_INFO.val ∧ (regIdxA reg).val ≠ layout.reg.BADGE.val := by
        have : reg ∈ msg_registers := List.mem_of_mem_take hreg
        revert this
        simp only [msg_registers, msgRegisters, Register.x2ToX5, List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl | rfl | rfl) <;> constructor <;> simp [regIdxA, layout.reg.MSG_INFO, layout.reg.BADGE, layout.reg.X0, layout.reg.X1]
      have ar : Aligned (Endp.regA r (regIdxA reg)) := (regA_tf hra (regIdxA_lt reg)).1
      rw [L.mem_wr_ne aBD ar (ne_of iBD (regIdxA_lt reg) (Ne.symm h1.2)),
        L.mem_wr_ne aMI ar (ne_of iMI (regIdxA_lt reg) (Ne.symm h1.1)), hregs reg, if_pos hreg]
    · rw [L.mem_wr_ne aBD aMI (ne_of iBD iMI (Ne.symm hMB)), L.mem_wr_same aMI]
    · refine ⟨by rw [L.ksb_wr, L.ksb_wr]; exact hwr.1, by rw [L.cpu_wr, L.cpu_wr]; exact hwr.2.1, fun b hb hnb => ?_⟩
      rw [L.mem_wr_ne aBD hb (fun h => hnb (Or.inr (Or.inr (UScalar.eq_of_val_eq h.symm)))),
        L.mem_wr_ne aMI hb (fun h => hnb (Or.inr (Or.inl (UScalar.eq_of_val_eq h.symm))))]
      exact hag b hb fun h => hnb (Or.inl h)

/-- The words `send_ipc` writes when it wakes the one waiter `r` of `e` (with `r`'s ready queue empty and the action `RESUME_CURRENT`). -/
def SendIpcW (st : machine.Store S) [L : LawfulStore st] (s : S) (e r b : U64) : Prop :=
  b = epHeadA e ∨ b = epTSA e ∨ XferW r b ∨ b = nextA .Ep r ∨ b = prevA .Ep r ∨ b = stA r ∨
    b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION

/-- A word that is neither an endpoint word of `e` nor a word of the TCB `r`. -/
def OutsideEpTcb (e r b : U64) : Prop :=
  b ≠ epHeadA e ∧ b ≠ epTSA e ∧ ∀ K : U64, K.val < 4096 → b ≠ core.num.U64.wrapping_add r K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **`send_ipc` of a short message to the one receiver waiting on `e`** (no call, no donation): the registers go over, the endpoint is idle,
`r` is `Running` and is the scheduler action. The reads of `do_ipc_transfer` are premises at the state after the dequeue. -/
theorem endpoint.send_ipc.wake {A : Type} {ar : machine.Arch A} (hP : TcbPlaced T) (s : S) (a : A)
    {e r t osc rb lb n w bd : U64} {blk cg cgr : Bool} (htT : t ∈ T) (hrT : r ∈ T) (hne : t ≠ r)
    (hE : EpPlaced T e) (hN : NodePlaced st T s (L.cpu s))
    (hW : EpWaiter st e r s) (hn : n.val ≤ 4)
    (hrb : msg.lookup_ipc_buffer st
      (L.wr (L.wr (L.wr (L.wr s (nextA .Ep r) 0#u64) (prevA .Ep r) 0#u64) (epHeadA e) 0#u64) (epTSA e) 0#u64) true r = ok rb)
    (hsb : msg.lookup_ipc_buffer st
      (L.wr (L.wr (L.wr (L.wr s (nextA .Ep r) 0#u64) (prevA .Ep r) 0#u64) (epHeadA e) 0#u64) (epTSA e) 0#u64) false t = ok 0#u64)
    (hmi : msg.msg_info st
      (L.wr (L.wr (L.wr (L.wr s (nextA .Ep r) 0#u64) (prevA .Ep r) 0#u64) (epHeadA e) 0#u64) (epTSA e) 0#u64) t =
        ok { label := lb, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n })
    (hw : msginfo.MessageInfo.to_word { label := lb, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n } = ok w)
    (hft : L.mem s (faultA t) = fl4_abi.consts.fault.NullFault)
    (hcur : L.curW s = t) (hact : L.actionW s = sched.ACTION_RESUME_CURRENT)
    (hsc : L.mem s (scA r) = osc) (hosc0 : osc ≠ 0#u64) (hspor : L.mem s (sporA osc) = 0#u64)
    (haff : L.mem s (affA r) = L.cpu s)
    (hdom : L.mem s (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN) = L.mem s (domA r))
    (aSp : Aligned (sporA osc)) (aKs : Aligned (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN))
    (oSp : OutsideEpTcb e r (sporA osc)) (oKs : OutsideEpTcb e r (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN))
    (oCur : OutsideEpTcb e r (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD))
    (oAct : OutsideEpTcb e r (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) :
    endpoint.send_ipc st ar s a blk false bd cg cgr false t e ⦃ s' a' => a' = a ∧
      (∀ reg ∈ msg_registers.take n.val, L.mem s' (Endp.regA r (regIdxA reg)) = L.mem s (Endp.regA t (regIdxA reg))) ∧
      L.mem s' (Endp.regA r layout.reg.MSG_INFO) = w ∧ L.mem s' (Endp.regA r layout.reg.BADGE) = bd ∧
      L.mem s' (stA r) = sched.TS_RUNNING ∧ L.mem s' (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) = r ∧
      L.mem s' (epHeadA e) = 0#u64 ∧ L.mem s' (epTSA e) = 0#u64 ∧
      L.mem s' (nextA .Ep r) = 0#u64 ∧ L.mem s' (prevA .Ep r) = 0#u64 ∧
      WritesIn st s s' (SendIpcW st s e r) ⦄ := by
  have hra := hP r hrT
  have hta := hP t htT
  obtain ⟨aH, aTS⟩ := ep_aligned hE
  have aNx : Aligned (nextA .Ep r) := field_aligned hra (by simp [nextOff]) (by simp [nextOff])
  have aPv : Aligned (prevA .Ep r) := field_aligned hra (by simp [prevOff]) (by simp [prevOff])
  have aSt : Aligned (stA r) := by rw [stA_eq]; exact field_aligned hra (by simp) (by simp)
  have aAct : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) :=
    nodeAt_aligned hN (by rw [act_val]; omega) (by rw [act_val])
  have hr4 : r.val % 4 = 0 := by have := hra.align; omega
  -- the state after the dequeue
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = L.wr (L.wr (L.wr (L.wr s (nextA .Ep r) 0#u64) (prevA .Ep r) 0#u64) (epHeadA e) 0#u64)
      (epTSA e) 0#u64 := ⟨_, rfl⟩
  rw [← hs1] at hrb hsb hmi
  have w1 : WritesIn st s s1 (fun b => b = nextA .Ep r ∨ b = prevA .Ep r ∨ b = epHeadA e ∨ b = epTSA e) := by
    rw [hs1]
    exact ((((writesIn_wr (st := st) (s := s) (v := 0#u64) aNx).trans (writesIn_wr (v := 0#u64) aPv)).trans
      (writesIn_wr (v := 0#u64) aH)).trans (writesIn_wr (v := 0#u64) aTS)).mono fun b h => by tauto
  -- a TCB word of `r` or `t` below the registers or above them is not written by the dequeue
  have epne : ∀ {x : U64}, x ∈ T → ∀ K : U64, K.val < 4096 →
      core.num.U64.wrapping_add x K ≠ epHeadA e ∧ core.num.U64.wrapping_add x K ≠ epTSA e := by
    intro x hx K hK
    have hxa := hP x hx
    have hd := hE.disj x hx
    constructor <;> intro h <;> have := congrArg UScalar.val h
    · rw [field_val hxa hK, epHeadA_val] at this; omega
    · rw [field_val hxa hK, epTSA_val hE] at this; omega
  have keep1 : ∀ {x : U64}, x ∈ T → ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (x = r → K.val ≠ 3496 ∧ K.val ≠ 3504) →
      L.mem s1 (core.num.U64.wrapping_add x K) = L.mem s (core.num.U64.wrapping_add x K) := by
    intro x hx K hK hK8 hlk
    refine w1.mem_eq (field_aligned (hP x hx) hK hK8) ?_
    rintro (h | h | h | h)
    · exact field_ne (hP x hx) hra (K2 := 3496#u64) hK (by simp) (fun e' => by simpa using (hlk e').1) h
    · exact field_ne (hP x hx) hra (K2 := 3504#u64) hK (by simp) (fun e' => by simpa using (hlk e').2) h
    · exact (epne hx K hK).1 h
    · exact (epne hx K hK).2 h
  have out1 : ∀ {b : U64}, Aligned b → OutsideEpTcb e r b → L.mem s1 b = L.mem s b := by
    intro b hb ho
    refine w1.mem_eq hb ?_
    rintro (h | h | h | h)
    · exact ho.2.2 3496#u64 (by simp) h
    · exact ho.2.2 3504#u64 (by simp) h
    · exact ho.1 h
    · exact ho.2.1 h
  have hft1 : obj.Tcb.fault_type st t s1 = ok fl4_abi.consts.fault.NullFault := by
    rw [eq_of_spec_fd (obj.Tcb.fault_type.spec (L := L) s1 t)]
    congr 1
    exact (keep1 htT 3376#u64 (by simp) (by simp) (fun h => absurd h hne)).trans hft
  -- the registers of `r`: not a `XferW` word
  have notX : ∀ {x : U64}, x ∈ T → ∀ K : U64, K.val < 4096 → (x = r → K.val < 256 ∨ 552 ≤ K.val) →
      ¬ XferW r (core.num.U64.wrapping_add x K) := by
    intro x hx K hK hout h
    have hxa := hP x hx
    have key : ∀ i : U64, i.val < 37 → (core.num.U64.wrapping_add x K).val ≠ (Endp.regA r i).val := by
      intro i hi h'
      rw [field_val hxa hK, regA_val hra hi] at h'
      by_cases hxr : x = r
      · subst hxr; have := hout rfl; omega
      · have hne' : x.val ≠ r.val := fun e => hxr (UScalar.eq_of_val_eq e)
        have := hxa.align; have := hra.align; omega
    rcases h with ⟨reg, -, h⟩ | h | h
    · exact key _ (regIdxA_lt reg) h
    · exact key _ (by simp [layout.reg.MSG_INFO, layout.reg.X1]) (congrArg UScalar.val h)
    · exact key _ (by simp [layout.reg.BADGE, layout.reg.X0]) (congrArg UScalar.val h)
  have notXo : ∀ {b : U64}, OutsideEpTcb e r b → ¬ XferW r b := by
    intro b ho h
    have key : ∀ i : U64, i.val < 37 → b.val ≠ (Endp.regA r i).val := by
      intro i hi h'
      have hv : (core.num.U64.wrapping_add r (⟨BitVec.ofNat _ (256 + 8 * i.val)⟩ : U64)).val = (Endp.regA r i).val := by
        have hk : (⟨BitVec.ofNat _ (256 + 8 * i.val)⟩ : U64).val = 256 + 8 * i.val := by
          show (BitVec.ofNat 64 (256 + 8 * i.val)).toNat = _
          rw [BitVec.toNat_ofNat]; omega
        rw [field_val hra (by rw [hk]; omega), hk, regA_val hra hi]; omega
      have hk : (⟨BitVec.ofNat _ (256 + 8 * i.val)⟩ : U64).val < 4096 := by
        show (BitVec.ofNat 64 (256 + 8 * i.val)).toNat < 4096
        rw [BitVec.toNat_ofNat]; omega
      exact ho.2.2 _ hk (UScalar.eq_of_val_eq (h'.trans hv.symm))
    rcases h with ⟨reg, -, h⟩ | h | h
    · exact key _ (regIdxA_lt reg) h
    · exact key _ (by simp [layout.reg.MSG_INFO, layout.reg.X1]) (congrArg UScalar.val h)
    · exact key _ (by simp [layout.reg.BADGE, layout.reg.X0]) (congrArg UScalar.val h)
  have hq : L.epQ s e = ⟨r, r⟩ := by
    simp only [LawfulStore.epQ, hW.head, hW.tail, (tail_recv hr4).1]
  have hst : obj.Ep.state st e s = ok 2#u64 := by
    rw [eq_of_spec_fd (obj.Ep.state.spec (L := L) s e)]
    congr 1
    simp only [LawfulStore.epState, hW.tail, (tail_recv hr4).2]
  have hgq : endpoint.get_queue st s e = ok ⟨r, r⟩ := by
    rw [eq_of_spec_fd (endpoint.get_queue.spec (L := L) s e), hq]
  have hdq : endpoint.ep_dequeue st s e r = ok s1 := by
    obtain ⟨v, hv, hp⟩ := spec_ex_fd (endpoint.ep_dequeue.single (st := st) s hr4 hW.head hW.tail)
    rw [hv, hp, hs1]
  have c0 : ¬ (2#u64 : U64) = obj.EP_IDLE := by
    unfold obj.EP_IDLE; intro h; simpa using congrArg UScalar.val h
  have c1 : ¬ (2#u64 : U64) = obj.EP_SEND := by
    unfold obj.EP_SEND; intro h; simpa using congrArg UScalar.val h
  unfold endpoint.send_ipc
  rw [hst, bind_ok, ite_eq_right c0, ite_eq_right c1, hgq, bind_ok]
  simp only []
  rw [hdq, bind_ok]
  refine WP.spec_bind (ipc.do_ipc_transfer.short (L := L) (ar := ar) hP s1 a htT hrT hne hn hrb hft1 hsb hmi hw) ?_
  intro s2 ⟨hregs, hmiw, hbdw, w2⟩
  have hrep : obj.Tcb.reply_obj st r s2 = ok 0#u64 := by
    rw [eq_of_spec_fd (Fl4ProofsA64.P1.obj.Tcb.reply_obj.spec (L := L) s2 r)]
    congr 1
    refine (w2.mem_eq (field_aligned hra (by simp) (by simp)) (notX hrT 3360#u64 (by simp) (fun _ => by simp))).trans ?_
    exact (keep1 hrT 3360#u64 (by simp) (by simp) (fun _ => by simp)).trans hW.reply
  have hft2 : obj.Tcb.fault_type st t s2 = ok fl4_abi.consts.fault.NullFault := by
    rw [eq_of_spec_fd (obj.Tcb.fault_type.spec (L := L) s2 t)]
    congr 1
    refine (w2.mem_eq (field_aligned hta (by simp) (by simp)) (notX htT 3376#u64 (by simp) (fun h => absurd h hne))).trans ?_
    exact (keep1 htT 3376#u64 (by simp) (by simp) (fun h => absurd h hne)).trans hft
  rw [hrep, bind_ok]
  have i0 : (0#u64 != 0#u64) = false := by simp
  simp only [i0, Bool.false_eq_true, ↓reduceIte, bind_ok, hft2]
  have nf : (fl4_abi.consts.fault.NullFault != fl4_abi.consts.fault.NullFault) = false := by simp
  simp only [nf, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
  -- `set_thread_state r RUNNING`
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = L.wr s2 (stA r) sched.TS_RUNNING := ⟨_, rfl⟩
  have k3 : L.ksb s3 = L.ksb s := by rw [hs3, L.ksb_wr]; exact w2.1.trans w1.1
  have c3 : L.cpu s3 = L.cpu s := by rw [hs3, L.cpu_wr]; exact w2.2.1.trans w1.2.1
  have n3 : ∀ o, L.nodeAt s3 (L.cpu s3) o = L.nodeAt s (L.cpu s) o := fun o => by rw [c3, nodeAt_of_ksb k3]
  have keepT : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 → K.val ≠ 3328 → (K.val < 256 ∨ 552 ≤ K.val) →
      L.mem s3 (core.num.U64.wrapping_add r K) = L.mem s (core.num.U64.wrapping_add r K) := by
    intro K hK hK8 h1 h2 h3 h4
    have a3 := field_aligned hra hK hK8
    rw [hs3, L.mem_wr_ne aSt a3 (by
      rw [stA_eq, field_val hra (by simp), field_val hra hK]; simp; omega)]
    exact (w2.mem_eq a3 (notX hrT K hK (fun _ => h4))).trans (keep1 hrT K hK hK8 (fun _ => ⟨h1, h2⟩))
  have keepO : ∀ {b : U64}, Aligned b → OutsideEpTcb e r b → L.mem s3 b = L.mem s b := by
    intro b hb ho
    rw [hs3, L.mem_wr_ne aSt hb (fun h => ho.2.2 3328#u64 (by simp) (by rw [← stA_eq]; exact (UScalar.eq_of_val_eq h).symm))]
    exact (w2.mem_eq hb (notXo ho)).trans (out1 hb ho)
  have aCur : Aligned (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) :=
    nodeAt_aligned hN (by rw [curth0]; omega) (by rw [curth0])
  have cur3 : L.curW s3 = t := by
    unfold LawfulStore.curW; rw [n3, keepO aCur oCur]; exact hcur
  have sts : sched.set_thread_state st s2 r sched.TS_RUNNING = ok s3 := by
    unfold sched.set_thread_state
    rw [eq_of_spec_fd (obj.Tcb.set_state.spec (L := L) s2 r sched.TS_RUNNING), bind_ok, ← hs3]
    unfold sched.schedule_tcb
    rw [cur_thread_ok, cur3, bind_ok, eq_of_spec_fd (obj.Tcb.eq.spec r t), bind_ok]
    simp [Ne.symm hne]
  rw [sts, bind_ok]
  -- `unblock_sporadic r`: the SC of `r` is not sporadic
  have usp : endpoint.unblock_sporadic st s3 r = ok s3 := by
    unfold endpoint.unblock_sporadic
    have e1 : obj.Tcb.sc st r s3 = ok osc := by
      rw [eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s3 r)]
      congr 1
      exact (keepT 3464#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hsc
    have e2 : sporadic.sc_sporadic st s3 osc = ok false := by
      obtain ⟨b, hb, hp⟩ := spec_ex_fd (sporadic.sc_sporadic.spec (st := st) s3 osc)
      rw [hb]
      cases b
      · rfl
      · exact absurd ((keepO aSp oSp).trans hspor) (hp rfl).2
    rw [e1, bind_ok, e2, bind_ok]
    simp
  rw [usp, bind_ok]
  -- `possible_switch_to r`: sets the action
  have aA : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) := aAct
  have pst : sched.possible_switch_to st s3 r = ok (L.wr s3 (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) r) := by
    unfold sched.possible_switch_to
    have e1 : obj.Tcb.sc st r s3 = ok osc := by
      rw [eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s3 r)]
      congr 1
      exact (keepT 3464#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hsc
    have e2 : sched.in_release_queue st s3 r = ok false := by
      unfold sched.in_release_queue
      rw [eq_of_spec_fd (obj.Tcb.in_queues.spec (L := L) s3 r), bind_ok]
      have : L.mem s3 (inqA r) = 0#u64 :=
        (keepT 3592#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hW.inq
      rw [this]
      simp [lift, sched.Q_RELEASE]
    have e3 : sched.cur_domain st s3 = ok (L.mem s (domA r)) := by
      unfold sched.cur_domain
      rw [eq_of_spec_fd (obj.ks_get.spec (L := L) s3 _), k3]
      congr 1
      exact (keepO aKs oKs).trans hdom
    have e4 : obj.Tcb.domain st r s3 = ok (L.mem s (domA r)) := by
      rw [eq_of_spec_fd (obj.Tcb.domain.spec (L := L) s3 r)]
      congr 1
      exact keepT 3432#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have e5 : obj.Tcb.affinity st r s3 = ok (L.cpu s) := by
      rw [eq_of_spec_fd (obj.Tcb.affinity.spec (L := L) s3 r)]
      congr 1
      exact (keepT 3520#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans haff
    have e6 : sched.action st s3 = ok sched.ACTION_RESUME_CURRENT := by
      rw [eq_of_spec_fd (sched.action.spec (L := L) s3)]
      congr 1
      unfold LawfulStore.actionW; rw [n3, keepO aAct oAct]; exact hact
    rw [e1, bind_ok, ite_eq_right hosc0, e2, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [e3, bind_ok, e4, bind_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [e5, bind_ok, L.cur_cpu_eq, bind_ok, c3]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [e6, bind_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [eq_of_spec_fd (sched.set_action.spec (L := L) s3 r), n3]
  rw [pst, bind_ok]
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = L.wr s3 (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) r := ⟨_, rfl⟩
  rw [← hs4]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  have w3 : WritesIn st s2 s3 (· = stA r) := by rw [hs3]; exact writesIn_wr aSt
  have w4 : WritesIn st s3 s4 (· = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) := by rw [hs4]; exact writesIn_wr aAct
  have wall : WritesIn st s s4 (SendIpcW st s e r) :=
    (((w1.trans w2).trans w3).trans w4).mono fun b h => by
      unfold SendIpcW
      rcases h with (((h | h | h | h) | h) | h) | h <;> tauto
  -- words of `r` that survive the last two writes
  have after : ∀ {b : U64}, Aligned b → b ≠ stA r → b ≠ L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION → L.mem s4 b = L.mem s2 b := by
    intro b hb h1 h2
    exact ((w3.trans w4).mem_eq hb (by rintro (h | h); exacts [h1 h, h2 h]))
  have actne : ∀ K : U64, K.val < 4096 → core.num.U64.wrapping_add r K ≠ L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION :=
    fun K hK h => oAct.2.2 K hK h.symm
  have regne : ∀ i : U64, i.val < 37 → Endp.regA r i ≠ stA r ∧ Endp.regA r i ≠ L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by
    intro i hi
    constructor
    · intro h
      have := congrArg UScalar.val h
      rw [regA_val hra hi, stA_eq, field_val hra (by simp)] at this
      simp at this; omega
    · intro h
      have hk : (⟨BitVec.ofNat _ (256 + 8 * i.val)⟩ : U64).val = 256 + 8 * i.val := by
        show (BitVec.ofNat 64 (256 + 8 * i.val)).toNat = _
        rw [BitVec.toNat_ofNat]; omega
      refine actne _ (by rw [hk]; omega) (Eq.trans (UScalar.eq_of_val_eq ?_) h)
      rw [field_val hra (by rw [hk]; omega), hk, regA_val hra hi]; omega
  have reg4 : ∀ i : U64, i.val < 37 → L.mem s4 (Endp.regA r i) = L.mem s2 (Endp.regA r i) := fun i hi =>
    after (regA_tf hra hi).1 (regne i hi).1 (regne i hi).2
  have epw : ∀ {b : U64}, Aligned b → (b = epHeadA e ∨ b = epTSA e ∨ b = nextA .Ep r ∨ b = prevA .Ep r) → ¬ XferW r b →
      b ≠ stA r → b ≠ L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION → L.mem s1 b = 0#u64 → L.mem s4 b = 0#u64 := by
    intro b hb _ hx h1 h2 h0
    exact (after hb h1 h2).trans ((w2.mem_eq hb hx).trans h0)
  have epX : ∀ {b : U64}, (b = epHeadA e ∨ b = epTSA e) → ¬ XferW r b := by
    intro b hb h
    have hd := hE.disj r hrT
    have hbv : b.val = e.val ∨ b.val = e.val + 8 := by
      rcases hb with rfl | rfl
      · exact Or.inl epHeadA_val
      · exact Or.inr (epTSA_val hE)
    have key : ∀ i : U64, i.val < 37 → b.val ≠ (Endp.regA r i).val := by
      intro i hi; rw [regA_val hra hi]; omega
    rcases h with ⟨reg, -, h⟩ | h | h
    · exact key _ (regIdxA_lt reg) h
    · exact key _ (by simp [layout.reg.MSG_INFO, layout.reg.X1]) (congrArg UScalar.val h)
    · exact key _ (by simp [layout.reg.BADGE, layout.reg.X0]) (congrArg UScalar.val h)
  have epSt : ∀ {b : U64}, (b = epHeadA e ∨ b = epTSA e) → b ≠ stA r := by
    intro b hb h
    rw [stA_eq] at h
    rcases hb with rfl | rfl
    · exact (epne hrT 3328#u64 (by simp)).1 h.symm
    · exact (epne hrT 3328#u64 (by simp)).2 h.symm
  have epAct : ∀ {b : U64}, (b = epHeadA e ∨ b = epTSA e) → b ≠ L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by
    intro b hb h
    rcases hb with rfl | rfl
    · exact oAct.1 h.symm
    · exact oAct.2.1 h.symm
  have hne8 : (epTSA e).val ≠ (epHeadA e).val := by rw [epHeadA_val, epTSA_val hE]; omega
  have m1H : L.mem s1 (epHeadA e) = 0#u64 := by
    rw [hs1, L.mem_wr_ne aTS aH hne8, L.mem_wr_same aH]
  have m1T : L.mem s1 (epTSA e) = 0#u64 := by rw [hs1, L.mem_wr_same aTS]
  have linkne : ∀ K : U64, K.val < 4096 → ∀ {l : U64}, l.val < 4096 → K.val ≠ l.val →
      (core.num.U64.wrapping_add r K).val ≠ (core.num.U64.wrapping_add r l).val := by
    intro K hK l hl h
    rw [field_val hra hK, field_val hra hl]; omega
  have lE : ∀ K : U64, K.val < 4096 → (core.num.U64.wrapping_add r K).val ≠ (epHeadA e).val ∧
      (core.num.U64.wrapping_add r K).val ≠ (epTSA e).val := by
    intro K hK
    exact ⟨fun h => (epne hrT K hK).1 (UScalar.eq_of_val_eq h), fun h => (epne hrT K hK).2 (UScalar.eq_of_val_eq h)⟩
  have m1N : L.mem s1 (nextA .Ep r) = 0#u64 := by
    have eN : nextA .Ep r = core.num.U64.wrapping_add r 3496#u64 := rfl
    have eP : prevA .Ep r = core.num.U64.wrapping_add r 3504#u64 := rfl
    rw [hs1, L.mem_wr_ne aTS aNx (by rw [eN]; exact Ne.symm (lE _ (by simp)).2),
      L.mem_wr_ne aH aNx (by rw [eN]; exact Ne.symm (lE _ (by simp)).1),
      L.mem_wr_ne aPv aNx (by rw [eN, eP]; exact linkne _ (by simp) (by simp) (by simp)), L.mem_wr_same aNx]
  have m1P : L.mem s1 (prevA .Ep r) = 0#u64 := by
    have eP : prevA .Ep r = core.num.U64.wrapping_add r 3504#u64 := rfl
    rw [hs1, L.mem_wr_ne aTS aPv (by rw [eP]; exact Ne.symm (lE _ (by simp)).2),
      L.mem_wr_ne aH aPv (by rw [eP]; exact Ne.symm (lE _ (by simp)).1), L.mem_wr_same aPv]
  refine ⟨trivial, fun reg hreg => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, wall⟩
  · have hi := regIdxA_lt reg
    rw [reg4 _ hi, hregs reg hreg]
    have e : Endp.regA t (regIdxA reg) = core.num.U64.wrapping_add t (⟨BitVec.ofNat _ (256 + 8 * (regIdxA reg).val)⟩ : U64) := by
      have hk : (⟨BitVec.ofNat _ (256 + 8 * (regIdxA reg).val)⟩ : U64).val = 256 + 8 * (regIdxA reg).val := by
        show (BitVec.ofNat 64 (256 + 8 * (regIdxA reg).val)).toNat = _
        rw [BitVec.toNat_ofNat]; omega
      apply UScalar.eq_of_val_eq
      rw [field_val hta (by rw [hk]; omega), hk, regA_val hta hi]; omega
    rw [e]
    have hk : (⟨BitVec.ofNat _ (256 + 8 * (regIdxA reg).val)⟩ : U64).val = 256 + 8 * (regIdxA reg).val := by
      show (BitVec.ofNat 64 (256 + 8 * (regIdxA reg).val)).toNat = _
      rw [BitVec.toNat_ofNat]; omega
    exact keep1 htT _ (by rw [hk]; omega) (by rw [hk]; omega) (fun h => absurd h hne)
  · rw [reg4 _ (by simp [layout.reg.MSG_INFO, layout.reg.X1])]; exact hmiw
  · rw [reg4 _ (by simp [layout.reg.BADGE, layout.reg.X0])]; exact hbdw
  · rw [hs4, L.mem_wr_ne aAct aSt (fun h => actne 3328#u64 (by simp) (by rw [← stA_eq]; exact (UScalar.eq_of_val_eq h).symm)),
      hs3, L.mem_wr_same aSt]
  · rw [hs4, L.mem_wr_same aAct]
  · exact epw aH (Or.inl rfl) (epX (Or.inl rfl)) (epSt (Or.inl rfl)) (epAct (Or.inl rfl)) m1H
  · exact epw aTS (Or.inr (Or.inl rfl)) (epX (Or.inr rfl)) (epSt (Or.inr rfl)) (epAct (Or.inr rfl)) m1T
  · refine epw aNx (Or.inr (Or.inr (Or.inl rfl))) (notX hrT 3496#u64 (by simp) (fun _ => by simp)) (fun h => ?_)
      (actne 3496#u64 (by simp)) m1N
    exact field_ne hra hra (K1 := 3496#u64) (K2 := 3328#u64) (by simp) (by simp) (fun _ => by simp) (h.trans (stA_eq r))
  · refine epw aPv (Or.inr (Or.inr (Or.inr rfl))) (notX hrT 3504#u64 (by simp) (fun _ => by simp)) (fun h => ?_)
      (actne 3504#u64 (by simp)) m1P
    exact field_ne hra hra (K1 := 3504#u64) (K2 := 3328#u64) (by simp) (by simp) (fun _ => by simp) (h.trans (stA_eq r))

end

end Fl4ProofsA64.P3
