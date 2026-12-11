import Fl4ProofsA64.P3.S1aSendWakeDisp
import Fl4ProofsA64.P3.S1aSendWakeFin
import Fl4ProofsA64.P3.S1aMainStep7
import Fl4ProofsA64.P3.S1aBudArch
import Fl4ProofsA64.P1.S1aActSendEEnt
import Fl4ProofsA64.P1.S1aCSendEV

/-!
P3 (aarch64, W36 slot 5): **`t`'s `SysSend` to the one receiver waiting on an endpoint as one step of the run relation** (`rc_send_step`, c3, mainline step 11).
`t` stays current (`Running`), the receiver `r` gets the message registers, `MSG_INFO` and the badge, becomes `Running` and is the only thread of the `(cpu, 255)` ready queue; the endpoint is idle.

Premises: **[P]** `clk : ClockStill`. The rest are the previous entry's exit state `E`, `SysPlace`, and word, capability and queue facts at `x`, the state after the entry prefix:
`t`'s `RunCtx0` (at `s`), its registers' content (`cptr`, the message tag), the endpoint cap it invokes, `t`'s null IPC buffer cap, `EpWaiter` (what step 10 concludes), and that the SC and kernel-state words read lie outside the written objects.
Not covered: extra caps, messages longer than four registers, a caller that donates (`Call`). No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4SpecA64
open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- A thread whose IPC buffer slot is empty has no IPC buffer. -/
theorem msg.lookup_ipc_buffer.none (s : S) (rcv : Bool) (t : U64) (h : capA st s (slotIdx t 2#u64) = .Null) :
    msg.lookup_ipc_buffer st s rcv t = ok 0#u64 := by
  have e1 : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok (slotIdx t 2#u64) := by
    unfold obj.Tcb.slot slotIdx layout.tcb.SLOT_BUFFER layout.cte.SIZE; simp [lift]
  obtain ⟨w, ew, -⟩ := W7.R.ST.specEx (P0.obj.Tcb.ipc_buffer.p0 st t s L.total)
  unfold msg.lookup_ipc_buffer
  rw [ew, bind_ok, e1, bind_ok, capA_eq, h, bind_ok]

/-- `msg_info` reads the tag register only. -/
theorem msg.msg_info.congr_reg {s s' : S} {t : U64} (h : obj.Tcb.reg st t s' layout.reg.MSG_INFO = obj.Tcb.reg st t s layout.reg.MSG_INFO) :
    msg.msg_info st s' t = msg.msg_info st s t := by
  unfold msg.msg_info
  rw [h]

end

/-- **The words `t`'s `Send` writes**: `t`'s state word, `send_ipc`'s words and `schedule`'s. -/
def SendStepW (x : BS) (e r t b : U64) : Prop :=
  b = stA t ∨ SendIpcW bst x e r b ∨ AppendPickW bst x t r b

set_option maxHeartbeats 4000000 in
/-- **Mainline step 11: `t` sends a short message to the one receiver `r` waiting on `e`** (module docstring). -/
theorem rc_send_step {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {gslot : U64} (g : S1aG BS)
    {s x : BS} {a : WA} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    {t tsc tcn r osc e cptr slot bl lb n w bd hi ti amt : U64} {rv cg cgr : Bool}
    (ctx : RunCtx0 bst g.H.tcbs t tsc tcn s)
    (hx : x = bL.wr s (Endp.regA t layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem s (regWA t layout.reg.NEXT_IP)) 4#u64))
    (clk : ClockStill (st := bst) AR1 a x)
    -- the previous entry's exit
    (E : S1aExitState bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n0 ia ie K g.Ty s)
    (Pz : SysPlace bst g.H g.Cs g.H.frame g.H.replies g.H.ntfns g.OS s extra gslot)
    -- the sender's SchedContext and the clock budget
    (htsc0 : tsc ≠ 0#u64) (hhi : bL.rhead x tsc = hi) (hamt : bL.mem x (raA tsc hi) = amt)
    (hbud : BudArchOK a x (fun mb => (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val ≤ amt.val ∧
      mb.val ≤ amt.val - (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val))
    (hmax : bL.mem x (maxA tsc) ≠ 0#u64)
    -- the scheduler
    (h : SchedQueuesInv bst g.H.tcbs g.Cs g.H.omega g.H x Q R) (hQ : Q (bL.cpu x) 255#u64 = [])
    (hdt : bL.mem x (wa (bL.ksb x) layout.ks.DOMAIN_TIME) ≠ 0#u64)
    (hpt : bL.mem x (prioA t) = 255#u64) (hat : bL.mem x (affA t) = bL.cpu x)
    -- what `t` passes in its registers
    (hcap : obj.Tcb.reg bst t x layout.reg.CAP = ok cptr)
    (hmi : msg.msg_info bst x t = ok { label := lb, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n })
    (hn : n.val ≤ 4) (hw : msginfo.MessageInfo.to_word { label := lb, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n } = ok w)
    -- the cap, `t`'s buffer and fault
    (hlk : cspace.lookup_slot bst x t cptr = ok (.Ok { slot := slot, bits_left := bl }))
    (hc : obj.Slot.cap bst slot x = ok (.Endpoint e bd true rv cg cgr))
    (hbuf : capA bst x (slotIdx t 2#u64) = .Null) (hft : bL.mem x (faultA t) = fl4_abi.consts.fault.NullFault)
    -- the endpoint and the receiver
    (hE : EpPlaced g.H.tcbs e) (hW : EpWaiter bst e r x) (hrT : r ∈ g.H.tcbs) (hne : t ≠ r)
    (hsc : bL.mem x (scA r) = osc) (hosc0 : osc ≠ 0#u64) (hspor : bL.mem x (sporA osc) = 0#u64)
    (haff : bL.mem x (affA r) = bL.cpu x) (hpr : bL.mem x (prioA r) = 255#u64)
    (hdom : bL.mem x (wa (bL.ksb x) layout.ks.CUR_DOMAIN) = bL.mem x (domA r))
    -- the other words read lie outside the written objects
    (aSp : Aligned (sporA osc)) (aMx : Aligned (maxA tsc))
    (aCD : Aligned (wa (bL.ksb x) layout.ks.CUR_DOMAIN)) (aDT : Aligned (wa (bL.ksb x) layout.ks.DOMAIN_TIME))
    (hOut : ∀ b, b = sporA osc ∨ b = maxA tsc ∨ b = wa (bL.ksb x) layout.ks.CUR_DOMAIN ∨ b = wa (bL.ksb x) layout.ks.DOMAIN_TIME →
      OutsideEpTcb e r b ∧ (∀ K : U64, K.val < 4096 → b ≠ wa t K) ∧ (∀ o : U64, o.val < 4288 → b ≠ bL.nodeAt x (bL.cpu x) o))
    (hEn : ∀ o : U64, o.val < 4288 → bL.nodeAt x (bL.cpu x) o ≠ epHeadA e ∧ bL.nodeAt x (bL.cpu x) o ≠ epTSA e) :
    ∃ (b : Bool) (z : BS) (a' : WA),
      S1aStepAny bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n0 ia ie K g.Ty extra gslot s z ∧
      syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false = ok (b, z, a') ∧
      (∀ reg ∈ msg_registers.take n.val, bL.mem z (Endp.regA r (regIdxA reg)) = bL.mem x (Endp.regA t (regIdxA reg))) ∧
      bL.mem z (Endp.regA r layout.reg.MSG_INFO) = w ∧ bL.mem z (Endp.regA r layout.reg.BADGE) = bd ∧
      bL.curW z = t ∧ bL.actionW z = 0#u64 ∧ bL.mem z (stA t) = sched.TS_RUNNING ∧ bL.mem z (stA r) = sched.TS_RUNNING ∧
      bL.mem z (inqA r) = sched.Q_QUEUED ∧ bL.mem z (inqA t) = 0#u64 ∧
      RunCtx0 bst g.H.tcbs t tsc tcn z ∧ bL.mem z (epHeadA e) = 0#u64 ∧ bL.mem z (epTSA e) = 0#u64 ∧
      bL.mem z (nextA .Ep r) = 0#u64 ∧ bL.mem z (prevA .Ep r) = 0#u64 ∧
      (∃ Q' R', SchedQueuesInv bst g.H.tcbs g.Cs g.H.omega g.H z Q' R' ∧ Q' (bL.cpu x) 255#u64 = [r]) ∧
      WritesIn bst x z (SendStepW x e r t) := by
  have ctxx : RunCtx0 bst g.H.tcbs t tsc tcn x := hx ▸ ctx.wrFip _
  have hP := h.tcbs
  have htT := ctxx.inT
  have hta := ctxx.taddr
  have hra := hP r hrT
  have hN := ctxx.placed
  have aSt : Aligned (stA t) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  have r0 : (0#u64 &&& sched.Q_RELEASE) = 0#u64 := by simp [sched.Q_RELEASE]
  obtain ⟨a1, hnow⟩ := clk
  set s2 := bL.wr x (stA t) sched.TS_RESTART with hs2
  have k2 : bL.ksb s2 = bL.ksb x := LawfulStore.ksb_wr _ _ _
  have c2 : bL.cpu s2 = bL.cpu x := LawfulStore.cpu_wr _ _ _
  have nd2 : ∀ o, bL.nodeAt s2 (bL.cpu s2) o = bL.nodeAt x (bL.cpu x) o := fun o => by rw [c2, nodeAt_of_ksb k2]
  -- words other than `t`'s state at `s2`
  have rd2 : ∀ b, Aligned b → b ≠ stA t → bL.mem s2 b = bL.mem x b := fun b hb hn => wr_off aSt hb hn
  have tfld : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 → bL.mem s2 (wa t K) = bL.mem x (wa t K) :=
    fun K hK h8 hn => rd2 _ (field_aligned hta hK h8) (by
      rw [stA_eq]; exact field_ne (K1 := K) (K2 := 3328#u64) hta hta hK (by simp) (fun _ => by simpa using hn))
  have rfld : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → bL.mem s2 (wa r K) = bL.mem x (wa r K) :=
    fun K hK h8 => rd2 _ (field_aligned hra hK h8) (by
      rw [stA_eq]; exact fun e' => tcb_fields_ne hra hta (Ne.symm hne) hK (by simp) (congrArg UScalar.val e'))
  have ndf : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → bL.mem s2 (bL.nodeAt x (bL.cpu x) o) = bL.mem x (bL.nodeAt x (bL.cpu x) o) :=
    fun o ho h8 => rd2 _ (nodeAt_aligned hN ho h8) (by
      rw [stA_eq]; exact node_ne_field hN ho htT hta (K := 3328#u64) (by simp))
  have epA := ep_aligned hE
  have ep_t : ∀ a, a = epHeadA e ∨ a = epTSA e → a ≠ stA t := by
    intro a ha h'
    have hd := hE.disj t htT
    have tv : (stA t).val = t.val + 3328 := by rw [stA_eq]; exact field_val hta (by simp)
    have := congrArg UScalar.val h'
    rcases ha with rfl | rfl
    · rw [epHeadA_val, tv] at this; omega
    · rw [epTSA_val hE, tv] at this; omega
  have outS : ∀ b, b = sporA osc ∨ b = maxA tsc ∨ b = wa (bL.ksb x) layout.ks.CUR_DOMAIN ∨ b = wa (bL.ksb x) layout.ks.DOMAIN_TIME →
      b ≠ stA t := fun b hb => by rw [stA_eq]; exact (hOut b hb).2.1 3328#u64 (by simp)
  -- the sender and the receiver at `s2`
  have hcur2 : bL.curW s2 = t := by
    unfold LawfulStore.curW; rw [nd2]
    exact (ndf _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).trans ctxx.cur
  have hact2 : bL.actionW s2 = sched.ACTION_RESUME_CURRENT := by
    unfold LawfulStore.actionW; rw [nd2]
    exact (ndf _ (by rw [act_val]; omega) (by rw [act_val])).trans (ctxx.act.trans resume_val.symm)
  have hsc2 : bL.mem s2 (scA t) = tsc := (tfld 3464#u64 (by simp) (by simp) (by simp)).trans ctxx.scw
  have hrm2 : bL.rmax s2 tsc ≠ 0#u64 := by
    show bL.mem s2 (maxA tsc) ≠ 0#u64
    rw [rd2 _ aMx (outS _ (Or.inr (Or.inl rfl)))]; exact hmax
  have hq2 : bL.mem s2 (inqA t) &&& sched.Q_RELEASE = 0#u64 := by
    rw [show bL.mem s2 (inqA t) = bL.mem x (inqA t) from tfld 3592#u64 (by simp) (by simp) (by simp), ctxx.inq]; exact r0
  have hN2 : NodePlaced bst g.H.tcbs s2 (bL.cpu s2) := by rw [c2]; exact hN.ksb k2
  have hW2 : EpWaiter bst e r s2 := by
    exact
      { head := (rd2 _ epA.1 (ep_t _ (Or.inl rfl))).trans hW.head
        tail := (rd2 _ epA.2 (ep_t _ (Or.inr rfl))).trans hW.tail
        next := (rfld 3496#u64 (by simp) (by simp)).trans hW.next
        prev := (rfld 3504#u64 (by simp) (by simp)).trans hW.prev
        state := by rw [stA_eq]; exact (rfld 3328#u64 (by simp) (by simp)).trans (stA_eq r ▸ hW.state)
        block := (rfld 3336#u64 (by simp) (by simp)).trans hW.block
        reply := (rfld 3360#u64 (by simp) (by simp)).trans hW.reply
        inq := (rfld 3592#u64 (by simp) (by simp)).trans hW.inq }
  -- the state after the dequeue
  set s1 := bL.wr (bL.wr (bL.wr (bL.wr s2 (nextA .Ep r) 0#u64) (prevA .Ep r) 0#u64) (epHeadA e) 0#u64) (epTSA e) 0#u64 with hs1
  have aNx : Aligned (nextA .Ep r) := field_aligned hra (by simp [nextOff]) (by simp [nextOff])
  have aPv : Aligned (prevA .Ep r) := field_aligned hra (by simp [prevOff]) (by simp [prevOff])
  have w1 : WritesIn bst x s1 (fun b => b = stA t ∨ b = nextA .Ep r ∨ b = prevA .Ep r ∨ b = epHeadA e ∨ b = epTSA e) := by
    rw [hs1, hs2]
    exact (((((writesIn_wr aSt).trans (writesIn_wr aNx)).trans (writesIn_wr aPv)).trans (writesIn_wr epA.1)).trans
      (writesIn_wr epA.2)).mono fun b hb => by
      rcases hb with (((h | h) | h) | h) | h <;> simp [h]
  have t1 : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 → bL.mem s1 (wa t K) = bL.mem x (wa t K) := by
    intro K hK h8 hn
    refine w1.mem_eq (field_aligned hta hK h8) ?_
    have nr : ∀ K' : U64, K'.val < 4096 → wa t K ≠ wa r K' := fun K' hK' e' =>
      tcb_fields_ne hta hra hne hK hK' (congrArg UScalar.val e')
    have ne : ∀ a, a = epHeadA e ∨ a = epTSA e → wa t K ≠ a := by
      intro a ha h'
      have hd := hE.disj t htT
      have := congrArg UScalar.val h'
      rw [field_val hta hK] at this
      rcases ha with rfl | rfl
      · rw [epHeadA_val] at this; omega
      · rw [epTSA_val hE] at this; omega
    rintro (h' | h' | h' | h' | h')
    · rw [stA_eq] at h'
      exact field_ne (K1 := K) (K2 := 3328#u64) hta hta hK (by simp) (fun _ => by simpa using hn) h'
    · exact nr 3496#u64 (by simp) h'
    · exact nr 3504#u64 (by simp) h'
    · exact ne _ (Or.inl rfl) h'
    · exact ne _ (Or.inr rfl) h'
  obtain ⟨rb, hrb, -⟩ := specEx (P0.msg.lookup_ipc_buffer.p0 bst s1 true r bstTotal)
  have hnull : capA bst s1 (slotIdx t 2#u64) = .Null := by
    have v1 : (slotIdx t 2#u64).val = t.val + 64 := by rw [slotIdx_val hta.fits (by simp)]; simp
    have e1 : slotIdx t 2#u64 = wa t 64#u64 := UScalar.eq_of_val_eq (by rw [v1, field_val hta (by simp)]; simp)
    have e2 : wa (slotIdx t 2#u64) 8#u64 = wa t 72#u64 := by
      refine UScalar.eq_of_val_eq ?_
      rw [e1, field_val hta (K := 72#u64) (by simp), core.num.U64.wrapping_add_val_eq, field_val hta (K := 64#u64) (by simp)]
      have := hta.fits
      simp [U64.size_def, U64.numBits]
      omega
    rw [← hbuf]
    unfold capA
    rw [e2, e1, t1 64#u64 (by simp) (by simp) (by simp), t1 72#u64 (by simp) (by simp) (by simp)]
  have hsb : msg.lookup_ipc_buffer bst s1 false t = ok 0#u64 := msg.lookup_ipc_buffer.none s1 false t hnull
  have hmi2 : msg.msg_info bst s1 t = ok { label := lb, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n } := by
    refine (msg.msg_info.congr_reg ?_).trans hmi
    have hi : layout.reg.MSG_INFO.val < 37 := by simp [layout.reg.MSG_INFO, layout.reg.X1]
    obtain ⟨K, hK, ek⟩ := regA_field hta hi
    have kv : K.val = 256 + 8 * layout.reg.MSG_INFO.val := by
      have e1 := regA_val hta hi
      rw [ek, field_val hta hK] at e1; omega
    rw [tcb_reg_eqA, tcb_reg_eqA]
    show ok (bL.mem s1 (Endp.regA t layout.reg.MSG_INFO)) = ok (bL.mem x (Endp.regA t layout.reg.MSG_INFO))
    have m1 : layout.reg.MSG_INFO.val = 1 := by simp [layout.reg.MSG_INFO, layout.reg.X1]
    rw [ek, t1 K hK (by omega) (by omega)]
  have hft2 : bL.mem s2 (faultA t) = fl4_abi.consts.fault.NullFault := (tfld 3376#u64 (by simp) (by simp) (by simp)).trans hft
  have outE : ∀ b, b = sporA osc ∨ b = maxA tsc ∨ b = wa (bL.ksb x) layout.ks.CUR_DOMAIN ∨ b = wa (bL.ksb x) layout.ks.DOMAIN_TIME →
      OutsideEpTcb e r b := fun b hb => (hOut b hb).1
  have nodeOut : ∀ o : U64, o.val < 4288 → OutsideEpTcb e r (bL.nodeAt s2 (bL.cpu s2) o) := fun o ho => by
    rw [nd2]
    exact ⟨(hEn o ho).1, (hEn o ho).2, fun K hK => node_ne_field hN ho hrT hra hK⟩
  obtain ⟨s3, edisp, regs, mi, bdg, sr, act3, eh, et, nx, pv, st3, wr3, di⟩ :=
    syscall.dispatch_syscall.sendWake (ar := AR1) (st := bst) (T := g.H.tcbs) (x := x) (s2 := s2) a1
      (e := e) (r := r) (t := t) (osc := osc) (c := tsc) (cptr := cptr) (bl := bl) (slot := slot) (lb := lb) (n := n)
      (w := w) (bd := bd) (rb := rb) hP htT hrT hne hn hs2 ctxx.cur hcap hmi hlk hc
      (msg.lookup_ipc_buffer.none x false t hbuf) hcur2 hact2 hsc2 htsc0 hrm2 hq2 hE hN2 hW2 hrb hsb hmi2 hw hft2
      ((rfld 3464#u64 (by simp) (by simp)).trans hsc) hosc0
      ((rd2 _ aSp (outS _ (Or.inl rfl))).trans hspor)
      (by rw [c2]; exact (rfld 3520#u64 (by simp) (by simp)).trans haff)
      (by
        rw [k2, rd2 _ aCD (outS _ (Or.inr (Or.inr (Or.inl rfl))))]
        exact hdom.trans (rfld 3432#u64 (by simp) (by simp)).symm)
      aSp (by rw [k2]; exact aCD) (outE _ (Or.inl rfl)) (by rw [k2]; exact outE _ (Or.inr (Or.inr (Or.inl rfl))))
      (nodeOut _ (by simp [layout.node.CUR_THREAD])) (nodeOut _ (by rw [act_val]; omega))
  -- the entry prefix
  obtain ⟨mb, hmb, -⟩ := specEx (Wit2.ar1_minBudget a1)
  obtain ⟨hcle, hmbc⟩ := hbud a1 hnow mb hmb
  have en : bL.nodeAt s (bL.cpu s) layout.node.CONSUMED = bL.nodeA x layout.node.CONSUMED := by
    unfold LawfulStore.nodeA
    rw [hx, LawfulStore.cpu_wr, nodeAt_of_ksb (LawfulStore.ksb_wr _ _ _)]
  have ect : bL.nodeAt s (bL.cpu s) layout.node.CUR_TIME = bL.nodeA x layout.node.CUR_TIME := by
    unfold LawfulStore.nodeA
    rw [hx, LawfulStore.cpu_wr, nodeAt_of_ksb (LawfulStore.ksb_wr _ _ _)]
  have pre : ∀ P : BS → WA → Prop, P x a1 → S1aPre bst AR1 s a P := fun P hP' =>
    rc_prefix0 (h := hi) (amt := amt) (mb := mb) ctx hnow (by rw [← hx, ect]) (by rw [← hx]; exact hhi)
      (by rw [← hx]; exact hamt) hmb (by rw [← hx, en]; exact hcle) (by rw [← hx, en]; exact hmbc) P (hx ▸ hP')
  have curx : bL.curW x = t := ctxx.cur
  have harm : EpArm bst x cptr :=
    ⟨⟨slot, bl⟩, e, bd, rv, cg, cgr, 0#u64, _, ipc.NO_EXTRA_CAPS, by rw [curx]; exact hlk, hc, by rw [curx]; exact hmi,
      by rw [curx]; exact msg.lookup_ipc_buffer.none x false t hbuf,
      by rw [curx]; exact Fl4ProofsA64.P2.PathObl.ipc.lookup_extra_caps.zero bst x t _ rfl⟩
  have nvm : bL.mem s (stA (bL.curW s)) ≠ sched.TS_RUNNING_VM := by
    rw [ctx.cur, ctx.run]; simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  -- the queue invariant after the decode, from the chain at the entry
  obtain ⟨Q3, R3, q3⟩ : ∃ Q3 R3, SchedQueuesInv bst g.H.tcbs g.Cs g.H.omega g.H s3 Q3 R3 := by
    have ni : bL.idleW s ≠ bL.curW s := by rw [ctx.cur]; exact ctx.nidle
    obtain ⟨⟨Ac, Ub, D⟩, -, hU, -, -, hRV⟩ := S1aExitState.user (extra := extra) (slot := gslot) (s' := s) E ni (W := ∅)
      (by simp) ⟨rfl, rfl, fun _ _ _ => rfl⟩ Pz
    have H := syscall.prefix.addRv Wit2.ar1_total a D Pz hU hRV (Q := fun s2 a2 => s2 = x ∧ a2 = a1)
      (Q' := fun _ _ => ∃ Q3 R3, SchedQueuesInv bst g.H.tcbs g.Cs g.H.omega g.H s3 Q3 R3)
      (fun s2' a2' d Pz2 hU2 hRV2 hq => by
        obtain ⟨Ub', -, D2⟩ := d
        obtain ⟨rfl, -⟩ := hq
        have hCx : CurRun bst s2' := fun _ => by
          rw [curx]
          refine ⟨ctxx.act, ?_, ?_, ?_, ?_, ?_, fun _ => ctxx.csc.trans ctxx.scw.symm⟩
          · rw [ctxx.run]; exact runnable_running
          · rw [ctxx.run]; simp [Blocked, sched.TS_RUNNING, sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_RECV,
              sched.TS_BLOCKED_ON_NTFN]
          · rw [ctxx.run]; simp [sched.TS_RUNNING, sched.TS_BLOCKED_ON_REPLY]
          · rw [ctxx.inq]; simp [sched.Q_QUEUED]
          · rw [ctxx.inq]; exact r0
        have nix : bL.idleW s2' ≠ bL.curW s2' := by rw [curx]; exact ctxx.nidle
        have nvmx : bL.mem s2' (stA (bL.curW s2')) ≠ sched.TS_RUNNING_VM := by
          rw [curx, ctxx.run]; simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
        have hL := LkDec.ofMinX D2 Pz2 hU2 (SnDecMinX'.toMinX D2 Pz2 (SnDecMinX'.ofL hCx nix nvmx hRV2 (SnDecL.ofEp harm)))
        obtain ⟨Dp, Pp⟩ := hL ⟨slot, bl⟩ _ _ _ _ (by rw [curx]; exact hlk) hc (by rw [curx]; exact hmi)
          (by rw [curx]; exact msg.lookup_ipc_buffer.none s2' false t hbuf)
          (by rw [curx]; exact Fl4ProofsA64.P2.PathObl.ipc.lookup_extra_caps.zero bst s2' t _ rfl)
        have V := syscall.decode_invocation.ep_armV (ar := AR1) Wit2.ar1_total D2.I Dp Pp D2.ch.sys D2.ch.sym D2.ch.hks
          hc a1 lb n true false false false 0#u64
        rw [di, WP.spec_ok] at V
        obtain ⟨⟨Q3, R3, q3⟩, -⟩ := V.2.1
        exact ⟨Q3, R3, q3⟩)
      (pre _ ⟨rfl, rfl⟩)
    rw [ctx.cur, tcb_reg_eqA, WP.spec_ok, ut_set_regA, WP.spec_ok, flags_ok, WP.spec_ok] at H
    have H2 := H.2
    rw [← hx, rc_updTs_id ctxx.placed hnow rfl, WP.spec_ok] at H2
    simp only [WP.uncurry'_pair] at H2
    exact H2.2
  -- the words of `x` that `dispatch` keeps
  set y := bL.wr s3 (stA t) sched.TS_RUNNING with hy
  have ky : bL.ksb y = bL.ksb x := by rw [hy, LawfulStore.ksb_wr]; exact wr3.1.trans k2
  have cy : bL.cpu y = bL.cpu x := by rw [hy, LawfulStore.cpu_wr]; exact wr3.2.1.trans c2
  have ndy : ∀ o, bL.nodeAt y (bL.cpu y) o = bL.nodeAt x (bL.cpu x) o := fun o => by rw [cy, nodeAt_of_ksb ky]
  have Wy : WritesIn bst x y (fun b => b = stA t ∨ SendIpcW bst x e r b) := by
    rw [hy]
    refine (((writesIn_wr aSt).trans wr3).trans (writesIn_wr aSt)).mono fun b hb => ?_
    rcases hb with (h' | h') | h'
    · exact Or.inl h'
    · refine Or.inr ?_
      unfold SendIpcW at h' ⊢
      rwa [nd2] at h'
    · exact Or.inl h'
  have keep : ∀ b, Aligned b → b ≠ stA t → OutsideEpTcb e r b → b ≠ bL.nodeAt x (bL.cpu x) layout.node.SCHED_ACTION →
      bL.mem y b = bL.mem x b := by
    intro b hb h1 h2 h3
    refine Wy.mem_eq hb ?_
    rintro (h' | h' | h' | h' | h' | h' | h' | h')
    · exact h1 h'
    · exact h2.1 h'
    · exact h2.2.1 h'
    · have reg_off : ∀ i : U64, i.val < 37 → b ≠ Endp.regA r i := fun i hi' e' => by
        obtain ⟨K, hK, ek⟩ := regA_field hra hi'
        exact h2.2.2 K hK (e'.trans ek)
      rcases h' with h' | h' | h'
      · obtain ⟨reg, -, h'⟩ := h'
        exact reg_off _ (regIdxA_lt reg) (UScalar.eq_of_val_eq h')
      · exact reg_off _ (by simp [layout.reg.MSG_INFO, layout.reg.X1]) h'
      · exact reg_off _ (by simp [layout.reg.BADGE, layout.reg.X0]) h'
    · exact h2.2.2 3496#u64 (by simp) h'
    · exact h2.2.2 3504#u64 (by simp) h'
    · rw [stA_eq] at h'; exact h2.2.2 3328#u64 (by simp) h'
    · exact h3 h'
  -- TCB words outside the registers, the state and the links
  have uOff : ∀ u ∈ g.H.tcbs, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val < 256 ∨ 552 ≤ K.val) →
      K.val ≠ 3328 → K.val ≠ 3496 → K.val ≠ 3504 → bL.mem y (wa u K) = bL.mem x (wa u K) := by
    intro u hu K hK h8 hreg n1 n2 n3
    have hua := hP u hu
    have hd := hE.disj u hu
    refine Wy.mem_eq (field_aligned hua hK h8) ?_
    have same : ∀ v : U64, TcbAddr v → ∀ K' : U64, K'.val < 4096 → K.val ≠ K'.val → wa u K ≠ wa v K' := by
      intro v hv K' hK' hn e'
      by_cases huv : u = v
      · subst huv; exact field_ne (K1 := K) (K2 := K') hua hua hK hK' (fun _ => hn) e'
      · exact tcb_fields_ne hua hv huv hK hK' (congrArg UScalar.val e')
    have noreg : ∀ i : U64, i.val < 37 → wa u K ≠ Endp.regA r i := by
      intro i hi' e'
      have := congrArg UScalar.val e'
      by_cases hur : u = r
      · subst hur; rw [field_val hua hK, regA_val hra hi'] at this; omega
      · exact regA_ne_field hra hua hur hi' hK e'
    have noep : wa u K ≠ epHeadA e ∧ wa u K ≠ epTSA e := by
      constructor <;> intro e' <;> have := congrArg UScalar.val e' <;> rw [field_val hua hK] at this
      · rw [epHeadA_val] at this; omega
      · rw [epTSA_val hE] at this; omega
    rintro (h' | h' | h' | h' | h' | h' | h' | h')
    · rw [stA_eq] at h'; exact same t hta 3328#u64 (by simp) (by simpa using n1) h'
    · exact noep.1 h'
    · exact noep.2 h'
    · rcases h' with h' | h' | h'
      · obtain ⟨reg, -, h'⟩ := h'
        exact noreg _ (regIdxA_lt reg) (UScalar.eq_of_val_eq h')
      · exact noreg _ (by simp [layout.reg.MSG_INFO, layout.reg.X1]) h'
      · exact noreg _ (by simp [layout.reg.BADGE, layout.reg.X0]) h'
    · exact same r hra 3496#u64 (by simp) (by simpa using n2) h'
    · exact same r hra 3504#u64 (by simp) (by simpa using n3) h'
    · rw [stA_eq] at h'; exact same r hra 3328#u64 (by simp) (by simpa using n1) h'
    · exact node_ne_field hN (o := layout.node.SCHED_ACTION) (by simp [layout.node.SCHED_ACTION]) hu hua hK h'.symm
  have nOff : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ layout.node.SCHED_ACTION.val →
      bL.mem y (bL.nodeAt x (bL.cpu x) o) = bL.mem x (bL.nodeAt x (bL.cpu x) o) := by
    intro o ho h8 hn'
    have oo := nodeOut o ho
    rw [nd2] at oo
    refine keep _ (nodeAt_aligned hN ho h8) (by rw [stA_eq]; exact node_ne_field hN ho htT hta (K := 3328#u64) (by simp)) oo ?_
    exact nodeAt_ne hN ho (by rw [act_val]; omega) hn'
  have scOff : ∀ b, Aligned b → (b = sporA osc ∨ b = maxA tsc ∨ b = wa (bL.ksb x) layout.ks.CUR_DOMAIN ∨
      b = wa (bL.ksb x) layout.ks.DOMAIN_TIME) → bL.mem y b = bL.mem x b := fun b hb hb' =>
    keep b hb (outS b hb') (outE b hb') ((hOut b hb').2.2 _ (by rw [act_val]; omega))
  have y3 : ∀ b, Aligned b → b ≠ stA t → bL.mem y b = bL.mem s3 b := fun b hb hn' => wr_off aSt hb hn'
  have stry : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → wa r K ≠ stA t := fun K hK h8 e' => by
    rw [stA_eq] at e'; exact tcb_fields_ne hra hta (Ne.symm hne) hK (by simp) (congrArg UScalar.val e')
  have aStr : Aligned (stA r) := by rw [stA_eq]; exact field_aligned hra (by simp) (by simp)
  have sry : bL.mem y (stA r) = sched.TS_RUNNING := by
    rw [y3 _ aStr (by rw [stA_eq r]; exact stry 3328#u64 (by simp) (by simp))]; exact sr
  have sty : bL.mem y (stA t) = sched.TS_RUNNING := by rw [hy]; exact wr_on aSt
  have qy : SchedQueuesInv bst g.H.tcbs g.Cs g.H.omega g.H y Q3 R3 := by
    have nbr : ¬ Blocked sched.TS_RUNNING := by
      simp [Blocked, sched.TS_RUNNING, sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_RECV, sched.TS_BLOCKED_ON_NTFN]
    have nb : ¬ Blocked (bL.mem s3 (stA t)) := by rw [st3]; exact not_blocked_restart
    have run : Runnable sched.TS_RUNNING := runnable_running
    rw [hy]
    exact (inv_set_state q3 htT nbr (Or.inr nb) ⟨fun _ _ _ _ _ => run, fun _ _ _ => run, fun _ => run⟩).congrX empty_congr
  have hcC : bL.cpu x ∈ g.Cs := h.cur
  have q0 : Q3 (bL.cpu x) 255#u64 = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro u hu
    have h255 : (255#u64 : U64).val < 256 := by simp
    have huT : u ∈ g.H.tcbs := qy.memT hcC h255 hu
    have iq := qy.inQ _ hcC _ h255 u hu
    have qd := (qy.queued u huT).2 (by rw [iq.1, iq.2]; exact hu)
    have kI : bL.mem y (inqA u) = bL.mem x (inqA u) :=
      uOff u huT 3592#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have kA : bL.mem y (affA u) = bL.mem x (affA u) :=
      uOff u huT 3520#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have kP : bL.mem y (prioA u) = bL.mem x (prioA u) :=
      uOff u huT 3448#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have := (h.queued u huT).1 (by rw [← kI]; exact qd)
    rw [← kA, ← kP, iq.1, iq.2, hQ] at this
    exact List.not_mem_nil this
  -- `finish`
  have tw : ∀ u ∈ g.H.tcbs, ∀ K : U64, (K = 3456#u64 ∨ K = 3464#u64 ∨ K = 3472#u64 ∨ K = 3448#u64 ∨ K = 3520#u64 ∨
      K = 3592#u64 ∨ K = 0#u64 ∨ K = 8#u64) → bL.mem y (wa u K) = bL.mem x (wa u K) := by
    intro u hu K hK
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact uOff u hu _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have nv : ∀ o : U64, (o = layout.node.CUR_THREAD ∨ o = layout.node.IDLE_THREAD ∨ o = layout.node.CUR_SC ∨
      o = layout.node.REPROGRAM ∨ o = layout.node.TIMER_MIN ∨ o = layout.node.RELEASE_HEAD) →
      bL.mem y (bL.nodeAt y (bL.cpu y) o) = bL.mem x (bL.nodeAt x (bL.cpu x) o) := by
    intro o ho
    rw [ndy]
    refine nOff o ?_ ?_ ?_ <;> rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [act_val, layout.node.CUR_THREAD, layout.node.IDLE_THREAD, layout.node.CUR_SC, layout.node.REPROGRAM,
        layout.node.TIMER_MIN, layout.node.RELEASE_HEAD, layout.node.SCHED_ACTION]
  have ay : bL.actionW y = r := by
    unfold LawfulStore.actionW
    rw [ndy, y3 _ (nodeAt_aligned hN (by rw [act_val]; omega) (by rw [act_val]))
      (by rw [stA_eq]; exact node_ne_field hN (by rw [act_val]; omega) htT hta (K := 3328#u64) (by simp))]
    rw [nd2] at act3
    exact act3
  have cury : bL.curW y = t := (nv _ (Or.inl rfl)).trans curx
  have idy : bL.idleW y = bL.idleW x := nv _ (Or.inr (Or.inl rfl))
  obtain ⟨z, a2, efin, cz, az, qz, iqr, iqt, cscz, stz, srz, w4⟩ :=
    syscall.finish.appendPickV (ar := AR1) (st := bst) Wit2.ar1_total y a1 (r := t) (t := r) (sc := tsc) qy
      ((nv _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans ctxx.tmin)
      ((nv _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).trans ctxx.rhd)
      (by rw [ky, scOff _ aDT (Or.inr (Or.inr (Or.inr rfl)))]; exact hdt)
      ((nv _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans ctxx.repr)
      cury (by rw [idy]; exact Ne.symm ctxx.nidle) sty
      ((tw t htT 3472#u64 (by simp)).trans ctxx.yld) ((tw t htT 3592#u64 (by simp)).trans ctxx.inq)
      ((tw t htT 3464#u64 (by simp)).trans ctxx.scw) htsc0
      (by rw [scOff _ aMx (Or.inr (Or.inl rfl))]; exact hmax)
      ((nv _ (Or.inr (Or.inr (Or.inl rfl)))).trans ctxx.csc) ay hrT (Ne.symm hne)
      (by rw [sry]; exact runnable_running) ((tw r hrT 3592#u64 (by simp)).trans hW.inq)
      ((tw t htT 3448#u64 (by simp)).trans hpt) ((tw r hrT 3448#u64 (by simp)).trans hpr)
      (by rw [cy]; exact (tw t htT 3520#u64 (by simp)).trans hat)
      (by rw [cy]; exact (tw r hrT 3520#u64 (by simp)).trans haff) (by rw [cy]; exact q0)
  rw [cy] at qz
  -- `schedule` keeps the other words
  have hNy : NodePlaced bst g.H.tcbs y (bL.cpu y) := qy.nodes _ qy.cur
  have zk : ∀ b, Aligned b → (∀ v, (v = t ∨ v = r) → b ≠ nextA .Sched v ∧ b ≠ prevA .Sched v ∧ b ≠ inqA v) →
      (∀ o : U64, o.val < 4288 → b ≠ bL.nodeAt x (bL.cpu x) o) → bL.mem z b = bL.mem y b := by
    intro b hb h1 h2
    refine w4.mem_eq hb ?_
    rintro (⟨v, hv, h'⟩ | h' | h' | ⟨o, -, hlt, -, h'⟩)
    · have hv' : v = t ∨ v = r := by simpa using hv
      exact h'.elim (h1 v hv').1 (h1 v hv').2.1
    · exact (h1 t (Or.inl rfl)).2.2 h'
    · exact (h1 r (Or.inr rfl)).2.2 h'
    · exact h2 o hlt (by rw [← ndy]; exact h')
  have ztcb : ∀ u ∈ g.H.tcbs, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3480 → K.val ≠ 3488 → K.val ≠ 3592 →
      bL.mem z (wa u K) = bL.mem y (wa u K) := by
    intro u hu K hK h8 n1 n2 n3
    have hua := hP u hu
    refine zk _ (field_aligned hua hK h8) (fun v hv => ?_) (fun o ho => (node_ne_field hN ho hu hua hK).symm)
    have hva : TcbAddr v := by rcases hv with rfl | rfl; exacts [hta, hra]
    have same : ∀ K' : U64, K'.val < 4096 → K.val ≠ K'.val → wa u K ≠ wa v K' := by
      intro K' hK' hn' e'
      by_cases huv : u = v
      · subst huv; exact field_ne (K1 := K) (K2 := K') hua hua hK hK' (fun _ => hn') e'
      · exact tcb_fields_ne hua hva huv hK hK' (congrArg UScalar.val e')
    exact ⟨same 3480#u64 (by simp) (by simpa using n1), same 3488#u64 (by simp) (by simpa using n2),
      same 3592#u64 (by simp) (by simpa using n3)⟩
  have znode : ∀ o : U64, (o = layout.node.IDLE_THREAD ∨ o = layout.node.REPROGRAM ∨ o = layout.node.TIMER_MIN ∨
      o = layout.node.RELEASE_HEAD) → bL.mem z (bL.nodeAt y (bL.cpu y) o) = bL.mem y (bL.nodeAt y (bL.cpu y) o) := by
    intro o ho
    refine AppendPickW.keep_node w4 qy.tcbs htT hrT hNy ?_ ?_ ?_ <;> rcases ho with rfl | rfl | rfl | rfl <;>
      simp [layout.node.IDLE_THREAD, layout.node.REPROGRAM, layout.node.TIMER_MIN, layout.node.RELEASE_HEAD]
  have kz : bL.ksb z = bL.ksb x := w4.1.trans ky
  have cz' : bL.cpu z = bL.cpu x := w4.2.1.trans cy
  have ndz : ∀ o, bL.nodeAt z (bL.cpu z) o = bL.nodeAt y (bL.cpu y) o := fun o => by
    rw [cz', nodeAt_of_ksb kz, ndy]
  have nz : ∀ o : U64, (o = layout.node.IDLE_THREAD ∨ o = layout.node.REPROGRAM ∨ o = layout.node.TIMER_MIN ∨
      o = layout.node.RELEASE_HEAD) → bL.mem z (bL.nodeAt z (bL.cpu z) o) = bL.mem x (bL.nodeAt x (bL.cpu x) o) := by
    intro o ho
    rw [ndz, znode o ho]
    exact nv o (by rcases ho with h' | h' | h' | h' <;> simp [h'])
  have rc : RunCtx0 bst g.H.tcbs t tsc tcn z := by
    have cap : capA bst z (slotIdx t 0#u64) = capA bst x (slotIdx t 0#u64) := by
      have e1 : slotIdx t 0#u64 = wa t 0#u64 := by
        refine UScalar.eq_of_val_eq ?_
        rw [slotIdx_val hta.fits (by simp), field_val hta (by simp)]; simp
      have e2 : wa (slotIdx t 0#u64) 8#u64 = wa t 8#u64 := by
        refine UScalar.eq_of_val_eq ?_
        rw [e1, field_val hta (K := 8#u64) (by simp), core.num.U64.wrapping_add_val_eq, field_val hta (K := 0#u64) (by simp)]
        have := hta.fits
        simp [U64.size_def, U64.numBits]
        omega
      unfold capA
      rw [e2, e1, ztcb t htT 0#u64 (by simp) (by simp) (by simp) (by simp) (by simp),
        ztcb t htT 8#u64 (by simp) (by simp) (by simp) (by simp) (by simp), tw t htT 0#u64 (by simp),
        tw t htT 8#u64 (by simp)]
    have zt : ∀ K : U64, (K = 3456#u64 ∨ K = 3464#u64 ∨ K = 3472#u64) → bL.mem z (wa t K) = bL.mem x (wa t K) := by
      intro K hK
      rcases hK with rfl | rfl | rfl <;>
        exact (ztcb t htT _ (by simp) (by simp) (by simp) (by simp) (by simp)).trans (tw t htT _ (by simp))
    exact
      { inT := htT, taddr := hta, cur := cz
        nidle := by
          have : bL.idleW z = bL.idleW x := nz _ (Or.inl rfl)
          rw [this]; exact ctxx.nidle
        run := stz
        flags := (zt _ (Or.inl rfl)).trans ctxx.flags
        yld := (zt _ (Or.inr (Or.inr rfl))).trans ctxx.yld
        scw := (zt _ (Or.inr (Or.inl rfl))).trans ctxx.scw
        inq := iqt
        cnode := cap.trans ctxx.cnode
        placed := by rw [cz']; exact hN.ksb kz
        csc := by
          show bL.mem z (bL.nodeAt z (bL.cpu z) layout.node.CUR_SC) = tsc
          rw [ndz]; exact cscz
        act := az
        repr := (nz _ (Or.inr (Or.inl rfl))).trans ctxx.repr
        tmin := (nz _ (Or.inr (Or.inr (Or.inl rfl)))).trans ctxx.tmin
        rhd := (nz _ (Or.inr (Or.inr (Or.inr rfl)))).trans ctxx.rhd }
  -- the registers of `r`
  have regz : ∀ i : U64, i.val < 37 → bL.mem z (Endp.regA r i) = bL.mem s3 (Endp.regA r i) := by
    intro i hi'
    obtain ⟨K, hK, ek⟩ := regA_field hra hi'
    have kv : K.val = 256 + 8 * i.val := by
      have := regA_val hra hi'
      rw [ek, field_val hra hK] at this; omega
    rw [ek, ztcb r hrT K hK (by omega) (by omega) (by omega) (by omega),
      y3 _ (field_aligned hra hK (by omega)) (stry K hK (by omega))]
  have regt : ∀ i : U64, i.val < 37 → bL.mem s2 (Endp.regA t i) = bL.mem x (Endp.regA t i) := by
    intro i hi'
    have ar : Aligned (Endp.regA t i) := (regA_tf hta hi').1
    refine rd2 _ ar (fun e' => ?_)
    have := congrArg UScalar.val e'
    rw [stA_eq, regA_val hta hi', field_val hta (K := 3328#u64) (by simp)] at this
    simp at this; omega
  have epz : ∀ a, a = epHeadA e ∨ a = epTSA e → Aligned a → bL.mem z a = bL.mem s3 a := by
    intro a ha aa
    have hy' : bL.mem z a = bL.mem y a := by
      refine zk a aa (fun v hv => ?_) (fun o ho => ?_)
      · have hvT : v ∈ g.H.tcbs := by rcases hv with rfl | rfl; exacts [htT, hrT]
        have l := ep_ne_link hE ha hvT (hP v hvT) .Sched
        refine ⟨l.1, l.2, fun e' => ?_⟩
        have hd := hE.disj v hvT
        have := congrArg UScalar.val e'
        rw [inqA_val (hP v hvT)] at this
        rcases ha with rfl | rfl
        · rw [epHeadA_val] at this; omega
        · rw [epTSA_val hE] at this; omega
      · rcases ha with rfl | rfl
        exacts [(hEn o ho).1.symm, (hEn o ho).2.symm]
    rw [hy', y3 _ aa (ep_t _ ha)]
  have lkz : ∀ K : U64, (K = 3496#u64 ∨ K = 3504#u64) → bL.mem z (wa r K) = bL.mem s3 (wa r K) := by
    intro K hK
    rcases hK with rfl | rfl <;>
      rw [ztcb r hrT _ (by simp) (by simp) (by simp) (by simp) (by simp),
        y3 _ (field_aligned hra (by simp) (by simp)) (stry _ (by simp) (by simp))]
  -- the entry
  have hp : S1aPre bst AR1 s a (S1aCapArm bst fun s c => EpArm bst s c) :=
    pre _ (fun c hc' => by
      rw [curx, hcap] at hc'
      cases ok_inj_ff hc'
      exact harm)
  have hbo : syscall.budget_ok bst AR1 x a = ok (true, x, a1) :=
    budget_ok_true_of_words (T := g.H.tcbs) (sc := tsc) (h := hi) (amt := amt) (mb := mb) ctxx.placed hnow rfl ctxx.csc hhi
      (by rw [← hamt]; rfl) hmb hcle hmbc
  have esys : syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false = ok (false, z, a2) := by
    have n1 : ¬ (fl4_abi.syscall.SysSend < fl4_abi.syscall.SYSCALL_MIN) := by
      simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SYSCALL_MIN]
    have n2 : ¬ (fl4_abi.syscall.SysSend > fl4_abi.syscall.SYSCALL_MAX) := by
      simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SYSCALL_MAX]
    have c1 : ¬ ((0#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true := by
      simp [fl4_abi.consts.tcb_flag.TRAP_SYSCALLS]
    unfold syscall.syscall
    rw [cur_thread_ok, ctx.cur, bind_ok, tcb_reg_eqA, bind_ok]
    simp only [lift, bind_ok, ut_set_regA]
    rw [← hx]
    simp only [bind_ok, flags_ok, curx, ctxx.flags]
    simp only [c1, n1, n2, hbo, bind_ok, Std.bind_assoc, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, if_true]
    simp only [edisp, efin, bind_ok, uncurry_apply_pair]
    first | done | rfl
  refine ⟨false, z, a2, S1aStepAny.sys (S1aEntryOK.sendE (blk := true) (Or.inl ⟨rfl, rfl⟩) nvm hp) esys, esys,
    ?_, ?_, ?_, cz, az, stz, ?_, iqr, iqt, rc, ?_, ?_, ?_, ?_, ⟨_, _, qz, by simp⟩, ?_⟩
  · intro reg hreg
    rw [regz _ (regIdxA_lt reg), regs reg hreg, regt _ (regIdxA_lt reg)]
  · rw [regz _ (by simp [layout.reg.MSG_INFO, layout.reg.X1])]; exact mi
  · rw [regz _ (by simp [layout.reg.BADGE, layout.reg.X0])]; exact bdg
  · rw [srz]; exact sry
  · rw [epz _ (Or.inl rfl) epA.1]; exact eh
  · rw [epz _ (Or.inr rfl) epA.2]; exact et
  · exact (lkz 3496#u64 (Or.inl rfl)).trans nx
  · exact (lkz 3504#u64 (Or.inr rfl)).trans pv
  · have eA : AppendPickW bst y t r = AppendPickW bst x t r := by
      funext b
      unfold AppendPickW LawfulStore.NodeOf
      simp only [cy, nodeAt_of_ksb ky]
    rw [eA] at w4
    refine (Wy.trans w4).mono fun b hb => ?_
    unfold SendStepW
    rcases hb with (h' | h') | h'
    exacts [Or.inl h', Or.inr (Or.inl h'), Or.inr (Or.inr h')]

end Fl4ProofsA64.P3
