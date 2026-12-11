import Fl4ProofsA64.P3.S1aRunWr
import Fl4ProofsA64.P3.S1aRunPre
import Fl4ProofsA64.P1.S1aActEntTcb

/-!
P3 (aarch64, W36 slot 2): **the message-word premises of `rc_writeRegsResume` (mainline step 6)**.
**`msg_info_wr`**: `hmi`, `hlbl`, `hlen`, `hec` from `X1 = 12292` (label 3 = `TCBWriteRegisters`, no extra cap, length 4). **`wr_flags_bit`**: `hbit` for `flags = 1`.
Step 6 has no disjointness premise. Its other premises are persistent facts (`MainInv`) or the user step's words as they stand (`hcap`, `hX2`, `hX3`, `hcptr`, `hslot`).

**`rc_wr_step`**: `rc_writeRegsResume` fed with the above, and the entry is one `S1aStepAny.tcb` step (the arm `TcbArm.wr` derived from the step's premises).

Premises: those of `rc_writeRegsResume` with the message words as `X1`-`X3`, plus **[P]** `∃ hPl : ArchPlat AR1, n0 = hPl.ipa` (the constructor's field); `hmin : BudArchOK` as there. No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem msg_info_wr (s : S) (r : U64) (h : L.mem s (regWA r layout.reg.X1) = 12292#u64) :
    ∃ info : msginfo.MessageInfo, msg.msg_info st s r = ok info ∧ info.label = fl4_abi.label.TCBWriteRegisters ∧
      4 ≤ info.length.val ∧ info.extra_caps = 0#u64 := by
  refine ⟨{ label := 3#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 4#u64 }, ?_,
    by simp [fl4_abi.label.TCBWriteRegisters], by simp, rfl⟩
  have e : obj.Tcb.reg st r s layout.reg.MSG_INFO = ok 12292#u64 := by
    rw [← h]; unfold obj.Tcb.reg regWA layout.reg.MSG_INFO
    simp only [lift, bind_ok, L.read_eq]
  have h1 : (12292#u64 >>> 12#i32 : Result U64) = ok 3#u64 := rfl
  have h2 : (12292#u64 >>> 9#i32 : Result U64) = ok 24#u64 := rfl
  have h3 : lift (24#u64 &&& 7#u64) = ok 0#u64 := rfl
  have h4 : (12292#u64 >>> 7#i32 : Result U64) = ok 96#u64 := rfl
  have h5 : lift (96#u64 &&& 3#u64) = ok 0#u64 := rfl
  have h6 : lift (12292#u64 &&& 127#u64) = ok 4#u64 := rfl
  unfold msg.msg_info
  rw [e, bind_ok]
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  simp only [h1, h2, h3, h4, h5, h6, bind_ok]
  rw [if_neg (by simp)]

theorem wr_flags_bit : (1#u64 : U64) &&& 1#u64 ≠ 0#u64 := by decide

end

set_option maxHeartbeats 1000000 in
theorem rc_wr_step {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {gslot : U64} (g : S1aG BS) (hP : ∃ hPl : ArchPlat AR1, n0 = hPl.ipa)
    {T Cs Ω : Set U64} {H : Heap} {s x : BS} {a : WA} {Q : U64 → U64 → List U64}
    {R : U64 → List U64} {r rsc cn ib t tsc cptr slot hi amt thi : U64}
    (ctx : RunCtx bst T r rsc cn ib s)
    (hx : x = bL.wr s (Endp.regA r layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem s (regWA r layout.reg.NEXT_IP)) 4#u64))
    (clk : ClockStill (st := bst) AR1 a x) (hhi : bL.rhead x rsc = hi) (hamt : bL.mem x (raA rsc hi) = amt)
    (hcle : (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val ≤ amt.val)
    (h : SchedQueuesInv bst T Cs Ω H x Q R) (hq : Q (bL.cpu x) 255#u64 = [])
    -- the message words
    (hcap : obj.Tcb.reg bst r x layout.reg.CAP = ok cptr) (hX1 : bL.mem x (regWA r layout.reg.X1) = 12292#u64)
    (hX2 : bL.mem x (regWA r layout.reg.X2) = 1#u64) (hX3 : bL.mem x (regWA r layout.reg.X3) = 2#u64)
    -- the invoked slot
    (hcptr : cptr.val < 8192) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64) (hslot : slot.val = cn.val + 32 * cptr.val)
    (hc : capA bst x slot = .Thread t)
    -- the caller
    (hrsc0 : rsc ≠ 0#u64) (hractive : bL.mem x (maxA rsc) ≠ 0#u64) (hrΩ : maxA rsc ∈ Ω)
    (hpr : bL.mem x (prioA r) = 255#u64) (har : bL.mem x (affA r) = bL.cpu x)
    -- the thread being resumed
    (ht : t ∈ T) (tne : t ≠ r) (hvcpu : bL.mem x (wa t 3664#u64) = 0#u64)
    (hst : bL.mem x (stA t) = sched.TS_INACTIVE) (hinq : bL.mem x (inqA t) = 0#u64)
    (hsc : bL.mem x (scA t) = tsc) (hsc0 : tsc ≠ 0#u64) (hbound : bL.mem x (scTcbA tsc) = t)
    (hactive : bL.mem x (maxA tsc) ≠ 0#u64) (hnsp : bL.mem x (sporA tsc) = 0#u64)
    (hΩ : scTcbA tsc ∈ Ω ∧ maxA tsc ∈ Ω ∧ sporA tsc ∈ Ω)
    (haff : bL.mem x (affA t) = bL.cpu x) (hpt : bL.mem x (prioA t) = 255#u64)
    (hdom : bL.mem x (domA t) = bL.mem x (wa (bL.ksb x) layout.ks.CUR_DOMAIN))
    -- its SchedContext is ready with a sufficient budget
    (hthi : bL.rhead x tsc = thi) (hringΩ : headA tsc ∈ Ω ∧ rtA tsc thi ∈ Ω ∧ raA tsc thi ∈ Ω)
    (hrdy : (bL.mem x (rtA tsc thi)).val ≤ (bL.curTime x).val)
    -- the minimum budget (an arch constant) fits what is left of the caller's head and the new SchedContext's head
    (hmin : BudArchOK a x (fun m =>
      m.val ≤ amt.val - (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val ∧ m.val ≤ (bL.mem x (raA tsc thi)).val))
    -- the core
    (hdt : bL.mem x (wa (bL.ksb x) layout.ks.DOMAIN_TIME) ≠ 0#u64) :
    ∃ (y : BS) (a' : WA),
      S1aStepAny bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n0 ia ie K g.Ty extra gslot s y ∧
      syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false = ok (false, y, a') ∧ RunCtx bst T r rsc cn ib y ∧
      SchedQueuesInv bst T Cs Ω H y (Function.update Q (bL.cpu x) (Function.update (Q (bL.cpu x)) 255#u64 [t])) R ∧
      bL.mem y (stA t) = sched.TS_RESTART ∧ bL.mem y (inqA t) = sched.Q_QUEUED ∧
      bL.mem y (wa t 528#u64) = bL.mem x (wa r 288#u64) ∧ bL.mem y (wa t 512#u64) = bL.mem x (wa r 288#u64) ∧
      bL.mem y (wa t 504#u64) = bL.mem x (wa r 296#u64) ∧
      bL.mem y (bL.nodeAt x (bL.cpu x) layout.node.CONSUMED) = bL.mem x (bL.nodeAt x (bL.cpu x) layout.node.CONSUMED) ∧
      WritesIn bst x y (WrResW bst x r t) ∧ bL.mem y (faultA t) = 0#u64 := by
  obtain ⟨info, hmi, hlbl, hlen, hec⟩ := msg_info_wr (st := bst) x r hX1
  have W := rc_writeRegsResume (flags := 1#u64) ctx hx clk hhi hamt hcle h hq hcap hmi hlbl hlen hec hX2 wr_flags_bit hX3
    hcptr hcn hslot hc hrsc0 hractive hrΩ hpr har ht tne hvcpu hst hinq hsc hsc0 hbound hactive hnsp hΩ haff hpt hdom hthi
    hringΩ hrdy hmin hdt
  obtain ⟨⟨b, y, a'⟩, hsys, hb, post⟩ := W7.R.ST.specEx W
  subst hb
  have R1 : RunCtx bst T r rsc cn ib x := hx ▸ ctx.wrFip _
  have nvm : bL.mem s (stA (bL.curW s)) ≠ sched.TS_RUNNING_VM := by
    rw [ctx.cur, ctx.run]; simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have hpre : S1aPre bst AR1 s a (S1aCapArm bst fun s c => TcbArm bst g.H s c) := by
    obtain ⟨a1, hn⟩ := clk
    obtain ⟨mb, hmb, -⟩ := specEx (Wit2.ar1_minBudget a1)
    have hmbc := (hmin a1 hn mb hmb).1
    have en : bL.nodeAt s (bL.cpu s) layout.node.CONSUMED = bL.nodeA x layout.node.CONSUMED := by
      unfold LawfulStore.nodeA
      rw [hx, LawfulStore.cpu_wr, nodeAt_of_ksb (LawfulStore.ksb_wr _ _ _)]
    have et : bL.nodeAt s (bL.cpu s) layout.node.CUR_TIME = bL.nodeA x layout.node.CUR_TIME := by
      unfold LawfulStore.nodeA
      rw [hx, LawfulStore.cpu_wr, nodeAt_of_ksb (LawfulStore.ksb_wr _ _ _)]
    refine rc_prefix (h := hi) (amt := amt) (mb := mb) ctx hn (by rw [← hx, et]) (by rw [← hx]; exact hhi)
      (by rw [← hx]; exact hamt) hmb (by rw [← hx, en]; exact hcle) (by rw [← hx, en]; exact hmbc)
      (fun s2 a2 => S1aCapArm bst (fun s c => TcbArm bst g.H s c) s2 a2) ?_
    rw [← hx]
    intro c hc'
    have hcw : bL.curW x = r := R1.cur
    rw [hcw] at hc'
    have ec : c = cptr := ok_inj_ff (hc'.symm.trans hcap)
    rw [ec]
    have hlk := rc_lookupSlot R1.cnode hcn hcptr hslot
    have hcs : obj.Slot.cap bst slot x = ok (.Thread t) := by rw [capA_eq, hc]
    obtain ⟨buf, hbuf, -⟩ := specEx (Fl4ProofsA64.P0.msg.lookup_ipc_buffer.p0 bst x false r bstTotal)
    refine TcbArm.wr ⟨{ slot := slot, bits_left := 0#u64 }, t, buf, info, ipc.NO_EXTRA_CAPS, ?_⟩
    rw [hcw]
    exact ⟨hlk, hcs, hmi, hbuf, rc_extra0 bst x r buf info hec, hlbl⟩
  exact ⟨y, a', S1aStepAny.tcb hP (Or.inl ⟨rfl, rfl⟩ : (_ ∧ true = true) ∨ _ ∨ _) nvm hpre hsys, hsys, post⟩

end Fl4ProofsA64.P3
