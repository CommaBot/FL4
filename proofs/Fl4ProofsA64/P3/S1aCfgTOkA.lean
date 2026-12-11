import Fl4ProofsA64.P1.S1aCfgTDisp
import Fl4ProofsA64.P3.S1aTcbPost
import Fl4ProofsA64.P3.S1aRunPre
import Fl4ProofsA64.P3.S1aRunMsgGen
import Fl4ProofsA64.P3.S1aBudArch

/-!
P3 (aarch64, Wave 36 slot 5): **the whole `syscall` of `Send` of `TCBConfigure(0, 0, 0; CNode, Pml4, buffer-slot)` to a stopped thread `t`** (mainline step 5): `syscall.syscall.configureT.entryV`, state-predicate form.

The entry prefix (`FAULT_IP` write, `ClockStill`, the budget words) is `setSchedParams.entryV`'s; `dispatch_syscall.cfgT` gives `X`; `finish` is `rc_tcb_post` at the write set `A = {STATE r} ∪ CfgF`.
The conclusion carries `WritesIn bst x y (CfgTW …)` (a function of the entry state and the message words, no existential), `RunCtx … y`, and **`Post_cfgT`** (the values the writes leave):
`t`'s `CTABLE` slot holds the `CNode` cap words `(w0, w1)` with `PREV = sa0` (the source slot), its `VTABLE` slot the `Pml4` cap words `(v0, v1)` with `PREV = sa1`, `t`'s `IPC_BUFFER` word is `0`, `t`'s `STATE` word is unchanged, `CONSUMED = 0`.
Premises: hypotheses only (the `cfgT` ones; `hfoot`: no `RunCtx` word is written by the installs; `hq1`, `hq2`: the cap / `PREV` words of each slot are neither later-written nor its own `NEXT` words). No [S]/[J]/[W]. Not covered: a non-`Null` target slot, a buffer address ≠ 0, `Untyped` sources; the `NEXT` words of the new slots and the source are in `insW` (not restated). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
open Fl4ProofsA64.P3.Wit2 (WA AR1)

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **The state `dispatch_syscall` leaves** (`cfgT`). -/
def cfgX (x : BS) (r t sa0 sa1 w0 w1 v0 v1 : U64) : BS :=
  bL.wr (cfgState bst (bL.wr x (stA r) sched.TS_RESTART) t sa0 sa1 w0 w1 v0 v1) (stA r) sched.TS_RUNNING

/-- **The write set** of the whole `syscall`. -/
def CfgTW (x : BS) (r t sa0 sa1 w0 w1 v0 v1 : U64) (b : U64) : Prop :=
  (b = stA r ∨ CfgF bst (bL.wr x (stA r) sched.TS_RESTART) t sa0 sa1 w0 w1 b) ∨ SchedResW (cfgX x r t sa0 sa1 w0 w1 v0 v1) b

set_option maxHeartbeats 32000000 in
/-- **The whole `syscall` of `Send` of `TCBConfigure` to a stopped thread `t`** (module docstring). -/
theorem syscall.syscall.configureT.entryV {T : Set U64} {s x : BS} {a : WA} {r rsc cn ib t cptr buf bl slot sa0 sa1 sa2 p rg g d q m w0 w1 v0 v1 hi amt : U64}
    {cb : capability.Cap} {ex : Aeneas.Std.Array obj.Slot 3#usize} (ctx : RunCtx bst T r rsc cn ib s)
    (hx : x = bL.wr s (Endp.regA r layout.reg.FAULT_IP) (core.num.U64.wrapping_sub (bL.mem s (regWA r layout.reg.NEXT_IP)) 4#u64))
    (clk : ClockStill (st := bst) AR1 a x)
    (hhi : bL.rhead x rsc = hi) (hamt : bL.mem x (raA rsc hi) = amt)
    (hbud : BudArchOK a x (fun mb => (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val ≤ amt.val ∧
      mb.val ≤ amt.val - (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val))
    (hrsc0 : rsc ≠ 0#u64) (hca : Aligned (wa rsc layout.sc.REFILL_MAX)) (hrm : bL.mem x (wa rsc layout.sc.REFILL_MAX) ≠ 0#u64)
    (htT : t ∈ T) (ht : TcbAddr t) (hne : t ≠ r)
    (hcap : obj.Tcb.reg bst r x layout.reg.CAP = ok cptr)
    (hmi : msg.msg_info bst x r = ok { label := 5#u64, caps_unwrapped := 0#u64, extra_caps := 3#u64, length := 3#u64 })
    (hlk : cspace.lookup_slot bst x r cptr = ok (.Ok { slot := slot, bits_left := bl }))
    (hc : obj.Slot.cap bst slot x = ok (.Thread t)) (hbuf : msg.lookup_ipc_buffer bst x false r = ok buf)
    (hex : ipc.lookup_extra_caps bst x r buf
      { label := 5#u64, caps_unwrapped := 0#u64, extra_caps := 3#u64, length := 3#u64 } = ok (.Ok ex))
    (hexv : ex.val = [sa0, sa1, sa2]) (h0 : sa0 ≠ 0#u64) (h1 : sa1 ≠ 0#u64) (h2 : sa2 ≠ 0#u64)
    (haff0 : bL.mem x (affA t) = bL.cpu x) (hvc : vcpu.bound bst x t = ok 0#u64)
    (ha0 : msg.syscall_arg bst x r buf 0#u64 = ok 0#u64) (ha1 : msg.syscall_arg bst x r buf 1#u64 = ok 0#u64)
    (ha2 : msg.syscall_arg bst x r buf 2#u64 = ok 0#u64)
    (hca0 : capA bst x sa0 = .CNode p rg g d) (hca1 : capA bst x sa1 = .Pml4 q true m) (hca2 : capA bst x sa2 = cb)
    (hE0 : capability.Cap.encode (.CNode p rg g d) = ok (w0, w1)) (hE1 : capability.Cap.encode (.Pml4 q true m) = ok (v0, v1))
    (hN0 : capA bst x (slotIdx t layout.tcb.SLOT_CTABLE) = .Null) (hN1 : capA bst x (slotIdx t layout.tcb.SLOT_VTABLE) = .Null)
    (hN2 : capA bst x (slotIdx t layout.tcb.SLOT_BUFFER) = .Null)
    (aD1 : Aligned (slotIdx t layout.tcb.SLOT_CTABLE)) (aD2 : Aligned (slotIdx t layout.tcb.SLOT_VTABLE))
    (aD3 : Aligned (slotIdx t layout.tcb.SLOT_BUFFER)) (aS0 : Aligned sa0) (aS1 : Aligned sa1) (aSl : Aligned slot)
    (aT : Aligned (wa t 3512#u64))
    (aX0 : nxA bst (bL.wr x (stA r) sched.TS_RESTART) sa0 ≠ 0#u64 → Aligned (nxA bst (bL.wr x (stA r) sched.TS_RESTART) sa0))
    (aX1 : nxA bst (insSl bst (bL.wr x (stA r) sched.TS_RESTART) (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1 ≠ 0#u64 →
      Aligned (nxA bst (insSl bst (bL.wr x (stA r) sched.TS_RESTART) (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1))
    (hrd1 : ∀ y, (y = slotIdx t layout.tcb.SLOT_CTABLE ∨ y = slotIdx t layout.tcb.SLOT_VTABLE ∨ y = slotIdx t layout.tcb.SLOT_BUFFER ∨
      y = sa0 ∨ y = sa1 ∨ y = slot) → ∀ b, RdW y b → b ≠ stA r)
    (hrd2 : ∀ y, (y = slotIdx t layout.tcb.SLOT_VTABLE ∨ y = sa1 ∨ y = slot) → ∀ b, RdW y b →
      ¬ (InsFoot (slotIdx t layout.tcb.SLOT_CTABLE) sa0 (nxA bst (bL.wr x (stA r) sched.TS_RESTART) sa0) b))
    (hrd3 : ∀ b, RdW (slotIdx t layout.tcb.SLOT_BUFFER) b → ¬ CfgF bst (bL.wr x (stA r) sched.TS_RESTART) t sa0 sa1 w0 w1 b)
    (hnode : ∀ o : U64, o.val < 4288 → bL.nodeAt x (bL.cpu x) o ≠ stA r ∧
      ¬ CfgF bst (bL.wr x (stA r) sched.TS_RESTART) t sa0 sa1 w0 w1 (bL.nodeAt x (bL.cpu x) o))
    (hrun : ∀ b, (b = scA r ∨ b = wa rsc layout.sc.REFILL_MAX ∨ b = inqA r) → b ≠ stA r ∧
      ¬ CfgF bst (bL.wr x (stA r) sched.TS_RESTART) t sa0 sa1 w0 w1 b)
    (hSt : ¬ CfgF bst (bL.wr x (stA r) sched.TS_RESTART) t sa0 sa1 w0 w1 (stA r))
    (hfoot : ∀ b, RcFoot bst r x b → ¬ CfgF bst (bL.wr x (stA r) sched.TS_RESTART) t sa0 sa1 w0 w1 b)
    (hcons : bL.mem x (bL.nodeA x layout.node.CONSUMED) = 0#u64)
    (hq1 : ∀ b, (b = slotIdx t layout.tcb.SLOT_CTABLE ∨ b = wa (slotIdx t layout.tcb.SLOT_CTABLE) 8#u64 ∨
        b = wa (slotIdx t layout.tcb.SLOT_CTABLE) 16#u64) → b ≠ stA r ∧
      ¬ InsFoot (slotIdx t layout.tcb.SLOT_VTABLE) sa1 (nxA bst (insSl bst (bL.wr x (stA r) sched.TS_RESTART) (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1) b ∧
      b ≠ wa t 3512#u64 ∧ b ≠ wa (slotIdx t layout.tcb.SLOT_CTABLE) 24#u64 ∧ b ≠ wa sa0 24#u64 ∧
      (nxA bst (bL.wr x (stA r) sched.TS_RESTART) sa0 ≠ 0#u64 → b ≠ wa (nxA bst (bL.wr x (stA r) sched.TS_RESTART) sa0) 16#u64))
    (hq2 : ∀ b, (b = slotIdx t layout.tcb.SLOT_VTABLE ∨ b = wa (slotIdx t layout.tcb.SLOT_VTABLE) 8#u64 ∨
        b = wa (slotIdx t layout.tcb.SLOT_VTABLE) 16#u64) → b ≠ stA r ∧ b ≠ wa t 3512#u64 ∧
      b ≠ wa (slotIdx t layout.tcb.SLOT_VTABLE) 24#u64 ∧ b ≠ wa sa1 24#u64 ∧
      (nxA bst (insSl bst (bL.wr x (stA r) sched.TS_RESTART) (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1 ≠ 0#u64 →
        b ≠ wa (nxA bst (insSl bst (bL.wr x (stA r) sched.TS_RESTART) (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1) 16#u64))
    (hqT : wa t 3512#u64 ≠ stA r)
    (hstT : stA t ≠ stA r ∧ ¬ CfgF bst (bL.wr x (stA r) sched.TS_RESTART) t sa0 sa1 w0 w1 (stA t) ∧
      ∀ o : U64, o.val < 4288 → stA t ≠ bL.nodeAt x (bL.cpu x) o) (hts : bL.mem x (stA t) = sched.TS_INACTIVE) :
    ∃ (y : BS) (a' : WA), syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false = ok (false, y, a') ∧
      WritesIn bst x y (CfgTW x r t sa0 sa1 w0 w1 v0 v1) ∧ RunCtx bst T r rsc cn ib y ∧
      -- `Post_cfgT`
      (bL.mem y (slotIdx t layout.tcb.SLOT_CTABLE) = w0 ∧ bL.mem y (wa (slotIdx t layout.tcb.SLOT_CTABLE) 8#u64) = w1 ∧
        bL.mem y (wa (slotIdx t layout.tcb.SLOT_CTABLE) 16#u64) = sa0) ∧
      (bL.mem y (slotIdx t layout.tcb.SLOT_VTABLE) = v0 ∧ bL.mem y (wa (slotIdx t layout.tcb.SLOT_VTABLE) 8#u64) = v1 ∧
        bL.mem y (wa (slotIdx t layout.tcb.SLOT_VTABLE) 16#u64) = sa1) ∧
      bL.mem y (wa t 3512#u64) = 0#u64 ∧ bL.mem y (stA t) = sched.TS_INACTIVE ∧
      bL.mem y (bL.nodeAt x (bL.cpu x) layout.node.CONSUMED) = 0#u64 := by
  have ctxx : RunCtx bst T r rsc cn ib x := hx ▸ ctx.wrFip _
  have hcx : bL.curW x = r := ctxx.cur
  obtain ⟨a1, hn⟩ := clk
  obtain ⟨mb, hmb, -⟩ := specEx (Wit2.ar1_minBudget a1)
  obtain ⟨hcle, hmbc⟩ := hbud a1 hn mb hmb
  have hbo : syscall.budget_ok bst AR1 x a = ok (true, x, a1) :=
    budget_ok_true_of_words (T := T) (sc := rsc) (h := hi) (amt := amt) (mb := mb) ctxx.placed hn rfl ctxx.csc hhi
      (by rw [← hamt]; rfl) hmb hcle hmbc
  have aSr : Aligned (stA r) := by rw [stA_eq]; exact field_aligned ctxx.taddr (by simp) (by simp)
  obtain ⟨hdisp, WR⟩ := syscall.dispatch_syscall.cfgT (ar := AR1) (T := T) (s := x) a1 (r := r) (t := t) (c := rsc) (cptr := cptr) (buf := buf)
    (bl := bl) (slot := slot) (sa0 := sa0) (sa1 := sa1) (sa2 := sa2) (p := p) (rg := rg) (g := g) (d := d) (q := q) (m := m)
    (w0 := w0) (w1 := w1) (v0 := v0) (v1 := v1) (cb := cb) (ex := ex)
    ctxx.taddr ctxx.placed hne (hcx.trans rfl) ctxx.act ctxx.scw hrsc0 hca hrm (by simp [ctxx.inq]) hcap hmi hlk hc hbuf hex hexv h0 h1 h2
    haff0 hvc ha0 ha1 ha2 hca0 hca1 hca2 hE0 hE1 hN0 hN1 hN2 aD1 aD2 aD3 aS0 aS1 aSl aT aSr aX0 aX1 hrd1 hrd2 hrd3 hnode hrun hSt
  obtain ⟨⟨y, a'⟩, ef, -⟩ := spec_ex_fd (Fl4ProofsA64.P0.syscall.finish.p0 bst AR1 (cfgX x r t sa0 sa1 w0 w1 v0 v1) a1 bstTotal Wit2.ar1_total)
  have hAr : (fun b => b = stA r ∨ CfgF bst (bL.wr x (stA r) sched.TS_RESTART) t sa0 sa1 w0 w1 b) (stA r) := Or.inl rfl
  obtain ⟨WY, RY, vals, hcs, other⟩ := rc_tcb_post (A := fun b => b = stA r ∨ CfgF bst (bL.wr x (stA r) sched.TS_RESTART) t sa0 sa1 w0 w1 b)
    (X := cfgX x r t sa0 sa1 w0 w1 v0 v1) ctxx WR hAr (by unfold cfgX; exact wr_on aSr)
    (fun b hF h => h.elim id (fun h' => absurd h' (hfoot b hF)))
    (fun b h o ho e => h.elim (fun h' => (hnode o ho).1 (e.symm.trans h')) (fun h' => (hnode o ho).2 (by rw [← e]; exact h')))
    hcons ef
  set s1 := bL.wr x (stA r) sched.TS_RESTART with hs1
  set D1 := slotIdx t layout.tcb.SLOT_CTABLE with hD1
  set D2 := slotIdx t layout.tcb.SLOT_VTABLE with hD2
  have W2 : WritesIn bst s1 (insSl bst s1 D1 sa0 w0 w1) (InsFoot D1 sa0 (nxA bst s1 sa0)) := insW.writes s1 aD1 aS0 aX0
  have W3 : WritesIn bst (insSl bst s1 D1 sa0 w0 w1) (insSl bst (insSl bst s1 D1 sa0 w0 w1) D2 sa1 v0 v1)
      (InsFoot D2 sa1 (nxA bst (insSl bst s1 D1 sa0 w0 w1) sa1)) := insW.writes _ aD2 aS1 aX1
  have hAl : ∀ b, (b = D1 ∨ b = wa D1 8#u64 ∨ b = wa D1 16#u64) → Aligned b := fun b hb => by
    rcases hb with h | h | h <;> rw [h]
    · exact aD1
    · exact al_wa aD1 (by simp)
    · exact al_wa aD1 (by simp)
  have hAl2 : ∀ b, (b = D2 ∨ b = wa D2 8#u64 ∨ b = wa D2 16#u64) → Aligned b := fun b hb => by
    rcases hb with h | h | h <;> rw [h]
    · exact aD2
    · exact al_wa aD2 (by simp)
    · exact al_wa aD2 (by simp)
  have ins3 : ∀ (D src nx b : U64), (b = D ∨ b = wa D 8#u64 ∨ b = wa D 16#u64) → InsFoot D src nx b := fun D src nx b h => by
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  -- the words of the first slot
  have c1 := insW.cap (st := bst) s1 (D := D1) (src := sa0) (nx := nxA bst s1 sa0) (w0 := w0) (w1 := w1) aD1 aS0 aX0
    (fun b hb => ⟨(hq1 b hb).2.2.2.1, (hq1 b hb).2.2.2.2.1, (hq1 b hb).2.2.2.2.2⟩)
  have v1w : ∀ b, (b = D1 ∨ b = wa D1 8#u64 ∨ b = wa D1 16#u64) →
      bL.mem y b = bL.mem (insSl bst s1 D1 sa0 w0 w1) b := fun b hb => by
    have q := hq1 b hb
    have ab := hAl b hb
    have inA : (fun b => b = stA r ∨ CfgF bst s1 t sa0 sa1 w0 w1 b) b :=
      Or.inr (Or.inl (Or.inl (ins3 D1 sa0 _ b hb)))
    rw [vals b ab inA]
    unfold cfgX cfgState
    rw [wr_off aSr ab q.1, wr_off aT ab q.2.2.1, W3.mem_eq ab q.2.1]
  have c2 := insW.cap (st := bst) (insSl bst s1 D1 sa0 w0 w1) (D := D2) (src := sa1)
    (nx := nxA bst (insSl bst s1 D1 sa0 w0 w1) sa1) (w0 := v0) (w1 := v1) aD2 aS1 aX1
    (fun b hb => ⟨(hq2 b hb).2.2.1, (hq2 b hb).2.2.2.1, (hq2 b hb).2.2.2.2⟩)
  have v2w : ∀ b, (b = D2 ∨ b = wa D2 8#u64 ∨ b = wa D2 16#u64) →
      bL.mem y b = bL.mem (insSl bst (insSl bst s1 D1 sa0 w0 w1) D2 sa1 v0 v1) b := fun b hb => by
    have q := hq2 b hb
    have ab := hAl2 b hb
    have inA : (fun b => b = stA r ∨ CfgF bst s1 t sa0 sa1 w0 w1 b) b :=
      Or.inr (Or.inl (Or.inr (ins3 D2 sa1 _ b hb)))
    rw [vals b ab inA]
    unfold cfgX cfgState
    rw [wr_off aSr ab q.1, wr_off aT ab q.2.1]
  have vT : bL.mem y (wa t 3512#u64) = 0#u64 := by
    rw [vals _ aT (Or.inr (Or.inr rfl))]
    unfold cfgX cfgState
    rw [wr_off aSr aT hqT]; exact wr_on aT
  have eT : stA t = wa t 3328#u64 := by unfold stA layout.tcb.STATE layout.tcb.F; rfl
  have aSt : Aligned (stA t) := by rw [eT]; exact field_aligned ht (by simp) (by simp)
  have vS : bL.mem y (stA t) = sched.TS_INACTIVE :=
    (other _ aSt (fun h => h.elim hstT.1 hstT.2.1) hstT.2.2).trans hts
  refine ⟨y, a', ?_, WY, RY, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, vT, vS, hcs⟩
  · have n1 : ¬ (fl4_abi.syscall.SysSend < fl4_abi.syscall.SYSCALL_MIN) := by
      simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SYSCALL_MIN]
    have n2 : ¬ (fl4_abi.syscall.SysSend > fl4_abi.syscall.SYSCALL_MAX) := by
      simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SYSCALL_MAX]
    have c1' : ¬ ((0#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true := by
      simp [fl4_abi.consts.tcb_flag.TRAP_SYSCALLS]
    unfold syscall.syscall
    rw [cur_thread_ok, ctx.cur, bind_ok, tcb_reg_eqA, bind_ok]
    simp only [lift, bind_ok, ut_set_regA]
    rw [← hx]
    simp only [bind_ok, flags_ok, hcx, ctxx.flags]
    simp only [c1', n1, n2, hbo, bind_ok, Std.bind_assoc, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, if_true]
    have hdisp' : syscall.dispatch_syscall bst AR1 x a1 fl4_abi.syscall.SysSend = ok (cfgX x r t sa0 sa1 w0 w1 v0 v1, a1) := hdisp
    simp only [hdisp', ef, bind_ok, uncurry_apply_pair]
    first | done | rfl
  · rw [v1w _ (Or.inl rfl)]; exact c1.1
  · rw [v1w _ (Or.inr (Or.inl rfl))]; exact c1.2.1
  · rw [v1w _ (Or.inr (Or.inr rfl))]; exact c1.2.2
  · rw [v2w _ (Or.inl rfl)]; exact c2.1
  · rw [v2w _ (Or.inr (Or.inl rfl))]; exact c2.2.1
  · rw [v2w _ (Or.inr (Or.inr rfl))]; exact c2.2.2

end

end Fl4ProofsA64.P3
