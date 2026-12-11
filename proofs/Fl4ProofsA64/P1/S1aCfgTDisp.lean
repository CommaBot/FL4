import Fl4ProofsA64.P1.S1aCfgTVal

/-!
P1 (aarch64, Wave 36 slot 5): **`Send` of `TCBConfigure(0, 0, 0; CNode, Pml4, buffer-slot)` to a stopped thread `t`, as values** (`syscall.dispatch_syscall.cfgT`).

`dispatch_syscall … SysSend = ok (X, a)` with `X = wr (cfgState s1 …) (STATE r) RUNNING`, `s1 = wr s (STATE r) RESTART`, `cfgState s1 … = wr (insSl (insSl s1 D1 sa0 …) D2 sa1 …) (t + 3512) 0` (`thread_control_caps.cfgV`), and
`WritesIn s X (CfgWr …)`: only `STATE r`, the two inserts' words (`InsFoot`) and `t`'s IPC-buffer word change.
The decode is `decode_configure.cfgV` (label 5), the exit `tcbSend`.
Premises: word facts at the entry state; the disjointness of the written words from the read words (`hrd1..3`, `hnode`, `hrun`, `hSt`) as hypotheses; alignment of the slot addresses. No [S]/[J]/[W]. Not covered: a non-`Null` target slot, a non-`CNode` / unmapped `Pml4` root, nonzero data / buffer address, a current target. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section d
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add

/-- **The words written after the restart** (`CTABLE` insert, `VTABLE` insert, the `IPC_BUFFER` word). -/
def CfgF (st : machine.Store S) [L : LawfulStore st] (s1 : S) (t sa0 sa1 w0 w1 : U64) (b : U64) : Prop :=
  (InsFoot (slotIdx t layout.tcb.SLOT_CTABLE) sa0 (nxA st s1 sa0) b ∨
    InsFoot (slotIdx t layout.tcb.SLOT_VTABLE) sa1 (nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1) b) ∨
  b = wa t 3512#u64

/-- **The state after the three installs** (`thread_control_caps.cfgV`). -/
def cfgState (st : machine.Store S) [L : LawfulStore st] (s1 : S) (t sa0 sa1 w0 w1 v0 v1 : U64) : S :=
  L.wr (insSl st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) (slotIdx t layout.tcb.SLOT_VTABLE) sa1 v0 v1) (wa t 3512#u64) 0#u64

theorem cfgState.writes (s1 : S) {t sa0 sa1 w0 w1 v0 v1 : U64} (aD1 : Aligned (slotIdx t layout.tcb.SLOT_CTABLE))
    (aD2 : Aligned (slotIdx t layout.tcb.SLOT_VTABLE)) (aS0 : Aligned sa0) (aS1 : Aligned sa1) (aT : Aligned (wa t 3512#u64))
    (aX0 : nxA st s1 sa0 ≠ 0#u64 → Aligned (nxA st s1 sa0))
    (aX1 : nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1 ≠ 0#u64 →
      Aligned (nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1)) :
    WritesIn st s1 (cfgState st s1 t sa0 sa1 w0 w1 v0 v1) (CfgF st s1 t sa0 sa1 w0 w1) := by
  have W2 : WritesIn st s1 (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) _ := insW.writes s1 aD1 aS0 aX0
  have W3 : WritesIn st _ (insSl st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) (slotIdx t layout.tcb.SLOT_VTABLE) sa1 v0 v1) _ :=
    insW.writes _ aD2 aS1 aX1
  exact ((W2.trans W3).trans (writesIn_wr aT))

set_option maxHeartbeats 16000000 in
/-- **`Send` of `TCBConfigure` to a stopped `t`, as values** (module docstring). -/
theorem syscall.dispatch_syscall.cfgT {T : Set U64} {s : S} (a : A) {r t c cptr buf bl slot sa0 sa1 sa2 p rg g d q m w0 w1 v0 v1 : U64}
    {cb : capability.Cap} {ex : Aeneas.Std.Array obj.Slot 3#usize}
    (hr : TcbAddr r) (np : NodePlaced st T s (L.cpu s)) (hne : t ≠ r)
    (hcur : L.curW s = r) (hact : L.actionW s = 0#u64) (hsc : L.mem s (scA r) = c) (hc0 : c ≠ 0#u64)
    (hca : Aligned (wa c layout.sc.REFILL_MAX)) (hrm : L.mem s (wa c layout.sc.REFILL_MAX) ≠ 0#u64)
    (hq : L.mem s (inqA r) &&& sched.Q_RELEASE = 0#u64)
    (hcap : obj.Tcb.reg st r s layout.reg.CAP = ok cptr)
    (hmi : msg.msg_info st s r = ok { label := 5#u64, caps_unwrapped := 0#u64, extra_caps := 3#u64, length := 3#u64 })
    (hlk : cspace.lookup_slot st s r cptr = ok (.Ok { slot := slot, bits_left := bl }))
    (hc : obj.Slot.cap st slot s = ok (.Thread t)) (hbuf : msg.lookup_ipc_buffer st s false r = ok buf)
    (hex : ipc.lookup_extra_caps st s r buf
      { label := 5#u64, caps_unwrapped := 0#u64, extra_caps := 3#u64, length := 3#u64 } = ok (.Ok ex))
    (hexv : ex.val = [sa0, sa1, sa2]) (h0 : sa0 ≠ 0#u64) (h1 : sa1 ≠ 0#u64) (h2 : sa2 ≠ 0#u64)
    (haff0 : L.mem s (affA t) = L.cpu s) (hvc : vcpu.bound st s t = ok 0#u64)
    (ha0 : msg.syscall_arg st s r buf 0#u64 = ok 0#u64) (ha1 : msg.syscall_arg st s r buf 1#u64 = ok 0#u64)
    (ha2 : msg.syscall_arg st s r buf 2#u64 = ok 0#u64)
    (hca0 : capA st s sa0 = .CNode p rg g d) (hca1 : capA st s sa1 = .Pml4 q true m) (hca2 : capA st s sa2 = cb)
    (hE0 : capability.Cap.encode (.CNode p rg g d) = ok (w0, w1)) (hE1 : capability.Cap.encode (.Pml4 q true m) = ok (v0, v1))
    (hN0 : capA st s (slotIdx t layout.tcb.SLOT_CTABLE) = .Null) (hN1 : capA st s (slotIdx t layout.tcb.SLOT_VTABLE) = .Null)
    (hN2 : capA st s (slotIdx t layout.tcb.SLOT_BUFFER) = .Null)
    (aD1 : Aligned (slotIdx t layout.tcb.SLOT_CTABLE)) (aD2 : Aligned (slotIdx t layout.tcb.SLOT_VTABLE))
    (aD3 : Aligned (slotIdx t layout.tcb.SLOT_BUFFER)) (aS0 : Aligned sa0) (aS1 : Aligned sa1) (aSl : Aligned slot)
    (aT : Aligned (wa t 3512#u64)) (aSr : Aligned (stA r))
    (aX0 : nxA st (L.wr s (stA r) sched.TS_RESTART) sa0 ≠ 0#u64 → Aligned (nxA st (L.wr s (stA r) sched.TS_RESTART) sa0))
    (aX1 : nxA st (insSl st (L.wr s (stA r) sched.TS_RESTART) (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1 ≠ 0#u64 →
      Aligned (nxA st (insSl st (L.wr s (stA r) sched.TS_RESTART) (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1))
    (hrd1 : ∀ x, (x = slotIdx t layout.tcb.SLOT_CTABLE ∨ x = slotIdx t layout.tcb.SLOT_VTABLE ∨ x = slotIdx t layout.tcb.SLOT_BUFFER ∨
      x = sa0 ∨ x = sa1 ∨ x = slot) → ∀ b, RdW x b → b ≠ stA r)
    (hrd2 : ∀ x, (x = slotIdx t layout.tcb.SLOT_VTABLE ∨ x = sa1 ∨ x = slot) → ∀ b, RdW x b →
      ¬ (InsFoot (slotIdx t layout.tcb.SLOT_CTABLE) sa0 (nxA st (L.wr s (stA r) sched.TS_RESTART) sa0) b))
    (hrd3 : ∀ b, RdW (slotIdx t layout.tcb.SLOT_BUFFER) b → ¬ CfgF st (L.wr s (stA r) sched.TS_RESTART) t sa0 sa1 w0 w1 b)
    (hnode : ∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ stA r ∧
      ¬ CfgF st (L.wr s (stA r) sched.TS_RESTART) t sa0 sa1 w0 w1 (L.nodeAt s (L.cpu s) o))
    (hrun : ∀ b, (b = scA r ∨ b = wa c layout.sc.REFILL_MAX ∨ b = inqA r) → b ≠ stA r ∧
      ¬ CfgF st (L.wr s (stA r) sched.TS_RESTART) t sa0 sa1 w0 w1 b)
    (hSt : ¬ CfgF st (L.wr s (stA r) sched.TS_RESTART) t sa0 sa1 w0 w1 (stA r)) :
    syscall.dispatch_syscall st ar s a fl4_abi.syscall.SysSend =
      ok (L.wr (cfgState st (L.wr s (stA r) sched.TS_RESTART) t sa0 sa1 w0 w1 v0 v1) (stA r) sched.TS_RUNNING, a) ∧
    WritesIn st s (L.wr (cfgState st (L.wr s (stA r) sched.TS_RESTART) t sa0 sa1 w0 w1 v0 v1) (stA r) sched.TS_RUNNING)
      (fun b => b = stA r ∨ CfgF st (L.wr s (stA r) sched.TS_RESTART) t sa0 sa1 w0 w1 b) := by
  set s1 := L.wr s (stA r) sched.TS_RESTART with hs1
  set D1 := slotIdx t layout.tcb.SLOT_CTABLE with hD1
  set D2 := slotIdx t layout.tcb.SLOT_VTABLE with hD2
  set D3 := slotIdx t layout.tcb.SLOT_BUFFER with hD3
  have ct : sched.cur_thread st s = ok r := by rw [cur_thread_ok, hcur]
  have W1 : WritesIn st s s1 (· = stA r) := writesIn_wr aSr
  have WS : WritesIn st s1 (cfgState st s1 t sa0 sa1 w0 w1 v0 v1) (CfgF st s1 t sa0 sa1 w0 w1) :=
    cfgState.writes s1 aD1 aD2 aS0 aS1 aT aX0 aX1
  have WT : WritesIn st s (cfgState st s1 t sa0 sa1 w0 w1 v0 v1) (fun b => b = stA r ∨ CfgF st s1 t sa0 sa1 w0 w1 b) := W1.trans WS
  have WR : WritesIn st s (L.wr (cfgState st s1 t sa0 sa1 w0 w1 v0 v1) (stA r) sched.TS_RUNNING)
      (fun b => b = stA r ∨ CfgF st s1 t sa0 sa1 w0 w1 b) :=
    (WT.trans (writesIn_wr aSr)).mono (fun b hb => by rcases hb with hb | hb <;> simp_all)
  refine ⟨?_, WR⟩
  -- the restart
  have nodeOff : ∀ o : U64, o.val < 4288 → ¬ (fun b => b = stA r ∨ CfgF st s1 t sa0 sa1 w0 w1 b) (L.nodeAt s (L.cpu s) o) :=
    fun o ho h => h.elim (hnode o ho).1 (hnode o ho).2
  have nodeOff1 : ∀ o : U64, o.val < 4288 → ¬ (· = stA r) (L.nodeAt s (L.cpu s) o) := fun o ho => (hnode o ho).1
  have cA1 := writesIn_curAct W1 np nodeOff1
  have cAR := writesIn_curAct WR np nodeOff
  have cA1' : L.curW s1 = r ∧ L.actionW s1 = 0#u64 := ⟨cA1.1.trans hcur, cA1.2.trans hact⟩
  have cAR' : L.curW (L.wr (cfgState st s1 t sa0 sa1 w0 w1 v0 v1) (stA r) sched.TS_RUNNING) = r ∧
      L.actionW (L.wr (cfgState st s1 t sa0 sa1 w0 w1 v0 v1) (stA r) sched.TS_RUNNING) = 0#u64 :=
    ⟨cAR.1.trans hcur, cAR.2.trans hact⟩
  have aSc : Aligned (scA r) := field_aligned (K := 3464#u64) hr (by simp) (by simp)
  have aQ : Aligned (inqA r) := field_aligned (K := 3592#u64) hr (by simp) (by simp)
  have hrs := hrun (scA r) (Or.inl rfl)
  have hrr := hrun (wa c layout.sc.REFILL_MAX) (Or.inr (Or.inl rfl))
  have hri := hrun (inqA r) (Or.inr (Or.inr rfl))
  have rs1 : sched.set_thread_state st s r sched.TS_RESTART = ok s1 := by
    refine sched.set_thread_state.curRun (c := c) cA1'.1 cA1'.2 (Or.inr rfl) (wr_on aSr) ?_ hc0 ?_ ?_
    · change L.mem s1 _ = c
      exact (W1.mem_eq aSc hrs.1).trans hsc
    · change L.mem s1 _ ≠ 0#u64
      rw [W1.mem_eq hca hrr.1]; exact hrm
    · change L.mem s1 (inqA r) &&& _ = _
      rw [W1.mem_eq aQ hri.1]; exact hq
  have rc : tcb.restart_caller st s = ok s1 := by unfold tcb.restart_caller; rw [ct, bind_ok]; exact rs1
  -- the reads through the writes
  have hsl : capA st s slot = .Thread t := by
    have e := hc.symm.trans (capA_eq (st := st) s slot)
    simpa using e.symm
  have R1 : ∀ x, Aligned x → (x = D1 ∨ x = D2 ∨ x = D3 ∨ x = sa0 ∨ x = sa1 ∨ x = slot) → capA st s1 x = capA st s x := fun x hx hxm =>
    capA_wr W1 hx (hrd1 x hxm x (Or.inl rfl)) (hrd1 x hxm _ (Or.inr rfl))
  have W2 : WritesIn st s1 (insSl st s1 D1 sa0 w0 w1) (InsFoot D1 sa0 (nxA st s1 sa0)) := insW.writes s1 aD1 aS0 aX0
  have W3 : WritesIn st (insSl st s1 D1 sa0 w0 w1) (insSl st (insSl st s1 D1 sa0 w0 w1) D2 sa1 v0 v1)
      (InsFoot D2 sa1 (nxA st (insSl st s1 D1 sa0 w0 w1) sa1)) := insW.writes _ aD2 aS1 aX1
  have R2 : ∀ x, Aligned x → (x = D2 ∨ x = sa1 ∨ x = slot) → capA st (insSl st s1 D1 sa0 w0 w1) x = capA st s x := fun x hx hxm =>
    (capA_wr W2 hx (fun h => hrd2 x hxm x (Or.inl rfl) h) (fun h => hrd2 x hxm _ (Or.inr rfl) h)).trans
      (R1 x hx (by rcases hxm with h | h | h <;> simp [h]))
  have hN2' : capA st (insSl st (insSl st s1 D1 sa0 w0 w1) D2 sa1 v0 v1) D3 = .Null := by
    refine (capA_wr W3 aD3 (fun h => hrd3 _ (Or.inl rfl) (Or.inl (Or.inr h))) (fun h => hrd3 _ (Or.inr rfl) (Or.inl (Or.inr h)))).trans ?_
    refine (capA_wr W2 aD3 (fun h => hrd3 _ (Or.inl rfl) (Or.inl (Or.inl h))) (fun h => hrd3 _ (Or.inr rfl) (Or.inl (Or.inl h)))).trans ?_
    exact (R1 _ aD3 (by simp)).trans hN2
  have hcurT : L.curW (cfgState st s1 t sa0 sa1 w0 w1 v0 v1) ≠ t := by
    rw [(writesIn_curAct WT np nodeOff).1, hcur]; exact fun e => hne e.symm
  have htc := tcb.thread_control_caps.cfgV (ar := ar) s1 a (slot := slot) (cb := cb) (show IsSpaceCap (.CNode p rg g d) from trivial)
    (show IsSpaceCap (.Pml4 q true m) from trivial) hE0 hE1 ((R1 _ aD1 (by simp)).trans hN0) h0
    ((R1 _ aS0 (by simp)).trans hca0) ((R1 _ aSl (by simp)).trans hsl) ((R2 _ aD2 (by simp)).trans hN1)
    h1 ((R2 _ aS1 (by simp)).trans hca1) ((R2 _ aSl (by simp)).trans hsl) hN2' hcurT
  -- the decode
  have hx0 : tcb.extra { length := 3#u64, buf, call := false, slot, extra := ex } 0#usize = ok (some sa0) :=
    tcb.extra.of_arr _ _ _ (by simp) (by simp [hexv]) h0
  have hx1 : tcb.extra { length := 3#u64, buf, call := false, slot, extra := ex } 1#usize = ok (some sa1) :=
    tcb.extra.of_arr _ _ _ (by simp) (by simp [hexv]) h1
  have hx2 : tcb.extra { length := 3#u64, buf, call := false, slot, extra := ex } 2#usize = ok (some sa2) :=
    tcb.extra.of_arr _ _ _ (by simp) (by simp [hexv]) h2
  have arg : ∀ (i : U64), msg.syscall_arg st s r buf i = ok 0#u64 →
      tcb.arg st s { length := 3#u64, buf, call := false, slot, extra := ex } i = ok 0#u64 := fun i h => by
    unfold tcb.arg; rw [ct, bind_ok]; exact h
  have dc := tcb.decode_configure.cfgV (ar := ar) s s1 a (t := t) { length := 3#u64, buf, call := false, slot, extra := ex }
    (by scalar_tac) hx0 hx1 hx2 hca0 hca1 hca2 (arg _ ha0) (arg _ ha1) (arg _ ha2) hN0 hN1 rc htc
  have stall : smp.remote_tcb_stall st ar s a t = ok (s, a) := by
    have affv : obj.Tcb.affinity st t s = ok (L.cpu s) := by rw [rd_aff]; exact congrArg ok haff0
    unfold smp.remote_tcb_stall
    rw [affv, bind_ok, L.cur_cpu_eq, bind_ok]
    simp [hvc]
  have dec : tcb.decode st ar s a 5#u64 t { length := 3#u64, buf, call := false, slot, extra := ex } =
      ok (.Ok (), cfgState st s1 t sa0 sa1 w0 w1 v0 v1, a) := by
    have hl : (5#u64 : U64) = fl4_abi.label.TCBConfigure := by simp [fl4_abi.label.TCBConfigure]
    unfold tcb.decode
    rw [stall, bind_ok]
    simp only [uncurry_apply_pair]
    iterate 8 rw [if_neg (by rw [hl]; lbl_neS)]
    rw [if_pos hl]
    exact dc
  have hl4 : ¬ (3#u64 : U64) > msg.N_MSG_REGISTERS := by simp [msg.N_MSG_REGISTERS]
  have notW : ∀ b, b ≠ stA r → ¬ CfgF st s1 t sa0 sa1 w0 w1 b → ¬ (fun b => b = stA r ∨ CfgF st s1 t sa0 sa1 w0 w1 b) b :=
    fun b h1 h2 h => h.elim h1 h2
  exact syscall.dispatch_syscall.tcbSend (c := c) (lbl := 5#u64) (len := 3#u64) (xc := 3#u64) a hcur hcap hmi hl4 hlk hc hbuf hex dec
    ((WS.mem_eq aSr hSt).trans (wr_on aSr)) cAR'.1 cAR'.2
    ((WR.mem_eq aSc (notW _ hrs.1 hrs.2)).trans hsc) hc0 (by rw [WR.mem_eq hca (notW _ hrr.1 hrr.2)]; exact hrm)
    (by rw [WR.mem_eq aQ (notW _ hri.1 hri.2)]; exact hq) aSr

end d

end Fl4ProofsA64.P1.W7.R.ST
