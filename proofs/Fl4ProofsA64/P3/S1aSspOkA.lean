import Fl4ProofsA64.P1.S1aSspVal
import Fl4ProofsA64.P3.S1aRunFin
import Fl4ProofsA64.P3.S1aRunPre
import Fl4ProofsA64.P3.S1aRunMsgGen
import Fl4ProofsA64.P3.S1aBudArch

/-!
P3 (aarch64, Wave 36 slot 5): **the whole `syscall` of `Send` of `TCBSetSchedParams` to a stopped thread `t`** (mainline step 4): its exit state, in the state-predicate form.

* **`sspX x r t sc mcp`**: the state `dispatch_syscall` leaves (`syscall.dispatch_syscall.ssp`): the caller `r`'s `STATE` (`RESTART` then `RUNNING`), `t`'s `MCP`, `PRIO` (`255`) and `SC` words, and `sc`'s `TCB` word.
* **`rc_ssp_post`**: `finish` (`finish_resume_vals0`, S4: the caller resumes on its own SC, `REPROGRAM = CONSUMED = 0`) after `sspX` is the identity but for `SchedResW` (five node words); the explicit write set is `SspW` (the five words above, `STATE_r` included, and `SchedResW`);
  `RunCtx` holds again (`RunCtx.of_writes`: the written `RcFoot` words, `STATE_r`, `SCHED_ACTION`, `REPROGRAM`, get their entry values back); `t`'s `MCP` / `PRIO` / `SC` words and `sc`'s `TCB` word read `mcp`, `255`, `sc`, `t`.
Premises: hypotheses only (`hfoot`: no `RunCtx` word is one of the four written words — derivable from `hne`, `hRS`, `hNS` and `rcFoot_nodeCases` (`S1aRunStab`), kept as a premise to avoid the layout case split; the geometry facts). No [S]/[J]/[W]. Not covered: a non-stopped target, another core's SC, a sporadic SC (see `S1aSspVal`). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
open Fl4ProofsA64.P3.Wit2 (WA AR1)

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **The state `dispatch_syscall` leaves** (module docstring). -/
def sspX (x : BS) (r t sc mcp : U64) : BS :=
  bL.wr (bL.wr (bL.wr (bL.wr (bL.wr (bL.wr x (stA r) sched.TS_RESTART) (wa t 3440#u64) mcp) (prioA t) 255#u64) (scA t) sc)
    (scTcbA sc) t) (stA r) sched.TS_RUNNING

/-- **The write set** of the whole `syscall` (module docstring). -/
def SspW (x : BS) (r t sc mcp : U64) (b : U64) : Prop :=
  (b = stA r ∨ b = wa t 3440#u64 ∨ b = prioA t ∨ b = scA t ∨ b = scTcbA sc) ∨ SchedResW (sspX x r t sc mcp) b

set_option maxHeartbeats 8000000 in
/-- **What `finish` leaves after `sspX`** (module docstring). -/
theorem rc_ssp_post {T : Set U64} {x y : BS} {a1 a' : WA} {r rsc cn ib t sc mcp : U64}
    (R1 : RunCtx bst T r rsc cn ib x) (htT : t ∈ T) (ht : TcbAddr t) (hne : t ≠ r) (haT : Aligned (scTcbA sc))
    (hfoot : ∀ b, RcFoot bst r x b → b ≠ wa t 3440#u64 ∧ b ≠ prioA t ∧ b ≠ scA t ∧ b ≠ scTcbA sc)
    (hZt : ∀ K : U64, K.val < 4096 → wa t K ≠ scTcbA sc) (hZr : scTcbA sc ≠ stA r)
    (hNS : ∀ o : U64, o.val < 4288 → bL.nodeAt x (bL.cpu x) o ≠ scTcbA sc)
    (hcons : bL.mem x (bL.nodeA x layout.node.CONSUMED) = 0#u64)
    (ef : syscall.finish bst AR1 (sspX x r t sc mcp) a1 = ok (y, a')) :
    WritesIn bst x y (SspW x r t sc mcp) ∧ RunCtx bst T r rsc cn ib y ∧ bL.mem y (wa t 3440#u64) = mcp ∧
    bL.mem y (prioA t) = 255#u64 ∧ bL.mem y (scA t) = sc ∧ bL.mem y (scTcbA sc) = t ∧
    bL.mem y (bL.nodeAt x (bL.cpu x) layout.node.CONSUMED) = 0#u64 ∧ bL.mem y (stA t) = bL.mem x (stA t) := by
  have ar := R1.taddr
  have aSr : Aligned (stA r) := by rw [stA_eq]; exact field_aligned ar (by simp) (by simp)
  have aM : Aligned (wa t 3440#u64) := field_aligned ht (by simp) (by simp)
  have aP : Aligned (prioA t) := field_aligned (K := 3448#u64) ht (by simp) (by simp)
  have aC : Aligned (scA t) := field_aligned (K := 3464#u64) ht (by simp) (by simp)
  have fT : ∀ K1 K2 : U64, K1.val < 4096 → K2.val < 4096 → K1.val ≠ K2.val → wa t K1 ≠ wa t K2 := fun K1 K2 h1 h2 h =>
    field_ne ht ht h1 h2 (fun _ => h)
  have fR : ∀ K : U64, K.val < 4096 → wa t K ≠ stA r := fun K hK => by
    rw [stA_eq]; exact field_ne ht ar hK (by simp) (fun e => absurd e hne)
  have nMS := fR 3440#u64 (by simp)
  have nPS : prioA t ≠ stA r := fR 3448#u64 (by simp)
  have nCS : scA t ≠ stA r := fR 3464#u64 (by simp)
  have nMP : wa t 3440#u64 ≠ prioA t := fT 3440#u64 3448#u64 (by simp) (by simp) (by simp)
  have nMC : wa t 3440#u64 ≠ scA t := fT 3440#u64 3464#u64 (by simp) (by simp) (by simp)
  have nPC : prioA t ≠ scA t := fT 3448#u64 3464#u64 (by simp) (by simp) (by simp)
  have nMZ : wa t 3440#u64 ≠ scTcbA sc := hZt _ (by simp)
  have nPZ : prioA t ≠ scTcbA sc := hZt 3448#u64 (by simp)
  have nCZ : scA t ≠ scTcbA sc := hZt 3464#u64 (by simp)
  have vM : bL.mem (sspX x r t sc mcp) (wa t 3440#u64) = mcp := by
    unfold sspX
    rw [wr_off aSr aM nMS, wr_off haT aM nMZ, wr_off aC aM nMC, wr_off aP aM nMP]; exact wr_on aM
  have vP : bL.mem (sspX x r t sc mcp) (prioA t) = 255#u64 := by
    unfold sspX
    rw [wr_off aSr aP nPS, wr_off haT aP nPZ, wr_off aC aP nPC]; exact wr_on aP
  have vC : bL.mem (sspX x r t sc mcp) (scA t) = sc := by
    unfold sspX
    rw [wr_off aSr aC nCS, wr_off haT aC nCZ]; exact wr_on aC
  have vZ : bL.mem (sspX x r t sc mcp) (scTcbA sc) = t := by
    unfold sspX
    rw [wr_off aSr haT hZr]; exact wr_on haT
  have WX : WritesIn bst x (sspX x r t sc mcp) (fun b => b = stA r ∨ b = wa t 3440#u64 ∨ b = prioA t ∨ b = scA t ∨ b = scTcbA sc) := by
    unfold sspX
    refine ((((((writesIn_wr aSr).trans (writesIn_wr aM)).trans (writesIn_wr aP)).trans (writesIn_wr aC)).trans
      (writesIn_wr haT)).trans (writesIn_wr aSr)).mono (fun b hb => ?_)
    rcases hb with (((((h | h) | h) | h) | h) | h) <;> simp [h]
  have np : NodePlaced bst T x (bL.cpu x) := R1.placed
  have hk : bL.ksb (sspX x r t sc mcp) = bL.ksb x := WX.1
  have hc' : bL.cpu (sspX x r t sc mcp) = bL.cpu x := WX.2.1
  have nodeEq : ∀ o, bL.nodeAt (sspX x r t sc mcp) (bL.cpu (sspX x r t sc mcp)) o = bL.nodeAt x (bL.cpu x) o := fun o => by
    rw [hc', nodeAt_of_ksb hk]
  have keepN : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      bL.mem (sspX x r t sc mcp) (bL.nodeAt x (bL.cpu x) o) = bL.mem x (bL.nodeAt x (bL.cpu x) o) := fun o ho h8 =>
    WX.mem_eq (nodeAt_aligned np ho h8) (by
      rintro (h | h | h | h | h)
      · rw [stA_eq] at h; exact node_ne_field np ho R1.inT ar (K := 3328#u64) (by simp) h
      · exact node_ne_field np ho htT ht (K := 3440#u64) (by simp) h
      · exact node_ne_field np ho htT ht (K := 3448#u64) (by simp) h
      · exact node_ne_field np ho htT ht (K := 3464#u64) (by simp) h
      · exact hNS o ho h)
  have rcKeep : ∀ b, Aligned b → RcFoot bst r x b → b ≠ stA r → bL.mem (sspX x r t sc mcp) b = bL.mem x b := fun b hb hF hn =>
    WX.mem_eq hb (by
      rintro (h | h | h | h | h)
      · exact hn h
      · exact (hfoot b hF).1 h
      · exact (hfoot b hF).2.1 h
      · exact (hfoot b hF).2.2.1 h
      · exact (hfoot b hF).2.2.2 h)
  have curX : bL.curW (sspX x r t sc mcp) = r := by
    unfold LawfulStore.curW; rw [nodeEq]
    exact (keepN layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).trans R1.cur
  have hact : bL.actionW (sspX x r t sc mcp) = sched.ACTION_RESUME_CURRENT := by
    unfold LawfulStore.actionW; rw [nodeEq]
    exact (keepN layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])).trans
      (R1.act.trans resume_val.symm)
  have htm : bL.mem (sspX x r t sc mcp) (bL.nodeAt (sspX x r t sc mcp) (bL.cpu (sspX x r t sc mcp)) layout.node.TIMER_MIN) = 0#u64 := by
    rw [nodeEq]
    exact (keepN layout.node.TIMER_MIN (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])).trans R1.tmin
  have hrh : bL.mem (sspX x r t sc mcp) (bL.nodeAt (sspX x r t sc mcp) (bL.cpu (sspX x r t sc mcp)) layout.node.RELEASE_HEAD) = 0#u64 := by
    rw [nodeEq]
    exact (keepN layout.node.RELEASE_HEAD (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])).trans R1.rhd
  have nYS : yieldA r ≠ stA r := by
    rw [stA_eq]; exact field_ne (K1 := 3472#u64) (K2 := 3328#u64) ar ar (by simp) (by simp) (fun _ => by simp)
  have nSS : scA r ≠ stA r := by
    rw [stA_eq]; exact field_ne (K1 := 3464#u64) (K2 := 3328#u64) ar ar (by simp) (by simp) (fun _ => by simp)
  have hy : bL.mem (sspX x r t sc mcp) (yieldA (bL.curW (sspX x r t sc mcp))) = 0#u64 := by
    rw [curX]
    exact (rcKeep (yieldA r) (field_aligned (K := 3472#u64) ar (by simp) (by simp)) (by unfold RcFoot; simp) nYS).trans R1.yld
  have hst : bL.mem (sspX x r t sc mcp) (stA (bL.curW (sspX x r t sc mcp))) = sched.TS_RUNNING := by
    rw [curX]; unfold sspX; exact wr_on aSr
  have hc : bL.mem (sspX x r t sc mcp) (bL.nodeA (sspX x r t sc mcp) layout.node.CONSUMED) = 0#u64 := by
    show bL.mem (sspX x r t sc mcp) (bL.nodeAt (sspX x r t sc mcp) (bL.cpu (sspX x r t sc mcp)) layout.node.CONSUMED) = 0#u64
    rw [nodeEq]
    exact (keepN layout.node.CONSUMED (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).trans hcons
  have hcur : bL.mem (sspX x r t sc mcp) (bL.nodeA (sspX x r t sc mcp) layout.node.CUR_SC) = rsc := by
    show bL.mem (sspX x r t sc mcp) (bL.nodeAt (sspX x r t sc mcp) (bL.cpu (sspX x r t sc mcp)) layout.node.CUR_SC) = rsc
    rw [nodeEq]
    exact (keepN layout.node.CUR_SC (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])).trans R1.csc
  have hsc : obj.Tcb.sc bst (bL.curW (sspX x r t sc mcp)) (sspX x r t sc mcp) = ok rsc := by
    rw [curX]
    rw [eq_of_spec_fd (obj.Tcb.sc.spec (st := bst) (sspX x r t sc mcp) r)]
    exact congrArg ok ((rcKeep (scA r) (field_aligned (K := 3464#u64) ar (by simp) (by simp)) (by unfold RcFoot; simp) nSS).trans R1.scw)
  have hrp : bL.mem (sspX x r t sc mcp) (bL.nodeA (sspX x r t sc mcp) layout.node.REPROGRAM) = 0#u64 := by
    show bL.mem (sspX x r t sc mcp) (bL.nodeAt (sspX x r t sc mcp) (bL.cpu (sspX x r t sc mcp)) layout.node.REPROGRAM) = 0#u64
    rw [nodeEq]
    exact (keepN layout.node.REPROGRAM (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])).trans R1.repr
  have npX : NodePlaced bst T (sspX x r t sc mcp) (bL.cpu (sspX x r t sc mcp)) := by rw [hc']; exact R1.placed.ksb hk
  obtain ⟨FW, FC, FS, FRP, FCons, FCurSc, FSA⟩ := finish_resume_vals0 (ar := AR1) Wit2.ar1_total (sspX x r t sc mcp) y a1 a' npX
    (by rw [curX]; exact R1.inT) (by rw [curX]; exact R1.taddr) hact htm hrh hy hst hc hcur hsc hrp ef
  have nA : ∀ o, bL.nodeA (sspX x r t sc mcp) o = bL.nodeAt x (bL.cpu x) o := nodeEq
  have FS' : bL.mem y (stA r) = sched.TS_RUNNING := by simpa [curX] using FS
  have WY : WritesIn bst x y (SspW x r t sc mcp) := WritesIn.trans WX FW
  have nSR : ∀ b, (∀ o : U64, o.val < 4288 → b ≠ bL.nodeAt x (bL.cpu x) o) → ¬ SchedResW (sspX x r t sc mcp) b := fun b h => by
    rintro (e | e | e | e | e) <;> rw [nA] at e <;>
      exact h _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM, layout.node.IPI_PENDING,
        layout.node.IPI_PENDING_HI]) e
  have eT : stA t = wa t 3328#u64 := by unfold stA layout.tcb.STATE layout.tcb.F; rfl
  have aSt : Aligned (stA t) := by rw [eT]; exact field_aligned ht (by simp) (by simp)
  have vSt : bL.mem y (stA t) = bL.mem x (stA t) := by
    refine WY.mem_eq aSt ?_
    rintro ((h | h | h | h | h) | h)
    · exact fR 3328#u64 (by simp) (by rw [← eT]; exact h)
    · exact fT 3328#u64 3440#u64 (by simp) (by simp) (by simp) (by rw [← eT]; exact h)
    · exact fT 3328#u64 3448#u64 (by simp) (by simp) (by simp) (by rw [← eT]; exact h)
    · exact fT 3328#u64 3464#u64 (by simp) (by simp) (by simp) (by rw [← eT]; exact h)
    · exact hZt 3328#u64 (by simp) (by rw [← eT]; exact h)
    · exact nSR (stA t) (fun o ho => by rw [eT]; exact (node_ne_field np ho htT ht (K := 3328#u64) (by simp)).symm) h
  refine ⟨WY, ?_, ?_, ?_, ?_, ?_, ?_, vSt⟩
  · refine R1.of_writes WY (fun b hb => ?_)
    rcases hb with (h | h | h | h | h) | h
    · refine Or.inr ?_
      rw [h, FS']; exact R1.run.symm
    · exact Or.inl (fun hF => (hfoot b hF).1 h)
    · exact Or.inl (fun hF => (hfoot b hF).2.1 h)
    · exact Or.inl (fun hF => (hfoot b hF).2.2.1 h)
    · exact Or.inl (fun hF => (hfoot b hF).2.2.2 h)
    · rcases h with e | e | e | e | e
      · refine Or.inr ?_
        rw [e, FSA, nA]
        rw [resume_val]; exact R1.act.symm
      · rw [e, nA]
        refine Or.inl (RcFoot.not_node R1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp [layout.node.ARMED]
      · refine Or.inr ?_
        rw [e, FRP, nA]
        exact R1.repr.symm
      · rw [e, nA]
        refine Or.inl (RcFoot.not_node R1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp [layout.node.IPI_PENDING]
      · rw [e, nA]
        refine Or.inl (RcFoot.not_node R1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp [layout.node.IPI_PENDING_HI]
  · rw [FW.mem_eq aM (nSR _ fun o ho => (node_ne_field np ho htT ht (K := 3440#u64) (by simp)).symm)]; exact vM
  · rw [FW.mem_eq aP (nSR _ fun o ho => (node_ne_field np ho htT ht (K := 3448#u64) (by simp)).symm)]; exact vP
  · rw [FW.mem_eq aC (nSR _ fun o ho => (node_ne_field np ho htT ht (K := 3464#u64) (by simp)).symm)]; exact vC
  · rw [FW.mem_eq haT (nSR _ fun o ho => (hNS o ho).symm)]; exact vZ
  · have := FCons
    rw [show bL.nodeA (sspX x r t sc mcp) layout.node.CONSUMED = bL.nodeAt x (bL.cpu x) layout.node.CONSUMED from nodeEq _] at this
    exact this

set_option maxHeartbeats 16000000 in
/-- **The whole `syscall` of `Send` of `TCBSetSchedParams(mcp, 255; auth, sc, Null)` to a stopped thread `t`** (module docstring): the entry prefix (`FAULT_IP` write, `ClockStill`, the budget words), `dispatch_syscall.ssp` and `finish`; the exit is `rc_ssp_post`'s. -/
theorem syscall.syscall.setSchedParams.entryV {T : Set U64} {s x : BS} {a : WA} {r rsc cn ib t c0 sc n cptr buf bl mcp m slot sa0 sa1 sa2 hi amt : U64}
    {ex : Aeneas.Std.Array obj.Slot 3#usize} (ctx : RunCtx bst T r rsc cn ib s)
    (hx : x = bL.wr s (Endp.regA r layout.reg.FAULT_IP) (core.num.U64.wrapping_sub (bL.mem s (regWA r layout.reg.NEXT_IP)) 4#u64))
    (clk : ClockStill (st := bst) AR1 a x)
    (hhi : bL.rhead x rsc = hi) (hamt : bL.mem x (raA rsc hi) = amt)
    (hbud : BudArchOK a x (fun mb => (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val ≤ amt.val ∧
      mb.val ≤ amt.val - (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val))
    (hrsc0 : rsc ≠ 0#u64) (hca : Aligned (wa rsc layout.sc.REFILL_MAX)) (hrm : bL.mem x (wa rsc layout.sc.REFILL_MAX) ≠ 0#u64)
    (htT : t ∈ T) (ht : TcbAddr t) (hne : t ≠ r)
    (hcap : obj.Tcb.reg bst r x layout.reg.CAP = ok cptr)
    (hmi : msg.msg_info bst x r = ok { label := 8#u64, caps_unwrapped := 0#u64, extra_caps := 3#u64, length := 2#u64 })
    (hlk : cspace.lookup_slot bst x r cptr = ok (.Ok { slot := slot, bits_left := bl }))
    (hc : obj.Slot.cap bst slot x = ok (.Thread t)) (hbuf : msg.lookup_ipc_buffer bst x false r = ok buf)
    (hex : ipc.lookup_extra_caps bst x r buf
      { label := 8#u64, caps_unwrapped := 0#u64, extra_caps := 3#u64, length := 2#u64 } = ok (.Ok ex))
    (hexv : ex.val = [sa0, sa1, sa2]) (h0 : sa0 ≠ 0#u64) (h1 : sa1 ≠ 0#u64) (h2 : sa2 ≠ 0#u64)
    (haff0 : bL.mem x (affA t) = bL.cpu x) (hvc : vcpu.bound bst x t = ok 0#u64)
    (ha0 : msg.syscall_arg bst x r buf 0#u64 = ok mcp) (ha1 : msg.syscall_arg bst x r buf 1#u64 = ok 255#u64)
    (hca0 : obj.Slot.cap bst sa0 x = ok (.Thread r)) (hca1 : obj.Slot.cap bst sa1 x = ok (.SchedContext sc c0))
    (hca2 : obj.Slot.cap bst sa2 x = ok .Null) (hm : obj.Tcb.mcp bst r x = ok m) (hmc : ¬ mcp > m)
    (hpc : ¬ (255#u64 : U64) > m) (hts : bL.mem x (stA t) = sched.TS_INACTIVE) (hs0 : bL.mem x (scA t) = 0#u64)
    (hsctcb : bL.mem x (scTcbA sc) = 0#u64) (hsc0 : sc ≠ 0#u64) (ht0 : t ≠ 0#u64)
    (hfh : capA bst x (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) = .Null)
    (hcore : bL.mem x (scCoreA sc) = bL.cpu x) (hsp : bL.mem x (sporA sc) = 0#u64) (hscb : sc.val + 128 ≤ 2 ^ 64)
    (haT : Aligned (scTcbA sc)) (haC : Aligned (scCoreA sc)) (haP : Aligned (sporA sc))
    (hOut : ∀ K : U64, K.val < 4096 → wa t K ≠ scTcbA sc ∧ wa t K ≠ scCoreA sc ∧ wa t K ≠ sporA sc)
    (hRS : ∀ K : U64, K.val < 4096 → wa r K ≠ scTcbA sc ∧ wa r K ≠ scCoreA sc ∧ wa r K ≠ sporA sc)
    (hNS : ∀ o : U64, o.val < 4288 → bL.nodeAt x (bL.cpu x) o ≠ scTcbA sc)
    (hCT : ∀ K : U64, K.val < 4096 → wa t K ≠ wa rsc layout.sc.REFILL_MAX)
    (hCR : ∀ K : U64, K.val < 4096 → wa r K ≠ wa rsc layout.sc.REFILL_MAX) (hCS : scTcbA sc ≠ wa rsc layout.sc.REFILL_MAX)
    (hfoot : ∀ b, RcFoot bst r x b → b ≠ wa t 3440#u64 ∧ b ≠ prioA t ∧ b ≠ scA t ∧ b ≠ scTcbA sc)
    (hcons : bL.mem x (bL.nodeA x layout.node.CONSUMED) = 0#u64) :
    ∃ (y : BS) (a' : WA), syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false = ok (false, y, a') ∧
      WritesIn bst x y (SspW x r t sc mcp) ∧ RunCtx bst T r rsc cn ib y ∧ bL.mem y (wa t 3440#u64) = mcp ∧
      bL.mem y (prioA t) = 255#u64 ∧ bL.mem y (scA t) = sc ∧ bL.mem y (scTcbA sc) = t ∧
      bL.mem y (bL.nodeAt x (bL.cpu x) layout.node.CONSUMED) = 0#u64 ∧ bL.mem y (stA t) = sched.TS_INACTIVE := by
  have ctxx : RunCtx bst T r rsc cn ib x := hx ▸ ctx.wrFip _
  have hcx : bL.curW x = r := ctxx.cur
  obtain ⟨a1, hn⟩ := clk
  obtain ⟨mb, hmb, -⟩ := specEx (Wit2.ar1_minBudget a1)
  obtain ⟨hcle, hmbc⟩ := hbud a1 hn mb hmb
  have hbo : syscall.budget_ok bst AR1 x a = ok (true, x, a1) :=
    budget_ok_true_of_words (T := T) (sc := rsc) (h := hi) (amt := amt) (mb := mb) ctxx.placed hn rfl ctxx.csc hhi
      (by rw [← hamt]; rfl) hmb hcle hmbc
  have hdisp := syscall.dispatch_syscall.ssp (ar := AR1) (T := T) (s := x) a1 (r := r) (t := t) (c := rsc) (sc := sc) (n := c0)
    (cptr := cptr) (buf := buf) (bl := bl) (mcp := mcp) (m := m) (slot := slot) (sa0 := sa0) (sa1 := sa1) (sa2 := sa2) (ex := ex)
    htT ctxx.inT ctxx.taddr ht hne ctxx.placed (hcx.trans rfl) ctxx.act ctxx.run ctxx.scw hrsc0 hca hrm
    (by simp [ctxx.inq]) hcap hmi hlk hc hbuf hex hexv h0 h1 h2 haff0 hvc ha0 ha1 hca0 hca1 hca2 hm hmc hpc hts hs0 hsctcb
    hsc0 ht0 hfh hcore hsp hscb haT haC haP hOut hRS hNS hCT hCR hCS
  obtain ⟨⟨y, a'⟩, ef, -⟩ := spec_ex_fd (Fl4ProofsA64.P0.syscall.finish.p0 bst AR1 (sspX x r t sc mcp) a1 bstTotal Wit2.ar1_total)
  obtain ⟨W, RY, v1, v2, v3, v4, v5, vS0⟩ := rc_ssp_post ctxx htT ht hne haT hfoot (fun K hK => (hOut K hK).1)
    (by rw [stA_eq]; exact (hRS 3328#u64 (by simp)).1.symm) hNS hcons ef
  refine ⟨y, a', ?_, W, RY, v1, v2, v3, v4, v5, vS0.trans hts⟩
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
  simp only [bind_ok, flags_ok, hcx, ctxx.flags]
  simp only [c1, n1, n2, hbo, bind_ok, Std.bind_assoc, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, if_true]
  have hdisp' : syscall.dispatch_syscall bst AR1 x a1 fl4_abi.syscall.SysSend = ok (sspX x r t sc mcp, a1) := hdisp
  simp only [hdisp', ef, bind_ok, uncurry_apply_pair]
  first | done | rfl

end

end Fl4ProofsA64.P3
