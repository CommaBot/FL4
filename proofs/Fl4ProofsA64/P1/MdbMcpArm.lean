/-
P1 (aarch64, gen 147): **TCB SetMCPriority to `ArmQI ∧ TabKeep ∧ OSKeep`** (gen-147 ruling, item 1: the
`set_priority` family; SetMCPriority is its non-deleting, non-scheduling member).

crates/fl4-core/src/tcb.rs `decode_set_priority` with `prio = false` (the `TCBSetMCPriority` label): extra slot 0
(the authority thread), the argument, `thread_arg`, `check_prio`, the caller's restart, then `thread_control_sched`
with `SCHED_UPDATE_MCP` only: no fault-handler install (no deletion), no `set_priority`, no SC change — one `MCP`
word write (offset 3440, a TCB field off every liveness word and off the debug / VCPU links).

The whole arm is a MdbLiveX `DF (curW s)` step (the stall, the restart by `sched.set_thread_state.dfR`, the `MCP`
write by MdbPacL's `tcb_wr_df`) whose end keeps `BlkOK` (QueueTcbInv's `obj.Tcb.set_mcp.blk`), so MdbArmDf's
`ArmQI.ofDFK` gives `ArmQI ∧ TabKeep ∧ OSKeep` (the SetFlags recipe).

* **`tcb.decode_set_priority.mcpDFK`** (after the stall, `prio = false`), **`tcb.decode.mcpDFK`** (label 11 of
  `tcb.decode`'s chain: `iterate 10`), **`syscall.decode_invocation.mcp_armQIK`**.

(gen 147, Architect 09:13Z, ruling (a)) **Same-heap export**: **`syscall.decode_invocation.mcp_armQIKAt`** post
MdbPoolA's `ArmQIAt` (the same facts at the decode's own `(H, OS)`); each is the body of the name without `At`, moved,
and that name is now its `ArmQIAt.toQI` projection (statement unchanged).

(A64-S1A gen 40, Architect ruling for gen 40, R3) `mcp_armQIKAt` also posts `ArmVsK` (last conjunct, from
`ArmQIAt.ofDFK`).

Named premises: none. Case facts: none (`hvr` is the entry record's `DelIn.del.vr`, as the other `…_armQIK` tops).
-/
import Fl4ProofsA64.P1.MdbArmDf
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

set_option hygiene false in
/-- An error leaf at the stalled state. -/
local macro "mleaf" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 ⟨d1, h1.bxi.blk⟩
  | (simp only [error.invalid_cap, error.truncated, error.illegal, error.range, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
     exact (WP.spec_ok _).2 ⟨d1, h1.bxi.blk⟩))

local macro "lbl_neM" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 2000000 in
/-- **SetMCPriority after the stall is a `DF` step keeping `BlkOK`** (module docstring). -/
theorem tcb.decode_set_priority.mcpDFK {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : obj.Slot}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {prio : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (hp : prio = false) :
    tcb.decode_set_priority st ar s1 a1 t { length := len, buf, call, slot, extra } prio ⦃ r =>
      DF st H Cs (L.curW s) ∅ s r.2.1 ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ⦄ := by
  subst hp
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  unfold tcb.decode_set_priority
  refine WP.spec_bind (tcb.extra_with_length.memi _ 0#usize _ (by simp)) ?_
  rintro r hx
  rcases r with x | e
  swap
  · mleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hxm, hx0⟩ := hx x rfl
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun p _ => ?_
  refine WP.spec_bind (tcb.thread_arg.tcb (pos := 1#u64) D h1.node hxm hx0) ?_
  rintro r -
  rcases r with auth | e
  swap
  · mleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine WP.spec_bind (tcb.check_prio.le s1 p auth) ?_
  rintro r -
  rcases r with u | e
  swap
  · mleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by
    rw [stA_eq, h1.fld _ hct _ (by simp) (by simp), ← stA_eq]; exact D.run
  unfold tcb.restart_caller
  step with sched.cur_thread.spec as ⟨ct', ect'⟩
  have e' : ct' = L.curW s := (show ct' = L.curW s1 from ect').trans h1.cur
  subst e'
  refine WP.spec_bind (sched.set_thread_state.dfR s1 (L.curW s) h1.bxi.blk hct run1)
    fun s2 ⟨h2, fw2, l2⟩ => ?_
  have d2 : DF st H Cs (L.curW s) ∅ s1 s2 := DF.ofKL fw2 l2 (tc_le _ _)
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold tcb.thread_control_sched
  simp only [lift, bind_ok, tcb.SCHED_UPDATE_PRIO, tcb.SCHED_UPDATE_FAULT, tcb.SCHED_UPDATE_MCP,
    tcb.SCHED_UPDATE_SC]
  simp
  refine WP.spec_bind (WP.spec_and (obj.Tcb.set_mcp.wr s2 t p) (obj.Tcb.set_mcp.blk s2 t p h2 ht))
    fun s3 ⟨e3, h3, _, _⟩ => ?_
  have d3 : DF st H Cs (L.curW s) ∅ s2 s3 := by
    rw [e3]
    exact tcb_wr_df (LvC.of_blk h2) ht (K := 3440#u64) (by simp) (by simp) (by simp) (by simp) (by unfold LvO; simp)
  exact (WP.spec_ok _).2 ⟨d1.trans (d2.trans d3), h3⟩

set_option maxHeartbeats 2000000 in
/-- **TCB SetMCPriority is a `DF` step that keeps `BlkOK`** (module docstring). -/
theorem tcb.decode.mcpDFK (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (hl : lbl = fl4_abi.label.TCBSetMCPriority) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      DF st H Cs (L.curW s) ∅ s r.2.1 ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.stS hA a t D.bxi) ?_
  rintro ⟨s1, a1⟩ ⟨h1, d1⟩
  try simp only [uncurry_apply_pair]
  iterate 10
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_neM
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact tcb.decode_set_priority.mcpDFK D h1 d1 (by rw [hl]; exact decide_eq_false (by lbl_neM))

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.mcp_armQIK` at the decode's own `(H, OS)`** (`ArmQIAt`; the
body moved here, `syscall.decode_invocation.mcp_armQIK` its projection). -/
theorem syscall.decode_invocation.mcp_armQIKAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetMCPriority) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeep st s s ∧ OSKeep st OS s s ∧ ArmVsK st H OS Vc s s from
      ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeep.refl s, OSKeep.rfl' s, ArmVsK.refl s⟩)
  · exact WP.spec_mono (tcb.decode.mcpDFK hA D hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact ArmQIAt.ofDFK D P B Y hvr d.1 d.2

/-- **The Thread arm at SetMCPriority to `ArmQI ∧ TabKeep ∧ OSKeep`** (module docstring; MdbArmDf's
`flags_armQIK` recipe). -/
theorem syscall.decode_invocation.mcp_armQIK (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetMCPriority) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.mcp_armQIKAt hA D P B Y hvr a hl len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩)
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
