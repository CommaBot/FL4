import Fl4ProofsA64.P1.S1aActComp3
import Fl4ProofsA64.P1.MdbArmDf
import Fl4ProofsA64.P1.MdbRegL
/-!
P1 (aarch64, A64-P1 Wave-28 slot 2): **`SchedAct` through the footprint-style `decode_invocation` arms**.

* **`tcb.decode.tlsAct`** / **`syscall.decode_invocation.tlsAct`**: TCB `SetTLSBase` keeps `SchedAct`. The decode is the stall
  (action / current / idle and every TCB word kept), the restart (`set_thread_state.schedAct`), the `TLS_BASE` register write
  (`set_reg.schedAct`) and, if the target is the caller, `reschedule_required` (action `choose-new`, `act1`).

Premises: `DecPre` (as the existing `tls_armQIK`) and `SchedAct s`. No new `[J]`/`[P]`/`[W]`/`[S]` premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1.W7.R.ST

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac U : Set U64}
variable {A : Type _} {ar : machine.Arch A}

local macro "lbl_ne" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, core.num.U64.MAX, U64.rMax]))

/-- **The stall keeps `SchedAct`.** -/
theorem smp.remote_tcb_stall.schedAct (hA : P0.ArchTotal ar) (s : S) (a : A) (t : obj.Tcb)
    (h : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hs : SchedAct st s) :
    smp.remote_tcb_stall st ar s a t ⦃ s1 _ => SchedAct st s1 ∧
      BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 ∧ L.curW s1 = L.curW s ∧
      L.mem s1 (stA (L.curW s)) = L.mem s (stA (L.curW s)) ⦄ := by
  have hct : L.curW s ∈ H.tcbs := h.1.choose_spec.choose_spec.curT
  refine WP.spec_mono (smp.remote_tcb_stall.bxi hA s a t h) ?_
  rintro ⟨s1, a1⟩ ⟨h1, ea, ec, ei, -, f, -, -⟩
  have e3 : L.mem s1 (stA (L.curW s)) = L.mem s (stA (L.curW s)) := by
    rw [stA_eq, f _ hct 3328#u64 (by simp) (by simp), ← stA_eq]
  refine ⟨hs.keep' (Or.inl ea) ec ei e3 ?_, h1, ec, e3⟩
  · rw [inqA_eq, f _ hct 3592#u64 (by simp) (by simp), ← inqA_eq]

/-- **`tcb.decode` at SetTLSBase keeps `SchedAct`.** -/
theorem tcb.decode.tlsAct (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (hl : lbl = fl4_abi.label.TCBSetTLSBase) (hs : SchedAct st s) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r => SchedAct st r.2.1 ⦄ := by
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hS : P0.StoreTotal st := L.total
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.schedAct hA s a t D.bxi hs) ?_
  rintro ⟨s1, a1⟩ ⟨hs1, h1, ec1, es1⟩
  try simp only [uncurry_apply_pair]
  iterate 21
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by
    rw [es1]; exact D.run
  refine WP.spec_bind (Pₘ := fun r : (core.result.Result Unit error.Exc) × S => SchedAct st r.2) ?_
    fun r d2 => (WP.spec_ok _).2 d2
  unfold tcb.decode_set_tls_base
  split
  · simp only [error.truncated, bind_ok]; exact (WP.spec_ok _).2 hs1
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun base _ => ?_
  unfold tcb.restart_caller
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := (show ct = L.curW s1 from ect).trans ec1
  subst e
  obtain ⟨Q1, R1, q1⟩ := h1.1
  refine WP.spec_bind (WP.spec_and (sched.set_thread_state.dfR s1 (L.curW s) h1.blk hct run1)
    (sched.set_thread_state.schedAct s1 (L.curW s) sched.TS_RESTART q1 hct hs1)) fun s2 ⟨⟨h2, _, _⟩, hs2⟩ => ?_
  refine WP.spec_bind (P0.regs.sanitise.p0 _ _) fun i _ => ?_
  have C2 := LvC.of_blk h2
  have h35 : layout.reg.TLS_BASE.val = 35 := by simp [layout.reg.TLS_BASE, layout.reg.TPIDR_EL0]
  have hr : layout.reg.TLS_BASE.val < 384 := by rw [h35]; omega
  have hN2 : NodePlaced st H.tcbs s2 (L.cpu s2) := h2.1.choose_spec.choose_spec.nodes _ h2.1.choose_spec.choose_spec.cur
  refine WP.spec_bind (WP.spec_and (obj.Tcb.set_reg.schedAct (T := H.tcbs) t layout.reg.TLS_BASE i hs2
    C2.tcb (h2.1.choose_spec.choose_spec.curT) ht hN2 hr) (obj.Tcb.set_reg.rf (v := i) (s := s2) C2.tcb ht hr)) ?_
  rintro s3 ⟨hs3, w3⟩
  have h3 := (blk_rf h2 w3).1
  refine WP.spec_bind (sched.cur_thread.spec s3) fun ct _ => ?_
  simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
  split
  · obtain ⟨Q3, R3, q3⟩ := h3.1
    refine WP.spec_bind (sched.reschedule_required.schedAct s3 Q3 R3 q3 h3.2.1 h3.2.2.2.2) fun s4 hs4 => ?_
    exact (WP.spec_ok _).2 hs4
  · exact (WP.spec_ok _).2 hs3

/-- **The Thread arm of `decode_invocation` at SetTLSBase keeps `SchedAct`.** -/
theorem syscall.decode_invocation.tlsAct (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (hs : SchedAct st s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetTLSBase) (len slot : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      SchedAct st s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · exact (WP.spec_ok _).mpr hs
  · exact WP.spec_mono (tcb.decode.tlsAct hA D hl hs) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact d

end
end Fl4ProofsA64.P1
