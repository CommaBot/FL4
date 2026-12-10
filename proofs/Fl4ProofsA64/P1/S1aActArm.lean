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

/-- **A frame that keeps action, current, idle and the fields from `STATE` keeps `SchedAct`** (`XferFrA`). -/
theorem SchedAct.xfa {T Rp : Set U64} {snd : U64} {s s' : S} (hs : SchedAct st s) (hct : L.curW s ∈ T)
    (f : XferFrA st T Rp snd s s') : SchedAct st s' := by
  obtain ⟨ea, ec, ei, -, fl, -, -⟩ := f
  refine hs.keep' (Or.inl ea) ec ei ?_ ?_
  · rw [stA_eq, fl _ hct 3328#u64 (by simp) (by simp) (by simp) (fun _ => by simp), ← stA_eq]
  · rw [inqA_eq, fl _ hct 3592#u64 (by simp) (by simp) (by simp) (fun _ => by simp), ← inqA_eq]

/-- **`reply_error` keeps `SchedAct`** (the walk `reply_error.xs`: registers, the buffer's words, the message words, all in
the transfer frame `XferFrA`). Premises are those of `reply_error.xs`: `XferHyps`, `XG`, `BXI`, `UserOK`. -/
theorem syscall.reply_error.schedAct {T Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {P3Ok : S → Prop}
    (E : XferHyps st T Cs Ω H Sg Rp Scs Nt Z U P3Ok) {s : S} {t : U64} {e : error.SysError}
    (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hU : UserOK st T Cs Ω H U s) (ht : t ∈ T)
    (hG : XG st T Cs Ω H Sg Scs Z P3Ok s) (hs : SchedAct st s) :
    syscall.reply_error st s t e ⦃ s' => SchedAct st s' ⦄ := by
  obtain ⟨Q, R, hx⟩ := BXI.xs (sx := t) h hU
  have hct : L.curW s ∈ T := h.1.choose_spec.choose_spec.curT
  exact WP.spec_mono (syscall.reply_error.xs E hx ht hG) fun s' hx' => hs.xfa hct hx'.2.1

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

/-- **User-context / user-memory writes keep `BlkOK` and `SchedAct`** (`xfer_all`: action, current, idle, fields from `STATE`). -/
theorem SchedAct.xf {s s' : S} (hs : SchedAct st s) (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (w : WritesIn st s s' (XferFoot H.tcbs ∅)) :
    BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ SchedAct st s' := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := h
  have hct : L.curW s ∈ H.tcbs := q.curT
  obtain ⟨q', hB', hX', hS', hSg', ea, ec, ei, -, f, -⟩ :=
    xfer_all (U := ∅) q hB hX hS hSg (fun b hb => absurd hb (by simp)) w
  refine ⟨⟨⟨Q, R, q'⟩, hB', hX', hS', hSg'⟩, hs.keep' (Or.inl ea) ec ei ?_ ?_⟩
  · rw [stA_eq, f _ hct 3328#u64 (by simp) (by simp) (by simp), ← stA_eq]
  · rw [inqA_eq, f _ hct 3592#u64 (by simp) (by simp) (by simp), ← inqA_eq]

/-- **`tcb.decode` at SetFlags keeps `SchedAct`.** -/
theorem tcb.decode.flagsAct (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (hl : lbl = fl4_abi.label.TCBSetFlags) (hs : SchedAct st s) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r => SchedAct st r.2.1 ⦄ := by
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hS : P0.StoreTotal st := L.total
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.schedAct hA s a t D.bxi hs) ?_
  rintro ⟨s1, a1⟩ ⟨hs1, h1, ec1, es1⟩
  try simp only [uncurry_apply_pair]
  iterate 22
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by
    rw [es1]; exact D.run
  suffices K : tcb.decode_set_flags st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      SchedAct st r.2.1 ⦄ from K
  unfold tcb.decode_set_flags
  split
  · simp only [error.truncated, bind_ok]; exact (WP.spec_ok _).2 hs1
  refine WP.spec_bind (sched.cur_thread.spec s1) fun ct ect => ?_
  have e : ct = L.curW s := (show ct = L.curW s1 from ect).trans ec1
  subst e
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun clr _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun sv _ => ?_
  unfold tcb.restart_caller
  step with sched.cur_thread.spec as ⟨ct', ect'⟩
  have e' : ct' = L.curW s := (show ct' = L.curW s1 from ect').trans ec1
  subst e'
  obtain ⟨Q1, R1, q1⟩ := h1.1
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.set_thread_state.dfR s1 (L.curW s) h1.blk hct run1)
    (sched.set_thread_state.restart_blk (Es := ∅) s1 (L.curW s) h1.blk hct (runnable_ok run1).1
      (runnable_ok run1).2)) (sched.set_thread_state.schedAct s1 (L.curW s) sched.TS_RESTART q1 hct hs1))
    fun s2 ⟨⟨⟨h2, _, _⟩, _, _, est2, _⟩, hs2⟩ => ?_
  have C2 := LvC.of_blk h2
  have hN2 : NodePlaced st H.tcbs s2 (L.cpu s2) := h2.1.choose_spec.choose_spec.nodes _ h2.1.choose_spec.choose_spec.cur
  refine WP.spec_bind (P0.obj.Tcb.flags.p0 st t s2 hS) fun f _ => ?_
  simp only [lift, bind_ok]
  refine WP.spec_bind (obj.Tcb.set_flags.wr s2 t _) fun s3 e3 => ?_
  have hs3 : SchedAct st s3 := by
    rw [e3]
    exact hs2.wrTcb C2.tcb (h2.1.choose_spec.choose_spec.curT) ht hN2 (K := 3456#u64) (by simp) (by simp) (by simp) (by simp)
  have h3 : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3 := by
    rw [e3]; exact (bxi_field (BlkOK.bxi h2) ht (by simp) (by simp) (by simp) (by simp)).blk
  have C3 := LvC.of_blk h3
  have TL : ∀ (s4 : S) (a2 : A), WritesIn st s3 s4 (XferFoot H.tcbs ∅) →
      (do
        let s5 ← sched.set_thread_state st s4 (L.curW s) sched.TS_RUNNING
        ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s5, a2)) ⦃ r =>
          SchedAct st r.2.1 ⦄ := fun s4 a2 w4 => by
    obtain ⟨b4, hs4⟩ := SchedAct.xf hs3 h3 w4
    refine WP.spec_bind (sched.set_thread_state.schedAct s4 (L.curW s) sched.TS_RUNNING b4.1.choose_spec.choose_spec
      (show L.curW s ∈ H.tcbs from hct) hs4) fun s5 hs5 => ?_
    exact (WP.spec_ok _).2 hs5
  split
  · refine WP.spec_bind (hA.fpu_release a1 t) fun a2 _ => ?_
    split
    · refine WP.spec_bind (P0.msg.lookup_ipc_buffer.p0 st s3 true _ hS) fun b _ => ?_
      refine WP.spec_bind (msg.set_mr.df0 (c := L.curW s) (Ko := ∅) C3 hct) ?_
      rintro ⟨n, s4⟩ ⟨d4, w4⟩
      try simp only [uncurry_apply_pair]
      refine WP.spec_bind (tcb.reply_words.df (c := L.curW s) (Ko := ∅) (C3.of_lv d4.lv) hct) fun s5 ⟨d5, w5⟩ => ?_
      exact TL s5 _ (rf_trans w4 w5)
    · exact TL s3 _ (WritesIn.refl _ _)
  · split
    · refine WP.spec_bind (P0.msg.lookup_ipc_buffer.p0 st s3 true _ hS) fun b _ => ?_
      refine WP.spec_bind (msg.set_mr.df0 (c := L.curW s) (Ko := ∅) C3 hct) ?_
      rintro ⟨n, s4⟩ ⟨d4, w4⟩
      try simp only [uncurry_apply_pair]
      refine WP.spec_bind (tcb.reply_words.df (c := L.curW s) (Ko := ∅) (C3.of_lv d4.lv) hct) fun s5 ⟨d5, w5⟩ => ?_
      exact TL s5 _ (rf_trans w4 w5)
    · exact TL s3 _ (WritesIn.refl _ _)

/-- **The Thread arm of `decode_invocation` at SetFlags keeps `SchedAct`.** -/
theorem syscall.decode_invocation.flagsAct (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (hs : SchedAct st s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetFlags) (len slot : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      SchedAct st s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · exact (WP.spec_ok _).mpr hs
  · exact WP.spec_mono (tcb.decode.flagsAct hA D hl hs) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact d

end
end Fl4ProofsA64.P1
