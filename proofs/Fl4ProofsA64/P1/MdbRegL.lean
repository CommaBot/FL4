/-
P1 (aarch64, gen 107): **TCB SetFlags keeps `SysL ∧ SymL`** — the first of the six "IPC-buffer" arms of the gen-107
ruling (item 2), which needs **no buffer word**: `decode_set_flags` (tcb.rs:737–758) replies by
`msg::set_mr(s, ct, buf, 0, f)`, and `set_mr` at index `0 < N_MSG_REGISTERS` writes the caller's message register
`X2` only (msg.rs:71–74); `lookup_ipc_buffer` only reads. So the arm is a MdbLiveX `DF` step without MdbFrOff.

* **`obj.Tcb.set_reg.dfX`**: a register write of a thread (`r < 384`, TCB offset `256 + 8 r < 3328`) is a `DF` step
  (QueueFoot8's `foot_field`, MdbLiveF's `regW_lv`) and a `XferFoot T ∅` step (QueueReplyX's `set_reg.rf`, for
  QueueDecTcb's `blk_rf`).
* **`msg.set_mr.df0`**, **`tcb.reply_words.df`**: the index-0 message register, `BADGE` and `MSG_INFO`.
* **`sched.set_thread_state.dfA`**: any `STATE` write from a `BlkOK` state is a `K8` footprint with the frame
  `tc t 3328` (MdbLiveX's `dfR` without the `BlkOK` post).
* **`tcb.decode.flagsDF`**: TCB SetFlags is a `DF (curW s) ∅` step — the target's stall, the caller's restart, the
  `FLAGS` word (3456) by MdbPacL's `tcb_wr_df`, the optional `fpu_release` (arch state), the reply words, the caller
  set running; the truncated error writes nothing after the stall.
* **`syscall.decode_invocation.flags_sysL`**: the Thread arm at SetFlags keeps `SysL ∧ SymL` (`SysL.df`).
  MdbDfM's `DecArmL` / `armL` take the arm.

(gen 140) **`tcb.decode.flagsDFK`** (`flagsDF`'s body, moved, `BlkOK` carried: the restart's `STATE` equation by
`restart_blk`, kept by the flags write (`field_ne`) and the reply words (`blk_rf`), then `running_bxi`).

Named premises: none. No case fact.
-/
import Fl4ProofsA64.P1.MdbPacL
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}

/-! ## The register steps -/

/-- **A thread's register write is a `DF` step and a user-context step** (module docstring). -/
theorem obj.Tcb.set_reg.dfX {c : U64} {Ko : Set Nat} {s : S}
    (C : LvC st H.tcbs Cs H.omega H.frame H.replies H.scs H.ntfns H.scBits s) {t r v : U64} (ht : t ∈ H.tcbs)
    (hr : r.val < 384) :
    obj.Tcb.set_reg st t s r v ⦃ s' => DF st H Cs c Ko s s' ∧ WritesIn st s s' (XferFoot H.tcbs ∅) ⦄ :=
  WP.spec_mono (WP.spec_and (WP.spec_and (obj.Tcb.set_reg.wrK s t r v (C.tcb t ht) hr)
    (obj.Tcb.set_reg.rf (v := v) (s := s) C.tcb ht hr)) (regW_lv C (v := v) ht hr))
    fun s' ⟨⟨⟨K, hK, e⟩, w⟩, l⟩ => by
      refine ⟨DF.ofKL ?_ l (LvF.none_le _), w⟩
      rw [e]
      exact K8.foot_field C.tcb ht (by omega) (by omega) (by omega) ⟨by omega, by omega, by omega, by omega⟩

/-- **`set_mr` at index 0** (a message register): a `DF` step and a user-context step. -/
theorem msg.set_mr.df0 {c : U64} {Ko : Set Nat} {s : S}
    (C : LvC st H.tcbs Cs H.omega H.frame H.replies H.scs H.ntfns H.scBits s) {t buf v : U64} (ht : t ∈ H.tcbs) :
    msg.set_mr st s t buf 0#u64 v ⦃ r => DF st H Cs c Ko s r.2 ∧ WritesIn st s r.2 (XferFoot H.tcbs ∅) ⦄ := by
  unfold msg.set_mr
  simp only [show (0#u64 : U64) < msg.N_MSG_REGISTERS by simp [msg.N_MSG_REGISTERS], ↓reduceIte]
  refine WP.spec_bind (msg.msg_register.lt 0#u64) fun i hi => ?_
  refine WP.spec_bind (obj.Tcb.set_reg.dfX (c := c) (Ko := Ko) (v := v) C ht hi) fun s1 w1 => ?_
  simp only [lift, bind_ok]
  exact (WP.spec_ok _).2 w1

/-- **`reply_words`** (`BADGE`, `MSG_INFO`): a `DF` step and a user-context step. -/
theorem tcb.reply_words.df {c : U64} {Ko : Set Nat} {s : S}
    (C : LvC st H.tcbs Cs H.omega H.frame H.replies H.scs H.ntfns H.scBits s) {t n : U64} (ht : t ∈ H.tcbs) :
    tcb.reply_words st s t n ⦃ s' => DF st H Cs c Ko s s' ∧ WritesIn st s s' (XferFoot H.tcbs ∅) ⦄ := by
  unfold tcb.reply_words msg.set_msg_info
  refine WP.spec_bind (obj.Tcb.set_reg.dfX (c := c) (Ko := Ko) (v := 0#u64) C ht
    (by simp [layout.reg.BADGE, layout.reg.X0])) fun s1 ⟨d1, w1⟩ => ?_
  refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun mi _ => ?_
  refine WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 mi) fun w _ => ?_
  exact WP.spec_mono (obj.Tcb.set_reg.dfX (c := c) (Ko := Ko) (v := w) (C.of_lv d1.lv) ht
    (by simp [layout.reg.MSG_INFO, layout.reg.X1])) fun s2 ⟨d2, w2⟩ => ⟨d1.trans d2, rf_trans w1 w2⟩

/-- **A `STATE` write from a `BlkOK` state**: a `K8` footprint with no SC, and the frame `tc t 3328`. -/
theorem sched.set_thread_state.dfA (s : S) (t v : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (ht : t ∈ H.tcbs) :
    sched.set_thread_state st s t v ⦃ s' => K8.Foot st H.tcbs Cs H.frame ∅ H.scBits ∅ s s' ∧
      LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.tc t 3328) s s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨Q, R, q⟩ := h.1
  exact WP.spec_and (K8.sched.set_thread_state.kw8 (Sg := H.frame) (Scs := ∅) (Z := H.scBits) (Es := ∅) s t _ q ht)
    (sched.set_thread_state.lv C t _ ht)

/-! ## SetFlags -/

section dec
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

set_option maxHeartbeats 2000000 in
/-- (gen 140) **TCB SetFlags is a `DF` step that keeps `BlkOK`** (`flagsDF`'s body, moved; the caller's `RESTART`
kept to the final `RUNNING` write, QueueInvAll's `running_bxi`). -/
theorem tcb.decode.flagsDFK (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (hl : lbl = fl4_abi.label.TCBSetFlags) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      DF st H Cs (L.curW s) ∅ s r.2.1 ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ⦄ := by
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hS : P0.StoreTotal st := L.total
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.dfS hA s a t D.bxi) ?_
  rintro ⟨s1, a1⟩ ⟨h1, ec1, f1, fw1, l1⟩
  try simp only [uncurry_apply_pair]
  have d1 : DF st H Cs (L.curW s) ∅ s s1 := DF.ofKL fw1 l1 (LvF.none_le _)
  iterate 22
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by
    rw [stA_eq, f1 _ hct _ (by simp) (by simp), ← stA_eq]; exact D.run
  suffices K : tcb.decode_set_flags st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      DF st H Cs (L.curW s) ∅ s1 r.2.1 ∧ BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ⦄ from
    WP.spec_mono K fun r d2 => ⟨d1.trans d2.1, d2.2⟩
  unfold tcb.decode_set_flags
  split
  · simp only [error.truncated, bind_ok]; exact (WP.spec_ok _).2 ⟨DF.refl _, h1.blk⟩
  refine WP.spec_bind (sched.cur_thread.spec s1) fun ct ect => ?_
  have e : ct = L.curW s := (show ct = L.curW s1 from ect).trans ec1
  subst e
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun clr _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun sv _ => ?_
  unfold tcb.restart_caller
  step with sched.cur_thread.spec as ⟨ct', ect'⟩
  have e' : ct' = L.curW s := (show ct' = L.curW s1 from ect').trans ec1
  subst e'
  refine WP.spec_bind (WP.spec_and (sched.set_thread_state.dfR s1 (L.curW s) h1.blk hct run1)
    (sched.set_thread_state.restart_blk (Es := ∅) s1 (L.curW s) h1.blk hct (runnable_ok run1).1
      (runnable_ok run1).2)) fun s2 ⟨⟨h2, fw2, l2⟩, _, _, est2, _⟩ => ?_
  have d2 : DF st H Cs (L.curW s) ∅ s1 s2 := DF.ofKL fw2 l2 (tc_le _ _)
  have C2 := LvC.of_blk h2
  refine WP.spec_bind (P0.obj.Tcb.flags.p0 st t s2 hS) fun f _ => ?_
  simp only [lift, bind_ok]
  refine WP.spec_bind (obj.Tcb.set_flags.wr s2 t _) fun s3 e3 => ?_
  have d3 : DF st H Cs (L.curW s) ∅ s1 s3 := by
    rw [e3]
    exact d2.trans (tcb_wr_df C2 ht (K := 3456#u64) (by simp) (by simp) (by simp) (by simp) (by unfold LvO; simp))
  have h3 : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3 := by
    rw [e3]; exact (bxi_field (BlkOK.bxi h2) ht (by simp) (by simp) (by simp) (by simp)).blk
  have C3 := LvC.of_blk h3
  have est3 : L.mem s3 (stA (L.curW s)) = sched.TS_RESTART := by
    have hne : wa t 3456#u64 ≠ wa (L.curW s) 3328#u64 :=
      field_ne (C2.tcb t ht) (C2.tcb _ hct) (by simp) (by simp) (fun _ => by simp)
    rw [e3, stA_eq, L.mem_wr_ne (field_aligned (C2.tcb t ht) (by simp) (by simp))
      (field_aligned (C2.tcb _ hct) (by simp) (by simp))
      (fun e => by first | exact hne (UScalar.eq_of_val_eq e) | exact hne (UScalar.eq_of_val_eq e).symm),
      ← stA_eq, est2]
  -- the tail: the optional reply words, then running
  have TL : ∀ (s4 : S) (a2 : A), DF st H Cs (L.curW s) ∅ s3 s4 → WritesIn st s3 s4 (XferFoot H.tcbs ∅) →
      (do
        let s5 ← sched.set_thread_state st s4 (L.curW s) sched.TS_RUNNING
        ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s5, a2)) ⦃ r =>
          DF st H Cs (L.curW s) ∅ s1 r.2.1 ∧ BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ⦄ := fun s4 a2 d4 w4 => by
    obtain ⟨b4, -, -, f4⟩ := blk_rf h3 w4
    have e4 : L.mem s4 (stA (L.curW s)) = sched.TS_RESTART := by
      rw [stA_eq, f4 _ hct _ (by simp) (by simp) (by simp), ← stA_eq, est3]
    refine WP.spec_bind (WP.spec_and (sched.set_thread_state.dfA s4 (L.curW s) _ b4 hct)
      (sched.set_thread_state.running_bxi (BlkOK.bxi b4) hct e4)) fun s5 ⟨⟨f5, l5⟩, h5⟩ => ?_
    exact (WP.spec_ok _).2 ⟨d3.trans (d4.trans (DF.ofKL f5 l5 (tc_le _ _))), h5.blk⟩
  split
  · refine WP.spec_bind (hA.fpu_release a1 t) fun a2 _ => ?_
    split
    · refine WP.spec_bind (P0.msg.lookup_ipc_buffer.p0 st s3 true _ hS) fun b _ => ?_
      refine WP.spec_bind (msg.set_mr.df0 (c := L.curW s) (Ko := ∅) C3 hct) ?_
      rintro ⟨n, s4⟩ ⟨d4, w4⟩
      try simp only [uncurry_apply_pair]
      refine WP.spec_bind (tcb.reply_words.df (c := L.curW s) (Ko := ∅) (C3.of_lv d4.lv) hct) fun s5 ⟨d5, w5⟩ => ?_
      exact TL s5 _ (d4.trans d5) (rf_trans w4 w5)
    · exact TL s3 _ (DF.refl _) (WritesIn.refl _ _)
  · split
    · refine WP.spec_bind (P0.msg.lookup_ipc_buffer.p0 st s3 true _ hS) fun b _ => ?_
      refine WP.spec_bind (msg.set_mr.df0 (c := L.curW s) (Ko := ∅) C3 hct) ?_
      rintro ⟨n, s4⟩ ⟨d4, w4⟩
      try simp only [uncurry_apply_pair]
      refine WP.spec_bind (tcb.reply_words.df (c := L.curW s) (Ko := ∅) (C3.of_lv d4.lv) hct) fun s5 ⟨d5, w5⟩ => ?_
      exact TL s5 _ (d4.trans d5) (rf_trans w4 w5)
    · exact TL s3 _ (DF.refl _) (WritesIn.refl _ _)

/-- **TCB SetFlags is a `DF` step** (module docstring). -/
theorem tcb.decode.flagsDF (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (hl : lbl = fl4_abi.label.TCBSetFlags) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      DF st H Cs (L.curW s) ∅ s r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode.flagsDFK hA D hl) fun _ h => h.1

/-- **The Thread arm of `decode_invocation` at SetFlags keeps `SysL ∧ SymL`.** -/
theorem syscall.decode_invocation.flags_sysL (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetFlags) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)
  · exact WP.spec_mono (tcb.decode.flagsDF hA D hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d

end dec

end ST
end R
end W7

end

end Fl4ProofsA64.P1
