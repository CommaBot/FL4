/-
P1 (aarch64, gen 108): **VCPU ReadReg keeps `SysL ∧ SymL`** (Architect ruling of 2026-11-29 07:24Z, item 1): no
buffer word — `vcpu.reply1` (vcpu.rs:367–375) replies by `msg::set_mr(s, ct, buf, 0, val)`, and `set_mr` at index
`0 < N_MSG_REGISTERS` writes the caller's message register `X2` only (msg.rs:71–74). The VCPU's words are only
read (`reg_get`, `stall_vcpu`'s `TCB` / `RUN_CALLER` words), so the arm is a MdbLiveX `DF` step.

* **`Stalled.stallD`**: a `remote_tcb_stall` from a `Stalled` state with a `DF` step behind it stays so
  (QueueDecTcb2's `Stalled.stall`, MdbLiveX's `remote_tcb_stall.dfS`); **`vcpu.stall_vcpu.stD`**: the same for
  `stall_vcpu` (two stalls and the arch's `vcpu_flush`, as QueueDecVcpuA's `stall_vcpu.stalled`).
* **`vcpu.reply1.df`**: the optional reply (`BADGE`, message register 0, `MSG_INFO`, MdbRegL's register steps) and
  the final `RUNNING` write (MdbRegL's `set_thread_state.dfA`) are a `DF t` step from a `BlkOK` state.
* **`vcpu.decode_read_reg.df`**: ReadReg is a `DF (curW s) ∅` step — the argument checks (state kept), the stall,
  the value (a VCPU word or the GIC's, read only), the restart (MdbLiveX's `set_thread_state.dfR`), the reply.
* **`syscall.decode_invocation.vcRead_sysL`**: the `Vcpu` arm at ReadReg keeps `SysL ∧ SymL` (`SysL.df`).
  MdbDfM's `DecArmL` / `armL` take the arm.

Named premises: none. No case fact.
(gen 140) **`vcpu.reply1.dfK`** (a restarted thread's reply keeps `BlkOK`, `running_bxi`) and
**`vcpu.decode_read_reg.dfK`** (`decode_read_reg.df`'s body, moved, `BlkOK` carried; `df` its projection).
-/
import Fl4ProofsA64.P1.MdbRegL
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

section dec
variable {A : Type _} {ar : machine.Arch A}

/-- **A stall from a `Stalled` state behind a `DF` step** (module docstring). -/
theorem Stalled.stallD (hA : P0.ArchTotal ar) {s s1 : S} {a1 : A} {y : U64}
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) :
    smp.remote_tcb_stall st ar s1 a1 y ⦃ s2 _ =>
      Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s2 ∧
        DF st H Cs (L.curW s) ∅ s s2 ⦄ := by
  refine WP.spec_mono (WP.spec_and (Stalled.stall hA h1) (smp.remote_tcb_stall.dfS hA s1 a1 y h1.bxi)) ?_
  rintro ⟨s2, a2⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨h2, -, -, -, f2, l2⟩ := hh
  exact ⟨h2, d1.trans (DF.ofKL f2 l2 (LvF.none_le _))⟩

/-- **`stall_vcpu`** from a `Stalled` state behind a `DF` step stays so. -/
theorem vcpu.stall_vcpu.stD (hA : P0.ArchTotal ar) {s s1 : S} {a1 : A} {vc : U64}
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) :
    vcpu.stall_vcpu st ar s1 a1 vc ⦃ r =>
      Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s r.1 ∧
        DF st H Cs (L.curW s) ∅ s r.1 ⦄ := by
  unfold vcpu.stall_vcpu
  simp only [lift, bind_ok]
  refine WP.spec_bind (LawfulStore.read_spec s1 _) fun t _ => ?_
  refine WP.spec_bind (Pₘ := fun r : S × A =>
      Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s r.1 ∧
        DF st H Cs (L.curW s) ∅ s r.1) ?_ ?_
  · split
    · exact WP.spec_mono (Stalled.stallD hA h1 d1) fun r hr => by obtain ⟨s2, a2⟩ := r; exact hr
    · exact (WP.spec_ok _).2 ⟨h1, d1⟩
  rintro ⟨s2, a2⟩ ⟨h2, d2⟩
  try simp only [uncurry_apply_pair]
  refine WP.spec_bind (LawfulStore.read_spec s2 _) fun c _ => ?_
  refine WP.spec_bind (Pₘ := fun r : S × A =>
      Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s r.1 ∧
        DF st H Cs (L.curW s) ∅ s r.1) ?_ ?_
  · split
    · exact WP.spec_mono (Stalled.stallD hA h2 d2) fun r hr => by obtain ⟨s3, a3⟩ := r; exact hr
    · exact (WP.spec_ok _).2 ⟨h2, d2⟩
  rintro ⟨s3, a3⟩ h3
  try simp only [uncurry_apply_pair]
  exact WP.spec_bind (hA.vcpu_flush a3 vc) fun a4 _ => (WP.spec_ok _).2 h3

/-- **`vcpu.reply1`** from a `BlkOK` state is a `DF t` step (module docstring). -/
theorem vcpu.reply1.df {Ko : Set Nat} {s : S}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) {t : U64} (ht : t ∈ H.tcbs)
    (call : Bool) (v : U64) :
    vcpu.reply1 st s t call v ⦃ s' => DF st H Cs t Ko s s' ⦄ := by
  have C := LvC.of_blk h
  unfold vcpu.reply1
  refine WP.spec_bind (Pₘ := fun s1 => DF st H Cs t Ko s s1 ∧ WritesIn st s s1 (XferFoot H.tcbs ∅)) ?_ ?_
  · split
    · refine WP.spec_bind (P0.msg.lookup_ipc_buffer.p0 st s true _ L.total) fun b _ => ?_
      refine WP.spec_bind (obj.Tcb.set_reg.dfX (c := t) (Ko := Ko) (v := 0#u64) C ht
        (by simp [layout.reg.BADGE, layout.reg.X0])) fun s2 ⟨d2, w2⟩ => ?_
      refine WP.spec_bind (msg.set_mr.df0 (c := t) (Ko := Ko) (v := v) (C.of_lv d2.lv) ht) ?_
      rintro ⟨n, s3⟩ ⟨d3, w3⟩
      try simp only [uncurry_apply_pair]
      refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun mi _ => ?_
      unfold msg.set_msg_info
      refine WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 mi) fun w _ => ?_
      exact WP.spec_mono (obj.Tcb.set_reg.dfX (c := t) (Ko := Ko) (v := w) ((C.of_lv d2.lv).of_lv d3.lv) ht
        (by simp [layout.reg.MSG_INFO, layout.reg.X1])) fun s4 ⟨d4, w4⟩ =>
          ⟨d2.trans (d3.trans d4), rf_trans w2 (rf_trans w3 w4)⟩
    · exact (WP.spec_ok _).2 ⟨DF.refl _, WritesIn.refl _ _⟩
  rintro s1 ⟨d1, w1⟩
  have b1 := (blk_rf h w1).1
  exact WP.spec_mono (sched.set_thread_state.dfA s1 t _ b1 ht) fun s2 ⟨f2, l2⟩ =>
    d1.trans (DF.ofKL f2 l2 (tc_le _ _))

/-- (gen 140) **`vcpu.reply1`** of a restarted thread keeps `BlkOK` (`reply1.df` with the final `RUNNING` write by
QueueInvAll's `running_bxi`: the reply words are `XferFoot` words, so `STATE` is kept). -/
theorem vcpu.reply1.dfK {Ko : Set Nat} {s : S}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) {t : U64} (ht : t ∈ H.tcbs)
    (hr : L.mem s (stA t) = sched.TS_RESTART) (call : Bool) (v : U64) :
    vcpu.reply1 st s t call v ⦃ s' => DF st H Cs t Ko s s' ∧ BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ⦄ := by
  have C := LvC.of_blk h
  unfold vcpu.reply1
  refine WP.spec_bind (Pₘ := fun s1 => DF st H Cs t Ko s s1 ∧ WritesIn st s s1 (XferFoot H.tcbs ∅)) ?_ ?_
  · split
    · refine WP.spec_bind (P0.msg.lookup_ipc_buffer.p0 st s true _ L.total) fun b _ => ?_
      refine WP.spec_bind (obj.Tcb.set_reg.dfX (c := t) (Ko := Ko) (v := 0#u64) C ht
        (by simp [layout.reg.BADGE, layout.reg.X0])) fun s2 ⟨d2, w2⟩ => ?_
      refine WP.spec_bind (msg.set_mr.df0 (c := t) (Ko := Ko) (v := v) (C.of_lv d2.lv) ht) ?_
      rintro ⟨n, s3⟩ ⟨d3, w3⟩
      try simp only [uncurry_apply_pair]
      refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun mi _ => ?_
      unfold msg.set_msg_info
      refine WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 mi) fun w _ => ?_
      exact WP.spec_mono (obj.Tcb.set_reg.dfX (c := t) (Ko := Ko) (v := w) ((C.of_lv d2.lv).of_lv d3.lv) ht
        (by simp [layout.reg.MSG_INFO, layout.reg.X1])) fun s4 ⟨d4, w4⟩ =>
          ⟨d2.trans (d3.trans d4), rf_trans w2 (rf_trans w3 w4)⟩
    · exact (WP.spec_ok _).2 ⟨DF.refl _, WritesIn.refl _ _⟩
  rintro s1 ⟨d1, w1⟩
  obtain ⟨b1, -, -, f1⟩ := blk_rf h w1
  have e1 : L.mem s1 (stA t) = sched.TS_RESTART := by
    rw [stA_eq, f1 _ ht _ (by simp) (by simp) (by simp), ← stA_eq, hr]
  exact WP.spec_mono (WP.spec_and (sched.set_thread_state.dfA s1 t _ b1 ht)
    (sched.set_thread_state.running_bxi (BlkOK.bxi b1) ht e1)) fun s2 ⟨⟨f2, l2⟩, h2⟩ =>
    ⟨d1.trans (DF.ofKL f2 l2 (tc_le _ _)), h2.blk⟩

set_option hygiene false in
/-- ReadReg's body after the checks: the stall, the value, the restart, the reply (gen 140: `BlkOK` carried). -/
local macro "rdBodyDK" : tactic => `(tactic| (
  refine WP.spec_bind (vcpu.stall_vcpu.stD hA (Stalled.refl0 D) (DF.refl s)) ?_
  rintro ⟨s1, a1⟩ ⟨h1, d1⟩
  try simp only [uncurry_apply_pair]
  refine WP.spec_bind (hA.vcpu_gic_version a1) fun gv _ => ?_
  refine WP.spec_bind (Pₘ := fun _ => True) (by p0_split) fun val _ => ?_
  have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by
    rw [stA_eq, h1.fld _ hct _ (by simp) (by simp), ← stA_eq]; exact D.run
  refine WP.spec_bind (WP.spec_and (sched.set_thread_state.dfR s1 (L.curW s) h1.bxi.blk hct run1)
    (sched.set_thread_state.restart_blk (Es := ∅) s1 (L.curW s) h1.bxi.blk hct (runnable_ok run1).1
      (runnable_ok run1).2)) fun s2 ⟨⟨h2, fw2, l2⟩, _, _, est2, _⟩ => ?_
  have d2 : DF st H Cs (L.curW s) ∅ s s2 := d1.trans (DF.ofKL fw2 l2 (tc_le _ _))
  refine WP.spec_bind (vcpu.reply1.dfK (Ko := ∅) h2 hct est2 call val) fun s3 ⟨d3, b3⟩ => ?_
  exact (WP.spec_ok _).2 ⟨d2.trans d3, b3⟩))

set_option maxHeartbeats 2000000 in
/-- (gen 140) **VCPU ReadReg is a `DF` step that keeps `BlkOK`** (`decode_read_reg.df`'s body, moved). -/
theorem vcpu.decode_read_reg.dfK (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra) (a : A)
    (vc len : U64) (call : Bool) (buf : U64) :
    vcpu.decode_read_reg st ar s a vc len call buf ⦃ r => DF st H Cs (L.curW s) ∅ s r.2.1 ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  unfold vcpu.decode_read_reg
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · simp only [error.truncated, bind_ok]; exact (WP.spec_ok _).2 ⟨DF.refl _, D.bxi.blk⟩
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun field _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · simp only [error.invalid_arg, bind_ok]; exact (WP.spec_ok _).2 ⟨DF.refl _, D.bxi.blk⟩
  refine WP.spec_bind (P0.vcpu.num_lrs.p0 ar a hA) fun lrs _ => ?_
  refine spec_ite (fun hge => ?_) (fun _ => by rdBodyDK)
  refine WP.spec_bind (Pₘ := fun _ => True)
    (WP.spec_mono (UScalar.sub_spec (by scalar_tac)) fun _ _ => trivial) fun i _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => by rdBodyDK)
  simp only [error.invalid_arg, bind_ok]; exact (WP.spec_ok _).2 ⟨DF.refl _, D.bxi.blk⟩

/-- **VCPU ReadReg is a `DF` step** (module docstring). -/
theorem vcpu.decode_read_reg.df (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra) (a : A)
    (vc len : U64) (call : Bool) (buf : U64) :
    vcpu.decode_read_reg st ar s a vc len call buf ⦃ r => DF st H Cs (L.curW s) ∅ s r.2.1 ⦄ :=
  WP.spec_mono (vcpu.decode_read_reg.dfK hA D a vc len call buf) fun _ h => h.1

/-- **The `Vcpu` arm of `decode_invocation` at ReadReg keeps `SysL ∧ SymL`.** -/
theorem syscall.decode_invocation.vcRead_sysL (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64} {vc : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.ARMVCPUReadReg) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Vcpu vc) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  unfold vcpu.decode
  iterate 2
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) (lbl_ne_of_val (by
      simp [fl4_abi.label.ARMVCPUReadReg, fl4_abi.label.ARMVCPUSetTCB, fl4_abi.label.ARMVCPUInjectIRQ]))) fun _ => ?_
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact WP.spec_mono (vcpu.decode_read_reg.df hA D a vc len call buf) fun r d => by
    obtain ⟨_, s', a'⟩ := r
    exact SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d

end dec

end ST
end R
end W7

end

end Fl4ProofsA64.P1
