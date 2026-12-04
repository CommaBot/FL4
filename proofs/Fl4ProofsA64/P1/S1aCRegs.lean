/-
P1 (aarch64, A64-P1 completion, stage 1 (a9)): **TCB WriteRegisters keeps every capability** (tcb.rs
`write_registers`).

* **`tcb.write_registers_loop0.dfR` / `loop1.dfR`**: the register loops are `DF` steps (QueueDecTcb's `.rf` loops
  with `set_reg.dfX`).
* **`resched.dm`**: `reschedule_required` is a `DM p` step.
* **`syscall.decode_invocation.writeRegs_armS`**: the stall, the caller's restart and the register writes are one
  `DF` step; then `restart` (S1aCRestart) if asked, and the reschedule.

Named premises: [P] `P0.ArchTotal`.
-/
import Fl4ProofsA64.P1.S1aCRestart

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "FK" => K8.Foot st H.tcbs Cs H.frame H.scs H.scBits (EH H)

set_option maxHeartbeats 1000000 in
theorem tcb.write_registers_loop0.dfR {c : U64} {Ko : Set Nat} {s0 s : S} {dest buf ct n i : U64}
    (C : LvC st H.tcbs Cs H.omega H.frame H.replies H.scs H.ntfns H.scBits s0) (hd : dest ∈ H.tcbs)
    (h : DF st H Cs c Ko s0 s ∧ WritesIn st s0 s (XferFoot H.tcbs ∅)) :
    tcb.write_registers_loop0 st s dest buf ct n i ⦃ s' => DF st H Cs c Ko s0 s' ∧ WritesIn st s0 s' (XferFoot H.tcbs ∅) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.write_registers_loop0
  apply loop.spec_decr_nat (measure := fun y => 17 - y.2.val)
    (inv := fun y => DF st H Cs c Ko s0 y.1 ∧ WritesIn st s0 y.1 (XferFoot H.tcbs ∅))
  · rintro ⟨s1, j⟩ h1
    simp only at h1
    try dsimp only
    unfold tcb.write_registers_loop0.body
    try dsimp only
    split
    swap
    · exact (WP.spec_ok _).2 h1
    rename_i hj
    have hj' : j.val < 17 := by simpa [tcb.N_FRAME, tcb.N_GP] using hj
    split
    swap
    · exact (WP.spec_ok _).2 h1
    simp only [lift, bind_ok]
    have hl : (UScalar.cast .Usize j : Usize).val < regs.FRAME_REGISTERS.val.length := by
      rw [regs.FRAME_REGISTERS.property]; rw [cast_usize_small (by omega)]; simp; omega
    refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec _ _ hl) fun r hr => ?_
    have hr' : r.val < 384 := by
      rw [hr]; unfold regs.FRAME_REGISTERS
      exact regs_lt _ _ (by simp [layout.reg.FAULT_IP, layout.reg.SP_EL0, layout.reg.SPSR_EL1, layout.reg.X0, layout.reg.X1, layout.reg.X2, layout.reg.X3, layout.reg.X4, layout.reg.X5, layout.reg.X6, layout.reg.X7, layout.reg.X8, layout.reg.X16, layout.reg.X17, layout.reg.X18, layout.reg.X29, layout.reg.X30]) _ (List.getElem_mem _)  -- a64: A64 FRAME_REGISTERS
      --]) _ (List.getElem_mem _)
    step as ⟨i2, _⟩
    refine WP.spec_bind (P0.msg.syscall_arg.p0 st s1 ct buf _ hS) fun v _ => ?_
    refine WP.spec_bind (P0.regs.sanitise_for_tcb.p0 st s1 dest r v hS) fun v5 _ => ?_  -- a64
    refine WP.spec_bind (obj.Tcb.set_reg.dfX (c := c) (Ko := Ko) (v := v5) (s := s1) (C.of_lv h1.1.lv) hd hr')
      fun s2 ⟨d2, w2⟩ => ?_
    step as ⟨j2, hj2⟩
    exact ⟨h1.1.trans d2, rf_trans h1.2 w2, by omega⟩
  · exact h

set_option maxHeartbeats 1000000 in
theorem tcb.write_registers_loop1.dfR {c : U64} {Ko : Set Nat} {s0 s : S} {dest buf ct n i : U64}
    (C : LvC st H.tcbs Cs H.omega H.frame H.replies H.scs H.ntfns H.scBits s0) (hd : dest ∈ H.tcbs)
    (h : DF st H Cs c Ko s0 s ∧ WritesIn st s0 s (XferFoot H.tcbs ∅)) :
    tcb.write_registers_loop1 st s dest buf ct n i ⦃ s' => DF st H Cs c Ko s0 s' ∧ WritesIn st s0 s' (XferFoot H.tcbs ∅) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.write_registers_loop1
  apply loop.spec_decr_nat (measure := fun y => 19 - y.2.val)
    (inv := fun y => DF st H Cs c Ko s0 y.1 ∧ WritesIn st s0 y.1 (XferFoot H.tcbs ∅))
  · rintro ⟨s1, j⟩ h1
    simp only at h1
    try dsimp only
    unfold tcb.write_registers_loop1.body
    try dsimp only
    split
    swap
    · exact (WP.spec_ok _).2 h1
    rename_i hj
    have hj' : j.val < 19 := by simpa [tcb.N_FRAME, tcb.N_GP] using hj
    step as ⟨i0, _⟩
    split
    swap
    · exact (WP.spec_ok _).2 h1
    simp only [lift, bind_ok]
    have hl : (UScalar.cast .Usize j : Usize).val < regs.GP_REGISTERS.val.length := by
      rw [regs.GP_REGISTERS.property]; rw [cast_usize_small (by omega)]; simp; omega
    refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec _ _ hl) fun r hr => ?_
    have hr' : r.val < 384 := by
      rw [hr]; unfold regs.GP_REGISTERS
      exact regs_lt _ _ (by simp [layout.reg.X9, layout.reg.X10, layout.reg.X11, layout.reg.X12, layout.reg.X13, layout.reg.X14, layout.reg.X15, layout.reg.X19, layout.reg.X20, layout.reg.X21, layout.reg.X22, layout.reg.X23, layout.reg.X24, layout.reg.X25, layout.reg.X26, layout.reg.X27, layout.reg.X28, layout.reg.TPIDR_EL0, layout.reg.TPIDRRO_EL0]  -- a64: A64 GP_REGISTERS
      ) _ (List.getElem_mem _)
    step as ⟨i2, _⟩
    refine WP.spec_bind (P0.msg.syscall_arg.p0 st s1 ct buf _ hS) fun v _ => ?_
    refine WP.spec_bind (P0.regs.sanitise_for_tcb.p0 st s1 dest r v hS) fun v5 _ => ?_  -- a64
    refine WP.spec_bind (obj.Tcb.set_reg.dfX (c := c) (Ko := Ko) (v := v5) (s := s1) (C.of_lv h1.1.lv) hd hr')
      fun s2 ⟨d2, w2⟩ => ?_
    step as ⟨j2, hj2⟩
    exact ⟨h1.1.trans d2, rf_trans h1.2 w2, by omega⟩
  · exact h

/-- **`reschedule_required`** is a `DM p` step. -/
theorem resched.dm (p : U64) {s : S} (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) :
    sched.reschedule_required st s ⦃ s' => (BK s') ∧ FK s s' ∧ DM st H Cs p s s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  refine WP.spec_mono (WP.spec_and (sched.reschedule_required.schX (Sg := H.frame) s Q R q hB hSg)
    (K8.sched.reschedule_required.blk s h)) ?_
  rintro s' ⟨⟨-, -, f, -⟩, h', fw⟩
  have f' : FK s s' := fw.mono (Set.empty_subset _)
  have d := DMD.ofNone (p := p) h h0 Y VR (K8.Foot.d fw) (LvF.of_fr C f)
  exact ⟨h', f', ⟨f', d.lv, d.idle, d.isc, d.vr, d.sym⟩⟩

/-- The slot cap names the target thread at a state keeping the `OS` words. -/
theorem namedT_keep {s s' : S} {slot t : U64} (hs : slot ∈ OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (ht : t ∈ H.tcbs) (k : OSKeep st OS s s') :
    ∀ k', H t = some k' → ∃ x ∈ OS, NamesA (capA st s' x) t k' := fun k' hk => by
  have e : H t = some .tcb := ht
  rw [e] at hk; cases hk
  refine ⟨slot, hs, ?_⟩
  rw [k.capA hs, okinj ((capA_eq s slot).symm.trans hcap)]
  exact names_thread

set_option maxHeartbeats 2000000 in
/-- **TCB WriteRegisters** keeps every capability. -/
theorem syscall.decode_invocation.writeRegs_armS (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hSA : ScApart H.scs H.scBits OS)
    (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBWriteRegisters) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have key : tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      DmPost st H Cs OS ia ie Ac s r.2.1 ⦄ := by
    unfold tcb.decode
    refine WP.spec_bind (smp.remote_tcb_stall.stS hA a t D.bxi) ?_
    rintro ⟨s1, a1⟩ ⟨h1, d1⟩
    try simp only [uncurry_apply_pair]
    iterate 4
      refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
      · exact lbl_ne_of_val (by simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBSetPACKeys, fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetEPTRoot, core.num.U64.MAX, U64.rMax])
    refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
    have E1 : DmPost st H Cs OS ia ie Ac s s1 :=
      DmPost.mk' (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)
        h1.bxi.blk (DmW.ofDF d1)
    unfold tcb.decode_write_registers
    refine spec_ite (fun _ => ?_) fun _ => ?_
    · simp only [error.truncated, bind_ok]; exact (WP.spec_ok _).2 E1
    refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun flags _ => ?_
    refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun w _ => ?_
    step as ⟨i, _⟩
    split
    · simp only [error.truncated, bind_ok]; exact (WP.spec_ok _).2 E1
    refine WP.spec_bind (sched.cur_thread.spec s1) fun ct _ => ?_
    simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
    split
    · simp only [error.illegal, bind_ok]; exact (WP.spec_ok _).2 E1
    refine WP.spec_bind (tcb.restart_caller.restartRK D P B Y h1 d1) fun s2 ⟨R, d2⟩ => ?_
    try simp only [lift, bind_ok]
    refine WP.spec_bind (Pₘ := fun r : S × A => DmPost st H Cs OS ia ie Ac s r.1) ?_
      (fun r hr => by obtain ⟨_, _⟩ := r; exact (WP.spec_ok _).2 hr)
    unfold tcb.write_registers
    refine WP.spec_bind (sched.cur_thread.spec s2) fun ct2 _ => ?_
    step as ⟨i2, _⟩
    refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun nn _ => ?_
    have C2 := LvC.of_blk R.blk
    have hT2 := C2.tcb
    refine WP.spec_bind (tcb.write_registers_loop0.dfR (c := L.curW s) (Ko := ∅) (s0 := s2) C2 ht
      ⟨DF.refl _, WritesIn.refl _ _⟩) fun s3 h3 => ?_
    refine WP.spec_bind (tcb.write_registers_loop1.dfR (c := L.curW s) (Ko := ∅) (s0 := s2) C2 ht h3) fun s4 h4 => ?_
    refine WP.spec_bind (P0.obj.Tcb.reg.p0 st t s4 _ hS) fun pc _ => ?_
    refine WP.spec_bind (obj.Tcb.set_reg.dfX (c := L.curW s) (Ko := ∅) (v := pc) (s := s4) (C2.of_lv h4.1.lv) ht
      (by simp [layout.reg.NEXT_IP])) fun s5 ⟨d5, w5⟩ => ?_
    unfold tcb.post_modify_registers
    simp only [bind_ok]
    have dr : DF st H Cs (L.curW s) ∅ s s5 := d2.trans (h4.1.trans d5)
    have b5 := (blk_rf R.blk (rf_trans h4.2 w5)).1
    obtain ⟨B5, Y5⟩ := SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y dr
    have k5 : OSKeep st OS s s5 := (DF.osTab I.del.heap I.del.os D.bxi B I.del.vr P.core0 dr).1
    have P5 := P.keepO k5 dr.w.1
    have fin : ∀ (s6 : S) (a6 : A), (BK s6) → FK s5 s6 → DM st H Cs t s5 s6 →
        (do
          let t_1 ← sched.cur_thread st s6
          let b ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t t_1
          if b then do
            let s7 ← sched.reschedule_required st s6
            ok (s7, a6)
          else ok (s6, a6)) ⦃ r => (BK r.1) ∧ FK s5 r.1 ∧ DM st H Cs t s5 r.1 ⦄ := by
      intro s6 a6 b6 f6 d6
      refine WP.spec_bind (sched.cur_thread.spec s6) fun t1 _ => ?_
      simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
      split
      · refine WP.spec_bind (resched.dm t b6 B.ly.h0 d6.sym d6.vr) fun s7 ⟨b7, f7, d7⟩ => ?_
        exact (WP.spec_ok _).2 ⟨b7, f6.trans f7, d6.trans d7⟩
      · exact (WP.spec_ok _).2 ⟨b6, f6, d6⟩
    have rs : ∀ (flag : Bool), (if flag then sched.restart st ar s5 a1 t else ok (s5, a1)) ⦃ r =>
        (BK r.1) ∧ FK s5 r.1 ∧ DM st H Cs t s5 r.1 ⦄ := fun flag => by
      cases flag
      · have d := DMD.refl (st := st) (H := H) (Cs := Cs) t b5 B.ly.h0 Y5 B5.vr
        exact (WP.spec_ok _).2 ⟨b5, WritesIn.refl _ _, ⟨WritesIn.refl _ _, d.lv, d.idle, d.isc, d.vr, d.sym⟩⟩
      · refine WP.spec_mono (sched.restart.dm hA a1 t b5 ht B.ly.h0 B5.vr Y5) ?_
        rintro ⟨s6, a6⟩ hh
        simpa only [WP.uncurry'_pair] using hh
    refine WP.spec_bind (rs _) ?_
    rintro ⟨s6, a6⟩ ⟨b6, f6, d6⟩
    refine WP.spec_mono (fin s6 a6 b6 f6 d6) ?_
    rintro ⟨s7, a7⟩ ⟨b7, f7, d7⟩
    exact DmPost.mk' (SysL.dfM P5 b5.bxi hSA (namedT_keep P.src hcap ht k5) B5 d7) b7
      (DmW.trans (DmW.ofDF dr) (WritesIn.mono f7 fun _ hb => Or.inr hb))
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s ∧ ArmVsK st H OS Vc s s ∧
        OSKeep st OS s s from
      ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeepOrZero.refl s, ArmVsK.refl s, OSKeep.rfl' s⟩)
  · exact WP.spec_mono key fun r d => by
      obtain ⟨_, s', a'⟩ := r
      have x := ArmQIAt.ofDMK (Vc := Vc) D P B I.del.vr hks hSA d.w d.sys d.blk
      exact ⟨x.1, x.2.1.toDel, x.2.2.2, x.2.2.1⟩

end Fl4ProofsA64.P1.W7.R.ST
