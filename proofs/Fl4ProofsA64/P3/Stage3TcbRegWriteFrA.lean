/-
P3 (AArch64, A64-P3 Stage 4, line tcbregw): **the register-range write footprint of `write_registers`' loops**:
`set_reg`, both WriteRegisters loops and both CopyRegisters loops write only `PlainRegW T` words (the TCB words `[256, 3328)` of a thread in `T`).
Generated from the P1 `rf` lemmas of `QueueDecTcb` / `QueueReplyX` (`XferFoot` -> `PlainRegW`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.TcbWriteBridgeA
import Fl4ProofsA64.P3.Stage3TcbWordsA
import Fl4ProofsA64.P1.QueueDecTcb
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1

noncomputable section

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64}

theorem obj.Tcb.set_reg.plainA {s : S} {t r v : U64} (hT : TcbPlaced T) (ht : t ∈ T) (hr : r.val < 384) :
    obj.Tcb.set_reg st t s r v ⦃ s' => WritesIn st s s' (PlainRegW T) ⦄ :=
  WP.spec_mono (obj.Tcb.set_reg.wrK s t r v (hT t ht) hr) fun s' ⟨K, hK, e⟩ => by
    subst e
    exact (writesIn_wr (field_aligned (hT t ht) (by omega) (by omega))).mono fun b e => by
      refine ⟨t, ht, ?_, ?_⟩ <;> rw [e, field_val (hT t ht) (by omega)] <;> omega

/-- Register-range writes are message-transfer writes (`XferFoot`): the aligned words of `PlainRegW`. -/
theorem WritesIn.plain_xferA {s s' : S} (hT : TcbPlaced T) (w : WritesIn st s s' (PlainRegW T)) :
    WritesIn st s s' (XferFoot T ∅) :=
  ⟨w.1, w.2.1, fun b hb hn => w.2.2 b hb fun hp => hn (by
    obtain ⟨t, ht, h1, h2⟩ := hp
    have hb' : b.val < 2 ^ 64 := by have := b.hBounds; simpa [U64.size_def, U64.numBits] using this
    have hta := (hT t ht).align
    have hk : (⟨BitVec.ofNat 64 (b.val - t.val)⟩ : U64).val = b.val - t.val := by
      show (BitVec.ofNat 64 (b.val - t.val)).toNat = _
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    refine Or.inl ⟨t, ht, ⟨BitVec.ofNat 64 (b.val - t.val)⟩, by omega, by unfold Aligned at hb; omega, ?_⟩
    apply UScalar.eq_of_val_eq
    rw [field_val (hT t ht) (by omega), hk]
    omega)⟩

theorem tcb.write_registers_loop0.plainA {s0 s : S} {dest buf ct n i : U64} (hT : TcbPlaced T) (hd : dest ∈ T)
    (h : WritesIn st s0 s (PlainRegW T)) :
    tcb.write_registers_loop0 st s dest buf ct n i ⦃ s' => WritesIn st s0 s' (PlainRegW T) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.write_registers_loop0
  apply loop.spec_decr_nat (measure := fun y => 17 - y.2.val)
    (inv := fun y => WritesIn st s0 y.1 (PlainRegW T))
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
    refine WP.spec_bind (obj.Tcb.set_reg.plainA (v := v5) (s := s1) hT hd hr') fun s2 w2 => ?_
    step as ⟨j2, hj2⟩
    exact ⟨(h1.trans w2).mono (fun _ hb => hb.elim id id), by omega⟩
  · exact h


theorem tcb.write_registers_loop1.plainA {s0 s : S} {dest buf ct n i : U64} (hT : TcbPlaced T) (hd : dest ∈ T)
    (h : WritesIn st s0 s (PlainRegW T)) :
    tcb.write_registers_loop1 st s dest buf ct n i ⦃ s' => WritesIn st s0 s' (PlainRegW T) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.write_registers_loop1
  apply loop.spec_decr_nat (measure := fun y => 19 - y.2.val)
    (inv := fun y => WritesIn st s0 y.1 (PlainRegW T))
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
    refine WP.spec_bind (obj.Tcb.set_reg.plainA (v := v5) (s := s1) hT hd hr') fun s2 w2 => ?_
    step as ⟨j2, hj2⟩
    exact ⟨(h1.trans w2).mono (fun _ hb => hb.elim id id), by omega⟩
  · exact h


theorem tcb.copy_registers_loop0.plainA {s0 s : S} {dest src i : U64} (hT : TcbPlaced T) (hd : dest ∈ T)
    (h : WritesIn st s0 s (PlainRegW T)) :
    tcb.copy_registers_loop0 st s dest src i ⦃ s' => WritesIn st s0 s' (PlainRegW T) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.copy_registers_loop0
  apply loop.spec_decr_nat (measure := fun y => 17 - y.2.val)
    (inv := fun y => WritesIn st s0 y.1 (PlainRegW T))
  · rintro ⟨s1, j⟩ h1
    simp only at h1
    try dsimp only
    unfold tcb.copy_registers_loop0.body
    try dsimp only
    split
    swap
    · exact (WP.spec_ok _).2 h1
    rename_i hj
    have hj' : j.val < 17 := by simpa [tcb.N_FRAME, tcb.N_GP] using hj
    simp only [lift, bind_ok]
    have hl : (UScalar.cast .Usize j : Usize).val < regs.FRAME_REGISTERS.val.length := by
      rw [regs.FRAME_REGISTERS.property]; rw [cast_usize_small (by omega)]; simp; omega
    refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec _ _ hl) fun r hr => ?_
    have hr' : r.val < 384 := by
      rw [hr]; unfold regs.FRAME_REGISTERS
      exact regs_lt _ _ (by simp [layout.reg.FAULT_IP, layout.reg.SP_EL0, layout.reg.SPSR_EL1, layout.reg.X0, layout.reg.X1, layout.reg.X2, layout.reg.X3, layout.reg.X4, layout.reg.X5, layout.reg.X6, layout.reg.X7, layout.reg.X8, layout.reg.X16, layout.reg.X17, layout.reg.X18, layout.reg.X29, layout.reg.X30]) _ (List.getElem_mem _)
    refine WP.spec_bind (P0.obj.Tcb.reg.p0 st src s1 r hS) fun v _ => ?_
    refine WP.spec_bind (P0.regs.sanitise_for_tcb.p0 st s1 dest r v hS) fun v5 _ => ?_  -- a64
    refine WP.spec_bind (obj.Tcb.set_reg.plainA (v := v5) (s := s1) hT hd hr') fun s2 w2 => ?_
    step as ⟨j2, hj2⟩
    exact ⟨(h1.trans w2).mono (fun _ hb => hb.elim id id), by omega⟩
  · exact h


theorem tcb.copy_registers_loop1.plainA {s0 s : S} {dest src i : U64} (hT : TcbPlaced T) (hd : dest ∈ T)
    (h : WritesIn st s0 s (PlainRegW T)) :
    tcb.copy_registers_loop1 st s dest src i ⦃ s' => WritesIn st s0 s' (PlainRegW T) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.copy_registers_loop1
  apply loop.spec_decr_nat (measure := fun y => 19 - y.2.val)
    (inv := fun y => WritesIn st s0 y.1 (PlainRegW T))
  · rintro ⟨s1, j⟩ h1
    simp only at h1
    try dsimp only
    unfold tcb.copy_registers_loop1.body
    try dsimp only
    split
    swap
    · exact (WP.spec_ok _).2 h1
    rename_i hj
    have hj' : j.val < 19 := by simpa [tcb.N_FRAME, tcb.N_GP] using hj
    simp only [lift, bind_ok]
    have hl : (UScalar.cast .Usize j : Usize).val < regs.GP_REGISTERS.val.length := by
      rw [regs.GP_REGISTERS.property]; rw [cast_usize_small (by omega)]; simp; omega
    refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec _ _ hl) fun r hr => ?_
    have hr' : r.val < 384 := by
      rw [hr]; unfold regs.GP_REGISTERS
      exact regs_lt _ _ (by simp [layout.reg.X9, layout.reg.X10, layout.reg.X11, layout.reg.X12, layout.reg.X13, layout.reg.X14, layout.reg.X15, layout.reg.X19, layout.reg.X20, layout.reg.X21, layout.reg.X22, layout.reg.X23, layout.reg.X24, layout.reg.X25, layout.reg.X26, layout.reg.X27, layout.reg.X28, layout.reg.TPIDR_EL0, layout.reg.TPIDRRO_EL0]  -- a64: A64 GP_REGISTERS
      ) _ (List.getElem_mem _)
    refine WP.spec_bind (P0.obj.Tcb.reg.p0 st src s1 r hS) fun v _ => ?_
    refine WP.spec_bind (P0.regs.sanitise_for_tcb.p0 st s1 dest r v hS) fun v5 _ => ?_  -- a64
    refine WP.spec_bind (obj.Tcb.set_reg.plainA (v := v5) (s := s1) hT hd hr') fun s2 w2 => ?_
    step as ⟨j2, hj2⟩
    exact ⟨(h1.trans w2).mono (fun _ hb => hb.elim id id), by omega⟩
  · exact h


end

end

end Fl4ProofsA64.P3
