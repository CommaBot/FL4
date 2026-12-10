import Fl4ProofsA64.P1.S1aSchedWrRegs
import Fl4ProofsA64.P1.QueueDecTcb
import Fl4ProofsA64.P1.QueueReplyX
import Fl4ProofsA64.P1.RunVcpuFam

/-!
P1 (aarch64, Wave 36 slot 3): **the footprint of `write_registers`' two copy loops, for any register count.**

`tcb.write_registers_loop0.fp` / `loop1.fp`: from any state, any count and any index, the loop returns, writes only register words of
the target (`RegWordOf`, TCB offsets `256 .. 3327`), and keeps the queue invariant and `RunVcpuInv`.
`loop0.ind` / `loop1.ind` are the underlying induction: any predicate kept by one register write is kept by the loop.

Premises: the target is a placed TCB of `T`. No other hypothesis, no [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap} {Cs : Set U64}

/-- A predicate kept by every register write of `dest` is kept by the frame-register loop. -/
theorem tcb.write_registers_loop0.ind {P : S → Prop} {s : S} {dest buf ct n i : U64}
    (hstep : ∀ (x : S) (r v : U64), r.val < 384 → P x → obj.Tcb.set_reg st dest x r v ⦃ x' => P x' ⦄) (h : P s) :
    tcb.write_registers_loop0 st s dest buf ct n i ⦃ s' => P s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.write_registers_loop0
  apply loop.spec_decr_nat (measure := fun y => 17 - y.2.val) (inv := fun y => P y.1)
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
      exact regs_lt _ _ (by simp [layout.reg.FAULT_IP, layout.reg.SP_EL0, layout.reg.SPSR_EL1, layout.reg.X0,
        layout.reg.X1, layout.reg.X2, layout.reg.X3, layout.reg.X4, layout.reg.X5, layout.reg.X6, layout.reg.X7,
        layout.reg.X8, layout.reg.X16, layout.reg.X17, layout.reg.X18, layout.reg.X29, layout.reg.X30]) _ (List.getElem_mem _)
    step as ⟨i2, _⟩
    refine WP.spec_bind (P0.msg.syscall_arg.p0 st s1 ct buf _ hS) fun v _ => ?_
    refine WP.spec_bind (P0.regs.sanitise_for_tcb.p0 st s1 dest r v hS) fun v5 _ => ?_
    refine WP.spec_bind (hstep s1 r v5 hr' h1) fun s2 h2 => ?_
    step as ⟨j2, hj2⟩
    exact ⟨h2, by omega⟩
  · exact h

/-- A predicate kept by every register write of `dest` is kept by the general-register loop. -/
theorem tcb.write_registers_loop1.ind {P : S → Prop} {s : S} {dest buf ct n i : U64}
    (hstep : ∀ (x : S) (r v : U64), r.val < 384 → P x → obj.Tcb.set_reg st dest x r v ⦃ x' => P x' ⦄) (h : P s) :
    tcb.write_registers_loop1 st s dest buf ct n i ⦃ s' => P s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.write_registers_loop1
  apply loop.spec_decr_nat (measure := fun y => 19 - y.2.val) (inv := fun y => P y.1)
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
      exact regs_lt _ _ (by simp [layout.reg.X9, layout.reg.X10, layout.reg.X11, layout.reg.X12, layout.reg.X13,
        layout.reg.X14, layout.reg.X15, layout.reg.X19, layout.reg.X20, layout.reg.X21, layout.reg.X22, layout.reg.X23,
        layout.reg.X24, layout.reg.X25, layout.reg.X26, layout.reg.X27, layout.reg.X28, layout.reg.TPIDR_EL0,
        layout.reg.TPIDRRO_EL0]) _ (List.getElem_mem _)
    step as ⟨i2, _⟩
    refine WP.spec_bind (P0.msg.syscall_arg.p0 st s1 ct buf _ hS) fun v _ => ?_
    refine WP.spec_bind (P0.regs.sanitise_for_tcb.p0 st s1 dest r v hS) fun v5 _ => ?_
    refine WP.spec_bind (hstep s1 r v5 hr' h1) fun s2 h2 => ?_
    step as ⟨j2, hj2⟩
    exact ⟨h2, by omega⟩
  · exact h

/-- What the copy loops keep, relative to the state `s`. -/
def WrLoopKeep (st : machine.Store S) [L : LawfulStore st] (T Cs Ω : Set U64) (H : Heap) (t : U64) (s x : S) : Prop :=
  WritesIn st s x (RegWordOf t) ∧
    (∀ Q R, SchedQueuesInv st T Cs Ω H s Q R → SchedQueuesInv st T Cs Ω H x Q R) ∧
    (RunVcpuInv st T s → RunVcpuInv st T x)

/-- One register write keeps `WrLoopKeep`. -/
theorem WrLoopKeep.set_reg {t : U64} {s : S} (hT : TcbPlaced T) (ht : t ∈ T) (x : S) (r v : U64) (hr : r.val < 384)
    (h : WrLoopKeep st T Cs Ω H t s x) :
    obj.Tcb.set_reg st t x r v ⦃ x' => WrLoopKeep st T Cs Ω H t s x' ⦄ := by
  refine WP.spec_mono (obj.Tcb.set_reg.wrK x t r v (hT t ht) hr) fun x' ⟨K, hK, e⟩ => ?_
  have k4 : K.val < 4096 := by omega
  have k8 : K.val % 8 = 0 := by omega
  have w : WritesIn st x x' (RegWordOf t) := by
    rw [e]
    exact (writesIn_wr (field_aligned (hT t ht) k4 k8)).mono fun b hb => ⟨K, by omega, by omega, k8, hb⟩
  refine ⟨(h.1.trans w).mono fun _ hb => hb.elim id id, fun Q R q => ?_, fun hRV => ?_⟩
  · rw [e]
    exact inv_wr_field (h.2.1 Q R q) ht k4 k8 (by omega)
  · rw [e]
    exact (h.2.2 hRV).wr_field hT ht k4 k8 (by omega) (by omega)

theorem WrLoopKeep.refl (t : U64) (s : S) : WrLoopKeep st T Cs Ω H t s s :=
  ⟨WritesIn.refl _ _, fun _ _ q => q, id⟩

/-- **The frame-register loop**: only register words of `t`; the queue invariant and `RunVcpuInv` are kept. -/
theorem tcb.write_registers_loop0.fp (s : S) {t buf ct n i : U64} (hT : TcbPlaced T) (ht : t ∈ T) :
    tcb.write_registers_loop0 st s t buf ct n i ⦃ s' => WrLoopKeep st T Cs Ω H t s s' ⦄ :=
  tcb.write_registers_loop0.ind (WrLoopKeep.set_reg hT ht) (WrLoopKeep.refl t s)

/-- **The general-register loop**: only register words of `t`; the queue invariant and `RunVcpuInv` are kept. -/
theorem tcb.write_registers_loop1.fp (s : S) {t buf ct n i : U64} (hT : TcbPlaced T) (ht : t ∈ T) :
    tcb.write_registers_loop1 st s t buf ct n i ⦃ s' => WrLoopKeep st T Cs Ω H t s s' ⦄ :=
  tcb.write_registers_loop1.ind (WrLoopKeep.set_reg hT ht) (WrLoopKeep.refl t s)

end

end Fl4ProofsA64.P1
