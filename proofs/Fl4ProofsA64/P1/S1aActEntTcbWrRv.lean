import Fl4ProofsA64.P1.S1aSeamWrLoops
import Fl4ProofsA64.P1.S1aSchedRestartRv
import Fl4ProofsA64.P1.QueueDecTcbRv
import Fl4ProofsA64.P1.QueueIpc

/-!
P1 (aarch64, Wave 36 slot 2, leaf 1b): **`write_registers` and `decode_write_registers` keep `RunVcpuInv`** (every return path).

* **`tcb.write_registers.rvi`**: from `BlkOK` and `RunVcpuInv` at the start, `write_registers` ends in a `BlkOK` and `RunVcpuInv` state:
  the two copy loops and the `NEXT_IP` write through S3's `WrLoopKeep` (register words only), `post_modify_registers` is the identity,
  the resume through S5's `sched.restart.rvi`, and the final `reschedule_required` keeps `STATE` / `RUN_VCPU` (`.fldX`).
* **`tcb.decode_write_registers.rvi`**: after the stall (`Stalled`), the decode (truncated / illegal / the caller's restart then `write_registers`) ends in a `RunVcpuInv` state.

Premises: [P] `P0.ArchTotal`; the decode's entry facts (`DecPre`, `Stalled`) as `tcb.decode_write_registers.dec`. No `[S]`/`[W]`/`[V?]`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1.W7.R.ST

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64} {U : Set U64} {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- **`write_registers` keeps `BlkOK` and `RunVcpuInv`** (module docstring). -/
theorem tcb.write_registers.rvi (hA : P0.ArchTotal ar) {s : S} {a : A}
    {dest : U64} {resume : Bool} {n buf : U64} (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hd : dest ∈ T)
    (hRV : RunVcpuInv st T s) :
    tcb.write_registers st ar s a dest resume n buf ⦃ r =>
      BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac r.1 ∧ RunVcpuInv st T r.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hT := h.1.choose_spec.choose_spec.tcbs
  unfold tcb.write_registers
  refine WP.spec_bind (sched.cur_thread.spec s) fun ct _ => ?_
  step as ⟨i, _⟩
  refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun nn _ => ?_
  refine WP.spec_bind (WP.spec_and (tcb.write_registers_loop0.rf (s0 := s) hT hd (WritesIn.refl _ _))
    (tcb.write_registers_loop0.fp (H := H) (Cs := Cs) (Ω := Ω) s hT hd)) fun s1 ⟨w1, k1⟩ => ?_
  refine WP.spec_bind (WP.spec_and (tcb.write_registers_loop1.rf (s0 := s) hT hd w1)
    (tcb.write_registers_loop1.fp (H := H) (Cs := Cs) (Ω := Ω) s1 hT hd)) fun s2 ⟨w2, k2⟩ => ?_
  refine WP.spec_bind (P0.obj.Tcb.reg.p0 st dest s2 _ hS) fun pc _ => ?_
  refine WP.spec_bind (WP.spec_and (obj.Tcb.set_reg.rf (v := pc) (s := s2) hT hd (by simp [layout.reg.NEXT_IP]))
    (WrLoopKeep.set_reg (H := H) (Cs := Cs) (Ω := Ω) hT hd s2 _ pc (by simp [layout.reg.NEXT_IP])
      (WrLoopKeep.refl dest s2))) fun s3 ⟨w3, k3⟩ => ?_
  have pm : tcb.post_modify_registers st s3 dest ⦃ s' => s' = s3 ⦄ := by
    unfold tcb.post_modify_registers; exact (WP.spec_ok _).2 rfl
  refine WP.spec_bind (WP.spec_and (tcb.post_modify_registers.rf (s := s3) hT hd) pm) fun s4 ⟨w4, e4⟩ => ?_
  have h4 := (blk_rf h (rf_trans (rf_trans w2 w3) w4)).1
  have rv4 : RunVcpuInv st T s4 := by rw [e4]; exact k3.2.2 (k2.2.2 (k1.2.2 hRV))
  obtain ⟨⟨Q, R, q⟩, hB, hX, hSc, hSg⟩ := h4
  have fin : ∀ (s5 : S) (a5 : A), BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s5 → RunVcpuInv st T s5 →
      (do
        let t ← sched.cur_thread st s5
        let b ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq dest t
        if b then do
          let s6 ← sched.reschedule_required st s5
          ok (s6, a5)
        else ok (s5, a5)) ⦃ r => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac r.1 ∧ RunVcpuInv st T r.1 ⦄ := by
    intro s5 a5 b5 r5
    refine WP.spec_bind (sched.cur_thread.spec s5) fun t1 _ => ?_
    simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
    split
    · obtain ⟨⟨Q5, R5, q5⟩, hB5, -, -, hSg5⟩ := id b5
      refine WP.spec_bind (WP.spec_and (sched.reschedule_required.blk s5 b5) (WP.spec_and
        (sched.reschedule_required.fldX (K := 3328#u64) s5 Q5 R5 q5 hB5 hSg5 (by simp) (by simp) (by simp) (by simp))
        (sched.reschedule_required.fldX (K := 3672#u64) s5 Q5 R5 q5 hB5 hSg5 (by simp) (by simp) (by simp) (by simp))))
        fun s6 ⟨b6, f1, f2⟩ => ?_
      exact (WP.spec_ok _).2 ⟨b6.1, r5.rvSt fun y hy => ⟨by rw [stA_eq]; exact f1 y hy, f2 y hy⟩⟩
    · exact (WP.spec_ok _).2 ⟨b5, r5⟩
  refine WP.spec_bind (Pₘ := fun r : S × A => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac r.1 ∧ RunVcpuInv st T r.1) ?_ ?_
  · split
    · exact WP.spec_mono (WP.spec_and (sched.restart.tinv hA s4 a dest ⟨⟨Q, R, q⟩, hB, hX, hSc, hSg⟩ hd)
        (sched.restart.rvi hA s4 a dest Q R q hd hB hX hSc rv4)) fun r hr => by
        obtain ⟨s5, a5⟩ := r; exact hr
    · exact (WP.spec_ok _).2 ⟨⟨⟨Q, R, q⟩, hB, hX, hSc, hSg⟩, rv4⟩
  rintro ⟨s5, a5⟩ ⟨b5, r5⟩
  exact fin s5 a5 b5 r5

set_option maxHeartbeats 2000000 in
/-- **`decode_write_registers` after the stall keeps `RunVcpuInv`** (module docstring). -/
theorem tcb.decode_write_registers.rvi (hA : P0.ArchTotal ar)
    {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : obj.Slot}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st T Cs Ω H Sg Rp Scs Nt Z U Ac s (.Thread t) extra) (h1 : Stalled st T Cs Ω H Sg Rp Scs Nt Z Ac s s1) :
    tcb.decode_write_registers st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ _ s' _ =>
      RunVcpuInv st T s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ T := D.cap.2.1 t rfl
  have rv1 := h1.rv D
  unfold tcb.decode_write_registers
  split
  · simp only [error.truncated, bind_ok]; exact (WP.spec_ok _).2 rv1
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun flags _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun w _ => ?_
  step as ⟨i, _⟩
  split
  · simp only [error.truncated, bind_ok]; exact (WP.spec_ok _).2 rv1
  refine WP.spec_bind (sched.cur_thread.spec s1) fun ct _ => ?_
  simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
  split
  · simp only [error.illegal, bind_ok]; exact (WP.spec_ok _).2 rv1
  refine WP.spec_bind (WP.spec_and (h1.restart D) (h1.restart0R D)) fun s2 ⟨⟨h2, _, _, _⟩, _, rv2⟩ => ?_
  simp only [lift, bind_ok]
  refine WP.spec_bind (tcb.write_registers.rvi hA h2 ht rv2) ?_
  rintro ⟨s3, a3⟩ h3
  exact (WP.spec_ok _).2 h3.2

local macro "lbl_ne4" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetEPTRoot, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 2000000 in
/-- **`tcb.decode` at `TCBWriteRegisters` keeps `RunVcpuInv`** (the stall, the label walk, `decode_write_registers.rvi`). -/
theorem tcb.decode.writeRegsRv (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st T Cs Ω H Sg Rp Scs Nt Z U Ac s (.Thread t) extra) (hl : lbl = fl4_abi.label.TCBWriteRegisters) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r => RunVcpuInv st T r.2.1 ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.bxi hA s a t D.bxi) ?_
  rintro ⟨s1, a1⟩ ⟨hb1, ea, ec, eid, ecs, fld, eΩ, wn⟩
  have h1 : Stalled st T Cs Ω H Sg Rp Scs Nt Z Ac s s1 := { bxi := hb1, act := ea, cur := ec, csc := ecs, fld := fld, node := wn }
  try simp only [uncurry_apply_pair, WP.uncurry'_pair]
  iterate 4
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne4
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact WP.spec_mono (tcb.decode_write_registers.rvi hA D h1) fun _ h => h

end

end Fl4ProofsA64.P1
