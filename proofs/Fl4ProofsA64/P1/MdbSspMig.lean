/-
P1 (aarch64, gen 149): **`migrate_tcb` of a thread that may run a VCPU, on the debug lists** (gen-149 ruling, item 1,
SetSchedParams' bind arm: the run VCPU's `OWNER_CPU` word is in the write frame, no `runVcpuA target = 0`).

* **`smp.migrate_tcb.symV`**: MdbLiveR's `smp.migrate_tcb.sym` (`DbgS`, `DbgK`) with QueueScBindV's
  `smp.migrate_tcb.frame_fV` (the frame) for any `RUN_VCPU`: `DbgS`, `DbgK`, `DbgTz` at the end and the exact frame
  — the thread's affinity, the debug-list words and, when `RUN_VCPU ≠ 0`, that VCPU's `OWNER_CPU` word
  (QueueScBindVm's `migrate_vcpu_any`; the VCPU is a `VcWords` object, so the word is an `Ω` word outside the TCBs
  and the nodes and the debug facts read no such word).

Named premises: none. Case facts: none.
-/
import Fl4ProofsA64.P1.MdbSspTail
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T Cs Ω Sg : Set U64}
variable {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

set_option maxHeartbeats 4000000 in
/-- **`migrate_tcb` for any `RUN_VCPU`, on the debug lists, with its exact frame** (module docstring). -/
theorem smp.migrate_tcb.symV (hA : P0.ArchTotal ar) (s : S) (a : A) (t cpu : U64) (hT : TcbPlaced T)
    (hN : ∀ c ∈ Cs, NodePlaced st T s c) (hD : DbgTz st T Cs s) (D : DbgS st T Cs s) (hc : L.mem s (affA t) ∈ Cs)
    (hcpu : cpu ∈ Cs) (ht : t ∈ T) (hΩ : ∀ x ∈ Ω, OutsideObjs st T Cs s x)
    (hpo : L.mem s (runVcpuA t) ≠ 0#u64 → VcWords Ω Sg (L.mem s (runVcpuA t))) :
    smp.migrate_tcb st ar s a t cpu ⦃ s' _ => DbgS st T Cs s' ∧ DbgK st T Cs t s s' ∧ DbgTz st T Cs s' ∧
      WritesIn st s s' (fun b => b = affA t ∨ DbgW st T Cs s b ∨
        (L.mem s (runVcpuA t) ≠ 0#u64 ∧ b = ownA (L.mem s (runVcpuA t)))) ⦄ := by
  have hta := hT t ht
  have haa0 : Aligned (affA t) := field_aligned (K := 3520#u64) hta (by simp) (by simp)
  unfold smp.migrate_tcb
  step with obj.Tcb.affinity.spec as ⟨af, haf⟩
  split
  · refine WP.spec_bind (WP.spec_and (objects.debug_remove.sym s t hT hN hD D hc ht)
      (WP.spec_and (objects.debug_remove.frame s t hT hN hD hc ht)
        (objects.debug_remove.view s t hT hN hD hc ht))) fun s1 hh => ?_
    obtain ⟨⟨D1, n1, p1, h1, -⟩, ⟨w1, z1⟩, V1⟩ := hh
    have K1 := DbgK.of_rm ht V1
    refine WP.spec_bind (hA.fpu_flush _ _) fun a2 _ => ?_
    refine WP.spec_bind (hA.fpu_release _ _) fun a3 _ => ?_
    have rv1 : L.mem s1 (runVcpuA t) = L.mem s (runVcpuA t) :=
      w1.mem_eq (field_aligned (K := 3672#u64) hta (by simp) (by simp))
        (notDbgW_field (K := 3672#u64) hT hN ht (by simp) (by simp))
    -- the tail from a state `x` after `debug_remove` (and maybe the `OWNER_CPU` write)
    have tail : ∀ (x : S) (a4 : A), L.ksb x = L.ksb s → DbgS st T Cs x → DbgTz st T Cs x →
        L.mem x (dnA t) = 0#u64 → L.mem x (dpA t) = 0#u64 →
        (∀ c ∈ Cs, L.mem x (L.nodeAt x c layout.node.DEBUG_TCBS) ≠ t) → DbgK st T Cs t s x →
        WritesIn st s x (fun b => DbgW st T Cs s b ∨
          (L.mem s (runVcpuA t) ≠ 0#u64 ∧ b = ownA (L.mem s (runVcpuA t)))) →
        (do
          let s3 ← obj.Tcb.set_affinity st t x cpu
          let s4 ← objects.debug_append st s3 t
          ok (s4, a4)) ⦃ s' _ => DbgS st T Cs s' ∧ DbgK st T Cs t s s' ∧ DbgTz st T Cs s' ∧
            WritesIn st s s' (fun b => b = affA t ∨ DbgW st T Cs s b ∨
              (L.mem s (runVcpuA t) ≠ 0#u64 ∧ b = ownA (L.mem s (runVcpuA t)))) ⦄ := by
      intro x a4 kx Dx zx nx px hx Kx wx
      have hNx : ∀ c ∈ Cs, NodePlaced st T x c := fun c hc' => (hN c hc').ksb kx
      refine WP.spec_bind (obj.Tcb.set_affinity.wr x t cpu) fun s2 e2 => ?_
      subst e2
      obtain ⟨D2, z2, n2, p2, h2, a2', hN2⟩ := DbgS.aff_wr (v := cpu) hT hNx Dx zx ht nx px hx
      have hc2 : L.mem (L.wr x (affA t) cpu) (affA t) ∈ Cs := by rw [a2']; exact hcpu
      refine WP.spec_bind (WP.spec_and (objects.debug_append.view _ t hT hN2 hc2 ht z2
        (by rw [a2']; exact h2 cpu hcpu)) (objects.debug_append.frame _ t hT hN2 z2 hc2 ht)) fun s3 hh3 => ?_
      obtain ⟨V, w3, z3⟩ := hh3
      have kn : ∀ y ∈ T, L.mem (L.wr x (affA t) cpu) (dnA y) = L.mem x (dnA y) := fun y hy =>
        rd_ne haa0 (field_aligned (K := 3576#u64) (hT y hy) (by simp) (by simp))
          (field_ne (K1 := 3520#u64) (K2 := 3576#u64) hta (hT y hy) (by simp) (by simp) (fun _ => by simp))
      have kp : ∀ y ∈ T, L.mem (L.wr x (affA t) cpu) (dpA y) = L.mem x (dpA y) := fun y hy =>
        rd_ne haa0 (field_aligned (K := 3584#u64) (hT y hy) (by simp) (by simp))
          (field_ne (K1 := 3520#u64) (K2 := 3584#u64) hta (hT y hy) (by simp) (by simp) (fun _ => by simp))
      have kh : ∀ c ∈ Cs, L.mem (L.wr x (affA t) cpu) (L.nodeAt (L.wr x (affA t) cpu) c layout.node.DEBUG_TCBS) =
          L.mem x (L.nodeAt x c layout.node.DEBUG_TCBS) := fun c hc => by
        rw [nodeAt_wr]
        exact rd_ne haa0 (nodeAt_aligned (hNx c hc) (by rw [debug_val]; omega) (by rw [debug_val]))
          (fun e => node_ne_field (K := 3520#u64) (hNx c hc) (by rw [debug_val]; omega) ht hta (by simp) e.symm)
      have hW : L.mem (L.wr x (affA t) cpu) (L.nodeAt (L.wr x (affA t) cpu) (L.mem (L.wr x (affA t) cpu) (affA t))
          layout.node.DEBUG_TCBS) = L.mem x (L.nodeAt x cpu layout.node.DEBUG_TCBS) := by
        rw [a2']; exact kh cpu hcpu
      have w2 : WritesIn st s (L.wr x (affA t) cpu) (fun b => b = affA t ∨ DbgW st T Cs s b ∨
          (L.mem s (runVcpuA t) ≠ 0#u64 ∧ b = ownA (L.mem s (runVcpuA t)))) :=
        WritesIn.mono (WritesIn.trans wx (writesIn_wr haa0)) fun b hb => hb.elim Or.inr Or.inl
      refine (WP.spec_ok _).2 ⟨DbgS.append hT D2 z2 hc2 ht n2 p2 h2 V, ⟨fun y hy hyt hyD => ?_,
        fun y hy hyt hyD => ?_, fun c hc => ?_⟩, z3, WritesIn.mono (WritesIn.trans w2 w3) fun b hb => ?_⟩
      · rw [V.dn y hy, if_neg hyt, kn y hy, Kx.dn y hy hyt hyD]
      · have hne : ¬ (L.mem (L.wr x (affA t) cpu) (L.nodeAt (L.wr x (affA t) cpu)
            (L.mem (L.wr x (affA t) cpu) (affA t)) layout.node.DEBUG_TCBS) ≠ 0#u64 ∧
            y = L.mem (L.wr x (affA t) cpu) (L.nodeAt (L.wr x (affA t) cpu)
              (L.mem (L.wr x (affA t) cpu) (affA t)) layout.node.DEBUG_TCBS)) := fun h => by
          have := Kx.hd cpu hcpu
          rw [← hW, ← h.2] at this
          exact this.elim hyt hyD
        rw [V.dp y hy, if_neg hyt, if_neg hne, kp y hy, Kx.dp y hy hyt hyD]
      · rw [V.hd c hc]
        split
        · exact Or.inl rfl
        · rw [kh c hc]; exact Kx.hd c hc
      · rcases hb with hb | hb | ⟨c, hc', e⟩
        · exact hb
        · exact Or.inr (Or.inl (Or.inl hb))
        · exact Or.inr (Or.inl (Or.inr ⟨c, hc', by rw [e, nodeAt_wr, nodeAt_of_ksb kx]⟩))
    refine migrate_vcpu_any hA s1 a3 t cpu _ (fun _ a4 => ?_) (fun hnz a4 => ?_)
    · try dsimp only
      exact tail s1 a4 w1.1 D1 z1 n1 p1 h1 K1 (w1.mono fun _ hb => Or.inl hb)
    · try dsimp only
      have hnz' : L.mem s (runVcpuA t) ≠ 0#u64 := by rw [← rv1]; exact hnz
      have hV1 : VcWords Ω Sg (L.mem s1 (runVcpuA t)) := by rw [rv1]; exact hpo hnz'
      have hN1 : ∀ c ∈ Cs, NodePlaced st T s1 c := fun c hc' => (hN c hc').ksb w1.1
      have ho := (hΩ _ (ownA_vc hV1).2.1).ksb w1.1
      have ha := ho.1
      have kf : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
          L.mem (L.wr s1 (ownA (L.mem s1 (runVcpuA t))) (core.num.U64.wrapping_add cpu 1#u64)) (wa y K) =
            L.mem s1 (wa y K) := fun y hy K hK hK8 =>
        L.mem_wr_ne ha (field_aligned (hT y hy) hK hK8)
          (fun e => out_ne_field ho hy (hT y hy) hK e.symm)
      have kd : ∀ c ∈ Cs,
          L.mem (L.wr s1 (ownA (L.mem s1 (runVcpuA t))) (core.num.U64.wrapping_add cpu 1#u64))
            (L.nodeAt (L.wr s1 (ownA (L.mem s1 (runVcpuA t))) (core.num.U64.wrapping_add cpu 1#u64)) c
              layout.node.DEBUG_TCBS) = L.mem s1 (L.nodeAt s1 c layout.node.DEBUG_TCBS) := fun c hc => by
        rw [nodeAt_wr]
        exact L.mem_wr_ne ha (nodeAt_aligned (hN1 c hc) (by rw [debug_val]; omega) (by rw [debug_val]))
          (fun e => out_ne_node ho hc (hN1 c hc) (by rw [debug_val]; omega) e.symm)
      have kn : ∀ y ∈ T, L.mem (L.wr s1 (ownA (L.mem s1 (runVcpuA t))) (core.num.U64.wrapping_add cpu 1#u64))
          (dnA y) = L.mem s1 (dnA y) := fun y hy => kf y hy 3576#u64 (by simp) (by simp)
      have kp : ∀ y ∈ T, L.mem (L.wr s1 (ownA (L.mem s1 (runVcpuA t))) (core.num.U64.wrapping_add cpu 1#u64))
          (dpA y) = L.mem s1 (dpA y) := fun y hy => kf y hy 3584#u64 (by simp) (by simp)
      refine tail _ a4 ((L.ksb_wr _ _ _).trans w1.1)
        (D1.fr z1 kn kp (fun y hy => kf y hy 3520#u64 (by simp) (by simp)) kd)
        (DbgTz.wr_out hT hN1 ha (notDbgW_out hT hN1 ho) z1) (by rw [kn t ht]; exact n1) (by rw [kp t ht]; exact p1)
        (fun c hc => by rw [kd c hc]; exact h1 c hc)
        ⟨fun y hy hyt hyD => (kn y hy).trans (K1.dn y hy hyt hyD),
          fun y hy hyt hyD => (kp y hy).trans (K1.dp y hy hyt hyD), fun c hc => by rw [kd c hc]; exact K1.hd c hc⟩
        ((w1.trans (writesIn_wr ha)).mono fun b hb => ?_)
      rcases hb with hb | rfl
      · exact Or.inl hb
      · exact Or.inr ⟨hnz', by rw [rv1]⟩
  · try simp only [Aeneas.Std.bind_ok]
    exact (WP.spec_ok _).2 ⟨D, ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun c hc => Or.inr (Or.inr ⟨c, hc, rfl⟩)⟩,
      hD, WritesIn.refl _ _⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
