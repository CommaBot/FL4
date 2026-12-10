import Fl4ProofsA64.P1.S1aActIdleBud
import Fl4ProofsA64.P1.S1aActIdleNoVm
import Fl4ProofsA64.P1.QueueYield
import Fl4ProofsA64.P1.QueueKeeps

/-!
P1 (aarch64, Wave 33 slot 2): **`IdleInv` through `activate_thread`** (the middle step of `syscall::finish`; `vcpu::check` is handled in `S1aActIdleFinish`).

* **`IdleInv.ofYW`**: a footprint inside `YW` (an `Ω` word, a thread's register word or its `YIELD_TO` word) keeps `IdleInv`.
* **`NoVm.ofYW`**: a `YW` footprint keeps `NoVm`.
* **`sched.activate_thread.idleInv`** (`IdleInv ∧ NoVm`): `complete_yield_to` (`YW`), then for a `TS_RESTART` thread the `NEXT_IP` register and `set_thread_state … TS_RUNNING`
  (a restarting thread is runnable, hence not the idle thread).

Named premises: none. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat} {Q : U64 → U64 → List U64} {R : U64 → List U64}
variable {A : Type _} {ar : machine.Arch A}

/-- **A `YW` footprint keeps `IdleInv`.** -/
theorem IdleInv.ofYW {s s' : S} (h : SchedQueuesInv st T Cs Ω H s Q R) (hI : IdleInv st s)
    (w : WritesIn st s s' (YW T Ω)) : IdleInv st s' := by
  have hT := h.tcbs
  have hN := h.nodes _ h.cur
  have hidT := h.idleT
  have hiT := hT _ hidT
  have hn : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → ¬ YW T Ω (L.nodeAt s (L.cpu s) o) := fun o ho h8 hb => by
    rcases hb with hm | ⟨y, hy, K, hK, hK8, e⟩
    · exact out_ne_node (h.omega _ hm) h.cur hN ho rfl
    · exact node_ne_field hN ho hy (hT y hy) (by omega) e
  have hf : ∀ K0 : U64, K0.val < 4096 → K0.val % 8 = 0 → K0.val ≠ 3472 → (K0.val < 256 ∨ 3328 ≤ K0.val) →
      ¬ YW T Ω (core.num.U64.wrapping_add (L.idleW s) K0) := fun K0 hK0 hK08 h1 h2 hb => by
    rcases hb with hm | ⟨y, hy, K, hK, hK8, e⟩
    · exact out_ne_field (h.omega _ hm) hidT hiT hK0 rfl
    · exact tcb_word_ne hiT (hT y hy) hK0 (by omega) (fun _ => by first | omega | (simp; omega) | simp) e
  refine hI.of_writesIn w
    (nodeAt_aligned hN (by rw [idle8]; omega) (by rw [idle8])) (hn _ (by rw [idle8]; omega) (by rw [idle8]))
    (nodeAt_aligned hN (by rw [curth0]; omega) (by rw [curth0])) (hn _ (by rw [curth0]; omega) (by rw [curth0]))
    (nodeAt_aligned hN (by rw [curSc24]; omega) (by rw [curSc24])) (hn _ (by rw [curSc24]; omega) (by rw [curSc24]))
    (by rw [stA_eq]; exact field_aligned hiT (by simp) (by simp)) (by rw [stA_eq]; exact hf _ (by simp) (by simp) (by simp) (by simp))
    (field_aligned hiT (K := 3592#u64) (by simp) (by simp)) (hf 3592#u64 (by simp) (by simp) (by simp) (by simp))
    (field_aligned hiT (K := 3464#u64) (by simp) (by simp)) (hf 3464#u64 (by simp) (by simp) (by simp) (by simp))

/-- **A `YW` footprint keeps `NoVm`** (no `YW` word is a `STATE` word). -/
theorem NoVm.ofYW {s s' : S} (h : SchedQueuesInv st T Cs Ω H s Q R) (hv : NoVm st T s)
    (w : WritesIn st s s' (YW T Ω)) : NoVm st T s' := by
  have hT := h.tcbs
  refine NoVm.ofWrites hT w (fun y hy hb => ?_) hv
  rcases hb with hm | ⟨z, hz, K, hK, hK8, e⟩
  · exact out_ne_field (h.omega _ hm) hy (hT y hy) (K := 3328#u64) (by simp) (by rw [stA_eq])
  · exact tcb_word_ne (hT y hy) (hT z hz) (K1 := 3328#u64) (K2 := K) (by simp) (by omega) (fun _ => by first | omega | (simp; omega) | simp)
      (by rw [stA_eq] at e; exact e)

/-- **`activate_thread` keeps `IdleInv` and `NoVm`** (a restarting thread is made `TS_RUNNING`). -/
theorem sched.activate_thread.idleInv (hA : P0.ArchTotal ar) (s : S) (a : A)
    (hb : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hI : IdleInv st s) (hv : NoVm st T s) :
    sched.activate_thread st ar s a ⦃ r => IdleInv st r.1 ∧ NoVm st T r.1 ⦄ := by
  have h0 := hb.1.choose_spec.choose_spec
  have hT := h0.tcbs
  have hcT : L.curW s ∈ T := h0.curT
  unfold sched.activate_thread
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have ect' : ct = L.curW s := ect
  subst ect'
  step with obj.Tcb.yield_to.spec as ⟨i, ei⟩
  refine WP.spec_bind (Pₘ := fun r : S × A => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac r.1 ∧ IdleInv st r.1 ∧
      NoVm st T r.1 ∧ L.curW r.1 = L.curW s) ?_ ?_
  · split
    · refine WP.spec_mono (WP.spec_and (schedcontext.complete_yield_to.blk hA s a _ hb (fun _ => hcT))
        (schedcontext.complete_yield_to.yw hA s a _ hb (fun _ => hcT))) ?_
      rintro ⟨s1, a1⟩ ⟨⟨h1, -, n1⟩, w1⟩
      exact ⟨h1, IdleInv.ofYW h0 hI w1, NoVm.ofYW h0 hv w1, n1.2.2⟩
    · exact (WP.spec_ok _).2 ⟨hb, hI, hv, rfl⟩
  rintro ⟨s1, a1⟩ ⟨h1, hI1, hv1, hc1⟩
  try simp only [WP.uncurry'_pair]
  have q1 := h1.1.choose_spec.choose_spec
  step with obj.Tcb.state.spec as ⟨v, ev⟩
  split
  · rename_i hv'
    step with obj.Tcb.reg.spec as ⟨pc, _⟩
    refine WP.spec_bind (obj.Tcb.set_reg.wrK s1 _ layout.reg.NEXT_IP pc (hT _ hcT)
      (by simp [layout.reg.NEXT_IP])) ?_
    rintro s2 ⟨K, hK, e2⟩
    subst e2
    have hK' : K.val < 3328 := by
      have : layout.reg.NEXT_IP.val < 384 := by simp [layout.reg.NEXT_IP]
      omega
    obtain ⟨h2, -, -⟩ := regW_all (K := K) (v := pc) h1 hcT (by omega) hK' (by omega)
    have hI2 : IdleInv st (L.wr s1 (core.num.U64.wrapping_add (L.curW s) K) pc) :=
      IdleInv.wrField hT (q1.nodes _ q1.cur) q1.idleT hcT hI1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hv2 : NoVm st T (L.wr s1 (core.num.U64.wrapping_add (L.curW s) K) pc) :=
      NoVm.ofWrites hT (writesIn_wr (field_aligned (hT _ hcT) (by omega) (by omega)))
        (fun y hy e => tcb_word_ne (hT y hy) (hT _ hcT) (K1 := 3328#u64) (K2 := K) (by simp) (by omega)
          (fun _ => by first | omega | (simp; omega) | simp) (by rw [stA_eq] at e; exact e)) hv1
    have st2 : L.mem (L.wr s1 (core.num.U64.wrapping_add (L.curW s) K) pc) (stA (L.curW s)) = sched.TS_RESTART := by
      rw [stA_eq, L.mem_wr_ne (field_aligned (hT _ hcT) (by omega) (by omega))
        (field_aligned (hT _ hcT) (by simp) (by simp))
        (fun e => field_ne (hT _ hcT) (hT _ hcT) (by omega) (by simp) (fun _ => by simp; omega)
          (UScalar.eq_of_val_eq e)), ← stA_eq, ← ev]
      exact hv'
    obtain ⟨⟨Q2, R2, q2⟩, -⟩ := h2
    have hne : L.idleW (L.wr s1 (core.num.U64.wrapping_add (L.curW s) K) pc) ≠ L.curW s := fun e =>
      hI2.1.1 (by rw [e, st2]; exact Or.inr (Or.inl rfl))
    refine WP.spec_bind (WP.spec_and (sched.set_thread_state.idleInv _ _ sched.TS_RUNNING q2 hcT hI2 hne)
      (sched.set_thread_state.noVm _ _ sched.TS_RUNNING q2 hcT (by unfold sched.TS_RUNNING sched.TS_RUNNING_VM; decide) hv2)) fun s3 h3 => ?_
    simp only [WP.spec_ok, WP.uncurry'_pair]; exact h3
  · exact (WP.spec_ok _).2 ⟨hI1, hv1⟩

end
end Fl4ProofsA64.P1
