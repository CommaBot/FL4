import Fl4ProofsA64.P1.S1aActIdlePrim3
import Fl4ProofsA64.P1.S1aActIdleYield
import Fl4ProofsA64.P1.QueueBudgetG

/-!
P1 (aarch64, Wave 33 slot 2): **`IdleInv` through the budget checks** (`BudPrimG` for `G := IdleInv`).

* **`IdleInv.ofBud`**: a footprint inside `BudNW` (the SC words, the current node's `CONSUMED` and `REPROGRAM` words) keeps `IdleInv`.
* **`IdleInv.wrField`**: a write of a TCB word other than `STATE`/`IN_QUEUES`/`SC` keeps `IdleInv`.
* **`syscall.handle_yield.allGP`**: `handle_yield` keeps any `G` with `BudPrimG` (`charge_budget.allGP`, `cto = false`, so `TmoKG` is not needed; then the SC's `CONSUMED` word, a `BudNW` word); **`syscall.handle_yield.idleInv`** is its `G := IdleInv` case.
* **`BudPrimG.idleInv`**: `IdleInv` satisfies `BudPrimG` (`QueueBudgetG`): `append` of the current thread and `postpone` of its SC's thread
  (the current thread is runnable, the idle thread is not), `reschedule_required`, and the `BudNW` footprint. So `charge_budget.allGP`,
  `check_budget.allGP`, `mcs_preemption_point.allGP` keep `IdleInv`.

Named premises: none. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat} {Q : U64 → U64 → List U64} {R : U64 → List U64}

/-- **A footprint inside `BudNW` keeps `IdleInv`.** -/
theorem IdleInv.ofBud {s s' : S} (h : SchedQueuesInv st T Cs Ω H s Q R) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hI : IdleInv st s) (w : WritesIn st s s' (BudNW st Scs Z s)) : IdleInv st s' := by
  have hT := h.tcbs
  have hN := h.nodes _ h.cur
  have hidT := h.idleT
  have c40 : layout.node.CONSUMED.val = 40 := by simp [layout.node.CONSUMED]
  have hn : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 40 → o.val ≠ 56 →
      ¬ BudNW st Scs Z s (L.nodeAt s (L.cpu s) o) := fun o ho h8 h40 h56 hb => by
    rcases hb with (⟨c, hc, hin⟩ | e) | e
    · exact out_ne_node (h.omega _ (hX.1.scW c hc _ (nodeAt_aligned hN ho h8) hin)) h.cur hN ho rfl
    · exact nodeAt_ne_of_off hN ho (by rw [c40]; omega) (by rw [c40]; exact h40) e
    · exact nodeAt_ne_of_off hN ho (by rw [repr_val]; omega) (by rw [repr_val]; exact h56) e
  have hf : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → ¬ BudNW st Scs Z s (core.num.U64.wrapping_add (L.idleW s) K) :=
    fun K hK hK8 hb => by
    rcases hb with (⟨c, hc, hin⟩ | e) | e
    · exact out_ne_field (h.omega _ (hX.1.scW c hc _ (field_aligned (hT _ hidT) hK hK8) hin)) hidT (hT _ hidT) hK rfl
    · exact node_ne_field hN (by rw [c40]; omega) hidT (hT _ hidT) hK e.symm
    · exact node_ne_field hN (by rw [repr_val]; omega) hidT (hT _ hidT) hK e.symm
  refine hI.of_writesIn w
    (nodeAt_aligned hN (by rw [idle8]; omega) (by rw [idle8])) (hn _ (by rw [idle8]; omega) (by rw [idle8]) (by rw [idle8]; omega) (by rw [idle8]; omega))
    (nodeAt_aligned hN (by rw [curth0]; omega) (by rw [curth0])) (hn _ (by rw [curth0]; omega) (by rw [curth0]) (by rw [curth0]; omega) (by rw [curth0]; omega))
    (nodeAt_aligned hN (by rw [curSc24]; omega) (by rw [curSc24])) (hn _ (by rw [curSc24]; omega) (by rw [curSc24]) (by rw [curSc24]; omega) (by rw [curSc24]; omega))
    (by rw [stA_eq]; exact field_aligned (hT _ hidT) (by simp) (by simp)) (by rw [stA_eq]; exact hf _ (by simp) (by simp))
    (field_aligned (hT _ hidT) (K := 3592#u64) (by simp) (by simp)) (hf 3592#u64 (by simp) (by simp))
    (field_aligned (hT _ hidT) (K := 3464#u64) (by simp) (by simp)) (hf 3464#u64 (by simp) (by simp))

/-- **A write of a TCB word other than the `STATE`, `IN_QUEUES` and `SC` words keeps `IdleInv`** (the entry's `FAULT_IP` register write). -/
theorem IdleInv.wrField {s : S} {y v K : U64} (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hidT : L.idleW s ∈ T)
    (hy : y ∈ T) (hI : IdleInv st s) (hK : K.val < 4096) (hK8 : K.val % 8 = 0)
    (h1 : K.val ≠ 3328) (h2 : K.val ≠ 3592) (h3 : K.val ≠ 3464) :
    IdleInv st (L.wr s (core.num.U64.wrapping_add y K) v) := by
  have w := writesIn_wr (st := st) (s := s) (v := v) (field_aligned (hT y hy) hK hK8)
  have hiT := hT _ hidT
  refine hI.of_writesIn w
    (nodeAt_aligned hN (by rw [idle8]; omega) (by rw [idle8]))
    (fun e => node_ne_field hN (by rw [idle8]; omega) hy (hT y hy) hK e)
    (nodeAt_aligned hN (by rw [curth0]; omega) (by rw [curth0]))
    (fun e => node_ne_field hN (by rw [curth0]; omega) hy (hT y hy) hK e)
    (nodeAt_aligned hN (by rw [curSc24]; omega) (by rw [curSc24]))
    (fun e => node_ne_field hN (by rw [curSc24]; omega) hy (hT y hy) hK e)
    (by rw [stA_eq]; exact field_aligned hiT (by simp) (by simp))
    (fun e => tcb_word_ne hiT (hT y hy) (K1 := 3328#u64) (K2 := K) (by simp) hK
      (fun _ => by simpa using Ne.symm h1) (by rw [stA_eq] at e; exact e))
    (field_aligned hiT (K := 3592#u64) (by simp) (by simp))
    (fun e => tcb_word_ne hiT (hT y hy) (K1 := 3592#u64) (K2 := K) (by simp) hK
      (fun _ => by simpa using Ne.symm h2) e)
    (field_aligned hiT (K := 3464#u64) (by simp) (by simp))
    (fun e => tcb_word_ne hiT (hT y hy) (K1 := 3464#u64) (K2 := K) (by simp) hK
      (fun _ => by simpa using Ne.symm h3) e)

/-- **`IdleInv` satisfies `BudPrimG`.** -/
theorem BudPrimG.idleInv : BudPrimG st T Cs Ω H Sg Rp Scs Nt Z Ac (IdleInv st) where
  app s Q R h hS hc g :=
    sched.append.idleInv s (L.curW s) Q R h hS h.curT g (fun e => g.1.1 (by rw [e]; exact hc.run))
  post s Q R h hX hSg hc g := by
    have hcT : L.curW s ∈ T := h.curT
    obtain ⟨hSc, htc, hcore⟩ := hX.2.2.bound (L.curW s) hcT hc.bnd
    rw [← hc.csc] at hSc htc hcore
    have hco : OutsideObjs st T Cs s (scCoreA (L.cscW s)) := h.omega _ ((objs_omega hX.1 hSg.sub).2 _ hSc).2.1
    exact sched.postpone.idleInv s _ Q R h hSg (by rw [htc]; exact hcT) (by rw [htc]; exact hc.rel) hco hcore g
      (fun e => g.1.1 (by rw [e, htc]; exact hc.run))
  resched s Q R h hB hS g := sched.reschedule_required.idleInv s Q R h hB hS g
  node s1 s2 Q R h hX g w := IdleInv.ofBud h hX g w

/-- **`handle_yield` keeps a property `G` with `BudPrimG`** (`charge_budget.allGP` with `cto = false`, so no timeout fault; then the SC's `CONSUMED` word, a `BudNW` word). -/
theorem syscall.handle_yield.allGP {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A)
    (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hcA : L.cscW s ∈ Ac) (hna : L.actionW s ≠ L.curW s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    {G : S → Prop} (PG : BudPrimG st T Cs Ω H Sg Rp Scs Nt Z Ac G) (hG : G s) :
    syscall.handle_yield st ar s a ⦃ s' _ => G s' ⦄ := by
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hSg, hS⟩ := h
  unfold syscall.handle_yield
  step with sched.cur_sc.spec as ⟨csc, ecsc⟩
  have e1 : csc = L.cscW s := ecsc
  subst e1
  step with obj.Sc.consumed.spec as ⟨i⟩
  step with sched.consumed.spec as ⟨i1⟩
  step as ⟨total, _⟩
  step with sporadic.head.spec as ⟨hd, ehd⟩
  refine WP.spec_bind (sched.charge_budget.allGP hA s a hd.amount false Q R h0 hB hX hSg hS hcsc hna hcA
    PG hG (fun h => absurd h (by simp))) ?_
  rintro ⟨s1, a1⟩ ⟨⟨⟨Q1, R1, h1⟩, hB1, hX1, hSg1, hS1⟩, g1⟩
  step with obj.Sc.set_consumed.spec as ⟨s2, e2⟩
  subst e2
  have hcS : L.cscW s ∈ Scs := hX.2.2.cur
  obtain ⟨hP, hz⟩ := hX1.1.sc _ hcS
  obtain ⟨h8, h128, -⟩ := sc_lo hP hz
  have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
  have hcv : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
  have hal : Aligned (core.num.U64.wrapping_add (L.cscW s) layout.sc.CONSUMED) := by
    unfold Aligned; rw [hv, hcv]; omega
  have hin : InSC (L.cscW s) (Z (L.cscW s)) (core.num.U64.wrapping_add (L.cscW s) layout.sc.CONSUMED) :=
    ⟨by rw [hv]; omega, by rw [hv]; omega⟩
  exact PG.node _ _ Q1 R1 h1 hX1 g1 ((writesIn_wr hal).mono fun b hb => Or.inl (Or.inl ⟨_, hcS, hb ▸ hin⟩))

/-- **`handle_yield` keeps `IdleInv`.** -/
theorem syscall.handle_yield.idleInv {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A)
    (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hcA : L.cscW s ∈ Ac) (hna : L.actionW s ≠ L.curW s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s))) (hI : IdleInv st s) :
    syscall.handle_yield st ar s a ⦃ s' _ => IdleInv st s' ⦄ :=
  syscall.handle_yield.allGP hA s a h hcA hna hcsc BudPrimG.idleInv hI

end
end Fl4ProofsA64.P1
