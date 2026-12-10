import Fl4ProofsA64.P1.S1aActIdleBud
import Fl4ProofsA64.P1.QueueRelease

/-!
P1 (aarch64, Wave 33 slot 2): **`IdleInv ∧ TmZ ∧ NoVm` through the budget checks** (`BudPrimG` for `G := IdleInv ∧ TmN`), `TmZ` being "the current node's `TIMER_MIN` word is 0
(the timer tree is empty)" and `NoVm` "no thread is in `TS_RUNNING_VM`" (so `vcpu::check` of `finish` does nothing): with it, `timer::fire` of the `awaken` of `schedule` does nothing (`timer_fire_none`), so the `awaken` step of `Yield`'s `finish` keeps `IdleInv` without
the idle thread being in no timer tree.

* **`TmZ.ofFr`**, **`TmZ.ofWrites`**: `TmZ` is kept by a `Fr` step (`Fr.tnd`) and by a footprint off the node's `TIMER_MIN` word.
* **`sched.append.tmz`**, **`sched.postpone.tmz`**: the queue operations keep `TmZ` (their footprints are `QFoot`, off the timer-tree node words; `set_reprogram_on` writes `REPROGRAM`).
* **`BudPrimG.idleTmz`**: `IdleInv ∧ TmZ` satisfies `BudPrimG` (`reschedule_required.sch`'s `Fr`; the `BudNW` words are off `TIMER_MIN`).

Named premises: none. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat} {Q : U64 → U64 → List U64} {R : U64 → List U64}

variable (st) in
/-- **The current node's timer tree is empty**: its `TIMER_MIN` word is 0. -/
def TmZ (s : S) : Prop := L.mem s (L.nodeA s layout.node.TIMER_MIN) = 0#u64

variable (st T) in
/-- **No thread is in `TS_RUNNING_VM`.** -/
def NoVm (s : S) : Prop := ∀ t ∈ T, L.mem s (stA t) ≠ sched.TS_RUNNING_VM

variable (st T) in
/-- **`TmZ` and `NoVm`.** -/
def TmN (s : S) : Prop := TmZ st s ∧ NoVm st T s

theorem tmin112 : layout.node.TIMER_MIN.val = 112 := by simp [layout.node.TIMER_MIN]

/-- **A `Fr` step keeps `TmZ`.** -/
theorem TmZ.ofFr {s s' : S} (hN : NodePlaced st T s (L.cpu s)) (f : Fr st T Sg s s') (h : TmZ st s) : TmZ st s' := by
  have e := f.tnd _ hN layout.node.TIMER_MIN (Or.inr (Or.inr tmin112))
  unfold TmZ LawfulStore.nodeA at h ⊢
  rw [f.cpu, nodeAt_of_ksb f.ksb, e]
  exact h

/-- **A footprint off the node's `TIMER_MIN` word keeps `TmZ`.** -/
theorem TmZ.ofWrites {s s' : S} {A : U64 → Prop} (hN : NodePlaced st T s (L.cpu s)) (w : WritesIn st s s' A)
    (hn : ¬ A (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)) (h : TmZ st s) : TmZ st s' := by
  have e := node_keep_of_writesIn w layout.node.TIMER_MIN (nodeAt_aligned hN (by rw [tmin112]; omega) (by rw [tmin112])) hn
  unfold TmZ at h ⊢
  rw [e]
  exact h

theorem NoVm.ofFr {s s' : S} (f : Fr st T Sg s s') (h : NoVm st T s) : NoVm st T s' :=
  fun t ht => by rw [f.st t ht]; exact h t ht

theorem NoVm.ofWrites {s s' : S} {A : U64 → Prop} (hT : TcbPlaced T) (w : WritesIn st s s' A)
    (hn : ∀ t ∈ T, ¬ A (stA t)) (h : NoVm st T s) : NoVm st T s' :=
  fun t ht => by
    rw [w.mem_eq (by rw [stA_eq]; exact field_aligned (hT t ht) (by simp) (by simp)) (hn t ht)]
    exact h t ht

theorem TmN.ofFr {s s' : S} (hN : NodePlaced st T s (L.cpu s)) (f : Fr st T Sg s s') (h : TmN st T s) : TmN st T s' :=
  ⟨TmZ.ofFr hN f h.1, NoVm.ofFr f h.2⟩

theorem TmN.ofWrites {s s' : S} {A : U64 → Prop} (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (w : WritesIn st s s' A)
    (hn : ¬ A (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)) (hs : ∀ t ∈ T, ¬ A (stA t)) (h : TmN st T s) : TmN st T s' :=
  ⟨TmZ.ofWrites hN w hn h.1, NoVm.ofWrites hT w hs h.2⟩

/-- **`append` keeps `TmN`.** -/
theorem sched.append.tmz (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hS : SgOK st Ω Sg s) (ht : t ∈ T) (hz : TmN st T s) :
    sched.append st s t ⦃ s' => TmN st T s' ⦄ := by
  have hc := h.aff t ht
  have hp := h.prio t ht
  refine WP.spec_mono (sched.append.foot s t _ h.tcbs ht hp (h.nodes _ hc) (h.nodes _ h.cur)
    ((h.ready _ hc).1.rel _ hp) (fun h0 => h.notQ ht h0 hc hp)) ?_
  rintro s' ⟨hw, hinq⟩
  have hW : ∀ w ∈ t :: Q (L.mem s (affA t)) (L.mem s (prioA t)), w ∈ T := by
    intro w hw; rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact h.memT hc hp hw
  obtain ⟨f, -⟩ := qfoot_keep h hS hW hc ht p128 hw
  exact TmN.ofFr (h.nodes _ h.cur) f hz

/-- **`postpone` keeps `TmN`.** -/
theorem sched.postpone.tmz (s : S) (sc : obj.Sc) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hS : SgOK st Ω Sg s) (ht : L.mem s (scTcbA sc) ∈ T)
    (hr0 : (L.mem s (inqA (L.mem s (scTcbA sc))) &&& sched.Q_RELEASE) = 0#u64)
    (hcore : OutsideObjs st T Cs s (scCoreA sc)) (hcs : L.mem s (scCoreA sc) ∈ Cs) (hz : TmN st T s) :
    sched.postpone st s sc ⦃ s' => TmN st T s' ⦄ := by
  unfold sched.postpone
  step with obj.Sc.tcb.spec as ⟨t, t_post⟩
  subst t_post
  set t := L.mem s (scTcbA sc) with ht_def
  have hT := h.tcbs
  have hc := h.aff t ht
  have hp := h.prio t ht
  have hN := h.nodes _ hc
  have hN' := h.nodes _ h.cur
  refine WP.spec_bind (WP.spec_and (sched.dequeue.inv s t Q R h ht)
    (sched.dequeue.foot s t _ hT ht hp hN hN' ((h.ready _ hc).1.rel _ hp) (h.queued t ht).1)) ?_
  rintro s1 ⟨h1, hw1, -⟩
  have hW1 : ∀ w ∈ Q (L.mem s (affA t)) (L.mem s (prioA t)), w ∈ T := fun w hw => h.memT hc hp hw
  obtain ⟨f1, -, -, -, -⟩ := qfoot_keep h hS hW1 hc ht p128 hw1
  have hS1 := hS.fr f1
  have z1 : TmN st T s1 := TmN.ofFr hN' f1 hz
  have hr1 : (L.mem s1 (inqA t) &&& sched.Q_RELEASE) = 0#u64 := by
    by_contra hcn
    exact h.notR ht hr0 (h1.aff t ht) ((h1.released t ht).1 hcn)
  have core1 : L.mem s1 (scCoreA sc) = L.mem s (scCoreA sc) :=
    hw1.mem_eq hcore.1 (qfoot_out hT hW1 hN hN' ht hc h.cur hcore)
  have hT1 := h1.tcbs
  have hc1 := h1.aff t ht
  have hN1 := h1.nodes _ hc1
  have hN1' := h1.nodes _ h1.cur
  refine WP.spec_bind (sched.release_enqueue.foot s1 t _ hT1 ht (h1.notR ht hr1 hc1) hN1 hN1'
    (h1.release _ hc1)) ?_
  rintro s2 ⟨hw2, -⟩
  have hW2 : ∀ w ∈ t :: R (L.mem s1 (affA t)), w ∈ T := by
    intro w hw; rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact h1.memTR hc1 hw
  obtain ⟨f2, -, -, -, -⟩ := qfoot_keep h1 hS1 hW2 hc1 ht prel hw2
  have z2 : TmN st T s2 := TmN.ofFr hN1' f2 z1
  have core2 : L.mem s2 (scCoreA sc) = L.mem s (scCoreA sc) :=
    (hw2.mem_eq hcore.1 (qfoot_out hT1 hW2 hN1 hN1' ht hc1 h1.cur (hcore.ksb hw1.1))).trans core1
  step with obj.Sc.cpu.spec as ⟨cpu, cpu_post⟩
  rw [core2] at cpu_post
  subst cpu_post
  step with sched.set_reprogram_on.spec as ⟨s3, s3_post⟩
  subst s3_post
  have hksb : L.ksb s2 = L.ksb s := hw2.1.trans hw1.1
  have hN2 : NodePlaced st T s2 (L.mem s (scCoreA sc)) := (h.nodes _ hcs).ksb hksb
  have hN2' : NodePlaced st T s2 (L.cpu s2) := by
    rw [hw2.2.1, hw1.2.1]; exact (h.nodes _ h.cur).ksb hksb
  try simp only [WP.spec_ok]
  exact TmN.ofWrites hT hN2' (writesIn_wr (nodeAt_aligned hN2 (by rw [repr_val]; omega) (by rw [repr_val])))
    (fun e => nodeAt_ne_gen hN2' hN2 (by rw [tmin112]; omega) (by rw [repr_val]; omega)
      (fun _ => by rw [tmin112, repr_val]; omega) e)
    (fun y hy e => node_ne_field hN2 (by rw [repr_val]; omega) hy (hT y hy) (K := 3328#u64) (by simp)
      (by rw [stA_eq] at e; exact e.symm)) z2

/-- **`IdleInv ∧ TmN` satisfies `BudPrimG`.** -/
theorem BudPrimG.idleTmz : BudPrimG st T Cs Ω H Sg Rp Scs Nt Z Ac (fun s => IdleInv st s ∧ TmN st T s) :=
  let PI : BudPrimG st T Cs Ω H Sg Rp Scs Nt Z Ac (IdleInv st) := BudPrimG.idleInv
  { app := fun s Q R h hS hc g => by
      refine WP.spec_mono (WP.spec_and (PI.app s Q R h hS hc g.1)
        (sched.append.tmz s (L.curW s) Q R h hS h.curT g.2)) ?_
      exact fun s' hh => hh
    post := fun s Q R h hX hSg hc g => by
      have hcT : L.curW s ∈ T := h.curT
      obtain ⟨hSc, htc, hcore⟩ := hX.2.2.bound (L.curW s) hcT hc.bnd
      rw [← hc.csc] at hSc htc hcore
      have hco : OutsideObjs st T Cs s (scCoreA (L.cscW s)) := h.omega _ ((objs_omega hX.1 hSg.sub).2 _ hSc).2.1
      refine WP.spec_mono (WP.spec_and (PI.post s Q R h hX hSg hc g.1)
        (sched.postpone.tmz s _ Q R h hSg (by rw [htc]; exact hcT) (by rw [htc]; exact hc.rel) hco hcore g.2)) ?_
      exact fun s' hh => hh
    resched := fun s Q R h hB hS g => by
      refine WP.spec_mono (WP.spec_and (PI.resched s Q R h hB hS g.1)
        (sched.reschedule_required.sch s Q R h hB hS)) ?_
      rintro s' ⟨hi, ⟨⟨-, -, f⟩, -⟩⟩
      exact ⟨hi, TmN.ofFr (h.nodes _ h.cur) f g.2⟩
    node := fun s1 s2 Q R h hX g w => by
      have hN := h.nodes _ h.cur
      have hT := h.tcbs
      refine ⟨IdleInv.ofBud h hX g.1 w, TmN.ofWrites hT hN w ?_ ?_ g.2⟩
      · rintro ((⟨c, hc, hin⟩ | e) | e)
        · exact out_ne_node (h.omega _ (hX.1.scW c hc _ (nodeAt_aligned hN (by rw [tmin112]; omega) (by rw [tmin112])) hin))
            h.cur hN (by rw [tmin112]; omega) rfl
        · exact nodeAt_ne_of_off hN (by rw [tmin112]; omega) (o2 := layout.node.CONSUMED) (by simp [layout.node.CONSUMED])
            (by simp [layout.node.CONSUMED, tmin112]) e
        · exact nodeAt_ne_of_off hN (by rw [tmin112]; omega) (by rw [repr_val]; omega) (by rw [repr_val, tmin112]; omega) e
      · intro y hy
        rintro ((⟨c, hc, hin⟩ | e) | e)
        · exact out_ne_field (h.omega _ (hX.1.scW c hc _ (by rw [stA_eq]; exact field_aligned (hT y hy) (by simp) (by simp)) hin))
            hy (hT y hy) (K := 3328#u64) (by simp) (by rw [stA_eq])
        · exact node_ne_field hN (o := layout.node.CONSUMED) (by simp [layout.node.CONSUMED]) hy (hT y hy) (K := 3328#u64) (by simp)
            (by rw [stA_eq] at e; exact e.symm)
        · exact node_ne_field hN (o := layout.node.REPROGRAM) (by rw [repr_val]; omega) hy (hT y hy) (K := 3328#u64) (by simp)
            (by rw [stA_eq] at e; exact e.symm) }

end
end Fl4ProofsA64.P1
