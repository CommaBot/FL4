/-
P3 (AArch64): ready dequeue on the current core, used by SC unbind.
`sched.dequeue.coreA` uses A64 P1's ready-list and write-footprint proofs.
`dequeue_refines_localA` ports x86 P3's `dequeue_refines`; its frame is `MFrA`.
The affinity equality selects the current-core view. No named premises.
-/
import Fl4ProofsA64.P3.ScSWrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The ghost ready lists after removing `t` from its priority on its core. -/
def deqQA (s : S) (t : U64) (Q : U64 → U64 → List U64) : U64 → U64 → List U64 :=
  if (L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64 then
    Function.update Q (L.mem s (affA t)) (Function.update (Q (L.mem s (affA t))) (L.mem s (prioA t))
      ((Q (L.mem s (affA t)) (L.mem s (prioA t))).erase t))
  else Q

theorem deq_ready_coreA {T Cs : Set U64} {s s' : S} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (H : SchedCoreA st T Cs s Q R) (hcur : L.cpu s ∈ Cs) {t : U64} (ht : t ∈ T)
    {c p : U64} (hc : L.mem s (affA t) = c) (hp : L.mem s (prioA t) = p)
    (hr : ReadyQueues st T s' c (Function.update (Q c) p ((Q c p).erase t)))
    (hw : WritesIn st s s' (L.QFoot s (Q c p) c (136 ≤ ·) t))
    (hinq : L.mem s' (inqA t) = L.mem s (inqA t) &&& ~~~sched.Q_QUEUED) :
    SchedCoreA st T Cs s' (Function.update Q c (Function.update (Q c) p ((Q c p).erase t))) R := by
  have hc' : c ∈ Cs := hc ▸ H.aff t ht
  have hp' : p.val < 256 := hp ▸ H.prio t ht
  have hnd := ((H.ready c hc').1.rel p hp').nodup
  have hmem : ∀ y, y ∈ (Q c p).erase t ↔ (y = t ∧ False) ∨ (y ≠ t ∧ y ∈ Q c p) := by
    intro y
    rw [hnd.mem_erase_iff]
    simp [and_comm]
  have hqq : (L.mem s' (inqA t) &&& sched.Q_QUEUED) = 0#u64 := by rw [hinq, andn_qq_qq]
  have hqr : L.mem s' (inqA t) &&& sched.Q_RELEASE = L.mem s (inqA t) &&& sched.Q_RELEASE := by rw [hinq, andn_qq_qr]
  exact core_ready_step (tIn := False) H hcur ht hc hp (fun _ hy => Or.inr hy)
    (fun hm _ hc'' => H.QR hc' hp' hm hc'') hw hr hmem
    (iff_false_intro fun h => h hqq) hqr False.elim

theorem sched.dequeue.coreA {T Cs : Set U64} {s : S} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (H : SchedCoreA st T Cs s Q R) (hcur : L.cpu s ∈ Cs) {t : U64} (ht : t ∈ T) :
    sched.dequeue st s t ⦃ s' => SchedCoreA st T Cs s' (deqQA (st := st) s t Q) R ∧
      WritesIn st s s' (L.QFootN s (Q (L.mem s (affA t)) (L.mem s (prioA t))) (L.mem s (affA t)) (136 ≤ ·) t) ⦄ := by
  have hT := H.tcbs
  have hc := H.aff t ht
  have hp := H.prio t ht
  have hN := H.nodes _ hc
  have hN' := H.nodes _ hcur
  have hR := H.ready _ hc
  have hmem := (H.queued t ht).1
  have hd := sched.dequeue.ready s t _ hT ht hp hN hR hmem
  have hf := sched.dequeue.footN s t _ hT ht hp hN hN' (hR.1.rel _ hp) hmem
  refine WP.spec_mono (WP.spec_and hd hf) ?_
  rintro s' ⟨hready, hwN, hinq⟩
  have hw := hwN.mono fun _ h => h.toQFoot
  refine ⟨?_, hwN⟩
  unfold deqQA
  by_cases hb : (L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64
  · rw [if_pos hb] at hready hinq ⊢
    exact deq_ready_coreA H hcur ht rfl rfl hready hw hinq
  · let c := L.mem s (affA t)
    let p := L.mem s (prioA t)
    have h0 := not_not.1 hb
    have htq := H.notQ ht h0 hc hp
    rw [if_neg hb] at hready hinq ⊢
    have hcore := core_ready_step (c := c) (p := p) (W := Q c p) (xs' := Q c p) (tIn := False) H hcur ht rfl rfl
      (fun _ hw => Or.inr hw) (fun h => absurd h htq) hw
      (by rw [Function.update_eq_self]; exact hready)
      (fun y => by
        constructor
        · intro hy
          refine Or.inr ⟨?_, hy⟩
          intro e
          subst y
          exact htq hy
        · rintro (⟨_, h⟩ | ⟨_, h⟩)
          · exact h.elim
          · exact h)
      (by rw [hinq]; exact iff_false_intro hb) (by rw [hinq]) False.elim
    simpa only [Function.update_eq_self] using hcore

section Spec
open Fl4SpecA64

private theorem filter_erase_map {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) {xs : List α} (h : xs.Nodup) (t : α) :
    (xs.map f).filter (fun a => decide (f t ≠ a)) = (xs.erase t).map f := by
  rw [List.filter_map, List.Nodup.erase_eq_filter h]
  congr 1
  apply List.filter_congr
  intro a _
  rw [Bool.eq_iff_iff]
  change (decide (f t ≠ f a) = true) ↔ (a != t) = true
  rw [decide_eq_true_eq, bne_iff_ne]
  exact ⟨fun h e => h (congrArg f e.symm), fun h e => h (hf e).symm⟩

theorem tcbSchedDequeue_mapA {xs : List U64} (h : xs.Nodup) (t : U64) :
    tcbSchedDequeue (specPtr t) (xs.map specPtr) = (xs.erase t).map specPtr :=
  filter_erase_map specPtr (fun _ _ e => specPtr_inj e) h t

end Spec

end

end Fl4ProofsA64.P3.Sched
