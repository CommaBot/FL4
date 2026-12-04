/-
P3 (AArch64): ready dequeue on the current core, used by SC unbind.
`sched.dequeue.coreA` uses A64 P1's ready-list and write-footprint proofs.
`dequeue_refines_localA` ports x86 P3's `dequeue_refines`; its frame is `MFrA`.
The affinity equality selects the current-core view. No named premises.
-/
import Fl4ProofsA64.P3.ScDeqCoreA
import Fl4ProofsA64.P3.ScSwitchA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem deqQA_updateA {T Cs : Set U64} {s : S} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (H : SchedCoreA st T Cs s Q R) {t : U64} (ht : t ∈ T) :
    let c := L.mem s (affA t)
    let p := L.mem s (prioA t)
    deqQA (st := st) s t Q = Function.update Q c (Function.update (Q c) p ((Q c p).erase t)) := by
  let c := L.mem s (affA t)
  let p := L.mem s (prioA t)
  change deqQA (st := st) s t Q = Function.update Q c (Function.update (Q c) p ((Q c p).erase t))
  unfold deqQA
  split
  · rfl
  · rename_i hb
    have he := List.erase_of_not_mem (H.notQ ht (not_not.1 hb) (H.aff t ht) (H.prio t ht))
    rw [he, Function.update_eq_self, Function.update_eq_self]

theorem deqQA_notMemA {T Cs : Set U64} {s : S} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (H : SchedCoreA st T Cs s Q R) {t c p : U64} (ht : t ∈ T) (hc : c ∈ Cs) (hp : p.val < 256) :
    t ∉ deqQA (st := st) s t Q c p := by
  rw [deqQA_updateA H ht]
  by_cases e : c = L.mem s (affA t)
  · subst c
    rw [Function.update_self]
    by_cases ep : p = L.mem s (prioA t)
    · subst p
      rw [Function.update_self]
      exact fun h => (((H.ready _ hc).1.rel _ hp).nodup.mem_erase_iff.1 h).1 rfl
    · rw [Function.update_of_ne ep]
      exact fun hm => ep (H.inQ _ hc _ hp t hm).2.symm
  · rw [Function.update_of_ne e]
    exact fun hm => e (H.inQ _ hc _ hp t hm).1.symm

theorem SchedSRN.ready_after_dequeueA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ σ' : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) {t : U64} (ht : t ∈ Z.T)
    (H' : SchedSRN st { Z with Q := deqQA (st := st) s t Z.Q } m κ s' σ') :
    ∀ d p, specPtr t ∉ σ'.readyQueues d p := by
  intro d p
  by_cases hd : d = 0
  · subst d
    let p' : U64 := UScalar.mk (BitVec.ofNat 64 p.toNat)
    have hp' : p'.val = p.toNat := by
      change p.toNat % 2^64 = p.toNat
      exact Nat.mod_eq_of_lt (by have := p.isLt; omega)
    have e : BitVec.ofNat 8 p'.val = p := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, hp']
      exact Nat.mod_eq_of_lt p.isLt
    have hq := H'.rest.rq p' (by rw [hp']; exact p.isLt)
    have hcpu : L.cpu s' = L.cpu s := UScalar.eq_of_val_eq (H'.sch.core.symm.trans H.sch.core)
    rw [← e, hq, mem_map_specPtrSc, hcpu]
    exact deqQA_notMemA H.core ht H.sch.cpuCs (by rw [hp']; exact p.isLt)
  · rw [H'.rest.rqDom _ _ hd]
    exact List.not_mem_nil

theorem SchedSRA.ready_after_dequeueA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ σ' : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {t : U64} (ht : t ∈ Z.T)
    (H' : SchedSRA st { Z with Q := deqQA (st := st) s t Z.Q } m κ s' σ') :
    ∀ d p, specPtr t ∉ σ'.readyQueues d p :=
  H.toSchedSRN.ready_after_dequeueA ht H'.toSchedSRN

set_option maxHeartbeats 500000 in
/-- Dequeue refines the removal of the TCB from its spec ready queue (x86 `dequeue_refines`). -/
theorem dequeue_refines_nodeA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) {t : U64} (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) :
    sched.dequeue st s t ⦃ s' => ∃ σ', Fl4SpecA64.tcbSchedAction (Z := Unit) Fl4SpecA64.tcbSchedDequeue (specPtr t) σ =
      ({((), σ')}, False) ∧ σ'.kheap = σ.kheap ∧ σ'.releaseQueue = σ.releaseQueue ∧ SFixA σ σ' ∧ σ'.schedulerAction = σ.schedulerAction ∧
      (∀ u ∈ Z.T, L.mem s' (scA u) = L.mem s (scA u)) ∧
      SchedSRN st { Z with Q := deqQA (st := st) s t Z.Q } m κ s' σ' ∧ MFrA (st := st) Z m s s' σ σ' ⦄ := by
  let c := L.mem s (affA t)
  let p := L.mem s (prioA t)
  have hc : c ∈ Z.Cs := H.core.aff t ht
  have hp : p.val < 256 := H.core.prio t ht
  have hW : ∀ w ∈ Z.Q c p, w ∈ Z.T := fun _ hw => H.core.memT hc hp hw
  obtain ⟨x, hk, hd, -, hpr⟩ := H.rest.prio t ht
  have hpe := ofNat_prio_eqA hpr
  have hq := H.rest.rq p hp
  rw [hpe, ← hon] at hq
  refine WP.spec_mono (sched.dequeue.coreA H.core H.sch.cpuCs ht) ?_
  rintro s' ⟨hcore, hwN⟩
  have hw := hwN.mono fun _ h => h.toQFoot
  have hdeq := tcbSchedDequeue_mapA ((H.core.ready c hc).1.rel p hp).nodup t
  let σ' := setRqA σ x.tcbPriority (Fl4SpecA64.tcbSchedDequeue (specPtr t) (σ.readyQueues 0 x.tcbPriority))
  have hS : SchedSRN st { Z with Q := deqQA (st := st) s t Z.Q } m κ s' σ' := by
    refine H.qfoot (σ' := σ') hW hc ht hw rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl hcore ?_ ?_ rfl ?_
    · intro p' hp'
      change (if (0 : Fl4SpecA64.Domain) = 0 ∧ BitVec.ofNat 8 p'.val = x.tcbPriority then _ else _) = _
      rw [deqQA_updateA H.core ht, ← hon, Function.update_self]
      by_cases e : p' = p
      · subst p'
        rw [if_pos ⟨rfl, hpe⟩, hq, hdeq, Function.update_self]
      · rw [if_neg (fun h => e (ofNat_prio_injA hp' hp (h.2.trans hpe.symm))), Function.update_of_ne e, hon]
        exact H.rest.rq p' hp'
    · intro d p' hd'
      change (if d = 0 ∧ p' = x.tcbPriority then _ else _) = _
      rw [if_neg (fun h => hd' h.1)]
      exact H.rest.rqDom d p' hd'
    · refine ⟨fun d p' u hu => ?_, H.run.2⟩
      change u ∈ (if d = 0 ∧ p' = x.tcbPriority then _ else _) at hu
      split_ifs at hu with e
      · obtain ⟨rfl, rfl⟩ := e
        exact H.run.1 _ _ _ (List.mem_filter.1 hu).1
      · exact H.run.1 _ _ _ hu
  exact ⟨σ', tcbSchedAction_eqA hk hd _, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
    fun u hu => sc_qfoot H.core.tcbs hW (H.core.nodes c hc) (H.core.nodes _ H.sch.cpuCs) ht hw hu,
    hS, MFrA.of_sw rfl (hwN.mono fun _ hb => H.qfoot_swr hW hc ht hb)⟩

theorem dequeue_refines_localA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {t : U64} (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) :
    sched.dequeue st s t ⦃ s' => ∃ σ', Fl4SpecA64.tcbSchedAction (Z := Unit) Fl4SpecA64.tcbSchedDequeue (specPtr t) σ =
      ({((), σ')}, False) ∧ σ'.kheap = σ.kheap ∧ σ'.releaseQueue = σ.releaseQueue ∧
      (∀ u ∈ Z.T, L.mem s' (scA u) = L.mem s (scA u)) ∧
      SchedSRA st { Z with Q := deqQA (st := st) s t Z.Q } m κ s' σ' ∧ MFrA (st := st) Z m s s' σ σ' ⦄ := by
  refine WP.spec_mono (dequeue_refines_nodeA H.toSchedSRN ht hon) ?_
  rintro s' ⟨σ', e, hk, hr, hf, -, hsc, H', F⟩
  exact ⟨σ', e, hk, hr, hsc, ⟨H', RdA.of_eq H.rd hk hf.curTime hr⟩, F⟩

end

end Fl4ProofsA64.P3.Sched
