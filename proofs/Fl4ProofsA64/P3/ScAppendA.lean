import Fl4ProofsA64.P3.ScEnqA
import Fl4ProofsA64.P3.ScSWrA

/-! AArch64 local ready-queue append, used at the end of a timeslice and in schedule. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The queue ghosts after appending to a TCB's affinity and priority queue. -/
def appendQA (s : S) (t : U64) (Q : U64 → U64 → List U64) : U64 → U64 → List U64 :=
  let c := L.mem s (affA t)
  let p := L.mem s (prioA t)
  if (L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64 then Q
  else Function.update Q c (Function.update (Q c) p (Q c p ++ [t]))

private theorem append_coreA {T Cs : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    {s : S} (H : SchedCoreA st T Cs s Q R) (hcpu : L.cpu s ∈ Cs) {t : U64} (ht : t ∈ T)
    (hr : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64 → (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) :
    sched.append st s t ⦃ s' => SchedCoreA st T Cs s' (appendQA (st := st) s t Q) R ∧
      WritesIn st s s' (L.QFootS s (t :: Q (L.mem s (affA t)) (L.mem s (prioA t))) (L.mem s (affA t)) (136 ≤ ·) t) ⦄ := by
  have hc := H.aff t ht
  have hp := H.prio t ht
  have hN := H.nodes _ hc
  have hN' := H.nodes _ hcpu
  have hReady := H.ready _ hc
  have a := sched.append.ready s t _ H.tcbs ht hp hN hN' hReady (fun h0 p hp => H.notQ ht h0 hc hp)
  have f := sched.append.footS s t _ H.tcbs ht hp hN hN' (hReady.1.rel _ hp) (fun h0 => H.notQ ht h0 hc hp)
  refine WP.spec_mono (WP.spec_and a f) ?_
  rintro s' ⟨hR, wS, hFlag⟩
  have w := wS.mono fun _ h => h.toQFoot
  refine ⟨?_, wS⟩
  unfold appendQA
  dsimp only
  by_cases hq : (L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64
  · rw [if_pos hq] at hR hFlag ⊢
    have htq := (H.queued t ht).1 hq
    have step := core_ready_step (W := t :: Q _ _) (xs' := Q (L.mem s (affA t)) (L.mem s (prioA t))) (tIn := True)
      H hcpu ht rfl rfl (fun _ hw => List.mem_cons.1 hw)
      (fun _ c' hc' hm => H.QR hc hp htq hc' hm) w (by rw [Function.update_eq_self]; exact hR)
      (fun y => by by_cases e : y = t <;> simp [e, htq]) (by rw [hFlag]; simpa using hq) (by rw [hFlag])
      (fun _ => H.QR hc hp htq hc)
    simpa [Function.update_eq_self] using step
  · have hq0 := not_not.1 hq
    rw [if_neg hq] at hR hFlag ⊢
    exact core_ready_step (W := t :: Q _ _) (tIn := True) H hcpu ht rfl rfl (fun _ hw => List.mem_cons.1 hw)
      (fun _ c' hc' => H.notR ht (hr hq0) hc') w hR
      (fun y => by by_cases e : y = t <;> simp [e])
      (by rw [hFlag, or_qq_qq]; simpa using qq_ne) (by rw [hFlag, or_qq_qr])
      (fun _ => H.notR ht (hr hq0) hc)

/-- Append a runnable TCB to the local ready queue, leaving the other
scheduler state and all kernel objects in place. -/
theorem append_refines_localA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (hr : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64 → (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)
    (hRun : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → runnable x.tcbState = true) :
    sched.append st s t ⦃ s' => ∃ τ,
      tcbSchedAction (Z := Unit) tcbSchedAppend (specPtr t) σ = ({((), τ)}, False) ∧
      τ.kheap = σ.kheap ∧ τ.releaseQueue = σ.releaseQueue ∧ τ.schedulerAction = σ.schedulerAction ∧
      SFixA σ τ ∧ SchedSRA st { Z with Q := appendQA (st := st) s t Z.Q } m κ s' τ ∧
      WritesIn st s s' (SWrA (st := st) Z s) ⦄ := by
  have hc := H.core.aff t ht
  have hp := H.core.prio t ht
  obtain ⟨x, hk, hd, -, hpr⟩ := H.rest.prio t ht
  have hW : ∀ u ∈ t :: Z.Q (L.mem s (affA t)) (L.mem s (prioA t)), u ∈ Z.T := by
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ht
    · exact H.core.memT hc hp hu
  refine WP.spec_mono (append_coreA H.core H.sch.cpuCs ht hr) ?_
  rintro s' ⟨hCore, wS⟩
  have w := wS.mono fun _ h => h.toQFoot
  have hSpec := tcbSchedAction_eqA hk hd tcbSchedAppend
  let τ := setRqA σ x.tcbPriority (tcbSchedAppend (specPtr t) (σ.readyQueues 0 x.tcbPriority))
  have fix : SFixA σ τ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨τ, hSpec, rfl, rfl, rfl, fix, ?_, (wS.qfootN_of hon).mono fun _ b => H.toSchedSRN.qfoot_swr hW hc ht b⟩
  have hdq := ofNat_prio_eqA hpr
  have Q := H.rest.rq _ hp
  rw [hdq] at Q
  by_cases hq : (L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64
  · have htq := (H.core.queued t ht).1 hq
    have same : tcbSchedAppend (specPtr t) (σ.readyQueues 0 x.tcbPriority) =
        σ.readyQueues 0 x.tcbPriority := by
      unfold tcbSchedAppend
      rw [if_neg (by rw [not_not, Q, ← hon, mem_map_specPtrSc]; exact htq)]
    have e : τ = σ := by unfold τ; rw [same, setRqA_self]
    have q : appendQA (st := st) s t Z.Q = Z.Q := by unfold appendQA; rw [if_pos hq]
    rw [q] at hCore
    rw [e, q]
    exact H.qfoot hW hc ht w rfl (SFixA.refl σ) rfl hCore H.rest.rq H.rest.rqDom rfl H.run
  · have htq := H.core.notQ ht (not_not.1 hq) hc hp
    have e : tcbSchedAppend (specPtr t) (σ.readyQueues 0 x.tcbPriority) =
        σ.readyQueues 0 x.tcbPriority ++ [specPtr t] := by
      unfold tcbSchedAppend
      rw [if_pos (by rw [Q, ← hon, mem_map_specPtrSc]; exact htq)]
    have q : appendQA (st := st) s t Z.Q = Function.update Z.Q (L.mem s (affA t))
        (Function.update (Z.Q (L.mem s (affA t))) (L.mem s (prioA t))
          (Z.Q (L.mem s (affA t)) (L.mem s (prioA t)) ++ [t])) := by
      unfold appendQA
      rw [if_neg hq]
    rw [q] at hCore ⊢
    refine H.qfoot hW hc ht w rfl fix rfl hCore (fun p hp' => ?_) (fun d p hn => ?_) rfl
      ⟨fun d p u hu => ?_, H.run.2⟩
    · show (if (0 : Domain) = 0 ∧ BitVec.ofNat 8 p.val = x.tcbPriority then _ else _) = _
      rw [hon, Function.update_self]
      by_cases pe : p = L.mem s (prioA t)
      · subst pe
        rw [if_pos ⟨rfl, hdq⟩, Function.update_self, e, Q, List.map_append, List.map_cons, List.map_nil]
      · rw [if_neg (fun h => pe (ofNat_prio_injA hp' hp (h.2.trans hdq.symm))), Function.update_of_ne pe]
        exact H.rest.rq p hp'
    · show (if d = 0 ∧ p = x.tcbPriority then _ else _) = _
      rw [if_neg (fun h => hn h.1)]
      exact H.rest.rqDom d p hn
    · change u ∈ (if d = 0 ∧ p = x.tcbPriority then _ else _) at hu
      split_ifs at hu
      · rw [e] at hu
        rcases List.mem_append.1 hu with h | h
        · exact H.run.1 0 x.tcbPriority u h
        · obtain rfl := List.mem_singleton.1 h
          exact ⟨x, hk, hRun x hk⟩
      · exact H.run.1 d p u hu

end

end Fl4ProofsA64.P3.Sched
