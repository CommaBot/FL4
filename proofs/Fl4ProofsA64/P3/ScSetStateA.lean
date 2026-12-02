/-
P3 (AArch64): the runnable caller's Restart and Running transitions.
This ports the scheduler part of x86 ScDecodeSc.restart_rels and
ScDecodeSc.running_after. The TCB's STATE write is explicit in the frame.
-/
import Fl4ProofsA64.P3.ScUnbAllA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section
open Fl4SpecA64

private theorem stateOffA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) :
    (∀ b, (L.ksb s).val ≤ b.val → b.val < (L.ksb s).val + ksSizeA → b ≠ stA t) ∧
      ¬ SReadA st Z m s σ (stA t) := by
  have htA := H.core.tcbs t ht
  have hfit := htA.fits
  have hst : (stA t).val = t.val + 3328 := by
    rw [stA_eq, wa_valm]
    have hk : (3328#u64 : U64).val = 3328 := by simp
    omega
  have hk := H.tcb_ks ht
  have hks : ∀ b : U64, (L.ksb s).val ≤ b.val → b.val < (L.ksb s).val + ksSizeA → b ≠ stA t := by
    intro b hb hb' e
    rw [e, hst] at hb hb'
    omega
  have glob : ∀ k : U64, k.val < 223488 → core.num.U64.wrapping_add (L.ksb s) k ≠ stA t := by
    intro k ho
    have hfit := H.ksFit
    unfold ksSizeA at hfit
    have hv : (core.num.U64.wrapping_add (L.ksb s) k).val = (L.ksb s).val + k.val := by
      rw [wa_valm]
      omega
    exact hks _ (by rw [hv]; omega) (by unfold ksSizeA; rw [hv]; omega)
  refine ⟨hks, ?_⟩
  intro hr
  rcases hr with ⟨c, hc, o, ho, e⟩ | e | e | ⟨u, hu, k, hK, e⟩ | hf
  · obtain ⟨n, -, hn, hcs⟩ := H.csN
    have hc' := (hcs _).1 hc
    have hv := nodeAt_valSc H.ksFit (show c.val < 128 by omega) ho
    exact hks _ (by rw [hv]; omega) (by unfold ksSizeA; rw [hv]; omega) e.symm
  · exact glob _ (by simp) e.symm
  · exact glob _ (by simp) e.symm
  · rw [stA_eq] at e
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact field_ne htA (H.core.tcbs u hu) (by simp) (by simp) (fun _ => by simp) e
  · have hn := H.scp.th_out hf ((H.thT t).2 ht)
    simp only [ObjKindA.size] at hn
    omega

private theorem setStateStepA {σ : State Unit} {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) {ts : ThreadState}
    (hr : runnable x.tcbState = true) (hn : runnable ts = true) :
    SStepA σ (updKSc σ p (.tcb { x with tcbState := ts })) ∧
      NoBlockESc σ (updKSc σ p (.tcb { x with tcbState := ts })) := by
  let σ' := updKSc σ p (.tcb { x with tcbState := ts })
  have hh : σ'.kheap p = some (.tcb { x with tcbState := ts }) := by simp [σ', updKSc]
  have far : ∀ q, q ≠ p → σ'.kheap q = σ.kheap q := fun q hq => by simp [σ', updKSc, hq]
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
    fun q y n hq => far q (fun e => by rw [e, hk] at hq; cases hq),
    fun q y hq => ?_, fun q y n hq => (far q (fun e => by rw [e, hh] at hq; cases hq)).symm,
    fun q y hq => ?_, fun q y hq => ?_⟩, ?_⟩
  · by_cases e : q = p
    · subst q
      rw [hk] at hq
      cases hq
      exact ⟨_, hh, rfl, rfl, rfl⟩
    · exact ⟨y, (far _ e).trans hq, rfl, rfl, rfl⟩
  · by_cases e : q = p
    · exact ⟨x, e.symm ▸ hk⟩
    · exact ⟨y, (far _ e).symm.trans hq⟩
  · have hq' := far q (fun e => by rw [e, hh] at hq; cases hq)
    exact ⟨y, hq'.symm.trans hq, rfl⟩
  · intro q y z h1 h2
    by_cases e : q = p
    · subst q
      rw [hk] at h1
      rw [hh] at h2
      cases h1
      cases h2
      have hni : x.tcbState ≠ .idleThreadState := by
        intro e
        rw [e] at hr
        cases hr
      exact Or.inr (Or.inl ⟨hn, hni, Or.inl (Or.inl hr)⟩)
    · rw [far _ e, h1] at h2
      cases h2
      exact Or.inl ⟨rfl, id⟩

private theorem setThreadState_stsActA {σ : State Unit} {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) (ts : ThreadState) :
    setThreadState (Z := Unit) p ts σ =
      ({((), stsActA (updKSc σ p (.tcb { x with tcbState := ts })) p)}, False) := by
  unfold setThreadState
  rw [nd_bind_oneSc (threadSet_eqSc _ hk)]
  unfold setThreadStateAct
  repeat rw [nd_gets_bindSc]
  unfold stsActA Fl4Spec.NonDet.when
  split
  · rfl
  · rfl

private theorem stateWordStepA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    {t : U64} (ht : t ∈ Z.T) {p : ObjRef} (hp : ∀ u, specPtr u = p ↔ u = t)
    {x : Tcb} (hk : σ.kheap p = some (.tcb x)) (hr : runnable x.tcbState = true)
    {ts : ThreadState} (hn : runnable ts = true) {v : U64} (hv : v.val = tsCodeA ts) :
    let σ1 := updKSc σ p (.tcb { x with tcbState := ts })
    let s1 := L.wr s (stA t) v
    SchedSRA st Z m κ s1 σ1 ∧ StEqA Z.T (L.mem s1) σ1 ∧ WritesIn st s s1 (· = stA t) := by
  let σ1 := updKSc σ p (.tcb { x with tcbState := ts })
  have hal : Aligned (stA t) := by
    rw [stA_eq]
    exact field_aligned (H.core.tcbs t ht) (by simp) (by simp)
  obtain ⟨-, hread⟩ := stateOffA H.toSchedSRN ht
  let s1 := L.wr s (stA t) v
  have w1 : WritesIn st s s1 (· = stA t) := writesIn_wr hal
  have hs := setStateStepA hk hr hn
  have H1 : SchedSRA st Z m κ s1 σ1 :=
    H.stable w1 (fun _ e => e ▸ hread) hs.1 hs.2
  have ht1 : StEqA Z.T (L.mem s1) σ1 := by
    intro u hu y hy
    by_cases e : u = t
    · subst u
      change (updKSc σ p (.tcb { x with tcbState := ts })).kheap (specPtr t) = some (.tcb y) at hy
      rw [(hp t).2 rfl, updKSc_kheap, Function.update_self] at hy
      cases hy
      rw [L.mem_wr_same hal]
      exact hv
    · have hne : specPtr u ≠ p := fun eq => e ((hp u).1 eq)
      have hy0 : σ.kheap (specPtr u) = some (.tcb y) := by
        change (updKSc σ p (.tcb { x with tcbState := ts })).kheap (specPtr u) = some (.tcb y) at hy
        rwa [updKSc_kheap, Function.update_of_ne hne] at hy
      have hne' : stA u ≠ stA t := by
        rw [stA_eq, stA_eq]
        exact field_ne (H.core.tcbs u hu) (H.core.tcbs t ht) (by simp) (by simp) (fun e' => absurd e' e)
      have ha : Aligned (stA u) := by
        rw [stA_eq]
        exact field_aligned (H.core.tcbs u hu) (by simp) (by simp)
      rw [w1.mem_eq ha hne']
      exact hst u hu y hy0
  exact ⟨H1, ht1, w1⟩

private theorem stsAct_kheapA (σ : State Unit) (p : ObjRef) :
    (stsActA σ p).kheap = σ.kheap := by
  unfold stsActA
  split <;> rfl

private theorem sc_schedule_stateA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) (t : U64) :
    sched.schedule_tcb st s t ⦃ s' => ∃ σ', σ' = stsActA σ (specPtr t) ∧
      SchedSRA st Z m κ s' σ' ∧ StEqA Z.T (L.mem s') σ' ∧
      σ'.kheap = σ.kheap ∧ WritesIn st s s' (SWrA (st := st) Z s) ⦄ := by
  have hb : SWrA (st := st) Z s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) := by
    obtain ⟨n, -, hn, hc⟩ := H.csN
    have hcpu := (hc _).1 H.sch.cpuCs
    unfold SWrA ksSizeA
    left
    rw [nodeAt_valSc H.ksFit (by omega) (by simp [layout.node.SCHED_ACTION])]
    simp [layout.node.SCHED_ACTION]
    omega
  refine WP.spec_mono (schedule_tcb_refinesA H t hst) ?_
  rintro s' ⟨w, H'⟩
  have hk := stsAct_kheapA σ (specPtr t)
  refine ⟨_, rfl, H', ?_, hk, w.mono fun b e => e.symm ▸ hb⟩
  intro u hu y hy
  rw [hk] at hy
  have al : Aligned (stA u) := by
    rw [stA_eq]
    exact field_aligned (H.core.tcbs u hu) (by simp) (by simp)
  have hread := (stateOffA H.toSchedSRN hu).2
  have hne : stA u ≠ L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by
    intro e
    exact hread (Or.inl ⟨_, H.sch.cpuCs, _, by simp [layout.node.SCHED_ACTION], e⟩)
  rw [w.mem_eq al hne]
  exact hst u hu y hy

/-- Write a runnable state to a runnable TCB and apply the exact scheduler
action update. The concrete STATE word is outside MWrA. -/
theorem sc_set_runnable_stateA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) {t : U64} (ht : t ∈ Z.T)
    {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) (hr : runnable x.tcbState = true)
    {ts : ThreadState} (hn : runnable ts = true) {v : U64} (hv : v.val = tsCodeA ts) :
    sched.set_thread_state st s t v ⦃ s' => ∃ σ',
      setThreadState (Z := Unit) (specPtr t) ts σ = ({((), σ')}, False) ∧
      SchedSRA st Z m κ s' σ' ∧ StEqA Z.T (L.mem s') σ' ∧
      σ'.kheap = (updKSc σ (specPtr t) (.tcb { x with tcbState := ts })).kheap ∧
      WritesIn st s s' (fun b => SWrA (st := st) Z s b ∨ b = stA t) ⦄ := by
  let p := specPtr t
  let σ1 := updKSc σ p (.tcb { x with tcbState := ts })
  let s1 := L.wr s (stA t) v
  have hp : ∀ u, specPtr u = p ↔ u = t :=
    fun u => ⟨specPtr_inj, fun e => congrArg specPtr e⟩
  obtain ⟨H1, ht1, w1⟩ := stateWordStepA H hst ht hp hk hr hn hv
  unfold sched.set_thread_state
  refine WP.spec_bind (obj.Tcb.set_state.spec s t v) ?_
  intro s₂ hs₂
  rw [hs₂]
  refine WP.spec_mono (sc_schedule_stateA H1 ht1 t) ?_
  rintro s' ⟨σ', he, H', hs', hheap, w2⟩
  refine ⟨σ', ?_, H', hs', hheap, (w1.trans w2).mono ?_⟩
  · rw [he]
    exact setThreadState_stsActA hk _
  · intro b h
    exact h.elim Or.inr (fun h => Or.inl (swr_ksb rfl w1.1 h))

end

end Fl4ProofsA64.P3.Sched
