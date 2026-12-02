/-
P3 (AArch64): setting a TCB Inactive from the relaxed relation `SchedSRB … t`.

* `SchedSRB.stableExBA`: `SchedSRA.stableExA` from `SchedSRB` (it reads only `SchedSRN`).
* **`set_thread_state_inactiveExA`**: FL4 `set_thread_state t TS_INACTIVE` of a TCB in no spec
  queue, from `SchedSRB … t`, refines `setThreadState t .inactive` and closes back to `SchedSRA`
  (`SchedSRB.toA_ncA`: an Inactive TCB is outside `inClassR`), with `StEqA` and the writes in
  the state word and `SWrA`.

No named premise.
-/
import Fl4ProofsA64.P3.ReplyRunExA
import Fl4ProofsA64.P3.ReplyRemoveBorA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem SchedSRB.stableExBA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ σ' : Fl4SpecA64.State Unit}
    {p0 : Fl4SpecA64.ObjRef} (H : SchedSRB st Z m κ s σ p0) {W : U64 → Prop} (hw : WritesIn st s s' W) (hW : ∀ a, W a → ¬ SReadA st Z m s σ a)
    (hS : SStepA σ σ') (hrun : RunQA σ') {p : Fl4SpecA64.ObjRef} (hrd : RdExA σ' p) :
    SchedSRB st Z m κ s' σ' p := by
  have keep : ∀ a, Aligned a → SReadA st Z m s σ a → L.mem s' a = L.mem s a :=
    fun a ha hr => hw.mem_eq ha (fun h => hW a h hr)
  have hT := H.core.tcbs
  have tK : ∀ t ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64 ∨ K = 3464#u64 ∨ K = 3592#u64 ∨
      K = 3480#u64 ∨ K = 3488#u64) → L.mem s' (wa t K) = L.mem s (wa t K) := by
    intro t ht K hK
    refine keep _ ?_ (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, K, hK, rfl⟩))))
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact field_aligned (hT t ht) (by simp) (by simp)
  have nK : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o) :=
    fun c hc o ho h8 => keep _ (nodeAt_aligned (H.core.nodes c hc) ho h8) (Or.inl ⟨c, hc, o, ho, rfl⟩)
  have hkb := H.ksb_al
  have hf := H.ksFit
  have gK : ∀ K : U64, (K = 8#u64 ∨ K = 16#u64) → L.mem s' (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K) := by
    intro K hK
    have hK' : K.val = 8 ∨ K.val = 16 := by rcases hK with rfl | rfl <;> simp
    have hv : (wa (L.ksb s) K).val = (L.ksb s).val + K.val := by rw [wa_valm]; unfold ksSizeA at hf; omega
    refine keep _ (by unfold Aligned; rw [hv]; omega) ?_
    rcases hK with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hcore : SchedCoreA st Z.T Z.Cs s' Z.Q Z.R :=
    H.core.agree hw.1 (fun y hy => ⟨tK y hy 3480#u64 (by simp), tK y hy 3488#u64 (by simp)⟩)
      (fun c hc o h1 h2 _ => nK c hc o h1 h2) (fun y hy => tK y hy 3592#u64 (by simp))
      (fun y hy => tK y hy 3520#u64 (by simp)) (fun y hy => tK y hy 3448#u64 (by simp))
  have hkc : ∀ c ∈ Z.C, σ'.kheap (scNameA m c) = σ.kheap (scNameA m c) := fun c hc => by
    obtain ⟨x, n, hk, -⟩ := H.scr.sc c hc
    exact hS.sc _ x n hk
  exact ⟨H.toSchedSRN.rebuildQueues (Q' := Z.Q) hw.1 hw.2.1 (fun c hc o h1 h2 _ => nK c hc o (by omega) h2) gK
    (fun t ht K hK => tK t ht K (by rcases hK with h | h | h | h <;> simp [h]))
    (fun a ha hf => keep a ha (Or.inr (Or.inr (Or.inr (Or.inr hf)))))
    hkc
    (fun _ _ x hx => hS.tcb _ x hx) hS.fix
    (by
      rw [hS.act, nK _ H.sch.cpuCs layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.SCHED_ACTION])]
      exact H.sch.act)
    (fun u hu => H.actOn u (by rw [← hS.act]; exact hu)) (H.inv.step hS)
    hcore (fun p hp => by rw [hS.rq]; exact H.rest.rq p hp) (fun d p hd => by rw [hS.rq]; exact H.rest.rqDom d p hd)
    hS.rel hrun, hrd⟩

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
open Fl4SpecA64

/-- **Inactive from `SchedSRB` at the TCB** (module docstring). -/
theorem set_thread_state_inactiveExA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {t : U64} (H : SchedSRB st Z m κ s σ (specPtr t)) (hst : StEqA Z.T (L.mem s) σ) (ht : t ∈ Z.T)
    {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hnq : (∀ d p, specPtr t ∉ σ.readyQueues d p) ∧ specPtr t ∉ σ.releaseQueue) :
    sched.set_thread_state st s t sched.TS_INACTIVE ⦃ s' => ∃ σ',
      setThreadState (Z := Unit) (specPtr t) .inactive σ = ({((), σ')}, False) ∧
      σ'.kheap = (updKSc σ (specPtr t) (.tcb { x with tcbState := .inactive })).kheap ∧
      SchedSRA st Z m κ s' σ' ∧ StEqA Z.T (L.mem s') σ' ∧
      WritesIn st s s' (fun b => b = stA t ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ⦄ := by
  let σ1 := updKSc σ (specPtr t) (.tcb { x with tcbState := .inactive })
  have hh : σ1.kheap (specPtr t) = some (.tcb { x with tcbState := .inactive }) := by simp [σ1, updKSc]
  have far : ∀ q, q ≠ specPtr t → σ1.kheap q = σ.kheap q := fun q hq => by simp [σ1, updKSc, hq]
  have hal : Aligned (stA t) := by
    rw [stA_eq]
    exact field_aligned (H.core.tcbs t ht) (by simp) (by simp)
  have code : sched.TS_INACTIVE.val = tsCodeA .inactive := by unfold sched.TS_INACTIVE; rfl
  have w1 : WritesIn st s (L.wr s (stA t) sched.TS_INACTIVE) (· = stA t) := writesIn_wr hal
  have hS : SStepA σ σ1 := by
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      fun q y n hq => far q (fun e => by rw [e, hk] at hq; cases hq),
      fun q y hq => ?_, fun q y n hq => (far q (fun e => by rw [e, hh] at hq; cases hq)).symm,
      fun q y hq => ?_, fun q y hq => ?_⟩
    · by_cases e : q = specPtr t
      · subst q
        rw [hk] at hq
        cases hq
        exact ⟨_, hh, rfl, rfl, rfl⟩
      · exact ⟨y, (far _ e).trans hq, rfl, rfl, rfl⟩
    · by_cases e : q = specPtr t
      · exact ⟨x, e.symm ▸ hk⟩
      · exact ⟨y, (far _ e).symm.trans hq⟩
    · have hq' := far q (fun e => by rw [e, hh] at hq; cases hq)
      exact ⟨y, hq'.symm.trans hq, rfl⟩
  have k : ∀ u, u ≠ specPtr t → (∃ y, σ.kheap u = some (.tcb y) ∧ runnable y.tcbState = true) →
      ∃ y, σ1.kheap u = some (.tcb y) ∧ runnable y.tcbState = true := by
    rintro u hu ⟨y, hy, hr⟩
    exact ⟨y, (far _ hu).trans hy, hr⟩
  have hrun : RunQA σ1 := ⟨fun d q u hu => k u (fun e => hnq.1 d q (e ▸ hu)) (H.run.1 d q u hu),
    fun u hu => k u (fun e => hnq.2 (e ▸ hu)) (H.run.2 u hu)⟩
  have hrd : RdExA σ1 (specPtr t) := by
    intro u y hu hy hc
    have hy0 : σ.kheap u = some (.tcb y) := (far _ hu).symm.trans hy
    exact (H.rdEx u y hu hy0 hc).step hS hy0
  have H1 : SchedSRB st Z m κ (L.wr s (stA t) sched.TS_INACTIVE) σ1 (specPtr t) :=
    H.stableExBA w1 (fun _ e => e ▸ stateOffExA H.toSchedSRN ht) hS hrun hrd
  have HA : SchedSRA st Z m κ (L.wr s (stA t) sched.TS_INACTIVE) σ1 :=
    H1.toA_ncA hh (by simp [inClassRSc, runnable])
  have ht1 : StEqA Z.T (L.mem (L.wr s (stA t) sched.TS_INACTIVE)) σ1 := by
    intro u hu y hy
    by_cases e : u = t
    · subst u
      rw [hh] at hy
      cases hy
      rw [L.mem_wr_same hal]
      exact code
    · have hne : specPtr u ≠ specPtr t := fun eq => e (specPtr_inj eq)
      have hy0 : σ.kheap (specPtr u) = some (.tcb y) := (far _ hne).symm.trans hy
      have hne' : stA u ≠ stA t := by
        rw [stA_eq, stA_eq]
        exact field_ne (H.core.tcbs u hu) (H.core.tcbs t ht) (by simp) (by simp) (fun e' => absurd e' e)
      have ha : Aligned (stA u) := by
        rw [stA_eq]
        exact field_aligned (H.core.tcbs u hu) (by simp) (by simp)
      rw [w1.mem_eq ha hne']
      exact hst u hu y hy0
  unfold sched.set_thread_state
  refine WP.spec_bind (obj.Tcb.set_state.spec s t sched.TS_INACTIVE) ?_
  intro s₂ hs₂
  rw [hs₂]
  refine WP.spec_mono (schedule_tcb_refinesA HA t ht1) ?_
  rintro s' ⟨w2, H2⟩
  have hk' : (stsActA σ1 (specPtr t)).kheap = σ1.kheap := by unfold stsActA; split <;> rfl
  refine ⟨stsActA σ1 (specPtr t), setThreadState_stsActExA hk _, hk', H2, ?_, ?_⟩
  · intro u hu y hy
    rw [hk'] at hy
    have al : Aligned (stA u) := by
      rw [stA_eq]
      exact field_aligned (H.core.tcbs u hu) (by simp) (by simp)
    have hr1 := stateOffExA HA.toSchedSRN hu
    have hne : stA u ≠ L.nodeAt (L.wr s (stA t) sched.TS_INACTIVE) (L.cpu (L.wr s (stA t) sched.TS_INACTIVE))
        layout.node.SCHED_ACTION := by
      intro e
      exact hr1 (Or.inl ⟨_, HA.sch.cpuCs, _, by simp [layout.node.SCHED_ACTION], e⟩)
    rw [w2.mem_eq al hne]
    exact ht1 u hu y hy
  · refine (w1.trans w2).mono fun b h => h.elim Or.inl fun e => Or.inr ?_
    rw [e, nodeAt_of_ksb w1.1, w1.2.1]

end
end
end Fl4ProofsA64.P3.Sched
