import Fl4ProofsA64.P3.ScSchedWordsA
import Fl4ProofsA64.P3.ScCfgPrepA

/-! Preserve the independent thread-state, MCP and yield-link relations
through scheduling-context accounting. The positive path uses the
frozen outgoing-SC ownership and offset-readiness facts. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- Replacement of one SC preserves the yield pair when its yielder is
retained. All non-SC objects are unchanged. -/
theorem yieldFrameSchedContextA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s s' : S} {σ τ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ)
    {c : U64} (hc : c ∈ Z.C) {x y : SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m c) = some (.schedContext x n))
    (heap : τ.kheap = (updKSc σ (scNameA m c) (.schedContext y n)).kheap)
    (fromEq : y.scYieldFrom = x.scYieldFrom)
    (w : WritesIn st s s' (MWrA (st := st) Z m σ s))
    (rel : SchedSRA st Z m κ s' τ) : YieldQueueRelA (st := st) Z m κ s' τ ∧ MFrA (st := st) Z m s s' σ τ := by
  let frame := cfgPrepFrameA hc hk heap w
  have keep {t k : U64} (ht : t ∈ Z.T) (h : k = 3328#u64 ∨ k = 3440#u64 ∨ k = 3472#u64) :=
    yieldWordKeepA H.sched.toSchedSRN H.sched.curT (w.mono fun _ hw => Or.inl hw) ht h
  have tcb : ∀ t z, σ.kheap t = some (.tcb z) → τ.kheap t = some (.tcb z) := by
    intro t z ht
    have ne : t ≠ scNameA m c := fun e => by rw [e, hk] at ht; cases ht
    rw [heap, updKSc_kheap, Function.update_of_ne ne]
    exact ht
  have tcbOld : ∀ t z, τ.kheap t = some (.tcb z) → σ.kheap t = some (.tcb z) := by
    intro t z ht
    have ne : t ≠ scNameA m c := fun e => by
      rw [heap, e, updKSc_same] at ht
      cases ht
    rwa [heap, updKSc_kheap, Function.update_of_ne ne] at ht
  have states : StEqA Z.T (L.mem s') τ := H.states.keep
    (fun t ht => by rw [stA_eq]; exact keep ht (Or.inl rfl))
    (fun t z hz => ⟨z, tcbOld t z hz, rfl⟩)
  obtain ⟨mcp, links⟩ := yieldFrameA H.mcp H.links
    (fun t ht => ⟨keep ht (Or.inr (Or.inl rfl)),
      yieldFlagsKeepA H.sched.toSchedSRN H.sched.curT (w.mono fun _ hw => Or.inl hw) ht⟩)
    (fun t ht => keep ht (Or.inr (Or.inr rfl))) (fun t _ z hz => ⟨z, tcb (specPtr t) z hz, rfl, rfl, rfl⟩) (fun k hk' => by
      by_cases e : k = c
      · subst k
        exact ⟨x, n, y, hk, by rw [heap]; exact updKSc_same _ _ _, fromEq⟩
      · obtain ⟨b, i, he, _⟩ := H.sched.scr.sc k hk'
        have far := fun h => e (H.sched.scp.inj _ hk' _ hc h)
        exact ⟨b, i, b, he, by rw [heap, updKSc_kheap, Function.update_of_ne far]; exact he, rfl⟩)
  exact ⟨⟨rel, states, mcp, links⟩, frame⟩

/-- Charge the outgoing SC before installing the incoming cursor. The
SC stays with its owner throughout this step, including an unbound SC. -/
theorem commit_time_activeA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ) {a : A}
    {x : SchedContext} {n : Nat} (hk : σ.kheap σ.curSc = some (.schedContext x n))
    (active : scActive x = true) (ordinary : NotIdleScA m σ.curSc)
    {owner : ObjRef} (own : x.scTcb = none ∨ x.scTcb = some owner)
    (outside : owner ∉ σ.releaseQueue) (O : OffOKA σ) (R : OffReadyA σ)
    (agree : fl4MinBudget = MIN_BUDGET) (ticks : ScCfgTimeAgreeA ar a) :
    sched.commit_time st ar s a ⦃ s' => ∃ τ,
      fl4CommitTime (Z := Unit) σ = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) Z m κ s' τ ∧ MFrA (st := st) Z m s s' σ τ ⦄ := by
  let c := L.cscW s
  have cur := H.sched.toSchedSRN.currentScA
  have hk' : σ.kheap (scNameA m c) = some (.schedContext x n) := cur ▸ hk
  have ordinary' : NotIdleScA m (scNameA m c) := cur ▸ ordinary
  refine WP.spec_mono (cfg_commit_timeA (H.sched.toB owner) a H.sched.cscC rfl cur hk'
    active ordinary' own outside O R agree ticks.maxRelease ticks.minBudget) ?_
  rintro s' ⟨y, abs, rel, fields, ready, w⟩
  let τ := {updKSc σ (scNameA m c) (.schedContext y n) with consumedTime := 0}
  have hk'' : τ.kheap (scNameA m c) = some (.schedContext y n) := updKSc_same _ _ _
  have tcbOld {t : ObjRef} {z : Tcb} (hz : τ.kheap t = some (.tcb z)) : σ.kheap t = some (.tcb z) := by
    have e : t ≠ scNameA m c := fun e => by rw [e, hk''] at hz; cases hz
    change Function.update σ.kheap (scNameA m c) _ t = _ at hz
    rwa [Function.update_of_ne e] at hz
  have rd : RdA τ := by
    intro t z hz ic
    by_cases he : t = owner
    · intro z' sc q n' hz' binding hsc a' hnr
      by_cases e : sc = scNameA m c
      · subst sc
        rw [hk''] at hsc; cases hsc
        exact ⟨ready, rel.inv.suff hk'' a' ordinary'⟩
      · change Function.update σ.kheap (scNameA m c) _ sc = _ at hsc
        rw [Function.update_of_ne e] at hsc
        exact H.sched.rd t z (tcbOld hz) ic z' sc q n' (tcbOld hz') binding hsc a' hnr
    · exact rel.rdEx t z he hz ic
  have sw := H.sched.node_sks (o := layout.node.CONSUMED) H.sched.sch.cpuCs (by simp [layout.node.CONSUMED])
  have wf : WritesIn st s s' (MWrA (st := st) Z m σ s) := w.mono fun b h => h.elim
    (fun hb => Or.inl ⟨c, H.sched.cscC, x, n, hk', hb⟩) (fun hb => Or.inr (Or.inl (hb.symm ▸ sw)))
  have yld := congrArg SchedContext.scYieldFrom fields
  exact ⟨τ, abs, yieldFrameSchedContextA H H.sched.cscC hk' rfl yld wf ⟨rel.toSchedSRN, rd⟩⟩

/-- The idle, inactive, and zero-use branches preserve every SC field. -/
theorem commit_time_quietA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ) (a : A)
    {x : SchedContext} {n : Nat} (hk : σ.kheap σ.curSc = some (.schedContext x n))
    (quiet : scActive x = false ∨ σ.curSc = idleScPtr ∨ σ.consumedTime = 0) :
    sched.commit_time st ar s a ⦃ s' => ∃ τ,
      fl4CommitTime (Z := Unit) σ = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) Z m κ s' τ ∧ MFrA (st := st) Z m s s' σ τ ⦄ := by
  obtain ⟨step, abs⟩ := commit_time_no_chargeA H.sched a hk quiet
  refine WP.spec_mono step ?_
  rintro s' ⟨hs, w⟩
  let τ := {σ with consumedTime := 0}
  obtain ⟨states, mcp, links⟩ := yieldQueueFrameA (σ' := τ) H.sched H.states H.mcp H.links rfl w
  exact ⟨τ, abs, ⟨hs, states, mcp, links⟩, MFrA.ofParts w (SKeepA.of_kheap rfl) (SSzA.of_kheap rfl)⟩

/-- The incoming SC's constant-bandwidth refresh preserves the owner's
yield link and any unrelated outstanding yield. -/
theorem scheduler_unblock_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ)
    {c : U64} (hc : c ∈ Z.C) {x : SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m c) = some (.schedContext x n)) (active : scActive x = true)
    (nonrelease : ∀ t ∈ σ.releaseQueue, ∀ y, σ.kheap t = some (.tcb y) → y.tcbSchedContext ≠ some (scNameA m c)) :
    sporadic.unblock_check st s c ⦃ s' => ∃ τ,
      refillUnblockCheck (Z := Unit) (scNameA m c) σ = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) Z m κ s' τ ∧ MFrA (st := st) Z m s s' σ τ ⦄ := by
  obtain ⟨aligned, outside⟩ := H.sched.reprA
  refine WP.spec_mono (WP.spec_and (H.sched.unblock_checkA hc hk active (fun _ _ => nonrelease))
    (unblock_check_refinesA H.sched.scr H.sched.scp hc hk active H.sched.sch.time aligned outside)) ?_
  rintro s' ⟨⟨τ, abs, rel, frame⟩, ρ, spec, _, _, _, _, cases⟩
  rw [abs] at spec
  have same := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst spec))).2
  subst ρ
  rcases cases with ⟨rfl, rfl⟩ | ⟨y, fields, rfl, _⟩
  · exact ⟨_, abs, H, MFrA.refl _ _ _ _⟩
  · have mfr := frame.mfr H.sched.toSchedSRN
    have link := congrArg SchedContext.scYieldFrom fields
    exact ⟨_, abs, yieldFrameSchedContextA H hc hk rfl link mfr.wr rel⟩

end

end Fl4ProofsA64.P3.Sched
