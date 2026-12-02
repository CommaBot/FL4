import Fl4ProofsA64.P3.ScCfgRefillA
import Fl4ProofsA64.P3.ScSporA
import Fl4ProofsA64.P3.ScPostA

/-!
Reconfiguring an SC after removing its owner from the release queue.
The temporary scheduler relation relaxes refill readiness at that owner,
as in the donation block. The caller restores readiness through resume.
-/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64 Fl4Spec

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem cfgTcbKeepA {σ : State Unit} {p : ObjRef} {x y : SchedContext} {n : Nat}
    (h : σ.kheap p = some (.schedContext x n)) (q : ObjRef) (t : Tcb) :
    (updKSc σ p (.schedContext y n)).kheap q = some (.tcb t) ↔ σ.kheap q = some (.tcb t) := by
  by_cases e : q = p
  · subst e; simp [updKSc, h]
  · simp [updKSc, e]

/-- Outside the removed owner, replacing the SC's period and ring keeps the
release-order and readiness obligations. The new ring satisfies the SC
invariant for its new period. -/
theorem cfgScInvA {σ : State Unit} {m : McState} (H : ScInvA m σ) (u : ObjRef)
    {p : ObjRef} {x y : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext x n))
    (ht : y.scTcb = x.scTcb) (ho : x.scTcb = none ∨ x.scTcb = some u) (hr : u ∉ σ.releaseQueue)
    (hper : y.scPeriod ≠ 0 → RefOKA y) (hrr : y.scPeriod = 0 → RRokA y) :
    ScInvA m (updKSc σ p (.schedContext y n)) := by
  let σ' := updKSc σ p (.schedContext y n)
  have noOwner {v : ObjRef} (hv : v ∈ σ.releaseQueue) (e : x.scTcb = some v) : False := by
    rcases ho with h | h
    · rw [h] at e; cases e
    · exact hr ((Option.some.inj (h.symm.trans e)).symm ▸ hv)
  have relKeep (v : ObjRef) (hv : v ∈ σ.releaseQueue) :
      ∃ t q z k, σ.kheap v = some (.tcb t) ∧ t.tcbSchedContext = some q ∧
        σ.kheap q = some (.schedContext z k) ∧ scActive z = true ∧ q ≠ p := by
    obtain ⟨t, q, z, k, ht, hsc, hobj, ha⟩ := H.relSc v hv
    refine ⟨t, q, z, k, ht, hsc, hobj, ha, ?_⟩
    intro he
    obtain ⟨z', k', hobj', hback⟩ := H.back v t q ht hsc
    rw [he, hk] at hobj'; cases hobj'
    exact noOwner hv hback
  have nextAt (v : ObjRef) (hv : v ∈ σ.releaseQueue) : specRtA σ' v = specRtA σ v := by
    obtain ⟨t, q, z, k, ht, hsc, hobj, ha, he⟩ := relKeep v hv
    have hne := H.ne hobj ha
    rw [specRtA_of ht hsc hobj hne]
    exact specRtA_of ((cfgTcbKeepA (y := y) hk _ _).2 ht) hsc (by simpa [σ', updKSc, he] using hobj) hne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q z k hz ha hp
    by_cases e : q = p
    · subst e
      simp only [σ', updKSc, Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      exact hper hp
    · exact H.refills q z k (by simpa [σ', updKSc, e] using hz) ha hp
  · intro q z k hz ha hp
    by_cases e : q = p
    · subst e
      simp only [σ', updKSc, Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      have h := hrr hp
      refine ⟨?_, fun _ => h⟩
      intro e
      have := h.1
      rw [e] at this; simp at this
    · exact H.rr q z k (by simpa [σ', updKSc, e] using hz) ha hp
  · intro q z hz
    apply H.ntfnIdle q z
    by_cases e : q = p
    · subst e; simp [σ', updKSc] at hz
    · simpa [σ', updKSc, e] using hz
  · intro q z hz
    apply H.ntfnIdleOf q z
    by_cases e : q = p
    · subst e; simp [σ', updKSc] at hz
    · simpa [σ', updKSc, e] using hz
  · intro v hv
    obtain ⟨t, q, z, k, ht, hsc, hobj, ha, he⟩ := relKeep v hv
    exact ⟨t, q, z, k, (cfgTcbKeepA hk _ _).2 ht, hsc, by simpa [σ', updKSc, he] using hobj, ha⟩
  · refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) H.sorted
    rw [nextAt a ha, nextAt b hb]; exact hab
  · intro q t v hq hv
    obtain ⟨z, k, hz, hb⟩ := H.back q t v ((cfgTcbKeepA hk _ _).1 hq) hv
    by_cases e : v = p
    · subst e
      rw [hk] at hz; cases hz
      exact ⟨y, n, updKSc_same _ _ _, ht.trans hb⟩
    · exact ⟨z, k, by simpa [σ', updKSc, e] using hz, hb⟩
  · intro q t v hq hv
    exact H.tcbScNotIdle q t v ((cfgTcbKeepA hk _ _).1 hq) hv

theorem cfgRdExA {σ : State Unit} {m : McState} (H : ScInvA m σ) {u p : ObjRef}
    (R : RdExA σ u) {x y : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext x n))
    (ho : x.scTcb = none ∨ x.scTcb = some u) :
    RdExA (updKSc σ p (.schedContext y n)) u := by
  intro v t hv ht hcl z q sc' k hz hsc hobj ha hr
  have htn := (cfgTcbKeepA hk _ _).1 ht
  have hzn := (cfgTcbKeepA hk _ _).1 hz
  by_cases e : q = p
  · subst q
    obtain ⟨w, i, h, hb⟩ := H.back v z p hzn hsc
    rw [hk] at h; cases h
    rcases ho with h0 | h1
    · rw [h0] at hb; cases hb
    · exact (hv (Option.some.inj (hb.symm.trans h1))).elim
  · apply R v t hv htn hcl z q sc' k hzn hsc (by simpa [updKSc, e] using hobj) ha hr

theorem SchedSRB.scReconfCoreA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s s' : S} {σ : State Unit} {u : ObjRef}
    (H : SchedSRB st Z m κ s σ u) {sc : U64} (hc : sc ∈ Z.C) {x y : SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (hw : WritesIn st s s' (ScObjA sc n)) (hy : ScRelWA st (IdleScA m sc) s' sc y n)
    (ht : y.scTcb = x.scTcb) (ho : x.scTcb = none ∨ x.scTcb = some u) (hr : u ∉ σ.releaseQueue)
    (hper : y.scPeriod ≠ 0 → RefOKA y) (hrr : y.scPeriod = 0 → RRokA y)
    (v : U64) (hcc : L.mem s' (scCoreA sc) = v) :
    SchedSRB st Z m (Function.update κ sc v) s' (updKSc σ (scNameA m sc) (.schedContext y n)) u := by
  let σ' := updKSc σ (scNameA m sc) (.schedContext y n)
  have hcW : ∀ b, ScObjA sc n b → ScFootA Z.C m σ b := fun b h => ⟨sc, hc, x, n, hk, h⟩
  have hkT : ∀ q t, σ.kheap q = some (.tcb t) → σ'.kheap q = some (.tcb t) :=
    fun q t h => (cfgTcbKeepA hk q t).2 h
  have n56 : layout.node.REPROGRAM.val = 56 := by unfold layout.node.REPROGRAM; rfl
  have n16 : layout.node.SCHED_ACTION.val = 16 := by unfold layout.node.SCHED_ACTION; rfl
  obtain ⟨nK, gK, tK⟩ := H.keepW hw (o0 := layout.node.REPROGRAM) (by rw [n56]; decide)
    (fun b h => Or.inl (hcW b h))
  have tw (t : U64) (ht : t ∈ Z.T) (K : U64)
      (h : K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64 ∨ K = 3464#u64 ∨ K = 3592#u64 ∨ K = 3480#u64 ∨ K = 3488#u64) :
      L.mem s' (wa t K) = L.mem s (wa t K) :=
    tK t ht K (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  obtain ⟨hscS, hscP⟩ := H.scr.upd H.scp hc hk hw hy
  have hcore : SchedCoreA st Z.T Z.Cs s' Z.Q Z.R :=
    H.core.agree hw.1 (fun t ht => ⟨tw t ht 3480#u64 (by simp), tw t ht 3488#u64 (by simp)⟩)
      (fun c hc o ho h8 hne => nK c hc o ho h8 (by rw [n56]; omega))
      (fun t ht => tw t ht 3592#u64 (by simp)) (fun t ht => tw t ht 3520#u64 (by simp))
      (fun t ht => tw t ht 3448#u64 (by simp))
  have g := H.rebuildNodeG (κ' := Function.update κ sc v) (Q' := Z.Q) (R' := Z.R) (σ' := σ') hw.1 hw.2.1
    (fun c hc o h1 h2 _ _ h4 => nK c hc o (by omega) h2 (by rwa [n56]))
    (fun K hK => gK K (by rcases hK with rfl | rfl <;> decide) (by rcases hK with rfl | rfl <;> decide))
    (fun t ht K hK => tw t ht K (by rcases hK with e | e | e <;> simp [e])) hscS hscP
    (fun t _ x hx => ⟨x, hkT _ x hx, rfl, rfl⟩)
    (fun t ht => by
      obtain ⟨x, hx, e⟩ := H.sch.tcb t ht
      rw [scA_eq, tw t ht 3464#u64 (by simp), ← scA_eq]
      exact ⟨x, hkT _ x hx, e⟩)
    (fun t ht => by rw [scA_eq, tw t ht 3464#u64 (by simp), ← scA_eq]; exact H.rest.scMem t ht)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by
      show σ.consumedTime = (L.mem s' (L.nodeAt s (L.cpu s) layout.node.CONSUMED)).bv
      have e : layout.node.CONSUMED.val = 40 := by unfold layout.node.CONSUMED; rfl
      rw [nK _ H.sch.cpuCs layout.node.CONSUMED (by rw [e] <;> decide)
        (by rw [e] <;> decide) (by rw [e, n56] <;> decide)]
      exact H.rest.consumed)
    (by
      show σ.reprogramTimer = _
      rw [hw.mem_eq H.reprA.1 (fun hb => H.reprA.2 _ (hcW _ hb) rfl)]
      exact H.rest.repr)
    (by
      show σ.schedulerAction = _
      rw [nK _ H.sch.cpuCs layout.node.SCHED_ACTION (by rw [n16]; decide)
        (by rw [n16] <;> decide) (by rw [n16, n56] <;> decide)]
      exact H.sch.act)
    H.actOn (cfgScInvA H.inv u hk ht ho hr hper hrr) hcore H.rest.rq H.rest.rqDom H.rest.rel
    ⟨fun d p t h => let ⟨x, hx, hu⟩ := H.run.1 d p t h; ⟨x, hkT _ x hx, hu⟩,
      fun t h => let ⟨x, hx, hu⟩ := H.run.2 t h; ⟨x, hkT _ x hx, hu⟩⟩
    (fun sc' hc' => by
      by_cases e : sc' = sc
      · subst e; rw [Function.update_self]; exact hcc
      obtain ⟨x', k, hkx, hrel⟩ := H.scr.sc sc' hc'
      have h16 := hrel.hdr (K := 16#u64) (by decide) (by decide)
      have eq : scCoreA sc' = scWA sc' 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
      rw [Function.update_of_ne e, ← H.scCore sc' hc']
      refine hw.mem_eq (H.scCoreFoot hc').1 (fun hb => ?_)
      rw [eq] at hb
      exact H.scp.disj sc' hc' sc hc e x' k x n hkx hk _ (hrel.in_obj h16.2) hb)
  exact ⟨g, cfgRdExA H.inv H.rdEx hk ho⟩

theorem SchedSRB.scReconfA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s s' : S} {σ : State Unit} {u : ObjRef}
    (H : SchedSRB st Z m κ s σ u) {sc : U64} (hc : sc ∈ Z.C) {x y : SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (hw : WritesIn st s s' (ScObjA sc n)) (hy : ScRelWA st (IdleScA m sc) s' sc y n)
    (ht : y.scTcb = x.scTcb) (ho : x.scTcb = none ∨ x.scTcb = some u) (hr : u ∉ σ.releaseQueue)
    (hper : y.scPeriod ≠ 0 → RefOKA y) (hrr : y.scPeriod = 0 → RRokA y)
    (hcc : L.mem s' (scCoreA sc) = L.mem s (scCoreA sc)) :
    SchedSRB st Z m κ s' (updKSc σ (scNameA m sc) (.schedContext y n)) u := by
  have H' := H.scReconfCoreA hc hk hw hy ht ho hr hper hrr (κ sc) (hcc.trans (H.scCore sc hc))
  rw [Function.update_eq_self] at H'
  exact H'

/-- Clearing the current node's consumed-time word is a scheduler-only
write. The abstract update clears exactly the same field. -/
theorem SchedSRB.clearConsumedA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} {u : ObjRef} (H : SchedSRB st Z m κ s σ u) :
    let addr := L.nodeAt s (L.cpu s) layout.node.CONSUMED
    let s' := L.wr s addr 0#u64
    SchedSRB st Z m κ s' { σ with consumedTime := 0 } u ∧ WritesIn st s s' (· = addr) := by
  dsimp only
  let addr := L.nodeAt s (L.cpu s) layout.node.CONSUMED
  let s' := L.wr s addr 0#u64
  obtain ⟨nn, -, hn, hc⟩ := H.csN
  have hcl := (hc _).1 H.sch.cpuCs
  have c40 : layout.node.CONSUMED.val = 40 := by unfold layout.node.CONSUMED; rfl
  have repr56 : layout.node.REPROGRAM.val = 56 := by unfold layout.node.REPROGRAM; rfl
  have act16 : layout.node.SCHED_ACTION.val = 16 := by unfold layout.node.SCHED_ACTION; rfl
  have he := nodeAt_valSc (s := s) H.ksFit (by omega : (L.cpu s).val < 128)
    (by rw [c40]; decide : layout.node.CONSUMED.val < 4288)
  have ka := H.ksb_al
  have al : Aligned addr := by unfold addr Aligned; rw [he, c40]; omega
  have nonSc : ¬ ScFootA Z.C m σ addr := by
    intro hf
    have hx := H.scp.ks_out hf
    unfold addr at hx
    rw [he, c40] at hx
    unfold ksSizeA at hx
    omega
  have w : WritesIn st s s' (· = addr) := writesIn_wr al
  obtain ⟨nK, gK, tK⟩ := H.keepW w (by rw [c40]; decide) (fun _ h => Or.inr h)
  have scKeep : ∀ b, Aligned b → ScFootA Z.C m σ b → L.mem s' b = L.mem s b :=
    fun b hb hf => w.mem_eq hb (fun e => nonSc (e ▸ hf))
  have tw (t : U64) (ht : t ∈ Z.T) (K : U64)
      (h : K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64 ∨ K = 3464#u64 ∨ K = 3592#u64 ∨ K = 3480#u64 ∨ K = 3488#u64) :
      L.mem s' (wa t K) = L.mem s (wa t K) :=
    tK t ht K (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hcore : SchedCoreA st Z.T Z.Cs s' Z.Q Z.R :=
    H.core.agree w.1 (fun t ht => ⟨tw t ht 3480#u64 (by simp), tw t ht 3488#u64 (by simp)⟩)
      (fun c hc o ho h8 hne => nK c hc o ho h8 (by rw [c40]; omega))
      (fun t ht => tw t ht 3592#u64 (by simp)) (fun t ht => tw t ht 3520#u64 (by simp))
      (fun t ht => tw t ht 3448#u64 (by simp))
  have g := H.rebuildNodeG (Q' := Z.Q) (R' := Z.R) (σ' := { σ with consumedTime := 0 }) w.1 w.2.1
    (fun c hc o h1 h2 _ h3 _ => nK c hc o (by omega) h2 (by rwa [c40]))
    (fun K hK => gK K (by rcases hK with rfl | rfl <;> simp) (by rcases hK with rfl | rfl <;> simp))
    (fun t ht K hK => tw t ht K (by rcases hK with e | e | e <;> simp [e]))
    (H.scr.frame scKeep (fun _ _ => rfl)) (ScPlacedA.of_kheap H.scp (fun _ _ => rfl))
    (fun t ht x hx => ⟨x, hx, rfl, rfl⟩)
    (fun t ht => by
      obtain ⟨x, hx, e⟩ := H.sch.tcb t ht
      rw [scA_eq, tw t ht 3464#u64 (by simp), ← scA_eq]
      exact ⟨x, hx, e⟩)
    (fun t ht => by rw [scA_eq, tw t ht 3464#u64 (by simp), ← scA_eq]; exact H.rest.scMem t ht)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by show (0 : Ticks) = (L.mem s' addr).bv; rw [L.mem_wr_same al]; rfl)
    (by
      show σ.reprogramTimer = _
      rw [nK _ H.sch.cpuCs layout.node.REPROGRAM (by rw [repr56] <;> decide)
        (by rw [repr56] <;> decide) (by rw [repr56, c40] <;> decide)]
      exact H.rest.repr)
    (by
      show σ.schedulerAction = _
      rw [nK _ H.sch.cpuCs layout.node.SCHED_ACTION (by rw [act16] <;> decide)
        (by rw [act16] <;> decide) (by rw [act16, c40] <;> decide)]
      exact H.sch.act)
    H.actOn (H.inv.of_kheap rfl rfl) hcore H.rest.rq H.rest.rqDom H.rest.rel H.run
    (fun c hc => (scKeep _ (H.scCoreFoot hc).1 (H.scCoreFoot hc).2).trans (H.scCore c hc))
  exact ⟨⟨g, H.rdEx⟩, w⟩

end

end Fl4ProofsA64.P3.Sched
