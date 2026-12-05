/-
P3 (AArch64, delete hooks W4, SC finaliser): **`set_refill_max sc 0; set_sporadic sc 0` refines
`sched_context_set_inactive`** on `SchedSRA`, for an SC with no bound TCB (after `unbind_all_tcbs`) that is no core's
idle SC.

* `inactScA`, `schedContextSetInactive_eqA`: the single spec outcome.
* `SchedSRA.scInactA`: the SC object made inactive (a copy of `P3/ScConsA`'s `SchedSRA.scObjA` for an SC no TCB is
  bound to, so every clause about an active SC is vacuous at it).
* `sc_set_inactiveA`: the concrete refinement.

Hypotheses: `hni` (not an idle SC), `hnt` (no bound TCB). No named premise. New module.
-/
import Fl4ProofsA64.P3.ScConsA
import Fl4ProofsA64.P3.ScReplyA
import Fl4ProofsA64.P3.ScSpecA
import Fl4ProofsA64.P1.QueueFinSc
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The SC `sched_context_set_inactive` leaves. -/
def inactScA (x : Fl4SpecA64.SchedContext) : Fl4SpecA64.SchedContext :=
  { x with scRefills := [], scRefillMax := 0, scBudget := 0, scSporadic := false }

theorem schedContextSetInactive_eqA {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef}
    {x : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext x n)) :
    Fl4SpecA64.schedContextSetInactive (Z := Unit) p σ = ({((), updKSc σ p (.schedContext (inactScA x) n))}, False) := by
  have step : ∀ (y z : Fl4SpecA64.SchedContext),
      (updKSc (updKSc σ p (.schedContext y n)) p (.schedContext z n)) = updKSc σ p (.schedContext z n) := by
    intro y z
    simp [updKSc, Function.update_idem]
  have at_ : ∀ y : Fl4SpecA64.SchedContext,
      (updKSc σ p (.schedContext y n)).kheap p = some (.schedContext y n) := fun y => by simp [updKSc]
  unfold Fl4SpecA64.schedContextSetInactive
  rw [nd_bind_oneSc (updateSchedContext_eqA hk _), nd_bind_oneSc (updateSchedContext_eqA (at_ _) _), step,
    nd_bind_oneSc (updateSchedContext_eqA (at_ _) _), step, updateSchedContext_eqA (at_ _), step]
  rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **One SC no TCB is bound to made inactive** (module docstring). -/
theorem SchedSRA.scInactA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C)
    {x : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (hnt : x.scTcb = none)
    (hw : WritesIn st s s' (ScObjA sc n)) (hx' : ScRelWA st (IdleScA m sc) s' sc (inactScA x) n)
    (hcc : L.mem s' (scCoreA sc) = L.mem s (scCoreA sc)) :
    SchedSRA st Z m κ s' (updKSc σ (scNameA m sc) (.schedContext (inactScA x) n)) := by
  obtain ⟨x', hx'e⟩ : ∃ x', x' = inactScA x := ⟨_, rfl⟩
  rw [← hx'e] at hx' ⊢
  have e3 : x'.scPeriod = x.scPeriod := by rw [hx'e]; rfl
  have e4 : x'.scTcb = x.scTcb := by rw [hx'e]; rfl
  have hoff : Fl4SpecA64.scActive x' = false := by
    rw [hx'e]; simp [Fl4SpecA64.scActive, Fl4SpecA64.activeSc, inactScA]
  have hnb : ∀ u xu, σ.kheap u = some (.tcb xu) → xu.tcbSchedContext ≠ some (scNameA m sc) := by
    intro u xu hu hp
    obtain ⟨y, k, hy, hyu⟩ := H.inv.back u xu _ hu hp
    rw [hk] at hy; cases hy
    rw [hnt] at hyu; cases hyu
  set σ' := updKSc σ (scNameA m sc) (.schedContext x' n) with hσ'
  have hr56 : layout.node.REPROGRAM.val = 56 := by unfold layout.node.REPROGRAM; rfl
  have hw' : WritesIn st s s' (fun b => ScFootA Z.C m σ b ∨ b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) :=
    hw.mono fun b hb => Or.inl ⟨sc, hc, x, n, hk, hb⟩
  obtain ⟨nK, gK, tK⟩ := H.keepW hw' (by rw [hr56]; omega) (fun b hb => hb)
  have hkN' : σ'.kheap (scNameA m sc) = some (.schedContext x' n) := by simp [σ', updKSc]
  have hne : ∀ q o, σ.kheap q = some o → (∀ y k, o ≠ .schedContext y k) → q ≠ scNameA m sc :=
    fun q o hq ho e => by rw [e, hk] at hq; cases hq; exact ho x n rfl
  have hobj : ∀ q o, σ.kheap q = some o → (∀ y k, o ≠ .schedContext y k) → σ'.kheap q = some o :=
    fun q o hq ho => by simp [σ', updKSc, hne q o hq ho, hq]
  have hkt : ∀ q u, σ.kheap q = some (.tcb u) → σ'.kheap q = some (.tcb u) :=
    fun q u hq => hobj q _ hq (fun _ _ h => by cases h)
  have hkt' : ∀ q u, σ'.kheap q = some (.tcb u) → σ.kheap q = some (.tcb u) := by
    intro q u hq
    by_cases e : q = scNameA m sc
    · rw [e] at hq; simp [σ', updKSc] at hq
    · simpa [σ', updKSc, e] using hq
  have hSC : ∀ p y k, σ'.kheap p = some (.schedContext y k) →
      σ.kheap p = some (.schedContext y k) ∨ (p = scNameA m sc ∧ y = x' ∧ k = n) := by
    intro p y k hp
    by_cases e : p = scNameA m sc
    · rw [e] at hp; simp [σ', updKSc] at hp; exact Or.inr ⟨e, hp.1.symm, hp.2.symm⟩
    · left; simpa [σ', updKSc, e] using hp
  -- `specRtA` of a TCB bound to an active SC
  have hrt : ∀ u xu p y k, σ.kheap u = some (.tcb xu) → xu.tcbSchedContext = some p →
      σ.kheap p = some (.schedContext y k) → Fl4SpecA64.scActive y = true → specRtA σ' u = specRtA σ u := by
    intro u xu p y k hu hp hy ha
    have hne0 := H.inv.ne hy ha
    have e : p ≠ scNameA m sc := fun e => hnb u xu hu (e ▸ hp)
    rw [specRtA_of hu hp hy hne0]
    rw [specRtA_of (hkt _ _ hu) hp (by simpa [σ', updKSc, e] using hy) hne0]
  have hinv : ScInvA m σ' := by
    refine ⟨fun p y k hy ha hp => ?_, fun p y k hy ha hp => ?_, fun q z hz => H.inv.ntfnIdle q z ?_,
      fun q z hz => H.inv.ntfnIdleOf q z ?_, fun u hu => ?_, ?_, fun u xu p hu hp => ?_,
      fun u xu p hu hp => H.inv.tcbScNotIdle u xu p (hkt' _ _ hu) hp⟩
    · rcases hSC p y k hy with h | ⟨-, ey, -⟩
      · exact H.inv.refills p y k h ha hp
      · rw [ey, hoff] at ha; cases ha
    · rcases hSC p y k hy with h | ⟨-, ey, -⟩
      · exact H.inv.rr p y k h ha hp
      · rw [ey, hoff] at ha; cases ha
    · by_cases e : q = scNameA m sc
      · rw [e] at hz; simp [σ', updKSc] at hz
      · simpa [σ', updKSc, e] using hz
    · by_cases e : q = scNameA m sc
      · rw [e] at hz; simp [σ', updKSc] at hz
      · simpa [σ', updKSc, e] using hz
    · obtain ⟨xu, p, y, k, h1, h2, h3, h4⟩ := H.inv.relSc u hu
      have e : p ≠ scNameA m sc := fun e => hnb u xu h1 (e ▸ h2)
      exact ⟨xu, p, y, k, hkt _ _ h1, h2, by simpa [σ', updKSc, e] using h3, h4⟩
    · show σ.releaseQueue.Pairwise _
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) H.inv.sorted
      obtain ⟨xa, pa, ya, ka, a1, a2, a3, a4⟩ := H.inv.relSc a ha
      obtain ⟨xb, pb, yb, kb, b1, b2, b3, b4⟩ := H.inv.relSc b hb
      rw [hrt a xa pa ya ka a1 a2 a3 a4, hrt b xb pb yb kb b1 b2 b3 b4]; exact hab
    · obtain ⟨y, k, hy, hyu⟩ := H.inv.back u xu p (hkt' _ _ hu) hp
      have e : p ≠ scNameA m sc := fun e => hnb u xu (hkt' _ _ hu) (e ▸ hp)
      exact ⟨y, k, by simpa [σ', updKSc, e] using hy, hyu⟩
  have hrd : RdA σ' := by
    intro u xu hu hc x0 scp y k h1 h2 h3 h4 h5
    have hu0 := hkt' _ _ hu
    have h10 := hkt' _ _ h1
    have e : scp ≠ scNameA m sc := fun e => hnb u x0 h10 (e ▸ h2)
    exact H.rd u xu hu0 hc x0 scp y k h10 h2 (by simpa [σ', updKSc, e] using h3) h4 h5
  have hkc : ∀ c ∈ Z.C, ∀ y k, σ.kheap (scNameA m c) = some (.schedContext y k) →
      ∃ y', σ'.kheap (scNameA m c) = some (.schedContext y' k) := by
    intro c _ y k hy
    by_cases e : scNameA m c = scNameA m sc
    · rw [e, hk] at hy; cases hy; exact ⟨x', by rw [e]; simp [σ', updKSc]⟩
    · exact ⟨y, by simpa [σ', updKSc, e] using hy⟩
  obtain ⟨hS, hP⟩ := H.scr.upd H.scp hc hk hw hx'
  have tw : ∀ t ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64 ∨ K = 3464#u64 ∨ K = 3592#u64 ∨
      K = 3480#u64 ∨ K = 3488#u64) → L.mem s' (wa t K) = L.mem s (wa t K) := fun t ht K hK =>
    tK t ht K (by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hcore : SchedCoreA st Z.T Z.Cs s' Z.Q Z.R :=
    H.core.agree hw.1 (fun u hu => ⟨tw u hu 3480#u64 (by simp), tw u hu 3488#u64 (by simp)⟩)
      (fun c hc o h1 h2 h3 => nK c hc o h1 h2 (by rw [hr56]; omega)) (fun u hu => tw u hu 3592#u64 (by simp))
      (fun u hu => tw u hu 3520#u64 (by simp)) (fun u hu => tw u hu 3448#u64 (by simp))
  refine H.rebuildS (Q' := Z.Q) hw.1 hw.2.1 (fun c hc o h1 h2 h3 h4 => nK c hc o (by omega) h2 (by rw [hr56]; exact h4))
    (fun K hK => gK K (by rcases hK with rfl | rfl <;> simp) (by rcases hK with rfl | rfl <;> simp))
    (fun t ht K hK => tw t ht K (by rcases hK with h | h | h | h <;> simp [h])) hS hP
    (fun t ht u hu => ⟨u, hkt _ u hu, rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by
      show σ.reprogramTimer = _
      rw [hw.mem_eq H.reprA.1 (fun hb => H.reprA.2 _ ⟨sc, hc, x, n, hk, hb⟩ rfl)]
      exact H.rest.repr)
    (by
      show σ.schedulerAction = _
      rw [nK _ H.sch.cpuCs layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.SCHED_ACTION]) (by rw [hr56]; simp [layout.node.SCHED_ACTION])]
      exact H.sch.act)
    H.actOn hrd hinv hcore (fun p hp => H.rest.rq p hp) H.rest.rqDom rfl
    ⟨fun d p u hu => let ⟨w, h1, h2⟩ := H.run.1 d p u hu; ⟨w, hkt _ w h1, h2⟩,
      fun u hu => let ⟨w, h1, h2⟩ := H.run.2 u hu; ⟨w, hkt _ w h1, h2⟩⟩
    (fun c' hc' => by
      by_cases e : c' = sc
      · rw [e]; exact hcc
      obtain ⟨y', k, hky, hy⟩ := H.scr.sc c' hc'
      have h16 := hy.hdr (K := 16#u64) (by simp) (by simp)
      have hcE : scCoreA c' = scWA c' 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
      refine hw.mem_eq (H.scCoreFoot hc').1 (fun ho => ?_)
      rw [hcE] at ho; exact H.scp.disj c' hc' sc hc e y' k x n hky hk _ (hy.in_obj h16.2) ho)

/-- **`set_refill_max sc 0; set_sporadic sc 0` refines `sched_context_set_inactive`** (module docstring). -/
theorem sc_set_inactiveA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C) (hni : ¬ IdleScA m sc)
    (hnt : ∀ x n, σ.kheap (scNameA m sc) = some (.schedContext x n) → x.scTcb = none) :
    (do
      let s1 ← obj.Sc.set_refill_max st sc s 0#u64
      obj.Sc.set_sporadic st sc s1 0#u64) ⦃ s' => ∃ x n,
      σ.kheap (scNameA m sc) = some (.schedContext x n) ∧
      Fl4SpecA64.schedContextSetInactive (Z := Unit) (scNameA m sc) σ =
        ({((), updKSc σ (scNameA m sc) (.schedContext (inactScA x) n))}, False) ∧
      SchedSRA st Z m κ s' (updKSc σ (scNameA m sc) (.schedContext (inactScA x) n)) ∧
      WritesIn st s s' (fun b => b = scWA sc 72#u64 ∨ b = scWA sc 64#u64) ∧
      MFrA (st := st) Z m s s' σ (updKSc σ (scNameA m sc) (.schedContext (inactScA x) n)) ∧
      L.mem s' (scWA sc 72#u64) = 0#u64 ∧ L.mem s' (scWA sc 64#u64) = 0#u64 ⦄ := by
  obtain ⟨x, n, hk, hx⟩ := H.scr.sc sc hc
  have e72 : maxA sc = scWA sc 72#u64 := maxA_eqS sc
  have e64 : wa sc layout.sc.SPORADIC = scWA sc 64#u64 := by unfold scWA layout.sc.SPORADIC; rfl
  have h72 := hx.hdr (K := 72#u64) (by simp) (by simp)
  have h64 := hx.hdr (K := 64#u64) (by simp) (by simp)
  obtain ⟨-, -, hfit⟩ := hx.bounds
  have val : ∀ K : U64, K.val < 96 → (scWA sc K).val = sc.val + K.val := fun K hK => scWA_val (by omega)
  refine WP.spec_bind (obj.Sc.set_refill_max.spec s sc 0#u64) ?_
  rintro s1 rfl
  refine WP.spec_mono (obj.Sc.set_sporadic.wr _ sc 0#u64) ?_
  rintro s2 rfl
  rw [e72, e64]
  set s2 := L.wr (L.wr s (scWA sc 72#u64) 0#u64) (scWA sc 64#u64) 0#u64 with hs2
  have wr : WritesIn st s s2 (fun b => b = scWA sc 72#u64 ∨ b = scWA sc 64#u64) :=
    ((writesIn_wr (st := st) (s := s) (v := 0#u64) h72.1).trans
      (writesIn_wr (st := st) (v := 0#u64) h64.1)).mono fun _ h => h
  have wrO : WritesIn st s s2 (ScObjA sc n) := wr.mono fun b hb => by
    rcases hb with rfl | rfl
    · exact hx.in_obj h72.2
    · exact hx.in_obj h64.2
  have keep : ∀ K : U64, K.val < 96 → K.val % 8 = 0 → K.val ≠ 72 → K.val ≠ 64 →
      L.mem s2 (scWA sc K) = L.mem s (scWA sc K) := by
    intro K h1 h2 h3 h4
    refine wr.mem_eq (hx.hdr h1 h2).1 ?_
    rintro (e | e) <;> have := congrArg (fun w : U64 => w.val) e <;> simp only [val K h1] at this <;>
      rw [val _ (by simp)] at this <;> simp at this <;> omega
  have z64 : L.mem s2 (scWA sc 64#u64) = 0#u64 := L.mem_wr_same h64.1
  have z72 : L.mem s2 (scWA sc 72#u64) = 0#u64 := by
    rw [hs2, L.mem_wr_ne h64.1 h72.1 (by rw [val _ (by simp), val _ (by simp)]; simp)]
    exact L.mem_wr_same h72.1
  have em : L.rmax s2 sc = 0#u64 := by simp only [LawfulStore.rmax, maxA_eqS]; exact z72
  have ep : L.rperiod s2 sc = L.rperiod s sc := by
    simp only [LawfulStore.rperiod, periodA_eqS]; exact keep _ (by simp) (by simp) (by simp) (by simp)
  have rel : ScRelWA st (IdleScA m sc) s2 sc (inactScA x) n :=
    ⟨hx.pl, by rw [ep]; exact hx.period,
      by rw [keep 8#u64 (by simp) (by simp) (by simp) (by simp)]; exact hx.consumed,
      by rw [keep 24#u64 (by simp) (by simp) (by simp) (by simp)]; exact hx.tcb,
      by rw [keep 32#u64 (by simp) (by simp) (by simp) (by simp)]; exact hx.reply,
      by rw [keep 40#u64 (by simp) (by simp) (by simp) (by simp)]; exact hx.ntfn,
      by rw [keep 48#u64 (by simp) (by simp) (by simp) (by simp)]; exact hx.badge,
      by rw [keep 56#u64 (by simp) (by simp) (by simp) (by simp)]; exact hx.yieldFrom,
      by rw [z64]; simp [inactScA], fun h => absurd z64 h, fun h => absurd h hni,
      by rw [em]; simp [inactScA], fun h => absurd (by rw [em]; simp) h⟩
  have hcc : L.mem s2 (scCoreA sc) = L.mem s (scCoreA sc) := by
    rw [show scCoreA sc = scWA sc 16#u64 by unfold scCoreA scWA layout.sc.CORE; rfl]
    exact keep _ (by simp) (by simp) (by simp) (by simp)
  have H' := H.scInactA hc hk (hnt x n hk) wrO rel hcc
  refine ⟨x, n, hk, schedContextSetInactive_eqA hk, H', wr, ?_, z72, z64⟩
  refine MFrA.ofParts (wrO.mono fun b hb => mwr_scObj hc hk hb) (SKeepA.of_obj fun q o hq ho => ?_) (SSzA.of_upd hk rfl)
  have hne : q ≠ scNameA m sc := fun e => by rw [e, hk] at hq; cases hq; exact ho x n rfl
  simp [updKSc, hne, hq]

end

end

end Fl4ProofsA64.P3.Sched
