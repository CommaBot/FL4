/-
P3 (AArch64): the sporadic unblock from the relaxed relation `SchedSRB … p0` (released IPC
queues at every TCB but `p0`), the siblings of `SchedSRA.unblock_checkA` and
`unblock_sporadic_SRA` that `sched.restart` needs after its `Restart` write.

* `unblock_invB`: `refill_unblock_check` keeps `ScInvA` and `RdExA` (the SRA proof, `RdExA` for
  `RdA`).
* `SchedSRB.rebuildSB`, `SchedSRB.unblock_checkB`, `unblock_sporadic_SRB`: the SRA statements
  with `SchedSRB … p0` before and after; frame `UnbFrA` unchanged.

No named premise.
-/
import Fl4ProofsA64.P3.ScTailA
import Fl4ProofsA64.P3.ScPostA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section Spec
open Fl4SpecA64

/-- **`refill_unblock_check` of an active SC keeps `ScInvA` and `RdExA`** (x86 `Inv.unblock`'s `rd`, `refills`,
`rr`, `ntfnSc` parts; with `SchedSRA`'s `RefOKA` the merge cannot wrap, ruling 23:14Z item 3). -/
theorem unblock_invB {m : McState} {σ σ' : State Unit} (hI : ScInvA m σ) {p0 : ObjRef} (hR : RdExA σ p0) {p : ObjRef}
    {y : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext y n)) (ha : scActive y = true)
    (hnr : refillReady σ.curTime (refillHd y) = true → y.scPeriod ≠ 0 →
      ∀ u ∈ σ.releaseQueue, ∀ x, σ.kheap u = some (.tcb x) → x.tcbSchedContext ≠ some p) {r : Unit}
    (hm : (r, σ') ∈ (refillUnblockCheck (Z := Unit) p σ).1) : ScInvA m σ' ∧ RdExA σ' p0 := by
  have hne : y.scRefills ≠ [] := hI.ne hk ha
  rcases unblock_resultA hk hne hm with rfl | ⟨z, rfl, hzR, hzt, hzy, hper, hrdy⟩
  · exact ⟨hI, hR⟩
  have hkp : ∀ q, q ≠ p → (updKSc { σ with reprogramTimer := true } p (.schedContext z n)).kheap q = σ.kheap q :=
    fun q hq => by simp [updKSc, hq]
  have hkz : (updKSc { σ with reprogramTimer := true } p (.schedContext z n)).kheap p = some (.schedContext z n) :=
    updKSc_same _ _ _
  have hzact : scActive z = scActive y := by rw [hzy]
  have hzper : z.scPeriod = y.scPeriod := by rw [hzy]
  have hzOK : RefOKA z := hzR (hI.refills p y n hk ha hper)
  have back : ∀ q o, (updKSc { σ with reprogramTimer := true } p (.schedContext z n)).kheap q = some o →
      (∀ w k, o ≠ .schedContext w k) → σ.kheap q = some o := fun q o hq ho => by
    by_cases e : q = p
    · subst e; rw [hkz] at hq; cases hq; exact absurd rfl (ho z n)
    · rw [hkp q e] at hq; exact hq
  have hnr' := hnr hrdy hper
  have hRQ := hI.relKeep (σ' := updKSc { σ with reprogramTimer := true } p (.schedContext z n)) rfl
    (fun u _ x hx => ⟨x, by rw [hkp u (fun e => by rw [e, hk] at hx; cases hx)]; exact hx, rfl⟩)
    (fun u hu x q hx hq => hkp q (fun e => hnr' u hu x hx (e ▸ hq)))
  refine ⟨⟨fun q w k hw => ?_, fun q w k hw => ?_, fun q x hx => ?_, fun q x hx => ?_, hRQ.1, hRQ.2,
    fun u x q hx hq => ?_, fun u x q hx hq => hI.tcbScNotIdle u x q (back u _ hx (fun _ _ h => by cases h)) hq⟩,
    fun u x hu hx hc => ?_⟩
  · by_cases e : q = p
    · subst e; rw [hkz] at hw; cases hw; intro _ _; exact hzOK
    · rw [hkp q e] at hw; exact hI.refills q w k hw
  · by_cases e : q = p
    · subst e; rw [hkz] at hw; cases hw; intro _ hp0; exact absurd (hzper.symm.trans hp0) hper
    · rw [hkp q e] at hw; exact hI.rr q w k hw
  · exact hI.ntfnIdle q x (back q _ hx (fun _ _ h => by cases h))
  · exact hI.ntfnIdleOf q x (back q _ hx (fun _ _ h => by cases h))
  · have hx0 := back u _ hx (fun _ _ h => by cases h)
    obtain ⟨w, k, hw, hb⟩ := hI.back u x q hx0 hq
    by_cases e : q = p
    · subst e; rw [hk] at hw; cases hw
      exact ⟨z, n, hkz, by rw [hzy]; exact hb⟩
    · exact ⟨w, k, by rw [hkp q e]; exact hw, hb⟩
  · have hx0 := back u _ hx (fun _ _ h => by cases h)
    intro x' scp w k h1 h2 h3 h4 h5
    rw [hx] at h1; cases h1
    by_cases e : scp = p
    · subst e; rw [hkz] at h3; cases h3
      exact ⟨ready_nowA _ _ hzt, sufficient_of_refOKA hzOK⟩
    · rw [hkp scp e] at h3
      exact hR u x hu hx0 hc x scp w k hx0 h2 h3 h4 h5


/-- **`refill_unblock_check` changes only the refills of an SC** (the other SC fields, hence `scReplies`,
`scYieldFrom`, `scRefillMax`, are kept). -/
def ScRefOnlyA (σ σ' : State Unit) : Prop :=
  ∀ q y n, σ.kheap q = some (.schedContext y n) →
    ∃ y', σ'.kheap q = some (.schedContext y' n) ∧ y' = { y with scRefills := y'.scRefills }

theorem ScRefOnlyA.refl (σ : State Unit) : ScRefOnlyA σ σ := fun _ y _ h => ⟨y, h, rfl⟩

theorem unblockRefOnlyA {σ σ' : State Unit} {p : ObjRef} {y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) (hne : y.scRefills ≠ []) {r : Unit}
    (hm : (r, σ') ∈ (refillUnblockCheck (Z := Unit) p σ).1) : ScRefOnlyA σ σ' := by
  rcases unblock_resultA hk hne hm with rfl | ⟨z, rfl, -, -, hzy, -, -⟩
  · exact ScRefOnlyA.refl _
  · intro q w k hq
    by_cases e : q = p
    · subst e
      rw [hk] at hq
      cases hq
      exact ⟨z, updKSc_same _ _ _, hzy⟩
    · exact ⟨w, by simpa [updKSc, e] using hq, rfl⟩

end Spec

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem SchedSRB.rebuildSB {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    {p0 : Fl4SpecA64.ObjRef} (H : SchedSRB st Z m κ s σ p0) {Q' : U64 → U64 → List U64}
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hnode : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 120 → o.val % 8 = 0 → o.val ≠ 16 → o.val ≠ 56 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o))
    (hglob : ∀ K : U64, (K = 8#u64 ∨ K = 16#u64) → L.mem s' (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K))
    (htf : ∀ t ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64 ∨ K = 3464#u64) →
      L.mem s' (wa t K) = L.mem s (wa t K))
    (hscS : ScStateRelA st Z.C m s' σ') (hscP : ScPlacedA Z.th (L.ksb s) Z.C m σ')
    (htcb : ∀ t ∈ Z.T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) → ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧
      y.tcbSchedContext = x.tcbSchedContext ∧ y.tcbDomain = x.tcbDomain ∧ y.tcbPriority = x.tcbPriority)
    (hfix : SFixA σ { σ' with reprogramTimer := σ.reprogramTimer })
    (hrepr : σ'.reprogramTimer = decide (L.mem s' (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ≠ 0#u64))
    (hact : σ'.schedulerAction = actOfA (L.mem s' (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)))
    (hactOn : ∀ u, σ'.schedulerAction = .switchThread (specPtr u) → u ∈ Z.T ∧ L.mem s (affA u) = L.cpu s)
    (hrd : RdExA σ' p0) (hinv : ScInvA m σ')
    (hcore : SchedCoreA st Z.T Z.Cs s' Q' Z.R)
    (hrq : ∀ p : U64, p.val < 256 → σ'.readyQueues 0 (BitVec.ofNat 8 p.val) = (Q' (L.cpu s) p).map specPtr)
    (hrqd : ∀ d p, d ≠ 0 → σ'.readyQueues d p = [])
    (hrel : σ'.releaseQueue = σ.releaseQueue) (hrun : RunQA σ')
    (hscCore : ∀ c ∈ Z.C, L.mem s' (scCoreA c) = L.mem s (scCoreA c)) :
    SchedSRB st { Z with Q := Q' } m κ s' σ' p0 :=
  ⟨H.toSchedSRN.rebuildSC hks hcpu hnode hglob htf hscS hscP htcb hfix hrepr hact hactOn
    hinv hcore hrq hrqd hrel hrun hscCore, hrd⟩

/-- **`unblock_check` on `SchedSRB`** (ruling 23:14Z gen-5 item 1; gen 4's `unblock_check_refinesA` lifted): the
single outcome of `refill_unblock_check`, `SchedSRA` after, the frame `UnbFrA`. -/
theorem SchedSRB.unblock_checkB {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    {p0 : Fl4SpecA64.ObjRef} (H : SchedSRB st Z m κ s σ p0) {sc : U64} (hc : sc ∈ Z.C) {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) (ha : Fl4SpecA64.scActive x = true)
    (hnr : Fl4SpecA64.refillReady σ.curTime (Fl4SpecA64.refillHd x) = true → x.scPeriod ≠ 0 →
      ∀ u ∈ σ.releaseQueue, ∀ y, σ.kheap u = some (.tcb y) → y.tcbSchedContext ≠ some (scNameA m sc)) :
    sporadic.unblock_check st s sc ⦃ s' => ∃ σ', Fl4SpecA64.refillUnblockCheck (Z := Unit) (scNameA m sc) σ =
      ({((), σ')}, False) ∧ SchedSRB st Z m κ s' σ' p0 ∧ UnbFrA (st := st) Z m s s' σ σ' ∧ ScRefOnlyA σ σ' ⦄ := by
  obtain ⟨hal, hout⟩ := H.reprA
  refine WP.spec_mono (unblock_check_refinesA H.scr H.scp hc hk ha H.sch.time hal hout) ?_
  rintro s' ⟨σ', hsp, hS, hP, hw, hcc, ⟨e1, e2⟩ | ⟨y, -, rfl, hrep⟩⟩
  · rw [e1] at hsp; rw [e2]; exact ⟨σ, hsp, H, UnbFrA.refl Z m s σ, ScRefOnlyA.refl σ⟩
  obtain ⟨hI', hR'⟩ := unblock_invB H.inv H.rdEx hk ha hnr (r := ()) (by rw [hsp]; exact Set.mem_singleton _)
  have hw' : WritesIn st s s' (fun b => ScFootA Z.C m σ b ∨ b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) :=
    hw.mono fun b hb => hb.imp (fun h => ⟨sc, hc, x, n, hk, h⟩) id
  have hr56 : layout.node.REPROGRAM.val = 56 := by unfold layout.node.REPROGRAM; rfl
  obtain ⟨nK, gK, tK⟩ := H.keepW hw' (by rw [hr56]; omega) (fun b hb => hb)
  have hne : ∀ q o, σ.kheap q = some o → (∀ y n, o ≠ .schedContext y n) → q ≠ scNameA m sc :=
    fun q o hq ho e => by rw [e, hk] at hq; cases hq; exact ho x n rfl
  have hobj : ∀ q o, σ.kheap q = some o → (∀ y n, o ≠ .schedContext y n) →
      (({ updKSc σ (scNameA m sc) (.schedContext y n) with reprogramTimer := true } :
        Fl4SpecA64.State Unit)).kheap q = some o :=
    fun q o hq ho => by simp [updKSc, hne q o hq ho, hq]
  have tw : ∀ t ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64 ∨ K = 3464#u64 ∨ K = 3592#u64 ∨
      K = 3480#u64 ∨ K = 3488#u64) → L.mem s' (wa t K) = L.mem s (wa t K) := fun t ht K hK =>
    tK t ht K (by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hcore : SchedCoreA st Z.T Z.Cs s' Z.Q Z.R :=
    H.core.agree hw.1 (fun u hu => ⟨tw u hu 3480#u64 (by simp), tw u hu 3488#u64 (by simp)⟩)
      (fun c hc o h1 h2 h3 => nK c hc o h1 h2 (by rw [hr56]; omega)) (fun u hu => tw u hu 3592#u64 (by simp))
      (fun u hu => tw u hu 3520#u64 (by simp)) (fun u hu => tw u hu 3448#u64 (by simp))
  have hkt : ∀ q u, σ.kheap q = some (.tcb u) →
      (({ updKSc σ (scNameA m sc) (.schedContext y n) with reprogramTimer := true } :
        Fl4SpecA64.State Unit)).kheap q = some (.tcb u) := fun q u hq => hobj q _ hq (fun _ _ h => by cases h)
  refine ⟨_, hsp, ?_, ⟨hw', hobj, rfl, rfl, rfl, rfl, rfl, SSzA.of_upd hk rfl⟩,
    unblockRefOnlyA hk (H.inv.ne hk ha) (r := ()) (by rw [hsp]; exact Set.mem_singleton _)⟩
  refine H.rebuildSB (Q' := Z.Q) hw.1 hw.2.1 (fun c hc o h1 h2 h3 h4 => nK c hc o (by omega) h2 (by rw [hr56]; exact h4))
    (fun K hK => gK K (by rcases hK with rfl | rfl <;> simp) (by rcases hK with rfl | rfl <;> simp))
    (fun t ht K hK => tw t ht K (by rcases hK with h | h | h | h <;> simp [h])) hS hP
    (fun t ht u hu => ⟨u, hkt _ u hu, rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by show true = _; rw [hrep]; simp)
    (by
      show σ.schedulerAction = _
      rw [nK _ H.sch.cpuCs layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.SCHED_ACTION]) (by rw [hr56]; simp [layout.node.SCHED_ACTION])]
      exact H.sch.act)
    H.actOn hR' hI' hcore (fun p hp => H.rest.rq p hp) H.rest.rqDom rfl
    ⟨fun d p u hu => let ⟨w, h1, h2⟩ := H.run.1 d p u hu; ⟨w, hkt _ w h1, h2⟩,
      fun u hu => let ⟨w, h1, h2⟩ := H.run.2 u hu; ⟨w, hkt _ w h1, h2⟩⟩
    (fun c' hc' => by
      by_cases e : c' = sc
      · rw [e]; exact hcc
      obtain ⟨y', k, hky, hy⟩ := H.scr.sc c' hc'
      have h16 := hy.hdr (K := 16#u64) (by simp) (by simp)
      have hcE : scCoreA c' = scWA c' 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
      refine hw.mem_eq (H.scCoreFoot hc').1 (fun hb => hb.elim (fun ho => ?_) (fun eb => ?_))
      · rw [hcE] at ho; exact H.scp.disj c' hc' sc hc e y' k x n hky hk _ (hy.in_obj h16.2) ho
      · exact hout _ (H.scCoreFoot hc').2 (by rw [eb]))


theorem SchedSRB.curScWB {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    {p0 : Fl4SpecA64.ObjRef} (H : SchedSRB st Z m κ s σ p0) :
    σ.curSc = scNameA m (L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_SC)) := by
  rw [← H.sch.csc, H.sch.core]; exact H.sch.curScOfW _ H.sch.cpuCs

/-- **`unblock_sporadic` on `SchedSRB`** (x86 `unblock_sporadic_refines`; module docstring). -/
theorem unblock_sporadic_SRB {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    {p0 : Fl4SpecA64.ObjRef} (H : SchedSRB st Z m κ s σ p0) {t : U64} (ht : t ∈ Z.T) (asst : Bool)
    (hrq : specPtr t ∈ σ.releaseQueue → ∀ y n, σ.kheap (scNameA m (L.mem s (scA t))) = some (.schedContext y n) →
      Fl4SpecA64.refillReady σ.curTime (Fl4SpecA64.refillHd y) = false) :
    notification.unblock_sporadic st s t ⦃ s' => ∃ σ',
      Fl4SpecA64.ifCondRefillUnblockCheck (Z := Unit) (optScA m (L.mem s (scA t))) (some false) (some asst) σ =
        ({((), σ')}, False) ∧ SchedSRB st Z m κ s' σ' p0 ∧ UnbFrA (st := st) Z m s s' σ σ' ∧ ScRefOnlyA σ σ' ⦄ := by
  unfold notification.unblock_sporadic
  refine WP.spec_bind (obj.Tcb.sc.spec s t) ?_
  rintro i rfl
  rw [sc_sporadic_eq]
  simp only [bind_ok]
  by_cases h0 : L.mem s (scA t) = 0#u64
  · rw [if_pos h0]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨σ, ?_, H, UnbFrA.refl Z m s σ, ScRefOnlyA.refl σ⟩
    rw [h0, show optScA m 0#u64 = none by simp [optScA]]; rfl
  rw [if_neg h0]
  have hscC := H.rest.scMem t ht h0
  obtain ⟨x, n, hk, hx⟩ := H.scr.sc _ hscC
  have hopt : optScA m (L.mem s (scA t)) = some (scNameA m (L.mem s (scA t))) := by
    unfold optScA; rw [if_neg h0]; rfl
  rw [hopt, ifCond_eqA hk asst]
  have esp : sporA (L.mem s (scA t)) = scWA (L.mem s (scA t)) 64#u64 := by
    unfold sporA scWA layout.sc.SPORADIC; rfl
  rw [esp]
  by_cases hsp : L.mem s (scWA (L.mem s (scA t)) 64#u64) ≠ 0#u64
  · have hb : (L.mem s (scWA (L.mem s (scA t)) 64#u64) != 0#u64) = true := by simpa using hsp
    rw [hb]
    simp only [↓reduceIte]
    refine WP.spec_bind (sched.cur_sc.spec s) ?_
    rintro s1 rfl
    rw [sc_ne_eqA]
    simp only [bind_ok]
    have hxs : x.scSporadic = true := by rw [hx.sporadic]; simpa using hsp
    by_cases e : L.mem s (scA t) = L.mem s (L.nodeA s layout.node.CUR_SC)
    · rw [decide_eq_false (fun h => h e)]
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨σ, ?_, H, UnbFrA.refl Z m s σ, ScRefOnlyA.refl σ⟩
      rw [if_neg (fun h => h.2 (by rw [H.curScWB]; exact congrArg (scNameA m) e))]
    · rw [decide_eq_true e]
      simp only [↓reduceIte]
      have ha : Fl4SpecA64.scActive x = true := by
        have h1 := hx.spor hsp
        rw [hx.max] at h1
        simp [Fl4SpecA64.scActive, Fl4SpecA64.activeSc]; omega
      have hnr : Fl4SpecA64.refillReady σ.curTime (Fl4SpecA64.refillHd x) = true → x.scPeriod ≠ 0 →
          ∀ u ∈ σ.releaseQueue, ∀ y, σ.kheap u = some (.tcb y) →
            y.tcbSchedContext ≠ some (scNameA m (L.mem s (scA t))) := by
        intro hrd _ u hu y hy hys
        obtain ⟨xt, hkt, hsct⟩ := H.sch.tcb t ht
        obtain ⟨w1, k1, hw1, hb1⟩ := H.inv.back u y _ hy hys
        obtain ⟨w2, k2, hw2, hb2⟩ := H.inv.back _ xt _ hkt (hsct.trans hopt)
        rw [hw1] at hw2; cases hw2
        rw [hb1] at hb2; cases hb2
        rw [hrq hu x n hk] at hrd; cases hrd
      refine WP.spec_mono (H.unblock_checkB hscC hk ha hnr) ?_
      rintro s' ⟨σ', h1, H', F, G⟩
      refine ⟨σ', ?_, H', F, G⟩
      rw [if_pos ⟨hxs, fun h => e (H.scp.inj _ hscC _ H.cscC (h.trans H.curScWB))⟩, h1]
  · have hb : (L.mem s (scWA (L.mem s (scA t)) 64#u64) != 0#u64) = false := by rw [not_not.1 hsp]; simp
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨σ, ?_, H, UnbFrA.refl Z m s σ, ScRefOnlyA.refl σ⟩
    rw [if_neg (fun h => by rw [hx.sporadic] at h; exact hsp (by simpa using h.1))]


end

end

end Fl4ProofsA64.P3.Sched
