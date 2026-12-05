/-
P3 (AArch64): `schedcontext::cancel_yield_to` from the relaxed relation `SchedSRB … p0`.

Rust `sched::suspend` runs `cancel_yield_to` after `dequeue` / `release_remove`, where only
`released_ipc_queues` except at the suspended TCB holds.

* `SchedSRB.scObjBA`, `yield_pair_wordsBA`: the `SchedSRB` forms of `SchedSRA.scObjA` and
  `yield_pair_wordsA` (the `RdA` field becomes `RdExA … p0`).
* **`cancel_yield_to_refinesB`**: `cancel_yield_to_refinesA` over `SchedSRB … p0`.

No named premise.
-/
import Fl4ProofsA64.P3.ScCancelYieldA
import Fl4ProofsA64.P3.ScConsA
import Fl4ProofsA64.P3.TcbInactiveExA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64 Fl4Spec

noncomputable section
local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `SchedSRA.scObjA` from the relaxed relation at `p0`. -/
theorem SchedSRB.scObjBA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ : Fl4SpecA64.State Unit} {p0 : Fl4SpecA64.ObjRef} (H : SchedSRB st Z m κ s σ p0) {sc : U64} (hc : sc ∈ Z.C)
    {x x' : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (hw : WritesIn st s s' (ScObjA sc n)) (hx' : ScRelWA st (IdleScA m sc) s' sc x' n)
    (e1 : x'.scRefills = x.scRefills) (e2 : x'.scRefillMax = x.scRefillMax) (e3 : x'.scPeriod = x.scPeriod)
    (e4 : x'.scTcb = x.scTcb) (hcc : L.mem s' (scCoreA sc) = L.mem s (scCoreA sc)) :
    SchedSRB st Z m κ s' (updKSc σ (scNameA m sc) (.schedContext x' n)) p0 := by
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
  have hact' : Fl4SpecA64.scActive x' = Fl4SpecA64.scActive x := by
    simp [Fl4SpecA64.scActive, Fl4SpecA64.activeSc, e2]
  have hhd : Fl4SpecA64.refillHd x' = Fl4SpecA64.refillHd x := by simp [Fl4SpecA64.refillHd, e1]
  -- `specRtA` of a TCB bound to an active SC
  have hrt : ∀ u xu p y k, σ.kheap u = some (.tcb xu) → xu.tcbSchedContext = some p →
      σ.kheap p = some (.schedContext y k) → Fl4SpecA64.scActive y = true → specRtA σ' u = specRtA σ u := by
    intro u xu p y k hu hp hy ha
    have hne0 := H.inv.ne hy ha
    rw [specRtA_of hu hp hy hne0]
    by_cases e : p = scNameA m sc
    · subst e; rw [hk] at hy; cases hy
      rw [specRtA_of (hkt _ _ hu) hp hkN' (by rw [e1]; exact hne0), hhd]
    · rw [specRtA_of (hkt _ _ hu) hp (by simpa [σ', updKSc, e] using hy) hne0]
  have hinv : ScInvA m σ' := by
    refine ⟨fun p y k hy ha hp => ?_, fun p y k hy ha hp => ?_, fun q z hz => H.inv.ntfnIdle q z ?_,
      fun q z hz => H.inv.ntfnIdleOf q z ?_, fun u hu => ?_, ?_, fun u xu p hu hp => ?_,
      fun u xu p hu hp => H.inv.tcbScNotIdle u xu p (hkt' _ _ hu) hp⟩
    · rcases hSC p y k hy with h | ⟨-, ey, -⟩
      · exact H.inv.refills p y k h ha hp
      · rw [ey] at ha hp ⊢
        have := H.inv.refills _ x n hk (by rw [← hact']; exact ha) (by rw [← e3]; exact hp)
        unfold RefOKA at this ⊢; rw [e1, hhd]; exact this
    · rcases hSC p y k hy with h | ⟨ep, ey, -⟩
      · exact H.inv.rr p y k h ha hp
      · subst ep; rw [ey] at ha hp ⊢
        have := H.inv.rr _ x n hk (by rw [← hact']; exact ha) (by rw [← e3]; exact hp)
        unfold RRokA at this ⊢; rw [e1, hhd]; exact this
    · by_cases e : q = scNameA m sc
      · rw [e] at hz; simp [σ', updKSc] at hz
      · simpa [σ', updKSc, e] using hz
    · by_cases e : q = scNameA m sc
      · rw [e] at hz; simp [σ', updKSc] at hz
      · simpa [σ', updKSc, e] using hz
    · obtain ⟨xu, p, y, k, h1, h2, h3, h4⟩ := H.inv.relSc u hu
      by_cases e : p = scNameA m sc
      · rw [e, hk] at h3; cases h3
        exact ⟨xu, p, x', n, hkt _ _ h1, h2, by rw [e]; exact hkN', by rw [hact']; exact h4⟩
      · exact ⟨xu, p, y, k, hkt _ _ h1, h2, by simpa [σ', updKSc, e] using h3, h4⟩
    · show σ.releaseQueue.Pairwise _
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) H.inv.sorted
      obtain ⟨xa, pa, ya, ka, a1, a2, a3, a4⟩ := H.inv.relSc a ha
      obtain ⟨xb, pb, yb, kb, b1, b2, b3, b4⟩ := H.inv.relSc b hb
      rw [hrt a xa pa ya ka a1 a2 a3 a4, hrt b xb pb yb kb b1 b2 b3 b4]; exact hab
    · obtain ⟨y, k, hy, hyu⟩ := H.inv.back u xu p (hkt' _ _ hu) hp
      by_cases e : p = scNameA m sc
      · subst e; rw [hk] at hy; cases hy
        exact ⟨x', n, by simp [σ', updKSc], by rw [e4]; exact hyu⟩
      · exact ⟨y, k, by simpa [σ', updKSc, e] using hy, hyu⟩
  have hrd : RdExA σ' p0 := by
    intro u xu hnp hu hc x0 scp y k h1 h2 h3 h4 h5
    have hu0 := hkt' _ _ hu
    have h10 := hkt' _ _ h1
    by_cases e : scp = scNameA m sc
    · rw [e, hkN'] at h3; cases h3
      have := H.rdEx u xu hnp hu0 hc x0 _ x n h10 (by rw [h2, e]) hk (by rw [← hact']; exact h4) h5
      unfold releasedSc at this ⊢; rw [hhd]; exact this
    · exact H.rdEx u xu hnp hu0 hc x0 scp y k h10 h2 (by simpa [σ', updKSc, e] using h3) h4 h5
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
  refine ⟨H.toSchedSRN.rebuildSC (Q' := Z.Q) hw.1 hw.2.1 (fun c hc o h1 h2 h3 h4 => nK c hc o (by omega) h2 (by rw [hr56]; exact h4))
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
    H.actOn hinv hcore (fun p hp => H.rest.rq p hp) H.rest.rqDom rfl
    ⟨fun d p u hu => let ⟨w, h1, h2⟩ := H.run.1 d p u hu; ⟨w, hkt _ w h1, h2⟩,
      fun u hu => let ⟨w, h1, h2⟩ := H.run.2 u hu; ⟨w, hkt _ w h1, h2⟩⟩
    (fun c' hc' => by
      by_cases e : c' = sc
      · rw [e]; exact hcc
      obtain ⟨y', k, hky, hy⟩ := H.scr.sc c' hc'
      have h16 := hy.hdr (K := 16#u64) (by simp) (by simp)
      have hcE : scCoreA c' = scWA c' 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
      refine hw.mem_eq (H.scCoreFoot hc').1 (fun ho => ?_)
      rw [hcE] at ho; exact H.scp.disj c' hc' sc hc e y' k x n hky hk _ (hy.in_obj h16.2) ho), hrd⟩

private theorem scRel_set_yieldBA {ii : Prop} {s : S} {sc : U64} {xs : SchedContext} {ns : Nat}
    (h : ScRelWA st ii s sc xs ns) (v : U64) :
    let s' := L.wr s (scWA sc 56#u64) v
    ScRelWA st ii s' sc { xs with scYieldFrom := optRefS v } ns ∧ WritesIn st s s' (ScObjA sc ns) ∧ L.mem s' (scCoreA sc) = L.mem s (scCoreA sc) := by
  intro s'
  obtain ⟨hR, hp, hm, hw, hwr, hf⟩ := h.wr_hdr (K := 56#u64) (by simp [HdrKA]) v
  have keep : ∀ k : U64, k.val < 96 → k.val % 8 = 0 → k.val ≠ 56 →
      L.mem s' (scWA sc k) = L.mem s (scWA sc k) :=
    fun k h1 h2 h3 => hw k h1 h2 (fun e => h3 (by subst e; simp))
  refine ⟨⟨h.pl, by rw [hp]; exact h.period, by rw [keep 8#u64 (by simp) (by simp) (by simp)]; exact h.consumed,
    by rw [keep 24#u64 (by simp) (by simp) (by simp)]; exact h.tcb,
    by rw [keep 32#u64 (by simp) (by simp) (by simp)]; exact h.reply, by rw [keep 40#u64 (by simp) (by simp) (by simp)]; exact h.ntfn,
    by rw [keep 48#u64 (by simp) (by simp) (by simp)]; exact h.badge,
    by rw [hwr],
    by rw [keep 64#u64 (by simp) (by simp) (by simp)]; exact h.sporadic,
    fun h0 => by rw [hm]; exact h.spor (by rwa [keep 64#u64 (by simp) (by simp) (by simp)] at h0),
    fun h0 => by rw [hm]; exact h.idle h0, by rw [hm]; exact h.max, fun ha => ?_⟩, hf, ?_⟩
  swap
  · rw [show scCoreA sc = scWA sc 16#u64 by unfold scCoreA scWA layout.sc.CORE; rfl]
    exact hw 16#u64 (by decide) (by decide) (by decide)
  have ha' : (L.rmax s sc).val ≠ 0 := by rwa [hm] at ha
  have h1 := h.act ha'
  exact ⟨(hR ha').1, by rw [hp]; exact h1.period,
    by rw [keep 8#u64 (by simp) (by simp) (by simp)]; exact h1.consumed,
    by rw [keep 24#u64 (by simp) (by simp) (by simp)]; exact h1.tcb,
    by rw [keep 32#u64 (by simp) (by simp) (by simp)]; exact h1.reply, by rw [keep 40#u64 (by simp) (by simp) (by simp)]; exact h1.ntfn,
    by rw [keep 48#u64 (by simp) (by simp) (by simp)]; exact h1.badge,
    by rw [hwr],
    by rw [keep 64#u64 (by simp) (by simp) (by simp)]; exact h1.sporadic,
    by rw [hm]; exact h1.max, by rw [(hR ha').2]; exact h1.refills⟩

private theorem yieldPairRelBA {T C : Set U64} {m : McState} {s s' : S} {σ : State Unit}
    (Y : YieldRelA T C m (L.mem s) σ) {sc t : U64} (hc : sc ∈ C) (ht : t ∈ T)
    (nonzero : ∀ c ∈ C, c ≠ 0#u64) {x : Tcb} {y : SchedContext} {n : Nat}
    (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hs : σ.kheap (scNameA m sc) = some (.schedContext y n))
    (hi : ∀ c ∈ C, scNameA m c = scNameA m sc → c = sc)
    (old : (L.mem s (yieldA t) = sc ∧ y.scYieldFrom = some (specPtr t)) ∨
      (L.mem s (yieldA t) = 0#u64 ∧ y.scYieldFrom = none))
    (link : Bool) (hm : L.mem s' (yieldA t) = if link then sc else 0#u64)
    (keep : ∀ u ∈ T, u ≠ t → L.mem s' (yieldA u) = L.mem s (yieldA u)) :
    YieldRelA T C m (L.mem s') (yieldPairStA σ (scNameA m sc) (specPtr t) x y n link) := by
  have hc0 := nonzero sc hc
  let p := scNameA m sc
  let q := specPtr t
  let z := {x with tcbYieldTo := if link then some p else none}
  let w := {y with scYieldFrom := if link then some q else none}
  let σ' := yieldPairStA σ p q x y n link
  change σ.kheap p = some (.schedContext y n) at hs
  change σ.kheap q = some (.tcb x) at hk
  have epq : p ≠ q := by intro e; rw [e, hk] at hs; cases hs
  have hq : σ'.kheap q = some (.tcb z) := updKSc_same _ _ _
  have hp : σ'.kheap p = some (.schedContext w n) := by
    simp [σ', yieldPairStA, Function.update_of_ne epq, w]
  have far : ∀ a, a ≠ p → a ≠ q → σ'.kheap a = σ.kheap a := by
    intro a ap aq
    simp [σ', yieldPairStA, Function.update_of_ne ap, Function.update_of_ne aq]
  have othTCB {u a : _} (h : σ.kheap (specPtr u) = some (.tcb a)) :
      specPtr u ≠ p := by intro e; rw [e, hs] at h; cases h
  have othSC {c v k : _} (h : σ.kheap (scNameA m c) = some (.schedContext v k)) :
      scNameA m c ≠ q := by intro e; rw [e, hk] at h; cases h
  have handsOff {u : U64} (hu : u ∈ T) (hne : u ≠ t) : L.mem s (yieldA u) ≠ sc := by
    intro e
    obtain ⟨_, v, k, h, hlink⟩ := Y.toSc u hu (by rw [e]; exact hc0)
    rw [e, hs] at h
    cases h
    rcases old with ⟨_, h'⟩ | ⟨_, h'⟩
    · rw [h'] at hlink
      exact hne (specPtr_inj (Option.some.inj hlink).symm)
    · rw [h'] at hlink
      cases hlink
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    by_cases e : u = t
    · subst u
      refine ⟨z, hq, ?_⟩
      rw [hm]
      cases link <;> simp [z, p, optScA, hc0, scNameA_eq]
    · obtain ⟨a, ha, he⟩ := Y.tcb u hu
      rw [keep u hu e]
      exact ⟨a, (far _ (othTCB ha) (fun h => e (specPtr_inj h))).trans ha, he⟩
  · intro u hu h0
    by_cases e : u = t
    · subst u
      rw [hm] at h0 ⊢
      cases link
      · exact (h0 rfl).elim
      · exact ⟨hc, w, n, hp, rfl⟩
    · rw [keep u hu e] at h0 ⊢
      obtain ⟨hd, v, k, hv, hy⟩ := Y.toSc u hu h0
      exact ⟨hd, v, k, (far _ (fun h => handsOff hu e (hi _ hd h)) (othSC hv)).trans hv, hy⟩
  · intro c cd v k hv a ha
    by_cases e : c = sc
    · subst c
      rw [hp] at hv
      cases hv
      cases link
      · cases ha
      · exact ⟨t, ht, Option.some.inj ha, hm⟩
    · have qp : scNameA m c ≠ p := fun h => e (hi _ cd h)
      have qq : scNameA m c ≠ q := by
        intro h
        rw [h, hq] at hv
        cases hv
      obtain ⟨u, hu, hu_a, hu_c⟩ := Y.frm c cd v k ((far _ qp qq).symm.trans hv) a ha
      have hut : u ≠ t := by
        intro eq
        subst u
        rcases old with ⟨h, _⟩ | ⟨h, _⟩
        · exact e (hu_c.symm.trans h)
        · exact nonzero c cd (hu_c.symm.trans h)
      exact ⟨u, hu, hu_a, (keep u hu hut).trans hu_c⟩

/-- `yield_pair_wordsA` from the relaxed relation at `p0`. -/
theorem yield_pair_wordsBA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {p0 : ObjRef} (H : SchedSRB st Z m κ s σ p0) (hst : StEqA Z.T (L.mem s) σ)
    (M : McpRelA Z.T m (L.mem s) σ) (Y : YieldRelA Z.T Z.C m (L.mem s) σ)
    {sc t : U64} (hc : sc ∈ Z.C) (ht : t ∈ Z.T) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    {x : Tcb} {y : SchedContext} {n : Nat}
    (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hs : σ.kheap (scNameA m sc) = some (.schedContext y n))
    (old : (L.mem s (yieldA t) = sc ∧ y.scYieldFrom = some (specPtr t)) ∨
      (L.mem s (yieldA t) = 0#u64 ∧ y.scYieldFrom = none)) (link : Bool) :
    let s' := L.wr (L.wr s (scYieldFromA sc) (if link then t else 0#u64))
      (yieldA t) (if link then sc else 0#u64)
    let σ' := yieldPairStA σ (scNameA m sc) (specPtr t) x y n link
    SchedSRB st Z m κ s' σ' p0 ∧ StEqA Z.T (L.mem s') σ' ∧
    McpRelA Z.T m (L.mem s') σ' ∧ YieldRelA Z.T Z.C m (L.mem s') σ' ∧
    SSzA σ σ' ∧ WritesIn st s s' (fun b => MWrA (st := st) Z m σ s b ∨ b = yieldA t) := by
  intro s' σ'
  let p := scNameA m sc
  let q := specPtr t
  let v := if link then t else 0#u64
  let u := if link then sc else 0#u64
  let y' := {y with scYieldFrom := if link then some q else none}
  let x' := {x with tcbYieldTo := if link then some p else none}
  let s1 := L.wr s (scYieldFromA sc) v
  let σ1 := updKSc σ p (.schedContext y' n)
  obtain ⟨y0, n0, hy0, hr⟩ := H.scr.sc sc hc
  rw [hs] at hy0
  cases hy0
  change σ.kheap p = some (.schedContext y n) at hs
  change σ.kheap q = some (.tcb x) at hk
  have hne : q ≠ p := fun e => by rw [e, hs] at hk; cases hk
  have ht0 : t ≠ 0#u64 := fun e => (H.core.tcbs t ht).ne0 (by rw [e]; rfl)
  have hopt : optRefS v = y'.scYieldFrom := by
    cases link
    · exact optRefS_zero
    · exact optRefS_ne ht0
  obtain ⟨hr', hw1, hco⟩ := scRel_set_yieldBA hr v
  have haddr : scYieldFromA sc = scWA sc 56#u64 := by unfold scYieldFromA scWA layout.sc.YIELD_FROM; rfl
  rw [← haddr] at hr' hw1 hco
  rw [hopt] at hr'
  change ScRelWA st (IdleScA m sc) s1 sc y' n at hr'
  have H1 : SchedSRB st Z m κ s1 σ1 p0 := H.scObjBA hc hs hw1 hr' rfl rfl rfl rfl hco
  have hk1 : σ1.kheap q = some (.tcb x) := by
    simpa [σ1, Function.update_of_ne hne] using hk
  have step := yieldTcbStepA (z := x') hk1 rfl rfl rfl rfl rfl
  have hw1' : WritesIn st s s1 (fun b => ScFootA Z.C m σ b ∨ b = L.nodeAt s (L.cpu s) 0#u64) :=
    hw1.mono fun b hb => Or.inl ⟨sc, hc, y, n, hs, hb⟩
  have keep1 := (H.keepW hw1' (by decide) (fun _ h => h)).2.2
  have htAddr := H1.core.tcbs t ht
  have hal : Aligned (yieldA t) := field_aligned htAddr (by decide) (by decide)
  have hw2 : WritesIn st s1 s' (· = yieldA t) := writesIn_wr hal
  have hrd1 : RdExA (updKSc σ1 q (.tcb x')) p0 := by
    intro w y hw hy hc
    by_cases e : w = q
    · subst e
      rw [updKSc_same] at hy
      cases hy
      exact (H1.rdEx _ x hw hk1 hc).step step.1 hk1
    · have hy0 : σ1.kheap w = some (.tcb y) := by rwa [updKSc_kheap, Function.update_of_ne e] at hy
      exact (H1.rdEx w y hw hy0 hc).step step.1 hy0
  have H' : SchedSRB st Z m κ s' σ' p0 :=
    H1.stableExBA hw2 (fun _ e => e ▸ yieldWordOffReadA H1.toSchedSRN ht) step.1
      (H1.run.step step.1 step.2) hrd1
  have keep2 {d K : U64} (hd : d ∈ Z.T) (hb : K.val < 4096) (ha : K.val % 8 = 0)
      (he : d = t → K.val ≠ 3472) : L.mem s' (wa d K) = L.mem s (wa d K) := by
    rw [hw2.mem_eq (field_aligned (H1.core.tcbs d hd) hb ha)]
    · exact keep1 d hd K (by omega) ha
    · exact field_ne (H1.core.tcbs d hd) htAddr hb (by decide) he
  have tcbFrames : ∀ d ∈ Z.T, ∀ z, σ.kheap (specPtr d) = some (.tcb z) →
      ∃ z', σ'.kheap (specPtr d) = some (.tcb z') ∧ z'.tcbState = z.tcbState ∧ z'.tcbMcpriority = z.tcbMcpriority ∧
        z'.tcbFlags = z.tcbFlags := by
    intro d hd z hz
    by_cases e : d = t
    · subst d
      rw [hk] at hz
      cases hz
      exact ⟨x', updKSc_same _ _ _, rfl, rfl, rfl⟩
    · have hn : specPtr d ≠ p := fun e' => by rw [e', hs] at hz; cases hz
      have hq : specPtr d ≠ q := fun e' => e (specPtr_inj e')
      refine ⟨z, ?_, rfl, rfl, rfl⟩
      change (updKSc σ1 q (.tcb x')).kheap (specPtr d) = _
      rw [updKSc_kheap, Function.update_of_ne hq]
      change (updKSc σ p (.schedContext y' n)).kheap (specPtr d) = _
      rwa [updKSc_kheap, Function.update_of_ne hn]
  refine ⟨H', ?_, ?_, ?_, ?_, (hw1.trans hw2).mono (fun b hb => hb.elim (fun hb => Or.inl (Or.inl ⟨sc, hc, y, n, hs, hb⟩)) Or.inr)⟩
  · intro d hd z hz
    obtain ⟨z0, hk0, -⟩ := H.sch.tcb d hd
    obtain ⟨z', hk', he, -⟩ := tcbFrames d hd z0 hk0
    rw [hz] at hk'
    cases hk'
    rw [he, stA_eq, keep2 hd (by decide) (by decide) (fun _ => by decide), ← stA_eq]
    exact hst d hd z0 hk0
  · intro d hd
    obtain ⟨z, hz, hm, hf⟩ := M d hd
    obtain ⟨z', hz', _, he, hfl⟩ := tcbFrames d hd z hz
    exact ⟨z', hz', by rw [he, mcpA, keep2 hd (by decide) (by decide) (fun _ => by decide), ← mcpA]; exact hm,
      fun g => (hf g).keep (by unfold flagsA; exact keep2 hd (by decide) (by decide) (fun _ => by decide)) hfl⟩
  · exact yieldPairRelBA Y hc ht hC0 hk hs (fun c h => H.scp.inj c h sc hc) old link
      (L.mem_wr_same hal) (fun d hd hd' => keep2 hd (by decide) (by decide) (fun h => (hd' h).elim))
  · intro d z k h
    have hq : d ≠ q := fun e => by rw [e, show σ'.kheap q = some (.tcb x') from updKSc_same _ _ _] at h; cases h
    change (updKSc σ1 q (.tcb x')).kheap d = _ at h
    rw [updKSc_kheap, Function.update_of_ne hq] at h
    by_cases ep : d = p
    · subst d
      rw [updKSc_same] at h
      cases h
      exact ⟨y, hs⟩
    · exact ⟨z, by simpa [σ1, Function.update_of_ne ep] using h⟩

end

private theorem yieldCancel_eqBA {σ : State Unit} {p q : ObjRef} {x : Tcb} {y : SchedContext} {n : Nat}
    (hk : σ.kheap q = some (.tcb x)) (hs : σ.kheap p = some (.schedContext y n))
    (ht : x.tcbYieldTo = some p) :
    schedContextCancelYieldTo (Z := Unit) q σ = ({((), yieldPairStA σ p q x y n false)}, False) := by
  have hne : q ≠ p := fun e => by rw [e, hs] at hk; cases hk
  unfold schedContextCancelYieldTo getTcbObjRef
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), ht]
  change (updateSchedContext p _ >>= _) σ = _
  rw [nd_bind_oneSc (updateSchedContext_eqA hs _)]
  exact threadSet_eqSc _ (by rwa [updKSc_kheap, Function.update_of_ne hne])

private theorem yieldCancel_noneBA {σ : State Unit} {q : ObjRef} {x : Tcb}
    (hk : σ.kheap q = some (.tcb x)) (ht : x.tcbYieldTo = none) :
    schedContextCancelYieldTo (Z := Unit) q σ = ({((), σ)}, False) := by
  unfold schedContextCancelYieldTo getTcbObjRef
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), ht]
  rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`cancel_yield_to` from the relaxed relation** (module docstring). -/
theorem cancel_yield_to_refinesB {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {p0 : ObjRef} (H : SchedSRB st Z m κ s σ p0) (hst : StEqA Z.T (L.mem s) σ)
    (M : McpRelA Z.T m (L.mem s) σ) (Y : YieldRelA Z.T Z.C m (L.mem s) σ) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    {t : U64} (ht : t ∈ Z.T) :
    schedcontext.cancel_yield_to st s t ⦃ s' => ∃ σ',
      schedContextCancelYieldTo (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
      SchedSRB st Z m κ s' σ' p0 ∧ StEqA Z.T (L.mem s') σ' ∧ McpRelA Z.T m (L.mem s') σ' ∧
      YieldRelA Z.T Z.C m (L.mem s') σ' ∧ SSzA σ σ' ∧
      σ'.curThread = σ.curThread ∧ σ'.releaseQueue = σ.releaseQueue ∧
      σ'.readyQueues = σ.readyQueues ∧ σ'.schedulerAction = σ.schedulerAction ∧
      (∀ u x, σ.kheap u = some (.tcb x) → ∃ x', σ'.kheap u = some (.tcb x') ∧
        x' = { x with tcbYieldTo := x'.tcbYieldTo }) ∧
      (∀ u o, σ.kheap u = some o → (∀ y n, o ≠ .schedContext y n) → (∀ x, o ≠ .tcb x) →
        σ'.kheap u = some o) ∧
      WritesIn st s s' (fun b => MWrA (st := st) Z m σ s b ∨ b = yieldA t) ∧
      σ'.machineState = σ.machineState ∧
      (∀ u y n, σ.kheap u = some (.schedContext y n) → ∃ y', σ'.kheap u = some (.schedContext y' n) ∧
        y' = { y with scYieldFrom := y'.scYieldFrom }) ⦄ := by
  have ht0 : t ≠ 0#u64 := fun e => (H.core.tcbs t ht).ne0 (by rw [e]; rfl)
  obtain ⟨x, hx, hxt⟩ := Y.tcb t ht
  unfold schedcontext.cancel_yield_to
  rw [eq_of_spec_fd (obj.Tcb.is_null.spec t), bind_ok, decide_eq_false ht0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [eq_of_spec_fd (obj.Tcb.yield_to.spec s t), bind_ok]
  by_cases h0 : L.mem s (yieldA t) = 0#u64
  · rw [h0]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    have hn : x.tcbYieldTo = none := by rw [hxt, h0]; simp [optScA]
    refine ⟨σ, yieldCancel_noneBA hx hn, H, hst, M, Y, SSzA.refl σ, rfl, rfl, rfl, rfl,
      fun u x hu => ⟨x, hu, (by cases x; rfl : x = { x with tcbYieldTo := x.tcbYieldTo })⟩, fun _ _ h _ _ => h, WritesIn.refl _ _,
      rfl, fun u y n h => ⟨y, h, (by cases y; rfl : y = { y with scYieldFrom := y.scYieldFrom })⟩⟩
  · obtain ⟨hc, y, n, hy, hyf⟩ := Y.toSc t ht h0
    let sc := L.mem s (yieldA t)
    have hcn := hC0 sc hc
    have hyt : x.tcbYieldTo = some (scNameA m sc) := by
      rw [hxt]; simp [optScA, h0, sc, scNameA_eq]
    rw [if_pos (bne_iff_ne.2 h0)]
    rw [eq_of_spec_fd (obj.Sc.set_yield_from.spec s sc _), bind_ok,
      eq_of_spec_fd (obj.Tcb.set_yield_to.spec _ t _), WP.spec_ok]
    obtain ⟨H3, S3, M3, Y3, hz3, W3⟩ := yield_pair_wordsBA H hst M Y hc ht hC0 hx hy (Or.inl ⟨rfl, hyf⟩) false
    have hne : specPtr t ≠ scNameA m sc := fun e => by rw [e, hy] at hx; cases hx
    refine ⟨yieldPairStA σ (scNameA m sc) (specPtr t) x y n false, yieldCancel_eqBA hx hy hyt,
      H3, S3, M3, Y3, hz3, rfl, rfl, rfl, rfl, ?_, ?_, W3, rfl, ?_⟩
    · intro u x' hu
      by_cases e : u = specPtr t
      · subst u
        rw [hx] at hu
        cases hu
        refine ⟨{ x with tcbYieldTo := none }, ?_, rfl⟩
        simp [yieldPairStA, updKSc_kheap]
      · have ep : u ≠ scNameA m sc := fun he => by rw [he, hy] at hu; cases hu
        refine ⟨x', ?_, (by cases x'; rfl : x' = { x' with tcbYieldTo := x'.tcbYieldTo })⟩
        simp only [yieldPairStA, updKSc_kheap, Function.update_of_ne e, Function.update_of_ne ep]
        exact hu
    · intro u o hu h1 h2
      have e : u ≠ specPtr t := fun he => by rw [he, hx] at hu; cases hu; exact h2 x rfl
      have ep : u ≠ scNameA m sc := fun he => by rw [he, hy] at hu; cases hu; exact h1 y n rfl
      simp only [yieldPairStA, updKSc_kheap, Function.update_of_ne e, Function.update_of_ne ep]
      exact hu
    · intro u y' n' hu
      have e : u ≠ specPtr t := fun he => by rw [he, hx] at hu; cases hu
      by_cases ep : u = scNameA m sc
      · subst u
        rw [hy] at hu
        cases hu
        refine ⟨{ y with scYieldFrom := none }, ?_, rfl⟩
        simp [yieldPairStA, updKSc_kheap, Function.update_of_ne e]
      · refine ⟨y', ?_, (by cases y'; rfl : y' = { y' with scYieldFrom := y'.scYieldFrom })⟩
        simp only [yieldPairStA, updKSc_kheap, Function.update_of_ne e, Function.update_of_ne ep]
        exact hu


end
end
end Fl4ProofsA64.P3.Sched
