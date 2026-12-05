/-
P3 (AArch64): pairing and clearing reciprocal yield links.
-/
import Fl4ProofsA64.P3.ScYieldFrameA
import Fl4ProofsA64.P3.ScYieldMsgA
import Fl4ProofsA64.P3.ScDonBA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64

noncomputable section
local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

private theorem scRel_set_yieldA {ii : Prop} {s : S} {sc : U64} {xs : SchedContext} {ns : Nat}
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

/-- The abstract state after setting or clearing both yield links. -/
def yieldPairStA (σ : State Unit) (p q : ObjRef) (x : Tcb) (y : SchedContext) (n : Nat)
    (link : Bool) : State Unit :=
  updKSc (updKSc σ p (.schedContext {y with scYieldFrom := if link then some q else none} n))
    q (.tcb {x with tcbYieldTo := if link then some p else none})

private theorem yieldPairRelA {T C : Set U64} {m : McState} {s s' : S} {σ : State Unit}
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

/-- The two link writes preserve the scheduler, MCP and reciprocal yield
relations. The SCs have nonnull bases, as in P1's ObjsOK.sc0. -/
theorem yield_pair_wordsA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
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
    SchedSRA st Z m κ s' σ' ∧ StEqA Z.T (L.mem s') σ' ∧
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
  obtain ⟨hr', hw1, hco⟩ := scRel_set_yieldA hr v
  have haddr : scYieldFromA sc = scWA sc 56#u64 := by unfold scYieldFromA scWA layout.sc.YIELD_FROM; rfl
  rw [← haddr] at hr' hw1 hco
  rw [hopt] at hr'
  change ScRelWA st (IdleScA m sc) s1 sc y' n at hr'
  have H1 : SchedSRA st Z m κ s1 σ1 := H.scObjA hc hs hw1 hr' rfl rfl rfl rfl hco
  have hk1 : σ1.kheap q = some (.tcb x) := by
    simpa [σ1, Function.update_of_ne hne] using hk
  have step := yieldTcbStepA (z := x') hk1 rfl rfl rfl rfl rfl
  have hw1' : WritesIn st s s1 (fun b => ScFootA Z.C m σ b ∨ b = L.nodeAt s (L.cpu s) 0#u64) :=
    hw1.mono fun b hb => Or.inl ⟨sc, hc, y, n, hs, hb⟩
  have keep1 := (H.keepW hw1' (by decide) (fun _ h => h)).2.2
  have htAddr := H1.core.tcbs t ht
  have hal : Aligned (yieldA t) := field_aligned htAddr (by decide) (by decide)
  have hw2 : WritesIn st s1 s' (· = yieldA t) := writesIn_wr hal
  have H' : SchedSRA st Z m κ s' σ' :=
    H1.stable hw2 (fun _ e => e ▸ yieldWordOffReadA H1.toSchedSRN ht) step.1 step.2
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
  · exact yieldPairRelA Y hc ht hC0 hk hs (fun c h => H.scp.inj c h sc hc) old link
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

end

end Fl4ProofsA64.P3.Sched
