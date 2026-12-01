/-
P3 (aarch64, A64-P3-MCS gen 9): **`maybe_return_sched_context` refines `maybe_return_sc`** on `SchedSRA` (ruling
01:09Z gen-9 item 1; x86 `P3/ScReturnRef`'s `maybe_return_refines`, the IPC line's `SchedOpsA.returnSc`).

* **`SKeepA σ σ'`** (the spec frame of the MCS tails, ruling item 2): every object that is neither an SC nor a TCB is
  kept, and every TCB is kept up to its `tcbSchedContext` (this gives the IPC relations' `KView`s' heap parts:
  notifications, endpoints, replies, and each TCB's state / registers / priority / fault / bound notification).
* **`SchedSRA.unbindA`** (x86 `SchedRel.set_tcb_sc` + `set_sc_tcb` with `v = 0`, the mirror of gen 7's `donateB`):
  `t.SC := 0` then `sc.TCB := 0` of a thread `t` bound to `sc` and in no release queue keeps `SchedSRA` (same `Z`),
  the spec unbinding both (`unbStA`).
* **`scRenA_eq_of`**: two SC words with the same spec name, one of them not named `idle_sc_ptr`, are equal (used for
  the notification's SC word, which need not be a related SC: `ScInvA.ntfnIdle` excludes the collision).
* **`maybe_return_localA`** (x86 `maybe_return_refines`): for `t ∈ Z.T` not runnable (blocked: IPC's `BlockStep`),
  FL4's `maybe_return_sched_context n t` against l4v `maybe_return_sc n t`: single spec outcome, `SchedSRA` after
  (new ready lists from `reschedule_required` when `t` is current), FL4 writing `t`'s `SC` word and the SC's `TCB`
  word before the reschedule (`WritesIn`), and `SKeepA`.

No named premise. Hypotheses: `hst` (`StEqA`, for `reschedule_required`), `hN` (`NtfnScEqA`, a projection of
`NtfnStateRel`), `hnr` (`t` not runnable: IPC's `BlockStep` conjunct).
-/
import Fl4ProofsA64.P3.ScWakeDonA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section Spec
open Fl4SpecA64

/-- **The spec frame of the MCS tails** (module docstring). -/
structure SKeepA (σ σ' : State Unit) : Prop where
  obj : ∀ p o, σ.kheap p = some o → (∀ y n, o ≠ .schedContext y n) → (∀ x, o ≠ .tcb x) → σ'.kheap p = some o
  tcb : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧
    ∃ o, y = { x with tcbSchedContext := o }

theorem SKeepA.refl (σ : State Unit) : SKeepA σ σ :=
  ⟨fun _ _ h _ _ => h, fun _ x h => ⟨x, h, x.tcbSchedContext, rfl⟩⟩

theorem SKeepA.trans {σ1 σ2 σ3 : State Unit} (h1 : SKeepA σ1 σ2) (h2 : SKeepA σ2 σ3) : SKeepA σ1 σ3 := by
  refine ⟨fun p o hp h3 h4 => h2.obj p o (h1.obj p o hp h3 h4) h3 h4, fun p x hp => ?_⟩
  obtain ⟨y, hy, o, rfl⟩ := h1.tcb p x hp
  obtain ⟨z, hz, o', rfl⟩ := h2.tcb p _ hy
  exact ⟨_, hz, o', rfl⟩

theorem SKeepA.of_kheap {σ σ' : State Unit} (h : σ'.kheap = σ.kheap) : SKeepA σ σ' := by
  refine ⟨fun p o hp _ _ => by rw [h]; exact hp, fun p x hp => ⟨x, by rw [h]; exact hp, x.tcbSchedContext, rfl⟩⟩

/-- A step that keeps every object but the SCs (`UnbFrA.obj`'s shape). -/
theorem SKeepA.of_obj {σ σ' : State Unit}
    (h : ∀ q o, σ.kheap q = some o → (∀ y n, o ≠ .schedContext y n) → σ'.kheap q = some o) : SKeepA σ σ' :=
  ⟨fun p o hp h3 _ => h p o hp h3, fun p x hp => ⟨x, h p _ hp (fun _ _ e => by cases e), x.tcbSchedContext, rfl⟩⟩

/-- The spec state after the unbinding (`tcb_sched_context := none` at `T`, then `sc_tcb := none` at `N`). -/
def unbStA (σ : State Unit) (N T : ObjRef) (xs : SchedContext) (ns : Nat) (xt : Tcb) : State Unit :=
  updKSc (updKSc σ T (.tcb { xt with tcbSchedContext := none })) N (.schedContext { xs with scTcb := none } ns)

theorem unbStA_kheap {σ : State Unit} {N T : ObjRef} {xs : SchedContext} {ns : Nat} {xt : Tcb} (hNT : N ≠ T)
    (p : ObjRef) :
    (unbStA σ N T xs ns xt).kheap p = if p = T then some (.tcb { xt with tcbSchedContext := none })
      else if p = N then some (.schedContext { xs with scTcb := none } ns) else σ.kheap p := by
  by_cases h1 : p = T
  · subst h1; simp [unbStA, updKSc, Ne.symm hNT]
  · by_cases h2 : p = N
    · subst h2; simp [unbStA, updKSc, h1]
    · simp [unbStA, updKSc, h1, h2]

theorem SKeepA.unb {σ : State Unit} {N T : ObjRef} {xs : SchedContext} {ns : Nat} {xt : Tcb} (hNT : N ≠ T)
    (hkN : σ.kheap N = some (.schedContext xs ns)) (hkT : σ.kheap T = some (.tcb xt)) :
    SKeepA σ (unbStA σ N T xs ns xt) := by
  refine ⟨fun p o hp h3 h4 => ?_, fun p x hp => ?_⟩
  · rw [unbStA_kheap hNT, if_neg (fun e => by subst e; rw [hkT] at hp; cases hp; exact h4 xt rfl),
      if_neg (fun e => by subst e; rw [hkN] at hp; cases hp; exact h3 xs ns rfl)]
    exact hp
  · rw [unbStA_kheap hNT]
    by_cases e : p = T
    · subst e; rw [hkT] at hp; cases hp; exact ⟨_, if_pos rfl, none, rfl⟩
    · have e2 : p ≠ N := fun e' => by subst e'; rw [hkN] at hp; cases hp
      exact ⟨x, by rw [if_neg e, if_neg e2]; exact hp, x.tcbSchedContext, rfl⟩

end Spec

/-- **Two SC words with the same spec name** (module docstring). -/
theorem scRenA_eq_of {m : Fl4SpecA64.McState} {p q : U64} (h : scRenA m p = scRenA m q)
    (hp : scRenA m p ≠ Fl4SpecA64.idleScPtr) : p = q := by
  unfold scRenA at h hp
  by_cases ep : specPtr p = m.idleScOf m.curCore
  · rw [if_pos ep] at hp; exact absurd rfl hp
  rw [if_neg ep] at h hp
  by_cases eq : specPtr q = m.idleScOf m.curCore
  · rw [if_pos eq] at h; exact absurd h hp
  rw [if_neg eq] at h
  exact specPtr_inj h

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The unbinding step** (module docstring; mirror of `SchedSRA.donateB`). -/
theorem SchedSRA.unbindA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) {sc t : U64} (hsc : sc ∈ Z.C) (ht : t ∈ Z.T) (hsc0 : sc ≠ 0#u64)
    (hts : L.mem s (scA t) = sc) (hnr : specPtr t ∉ σ.releaseQueue)
    {xs : Fl4SpecA64.SchedContext} {ns : Nat} {xt : Fl4SpecA64.Tcb}
    (hks : σ.kheap (scNameA m sc) = some (.schedContext xs ns)) (hkt : σ.kheap (specPtr t) = some (.tcb xt)) :
    WritesIn st s (L.wr (L.wr s (scA t) 0#u64) (scTcbA sc) 0#u64) (fun b => b = scTcbA sc ∨ b = scA t) ∧
    SchedSRA st Z m κ (L.wr (L.wr s (scA t) 0#u64) (scTcbA sc) 0#u64)
      (unbStA σ (scNameA m sc) (specPtr t) xs ns xt) := by
  obtain ⟨x', n', hk', hx⟩ := H.scr.sc sc hsc
  rw [hks] at hk'; cases hk'
  have hxt : xt.tcbSchedContext = some (scNameA m sc) := by
    obtain ⟨y, hy, hys⟩ := H.sch.tcb t ht
    rw [hkt] at hy; cases hy; rw [hys, hts]; unfold optScA; rw [if_neg hsc0]; rfl
  have hNT : scNameA m sc ≠ specPtr t := fun e => by rw [e, hkt] at hks; cases hks
  have hxs : xs.scTcb = some (specPtr t) := by
    obtain ⟨y, n, hy, hyu⟩ := H.inv.back _ xt _ hkt hxt
    rw [hks] at hy; cases hy; exact hyu
  set σ2 := unbStA σ (scNameA m sc) (specPtr t) xs ns xt with hσ2
  have hk2 : ∀ p, p ≠ specPtr t → p ≠ scNameA m sc → σ2.kheap p = σ.kheap p := fun p h1 h2 => by
    rw [hσ2, unbStA_kheap hNT, if_neg h1, if_neg h2]
  have hk2T : σ2.kheap (specPtr t) = some (.tcb { xt with tcbSchedContext := none }) := by
    rw [hσ2, unbStA_kheap hNT, if_pos rfl]
  have hk2N : σ2.kheap (scNameA m sc) = some (.schedContext { xs with scTcb := none } ns) := by
    rw [hσ2, unbStA_kheap hNT, if_neg hNT, if_pos rfl]
  -- every other binding avoids `t` and the SC
  have hpN : ∀ u x p, σ.kheap u = some (.tcb x) → x.tcbSchedContext = some p → u ≠ specPtr t →
      p ≠ specPtr t ∧ p ≠ scNameA m sc := by
    intro u x p hu hp hut
    obtain ⟨y, n, hy, hyu⟩ := H.inv.back u x p hu hp
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [e, hkt] at hy; cases hy
    · rw [e, hks] at hy; cases hy; rw [hxs] at hyu; cases hyu; exact hut rfl
  have hTk : ∀ u x, σ.kheap u = some (.tcb x) → ∃ x', σ2.kheap u = some (.tcb x') ∧
      x'.tcbState = x.tcbState ∧ x'.tcbDomain = x.tcbDomain ∧ x'.tcbPriority = x.tcbPriority := by
    intro u x hu
    by_cases e1 : u = specPtr t
    · rw [e1, hkt] at hu; cases hu; rw [e1]; exact ⟨_, hk2T, rfl, rfl, rfl⟩
    · have e2 : u ≠ scNameA m sc := fun e => by rw [e, hks] at hu; cases hu
      exact ⟨x, by rw [hk2 u e1 e2]; exact hu, rfl, rfl, rfl⟩
  have hSC : ∀ p y n, σ2.kheap p = some (.schedContext y n) →
      σ.kheap p = some (.schedContext y n) ∨ (p = scNameA m sc ∧ y = { xs with scTcb := none } ∧ n = ns) := by
    intro p y n hp
    by_cases e1 : p = specPtr t
    · rw [e1, hk2T] at hp; cases hp
    · by_cases e2 : p = scNameA m sc
      · rw [e2, hk2N] at hp; cases hp; exact Or.inr ⟨e2, rfl, rfl⟩
      · rw [hk2 p e1 e2] at hp; exact Or.inl hp
  have hNf : ∀ q z, σ2.kheap q = some (.notification z) → σ.kheap q = some (.notification z) := by
    intro q z hq
    by_cases e1 : q = specPtr t
    · rw [e1, hk2T] at hq; cases hq
    · by_cases e2 : q = scNameA m sc
      · rw [e2, hk2N] at hq; cases hq
      · rwa [hk2 q e1 e2] at hq
  have hinv : ScInvA m σ2 := by
    have hR := H.inv.relKeep (σ' := σ2) rfl
      (fun u hu x hx => ⟨x, by
        rw [hk2 u (fun e => hnr (e ▸ hu)) (fun e => by rw [e, hks] at hx; cases hx)]; exact hx, rfl⟩)
      (fun u hu x p hx hp => hk2 p (hpN u x p hx hp (fun e => hnr (e ▸ hu))).1
        (hpN u x p hx hp (fun e => hnr (e ▸ hu))).2)
    refine ⟨fun p y n hy ha hp => ?_, fun p y n hy ha hp => ?_, fun q z hz => H.inv.ntfnIdle q z (hNf q z hz),
      fun q z hz => H.inv.ntfnIdleOf q z (hNf q z hz), hR.1, hR.2, fun u x p hx hp => ?_⟩
    · rcases hSC p y n hy with h | ⟨rfl, rfl, rfl⟩
      · exact H.inv.refills p y n h ha hp
      · exact H.inv.refills _ xs _ hks ha hp
    · rcases hSC p y n hy with h | ⟨rfl, rfl, rfl⟩
      · exact H.inv.rr p y n h ha hp
      · exact H.inv.rr _ xs _ hks ha hp
    · by_cases e1 : u = specPtr t
      · rw [e1, hk2T] at hx; cases hx; cases hp
      · have e2 : u ≠ scNameA m sc := fun e => by rw [e, hk2N] at hx; cases hx
        rw [hk2 u e1 e2] at hx
        obtain ⟨y, n, hy, hyu⟩ := H.inv.back u x p hx hp
        obtain ⟨hp1, hp2⟩ := hpN u x p hx hp e1
        exact ⟨y, n, by rw [hk2 p hp1 hp2]; exact hy, hyu⟩
  -- the FL4 writes
  have h24 := hx.hdr (K := 24#u64) (by simp) (by simp)
  have hA1 : Aligned (scTcbA sc) := by rw [scTcbA_eqSc]; exact h24.1
  have hT := H.core.tcbs t ht
  have hTf := hT.fits
  have hTa := hT.align
  have hv2 : (scA t).val = t.val + 3464 := by
    show (wa t 3464#u64).val = _
    rw [wa_valm]; have : (3464#u64 : U64).val = 3464 := by simp
    omega
  have hA2 : Aligned (scA t) := by unfold Aligned; rw [hv2]; omega
  set s' := L.wr (L.wr s (scA t) 0#u64) (scTcbA sc) 0#u64 with hs'
  have hw : WritesIn st s s' (fun b => b = scTcbA sc ∨ b = scA t) :=
    ((writesIn_wr hA2).trans (writesIn_wr hA1)).mono fun b hb => hb.symm
  obtain ⟨nK, gK, tK, sK⟩ := H.donW hsc ht hw
  have hF : ScFootA Z.C m σ (scTcbA sc) := by rw [scTcbA_eqSc]; exact ⟨sc, hsc, xs, ns, hks, hx.in_obj h24.2⟩
  have hAne : (scA t).val ≠ (scTcbA sc).val := by
    have := H.scp.th_out hF ((H.thT t).2 ht)
    simp only [ObjKindA.size] at this
    rw [hv2]; omega
  obtain ⟨hS1, hP1⟩ := H.scr.set_sc_tcb H.scp hsc hks 0#u64
  rw [optRefS_zero] at hS1 hP1
  have hkc : ∀ c ∈ Z.C, σ2.kheap (scNameA m c) =
      (updKSc σ (scNameA m sc) (.schedContext { xs with scTcb := none } ns)).kheap (scNameA m c) := by
    intro c hc
    obtain ⟨y, k, hy, -⟩ := hS1.sc c hc
    have hne : scNameA m c ≠ specPtr t := fun e => by
      rw [e, updKSc_kheap, Function.update_of_ne (Ne.symm hNT), hkt] at hy; cases hy
    rw [hy]; rw [hσ2, unbStA_kheap hNT, if_neg hne]
    by_cases e2 : scNameA m c = scNameA m sc
    · rw [if_pos e2, ← hy, e2, updKSc_kheap, Function.update_self]
    · rw [if_neg e2, ← hy, updKSc_kheap, Function.update_of_ne e2]
  have hS2 : ScStateRelA st Z.C m s' σ2 :=
    hS1.frame (fun a ha hfa => by
      have := hP1.th_out hfa ((H.thT t).2 ht)
      simp only [ObjKindA.size] at this
      have hna : scA t ≠ a := fun e => by rw [← e, hv2] at this; omega
      rw [hs', L.mem_wr _ _ _ _ hA1 ha, L.mem_wr _ _ _ _ hA2 ha, if_neg hna, L.mem_wr _ _ _ _ hA1 ha]) hkc
  have hP2 : ScPlacedA Z.th (L.ksb s) Z.C m σ2 := hP1.of_kheap hkc
  have hcc : ∀ c ∈ Z.C, (scCoreA c).val ≠ (scTcbA sc).val := by
    intro c hc e
    have e' : scCoreA c = scTcbA sc := UScalar.eq_of_val_eq e
    obtain ⟨y, k, hy, hyr⟩ := H.scr.sc c hc
    have h16 := hyr.hdr (K := 16#u64) (by simp) (by simp)
    have hcE : scCoreA c = scWA c 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
    by_cases ec : c = sc
    · rw [ec] at e'
      obtain ⟨-, -, hfit⟩ := hx.bounds
      have v1 := scWA_val (sc := sc) (K := 16#u64) (by simp; omega)
      have v2 := scWA_val (sc := sc) (K := 24#u64) (by simp; omega)
      have := congrArg UScalar.val e'
      rw [show scCoreA sc = scWA sc 16#u64 by unfold scCoreA scWA layout.sc.CORE; rfl, scTcbA_eqSc, v1, v2] at this
      simp at this
    · refine H.scp.disj c hc sc hsc ec y k xs ns hy hks (scCoreA c) (by rw [hcE]; exact hyr.in_obj h16.2) ?_
      rw [e', scTcbA_eqSc]; exact hx.in_obj h24.2
  have hst0 : L.mem s' (scA t) = 0#u64 := by
    rw [hs', L.mem_wr _ _ _ _ hA1 hA2, if_neg (fun e => hAne (by rw [e])), L.mem_wr _ _ _ _ hA2 hA2, if_pos rfl]
  have N2 := H.toSchedSRN.rebuildG (Q' := Z.Q) (R' := Z.R) (s' := s') (σ' := σ2) hw.1 hw.2.1
    (fun c hc o h1 h2 _ _ => nK c hc o (by omega) h2)
    (fun K hK => gK K (by rcases hK with rfl | rfl <;> simp) (by rcases hK with rfl | rfl <;> simp))
    (fun y hy K hK => tK y hy K (by rcases hK with rfl | rfl | rfl <;> simp)
      (by rcases hK with rfl | rfl | rfl <;> simp) (fun _ => by rcases hK with rfl | rfl | rfl <;> simp))
    hS2 hP2
    (fun u hu x hx => by obtain ⟨x', h1, -, h2, h3⟩ := hTk _ x hx; exact ⟨x', h1, h2, h3⟩)
    (fun u hu => by
      by_cases e : u = t
      · subst e
        refine ⟨_, hk2T, ?_⟩
        rw [hst0]; simp [optScA]
      · have hne : specPtr u ≠ specPtr t := fun h => e (specPtr_inj h)
        obtain ⟨x, h1, h3⟩ := H.sch.tcb u hu
        have e2 : specPtr u ≠ scNameA m sc := fun h => by rw [h, hks] at h1; cases h1
        refine ⟨x, by rw [hk2 _ hne e2]; exact h1, ?_⟩
        rw [show scA u = wa u 3464#u64 from rfl, tK u hu 3464#u64 (by simp) (by simp)
          (fun h => absurd h e)]
        exact h3)
    (fun u hu h => by
      by_cases e : u = t
      · subst e; rw [hst0] at h; exact absurd rfl h
      · rw [show scA u = wa u 3464#u64 from rfl, tK u hu 3464#u64 (by simp) (by simp)
          (fun h => absurd h e)] at h ⊢
        exact H.rest.scMem u hu h)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by
      rw [nK _ H.sch.cpuCs layout.node.REPROGRAM (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])]
      exact H.rest.repr)
    (by
      show σ.schedulerAction = _
      rw [nK _ H.sch.cpuCs layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.SCHED_ACTION])]
      exact H.sch.act)
    H.actOn hinv
    (H.core.agree hw.1
      (fun u hu => ⟨tK u hu 3480#u64 (by simp) (by simp) (fun _ => by simp),
        tK u hu 3488#u64 (by simp) (by simp) (fun _ => by simp)⟩)
      (fun c hc o h1 h2 _ => nK c hc o h1 h2) (fun u hu => tK u hu 3592#u64 (by simp) (by simp) (fun _ => by simp))
      (fun u hu => tK u hu 3520#u64 (by simp) (by simp) (fun _ => by simp))
      (fun u hu => tK u hu 3448#u64 (by simp) (by simp) (fun _ => by simp)))
    H.rest.rq H.rest.rqDom H.rest.rel
    ⟨fun d p u hu => by
        obtain ⟨x, h1, h2⟩ := H.run.1 d p u hu
        obtain ⟨x', h1', e1, -, -⟩ := hTk u x h1
        exact ⟨x', h1', by rw [e1]; exact h2⟩,
      fun u hu => by
        obtain ⟨x, h1, h2⟩ := H.run.2 u hu
        obtain ⟨x', h1', e1, -, -⟩ := hTk u x h1
        exact ⟨x', h1', by rw [e1]; exact h2⟩⟩
    (fun c hc => sK _ (H.scCoreFoot hc).1 (H.scCoreFoot hc).2 (hcc c hc))
  refine ⟨hw, N2, fun u x hx hc => ?_⟩
  intro x' scp y k h1 h2 h3 h4 h5
  by_cases e1 : u = specPtr t
  · rw [e1, hk2T] at h1; cases h1; cases h2
  have huN : u ≠ scNameA m sc := fun e => by rw [e, hk2N] at hx; cases hx
  rw [hk2 u e1 huN] at hx h1
  obtain ⟨hp1, hp2⟩ := hpN u x' scp h1 h2 e1
  rw [hk2 scp hp1 hp2] at h3
  exact H.rd u x hx hc x' scp y k h1 h2 h3 h4 h5

/-- `StEqA` survives a step keeping every state word, with the spec keeping every TCB's state. -/
theorem StEqA.keep {T : Set U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit} (h : StEqA T (L.mem s) σ)
    (hw : ∀ u ∈ T, L.mem s' (stA u) = L.mem s (stA u))
    (hk : ∀ u x, σ'.kheap u = some (.tcb x) → ∃ x0, σ.kheap u = some (.tcb x0) ∧ x0.tcbState = x.tcbState) :
    StEqA T (L.mem s') σ' := fun u hu x hx => by
  obtain ⟨x0, h0, e0⟩ := hk _ x hx
  rw [hw u hu, ← e0]; exact h u hu x0 h0

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`maybe_return_sched_context` refines `maybe_return_sc`** (module docstring). -/
theorem maybe_return_localA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) {t n : U64}
    (ht : t ∈ Z.T) (hN : NtfnScEqA m n (L.mem s) σ)
    (hnr : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = false) :
    notification.maybe_return_sched_context st s n t ⦃ s' => ∃ σ' Q',
      Fl4SpecA64.maybeReturnSc (Z := Unit) (specPtr n) (specPtr t) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with Q := Q' } m κ s' σ' ∧ SKeepA σ σ' ∧
      (s' = s ∨ ∃ s2, L.mem s (scA t) ∈ Z.C ∧ WritesIn st s s2 (fun b => b = scTcbA (L.mem s (scA t)) ∨ b = scA t) ∧
        (s' = s2 ∨ sched.reschedule_required st s2 = ok s')) ⦄ := by
  obtain ⟨xt, hkt, hsct⟩ := H.sch.tcb t ht
  obtain ⟨z, hkn, hzs⟩ := hN
  have hrq : specPtr t ∉ σ.releaseQueue := fun hm => by
    obtain ⟨w, hw, hr⟩ := H.run.2 _ hm
    rw [hkt] at hw; cases hw; rw [hnr _ hkt] at hr; cases hr
  have hspec : Fl4SpecA64.maybeReturnSc (Z := Unit) (specPtr n) (specPtr t) σ =
      Fl4Spec.NonDet.when (optScA m (L.mem s (nScSc n)) = optScA m (L.mem s (scA t)) ∧
          optScA m (L.mem s (nScSc n)) ≠ none) (do
        let scPtr ← Fl4Spec.NonDet.assertOpt (optScA m (L.mem s (nScSc n)))
        Fl4SpecA64.setTcbObjRef Fl4SpecA64.tcbSchedContextUpdate (specPtr t) none
        Fl4SpecA64.setScObjRef Fl4SpecA64.scTcbUpdate scPtr none
        let ct ← Fl4Spec.NonDet.gets fun s : Fl4SpecA64.State Unit => s.curThread
        Fl4Spec.NonDet.when (specPtr t = ct) Fl4SpecA64.rescheduleRequired) σ := by
    unfold Fl4SpecA64.maybeReturnSc Fl4SpecA64.getTcbObjRef
    rw [nd_bind_oneSc (getNtfnSc_eqSc hkn), nd_bind_oneSc (threadGet_eqSc _ hkt), hzs, hsct]
  have none_out : Fl4SpecA64.maybeReturnSc (Z := Unit) (specPtr n) (specPtr t) σ = ({((), σ)}, False) →
      ∃ σ' Q', Fl4SpecA64.maybeReturnSc (Z := Unit) (specPtr n) (specPtr t) σ = ({((), σ')}, False) ∧
        SchedSRA st { Z with Q := Q' } m κ s σ' ∧ SKeepA σ σ' ∧
        (s = s ∨ ∃ s2, L.mem s (scA t) ∈ Z.C ∧ WritesIn st s s2 (fun b => b = scTcbA (L.mem s (scA t)) ∨ b = scA t) ∧
          (s = s2 ∨ sched.reschedule_required st s2 = ok s)) :=
    fun e => ⟨σ, Z.Q, e, H, SKeepA.refl σ, Or.inl rfl⟩
  unfold notification.maybe_return_sched_context
  refine WP.spec_bind (ntfn_sc_specSc s n) ?_
  rintro i rfl
  refine WP.spec_bind (obj.Sc.is_null.spec _) ?_
  rintro b rfl
  by_cases h0 : L.mem s (nScSc n) = 0#u64
  · rw [if_pos (decide_eq_true h0), WP.spec_ok]
    refine none_out ?_
    rw [hspec, h0, show optScA m 0#u64 = none by simp [optScA]]
    simp [Fl4Spec.NonDet.when]; rfl
  rw [if_neg (by simpa using h0)]
  refine WP.spec_bind (obj.Tcb.sc.spec s t) ?_
  rintro i1 rfl
  by_cases e : L.mem s (nScSc n) = L.mem s (scA t)
  · rw [if_pos e, e]
    obtain ⟨sc, hsc_def⟩ : ∃ sc, L.mem s (scA t) = sc := ⟨_, rfl⟩
    rw [hsc_def]
    have hsc0 : sc ≠ 0#u64 := by rw [← hsc_def, ← e]; exact h0
    have hscC : sc ∈ Z.C := by rw [← hsc_def]; exact H.rest.scMem t ht (by rw [hsc_def]; exact hsc0)
    obtain ⟨xs, ns, hks, -⟩ := H.scr.sc sc hscC
    obtain ⟨hw, H2⟩ := H.unbindA hscC ht hsc0 hsc_def hrq hks hkt
    have hNT : scNameA m sc ≠ specPtr t := fun e' => by rw [e', hkt] at hks; cases hks
    have hK2 := SKeepA.unb hNT hks hkt
    have hopt : optScA m sc = some (scNameA m sc) := by unfold optScA; rw [if_neg hsc0]; rfl
    have hpre : (do
        let scPtr ← Fl4Spec.NonDet.assertOpt (optScA m (L.mem s (nScSc n)))
        Fl4SpecA64.setTcbObjRef Fl4SpecA64.tcbSchedContextUpdate (specPtr t) none
        Fl4SpecA64.setScObjRef Fl4SpecA64.scTcbUpdate scPtr none
        let ct ← Fl4Spec.NonDet.gets fun s : Fl4SpecA64.State Unit => s.curThread
        Fl4Spec.NonDet.when (specPtr t = ct) Fl4SpecA64.rescheduleRequired) σ =
        Fl4Spec.NonDet.when (specPtr t = σ.curThread) Fl4SpecA64.rescheduleRequired
          (unbStA σ (scNameA m sc) (specPtr t) xs ns xt) := by
      rw [e, hsc_def, hopt]
      rw [nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := Fl4SpecA64.State Unit) (some (scNameA m sc)) σ =
        ({(scNameA m sc, σ)}, False) from rfl)]
      rw [nd_bind_oneSc (threadSet_eqSc _ hkt)]
      have hks1 : (updKSc σ (specPtr t) (.tcb (Fl4SpecA64.tcbSchedContextUpdate (fun _ => none) xt))).kheap
          (scNameA m sc) = some (.schedContext xs ns) := by simp [updKSc, hNT, hks]
      show (Fl4SpecA64.updateSchedContext (scNameA m sc) _ >>= _) _ = _
      rw [nd_bind_oneSc (updateSchedContext_eqA hks1 _), nd_gets_bindSc]
      rfl
    have hcond : optScA m (L.mem s (nScSc n)) = optScA m (L.mem s (scA t)) ∧ optScA m (L.mem s (nScSc n)) ≠ none := by
      rw [e, hsc_def, hopt]; exact ⟨rfl, by simp⟩
    refine WP.spec_bind (set_sc_specSc s t 0#u64) ?_
    rintro s1 rfl
    refine WP.spec_bind (set_tcb_specSc _ sc 0#u64) ?_
    rintro s2 rfl
    refine WP.spec_bind (sched.cur_thread.spec _) ?_
    rintro t1 rfl
    refine WP.spec_bind (obj.Tcb.eq.spec _ _) ?_
    rintro b1 rfl
    have hcur2 : (unbStA σ (scNameA m sc) (specPtr t) xs ns xt).curThread =
        specPtr (L.curW (L.wr (L.wr s (scA t) 0#u64) (scTcbA sc) 0#u64)) := H2.sch.curThread
    have hcurσ : σ.curThread = (unbStA σ (scNameA m sc) (specPtr t) xs ns xt).curThread := rfl
    split
    · rename_i hb
      have ec : t = L.curW (L.wr (L.wr s (scA t) 0#u64) (scTcbA sc) 0#u64) := of_decide_eq_true hb
      have hst2 : StEqA Z.T (L.mem (L.wr (L.wr s (scA t) 0#u64) (scTcbA sc) 0#u64))
          (unbStA σ (scNameA m sc) (specPtr t) xs ns xt) := by
        have hstw : ∀ u ∈ Z.T, L.mem (L.wr (L.wr s (scA t) 0#u64) (scTcbA sc) 0#u64) (stA u) = L.mem s (stA u) := by
          obtain ⟨-, -, tK, -⟩ := H.donW hscC ht hw
          intro u hu
          rw [stA_eq, tK u hu 3328#u64 (by simp) (by simp) (fun _ => by simp), ← stA_eq]
        refine StEqA.keep hst hstw (fun u x hx => ?_)
        rw [unbStA_kheap hNT] at hx
        by_cases e1 : u = specPtr t
        · rw [if_pos e1] at hx; cases hx; exact ⟨xt, by rw [e1]; exact hkt, rfl⟩
        · rw [if_neg e1] at hx
          by_cases e2 : u = scNameA m sc
          · rw [if_pos e2] at hx; cases hx
          · rw [if_neg e2] at hx; exact ⟨x, hx, rfl⟩
      obtain ⟨s3, hv3, σ3, Q3, hrr, hk3, -, H3⟩ := spec_ex_fd (reschedule_required_refinesA H2 hst2)
      rw [hv3, WP.spec_ok]
      refine ⟨σ3, Q3, ?_, H3, hK2.trans (SKeepA.of_kheap hk3), Or.inr ⟨_, hscC, hw, Or.inr hv3⟩⟩
      · rw [hspec, Fl4Spec.NonDet.when, if_pos hcond, hpre, Fl4Spec.NonDet.when,
          if_pos (by rw [hcurσ, hcur2, ← ec])]
        exact hrr
    · rename_i hb
      have ec : ¬ t = L.curW (L.wr (L.wr s (scA t) 0#u64) (scTcbA sc) 0#u64) := fun h => hb (decide_eq_true h)
      rw [WP.spec_ok]
      refine ⟨_, Z.Q, ?_, H2, hK2, Or.inr ⟨_, hscC, hw, Or.inl rfl⟩⟩
      rw [hspec, Fl4Spec.NonDet.when, if_pos hcond, hpre, Fl4Spec.NonDet.when,
        if_neg (by rw [hcurσ, hcur2]; exact fun h => ec (specPtr_inj h))]
      rfl
  · rw [if_neg e, WP.spec_ok]
    refine none_out ?_
    rw [hspec, Fl4Spec.NonDet.when, if_neg]
    · rfl
    rintro ⟨h1, h2⟩
    apply e
    have hne : L.mem s (scA t) ≠ 0#u64 := fun h => by
      rw [h, show optScA m 0#u64 = none by simp [optScA]] at h1; exact h2 h1
    unfold optScA at h1
    rw [if_neg h0, if_neg hne] at h1
    refine scRenA_eq_of (Option.some.inj h1) (fun hi => H.inv.ntfnIdle _ z hkn ?_)
    rw [hzs]; unfold optScA; rw [if_neg h0, hi]

end

end

end Fl4ProofsA64.P3.Sched
