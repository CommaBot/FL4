/-
P3 (aarch64, A64-P3 Untyped, J8 `hIrq` / `hAct` / `hSuf`): **the preemption point's reads and interrupt poll under
the reset's invariant**.

* `UtRstInvA.machineA`: the invariant across a change of the spec machine state that keeps the memory (and of the
  arch state, `har`).
* **`UtRstInvA.irqA`**: `preemption_point_refinesA`'s `hIrq`.
* **`UtRstInvA.scActiveA`**: its `hAct`.
* **`UtRstInvA.sufficientA`**: its `hSuf`, **for an active current SC only** (`hact`).

Named premises:
* [P] `hirq` (`irqA`): FL4's `irq_pending` is an outcome of the spec's `getActiveIRQ true`, keeps the spec memory and
  the arch relation.
* [P] `hmb` (`sufficientA`): FL4's minimum budget is the spec's.
* [J] `hact` (`sufficientA`): the current SC is active. The producer asks `hSuf` at every state; it uses it only after
  `sc_active` returned true.

New theorems only.
-/
import Fl4ProofsA64.P3.UtResetA
import Fl4ProofsA64.P3.ScRefillA
import Fl4ProofsA64.P3.ScSpecA
import Fl4ProofsA64.P3.Stage3RestartA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a a2 : A} {σ : State Unit} {m : McState} {Rq Nt : Set U64}
  {ex : Aeneas.Std.Array obj.Slot 3#usize} {p sb x i : U64}

set_option maxHeartbeats 1000000 in
/-- **The invariant across a machine-state change that keeps the memory** (module docstring). -/
theorem UtRstInvA.machineA
    (I : UtRstInvA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s a σ i)
    {ms : MachineState} (hm : ms.underlyingMemory = σ.machineState.underlyingMemory) (har : AR a2 Z.hw) :
    UtRstInvA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s a2
      { σ with machineState := ms } i := by
  have J := I.rec_
  obtain ⟨σ2, e2⟩ : ∃ σ2 : State Unit, σ2 = { σ with machineState := ms } := ⟨_, rfl⟩
  rw [← e2]
  have kh : σ2.kheap = σ.kheap := by rw [e2]
  have um : σ2.machineState.underlyingMemory = σ.machineState.underlyingMemory := by rw [e2]; exact hm
  have H2 : UtCnStepA σ σ2 :=
    ⟨by rw [e2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun q => Or.inl (by rw [kh]), um⟩
  have HS : SpecSchedA σ σ2 :=
    { kh := fun q => Or.inl (by rw [kh])
      irqS := by rw [e2]
      irqN := by rw [e2]
      asid := by rw [e2]
      cdt := by rw [e2]
      orig := by rw [e2] }
  have SSz : SSzA σ σ2 := fun q y n h => ⟨y, by rw [← kh]; exact h⟩
  have hw : WritesIn st s s (fun _ => False) := WritesIn.refl _ _
  have hW : ∀ b : U64, False → ¬ UtRdA st Z N E Rp Bf m s σ b := fun _ h => h.elim
  have hsbAl : ∀ t ∈ Z.T, Aligned (wa t 3512#u64) ∧ Aligned (sbWordA t) ∧ Aligned (wa (sbWordA t) 8#u64) := by
    intro t ht
    have g := ut_sbValA J ht
    have al := (J.sr.core.tcbs t ht).align
    refine ⟨field_aligned (J.sr.core.tcbs t ht) (by simp) (by simp), by unfold Aligned; rw [g.1]; omega,
      by unfold Aligned; rw [g.2]; omega⟩
  have tAl : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → Aligned (wa t K) := fun t ht K h1 h2 =>
    field_aligned (J.sr.core.tcbs t ht) h1 h2
  have rAl : ∀ r ∈ Rp, Aligned (rNextA r) ∧ Aligned (rPrevA r) := by
    intro r hr'
    obtain ⟨g1, -, g3⟩ := J.iplaced.e.rep r hr'
    have e8 : (rPrevA r).val = r.val + 8 := by
      unfold rPrevA layout.reply.PREV
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
    have e16 : (rNextA r).val = r.val + 16 := by
      unfold rNextA layout.reply.NEXT
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
    constructor <;> show _ % 8 = 0 <;> omega
  have J2 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st nA)) s a2 σ2
      m :=
    JStage3A.of_schedWr J (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf)
      (WritesIn.refl _ _) HS SSz um har (fun _ _ => rfl) J.sys J.sq J.poolOff
      (utFr_schedSRA hw hW H2 J.sr) (utCn_scCovA J.scCov H2) (utFr_epA hw hW H2 J.ep J.iplaced.e)
      (utFr_ntfnA hw hW H2 J.ntfn J.iplaced.n) (utFr_replyA hw hW H2 J.reply rAl)
      (utFr_bufCoverA hw hW H2 J.bufCover hsbAl) (utCn_idleNoFaultA J.idleNoFault H2)
      (utFr_mcpA hw hW H2 J.mcp fun t ht => tAl t ht _ (by simp) (by simp))
      (utFr_yieldA hw hW H2 J.yieldRel fun t ht => tAl t ht _ (by simp) (by simp))
      (utCn_sinvA J.sinv H2 (SpecIrqA.of_eq J.sinv.irqN kh (by rw [e2]))) (by rw [e2]; exact J.j5) (by rw [e2]; exact J.j7)
  exact
    { rec_ := J2
      symL := I.symL
      clr := I.clr
      place := I.place
      run := I.run
      cap := I.cap
      noch := I.noch
      vs := I.vs
      heap := by rw [kh]; exact I.heap
      link := by rw [e2]; exact I.link
      orig := by rw [e2]; exact I.orig
      zero := by rw [um]; exact I.zero }

/-- **`preemption_point_refinesA`'s `hIrq`** (module docstring). -/
theorem UtRstInvA.irqA {ar : machine.Arch A}
    (I : UtRstInvA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s a σ i)
    (hirq : ar.irq_pending a ⦃ r => ∃ o ms, (o, { σ with machineState := ms }) ∈
      (doMachineOp (getActiveIRQ true) σ).1 ∧ (r.1 = true ↔ ¬ o = none) ∧
      ms.underlyingMemory = σ.machineState.underlyingMemory ∧ AR r.2 Z.hw ⦄) :
    ar.irq_pending a ⦃ r => ∃ o σ2, (o, σ2) ∈ (doMachineOp (getActiveIRQ true) σ).1 ∧ (r.1 = true ↔ ¬ o = none) ∧
      UtRstInvA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s r.2 σ2 i ⦄ := by
  refine WP.spec_mono hirq ?_
  rintro r ⟨o, ms, h1, h2, h3, h4⟩
  exact ⟨o, _, h1, h2, I.machineA h3 h4⟩

/-- The spec's current SC is the relation's name of FL4's, a related SC. -/
theorem UtRstInvA.curScA
    (I : UtRstInvA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s a σ i) :
    L.cscW s ∈ Z.C ∧ σ.curSc = scNameA m (L.cscW s) := by
  have J := I.rec_
  refine ⟨J.sr.cscC, ?_⟩
  have h := J.j.1.sch
  rw [← h.csc, h.core, h.curScOfW _ h.cpuCs]
  rfl

/-- **`preemption_point_refinesA`'s `hAct`**. -/
theorem UtRstInvA.scActiveA
    (I : UtRstInvA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s a σ i) :
    sporadic.sc_active st s (L.cscW s) ⦃ b => readScActive (Z := Unit) σ.curSc σ = some b ⦄ := by
  obtain ⟨hc, ec⟩ := I.curScA
  have scr := I.rec_.sr.scr
  obtain ⟨y, k, hk, -⟩ := scr.sc _ hc
  refine WP.spec_mono (sc_active_refinesA scr hc hk) fun b hb => ?_
  rw [getScActive_eqA hk] at hb
  have eb : b = scActive y := by
    have := congrArg Prod.fst hb
    exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 this)).1.symm
  rw [ec, eb]
  show Option.bind (readSchedContext (scNameA m (L.cscW s)) σ) (fun sc => Fl4Spec.Lookup.oreturn (scActive sc) σ) = _
  rw [readSchedContext_eqA hk]; rfl

/-- **`preemption_point_refinesA`'s `hSuf`, for an active current SC** (module docstring). -/
theorem UtRstInvA.sufficientA {ar : machine.Arch A}
    (I : UtRstInvA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s a σ i)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hact : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → scActive y = true) :
    sporadic.sufficient st ar s a (L.cscW s) (L.mem s (L.nodeA s layout.node.CONSUMED)) ⦃ ok1 =>
      (ok1 = true ↔ readScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = some true) ⦄ := by
  obtain ⟨hc, ec⟩ := I.curScA
  have scr := I.rec_.sr.scr
  obtain ⟨y, k, hk, hr⟩ := scr.sc _ hc
  have ha : scActive y = true := hact y k (by rw [ec]; exact hk)
  have hne : y.scRefills ≠ [] := by
    have R' := hr.strong ha
    rw [R'.refills]
    exact refills_neA R'.wf
  have cons : σ.consumedTime = (L.mem s (L.nodeA s layout.node.CONSUMED)).bv := I.rec_.j.1.rest.consumed
  refine WP.spec_mono (sufficient_refinesA a scr hc hk ha _ hmb) fun b hb => ?_
  rw [getScRefillSufficient_eqA hk hne] at hb
  have eb : b = refillSufficient (L.mem s (L.nodeA s layout.node.CONSUMED)).bv (refillHd y) := by
    have := congrArg Prod.fst hb
    exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 this)).1.symm
  have rd : readScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = some b := by
    rw [ec, cons, eb]
    show Option.bind (readRefillHead (scNameA m (L.cscW s)) σ)
      (fun h => Fl4Spec.Lookup.oreturn (refillSufficient _ h) σ) = _
    rw [readRefillHead_eqA hk hne]; rfl
  rw [rd]
  exact ⟨fun h => by rw [h], fun h => Option.some.inj h⟩

end

end

end Fl4ProofsA64.P3
