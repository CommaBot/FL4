/-
P3 (AArch64): the two thread-Bind link writes. Bind writes the TCB first,
whereas donation writes the SC first. Both words are aligned and disjoint,
so the existing donation relation and frame apply.
-/
import Fl4ProofsA64.P3.ScBindStallA
import Fl4ProofsA64.P3.ScWakeDonA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64

noncomputable section

section Spec
/-- Bind installs the same abstract links as donation when the SC is unbound. -/
theorem bind_links_specA {σ : State Unit} {p u : ObjRef} {xs : SchedContext} {ns : Nat} {xt : Tcb}
    (hks : σ.kheap p = some (.schedContext xs ns)) (hkt : σ.kheap u = some (.tcb xt)) :
    (do
      setTcbObjRef (Z := Unit) tcbSchedContextUpdate u (some p)
      setScObjRef scTcbUpdate p (some u)) σ = ({((), donStA σ p u xs ns xt)}, False) := by
  have hne : p ≠ u := fun e => by rw [e, hkt] at hks; cases hks
  have h1 : (updKSc σ u (.tcb { xt with tcbSchedContext := some p })).kheap p =
      some (.schedContext xs ns) := by rw [updKSc_kheap, Function.update_of_ne hne]; exact hks
  change (threadSet (Z := Unit) _ u >>= fun _ => updateSchedContext p _) σ = _
  rw [nd_bind_oneSc (threadSet_eqSc _ hkt)]
  change updateSchedContext (Z := Unit) p (fun x => { x with scTcb := some u })
    (updKSc σ u (.tcb { xt with tcbSchedContext := some p })) = _
  rw [updateSchedContext_eqA h1]
  congr 2
  apply congrArg (fun st : State Unit => ((), st))
  change { σ with kheap := Function.update (Function.update σ.kheap u _) p _ } =
      { σ with kheap := Function.update (Function.update σ.kheap p _) u _ }
  rw [Function.update_comm (Ne.symm hne)]

end Spec

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
local notation "wa" => core.num.U64.wrapping_add

/-- Memory-equivalent representations of a scheduler state differ in no
aligned field the scheduler relation reads. -/
theorem SchedSRN.sameWordsA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s' : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) (w : WritesIn st s s' (fun _ => False)) :
    SchedSRN st Z m κ s' σ := by
  have tw : ∀ t ∈ Z.T, ∀ k : U64, k.val < 4096 → k.val % 8 = 0 →
      L.mem s' (wa t k) = L.mem s (wa t k) :=
    fun t ht k hk ha => w.mem_eq (field_aligned (H.core.tcbs t ht) hk ha) id
  have nw : ∀ c ∈ Z.Cs, ∀ k : U64, k.val < 4288 → k.val % 8 = 0 →
      L.mem s' (L.nodeAt s c k) = L.mem s (L.nodeAt s c k) :=
    fun c hc k hk ha => w.mem_eq (nodeAt_aligned (H.core.nodes c hc) hk ha) id
  have hcore := H.core.agree w.1 (fun t ht => ⟨tw t ht 3480#u64 (by simp) (by simp),
      tw t ht 3488#u64 (by simp) (by simp)⟩)
    (fun c hc k hk ha _ => nw c hc k hk ha) (fun t ht => tw t ht 3592#u64 (by simp) (by simp))
    (fun t ht => tw t ht 3520#u64 (by simp) (by simp)) (fun t ht => tw t ht 3448#u64 (by simp) (by simp))
  have gw : ∀ K : U64, (K = 8#u64 ∨ K = 16#u64) → L.mem s' (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K) := by
    intro K hK
    have ha := H.ksb_al
    have hf := H.ksFit
    unfold ksSizeA at hf
    apply w.mem_eq _ id
    unfold Aligned
    rcases hK with rfl | rfl <;> rw [wa_valm] <;> simp <;> omega
  exact H.rebuildG (Q' := Z.Q) (R' := Z.R) w.1 w.2.1
    (fun c hc k hk ha _ _ => nw c hc k (by omega) ha) gw
    (fun t ht k hk => by rcases hk with rfl | rfl | rfl <;> exact tw t ht _ (by simp) (by simp))
    (H.scr.frame (fun _ ha _ => w.mem_eq ha id) (fun _ _ => rfl)) H.scp
    (fun _ _ x hx => ⟨x, hx, rfl, rfl⟩)
    (fun t ht => by rw [show scA t = wa t 3464#u64 from rfl, tw t ht _ (by simp) (by simp)]; exact H.sch.tcb t ht)
    (fun t ht => by rw [show scA t = wa t 3464#u64 from rfl, tw t ht _ (by simp) (by simp)]; exact H.rest.scMem t ht)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by rw [w.mem_eq H.reprA.1 id]; exact H.rest.repr)
    (by rw [nw _ H.sch.cpuCs layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
      (by simp [layout.node.SCHED_ACTION])]; exact H.sch.act)
    H.actOn H.inv hcore H.rest.rq H.rest.rqDom H.rest.rel H.run
    (fun _ hc => w.mem_eq (H.scCoreFoot hc).1 id)

/-- The bound pair and scheduler relation immediately after Bind's writes. -/
theorem bind_linksA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    {sc t : U64} (hc : sc ∈ Z.C) (ht : t ∈ Z.T) (h0 : sc ≠ 0#u64)
    (hsc0 : L.mem s (scTcbA sc) = 0#u64) (ht0 : L.mem s (scA t) = 0#u64)
    (hni : NotIdleScA m (scNameA m sc))
    {xs : SchedContext} {ns : Nat} {xt : Tcb}
    (hks : σ.kheap (scNameA m sc) = some (.schedContext xs ns)) (hkt : σ.kheap (specPtr t) = some (.tcb xt)) :
    let s' := L.wr (L.wr s (scA t) sc) (scTcbA sc) t
    let σ' := donStA σ (scNameA m sc) (specPtr t) xs ns xt
    SchedSRB st Z m κ s' σ' (specPtr t) ∧ StEqA Z.T (L.mem s') σ' ∧
      L.mem s' (scA t) = sc ∧ L.mem s' (scTcbA sc) = t ∧ MFrA (st := st) Z m s s' σ σ' := by
  dsimp only
  obtain ⟨ha, hb, hne⟩ := H.donAddr hc ht
  have H1 := H.donateB hc ht h0 hsc0 ht0 hni hks hkt
  have W := wr_swap (st := st) (s := s) (v := sc) (w := t) hb ha hne
  have wf := ((writesIn_wr (st := st) (s := s) (v := sc) hb).trans (writesIn_wr (v := t) ha)).mono
    (fun _ h => Or.symm h)
  obtain ⟨-, -, tk, -⟩ := H.donW hc ht wf
  have hNT : scNameA m sc ≠ specPtr t := fun e => by rw [e, hkt] at hks; cases hks
  refine ⟨⟨H1.toSchedSRN.sameWordsA W, H1.rdEx⟩, ?_,
    by rw [L.mem_wr_ne ha hb (Ne.symm hne), L.mem_wr_same hb], L.mem_wr_same ha, ⟨wf.mono (fun _ h => H.mwr_two hc ht h),
      (SKeepA.two (donStA_kheap hNT) hks hkt).1, (SKeepA.two (donStA_kheap hNT) hks hkt).2⟩⟩
  intro u hu x hx
  rw [stA_eq, tk u hu 3328#u64 (by simp) (by simp) (fun _ => by simp), ← stA_eq]
  rw [donStA_kheap hNT] at hx
  split_ifs at hx with e1 e2
  · cases hx; exact hst u hu xt (by rw [e1]; exact hkt)
  · cases hx
  · exact hst u hu x hx

end

end

end Fl4ProofsA64.P3.Sched
