/-
P3 (aarch64, A64-P3-MCS gen 1): **the spec's SC accessors on a related state** and **the refill ring as a list**
(x86 `P3/ScSpec`, the SC half of `P3/ScBudgetSpec`, `P3/ScCharge2`'s `refillResetRr_eq`, `P3/ScRing` /
`P3/ScUnblock`'s list lemmas; ported).

`Fl4SpecA64`'s SC accessors (`KHeap`, `CSpaceAcc`, `SchedContext`, `Ipc.refillResetRr`) are the x86 port's text
(diffed: only `commitTime`'s idle-SC test reads the constant `idle_sc_ptr`), so x86's lemmas port with the namespace
changed and `updSc σ p x n` written `updKSc σ p (.schedContext x n)` (`P3/ScRelA`). On a state where `p` is
`.schedContext x n`, `get_sched_context`, `is_round_robin`, `get_refill_head` / `_tail`, `get_sc_refill_ready` /
`_sufficient`, `get_sc_active`, `update_sched_context`, `update_refill_hd` / `_tl`, `refill_pop_head` and
`refill_reset_rr` have exactly one outcome and do not fail.

The generic monad helpers carry the suffix `Sc` (the IPC line's `NtfnSpecA` has its own `nd_bind_one` / `updK` in
namespace `Notif`; distinct names avoid an ambiguity when both namespaces are opened at the join). No named premise.
-/
import Fl4ProofsA64.P3.ScRelA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

/-! ## Monad helpers (x86 `NtfnSpec`) -/

section
variable {σ α β : Type}

theorem nd_bind_applySc (m : Fl4Spec.NonDet σ α) (f : α → Fl4Spec.NonDet σ β) (s : σ) :
    (m >>= f) s = ({r | ∃ x ∈ (m s).1, r ∈ (f x.1 x.2).1}, (m s).2 ∨ ∃ x ∈ (m s).1, (f x.1 x.2).2) := rfl

/-- Binding after a computation with a single outcome (x86 `nd_bind_one`). -/
theorem nd_bind_oneSc {m : Fl4Spec.NonDet σ α} {s s' : σ} {a : α} (h : m s = ({(a, s')}, False))
    (f : α → Fl4Spec.NonDet σ β) : (m >>= f) s = f a s' := by
  rw [nd_bind_applySc, h]
  ext <;> simp

theorem nd_gets_bindSc (g : σ → α) (f : α → Fl4Spec.NonDet σ β) (s : σ) :
    (Fl4Spec.NonDet.gets g >>= f) s = f (g s) s := by
  rw [nd_bind_applySc]; ext <;> simp [Fl4Spec.NonDet.gets]

end

/-! ## The SC accessors (x86 `ScSpec`, `ScBudgetSpec`) -/

section Spec
open Fl4SpecA64
variable {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}

theorem getObject_eqSc {o : KernelObject} (hk : σ.kheap p = some o) :
    getObject (Z := Unit) p σ = ({(o, σ)}, False) := by
  simp [getObject, Fl4Spec.NonDet.getsThe, readObject, hk, Fl4Spec.NonDet.assertOpt]; rfl

theorem setObject_eqSc {o o' : KernelObject} (hk : σ.kheap p = some o) (ht : aType o = aType o') :
    setObject (Z := Unit) p o' σ = ({((), updKSc σ p o')}, False) := by
  unfold setObject
  show (getObject p >>= _) σ = _
  rw [nd_bind_oneSc (getObject_eqSc hk)]
  show (Fl4Spec.NonDet.assert _ >>= _) σ = _
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.assert (σ := State Unit) (aType o = aType o') σ = ({((), σ)}, False) by
    simp [Fl4Spec.NonDet.assert, ht])]
  show (Fl4Spec.NonDet.get >>= _) σ = _
  rw [nd_bind_oneSc (show (Fl4Spec.NonDet.get : Fl4Spec.NonDet (State Unit) (State Unit)) σ = ({(σ, σ)}, False)
    from rfl)]
  rfl

theorem getSchedContext_eqA (hk : σ.kheap p = some (.schedContext x n)) :
    getSchedContext (Z := Unit) p σ = ({(x, σ)}, False) := by
  unfold getSchedContext
  rw [nd_bind_oneSc (getObject_eqSc hk)]; rfl

theorem readSchedContext_eqA (hk : σ.kheap p = some (.schedContext x n)) :
    readSchedContext (Z := Unit) p σ = some x := by
  show Option.bind (readObject p σ) (fun k => (match k with
    | .schedContext sc _ => Fl4Spec.Lookup.oreturn sc
    | _ => Fl4Spec.Lookup.ofail) σ) = _
  simp [readObject, hk, Fl4Spec.Lookup.oreturn]

theorem isRoundRobin_eqA (hk : σ.kheap p = some (.schedContext x n)) :
    isRoundRobin (Z := Unit) p σ = ({(decide (x.scPeriod = 0), σ)}, False) := by
  unfold isRoundRobin
  rw [nd_bind_oneSc (getSchedContext_eqA hk)]; rfl

theorem readRefillHead_eqA (hk : σ.kheap p = some (.schedContext x n)) (hne : x.scRefills ≠ []) :
    readRefillHead (Z := Unit) p σ = some (refillHd x) := by
  show Option.bind (readSchedContext p σ) (fun sc => Option.bind (Fl4Spec.Lookup.oassert (sc.scRefills ≠ []) σ)
    (fun _ => Fl4Spec.Lookup.oreturn (refillHd sc) σ)) = _
  rw [readSchedContext_eqA hk]
  simp [Fl4Spec.Lookup.oassert, hne, Fl4Spec.Lookup.oreturn]

theorem getRefillHead_eqA (hk : σ.kheap p = some (.schedContext x n)) (hne : x.scRefills ≠ []) :
    getRefillHead (Z := Unit) p σ = ({(refillHd x, σ)}, False) := by
  simp [getRefillHead, Fl4Spec.NonDet.getsThe, readRefillHead_eqA hk hne, Fl4Spec.NonDet.assertOpt]; rfl

theorem getRefillTail_eqA (hk : σ.kheap p = some (.schedContext x n)) (hne : x.scRefills ≠ []) :
    getRefillTail (Z := Unit) p σ = ({(refillTl x, σ)}, False) := by
  have : readRefillTail (Z := Unit) p σ = some (refillTl x) := by
    show Option.bind (readSchedContext p σ) (fun sc => Option.bind (Fl4Spec.Lookup.oassert (sc.scRefills ≠ []) σ)
      (fun _ => Fl4Spec.Lookup.oreturn (refillTl sc) σ)) = _
    rw [readSchedContext_eqA hk]
    simp [Fl4Spec.Lookup.oassert, hne, Fl4Spec.Lookup.oreturn]
  simp [getRefillTail, Fl4Spec.NonDet.getsThe, this, Fl4Spec.NonDet.assertOpt]; rfl

theorem getScRefillReady_eqA (hk : σ.kheap p = some (.schedContext x n)) (hne : x.scRefills ≠ []) :
    getScRefillReady (Z := Unit) p σ = ({(refillReady σ.curTime (refillHd x), σ)}, False) := by
  have : readScRefillReady (Z := Unit) p σ = some (refillReady σ.curTime (refillHd x)) := by
    show Option.bind (readRefillHead p σ) (fun h => Option.bind (Fl4Spec.Lookup.asks
      (fun s : State Unit => s.curTime) σ) (fun ct => Fl4Spec.Lookup.oreturn (refillReady ct h) σ)) = _
    rw [readRefillHead_eqA hk hne]; rfl
  simp [getScRefillReady, Fl4Spec.NonDet.getsThe, this, Fl4Spec.NonDet.assertOpt]; rfl

theorem getScRefillSufficient_eqA (hk : σ.kheap p = some (.schedContext x n)) (hne : x.scRefills ≠ [])
    (u : Ticks) :
    getScRefillSufficient (Z := Unit) p u σ = ({(refillSufficient u (refillHd x), σ)}, False) := by
  have : readScRefillSufficient (Z := Unit) p u σ = some (refillSufficient u (refillHd x)) := by
    show Option.bind (readRefillHead p σ) (fun h => Fl4Spec.Lookup.oreturn (refillSufficient u h) σ) = _
    rw [readRefillHead_eqA hk hne]; rfl
  simp [getScRefillSufficient, Fl4Spec.NonDet.getsThe, this, Fl4Spec.NonDet.assertOpt]; rfl

theorem getScActive_eqA (hk : σ.kheap p = some (.schedContext x n)) :
    getScActive (Z := Unit) p σ = ({(scActive x, σ)}, False) := by
  have : readScActive (Z := Unit) p σ = some (scActive x) := by
    show Option.bind (readSchedContext p σ) (fun sc => Fl4Spec.Lookup.oreturn (scActive sc) σ) = _
    rw [readSchedContext_eqA hk]; rfl
  simp [getScActive, Fl4Spec.NonDet.getsThe, this, Fl4Spec.NonDet.assertOpt]; rfl

theorem updateSchedContext_eqA (hk : σ.kheap p = some (.schedContext x n)) (f : SchedContext → SchedContext) :
    updateSchedContext (Z := Unit) p f σ = ({((), updKSc σ p (.schedContext (f x) n))}, False) := by
  unfold updateSchedContext
  rw [nd_bind_oneSc (getObject_eqSc hk)]
  exact setObject_eqSc hk rfl

theorem updateRefillHd_eqA (hk : σ.kheap p = some (.schedContext x n)) (f : Refill → Refill) :
    updateRefillHd (Z := Unit) p f σ =
      ({((), updKSc σ p (.schedContext { x with scRefills := f (the x.scRefills.head?) :: x.scRefills.tail } n))},
        False) :=
  updateSchedContext_eqA hk _

theorem updateRefillTl_eqA (hk : σ.kheap p = some (.schedContext x n)) (f : Refill → Refill) :
    updateRefillTl (Z := Unit) p f σ =
      ({((), updKSc σ p (.schedContext
        { x with scRefills := x.scRefills.dropLast ++ [f (the x.scRefills.getLast?)] } n))}, False) :=
  updateSchedContext_eqA hk _

theorem refillPopHead_eqA (hk : σ.kheap p = some (.schedContext x n)) (hne : x.scRefills ≠ []) :
    refillPopHead (Z := Unit) p σ =
      ({(refillHd x, updKSc σ p (.schedContext { x with scRefills := x.scRefills.tail } n))}, False) := by
  unfold refillPopHead
  rw [nd_bind_oneSc (getRefillHead_eqA hk hne), nd_bind_oneSc (updateSchedContext_eqA hk _)]; rfl

theorem updKSc_updKSc (σ : State Unit) (p : ObjRef) (o o' : KernelObject) :
    updKSc (updKSc σ p o) p o' = updKSc σ p o' := by
  simp [updKSc]

theorem updKSc_same (σ : State Unit) (p : ObjRef) (o : KernelObject) : (updKSc σ p o).kheap p = some o := by
  simp

end Spec

/-! ## The ring as a list (x86 `ScSpec`, `ScUnblock`, `ScRing`, `ScBudgetSpec`) -/

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

/-- A default refill (x86 `zR`). -/
def zRA : sporadic.Refill := ⟨0#u64, 0#u64⟩

theorem refills_lengthA (s : S) (sc : obj.Sc) : (L.refills s sc).length = L.size s sc := by
  simp [LawfulStore.refills]

theorem refills_consA {s : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb) :
    L.refills s sc = L.rf s sc 0 :: (List.range (L.size s sc - 1)).map (fun k => L.rf s sc (k + 1)) := by
  unfold LawfulStore.refills
  obtain ⟨m, hm⟩ : ∃ m, L.size s sc = m + 1 := ⟨L.size s sc - 1, by have := hW.size_pos; omega⟩
  rw [hm, List.range_succ_eq_map]
  simp

theorem refills_neA {s : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb) :
    (L.refills s sc).map toRefillA ≠ [] := by
  rw [refills_consA hW]; simp

theorem rf0_eqA {s : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb) :
    L.rf s sc 0 = L.refill s sc (L.rhead s sc) := by rw [LawfulStore.rf, hW.ix_zero]

theorem refillHd_eqA {s : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb) {x : Fl4SpecA64.SchedContext}
    (hx : x.scRefills = (L.refills s sc).map toRefillA) :
    Fl4SpecA64.refillHd x = toRefillA (L.refill s sc (L.rhead s sc)) := by
  unfold Fl4SpecA64.refillHd; rw [hx, refills_consA hW, ← rf0_eqA hW]; rfl

theorem refills_ofA {s : S} {sc : obj.Sc} {m : Nat} {g : Nat → sporadic.Refill} (hm : L.size s sc = m)
    (hg : ∀ k < m, L.rf s sc k = g k) : L.refills s sc = (List.range m).map g := by
  unfold LawfulStore.refills; rw [hm]
  exact List.map_congr_left fun k hk => hg k (List.mem_range.1 hk)

theorem refills_set_headA {s : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb) (r : sporadic.Refill) :
    (List.range (L.size s sc)).map (fun k => if k = 0 then r else L.rf s sc k) = r :: (L.refills s sc).tail := by
  rw [refills_consA hW]
  obtain ⟨m, hm⟩ : ∃ m, L.size s sc = m + 1 := ⟨L.size s sc - 1, by have := hW.size_pos; omega⟩
  rw [hm, List.range_succ_eq_map]; simp

theorem refills_tail_eqA {s : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb) :
    L.refill s sc (L.rtail s sc) = (L.refills s sc).getLastD zRA := by
  unfold LawfulStore.refills
  obtain ⟨m, hm⟩ : ∃ m, L.size s sc = m + 1 := ⟨L.size s sc - 1, by have := hW.size_pos; omega⟩
  rw [hm, List.range_succ, List.map_append, List.map_singleton, List.getLastD_eq_getLast?,
    List.getLast?_append, List.getLast?_singleton]
  simp only [Option.some_or]
  rw [← hW.ix_last, hm, Nat.add_sub_cancel]; rfl

theorem head_eqA {s : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb) :
    L.refill s sc (L.rhead s sc) = (L.refills s sc).headD zRA := by
  rw [refills_consA hW, ← rf0_eqA hW]; rfl

theorem refills_set_tailA {s : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb) (r : sporadic.Refill) :
    L.refills (L.putS s sc (L.rtail s sc) r) sc = (L.refills s sc).dropLast ++ [r] := by
  rw [refills_ofA (hW.size_putS hW.tail_lt) (fun k hk => hW.rf_set_tail (by have := hW.size_le; omega))]
  unfold LawfulStore.refills
  obtain ⟨m, hm⟩ : ∃ m, L.size s sc = m + 1 := ⟨L.size s sc - 1, by have := hW.size_pos; omega⟩
  rw [hm, List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton,
    List.dropLast_concat, Nat.add_sub_cancel, if_pos rfl]
  congr 1
  exact List.map_congr_left fun k hk => by rw [if_neg (by have := List.mem_range.1 hk; omega)]

theorem refills_popA {s s' : S} {sc : obj.Sc} {sb : Nat} (hW : RefillsWF st s sc sb)
    (hne : L.rhead s sc ≠ L.rtail s sc)
    (hs' : s' = L.wr s (headA sc) (nextIdx (L.rmax s sc) (L.rhead s sc))) :
    L.refills s' sc = (L.refills s sc).tail := by
  obtain ⟨hn, hrf, -, -⟩ := hW.pop hne hs'
  rw [refills_ofA hn (fun k _ => hrf k)]
  unfold LawfulStore.refills
  obtain ⟨m, hm⟩ : ∃ m, L.size s sc = m + 1 := ⟨L.size s sc - 1, by have := hW.size_pos; omega⟩
  rw [hm, Nat.add_sub_cancel, List.range_succ_eq_map]
  simp [Function.comp]

end

/-! ## `refill_reset_rr` on the list (x86 `ScCharge2`) -/

/-- `refill_reset_rr` on the list: the tail's amount moves to the head (x86 `rrResetL`). -/
def rrResetLA (rs : List sporadic.Refill) : List sporadic.Refill :=
  ((⟨(rs.headD zRA).time, core.num.U64.wrapping_add (rs.headD zRA).amount (rs.getLastD zRA).amount⟩ :
    sporadic.Refill) :: rs.tail).dropLast ++ [⟨(rs.getLastD zRA).time, 0#u64⟩]

theorem the_getLast_mapA {rs : List sporadic.Refill} (hne : rs ≠ []) :
    Fl4SpecA64.the (rs.map toRefillA).getLast? = toRefillA (rs.getLastD zRA) := by
  rw [List.getLast?_map, List.getLast?_eq_getLast hne]
  simp [List.getLastD_eq_getLast?, List.getLast?_eq_getLast hne]; rfl

theorem the_getLast_cons_mapA (X : Fl4SpecA64.Refill) {l : List sporadic.Refill} (hl : l ≠ []) :
    Fl4SpecA64.the (X :: l.map toRefillA).getLast? = toRefillA (l.getLastD zRA) := by
  obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [List.map_cons, List.getLast?_cons_cons, ← List.map_cons]
  exact the_getLast_mapA (by simp)

theorem refillHd_mapA {x : Fl4SpecA64.SchedContext} {rs : List sporadic.Refill}
    (hx : x.scRefills = rs.map toRefillA) (hne : rs ≠ []) : Fl4SpecA64.refillHd x = toRefillA (rs.headD zRA) := by
  unfold Fl4SpecA64.refillHd; rw [hx]
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne; rfl

theorem the_someA {α : Type} [Nonempty α] (x : α) : Fl4SpecA64.the (some x) = x := rfl

/-- **`refill_reset_rr` on a related SC** (x86 `refillResetRr_eq`). -/
theorem refillResetRr_eqA {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.SchedContext}
    {n : Nat} (hk : σ.kheap p = some (.schedContext x n)) {rs : List sporadic.Refill}
    (hx : x.scRefills = rs.map toRefillA) (hne : rs ≠ []) :
    Fl4SpecA64.refillResetRr (Z := Unit) p σ =
      ({((), updKSc σ p (.schedContext { x with scRefills := (rrResetLA rs).map toRefillA } n))}, False) := by
  have hne' : x.scRefills ≠ [] := by rw [hx]; simpa using hne
  have hd : Fl4SpecA64.refillHd x = toRefillA (rs.headD zRA) := refillHd_mapA hx hne
  have tl : Fl4SpecA64.refillTl x = toRefillA (rs.getLastD zRA) := by
    unfold Fl4SpecA64.refillTl; rw [hx]; exact the_getLast_mapA hne
  unfold Fl4SpecA64.refillResetRr
  rw [nd_bind_oneSc (getRefillHead_eqA hk hne'), nd_bind_oneSc (getRefillTail_eqA hk hne'), hd, tl,
    nd_bind_oneSc (updateRefillHd_eqA hk _)]
  rw [updateRefillTl_eqA (updKSc_same _ _ _), updKSc_updKSc]
  congr 4
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [hx]
  cases l with
  | nil => simp [rrResetLA, Fl4SpecA64.the, toRefillA, zRA, core.num.U64.wrapping_add_bv_eq]
  | cons b l =>
    simp only [List.map_cons, List.head?_cons, the_someA, List.tail_cons]
    rw [← List.map_cons, the_getLast_cons_mapA _ (by simp)]
    simp [rrResetLA, toRefillA, core.num.U64.wrapping_add_bv_eq, List.dropLast_cons_of_ne_nil]

end

end Fl4ProofsA64.P3.Sched
