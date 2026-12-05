/- P3 (AArch64): the four heap projections used to rebuild the reply stack after a pop. -/
import Fl4ProofsA64.P3.IpcScPopReadA

open Aeneas Aeneas.Std
namespace Fl4ProofsA64.P3.Endp
open Fl4SpecA64 Sched

set_option maxHeartbeats 300000 in
theorem popHeapScA {σ : State Unit} {p r : ObjRef} {x : SchedContext} {n : Nat} :
    (popStA σ p x n r).kheap p = some (.schedContext { x with scReplies := x.scReplies.tail } n) := by
  let l := x.scReplies.tail
  let rep := repStA σ p x n l
  let fixed := fixHdA rep p l
  let result := rscA fixed r none
  have finish : popStA σ p x n r = result := rfl
  have repHeap : rep.kheap p = some (.schedContext { x with scReplies := x.scReplies.tail } n) := by
    change Function.update σ.kheap p (some (.schedContext { x with scReplies := l } n)) p = _
    exact Function.update_self _ _ _
  have fixedHeap : fixed.kheap p = some (.schedContext { x with scReplies := x.scReplies.tail } n) :=
    (fixHdA_sc (σ := rep) (N := p) (l := l) (q := p)).2 repHeap
  have resultHeap : result.kheap p = some (.schedContext { x with scReplies := x.scReplies.tail } n) :=
    (rscA_sc (σ := fixed) (p := r) (v := none) (q := p)).2 fixedHeap
  exact (congrArg (fun st : State Unit => st.kheap p) finish).trans resultHeap

set_option maxHeartbeats 300000 in
theorem popHeapOtherA {σ : State Unit} {p r q : ObjRef} {x : SchedContext} {n : Nat}
    (hqp : q ≠ p) (hqr : q ≠ r) (hqHead : x.scReplies.tail.head? ≠ some q) :
    (popStA σ p x n r).kheap q = σ.kheap q := by
  let l := x.scReplies.tail
  let rep := repStA σ p x n l
  let fixed := fixHdA rep p l
  let result := rscA fixed r none
  have finish : popStA σ p x n r = result := rfl
  have repKeep : rep.kheap q = σ.kheap q := repStA_ne hqp
  have fixedKeep : fixed.kheap q = rep.kheap q := by
    cases hl : l with
    | nil =>
      have e : fixed = rep := (congrArg (fixHdA rep p) hl).trans (fixHdA_nil rep p)
      exact congrArg (fun s : State Unit => s.kheap q) e
    | cons h tl =>
      have ne : q ≠ h := by
        intro e
        apply hqHead
        exact (congrArg List.head? hl).trans (congrArg some e.symm)
      have e : fixed = rscA rep h (some p) := (congrArg (fixHdA rep p) hl).trans (fixHdA_cons rep p h tl)
      exact (congrArg (fun s : State Unit => s.kheap q) e).trans (rscA_ne (some p) ne)
  have resultKeep : result.kheap q = fixed.kheap q := rscA_ne none hqr
  exact (congrArg (fun s : State Unit => s.kheap q) finish).trans (resultKeep.trans (fixedKeep.trans repKeep))

set_option maxHeartbeats 300000 in
theorem popHeapRemovedA {σ : State Unit} {p r : ObjRef} {x : SchedContext} {n : Nat}
    {xr : Reply} (hk : σ.kheap p = some (.schedContext x n))
    (hr : σ.kheap r = some (.reply xr)) (hqHead : x.scReplies.tail.head? ≠ some r) :
    (popStA σ p x n r).kheap r = some (.reply { xr with replySc := none }) := by
  let l := x.scReplies.tail
  let rep := repStA σ p x n l
  let fixed := fixHdA rep p l
  let result := rscA fixed r none
  have finish : popStA σ p x n r = result := rfl
  have hrp : r ≠ p := by
    intro e
    rw [e, hk] at hr
    cases hr
  have repKeep : rep.kheap r = σ.kheap r := repStA_ne hrp
  have fixedKeep : fixed.kheap r = rep.kheap r := by
    cases hl : l with
    | nil =>
      have e : fixed = rep := (congrArg (fixHdA rep p) hl).trans (fixHdA_nil rep p)
      exact congrArg (fun s : State Unit => s.kheap r) e
    | cons h tl =>
      have ne : r ≠ h := by
        intro e
        apply hqHead
        exact (congrArg List.head? hl).trans (congrArg some e.symm)
      have e : fixed = rscA rep h (some p) := (congrArg (fixHdA rep p) hl).trans (fixHdA_cons rep p h tl)
      exact (congrArg (fun s : State Unit => s.kheap r) e).trans (rscA_ne (some p) ne)
  have fixedHeap : fixed.kheap r = some (.reply xr) := fixedKeep.trans (repKeep.trans hr)
  have resultState : result = updKSc fixed r (.reply { xr with replySc := none }) := rscA_of fixedHeap none
  have resultHeap : result.kheap r = some (.reply { xr with replySc := none }) :=
    (congrArg (fun s : State Unit => s.kheap r) resultState).trans (Function.update_self _ _ _)
  exact (congrArg (fun s : State Unit => s.kheap r) finish).trans resultHeap

set_option maxHeartbeats 300000 in
theorem popHeapSuccessorA {σ : State Unit} {p r d : ObjRef} {x : SchedContext} {n : Nat}
    {xd : Reply} (hk : σ.kheap p = some (.schedContext x n))
    (hd : σ.kheap d = some (.reply xd)) (hh : x.scReplies.tail.head? = some d) (hne : d ≠ r) :
    (popStA σ p x n r).kheap d = some (.reply { xd with replySc := some p }) := by
  let l := x.scReplies.tail
  let rep := repStA σ p x n l
  let fixed := fixHdA rep p l
  let result := rscA fixed r none
  have finish : popStA σ p x n r = result := rfl
  have hdp : d ≠ p := by
    intro e
    rw [e, hk] at hd
    cases hd
  have repHeap : rep.kheap d = some (.reply xd) := (repStA_ne hdp).trans hd
  have fixedState : fixed = rscA rep d (some p) := by
    cases hl : l with
    | nil =>
      have e : (none : Option ObjRef) = some d := (congrArg List.head? hl).symm.trans hh
      cases e
    | cons h tl =>
      have e : h = d := Option.some.inj ((congrArg List.head? hl).symm.trans hh)
      exact ((congrArg (fixHdA rep p) hl).trans (fixHdA_cons rep p h tl)).trans
        (congrArg (fun o : ObjRef => rscA rep o (some p)) e)
  have fixedWrite : rscA rep d (some p) = updKSc rep d (.reply { xd with replySc := some p }) :=
    rscA_of repHeap (some p)
  have fixedHeap : fixed.kheap d = some (.reply { xd with replySc := some p }) :=
    (congrArg (fun st : State Unit => st.kheap d) (fixedState.trans fixedWrite)).trans (Function.update_self _ _ _)
  have resultKeep : result.kheap d = fixed.kheap d := rscA_ne none hne
  exact (congrArg (fun s : State Unit => s.kheap d) finish).trans (resultKeep.trans fixedHeap)

set_option maxHeartbeats 300000 in
theorem popHeapWords {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    {r : U64} {rest : List U64}
    (hk : σ.kheap p = some (.schedContext x n))
    (hL : x.scReplies = specPtr r :: rest.map specPtr) (hnd : (r :: rest).Nodup)
    {xr : Reply} (hkr : σ.kheap (specPtr r) = some (.reply xr)) :
    let σ' := popStA σ p x n (specPtr r)
    σ'.kheap p = some (.schedContext { x with scReplies := x.scReplies.tail } n) ∧
    (∀ q, q ≠ p → q ≠ specPtr r → (∀ d, rest.head? = some d → q ≠ specPtr d) →
      σ'.kheap q = σ.kheap q) ∧
    σ'.kheap (specPtr r) = some (.reply { xr with replySc := none }) ∧
    (∀ d y, rest.head? = some d → σ.kheap (specPtr d) = some (.reply y) →
      σ'.kheap (specPtr d) = some (.reply { y with replySc := some p })) := by
  have heads : x.scReplies.tail.head? = rest.head?.map specPtr := by
    simp only [hL, List.tail_cons, List.head?_map]
  have offHead (q : ObjRef) (h : ∀ d, rest.head? = some d → q ≠ specPtr d) :
      x.scReplies.tail.head? ≠ some q := by
    intro e
    rw [heads] at e
    cases hl : rest.head? with
    | none => rw [hl] at e; cases e
    | some d =>
      rw [hl] at e
      exact h d hl (Option.some.inj e).symm
  have absent : r ∉ rest := (List.nodup_cons.1 hnd).1
  have awayR : x.scReplies.tail.head? ≠ some (specPtr r) :=
    offHead _ fun d hd e => absent (specPtr_inj e ▸ List.mem_of_mem_head? hd)
  refine ⟨popHeapScA, fun q hp hr hd => popHeapOtherA hp hr (offHead q hd),
    popHeapRemovedA hk hkr awayR, ?_⟩
  intro d y hd ky
  have oldHead : x.scReplies.tail.head? = some (specPtr d) := by rw [heads, hd]; rfl
  have ne : specPtr d ≠ specPtr r := fun e => absent (specPtr_inj e ▸ List.mem_of_mem_head? hd)
  exact popHeapSuccessorA hk ky oldHead ne

end Fl4ProofsA64.P3.Endp
