import Fl4Proofs.P3.VmOracle

/-!
Concrete signal-oracle readings at the precisely paired x86 scheduler
states. The covered TCBs have the executing core's affinity by
`SchedCore.aff`. Oracle preservation across a native step needs its
running-VM footprint. VMEnter separately relates its newly running guest.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}

/-- A TCB covered by the joint scheduler relation is on the executing core. -/
theorem JAtZB.onCoreTcb {Z : XSets} {H : P1.Heap} {Cs Ac D : Set U64} {Lst : U64 → List U64}
    {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {t : Fl4Spec.ObjRef} {x : Fl4Spec.Tcb} (hk : σ.kheap t = some (.tcb x)) :
    v3OnCore st s t = true := by
  obtain ⟨u, hu, rfl⟩ := B.obj.tcb t x hk
  obtain ⟨Q, R, hC, _⟩ := B.xtop.fin.1.1.1.lists
  have e : ({ bv := u.bv } : U64) = u := by cases u; rfl
  unfold v3OnCore
  simp only [e, hC.aff u hu, hC.cur, decide_true]

/-- Two matched scheduler states give the same entry pair on surviving guests.
On-core readings are supplied by the scheduler relation at each state. -/
theorem JAtZB.vmOrcOfEntry {Z Z' : XSets} {H H' : P1.Heap} {Cs Cs' Ac Ac' D D' : Set U64}
    {Lst Lst' : U64 → List U64} {s s' : S} {a a' : A} {σ σ' : Fl4Spec.State Unit}
    (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (B' : JAtZB (L := L) arI AR Z' H' Cs' Ac' Lst' D' s' a' σ')
    (hT : ∀ t x, σ'.kheap t = some (.tcb x) → x.tcbState = .runningVM →
      ∃ y, σ.kheap t = some (.tcb y)) :
    VmOrc st (v3OnCore st s) (v3RemCur st s) s' σ' := by
  intro t x hk hx
  obtain ⟨y, hy⟩ := hT t x hk hx
  have h0 := B.onCoreTcb hy
  exact ⟨h0.trans (B'.onCoreTcb hk).symm, fun h => by rw [h0] at h; cases h⟩

/-- At related scheduler states the oracle remains valid for any running
guest that already had a running VM at the previous read. -/
theorem JAtZB.vmOrcAcross {Z Z' : XSets} {H H' : P1.Heap} {Cs Cs' Ac Ac' D D' : Set U64}
    {Lst Lst' : U64 → List U64} {s s' : S} {a a' : A} {σ σ' : Fl4Spec.State Unit}
    (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (B' : JAtZB (L := L) arI AR Z' H' Cs' Ac' Lst' D' s' a' σ')
    {on rc : Fl4Spec.ObjRef → Bool} (hO : VmOrc st on rc s σ) (hR : RvmSub σ σ') :
    VmOrc st on rc s' σ' := by
  intro t x hk hx
  obtain ⟨y, hy, hry⟩ := hR t x hk hx
  have h0 := (hO t y hy hry).1.trans (B.onCoreTcb hy)
  exact ⟨h0.trans (B'.onCoreTcb hk).symm, fun h => by rw [h0] at h; cases h⟩


end

end Fl4Proofs.P3
