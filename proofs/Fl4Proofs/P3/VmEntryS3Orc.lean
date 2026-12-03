import Fl4Proofs.P3.VmHiRvm
import Fl4Proofs.P3.VmEntryS3Oracle
import Fl4Proofs.P3.VmPreempt

/-!
P3 (line mmuAD, Stage 3, 3.3 oracle, ruling item 3): **`VmOrc` at the preempted outcomes of the invocation**
(`KEntryArmsV.orc`'s statement, proved).

* `JHole.onCoreTcb`: a TCB of the spec at a preemption hole is on the executing core (the hole's `XTopAt`).
* `VmEptState.orcPre`: from `VmOrc` at the dispatch state, every preempted outcome `y` of
  `fl4HandleInvocationVF on rc true …` and every `VmEptPre` witness at `y.2` carry `VmOrc` at `(s1, y.2)`:
  `rvmSub_hiVF` (no thread becomes `runningVM`) and the hole's on-core fact. The oracle pair stays the one given
  at the dispatch state (no existential choice).

No named premise. [P] `ARKeep`, `ArchTotal`, `MachPlat`, `PPPlatA`, one domain (existing). New file.
-/
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open Classical fl4_core

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}

/-- A TCB of the spec at a preemption hole is on the executing core. -/
theorem JHole.onCoreTcb {Z : XSets} {H : P1.Heap} {Cs Ac D : Set U64} {Lst : U64 → List U64}
    {s0 : S} {a0 : A} {σ0 : Fl4Spec.State Unit} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (Hh : JHole (L := L) arI AR Z H Cs Ac Lst D s0 a0 σ0 s a σ)
    {t : Fl4Spec.ObjRef} {x : Fl4Spec.Tcb} (hk : σ.kheap t = some (.tcb x)) :
    v3OnCore st s t = true := by
  have hkh : σ.kheap = σ0.kheap := Hh.sfacts.2.2.2.2.1
  obtain ⟨u, hu, rfl⟩ := Hh.j0.obj.tcb t x (by rw [← hkh]; exact hk)
  obtain ⟨Q, R, hC, _⟩ := Hh.xtop.fin.1.1.1.lists
  have e : ({ bv := u.bv } : U64) = u := by cases u; rfl
  unfold v3OnCore
  simp only [e, hC.aff u hu, hC.cur, decide_true]

/-- **`VmOrc` at the preempted outcomes of the invocation** (module docstring). -/
theorem VmEptState.orcPre (hAK : ARKeep arI AR) (hA : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    (hM : MachPlat arI MR) (hPA : PPPlatA arI AR) {on rc : Fl4Spec.ObjRef → Bool}
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64}
    {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hO : VmOrc st on rc s σ)
    (call bl don fp : Bool) (cptr : Fl4Spec.CapRef)
    {y : Except Unit Unit × Fl4Spec.State Unit}
    (hy : y ∈ ((Fl4Spec.fl4HandleInvocationVF (Z := Unit) on rc true call bl don fp cptr).run σ).1)
    (hyE : y.1 = .error ()) {s1 : S} {a1 : A}
    (hP : ∃ (V X : Set U64) (XL : U64 → Nat), VmEptPre (L := L) arI V X XL AR MR s1 a1 y.2) :
    VmOrc st on rc s1 y.2 := by
  obtain ⟨V', X', XL', Z0, H0, Cs0, Ac0, Lst0, D0, s0, a0, σ0, ⟨J0, -, -, -, hR0, hV0, -⟩, hpp, hσ⟩ := hP
  have hw := J0.1.1.ppJHM hAK hA hnd hM hPA hR0 hV0
  rw [hpp, WP.spec_ok] at hw
  obtain ⟨s1', Ac1, Lst1, Hh, -⟩ := hw rfl y.2 hσ
  have hR : RvmSub σ y.2 := rvmSub_hiVF on rc true call bl don fp cptr σ y hy
  intro t x hk hr
  obtain ⟨x0, hk0, hr0⟩ := hR t x hk hr
  have h0 := (hO t x0 hk0 hr0).1.trans (J.1.1.onCoreTcb hk0)
  exact ⟨h0.trans (Hh.onCoreTcb hk).symm, fun h => by rw [h0] at h; cases h⟩

end

end Fl4Proofs.P3
