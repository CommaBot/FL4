/-
P3 (aarch64, A64-P3-IPC gen 1): **how the notification relation joins `JAtZA`** (no x86 counterpart: x86's
`NtfnStateRel` sits beside `JAtZB` with its own ghost `N`).

`P3/NtfnRelA` restates two JointA definitions so that `JointA` can later import it; here they are shown equal, and
its placement hypothesis `NPlaced` is derived from `JAtZA`'s `PlaceA`:

* `tsCode_eqA : Notif.tsCode = tsCodeA`, `optRef_eqA : Notif.optRef = optRefA`: `TcbRel1.st` reads the word
  `SchedRelA.tcb` reads, with the same code;
* `nPlaced_ofA`: `NPlaced Z.T N` at `J : JAtZA` for notifications that are `th` objects of kind `other 64`
  (`PlaceA.align` / `fit` / `apart`), given that the TCBs are nonzero (`hnz`, the same decode-site fact as
  `FrontEndExtraA`'s `hnz`, to be folded into `PlaceA` at S3's `par/a64-p3del` merge);
* `NtfnStateRel.tcbSt` / `.tcbPrio`: at `JAtZA`, `TcbRel1`'s state and priority fields follow from `SchedRelA.tcb`
  / `SchedRestA.prio` for the same spec TCB, so only `blk` and `badge` are new when the relation becomes a `JAtZA`
  field.

Decode-site hypotheses: `hnz` (TCBs nonzero), `hN` (each notification is an `other 64` object of `th`). No named
premise.
-/
import Fl4ProofsA64.P3.NtfnRecvA
import Fl4ProofsA64.P3.JointA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Notif
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

theorem tsCode_eqA : tsCode = tsCodeA := by
  funext x
  cases x with
  | ext e => cases e; rfl
  | _ => rfl

theorem optRef_eqA : optRef = optRefA := by
  funext w; rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **`NPlaced` from `PlaceA`**: TCBs of `th` (nonzero, `hnz`) and notifications that are `other 64` objects of
`th`. -/
theorem nPlaced_ofA (J : JAtZA (L := L) AR Z s a σ m) (hnz : ∀ t ∈ Z.T, t ≠ 0#u64) {N : Set U64}
    (hN : ∀ n ∈ N, Z.th n = some (.other 64)) : NPlaced Z.T N := by
  have hT : ∀ t ∈ Z.T, Z.th t = some .tcb := fun t ht => (J.thT t).2 ht
  refine ⟨fun t ht => ⟨fun h0 => hnz t ht (UScalar.eq_of_val_eq (by simpa using h0)), ?_, ?_⟩,
    fun n hn => ⟨?_, ?_⟩, fun n hn t ht => ?_⟩
  · have := J.place.align t _ (hT t ht); simpa [ObjKindA.size] using this
  · have := J.place.fit t _ (hT t ht); simpa [ObjKindA.size] using this
  · have := J.place.align n _ (hN n hn); simpa [ObjKindA.size] using this
  · have := J.place.fit n _ (hN n hn); simpa [ObjKindA.size] using this
  · have hne : t ≠ n := by
      intro e; subst e
      have h1 := hN _ hn; rw [hT _ ht] at h1; cases h1
    have := J.place.apart t n _ _ (hT t ht) (hN n hn) hne
    simpa [ObjKindA.size] using this

/-- At `JAtZA`, `TcbRel1.st` is `SchedRelA.tcb`'s state code. -/
theorem NtfnStateRel.tcbSt (J : JAtZA (L := L) AR Z s a σ m) {t : U64} (ht : t ∈ Z.T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) : (L.mem s (stA t)).val = tsCode x.tcbState := by
  obtain ⟨y, hy, h1, -⟩ := J.sch.tcb t ht
  rw [hk] at hy; cases hy
  rw [tsCode_eqA]; exact h1

/-- At `JAtZA`, `TcbRel1.prio` is `SchedRestA.prio`. -/
theorem NtfnStateRel.tcbPrio (J : JAtZA (L := L) AR Z s a σ m) {t : U64} (ht : t ∈ Z.T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) : (L.mem s (prioA t)).val = x.tcbPriority.toNat := by
  obtain ⟨y, hy, -, -, h⟩ := J.rest.prio t ht
  rw [hk] at hy; cases hy
  exact h

end

end

end Fl4ProofsA64.P3.Notif
