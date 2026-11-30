/-
P3 (line mmuAD, gen 42b57, the Architect's ruling 02:11Z, step 4): **the VSpace finalisations' spec frame** (spec side
only, on top of `Fl4Spec`): every outcome of the spec's `arch_finalise_cap` (X64/VSpace l. 425) is `VsShr`-related to
its start (P3/EptFinRoot's `VsShr`: ASID-table entries only cleared, ASID-pool entries only removed, native page-table
objects rewritten into ones of the same type, every other object kept). So the guest-tagged pool entries only shrink
(`VsShr.entry` / `poolAt`), the VCPUs and the EPT tables are kept, and the TCBs are kept — what P3/EptFinRoot's
`VmEptState.ofVsW` asks of a VSpace cap's finalisation.

* Leaves: `setObject` of a native page-table object (`vsr_setPg`, over an object of the same type: P3/ScMaxKeep's
  `mk_setObject_mem`), `deleteAsid` (P3/EptFinRoot's `ept_deleteAsid_shr`), **`vsr_deleteAsidPool`** (the ASID-table
  entry cleared: the table read at the start is the table at the `modify`, carried as the step's invariant), machine
  operations and the CR3 write (no field `VsShr` reads).
* **`vsShr_archFinaliseCap`**: every arch cap, every finality; `vsShr_finaliseCap_arch` at `finaliseCap`.

Combinators: P3/SpecInvNativeScopeK's `IK` (`ik_step0`, `ik_unfold`). No named premise. New file (root import after
P3/VmDelFinNat).
-/
import Fl4Proofs.P3.EptFinRoot
import Fl4Proofs.P3.SpecInvNativeScopeF1
import Fl4Proofs.P3.ScMaxKeep
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3

noncomputable section

section
open Fl4Spec Fl4Proofs.P3.SInv

/-- A native page-table object rewritten into one of the same type. -/
theorem VsShr.of_setPg {σ : State Unit} {p : ObjRef} {a0 a : ArchKernelObj} (hk : σ.kheap p = some (.archObj a0))
    (h0 : PgT a0) (ha : PgT a) (ht : aaType a = aaType a0) :
    VsShr σ { σ with kheap := Function.update σ.kheap p (some (.archObj a)) } := by
  refine ⟨fun _ _ e => e, fun q => ?_⟩
  by_cases e : q = p
  · subst e; exact Or.inr (Or.inr ⟨a0, a, hk, by simp, h0, ha, ht⟩)
  · exact Or.inl (by simp [Function.update_of_ne e])

/-- **`set_object` of a native page-table object** (over one of the same type). -/
theorem vsr_setPg (σ0 : State Unit) (p : ObjRef) (a : ArchKernelObj) (ha : PgT a) :
    IK (VsShr σ0) (setObject (Z := Unit) p (.archObj a)) := by
  intro σ hσ x hx
  obtain ⟨k, hk, hty, e⟩ := MaxK.mk_setObject_mem hx
  rw [e]
  cases k with
  | archObj a0 =>
    have ht : aaType a0 = aaType a := by simpa [aType] using hty
    have h0 : PgT a0 := by
      cases a <;> (try exact ha.elim) <;> cases a0 <;> first | trivial | (simp only [aaType] at ht; done) |
        (simp only [aaType] at ht; split at ht <;> cases ht)
    exact hσ.trans (VsShr.of_setPg hk h0 ha ht.symm)
  | cnode r cs => simp only [aType] at hty; split at hty <;> cases hty
  | schedContext y n => simp only [aType] at hty; split at hty <;> cases hty
  | _ => simp [aType] at hty

theorem vsr_deleteAsid (σ0 : State Unit) (a r : ObjRef) : IK (VsShr σ0) (deleteAsid (Z := Unit) a r) :=
  fun σ hσ x hx => hσ.trans (ept_deleteAsid_shr a r σ x hx).vsShr

-- The leaves, for P3/SpecInvNativeScopeF1's `ns_auto` (its `ns_leaf`; the machine operations by its own `ns_leaf`).
macro_rules | `(tactic| ns_leaf) => `(tactic| with_reducible exact vsr_deleteAsid _ _ _)
macro_rules | `(tactic| ns_leaf) => `(tactic| ((with_reducible refine vsr_setPg _ _ _ ?_); trivial))

set_option maxHeartbeats 4000000 in
/-- **`delete_asid_pool` clears one ASID-table entry** (module docstring). -/
theorem vsr_deleteAsidPool (σ0 : State Unit) (b : Asid) (ptr : ObjRef) :
    IK (VsShr σ0) (deleteAsidPool (Z := Unit) b ptr) := by
  unfold deleteAsidPool
  refine ik_bind (ik_assert _) fun _ => ?_
  intro σ hσ x hx
  obtain ⟨y, hy, hx⟩ := hx
  rw [Set.mem_singleton_iff.1 hy] at hx
  dsimp only at hx
  generalize hT : σ.archState.x64AsidTable = T at hx
  -- the table read is the table until the `modify`, and the cleared table after it
  refine ((?_ : IK (fun σ' => VsShr σ0 σ' ∧ (σ'.archState.x64AsidTable = T ∨
      σ'.archState.x64AsidTable = Function.update T (asidHighBitsOf b) none)) _) σ ⟨hσ, Or.inl hT⟩ x hx).1
  ns_auto
  refine ik_modify fun σ' ⟨h1, h2⟩ => ⟨h1.trans ⟨fun hi p e => ?_, fun q => Or.inl rfl⟩, Or.inr rfl⟩
  change Function.update T (asidHighBitsOf b) none hi = some p at e
  by_cases hh : hi = asidHighBitsOf b
  · subst hh; simp at e
  · rw [Function.update_of_ne hh] at e
    rcases h2 with h2 | h2 <;> rw [h2]
    · exact e
    · rw [Function.update_of_ne hh]; exact e

macro_rules | `(tactic| ns_leaf) => `(tactic| with_reducible exact vsr_deleteAsidPool _ _ _)

set_option maxHeartbeats 4000000 in
/-- **Every outcome of `arch_finalise_cap` is `VsShr`-related to its start** (module docstring). -/
theorem vsShr_archFinaliseCap (ac : ArchCap) (b : Bool) (σ : State Unit) (x : (Cap × Cap) × State Unit)
    (hx : x ∈ (archFinaliseCap (Z := Unit) ac b σ).1) : VsShr σ x.2 := by
  have h : IK (VsShr σ) (archFinaliseCap (Z := Unit) ac b) := by
    unfold archFinaliseCap
    ns_auto
  exact h σ (VsShr.refl σ) x hx

/-- `vsShr_archFinaliseCap` at `finaliseCap`. -/
theorem vsShr_finaliseCap_arch {ac : ArchCap} {b : Bool} {σ : State Unit} {x : (Cap × Cap) × State Unit}
    (hx : x ∈ (finaliseCap (Z := Unit) (.archObjectCap ac) b σ).1) : VsShr σ x.2 :=
  vsShr_archFinaliseCap ac b σ x hx

end

end

end Fl4Proofs.P3
