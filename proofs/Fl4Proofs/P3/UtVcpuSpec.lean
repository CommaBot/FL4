/-
P3 (line mmuAD, gen 42b28; the Architect's ruling 2026-11-28 20:14Z, item 2): **the spec's heap after a VCPU retype
without a reset** — every outcome of `fl4InvokeUntypedV (.retype … false … (.archObject .vcpuObj) …)` (Ext/VirtFinalise:
`invoke_untyped`, then `setVcpu v (initVcpu virtKind)` on every new VCPU) is the source state with the window's
VCPUs added **already initialised** (`SpecAdd` with the object `.archObj (.vcpu (initVcpu virtKind))`), followed by a
CNode-only change (`CnK`, `KeepC`): the hook writes only the new objects, which `create_cap` does not touch.

* **`invokeUntypedV_noreset_vcpu`**: P3/UtEpXTop's `invokeUntyped_noreset_add` for the ported part, then the hook by
  P3/VirtRetVcpuPre's `mapMx_setVcpu_det` (the window holds the default VCPUs, of the VCPU type, after `create_cap`),
  the added state re-based on the initialised objects.

No named premise. New file; no existing statement changed.
-/
import Fl4Proofs.P3.UtEpXTop
import Fl4Proofs.P3.VirtRetVcpuPre
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Ipc Fl4Proofs.P3.VirtRetVcpuPre

noncomputable section

section Spec
open Fl4Spec

/-- **The spec's VCPU retype without a reset** (module docstring). -/
theorem invokeUntypedV_noreset_vcpu (sl : CslotPtr) (pb rb : ObjRef) (us : Nat) (slots : List CslotPtr) (dev : Bool)
    (σ : State Unit) (Ps : Set ObjRef) (hsl : sl.1 ∈ Ps) (hds : ∀ d ∈ slots, d.1 ∈ Ps)
    (hcn : ∀ p ∈ Ps, ∃ r cs, σ.kheap p = some (.cnode r cs))
    (hfree : ∀ q ∈ regionPtrs rb slots.length 32768, σ.kheap q = none) :
    NAll (fl4InvokeUntypedV (Z := Unit) (.retype sl false pb rb (.archObject .vcpuObj) us slots dev)).run σ
      (fun y => y.1 = .ok () ∧ ∃ σB, Sched.SpecAdd σ σB (fun q => q ∈ regionPtrs rb slots.length 32768)
        (fun _ => .archObj (.vcpu (initVcpu virtKind))) ∧ CnK σB y.2 ∧ KeepC σB y.2) := by
  have hb : 2 ^ fl4ObjBitsApi (.archObject .vcpuObj) us = 32768 := by rw [fl4ObjBitsApi_vcpu]; rfl
  have h0 := invokeUntyped_noreset_add fl4ObjBitsApi sl pb rb (.archObject .vcpuObj) us slots dev σ
    (by simp) (by simp) Ps hsl hds hcn (by rw [hb]; exact hfree)
  rw [hb] at h0
  unfold fl4InvokeUntypedV
  apply nallE_bind
  intro x hx
  obtain ⟨hx1, σB, hA, hcnk, hkc⟩ := h0 x hx
  rcases x with ⟨e | u, σf⟩
  · cases hx1
  dsimp only at hA hcnk hkc ⊢
  simp only [NonDet.when, if_pos rfl]
  apply nall_liftE
  rw [retypeAddrs_vcpu]
  set l := regionPtrs rb slots.length 32768 with hl
  set vI0 : KernelObject := .archObj (.vcpu (initVcpu virtKind)) with hvI0
  have hpre : ∀ v ∈ l, ∃ k, σf.kheap v = some k ∧ aType k = aType vI0 := by
    intro v hv
    have hB := (hA.new v hv).2
    rcases hcnk.2 v with e | ⟨r, cs, cs', e1, -⟩ | ⟨x, y, e1, -, -⟩
    · exact ⟨_, e.trans hB, by first | rfl | simp [defaultObject, aType, aaType]⟩
    · rw [hB] at e1; cases e1
    · rw [hB] at e1; cases e1
  refine nall_det (mapMx_setVcpu_det _ l σf hpre) ⟨rfl, ?_⟩
  -- the initialised VCPUs added at once
  set σB2 : State Unit := { σB with kheap := fun p => if p ∈ l then some vI0 else σB.kheap p } with hσB2
  have eO : ∀ p, p ∉ l → σB2.kheap p = σB.kheap p := fun p hp => by
    show (if p ∈ l then _ else _) = _; rw [if_neg hp]
  have eN : ∀ p, p ∈ l → σB2.kheap p = some vI0 := fun p hp => by
    show (if p ∈ l then _ else _) = _; rw [if_pos hp]
  refine ⟨σB2, ⟨hA.exst, ?_, fun p hp => ⟨(hA.new p hp).1, eN p hp⟩, fun p hp => (eO p hp).trans (hA.old p hp)⟩,
    ⟨?_, fun p => ?_⟩, fun p => ?_⟩
  · exact hA.abs
  · show abs0 { σf with kheap := fun p => if p ∈ l then some vI0 else σf.kheap p } = abs0 σB2
    exact hcnk.1
  · show ObjCn (σB2.kheap p) (if p ∈ l then some vI0 else σf.kheap p)
    by_cases hp : p ∈ l
    · rw [eN p hp, if_pos hp]; exact Or.inl rfl
    · rw [eO p hp, if_neg hp]; exact hcnk.2 p
  · by_cases hp : p ∈ l
    · left; show (if p ∈ l then some vI0 else σf.kheap p) = σB2.kheap p; rw [eN p hp, if_pos hp]
    · rcases hkc p with e | ⟨r, cs, cs', e1, e2⟩
      · left; show (if p ∈ l then some vI0 else σf.kheap p) = σB2.kheap p; rw [eO p hp, if_neg hp]; exact e
      · right
        refine ⟨r, cs, cs', by rw [eO p hp]; exact e1, ?_⟩
        show (if p ∈ l then some vI0 else σf.kheap p) = _
        rw [if_neg hp]; exact e2

end Spec

end

end Fl4Proofs.P3
