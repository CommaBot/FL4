/-
P3 (aarch64, Stage 4, line vsx-D, record step R_b): **the spec-side fields of the record after the pool page is
materialised** (`setCap` of the parent untyped, then `retypeRegion` of the empty ASID pool), the pool twin of
`P3/UtAsmSpecA`.

* `poolRt_freeShrinkA`: a free address after the step was free before and is off the pool page (the parent is now
  full). `hoth` is the same hypothesis as in `poolRt_objAllocA`.
* `PoolAsmSpecInA`: the step's side of these fields; `poolRt_asmSpecA` gives `UtAsmSpecOutA`.
* `poolRt_specObjA` / `poolRt_specFactsA`: the spec outcome `poolRetA (setObjA {σ with machineState := ms'} pp
  (cnode …)) frame` as a `UtNewObjA` from `{σ with machineState := ms'}`, and the heap facts of `PoolAsmSpecInA`.
  `ms'` is the machine state after `delete_objects`' memory zeroing, so the pool page's `underlyingMemory` may differ
  from `σ`'s.

No named premise: hypotheses only. New module.
-/
import Fl4ProofsA64.P3.Stage3PoolCapsA
import Fl4ProofsA64.P3.UtAsmSpecA
import Fl4ProofsA64.P3.AsidCtrlTopA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z Z' : XSetsA} {H : Heap} {OS OS' U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a : A} {σ σ' : State Unit} {m : McState} {x v frame base : U64}

/-- **A free address after MakePool's step was free before and is off the pool page.** -/
theorem poolRt_freeShrinkA (F : PoolSlotsA st OS OS' s s' x v frame base)
    (hoth : ∀ u ∈ OS, u ≠ x → ∀ q b f d, capA st s u = .Untyped q b f d →
      (frame.val + 4096 ≤ q.val ∨ q.val + 2 ^ b.val ≤ frame.val) ∨
        (q.val ≤ frame.val ∧ frame.val + 4096 ≤ q.val + f.val))
    {dev : Bool → Prop} {w : Nat} (h : UtFreeA st OS' s' dev w) :
    UtFreeA st OS s dev w ∧ ¬ (frame.val ≤ w ∧ w < frame.val + 4096) := by
  obtain ⟨u, hu, q, b, f, d, e, hd, a1, a2⟩ := h
  rcases F u hu with ⟨uo, uxe, -, k⟩ | ⟨-, k⟩ | ⟨-, k⟩
  · have e0 := k.symm.trans e
    refine ⟨⟨u, uo, q, b, f, d, e0, hd, a1, a2⟩, fun ⟨c1, c2⟩ => ?_⟩
    rcases hoth u uo uxe q b f d e0 with (g | g) | g <;> omega
  · have g := k.symm.trans e
    simp only [capability.Cap.Untyped.injEq] at g
    obtain ⟨g1, g2, g3, -⟩ := g
    rw [← g1, ← g3] at a1
    rw [← g1, ← g2] at a2
    have h12 : (12#u64 : U64).val = 12 := rfl
    have h4096 : (4096#u64 : U64).val = 4096 := rfl
    rw [h4096] at a1
    rw [h12] at a2
    omega
  · rw [k] at e; cases e

/-- The step's side of the spec-side fields, beyond the cap split (`PoolSlotsA`). -/
structure PoolAsmSpecInA (st : machine.Store S) [L : LawfulStore st] (Z Z' : XSetsA) (frame : U64) (s s' : S)
    (σ σ' : State Unit) (m : McState) : Prop where
  th : ∀ q k, Z.th q = some k → Z'.th q = some k
  cs : Z'.Cs = Z.Cs
  idleW : ∀ c ∈ Z.Cs, ∀ o : U64, (o = layout.node.IDLE_THREAD ∨ o = layout.node.IDLE_SC) →
    L.mem s' (L.nodeAt s' c o) = L.mem s (L.nodeAt s c o)
  /-- the spec creates no object off the pool page. -/
  kheapNone : ∀ q : U64, σ.kheap (specPtr q) = none → ¬ (frame.val ≤ q.val ∧ q.val < frame.val + 4096) →
    σ'.kheap (specPtr q) = none
  um : ∀ w, σ.machineState.underlyingMemory w = 0 → σ'.machineState.underlyingMemory w = 0
  cdt : σ'.cdt = σ.cdt
  orig : σ'.isOriginalCap = σ.isOriginalCap
  nul : ∀ sl, specCapAtA σ' sl = some .nullCap → specCapAtA σ sl = some .nullCap
  cnode : ∀ q r cs, σ'.kheap q = some (.cnode r cs) → wellFormedCnodeN r cs →
    ∃ cs0, σ.kheap q = some (.cnode r cs0) ∧ wellFormedCnodeN r cs0
  tcb : ∀ q y, σ'.kheap q = some (.tcb y) → ∃ y0, σ.kheap q = some (.tcb y0)
  asid : σ'.archState.armAsidTable = σ.archState.armAsidTable

/-- **The spec-side fields after MakePool's step**: the pool twin of `utRt_asmSpecA`. -/
theorem poolRt_asmSpecA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (F : PoolSlotsA st OS OS' s s' x v frame base)
    (hoth : ∀ u ∈ OS, u ≠ x → ∀ q b f d, capA st s u = .Untyped q b f d →
      (frame.val + 4096 ≤ q.val ∨ q.val + 2 ^ b.val ≤ frame.val) ∨
        (q.val ≤ frame.val ∧ frame.val + 4096 ≤ q.val + f.val))
    (K : PoolAsmSpecInA st Z Z' frame s s' σ σ' m) :
    UtAsmSpecOutA st Z' OS' ia ie s' σ' m := by
  have shrink : ∀ (dev : Bool → Prop) (w : Nat), UtFreeA st OS' s' dev w →
      UtFreeA st OS s dev w ∧ ¬ (frame.val ≤ w ∧ w < frame.val + 4096) :=
    fun _ _ h => poolRt_freeShrinkA F hoth h
  exact
    { specFree := ⟨fun q hq => K.kheapNone q (J.specFree.heap q (shrink _ _ hq).1) (shrink _ _ hq).2,
        fun c d e q hq => J.specFree.cdt c d (by rw [K.cdt] at e; exact e) q (shrink _ _ hq).1,
        fun c e q hq => J.specFree.orig c (by rw [K.orig] at e; exact e) q (shrink _ _ hq).1⟩
      specZero := fun w hw => K.um w (J.specZero w (shrink _ _ hw).1)
      origLive := utRt_origLiveA J.origLive K.th fun sl h => Or.inl (by rwa [K.orig] at h)
      nullOrig := fun sl e => by rw [K.orig]; exact J.nullOrig sl (K.nul sl e)
      finCov := utRt_finCovA J.finCov K.th (fun q r cs e w => Or.inl (K.cnode q r cs e w))
        (fun q y e => Or.inl (K.tcb q y e))
      tabInj := utRt_tabInjA J.tabInj K.asid
      idleAll := utRt_idleAllA J.idleAll K.cs rfl K.idleW }

/-- **The spec outcome of the step is a one-object creation** from the zeroed state: the parent's CNode is updated
and the empty ASID pool appears at `specPtr frame`. -/
theorem poolRt_specObjA {ms' : MachineState} {pp : ObjRef} {r : Nat} {cs cs' : CnodeContents}
    (fresh : σ.kheap (specPtr frame) = none) (hk : σ.kheap pp = some (.cnode r cs))
    (h' : σ' = poolRetA (setObjA { σ with machineState := ms' } pp (.cnode r cs')) frame) :
    UtNewObjA { σ with machineState := ms' } σ' (fun q => q = specPtr frame)
      (.archObj (.asidPool fun _ => none)) := by
  have hne : pp ≠ specPtr frame := fun e => by rw [e, fresh] at hk; cases hk
  have hk' : ∀ p, σ'.kheap p = if p = specPtr frame then some (.archObj (.asidPool fun _ => none))
      else if p = pp then some (.cnode r cs') else σ.kheap p := by
    intro p
    subst h'
    simp only [poolRetA, setObjA, Function.update_apply]
  refine ⟨fun p e => ?_, fun p e => ?_, fun p ko e nc => ?_, fun p ko e nc => ?_, ?_, ?_⟩
  · subst e; exact fresh
  · rw [hk', if_pos e]
  · have h1 : p ≠ specPtr frame := fun g => by
      have : σ.kheap (specPtr frame) = some ko := g ▸ e
      rw [fresh] at this; cases this
    have h2 : p ≠ pp := fun g => by
      have : σ.kheap pp = some ko := g ▸ e
      rw [hk] at this
      exact nc _ _ (Option.some.inj this).symm
    rw [hk', if_neg h1, if_neg h2]; exact e
  · rw [hk'] at e
    by_cases h1 : p = specPtr frame
    · rw [if_pos h1] at e
      exact Or.inr ⟨h1, (Option.some.inj e).symm⟩
    · rw [if_neg h1] at e
      by_cases h2 : p = pp
      · rw [if_pos h2] at e
        exact absurd (Option.some.inj e).symm (nc _ _)
      · rw [if_neg h2] at e
        exact Or.inl e
  · subst h'
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
  · subst h'; rfl

/-- The heap facts of `PoolAsmSpecInA` for the same outcome (`um`, `th`, `cs`, `idleW` and `nul` are the caller's). -/
theorem poolRt_specFactsA {ms' : MachineState} {pp : ObjRef} {r : Nat} {cs cs' : CnodeContents}
    (fresh : σ.kheap (specPtr frame) = none) (hk : σ.kheap pp = some (.cnode r cs)) (hw : wellFormedCnodeN r cs)
    (h' : σ' = poolRetA (setObjA { σ with machineState := ms' } pp (.cnode r cs')) frame) :
    (∀ q : U64, σ.kheap (specPtr q) = none → ¬ (frame.val ≤ q.val ∧ q.val < frame.val + 4096) →
      σ'.kheap (specPtr q) = none) ∧
    σ'.cdt = σ.cdt ∧ σ'.isOriginalCap = σ.isOriginalCap ∧
    (∀ q r' c, σ'.kheap q = some (.cnode r' c) → wellFormedCnodeN r' c →
      ∃ cs0, σ.kheap q = some (.cnode r' cs0) ∧ wellFormedCnodeN r' cs0) ∧
    (∀ q y, σ'.kheap q = some (.tcb y) → ∃ y0, σ.kheap q = some (.tcb y0)) ∧
    σ'.archState.armAsidTable = σ.archState.armAsidTable := by
  have hk' : ∀ p, σ'.kheap p = if p = specPtr frame then some (.archObj (.asidPool fun _ => none))
      else if p = pp then some (.cnode r cs') else σ.kheap p := by
    intro p
    subst h'
    simp only [poolRetA, setObjA, Function.update_apply]
  refine ⟨fun q hq off => ?_, by subst h'; rfl, by subst h'; rfl, fun q r' c e _ => ?_, fun q y e => ?_,
    by subst h'; rfl⟩
  · have h1 : specPtr q ≠ specPtr frame := fun g => by
      have gv : q = frame := by
        have := congrArg fl4Ptr g
        simpa only [fl4Ptr_specPtr] using this
      rw [gv] at off
      omega
    have h2 : specPtr q ≠ pp := fun g => by rw [← g, hq] at hk; cases hk
    rw [hk', if_neg h1, if_neg h2]; exact hq
  · rw [hk'] at e
    split_ifs at e with h1 h2
    · cases e
    · have g := Option.some.inj e
      simp only [KernelObject.cnode.injEq] at g
      obtain ⟨rfl, -⟩ := g
      exact ⟨cs, h2 ▸ hk, hw⟩
    · exact ⟨c, e, by assumption⟩
  · rw [hk'] at e
    split_ifs at e with h1 h2
    · cases e
    · cases e
    · exact ⟨y, e⟩

end

end Fl4ProofsA64.P3
