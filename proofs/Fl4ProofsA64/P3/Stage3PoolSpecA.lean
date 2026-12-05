/-
P3 (aarch64, Stage 4, line vsx-D): **the spec-side fields of the record after `ARMASIDControlMakePool`**, the pool
twin of `P3/UtAsmSpecA`. One transfer from the dropped record (after the caller's restart) to the post state: the
spec zeroes the pool page, updates CNodes (the parent's and the destination's caps), creates the empty ASID pool at
`specPtr frame` and enters it in the ASID table.

* `poolRt_freeShrinkA`: a free address after the step was free before and is off the pool page (the parent is now
  full). `hoth` is the same hypothesis as in `poolRt_objAllocA`.
* `PoolAsmSpecInA`: the step's side of these fields; `poolRt_asmSpecA` gives `UtAsmSpecOutA`.
* `poolRt_specObjA`: the heap change as a one-object creation (`UtNewObjA`), at the spec state with the old machine and
  arch state (`UtNewObjA` needs both unchanged).

No named premise: hypotheses only. New module.
-/
import Fl4ProofsA64.P3.Stage3PoolCapsA
import Fl4ProofsA64.P3.UtAsmSpecA
import Fl4ProofsA64.P3.UtFullIpcA
import Fl4ProofsA64.P3.FrameA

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
structure PoolAsmSpecInA (st : machine.Store S) [L : LawfulStore st] (Z Z' : XSetsA) (OS : Set U64) (frame : U64)
    (s s' : S) (σ σ' : State Unit) (m : McState) : Prop where
  th : ∀ q k, Z.th q = some k → Z'.th q = some k
  cs : Z'.Cs = Z.Cs
  idleW : ∀ c ∈ Z.Cs, ∀ o : U64, (o = layout.node.IDLE_THREAD ∨ o = layout.node.IDLE_SC) →
    L.mem s' (L.nodeAt s' c o) = L.mem s (L.nodeAt s c o)
  /-- the spec creates no object off the pool page. -/
  kheapNone : ∀ q : U64, σ.kheap (specPtr q) = none → ¬ (frame.val ≤ q.val ∧ q.val < frame.val + 4096) →
    σ'.kheap (specPtr q) = none
  um : ∀ w, σ.machineState.underlyingMemory w = 0 → σ'.machineState.underlyingMemory w = 0
  /-- a new CDT link names no free address. -/
  cdt : ∀ c d, σ'.cdt c = some d → σ.cdt c = some d ∨
    ∀ q : U64, UtFreeA st OS s (fun _ => True) q.val → c.1 ≠ specPtr q ∧ d.1 ≠ specPtr q
  /-- a new original cap names no free address, is a slot of the grown heap and is not null. -/
  orig : ∀ sl, σ'.isOriginalCap sl = true →
    (σ.isOriginalCap sl = true ∧ specCapAtA σ' sl = specCapAtA σ sl) ∨
      ((∀ q : U64, UtFreeA st OS s (fun _ => True) q.val → sl.1 ≠ specPtr q) ∧ AbsSlotA Z'.th sl ∧
        specCapAtA σ' sl ≠ some .nullCap)
  cnode : ∀ q r cs, σ'.kheap q = some (.cnode r cs) → wellFormedCnodeN r cs →
    ∃ cs0, σ.kheap q = some (.cnode r cs0) ∧ wellFormedCnodeN r cs0
  tcb : ∀ q y, σ'.kheap q = some (.tcb y) → ∃ y0, σ.kheap q = some (.tcb y0)
  /-- the ASID table stays injective (the new entry names the fresh pool). -/
  tabInj : ∀ i j r, σ'.archState.armAsidTable i = some r → σ'.archState.armAsidTable j = some r → i = j

/-- **The spec-side fields after MakePool**: the pool twin of `utRt_asmSpecA`. -/
theorem poolRt_asmSpecA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (F : PoolSlotsA st OS OS' s s' x v frame base)
    (hoth : ∀ u ∈ OS, u ≠ x → ∀ q b f d, capA st s u = .Untyped q b f d →
      (frame.val + 4096 ≤ q.val ∨ q.val + 2 ^ b.val ≤ frame.val) ∨
        (q.val ≤ frame.val ∧ frame.val + 4096 ≤ q.val + f.val))
    (K : PoolAsmSpecInA st Z Z' OS frame s s' σ σ' m) :
    UtAsmSpecOutA st Z' OS' ia ie s' σ' m := by
  have shrink : ∀ (dev : Bool → Prop) (w : Nat), UtFreeA st OS' s' dev w →
      UtFreeA st OS s dev w ∧ ¬ (frame.val ≤ w ∧ w < frame.val + 4096) :=
    fun _ _ h => poolRt_freeShrinkA F hoth h
  have orig' : ∀ sl, σ'.isOriginalCap sl = true → σ.isOriginalCap sl = true ∨ AbsSlotA Z'.th sl :=
    fun sl h => (K.orig sl h).imp And.left fun g => g.2.1
  exact
    { specFree := ⟨fun q hq => K.kheapNone q (J.specFree.heap q (shrink _ _ hq).1) (shrink _ _ hq).2,
        fun c d e q hq => (K.cdt c d e).elim (fun g => J.specFree.cdt c d g q (shrink _ _ hq).1)
          (fun g => g q (shrink _ _ hq).1),
        fun c e q hq => (K.orig c e).elim (fun g => J.specFree.orig c g.1 q (shrink _ _ hq).1)
          (fun g => g.1 q (shrink _ _ hq).1)⟩
      specZero := fun w hw => K.um w (J.specZero w (shrink _ _ hw).1)
      origLive := utRt_origLiveA J.origLive K.th orig'
      nullOrig := utRt_nullOrigA J.nullOrig fun sl h => (K.orig sl h).imp id fun g => g.2.2
      finCov := utRt_finCovA J.finCov K.th (fun q r cs e w => Or.inl (K.cnode q r cs e w))
        (fun q y e => Or.inl (K.tcb q y e))
      tabInj := K.tabInj
      idleAll := utRt_idleAllA J.idleAll K.cs rfl K.idleW }

/-- **The heap change is a one-object creation**: only CNodes change besides the new empty ASID pool. -/
theorem poolRt_specObjA (fresh : σ.kheap (specPtr frame) = none)
    (pool : σ'.kheap (specPtr frame) = some (.archObj (.asidPool fun _ => none)))
    (kh : ∀ p, p ≠ specPtr frame → σ'.kheap p = σ.kheap p ∨
      ∃ r cs cs', σ.kheap p = some (.cnode r cs) ∧ σ'.kheap p = some (.cnode r cs') ∧
        (wellFormedCnodeN r cs' → wellFormedCnodeN r cs))
    (glob : SpecGlobA σ { σ' with machineState := σ.machineState, archState := σ.archState }) :
    UtNewObjA σ { σ' with machineState := σ.machineState, archState := σ.archState }
      (fun q => q = specPtr frame) (.archObj (.asidPool fun _ => none)) := by
  refine ⟨fun p e => ?_, fun p e => ?_, fun p ko e nc => ?_, fun p ko e nc => ?_, glob, rfl⟩
  · subst e; exact fresh
  · subst e; exact pool
  · show σ'.kheap p = some ko
    have h1 : p ≠ specPtr frame := fun g => by rw [g, fresh] at e; cases e
    rcases kh p h1 with g | ⟨r, cs, cs', g, -⟩
    · rw [g]; exact e
    · rw [g] at e; exact absurd (Option.some.inj e).symm (nc _ _)
  · change σ'.kheap p = some ko at e
    by_cases h1 : p = specPtr frame
    · rw [h1, pool] at e
      exact Or.inr ⟨h1, (Option.some.inj e).symm⟩
    · rcases kh p h1 with g | ⟨r, cs, cs', -, g, -⟩
      · exact Or.inl (g ▸ e)
      · rw [g] at e; exact absurd (Option.some.inj e).symm (nc _ _)

end

end Fl4ProofsA64.P3
