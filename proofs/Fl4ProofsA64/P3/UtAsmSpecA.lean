/-
P3 (aarch64, A64-P3 Untyped, full-record post, assembly): **the spec-side fields**: `specFree`, `specZero`,
`origLive`, `nullOrig`, `finCov`, `tabInj` and `idleAll`, from the record before the creation. The free parts shrink
(`utRt_freeShrinkA`, with `hoth` from `utRt_hothA`). What is left in `UtAsmSpecInA` is the spec outcome and the node
words of the creation; the assembly supplies it.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtAsmCapsA
import Fl4ProofsA64.P3.UtFullSlotA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z Z' : XSetsA} {H H' : Heap} {OS OS' U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a : A} {σ σ' : State Unit} {m m' : McState}
  {x p sb fi nfi nt us aligned : U64} {win : Nat}

/-- The creation's side of these fields, beyond the cap split (`UtAsmCapsInA`). -/
structure UtAsmSpecInA (st : machine.Store S) [L : LawfulStore st] (Z Z' : XSetsA) (OS : Set U64) (s s' : S)
    (σ σ' : State Unit) (m m' : McState) (nt us aligned : U64) (win : Nat) : Prop where
  th : ∀ q k, Z.th q = some k → Z'.th q = some k
  cs : Z'.Cs = Z.Cs
  idleThreadOf : m'.idleThreadOf = m.idleThreadOf
  idleW : ∀ c ∈ Z.Cs, ∀ o : U64, (o = layout.node.IDLE_THREAD ∨ o = layout.node.IDLE_SC) →
    L.mem s' (L.nodeAt s' c o) = L.mem s (L.nodeAt s c o)
  /-- the spec creates no object outside the window, and none at all for new untypeds. -/
  kheapNone : ∀ q : U64, σ.kheap (specPtr q) = none →
    (aligned.val ≤ q.val → q.val < aligned.val + win * 2 ^ (zA nt.val us).val → nt.val = 0) →
    σ'.kheap (specPtr q) = none
  um : ∀ w, σ.machineState.underlyingMemory w = 0 → σ'.machineState.underlyingMemory w = 0
  cdt : ∀ c d, σ'.cdt c = some d → σ.cdt c = some d ∨
    ∀ q : U64, UtFreeA st OS s (fun _ => True) q.val → c.1 ≠ specPtr q ∧ d.1 ≠ specPtr q
  /-- a new original cap names no free address, is a slot of the grown heap and is not null. -/
  orig : ∀ sl, σ'.isOriginalCap sl = true →
    (σ.isOriginalCap sl = true ∧ specCapAtA σ' sl = specCapAtA σ sl) ∨
      ((∀ q : U64, UtFreeA st OS s (fun _ => True) q.val → sl.1 ≠ specPtr q) ∧ AbsSlotA Z'.th sl ∧
        specCapAtA σ' sl ≠ some .nullCap)
  cnode : ∀ q r cs, σ'.kheap q = some (.cnode r cs) → wellFormedCnodeN r cs →
    (∃ cs0, σ.kheap q = some (.cnode r cs0) ∧ wellFormedCnodeN r cs0) ∨ Z'.th (fl4Ptr q) = some (.cnode r)
  tcb : ∀ q y, σ'.kheap q = some (.tcb y) → (∃ y0, σ.kheap q = some (.tcb y0)) ∨ Z'.th (fl4Ptr q) = some .tcb
  asid : σ'.archState.armAsidTable = σ.archState.armAsidTable
  /-- (record edit #7) -/
  vcur : σ'.archState.armCurrentVcpu = σ.archState.armCurrentVcpu

/-- The spec-side fields of the grown record. -/
structure UtAsmSpecOutA (st : machine.Store S) [L : LawfulStore st] (Z' : XSetsA) (OS' : Set U64) (ia ie : Nat)
    (s' : S) (σ' : State Unit) (m' : McState) : Prop where
  specFree : SpecFreeA st OS' s' σ'
  specZero : SpecZeroFreeA st OS' s' σ'
  origLive : ∀ sl, σ'.isOriginalCap sl = true → AbsSlotA Z'.th sl
  nullOrig : ∀ sl, specCapAtA σ' sl = some .nullCap → σ'.isOriginalCap sl = false
  finCov : FinCovA Z'.th σ'
  tabInj : ∀ i j r, σ'.archState.armAsidTable i = some r → σ'.archState.armAsidTable j = some r → i = j
  idleAll : IdleAllA st ia ie Z'.Cs m' s'

theorem utRt_asmSpecA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (I : UtAsmCapsInA st Z Z' H H' OS OS' s s' x p sb fi nfi nt us aligned win)
    (K : UtAsmSpecInA st Z Z' OS s s' σ σ' m m' nt us aligned win) :
    UtAsmSpecOutA st Z' OS' ia ie s' σ' m' := by
  have hoth : ∀ u ∈ OS, u ≠ x → ∀ q b f d, capA st s u = .Untyped q b f d → ∀ w, q.val + f.val ≤ w →
      w < q.val + 2 ^ b.val → ¬ (aligned.val ≤ w ∧ w < aligned.val + win * 2 ^ (zA nt.val us).val) := by
    intro u hu ne q b f d e w w1 w2 ⟨w3, w4⟩
    have h1 := I.lo
    have h3 := I.top
    rcases utRt_hothA J I.src I.cap I.lo I.top I.ne u hu ne q b f d e with (g | g) | g <;> omega
  have shrink : ∀ (dev : Bool → Prop) (w : Nat), UtFreeA st OS' s' dev w → UtFreeA st OS s dev w ∧
      (aligned.val ≤ w → w < aligned.val + win * 2 ^ (zA nt.val us).val → nt.val = 0) := fun _ _ h =>
    utRt_freeShrinkA I.slots I.W I.src I.cap I.cap' I.lo I.hi I.top hoth h
  have orig' : ∀ sl, σ'.isOriginalCap sl = true → σ.isOriginalCap sl = true ∨ AbsSlotA Z'.th sl :=
    fun sl h => (K.orig sl h).imp And.left fun g => g.2.1
  exact
    { specFree := utRt_specFreeA J.specFree (fun w h => shrink _ w h) K.kheapNone K.cdt
        (fun sl h => (K.orig sl h).imp And.left fun g => g.1)
      specZero := utRt_specZeroA J.specZero (fun w h => (shrink _ w h).1) K.um
      origLive := utRt_origLiveA J.origLive K.th orig'
      nullOrig := utRt_nullOrigA J.nullOrig fun sl h => (K.orig sl h).imp id fun g => g.2.2
      finCov := utRt_finCovA J.finCov K.th K.cnode K.tcb
      tabInj := utRt_tabInjA J.tabInj K.asid
      idleAll := utRt_idleAllA J.idleAll K.cs K.idleThreadOf K.idleW }

end

end Fl4ProofsA64.P3
