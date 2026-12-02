/-
P3 (aarch64): the MakePool post with the new ASID pool and post-insertion CDT.
The placement argument for the retained joint objects is `ObjAllocA.disjoint_of_drop` (Architect 21:51Z D1).
-/
import Fl4ProofsA64.P3.VsAssignA
import Fl4ProofsA64.P1.MdbPoolA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64

noncomputable section

/-- MakePool relates the returned state at the new CDT ghost and at the extended pool set. -/
def VsMakePoolPostA {S A : Type} {st : machine.Store S} [L : LawfulStore st]
    (AR : A → HwRootA → Prop) (Z : XSetsA) (m : McState) (σ : State Unit)
    (D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop) (s : S) (a : A) :
    core.result.Result Unit error.Exc × S × A → Prop
  | (.Err e, s', a') =>
    s' = s ∧ a' = a ∧ ∃ e', D = ({(.error e', σ)}, False) ∧ VsErrRelA e e'
  | (.Ok (), s', a') =>
    ∃ (frame : U64) (dest parent : CslotPtr) (base : Asid),
      let iv := Fl4ArchInvocation.spec (.invokeASIDControl (.makePool (specPtr frame) dest parent base))
      ((.ok iv, σ) ∈ D.1 ∧ ¬ D.2) ∧ ∃ σ1,
        setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
        ∃ (σ' : State Unit) (rv : List Data) (Z' : XSetsA) (H' : Heap) (OS' : Set U64),
          (.ok rv, σ') ∈ ((fl4ArchPerformInvocation (Z := Unit) iv).run σ1).1 ∧
          Z'.Pp = (insert frame Z.Pp : Set U64) ∧ TreeA st OS' Z'.G.chains Z'.G.par s' ∧
          JAtZAX (L := L) AR Z' s' a' σ' m ∧
          (∀ i j p, σ'.archState.armAsidTable i = some p → σ'.archState.armAsidTable j = some p → i = j) ∧
          ObjAllocA (st := st) Z' H' OS' s'

/-- The first free bank produces a 16-bit, 512-aligned base for the new pool cap. -/
theorem makePoolBaseWf (p : U64) {i : U64} (hi : i.val < 128) :
    (i <<< vspace.ASID_LOW_BITS : Result U64) ⦃ base => CapWfA (.AsidPool p base) ⦄ := by
  refine WP.spec_mono (shl9_val hi) fun base hb => ?_
  change base.val < 2 ^ 16 ∧ base.val % 512 = 0
  rw [hb]
  constructor <;> omega

end

end Fl4ProofsA64.P3
