/-
P3 (aarch64, Stage-3 ledger): the selected insert of a cap-inserting IPC transfer, `IpcExtraCapInsertA`, from S3's
`cap_insert_jA`.

The joint relation is the successor `TreeA` and the conditional preservation of `SInvXA` (given `CapOkA` at the
destination). The premises are `cap_insert_jA`'s, at the reached state, for the derived cap `nc` and its abstract
image `absCapA nc`. The loop `IpcExtraCapTransferA` is not discharged here.
New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.InsertA
import Fl4ProofsA64.P3.IpcExtraCapTransferA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3

variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]

theorem ipcExtraCapInsertA_of_jEntA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    {ss sd : CslotPtr} (hAs : AbsSlotA Z.th ss) (hAd : AbsSlotA Z.th sd)
    (hsn : capAtA (L.mem s) (cslotAddrA ss) ≠ .Null)
    (hdn : capAtA (L.mem s) (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    {nc : capability.Cap} (hwf : CapWfA nc)
    (hw : CapRt.EncWf nc) (hn : nc ≠ .Null)
    (hal : UA nc (capA st s (cslotAddrA ss)))
    (hk : SameBadgeKindA nc (capA st s (cslotAddrA ss)))
    (hut : isUtA (capA st s (cslotAddrA ss)) = true →
      ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hub : isUtA (capA st s (cslotAddrA ss)) = true →
      insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))) = true)
    (hsib : insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))) = false →
      ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hno : CapObjOkA Z nc) (hptn : PtSrcA Z.th Z.S1 Z.T2 (L.mem s) nc)
    (hrc : RootCopyA Z.th (L.mem s) nc) :
    IpcExtraCapInsertA st AR Z m a s σ ss sd nc (fun G' s' σ' =>
      TreeA st OS G'.chains G'.par s' ∧
        (CapOkA σ.interruptIrqNode sd (absCapA nc) → ∀ n, SInvXA σ m n → SInvXA σ' m n)) := by
  refine WP.spec_mono (cap_insert_jA E hT hsub hnul hAs hAd hsn hdn hdc hwf (CapEqA.of_abs rfl) hw hn hal hk
    hut hub hsib hno hptn hrc) ?_
  rintro s' ⟨σ', hmem, hJ, hT', hS⟩
  exact ⟨σ', _, hmem, hJ, hT', hS⟩

end Fl4ProofsA64.P3.Endp
