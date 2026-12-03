/-
P3 (line mmuAD, Wave 3 finish-fact families): what the long `rec_del` step lemmas read from the finaliser's outcomes
(`FinFacts`: the finalised slot keeps its cap, the remainder covers no more, and `fin_step`'s untyped facts), proved
for `finaliseCap` (the `finaliseCapVF` instance is in P3/VmFinGenVF). Native imports only: the VM cone redefines
`ik_step0`, which the generalised proofs quote. No named premise.
-/
import Fl4Proofs.P3.SpecInvUtO1
import Fl4Proofs.P3.DelSpec
open Classical

namespace Fl4Proofs.P3.VmFin
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.SInv Fl4Proofs.P3.SInvU

noncomputable section

set_option maxHeartbeats 1000000

structure FinFacts (Fn : FinFn) : Prop where
  keep : ∀ {σ : State Unit} {s : CslotPtr} {c : Cap}, SInvU.capAt σ s = some c → ∀ (b : Bool),
    ∀ y ∈ (Fn c b σ).1, SInvU.capAt y.2 s = some c
  cov : ∀ (c : Cap) (b : Bool), OV (fun p : Cap × Cap => covR p.1 ⊆ covR c) (Fn c b)
  step : ∀ {σ : State Unit}, UtInv'' σ → ∀ {s : CslotPtr} {cap : Cap}, SInvU.capAt σ s = some cap →
    cap ≠ .nullCap → ∀ {y : (Cap × Cap) × State Unit},
    y ∈ (Fn cap (decide (isFinalCap' (Z := Unit) cap σ)) σ).1 →
    UtInv'' y.2 ∧ SInvU.capAt y.2 s = some cap ∧ (capRemoveable y.1.1 s → SafeDelV (uV y.2) s cap) ∧
      (¬ capRemoveable y.1.1 s → UtInv''V (vCap s y.1.1 (uV y.2)))

theorem finFacts_native : FinFacts (finaliseCap (Z := Unit)) where
  keep h b := finaliseCap_keepAt h b
  cov := finaliseCap_cov
  step hI _ _ hc hnn _ hy := SInvU.fin_step hI hc hnn hy

end

end Fl4Proofs.P3.VmFin
