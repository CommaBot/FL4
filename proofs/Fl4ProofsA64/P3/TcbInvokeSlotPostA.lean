/-
P3 (AArch64): the live insertion arm of replacement after full deletion.
[J] Full deletion supplies the exact Store, architecture and joint spec
successors. At that state both live checks succeed and the existing CDT
insertion premises hold. This arm propagates the actual updated CDT ghost.
-/
import Fl4ProofsA64.P3.TcbInvokeSlotA
import Fl4ProofsA64.P3.InsDisA
import Fl4ProofsA64.P3.DelSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64

noncomputable section
open Classical

/-- The live insertion certificate uses both caps from the state reached
by the full abstract delete. -/
theorem tcbSlotInsert_specA {σ σDeleted σFinal : State Unit} {target : ObjRef} {index : Nat}
    {invoked src : CslotPtr} {newCap current source : Cap}
    (hdel : (.ok (), σDeleted) ∈ ((fl4CapDelete (Z := Unit) (target, tcbCnodeIndex index)).run σ).1)
    (hnew : newCap ≠ .nullCap)
    (hsource : (source, σDeleted) ∈ (getCap (Z := Unit) src σDeleted).1)
    (hmatch : fl4TcbSameObject newCap source)
    (hinvoked : (current, σDeleted) ∈ (getCap (Z := Unit) invoked σDeleted).1)
    (htarget : fl4TcbSameObject (.threadCap target) current)
    (hinsert : ((), σFinal) ∈ (capInsert (Z := Unit) newCap src (target, tcbCnodeIndex index) σDeleted).1) :
    (.ok (), σFinal) ∈ ((fl4InstallTcbCap (Z := Unit) target invoked index (some (newCap, src))).run σ).1 := by
  unfold fl4InstallTcbCap
  refine mem_bindE_okD hdel ?_
  rw [Fl4Spec.NonDetE.unlessE, if_neg hnew]
  apply mem_liftED
  change ((), σFinal) ∈ ((getCap (Z := Unit) src >>= fun live =>
    Fl4Spec.NonDet.when (fl4TcbSameObject newCap live) (getCap (Z := Unit) invoked >>= fun cap =>
      Fl4Spec.NonDet.when (fl4TcbSameObject (.threadCap target) cap)
        (capInsert (Z := Unit) newCap src (target, tcbCnodeIndex index)))) σDeleted).1
  refine mem_bind_ndD hsource ?_
  rw [Fl4Spec.NonDet.when, if_pos hmatch]
  refine mem_bind_ndD hinvoked ?_
  rw [Fl4Spec.NonDet.when, if_pos htarget]
  exact hinsert

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}

/-- A real CDT insertion at the post-delete state establishes the updated
joint entry relation and the abstract installed slot. The rule uses the
CDT ghost computed by the existing insertion theorem. -/
theorem tcbSlotInsert_afterDeleteA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {s0 sDeleted : S} {a0 aDeleted : A} {σ σDeleted : State Unit} {m : McState}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie sDeleted aDeleted σDeleted m)
    (hT : TreeA st OS Z.G.chains Z.G.par sDeleted)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st sDeleted y = .Null)
    {t indexWord : U64} {index : Nat} {invoked src : CslotPtr}
    {nc : capability.Cap} {current source : Cap}
    (hroot : obj.Tcb.slot t indexWord = ok (cslotAddrA (specPtr t, tcbCnodeIndex index)))
    (hdel : cdt.delete st ar s0 a0 (cslotAddrA (specPtr t, tcbCnodeIndex index)) true = ok (.Ok (), sDeleted, aDeleted))
    (hdelSpec : (.ok (), σDeleted) ∈ ((fl4CapDelete (Z := Unit) (specPtr t, tcbCnodeIndex index)).run σ).1)
    (hnull : capability.Cap.is_null nc = ok false) (hnSpec : absCapA nc ≠ .nullCap)
    (hcheck : tcb.still_valid st sDeleted t (cslotAddrA invoked) nc (cslotAddrA src) = ok true)
    (hsource : (source, σDeleted) ∈ (getCap (Z := Unit) src σDeleted).1)
    (hmatch : fl4TcbSameObject (absCapA nc) source)
    (hinvoked : (current, σDeleted) ∈ (getCap (Z := Unit) invoked σDeleted).1)
    (htarget : fl4TcbSameObject (.threadCap (specPtr t)) current)
    (hAs : AbsSlotA Z.th src) (hAd : AbsSlotA Z.th (specPtr t, tcbCnodeIndex index))
    (hsn : capAtA (L.mem sDeleted) (cslotAddrA src) ≠ .Null)
    (hdn : capAtA (L.mem sDeleted) (cslotAddrA (specPtr t, tcbCnodeIndex index)) = .Null)
    (hdc : obj.sext48 (cslotAddrA (specPtr t, tcbCnodeIndex index)) =
      ok (cslotAddrA (specPtr t, tcbCnodeIndex index)))
    (hwf : CapWfA nc) (hw : CapRt.EncWf nc) (hn : nc ≠ .Null)
    (hal : UA nc (capA st sDeleted (cslotAddrA src)))
    (hk : SameBadgeKindA nc (capA st sDeleted (cslotAddrA src)))
    (hut : isUtA (capA st sDeleted (cslotAddrA src)) = true →
      ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA src))
    (hsh : shapeA nc = shapeA (capA st sDeleted (cslotAddrA src)))
    (hz : ∀ p t n, capA st sDeleted (cslotAddrA src) ≠ .Zombie p t n)
    (hbd : ∀ r b rs, (absCapA (capA st sDeleted (cslotAddrA src)) = .endpointCap r b rs ∨
      absCapA (capA st sDeleted (cslotAddrA src)) = .notificationCap r b rs) → b ≠ 0 →
        capEpBadge (absCapA nc) = b)
    (hdo : ¬ IrqNodeA (L.ksb sDeleted) (fl4Ptr (specPtr t)) ∨ IrqCapA (absCapA nc))
    (hcv : CapValidA Z.th (capA st sDeleted (cslotAddrA src)) → CapValidA Z.th nc)
    (hrd : RootDerivA nc (capA st sDeleted (cslotAddrA src))) :
    tcb.install_tcb_cap st ar s0 a0 t (cslotAddrA invoked) indexWord nc (cslotAddrA src) ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = aDeleted ∧ ∃ σFinal,
        (.ok (), σFinal) ∈ ((fl4InstallTcbCap (Z := Unit) (specPtr t) invoked index
          (some (absCapA nc, src))).run σ).1 ∧
        let dest := cslotAddrA (specPtr t, tcbCnodeIndex index)
        let parent := insBA σDeleted src (absCapA nc) (absCapA (capA st sDeleted (cslotAddrA src)))
        JAtZAX (L := L) AR { Z with G := insGA Z.G (cslotAddrA src) dest parent } r.2.1 aDeleted σFinal m ∧
        TreeA st OS (insG (cslotAddrA src) dest Z.G.chains) (insGA Z.G (cslotAddrA src) dest parent).par r.2.1 ∧
        ∀ n, SInvXA σDeleted m n → SInvXA σFinal m n ⦄ := by
  rw [tcbInstallCap_afterDeleteA t (cslotAddrA invoked) indexWord (cslotAddrA src)
    (cslotAddrA (specPtr t, tcbCnodeIndex index)) nc hroot hdel]
  simp only [hnull, bind_ok, Bool.false_eq_true, ite_false, hcheck, ite_true]
  refine WP.spec_bind (cap_insert_dA E hT hsub hnul hAs hAd hsn hdn hdc hwf (CapEqA.of_abs rfl) hw hn hal hk hut
    hsh hz hbd hdo hcv hrd) ?_
  rintro sFinal ⟨σFinal, hinsert, hJ, htree, hinv⟩
  exact (WP.spec_ok _).2 ⟨rfl, rfl, σFinal,
    tcbSlotInsert_specA hdelSpec hnSpec hsource hmatch hinvoked htarget hinsert, hJ, htree, hinv⟩

end
end
end Fl4ProofsA64.P3
