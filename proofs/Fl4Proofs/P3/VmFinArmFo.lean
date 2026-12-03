/-
P3 (line mmuAD, Wave 3 finish-fact families, step (c)): `FP N K` (`FN K` with `P3 N`) and `ILF` across the deleting
arms of the extended dispatcher `fl4PerformInvocationVF` (spec only): the TCB arm over `capDeleteVF`
(`fo_installTcbCapVF`, `fo_installTcbFrameCapVF`, `fo_invokeTcbVF`), the CNode arm (`fo_invokeCnodeVF`: delete and
revoke by `fu_capDeleteVF` / `fu_capRevokeVF`) and SetEPTRoot (`fo_invokeSetEptRootF`: the delete keeps `FU`; the
insert writes a cap, which needs no `UtInv''`). No named premise. The non-deleting arms (untyped, signal, frame batch,
VCPU, EPT) need the FPU-owner frame `OIK q` (SpecInvFoG1) at the VM leaves: the next module.
-/
import Fl4Proofs.P3.VmFinArmIl
import Fl4Proofs.P3.SpecInvFoP
open Classical

namespace Fl4Proofs.P3.SInvF
open Fl4Spec Fl4Proofs.P3.SInv Fl4Proofs.P3.SInvU

noncomputable section

set_option maxHeartbeats 4000000

open Lean in
/-- SpecInvFoG1's `oi_auto` (`oi_auto` / `oi_leaf` also name SpecInvAllO1's, imported through VmSignal, so this names
the node kind). -/
macro "ofg_auto" : tactic => pure ⟨(mkNode ``Fl4Proofs.P3.SInvF.tacticOi_auto #[mkAtom "oi_auto"]).raw⟩

theorem fo_installTcbCapVF (N : Irq → ObjRef) (target : ObjRef) (slot : CslotPtr) (n : Nat)
    (o : Option (Cap × CslotPtr)) (hn : n < 6) : IKE (FP N []) (installTcbCapVF (Z := Unit) target slot n o) := by
  intro σ hσ y hy
  have hF : ILF [] y.2 := by
    revert y hy
    refine (?_ : HKE (FP N []) (ILF []) (installTcbCapVF (Z := Unit) target slot n o)) σ hσ
    cases o with
    | none => exact fun σ h y hy => ike_returnOk _ σ (fn_ilf h.1) y hy
    | some p =>
      obtain ⟨c, src⟩ := p
      simp only [installTcbCapVF]
      refine hke_bind (R := ILF []) (fun σ h y hy => fn_ilf (Fl4Proofs.P3.VmFin.fu_capDeleteVF _ σ (fp_fu h) y hy).1)
        (fun _ => hk_of_ik ?_) (fun _ h => h)
      unfold NonDetE.unlessE
      split
      · exact ike_returnOk _
      · exact ike_liftE (fo_ik (fun _ => il_checkCapAt _ _ _ (il_checkCapAt _ _ _ (il_capInsert _ _ _)))
          (fun _ => oi_checkCapAt _ _ _ (oi_checkCapAt _ _ _ (oi_capInsert _ _ _))))
  exact ⟨⟨⟨hF.1, nq_installTcbCapVF (K := []) target slot n o σ hσ.1.1.2 y hy⟩, hF.2⟩,
    Fl4Proofs.P3.VmFin.p3_installTcbCapVF target slot n o hn σ hσ.2 y hy⟩

theorem fo_installTcbFrameCapVF (N : Irq → ObjRef) (target : ObjRef) (slot : CslotPtr)
    (buffer : Option (VSpaceRef × Option (Cap × CslotPtr))) :
    IKE (FP N []) (installTcbFrameCapVF (Z := Unit) target slot buffer) := by
  intro σ hσ y hy
  have hF : ILF [] y.2 := by
    revert y hy
    refine (?_ : HKE (FP N []) (ILF []) (installTcbFrameCapVF (Z := Unit) target slot buffer)) σ hσ
    cases buffer with
    | none => exact fun σ h y hy => ike_returnOk _ σ (fn_ilf h.1) y hy
    | some p =>
      obtain ⟨ptr, frame⟩ := p
      simp only [installTcbFrameCapVF]
      exact hke_bind (R := ILF []) (fun σ h y hy => fn_ilf (Fl4Proofs.P3.VmFin.fu_capDeleteVF _ σ (fp_fu h) y hy).1)
        (fun _ => hk_of_ik (fo_ik (fun _ => by il_auto) (fun _ => by ofg_auto))) (fun _ h => h)
  exact ⟨⟨⟨hF.1, nq_installTcbFrameCapVF (K := []) target slot buffer σ hσ.1.1.2 y hy⟩, hF.2⟩,
    Fl4Proofs.P3.VmFin.p3_installTcbFrameCapVF target slot buffer σ hσ.2 y hy⟩

/-- **`invoke_tcb` at the extended dispatcher keeps `ILF []`** (the native `fo_invokeTcb`'s statement). -/
theorem fo_invokeTcbVF (N : Irq → ObjRef) (ti : TcbInvocation) (σ : State Unit) (K : List ObjRef)
    (hσ : FP N K σ) (hK : ∀ t ∈ tcbRT ti, t ∈ K) (hct : σ.curThread ∈ K) :
    ∀ y ∈ ((invokeTcbVF (Z := Unit) ti).run σ).1, ILF [] y.2 := by
  have h0 : FP N [] σ := ⟨⟨⟨il_nil_of hσ.1.1.1, hσ.1.1.2⟩, hσ.1.2⟩, hσ.2⟩
  cases ti
  case threadControlCaps target slot fh th cr vr buf =>
    intro y hy
    have key : IKE (FP N []) (invokeTcbVF (Z := Unit) (.threadControlCaps target slot fh th cr vr buf)) := by
      simp only [invokeTcbVF]
      exact ike_bind (fo_installTcbCapVF N _ _ 3 _ (by decide)) fun _ =>
        ike_bind (fo_installTcbCapVF N _ _ 4 _ (by decide)) fun _ =>
        ike_bind (fo_installTcbCapVF N _ _ 0 _ (by decide)) fun _ =>
        ike_bind (fo_installTcbCapVF N _ _ 1 _ (by decide)) fun _ =>
        ike_bind (fo_installTcbFrameCapVF N _ _ _) fun _ => ike_returnOk _
    exact fn_ilf (key σ h0 y hy).1
  case threadControlSched target slot fh mcp prio sc =>
    intro y hy
    have key : HKE (FP N []) (ILF []) (invokeTcbVF (Z := Unit) (.threadControlSched target slot fh mcp prio sc)) := by
      simp only [invokeTcbVF]
      exact hke_bind (R := ILF []) (fun σ h y hy => fn_ilf (fo_installTcbCapVF N _ _ 3 _ (by decide) σ h y hy).1)
        (fun _ => hk_of_ik (fo_ik (fun _ => by il_auto) (fun _ => by ofg_auto))) (fun _ h => h)
    exact key σ h0 y hy
  all_goals exact fo_invokeTcb N _ σ K hσ hK hct

theorem fo_invokeCnodeVF (N : Irq → ObjRef) (i : CnodeInvocation) (σ : State Unit) (hσ : FP N [] σ)
    (hok : CnOKN (uV σ) i) : ∀ y ∈ ((invokeCnodeVF (Z := Unit) i).run σ).1, ILF [] y.2 := by
  cases i
  case revokeCall s => exact fun y hy => fn_ilf (Fl4Proofs.P3.VmFin.fu_capRevokeVF s σ (fp_fu hσ) y hy).1
  case deleteCall s => exact fun y hy => fn_ilf (Fl4Proofs.P3.VmFin.fu_capDeleteVF s σ (fp_fu hσ) y hy).1
  all_goals exact fo_invokeCnode N _ σ hσ hok

/-- **SetEPTRoot keeps `ILF []`**: the delete keeps `FU`; the insert keeps every `IL` and the FPU owner frame. -/
theorem fo_invokeSetEptRootF (i : SetEptRootInvocation) : HKE FU (ILF []) (invokeSetEptRootF (Z := Unit) i) := by
  unfold invokeSetEptRootF
  exact hke_bind (R := ILF []) (fun σ h y hy => fn_ilf (Fl4Proofs.P3.VmFin.fu_capDeleteVF _ σ h y hy).1)
    (fun _ => hk_of_ik (ike_liftE (fo_ik (fun _ => il_capInsert _ _ _) (fun _ => oi_capInsert _ _ _))))
    (fun _ h => h)

end

end Fl4Proofs.P3.SInvF
