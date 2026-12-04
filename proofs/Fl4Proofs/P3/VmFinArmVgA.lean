/-
P3 (line mmuAD, Wave 3 finish-fact families, step (c), VG arms, part A): `SI N t` (`iw`) and `S N M` (`sg`) across the
overridden base arms of the extended dispatcher `fl4PerformInvocationVF` (spec only): the deletions over `capDeleteVF`
(`iw_/sg_capDeleteVF`, `iw_/sg_capRevokeVF`), the TCB installs and `invoke_tcb` (`iw_/sg_invokeTcbVF`), `invoke_cnode`
(`iw_/sg_invokeCnodeVF`), the untyped arm with its VCPU initialisation (`iw_/sg_fl4InvokeUntypedV`) and the frame batch
(`iw_/sg_performFrameBatchVF`, over `fbq_runV`). No named premise.
-/
import Fl4Proofs.P3.VmFinVgFb
open Classical

namespace Fl4Proofs.P3.SInvU
open Fl4Spec Fl4Proofs.P3.SInv Fl4Proofs.P3.SInvG Fl4Proofs.P3.SInvIV

noncomputable section

set_option maxHeartbeats 4000000

variable {N M : Irq → ObjRef} {t : ObjRef}

/-! ## The deletions -/

theorem iw_capDeleteVF (slot : CslotPtr) : IKE (SI N t) (capDeleteVF (Z := Unit) slot) := by
  rw [← capDeleteG_vf]
  exact iw_capDeleteG Fl4Proofs.P3.VmFin.finFacts_VF (Fl4Proofs.P3.VmFin.ni_VF t) Fl4Proofs.P3.VmFin.iv_fin_remVF
    Fl4Proofs.P3.VmFin.io_VF slot

theorem iw_capRevokeVF (slot : CslotPtr) : IKE (SI N t) (capRevokeVF (Z := Unit) slot) := by
  rw [← capRevokeG_vf, ← capDeleteG_vf]
  exact iw_capRevokeG Fl4Proofs.P3.VmFin.finFacts_VF (Fl4Proofs.P3.VmFin.ni_VF t) Fl4Proofs.P3.VmFin.iv_fin_remVF
    Fl4Proofs.P3.VmFin.io_VF slot

theorem sg_capDeleteVF (slot : CslotPtr) : IKE (S N M) (capDeleteVF (Z := Unit) slot) := by
  rw [← capDeleteG_vf]
  exact sg_capDeleteG Fl4Proofs.P3.VmFin.finFacts_VF (Fl4Proofs.P3.VmFin.no_VF N) Fl4Proofs.P3.VmFin.fin_remVF
    Fl4Proofs.P3.VmFin.io_VF slot

theorem sg_capRevokeVF (slot : CslotPtr) : IKE (S N M) (capRevokeVF (Z := Unit) slot) := by
  rw [← capRevokeG_vf, ← capDeleteG_vf]
  exact sg_capRevokeG Fl4Proofs.P3.VmFin.finFacts_VF (Fl4Proofs.P3.VmFin.no_VF N) Fl4Proofs.P3.VmFin.fin_remVF
    Fl4Proofs.P3.VmFin.io_VF slot

macro_rules | `(tactic| iw_leaf) => `(tactic| with_reducible exact iw_capDeleteVF _)
macro_rules | `(tactic| iw_leaf) => `(tactic| with_reducible exact iw_capRevokeVF _)
macro_rules | `(tactic| sg_leaf) => `(tactic| with_reducible exact sg_capDeleteVF _)
macro_rules | `(tactic| sg_leaf) => `(tactic| with_reducible exact sg_capRevokeVF _)

/-! ## The TCB installs and `invoke_tcb` -/

theorem iw_installTcbCapVF (target : ObjRef) (slot : CslotPtr) (n : Nat) (o : Option (Cap × CslotPtr))
    (hn : n < 6) : IKE (SI N t) (installTcbCapVF (Z := Unit) target slot n o) := by
  cases o with
  | none => exact ike_returnOk _
  | some p =>
    obtain ⟨c, src⟩ := p
    simp only [installTcbCapVF]
    refine ike_bind (iw_capDeleteVF _) fun _ => ?_
    unfold NonDetE.unlessE
    split
    · exact ike_returnOk _
    · exact ike_liftE (iw_checkCapAt_ins c src target slot n hn)

theorem sg_installTcbCapVF (target : ObjRef) (slot : CslotPtr) (n : Nat) (o : Option (Cap × CslotPtr))
    (hn : n < 6) : IKE (S N M) (installTcbCapVF (Z := Unit) target slot n o) := by
  cases o with
  | none => exact ike_returnOk _
  | some p =>
    obtain ⟨c, src⟩ := p
    simp only [installTcbCapVF]
    refine ike_bind (sg_capDeleteVF _) fun _ => ?_
    unfold NonDetE.unlessE
    split
    · exact ike_returnOk _
    · exact ike_liftE (sg_checkCapAt_ins c src target slot n hn)

macro_rules | `(tactic| iw_leaf) => `(tactic| with_reducible exact iw_installTcbCapVF _ _ _ _ (by decide))
macro_rules | `(tactic| sg_leaf) => `(tactic| with_reducible exact sg_installTcbCapVF _ _ _ _ (by decide))

theorem iw_installTcbFrameCapVF (target : ObjRef) (slot : CslotPtr)
    (buffer : Option (VSpaceRef × Option (Cap × CslotPtr))) :
    IKE (SI N t) (installTcbFrameCapVF (Z := Unit) target slot buffer) := by
  unfold installTcbFrameCapVF; iw_auto

theorem sg_installTcbFrameCapVF (target : ObjRef) (slot : CslotPtr)
    (buffer : Option (VSpaceRef × Option (Cap × CslotPtr))) :
    IKE (S N M) (installTcbFrameCapVF (Z := Unit) target slot buffer) := by
  unfold installTcbFrameCapVF; sg_auto

macro_rules | `(tactic| iw_leaf) => `(tactic| with_reducible exact iw_installTcbFrameCapVF _ _ _)
macro_rules | `(tactic| sg_leaf) => `(tactic| with_reducible exact sg_installTcbFrameCapVF _ _ _)

theorem iw_invokeTcbVF (ti : TcbInvocation) : IKE (SI N t) (invokeTcbVF (Z := Unit) ti) := by
  cases ti
  case threadControlCaps => simp only [invokeTcbVF]; iw_auto
  case threadControlSched => simp only [invokeTcbVF]; iw_auto
  all_goals exact iw_invokeTcb _

theorem sg_invokeTcbVF (ti : TcbInvocation) : IKE (S N M) (invokeTcbVF (Z := Unit) ti) := by
  cases ti
  case threadControlCaps => simp only [invokeTcbVF]; sg_auto
  case threadControlSched => simp only [invokeTcbVF]; sg_auto
  all_goals exact sg_invokeTcb _

/-! ## `invoke_cnode` -/

theorem iw_invokeCnodeVF (ci : CnodeInvocation) (σ : State Unit) (hI : SI N t σ) (hok : CnOKN (uV σ) ci)
    (hr : RotOKN (uV σ) ci) : ∀ y ∈ ((invokeCnodeVF (Z := Unit) ci).run σ).1, SI N t y.2 := by
  cases ci
  case revokeCall s => exact iw_capRevokeVF s σ hI
  case deleteCall s => exact iw_capDeleteVF s σ hI
  all_goals exact iw_invokeCnode _ σ hI hok hr

theorem sg_invokeCnodeVF (ci : CnodeInvocation) (σ : State Unit) (hI : S N M σ) (hok : CnOKN (uV σ) ci)
    (hr : RotOKN (uV σ) ci) : ∀ y ∈ ((invokeCnodeVF (Z := Unit) ci).run σ).1, S N M y.2 := by
  cases ci
  case revokeCall s => exact sg_capRevokeVF s σ hI
  case deleteCall s => exact sg_capDeleteVF s σ hI
  all_goals exact sg_invokeCnode _ σ hI hok hr

/-! ## The untyped arm -/

theorem uk_setVcpuV {v : UView} (p : ObjRef) (s : VcpuState) : UK v (setVcpu (Z := Unit) p s) := by
  unfold setVcpu; exact Fl4Proofs.P3.VmFin.uk_setArch _ _

theorem iw_fl4InvokeUntypedV (ui : UntypedInvocation) (σ : State Unit) (hP : SI N t σ) (hok : UtGapOK (uV σ) ui) :
    ∀ y ∈ (ExceptT.run (fl4InvokeUntypedV (Z := Unit) ui) σ).1, SI N t y.2 := by
  intro y hy
  unfold fl4InvokeUntypedV at hy
  rw [ExceptT.run_bind] at hy
  obtain ⟨z, hz, hy⟩ := hy
  have hbz := iw_invokeUntyped ui σ hP hok z hz
  obtain ⟨r, s1⟩ := z
  cases r with
  | error e =>
    dsimp only at hy
    obtain rfl := Set.mem_singleton_iff.1 hy; exact hbz
  | ok u =>
    dsimp only at hy
    refine iwe_of_uk (fun v => ?_) s1 hbz y hy
    cases ui
    refine ike_liftE ?_
    unfold NonDet.when
    split
    · exact ik_mapMx (fun _ => uk_setVcpuV _ _) _
    · exact ik_pure _

theorem sg_fl4InvokeUntypedV (ui : UntypedInvocation) (σ : State Unit) (hP : S N M σ) (hok : UtGapOK (uV σ) ui) :
    ∀ y ∈ (ExceptT.run (fl4InvokeUntypedV (Z := Unit) ui) σ).1, S N M y.2 := by
  intro y hy
  unfold fl4InvokeUntypedV at hy
  rw [ExceptT.run_bind] at hy
  obtain ⟨z, hz, hy⟩ := hy
  have hbz := sg_invokeUntyped ui σ hP hok z hz
  obtain ⟨r, s1⟩ := z
  cases r with
  | error e =>
    dsimp only at hy
    obtain rfl := Set.mem_singleton_iff.1 hy; exact hbz
  | ok u =>
    dsimp only at hy
    refine se_of_uk (fun v => ?_) s1 hbz y hy
    cases ui
    refine ike_liftE ?_
    unfold NonDet.when
    split
    · exact ik_mapMx (fun _ => uk_setVcpuV _ _) _
    · exact ik_pure _

/-! ## The frame batch -/

theorem iw_performFrameBatchVF (bi : Fl4FrameBatchInvocation) (σ : State Unit) (hI : SI N t σ)
    (hok : FbOKN (uV σ) bi) : ∀ x ∈ (performFrameBatchVF (Z := Unit) bi σ).1, SI N t x.2 := by
  intro x hx
  refine ⟨p3_performFrameBatchVF bi σ hI.1 hok x hx,
    (p3_performFrameBatchVF (N := fun _ => t) bi σ ⟨hI.1.1, hI.2.1⟩ hok x hx).2, ?_⟩
  have nn : ∀ (a : ArchCap), (.archObjectCap a : Cap) ≠ .nullCap := fun a e => by cases e
  refine (fbq_runV (N := fun _ => t) (RV := IVV t) bi ?_ ?_ ?_ ?_ σ ⟨⟨hI.1.1, hI.2.1⟩, hok⟩ hI.2.2 x hx).2
  · intro s c src dest c0 hs hrs hD _ _ _ _ x hx
    obtain ⟨s1, c1, hs1, hr1, -, -⟩ := hD
    exact ivk_capInsert (Or.inl (notIV_of_cov hs.1.2 hs1 (capRng_sub_covR _ (sRefs_sub_capRng _ hr1)))) s hrs x hx
  · intro s pi sl dev p R mt sz m hs hrs hok hpg hcap x hx
    have hS : ∀ sl', ArchWr (.invokePage pi) sl' → NotIV t sl' := by
      intro sl' hw
      cases pi with
      | pageMap c s0 en vs =>
        simp only [ArchWr] at hw; simp only [PgSl] at hpg; subst hw; subst hpg
        exact notIV_of_held hrs hcap (nn _)
      | pageUnmap a s0 =>
        simp only [ArchWr] at hw; subst hw
        exact notIV_of_held hrs (hok : capAt s _ = some (.archObjectCap a)) (nn _)
      | pageGetAddr _ => simp only [ArchWr] at hw
    exact ivk_archPerform (.invokePage pi) (fun a e => by cases e) hS s hrs _ (fb_mem_archPage hx)
  · intro s sl dev p R mt sz m hs hrs hc x hx a ha
    rcases fb_emptySlot_nul hx (t, tcbCnodeIndex 1) with e | ⟨-, e⟩
    · rw [e] at ha; exact hrs a ha
    · rw [e] at ha; exact (Option.some.inj ha).symm
  · intro s dev p R mt sz m sl hs hrs hc x hx
    exact ivk_setCap (Or.inl (notIV_of_held hrs hc (nn _))) s hrs x hx

theorem sg_performFrameBatchVF (bi : Fl4FrameBatchInvocation) (σ : State Unit) (hI : S N M σ)
    (hok : FbOKN (uV σ) bi) : ∀ x ∈ (performFrameBatchVF (Z := Unit) bi σ).1, S N M x.2 := by
  intro x hx
  refine ⟨p3_performFrameBatchVF bi σ hI.1 hok x hx,
    (p3_performFrameBatchVF (N := M) bi σ ⟨hI.1.1, hI.2.1⟩ hok x hx).2, ?_⟩
  have nn : ∀ (a : ArchCap), ¬ NtfnOrNull (.archObjectCap a) := fun a => by rintro (e | ⟨_, _, _, e⟩) <;> cases e
  refine (fbq_runV (N := N) (RV := NOV N) bi ?_ ?_ ?_ ?_ σ ⟨hI.1, hok⟩ hI.2.2 x hx).2
  · intro s c src dest c0 hs hrs hD _ _ _ _ x hx
    exact nvk_capInsert (Or.inl (notNode_of_destRef hs.1.2 hD)) s hrs x hx
  · intro s pi sl dev p R mt sz m hs hrs hok hpg hcap x hx
    have hS : ∀ sl', ArchWr (.invokePage pi) sl' → NotNode N sl' := by
      intro sl' hw
      cases pi with
      | pageMap c s0 en vs =>
        simp only [ArchWr] at hw; simp only [PgSl] at hpg; subst hw; subst hpg
        exact notNode_of_held hrs hcap (nn _)
      | pageUnmap a s0 =>
        simp only [ArchWr] at hw; subst hw
        exact notNode_of_held hrs (hok : capAt s _ = some (.archObjectCap a)) (nn _)
      | pageGetAddr _ => simp only [ArchWr] at hw
    exact nvk_archPerform (.invokePage pi) (fun a e => by cases e) hS s hrs _ (fb_mem_archPage hx)
  · intro s sl dev p R mt sz m hs hrs hc x hx irq a ha
    rcases fb_emptySlot_nul hx (N irq, []) with e | ⟨-, e⟩
    · rw [e] at ha; exact hrs irq a ha
    · rw [e] at ha; exact Or.inl (Option.some.inj ha).symm
  · intro s dev p R mt sz m sl hs hrs hc x hx
    exact nvk_setCap (Or.inl (notNode_of_held hrs hc (nn _))) s hrs x hx

end

end Fl4Proofs.P3.SInvU
