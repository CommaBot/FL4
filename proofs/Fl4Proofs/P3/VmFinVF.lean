/-
P3 (line mmuAD, Wave 3 finish-fact families, step (b)): the generalised deletion families at `finaliseCapVF`
(`capDeleteVF`, `capRevokeVF`). `vg_capDeleteVF` / `vg_capRevokeVF`: the state bundle `VG` (`SpecGlobS`, `IdleOutV`,
`UtInv3`, `IdleVtS`) is kept; `fu_capDeleteVF` / `fu_capRevokeVF`: `FU` (`FN []`, `UtInv''`) is kept;
`ilu_capDeleteVF` / `ilu_capRevokeVF`: `ILU`. No named premise.
-/
import Fl4Proofs.P3.VmFinGenVF
import Fl4Proofs.P3.VmFinGenNk
import Fl4Proofs.P3.VmFinGenIdk
import Fl4Proofs.P3.VmFinFamFn
import Fl4Proofs.P3.DelVF
import Fl4Proofs.P3.SpecInvSiE
open Classical

namespace Fl4Proofs.P3.VmFin
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.SInv Fl4Proofs.P3.SInvU Fl4Proofs.P3.SInvG Fl4Proofs.P3.SInvIV

noncomputable section

set_option maxHeartbeats 1000000

/-! ## The untyped-view families -/

theorem io_VF (K : Irq → ObjRef) (c : Cap) (b : Bool) : IK (IO K) (finaliseCapVF (Z := Unit) c b) :=
  ik_finaliseCapVF_uv (P := IrqOutV K) (fun c b => io_finaliseCap c b) c b

theorem ni_VF (t : ObjRef) (c : Cap) (b : Bool) : IK (NI t) (finaliseCapVF (Z := Unit) c b) :=
  ik_finaliseCapVF_uv (P := fun w => IrqOutV (fun _ => t) w ∧ IVV t w) (fun c b => ni_finaliseCap c b) c b

theorem no_VF (N : Irq → ObjRef) (c : Cap) (b : Bool) : IK (SInvG.NO N) (finaliseCapVF (Z := Unit) c b) :=
  ik_finaliseCapVF_uv (P := fun w => IrqOutV N w ∧ NOV N w) (fun c b => no_finaliseCap c b) c b

theorem nk_VF (N : Irq → ObjRef) (c : Cap) (b : Bool) : SInvU.NK N (finaliseCapVF (Z := Unit) c b) :=
  fun _ h y hy => ((gk_finaliseCapVF c b).inode hy).trans h

theorem idk_VF (N : ObjRef) (c : Cap) (b : Bool) : SInvG.IdK N (finaliseCapVF (Z := Unit) c b) :=
  fun _ h y hy => ((gk_finaliseCapVF c b).idle hy).trans h

/-- The family's global bundle. -/
def VG (σ : State Unit) : Prop := SpecGlobS σ ∧ IdleOutV σ ∧ UtInv3 σ ∧ IdleVtS σ

theorem vg_step {α : Type} {m : NonDet (State Unit) α} (hsi : ∀ N t, IK (SI N t) m)
    (hs : ∀ N M : Irq → ObjRef, IK (S N M) m) (hn : ∀ N, SInvU.NK N m) (hi : ∀ t, SInvG.IdK t m) : IK VG m := by
  intro σ ⟨hG, hI, hU, hV⟩ y hy
  have h1 := hsi _ _ σ (si_at hG hI hU hV) y hy
  have h2 := hs _ _ σ (S_of_specGlob hG hI hU) y hy
  have en : y.2.interruptIrqNode = σ.interruptIrqNode := hn _ σ rfl y hy
  have et : y.2.idleThread = σ.idleThread := hi _ σ rfl y hy
  rw [← en, ← et] at h1 h2
  obtain ⟨a, b⟩ := specGlob_of_S h2
  exact ⟨a, b, h2.1, h1.2.2⟩

theorem vg_capDeleteVF (slot : CslotPtr) : IK VG (capDeleteVF (Z := Unit) slot) := by
  rw [← capDeleteG_vf]
  exact vg_step (fun N t => iw_capDeleteG finFacts_VF (ni_VF t) iv_fin_remVF io_VF slot)
    (fun N M => sg_capDeleteG finFacts_VF (no_VF N) fin_remVF io_VF slot)
    (fun N => nk_capDeleteG (nk_VF N) slot) (fun t => idk_capDeleteG (idk_VF t) slot)

theorem vg_capRevokeVF (slot : CslotPtr) : IK VG (capRevokeVF (Z := Unit) slot) := by
  rw [← capRevokeG_vf, ← capDeleteG_vf]
  exact vg_step (fun N t => iw_capRevokeG finFacts_VF (ni_VF t) iv_fin_remVF io_VF slot)
    (fun N M => sg_capRevokeG finFacts_VF (no_VF N) fin_remVF io_VF slot)
    (fun N => nk_capRevokeG (nk_VF N) slot) (fun t => idk_capRevokeG (idk_VF t) slot)

/-! ## `FN` / `ILN` across the two remaining hooks -/

theorem ik_guestUnmapV {P : State Unit → Prop}
    (hs : ∀ p (a : ArchKernelObj), IK P (setObject (Z := Unit) p (.archObj a)))
    (asid : Asid) (gpa : Word) (ptr : ObjRef) (level : Nat) (table : Bool) :
    IK P (guestUnmap (Z := Unit) asid gpa ptr level table) := by
  unfold guestUnmap
  refine ik_bind (ik_of_keepSt (keepSt_findGuestRoot _) _) fun r => ?_
  rcases r with _ | root
  · exact ik_pure _
  refine ik_bind (ik_of_keepSt (keepSt_guestLookupSlot _ _ _) _) fun t => ?_
  rcases t with _ | tbl
  · exact ik_pure _
  refine ik_bind (ik_of_keepSt (keepSt_getEpt _) _) fun e => ?_
  obtain ⟨_, es⟩ := e
  dsimp only
  refine ik_unlessV _ ?_
  unfold storeGuestEntry
  refine ik_bind (ik_of_keepSt (keepSt_getEpt _) _) fun e => ?_
  obtain ⟨_, _⟩ := e
  exact hs _ _

theorem ik_ioPortRevokeV {P : State Unit → Prop} (hu : ∀ v g, IK P (vcpuUpdate (Z := Unit) v g)) (c : ArchCap) :
    IK P (ioPortRevoke (Z := Unit) c) := by
  unfold ioPortRevoke
  split
  · refine ik_bind (ik_of_keepSt (fun σ x hx => by rw [Set.mem_singleton_iff.1 hx]) _) fun _ => ?_
    unfold NonDet.when
    split
    · exact hu _ _
    · exact ik_pure _
  · exact ik_pure _

theorem il_setArchV (K : List ObjRef) (p : ObjRef) (a : ArchKernelObj) :
    ILK K (setObject (Z := Unit) p (.archObj a)) := by
  refine il_setObject p _ (fun _ h => by cases h) fun old h => ?_
  cases old <;> first
    | rfl
    | (cases h; done)
    | (simp only [aType] at h; (split at h) <;> cases h)

theorem nq_setArchV (K : List ObjRef) (p : ObjRef) (a : ArchKernelObj) :
    NQK K (setObject (Z := Unit) p (.archObj a)) :=
  nq_setObject p _ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by simp only [aType] at h; cases h)

theorem iln_setArchV (K : List ObjRef) (p : ObjRef) (a : ArchKernelObj) :
    IK (ILN K) (setObject (Z := Unit) p (.archObj a)) :=
  iln_ik (il_setArchV K p a) (nq_setArchV [] p a)

theorem iln_vcpuUpdateV (K : List ObjRef) (v : ObjRef) (g : VcpuState → VcpuState) :
    IK (ILN K) (vcpuUpdate (Z := Unit) v g) :=
  iln_ik (il_vcpuUpdateV v g) (nq_vcpuUpdateV v g)

theorem iln_VF (c : Cap) (b : Bool) : IK (ILN []) (finaliseCapVF (Z := Unit) c b) :=
  ik_finaliseCapVF (fun t => iln_ik (il_vcpuDetachF t) (nq_vcpuDetachF t))
    (fun _ _ _ _ _ => ik_guestUnmapV (iln_setArchV []) _ _ _ _ _)
    (fun c => ik_ioPortRevokeV (iln_vcpuUpdateV []) c) (fun c b => iln_finaliseCap c b) c b

theorem fn_VF (c : Cap) (b : Bool) : IK (SInvF.FN []) (finaliseCapVF (Z := Unit) c b) :=
  ik_finaliseCapVF (fun t => SInvF.fn_vcpuDetachF t)
    (fun _ _ _ _ _ => ik_guestUnmapV (fun p a => SInvF.fo_ikn (fun L => iln_setArchV (L ++ []) p a)
      fun _ => SInvF.oi_setObject _ _) _ _ _ _ _)
    (fun c => ik_ioPortRevokeV (fun v g => SInvF.fo_ikn (fun L => iln_vcpuUpdateV (L ++ []) v g)
      fun _ => SInvF.oif_vcpuUpdate v g) c)
    (fun c b => SInvF.fo_finaliseCap c b) c b

theorem ilu_capDeleteVF (slot : CslotPtr) : IKE ILU (capDeleteVF (Z := Unit) slot) := by
  rw [← capDeleteG_vf]
  exact ilu_capDeleteG finFacts_VF iln_VF tcs_remVF tcs_removableVF slot

theorem ilu_capRevokeVF (slot : CslotPtr) : IKE ILU (capRevokeVF (Z := Unit) slot) := by
  rw [← capRevokeG_vf, ← capDeleteG_vf]
  exact ilu_capRevokeG finFacts_VF iln_VF tcs_remVF tcs_removableVF slot

theorem fu_capDeleteVF (slot : CslotPtr) : IKE SInvF.FU (capDeleteVF (Z := Unit) slot) := by
  rw [← capDeleteG_vf]
  exact SInvF.fou_capDeleteG finFacts_VF fn_VF fo_tcs_remVF fo_tcs_removableVF slot

theorem fu_capRevokeVF (slot : CslotPtr) : IKE SInvF.FU (capRevokeVF (Z := Unit) slot) := by
  rw [← capRevokeG_vf, ← capDeleteG_vf]
  exact SInvF.fou_capRevokeG finFacts_VF fn_VF fo_tcs_remVF fo_tcs_removableVF slot

end

end Fl4Proofs.P3.VmFin
