/-
P3 (line mmuAD, Wave 3 finish-fact families, step (b) continued): the generalised deletion families `b` (`B L E K C`;
`B [] [] [] ⊤ ↔ FaultTcbsS ∧ NQB`), `pj`, `yk`, `hu`, `ct` and `nq` at `finaliseCapVF` (`capDeleteVF`, `capRevokeVF`).
Each instance is the generalised family's `capDeleteG` / `capRevokeG` lemma with the finaliser fact from
`ik_finaliseCapVF` (the native `finaliseCap` lemma and the three hook lemmas). No named premise.
-/
import Fl4Proofs.P3.VmFinVF
import Fl4Proofs.P3.VmFinFamB
import Fl4Proofs.P3.VmFinGenB
import Fl4Proofs.P3.VmFinGenPj
import Fl4Proofs.P3.VmFinGenYk
import Fl4Proofs.P3.VmFinGenHu
import Fl4Proofs.P3.VmFinGenCt
import Fl4Proofs.P3.VmFinGenNq
open Classical

namespace Fl4Proofs.P3.VmFin
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.SInv

noncomputable section

set_option maxHeartbeats 1000000

/-! ## `B` (`FaultTcbsS` with `NQB`) -/

section B
variable {L E K : List ObjRef} {C : ObjRef → Prop}

theorem b_VF (c : Cap) (b : Bool) : BK L E K C (finaliseCapVF (Z := Unit) c b) :=
  ik_finaliseCapVF (fun t => b_vcpuDetachF t) (fun _ _ _ _ _ => ik_guestUnmapV (fun p a => b_setArchV p a) _ _ _ _ _)
    (fun c => ik_ioPortRevokeV (fun v g => b_vcpuUpdateV v g) c) (fun c b => b_finaliseCap c b) c b

theorem b_capDeleteVF (slot : CslotPtr) : BKE L E K C (capDeleteVF (Z := Unit) slot) := by
  rw [← capDeleteG_vf]; exact b_capDeleteG b_VF slot

theorem b_capRevokeVF (slot : CslotPtr) : BKE L E K C (capRevokeVF (Z := Unit) slot) := by
  rw [← capRevokeG_vf, ← capDeleteG_vf]; exact b_capRevokeG b_VF slot

end B

/-! ## `PJ` -/

section PJ
variable {Lp : List ObjRef}

theorem pj_VF (c : Cap) (b : Bool) : PJK Lp (finaliseCapVF (Z := Unit) c b) :=
  ik_finaliseCapVF (fun t => pj_vcpuDetachF t) (fun _ _ _ _ _ => ik_guestUnmapV (fun p a => pj_setArchV p a) _ _ _ _ _)
    (fun c => ik_ioPortRevokeV (fun v g => pj_vcpuUpdateV v g) c) (fun c b => pj_finaliseCap c b) c b

theorem pj_capDeleteVF (slot : CslotPtr) : PJKE Lp (capDeleteVF (Z := Unit) slot) := by
  rw [← capDeleteG_vf]; exact pj_capDeleteG pj_VF slot

theorem pj_capRevokeVF (slot : CslotPtr) : PJKE Lp (capRevokeVF (Z := Unit) slot) := by
  rw [← capRevokeG_vf, ← capDeleteG_vf]; exact pj_capRevokeG pj_VF slot

end PJ

/-! ## The current thread -/

section CT
variable {cq : ObjRef}

theorem ct_VF (c : Cap) (b : Bool) : CTK cq (finaliseCapVF (Z := Unit) c b) :=
  ik_finaliseCapVF (fun t => ct_vcpuDetachF t) (fun _ _ _ _ _ => ik_guestUnmapV (fun p _ => ct_setObject p _) _ _ _ _ _)
    (fun c => ik_ioPortRevokeV (fun v g => ct_vcpuUpdateV v g) c) (fun c b => ct_finaliseCap c b) c b

theorem ct_capDeleteVF (slot : CslotPtr) : CTKE cq (capDeleteVF (Z := Unit) slot) := by
  rw [← capDeleteG_vf]; exact ct_capDeleteG ct_VF slot

theorem ct_capRevokeVF (slot : CslotPtr) : CTKE cq (capRevokeVF (Z := Unit) slot) := by
  rw [← capRevokeG_vf, ← capDeleteG_vf]; exact ct_capRevokeG ct_VF slot

end CT

/-! ## `NQ K` -/

section NQ
variable {Kq : List ObjRef}

theorem nq_VF (c : Cap) (b : Bool) : NQK Kq (finaliseCapVF (Z := Unit) c b) :=
  ik_finaliseCapVF (fun t => nq_vcpuDetachF t) (fun _ _ _ _ _ => ik_guestUnmapV (fun p a => nq_setArchV Kq p a) _ _ _ _ _)
    (fun c => ik_ioPortRevokeV (fun v g => nq_vcpuUpdateV v g) c) (fun c b => SInv.nq_finaliseCap c b) c b

theorem nq_capDeleteVF (slot : CslotPtr) : NQKE Kq (capDeleteVF (Z := Unit) slot) := by
  rw [← capDeleteG_vf]; exact nq_capDeleteG nq_VF slot

theorem nq_capRevokeVF (slot : CslotPtr) : NQKE Kq (capRevokeVF (Z := Unit) slot) := by
  rw [← capRevokeG_vf, ← capDeleteG_vf]; exact nq_capRevokeG nq_VF slot

end NQ

/-! ## `YP` -/

section YK
open SInvUZ
variable {PD : PgSet} {FS : Set Nat}

theorem yk_VF (c : Cap) (b : Bool) : YK PD FS (finaliseCapVF (Z := Unit) c b) :=
  ik_finaliseCapVF (fun t => yk_vcpuDetachF t) (fun _ _ _ _ _ => ik_guestUnmapV (fun p _ => SInvUZ.yk_setObject p _) _ _ _ _ _)
    (fun c => ik_ioPortRevokeV (fun v g => yk_vcpuUpdateV v g) c) (fun c b => SInvUZ.yk_finaliseCap c b) c b

theorem yk_capDeleteVF (slot : CslotPtr) : YKE PD FS (capDeleteVF (Z := Unit) slot) := by
  rw [← capDeleteG_vf]; exact yk_capDeleteG yk_VF slot

theorem yk_capRevokeVF (slot : CslotPtr) : YKE PD FS (capRevokeVF (Z := Unit) slot) := by
  rw [← capRevokeG_vf, ← capDeleteG_vf]; exact yk_capRevokeG yk_VF slot

end YK

/-! ## `HU` (the cap half of the untyped-zero invariant): a predicate of the untyped view -/

section HU
open SInvUZ SInvV
variable {U : UtSet}

theorem capOpt_eq_capAt (σ : State Unit) (p : ObjRef) (cref : CnodeIndex) :
    capOpt (σ.kheap p) cref = SInvU.capAt σ (p, cref) := by
  unfold SInvU.capAt
  rcases σ.kheap p with _ | o
  · rfl
  · cases o <;> first | rfl | (simp only [capOpt, SInvU.capView]; split <;> rfl)

/-- `HU` read off the untyped view. -/
def HUV (U : UtSet) (w : SInvU.UView) : Prop := ∀ p cref c, w.2.1 (p, cref) = some c → UtIn U c

theorem hu_iff (σ : State Unit) : SInvUZ.HU U σ ↔ HUV U (SInvU.uV σ) := by
  unfold SInvUZ.HU HUV
  simp only [capOpt_eq_capAt]
  rfl

theorem hu_VF (c : Cap) (b : Bool) : IKH (SInvUZ.HU U) (finaliseCapVF (Z := Unit) c b) := by
  have h := ik_finaliseCapVF_uv (P := HUV U)
    (fun c b σ hσ y hy => (hu_iff y.2).1 (hu_finaliseCap c b σ ((hu_iff σ).2 hσ) y hy)) c b
  exact fun σ hσ y hy => (hu_iff y.2).2 (h σ ((hu_iff σ).1 hσ) y hy)

theorem rv_VF (c : Cap) (b : Bool) :
    RV (fun r : Cap × Cap => ∀ x n f, r.1 ≠ .untypedCap false x n f) (finaliseCapVF (Z := Unit) c b) :=
  fun σ x hx => ov_finaliseCapVF (Q := fun r : Cap × Cap => ∀ x n f, r.1 ≠ .untypedCap false x n f)
    (fun c b σ x hx => rv_finaliseCap_ut c b σ x hx) (fun _ _ _ h => by cases h) c b σ x hx

theorem hu_capDeleteVF (slot : CslotPtr) : IKHE (ε := Unit) (SInvUZ.HU U) (capDeleteVF (Z := Unit) slot) := by
  rw [← capDeleteG_vf]; exact hu_capDeleteG hu_VF rv_VF slot

theorem hu_capRevokeVF (slot : CslotPtr) : IKHE (ε := Unit) (SInvUZ.HU U) (capRevokeVF (Z := Unit) slot) := by
  rw [← capRevokeG_vf, ← capDeleteG_vf]; exact hu_capRevokeG hu_VF rv_VF slot

end HU

end

end Fl4Proofs.P3.VmFin
