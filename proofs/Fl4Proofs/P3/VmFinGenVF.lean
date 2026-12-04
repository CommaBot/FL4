/-
P3 (line mmuAD, Wave 3 finish-fact families): the long families' finaliser facts at `finaliseCapVF`, and the generic
transfer from `finaliseCap` to `finaliseCapVF` for a predicate the three hooks keep (spec only). No named premise.
-/
import Fl4Proofs.P3.VmFinFamHook
import Fl4Proofs.P3.VmFinGenLSi
import Fl4Proofs.P3.VmFinGenLSg
import Fl4Proofs.P3.VmFinGenLLd
import Fl4Proofs.P3.VmFinGenLFo
open Classical

namespace Fl4Proofs.P3.VmFin
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.SInv Fl4Proofs.P3.SInvU

noncomputable section

set_option maxHeartbeats 1000000

theorem isFinalCap'_capAt {σ σ' : State Unit} (h : SInvU.capAt σ' = SInvU.capAt σ) (c : Cap) :
    isFinalCap' (Z := Unit) c σ' ↔ isFinalCap' (Z := Unit) c σ := by
  have e : {cref | ∃ cap', ((getCap cref : SMonad Unit Cap) σ').1 = {(cap', σ')} ∧
        genObjRefs c ∩ genObjRefs cap' ≠ ∅}
      = {cref | ∃ cap', ((getCap cref : SMonad Unit Cap) σ).1 = {(cap', σ)} ∧
        genObjRefs c ∩ genObjRefs cap' ≠ ∅} := by
    ext x
    simp only [Set.mem_setOf_eq, getCap_set_capAt, h]
  unfold isFinalCap'
  rw [e]

theorem sRefs_directNull {c : Cap} (h : DirectNull c) : sRefs c = ∅ := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> rfl

theorem finFacts_VF : FinFacts (finaliseCapVF (Z := Unit)) where
  keep := by
    intro σ s c h b y hy
    obtain ⟨σ1, hh, hy | ⟨rfl, -⟩⟩ := finaliseCapVF_cases c b σ y hy
    · exact finaliseCap_keepAt (by rw [hh.capAt]; exact h) b y hy
    · rw [hh.capAt]; exact h
  cov := by
    intro c b σ y hy
    obtain ⟨σ1, -, hy | ⟨rfl, -⟩⟩ := finaliseCapVF_cases c b σ y hy
    · exact finaliseCap_cov c b σ1 y hy
    · show covR .nullCap ⊆ _
      rw [covR_null]; exact Set.empty_subset _
  step := by
    intro σ hI s cap hc hnn y hy
    obtain ⟨σ1, hh, hy | ⟨rfl, hd⟩⟩ := finaliseCapVF_cases cap _ σ y hy
    all_goals
      have hv := hh.uv
      have hI1 : UtInv'' σ1 := by show UtInv''V (uV σ1); rw [hv]; exact hI
      have hc1 : SInvU.capAt σ1 s = some cap := by rw [hh.capAt]; exact hc
    · have e : decide (isFinalCap' (Z := Unit) cap σ) = decide (isFinalCap' (Z := Unit) cap σ1) :=
        decide_eq_decide.2 (isFinalCap'_capAt hh.capAt cap).symm
      rw [e] at hy
      exact SInvU.fin_step hI1 hc1 hnn hy
    · exact ⟨hI1, hc1, fun _ => safeDel_of_sRefs (sRefs_directNull hd), fun h => absurd trivial h⟩

/-- A predicate kept by `finaliseCap` and the three hooks is kept by `finaliseCapVF`. -/
theorem ik_finaliseCapVF {P : State Unit → Prop} (hd : ∀ t, IK P (vcpuDetachF (Z := Unit) t))
    (hg : ∀ a g p l tb, IK P (guestUnmap (Z := Unit) a g p l tb)) (hi : ∀ c, IK P (ioPortRevoke (Z := Unit) c))
    (hf : ∀ c b, IK P (finaliseCap (Z := Unit) c b)) (c : Cap) (b : Bool) : IK P (finaliseCapVF (Z := Unit) c b) := by
  intro σ hσ y hy
  obtain ⟨σ1, hh, hy | ⟨rfl, -⟩⟩ := finaliseCapVF_cases c b σ y hy
  · exact hf c b σ1 (hh.keep hd hg hi hσ) y hy
  · exact hh.keep hd hg hi hσ

/-- A predicate of the untyped view is kept by `finaliseCapVF` when `finaliseCap` keeps it. -/
theorem ik_finaliseCapVF_uv {P : UView → Prop} (hf : ∀ c b, IK (fun σ => P (uV σ)) (finaliseCap (Z := Unit) c b))
    (c : Cap) (b : Bool) : IK (fun σ => P (uV σ)) (finaliseCapVF (Z := Unit) c b) :=
  ik_finaliseCapVF (fun t => ik_of_uk (fun _ _ e h => by rw [e]; exact h) fun _ => uk_vcpuDetachF t)
    (fun _ _ _ _ _ => ik_of_uk (fun _ _ e h => by rw [e]; exact h) fun _ => uk_guestUnmap _ _ _ _ _)
    (fun c => ik_of_uk (fun _ _ e h => by rw [e]; exact h) fun _ => uk_ioPortRevoke c) hf c b

/-- A result fact of `finaliseCap` that `(nullCap, nullCap)` has. -/
theorem ov_finaliseCapVF {Q : Cap × Cap → Prop} (hf : ∀ c b σ x, x ∈ (finaliseCap (Z := Unit) c b σ).1 → Q x.1)
    (h0 : Q (.nullCap, .nullCap)) (c : Cap) (b : Bool) (σ : State Unit) (x : (Cap × Cap) × State Unit)
    (hx : x ∈ (finaliseCapVF (Z := Unit) c b σ).1) : Q x.1 := by
  obtain ⟨σ1, -, hx | ⟨rfl, -⟩⟩ := finaliseCapVF_cases c b σ x hx
  · exact hf c b σ1 x hx
  · exact h0

theorem iv_fin_remVF {t : ObjRef} {w : UView} (h : SInvIV.IVV t w) {sl : CslotPtr} {cap : Cap}
    (hc : w.2.1 sl = some cap) {σ : State Unit} {x : (Cap × Cap) × State Unit} {fin : Bool}
    (hx : x ∈ (finaliseCapVF (Z := Unit) cap fin σ).1) : SInvIV.NotIV t sl ∨ x.1.1 = .nullCap := by
  obtain ⟨σ1, -, hx | ⟨rfl, -⟩⟩ := finaliseCapVF_cases cap fin σ x hx
  · exact SInvIV.iv_fin_rem h hc hx
  · exact Or.inr rfl

theorem fin_remVF {N : Irq → ObjRef} {w : UView} (h : SInvG.NOV N w) {sl : CslotPtr} {cap : Cap}
    (hc : w.2.1 sl = some cap) {σ : State Unit} {x : (Cap × Cap) × State Unit} {fin : Bool}
    (hx : x ∈ (finaliseCapVF (Z := Unit) cap fin σ).1) : SInvG.NotNode N sl ∨ SInvG.NtfnOrNull x.1.1 := by
  obtain ⟨σ1, -, hx | ⟨rfl, -⟩⟩ := finaliseCapVF_cases cap fin σ x hx
  · exact SInvG.fin_rem h hc hx
  · exact Or.inr (Or.inl rfl)

/-- The finalisation at the hooked state, its `isFinal` flag read there. -/
theorem finVF_at {σ : State Unit} {s : CslotPtr} {cap : Cap} (hc : SInvU.capAt σ s = some cap)
    {y : (Cap × Cap) × State Unit}
    (hy : y ∈ (finaliseCapVF (Z := Unit) cap (decide (isFinalCap' (Z := Unit) cap σ)) σ).1) :
    ∃ σ1, HookStep σ σ1 ∧ SInvU.capAt σ1 s = some cap ∧
      (y ∈ (finaliseCap (Z := Unit) cap (decide (isFinalCap' (Z := Unit) cap σ1)) σ1).1 ∨
        (y = ((.nullCap, .nullCap), σ1) ∧ DirectNull cap)) := by
  obtain ⟨σ1, hh, h⟩ := finaliseCapVF_cases _ _ σ y hy
  refine ⟨σ1, hh, by rw [hh.capAt]; exact hc, h.imp_left fun h => ?_⟩
  rw [← decide_eq_decide.2 (isFinalCap'_capAt hh.capAt cap)] at h
  exact h

theorem directNull_not_thread {cap : Cap} (h : DirectNull cap) (t : ObjRef) : cap ≠ .threadCap t := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> exact fun h => by cases h

theorem tcs_remVF {σ : State Unit} {cap : Cap} {y : (Cap × Cap) × State Unit}
    (hy : y ∈ (finaliseCapVF (Z := Unit) cap (decide (isFinalCap' (Z := Unit) cap σ)) σ).1) {s : CslotPtr}
    (hc3 : SInvU.capAt y.2 s = some cap) (hrm : ¬ capRemoveable y.1.1 s) : TcSafe [] y.2 s y.1.1 := by
  obtain ⟨σ1, hh, h⟩ := finaliseCapVF_cases _ _ σ y hy
  rcases h with h | ⟨rfl, -⟩
  · rw [← decide_eq_decide.2 (isFinalCap'_capAt hh.capAt cap)] at h
    exact SInv.tcs_rem h hc3 hrm
  · exact absurd trivial hrm

theorem tcs_removableVF {σ : State Unit} (hI : UtInv'' σ) {s : CslotPtr} {cap : Cap}
    (hc : SInvU.capAt σ s = some cap) {y : (Cap × Cap) × State Unit}
    (hy : y ∈ (finaliseCapVF (Z := Unit) cap (decide (isFinalCap' (Z := Unit) cap σ)) σ).1)
    (hc3 : SInvU.capAt y.2 s = some cap) (hrm : capRemoveable y.1.1 s) : TcSafe [] y.2 s .nullCap := by
  obtain ⟨σ1, hh, hc1, h | ⟨rfl, hd⟩⟩ := finVF_at hc hy
  · exact SInv.tcs_removable (by show UtInv''V (uV σ1); rw [hh.uv]; exact hI) hc1 h hc3 hrm
  · exact tcSafe_of_not fun t e => directNull_not_thread hd t (Option.some.inj (hc3.symm.trans e))

theorem fo_tcs_remVF {σ : State Unit} {cap : Cap} {y : (Cap × Cap) × State Unit}
    (hy : y ∈ (finaliseCapVF (Z := Unit) cap (decide (isFinalCap' (Z := Unit) cap σ)) σ).1) {s : CslotPtr}
    (hc3 : SInvU.capAt y.2 s = some cap) (hrm : ¬ capRemoveable y.1.1 s) :
    TcSafe (SInvF.oL y.2 ++ []) y.2 s y.1.1 := by
  obtain ⟨σ1, hh, h⟩ := finaliseCapVF_cases _ _ σ y hy
  rcases h with h | ⟨rfl, -⟩
  · rw [← decide_eq_decide.2 (isFinalCap'_capAt hh.capAt cap)] at h
    exact SInvF.fo_tcs_rem h hc3 hrm
  · exact absurd trivial hrm

theorem fo_tcs_removableVF {K : List ObjRef} {σ : State Unit} (hI : UtInv'' σ) {s : CslotPtr} {cap : Cap}
    (hc : SInvU.capAt σ s = some cap) {y : (Cap × Cap) × State Unit}
    (hy : y ∈ (finaliseCapVF (Z := Unit) cap (decide (isFinalCap' (Z := Unit) cap σ)) σ).1)
    (hc3 : SInvU.capAt y.2 s = some cap) (hrm : capRemoveable y.1.1 s) : TcSafe K y.2 s .nullCap := by
  obtain ⟨σ1, hh, hc1, h | ⟨rfl, hd⟩⟩ := finVF_at hc hy
  · exact SInvF.fo_tcs_removable (by show UtInv''V (uV σ1); rw [hh.uv]; exact hI) hc1 h hc3 hrm
  · exact tcSafe_of_not fun t e => directNull_not_thread hd t (Option.some.inj (hc3.symm.trans e))

end

end Fl4Proofs.P3.VmFin
