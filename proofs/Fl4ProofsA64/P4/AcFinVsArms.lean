/-
P4 (DESIGN.md §9), S4e, AArch64: **`[W] ArchFinOk` discharged**: every arch cap but the VCPU cap finalises with
`Integrity ∧ PasRefined ∧ K` (`archFinOk_holds`).

The arms of `fl4FinaliseCap` (`Ext/Finalise`):

* frame caps: `unmapPage` (S4a `unmapPage_step`), `extUnmapPage .high` (S4c); Stage-2 frame caps `extUnmapPage .stage2`;
* page table caps: `unmapPageTable` (S4a), `extUnmapTable k` (S4c), the VSpace-root caps `deleteAsid` (`AcFinVsDel`);
* ASID pool caps `deleteAsidPool`; FL4 root caps (Stage-2 VSpace, HighVSpace) `deleteAsid`;
* ASID control, SGI signal, SMC caps and the unmapped caps: nothing (`(.nullCap, .nullCap)`, state unchanged).
Each arm returns `(.nullCap, .nullCap)` and writes only VSpace objects, the ASID table and hardware plumbing, so the result
is `Integrity ∧ PasRefined ∧ NvEq` and `K` is kept by the parameter `hK` (`FinK''.of_nv`, `AcFinVsK`). The ASID of a cap in a
subject-owned slot is the subject's (`asid_of_cap`).

Parameters (the hypotheses of the S4 steps, not state quantifications): `hK : NvEq → K → K` and `hRA : K → RootAlignedA`
([J-align], S4b's root alignment). `archFinOk_holds_K''` instantiates `K := FinK''`.
-/
import Fl4ProofsA64.P4.AcFinVsDel
import Fl4ProofsA64.P4.AcFinArms

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {K : State Unit → Prop}

/-- A step that is a VSpace-only write. -/
def VsOut (aag : PASA L) (σ σ' : State Unit) : Prop := Integrity aag σ σ' ∧ PasRefined aag σ' ∧ NvRa σ σ'

theorem VsOut.refl {σ : State Unit} (hp : PasRefined aag σ) : VsOut aag σ σ :=
  ⟨Integrity.refl _ _, hp, NvRa.refl _⟩

theorem VsOut.of_step {σ σ' : State Unit} (h : Integrity aag σ σ' ∧ PasRefined aag σ' ∧ VsStep σ σ') : VsOut aag σ σ' :=
  ⟨h.1, h.2.1, h.2.2.nv, h.2.2.ra⟩

/-- `m` then `(.nullCap, .nullCap)`. -/
theorem bindNull_vs {σ : State Unit} {m : SMonad Unit Unit} {x : (Cap × Cap) × State Unit}
    (hm : ∀ y ∈ (m σ).1, VsOut aag σ y.2)
    (h : x ∈ ((m >>= fun _ => (pure (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap))) σ).1) :
    x.1 = (.nullCap, .nullCap) ∧ VsOut aag σ x.2 := by
  obtain ⟨y, hy, h2⟩ := bind_mem h
  have e : x = ((.nullCap, .nullCap), y.2) := pure_mem h2
  rw [e]
  exact ⟨rfl, hm y hy⟩

/-- An arm whose every outcome is `(.nullCap, .nullCap)` with a `VsOut` step. -/
theorem FinArm.of_vs {cap : Cap} (hK : ∀ σ σ' : State Unit, NvRa σ σ' → K σ → K σ')
    (h : ∀ (σ : State Unit) (slot : CslotPtr), PasRefined aag σ → K σ → capsOfState σ slot = some cap →
      aag.objAbs slot.1 = aag.subject → ∀ x ∈ (fl4FinaliseCap cap (decide (isFinalCap' cap σ)) σ).1,
        x.1 = (.nullCap, .nullCap) ∧ VsOut aag σ x.2) : FinArm aag K fl4FinaliseCap cap := by
  intro σ slot hp hk _ hc ho x hx
  obtain ⟨e, i, p, nv⟩ := h σ slot hp hk hc ho x hx
  rw [e]
  exact ⟨i, p, hK _ _ nv hk, Or.inl rfl, CapPolicyOk.nullCap _ _, CleanupOk.null⟩

theorem extKindOfAsid_mem {σ : State Unit} {asid : Asid} {y : Option ExtRootKind × State Unit}
    (h : y ∈ ((extKindOfAsid asid : SMonad Unit (Option ExtRootKind)) σ).1) :
    y.2 = σ ∧ ∀ k, y.1 = some k → k ≠ .stage1 := by
  unfold extKindOfAsid at h
  obtain ⟨z, hz, h2⟩ := bind_mem h
  have ez : z = (asidRootKind σ asid, σ) := hz
  subst ez
  have e : y = ((match asidRootKind σ asid with | some .stage1 => none | k => k), σ) := pure_mem h2
  rw [e]
  refine ⟨rfl, fun k hk => ?_⟩
  clear h h2 hz e
  revert hk
  cases asidRootKind σ asid with
  | none => simp
  | some k0 => cases k0 <;> simp <;> (intro h; subst h; simp)

theorem pure_null {σ : State Unit} {x : (Cap × Cap) × State Unit}
    (h : x ∈ ((pure (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) σ).1) (hp : PasRefined aag σ) :
    x.1 = (.nullCap, .nullCap) ∧ VsOut aag σ x.2 := by
  have e : x = ((.nullCap, .nullCap), σ) := pure_mem h
  rw [e]
  exact ⟨rfl, VsOut.refl hp⟩

/-! ### The arms -/

/-- Frame caps. -/
theorem finArm_frame (hK : ∀ σ σ' : State Unit, NvRa σ σ' → K σ → K σ') (hRA : ∀ σ, K σ → RootAlignedA σ)
    (p : ObjRef) (r : CapRights) (sz : VMPageSize) (d : Bool) (m : Option (Asid × VSpaceRef)) :
    FinArm aag K fl4FinaliseCap (.archObjectCap (.frameCap p r sz d m)) := by
  refine FinArm.of_vs hK fun σ slot hp hk hc ho x hx => ?_
  generalize decide (isFinalCap' (.archObjectCap (.frameCap p r sz d m)) σ) = fin at hx
  cases m with
  | none =>
    have e : fl4FinaliseCap (.archObjectCap (.frameCap p r sz d none)) fin =
      (pure (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) := rfl
    rw [e] at hx
    exact pure_null hx hp
  | some m =>
    obtain ⟨asid, va⟩ := m
    have hasid : aag.asidAbs asid = aag.subject := asid_of_cap hp ho hc (show asid ∈ acapAsid _ from ⟨va, rfl⟩)
    have e : fl4FinaliseCap (.archObjectCap (.frameCap p r sz d (some (asid, va)))) fin =
      (extKindOfAsid asid >>= fun k => match k with
        | some .high => extUnmapPage .high sz asid va p >>= fun _ => pure (Cap.nullCap, Cap.nullCap)
        | some _ => pure (Cap.nullCap, Cap.nullCap)
        | none => unmapPage sz asid va p >>= fun _ => pure (Cap.nullCap, Cap.nullCap) :
        SMonad Unit (Cap × Cap)) := rfl
    rw [e] at hx
    obtain ⟨⟨k, s1⟩, hy1, h1⟩ := bind_mem hx
    obtain ⟨hs1, -⟩ := extKindOfAsid_mem hy1
    simp only at hs1
    have hs1' := hs1.symm
    subst hs1'
    cases k with
    | none =>
      exact bindNull_vs (fun y hy => VsOut.of_step (unmapPage_step hp (hRA σ hk) sz asid va p hasid hy)) h1
    | some k =>
      cases k with
      | high => exact bindNull_vs (fun y hy => extUnmapPage_step hp (k := .high) (by simp) sz asid va p hasid hy) h1
      | stage1 => exact pure_null h1 hp
      | stage2 => exact pure_null h1 hp

/-- Stage-2 frame caps. -/
theorem finArm_s2frame (hK : ∀ σ σ' : State Unit, NvRa σ σ' → K σ → K σ')
    (p : ObjRef) (r : CapRights) (sz : VMPageSize) (d : Bool) (m : Option (Asid × VSpaceRef)) :
    FinArm aag K fl4FinaliseCap (.archObjectCap (.ext (.stage2FrameCap p r sz d m))) := by
  refine FinArm.of_vs hK fun σ slot hp hk hc ho x hx => ?_
  generalize decide (isFinalCap' (.archObjectCap (.ext (.stage2FrameCap p r sz d m))) σ) = fin at hx
  cases m with
  | none =>
    have e : fl4FinaliseCap (.archObjectCap (.ext (.stage2FrameCap p r sz d none))) fin =
      (pure (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) := rfl
    rw [e] at hx
    exact pure_null hx hp
  | some m =>
    obtain ⟨asid, va⟩ := m
    have hasid : aag.asidAbs asid = aag.subject := asid_of_cap hp ho hc (show asid ∈ acapAsid _ from ⟨va, rfl⟩)
    have e : fl4FinaliseCap (.archObjectCap (.ext (.stage2FrameCap p r sz d (some (asid, va))))) fin =
      (extUnmapPage .stage2 sz asid va p >>= fun _ => pure (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) := rfl
    rw [e] at hx
    exact bindNull_vs (fun y hy => extUnmapPage_step hp (k := .stage2) (by simp) sz asid va p hasid hy) hx

/-- Page table caps. -/
theorem finArm_pt (hK : ∀ σ σ' : State Unit, NvRa σ σ' → K σ → K σ') (hRA : ∀ σ, K σ → RootAlignedA σ)
    (p : ObjRef) (t : PtType) (m : Option (Asid × VSpaceRef)) :
    FinArm aag K fl4FinaliseCap (.archObjectCap (.pageTableCap p t m)) := by
  refine FinArm.of_vs hK fun σ slot hp hk hc ho x hx => ?_
  generalize decide (isFinalCap' (.archObjectCap (.pageTableCap p t m)) σ) = fin at hx
  cases m with
  | none =>
    have e : fl4FinaliseCap (.archObjectCap (.pageTableCap p t none)) fin =
      (pure (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) := by cases t <;> rfl
    rw [e] at hx
    exact pure_null hx hp
  | some m =>
    obtain ⟨asid, va⟩ := m
    have hasid : aag.asidAbs asid = aag.subject := asid_of_cap hp ho hc (show asid ∈ acapAsid _ from ⟨va, rfl⟩)
    cases t with
    | vsRootPtT =>
      cases fin with
      | false =>
        have e : fl4FinaliseCap (.archObjectCap (.pageTableCap p .vsRootPtT (some (asid, va)))) false =
          (pure (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) := rfl
        rw [e] at hx
        exact pure_null hx hp
      | true =>
        have e : fl4FinaliseCap (.archObjectCap (.pageTableCap p .vsRootPtT (some (asid, va)))) true =
          (deleteAsid asid p >>= fun _ => pure (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) := rfl
        rw [e] at hx
        exact bindNull_vs (fun y hy => VsOut.of_step (deleteAsid_step hp asid p hasid hy)) hx
    | normalPtT =>
      cases fin with
      | false =>
        have e : fl4FinaliseCap (.archObjectCap (.pageTableCap p .normalPtT (some (asid, va)))) false =
          (extKindOfAsid asid >>= fun k => match k with
            | some _ => pure (Cap.nullCap, Cap.nullCap)
            | none => pure (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) := rfl
        rw [e] at hx
        obtain ⟨⟨k, s1⟩, hy1, h1⟩ := bind_mem hx
        obtain ⟨hs1, -⟩ := extKindOfAsid_mem hy1
        simp only at hs1
        have hs1' := hs1.symm
        subst hs1'
        cases k <;> exact pure_null h1 hp
      | true =>
        have e : fl4FinaliseCap (.archObjectCap (.pageTableCap p .normalPtT (some (asid, va)))) true =
          (extKindOfAsid asid >>= fun k => match k with
            | some k => extUnmapTable k asid va p >>= fun _ => pure (Cap.nullCap, Cap.nullCap)
            | none => unmapPageTable asid va p >>= fun _ => pure (Cap.nullCap, Cap.nullCap) :
            SMonad Unit (Cap × Cap)) := rfl
        rw [e] at hx
        obtain ⟨⟨k, s1⟩, hy1, h1⟩ := bind_mem hx
        obtain ⟨hs1, hne⟩ := extKindOfAsid_mem hy1
        simp only at hs1
        have hs1' := hs1.symm
        subst hs1'
        cases k with
        | none =>
          exact bindNull_vs (fun y hy => VsOut.of_step (unmapPageTable_step hp (hRA σ hk) asid va p hasid hy)) h1
        | some k =>
          exact bindNull_vs (fun y hy => extUnmapTable_step hp (hne k rfl) asid va p hasid hy) h1

/-- ASID pool caps. -/
theorem finArm_pool (hK : ∀ σ σ' : State Unit, NvRa σ σ' → K σ → K σ') (p : ObjRef) (b : Asid) :
    FinArm aag K fl4FinaliseCap (.archObjectCap (.asidPoolCap p b)) := by
  refine FinArm.of_vs hK fun σ slot hp hk hc ho x hx => ?_
  generalize decide (isFinalCap' (.archObjectCap (.asidPoolCap p b)) σ) = fin at hx
  cases fin with
  | false =>
    have e : fl4FinaliseCap (.archObjectCap (.asidPoolCap p b)) false =
      (pure (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) := rfl
    rw [e] at hx
    exact pure_null hx hp
  | true =>
    have e : fl4FinaliseCap (.archObjectCap (.asidPoolCap p b)) true =
      (deleteAsidPool b p >>= fun _ => pure (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) := rfl
    rw [e] at hx
    exact bindNull_vs (fun y hy => deleteAsidPool_step hp b p
      (fun a h0 h1 => asid_of_cap hp ho hc (show a ∈ acapAsid (.asidPoolCap p b) from ⟨h1, h0⟩)) hy) hx

/-- The arms that write nothing: ASID control, SGI signal, SMC caps. -/
theorem finArm_nothing (hK : ∀ σ σ' : State Unit, NvRa σ σ' → K σ → K σ') {a : ArchCap}
    (h : ∀ fin, fl4FinaliseCap (.archObjectCap a) fin = (pure (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap))) :
    FinArm aag K fl4FinaliseCap (.archObjectCap a) := by
  refine FinArm.of_vs hK fun σ slot hp hk hc ho x hx => ?_
  rw [h] at hx
  exact pure_null hx hp

/-- FL4 root caps (Stage-2 VSpace, HighVSpace): `deleteAsid` of the ASID of the final cap. -/
theorem finArm_ext_root (hK : ∀ σ σ' : State Unit, NvRa σ σ' → K σ → K σ') (c : ExtArchCap) (q : ObjRef)
    (m : Option Asid)
    (h0 : ∀ fin, fl4FinaliseCap (.archObjectCap (.ext c)) fin = (match m, fin with
      | some asid, true => deleteAsid asid q >>= fun _ => pure (Cap.nullCap, Cap.nullCap)
      | _, _ => pure (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)))
    (hm : ∀ asid, m = some asid → asid ∈ acapAsid (.ext c)) :
    FinArm aag K fl4FinaliseCap (.archObjectCap (.ext c)) := by
  refine FinArm.of_vs hK fun σ slot hp hk hc ho x hx => ?_
  generalize decide (isFinalCap' (.archObjectCap (.ext c)) σ) = fin at hx
  rw [h0] at hx
  cases m with
  | none => exact pure_null hx hp
  | some asid =>
    cases fin with
    | false => exact pure_null hx hp
    | true =>
      exact bindNull_vs (fun y hy => VsOut.of_step (deleteAsid_step hp asid q (asid_of_cap hp ho hc (hm asid rfl)) hy)) hx

/-- **`[W] ArchFinOk` discharged**: every arch cap but the VCPU cap finalises with `Integrity`, `PasRefined` and `K`. -/
theorem archFinOk_holds (hK : ∀ σ σ' : State Unit, NvRa σ σ' → K σ → K σ') (hRA : ∀ σ, K σ → RootAlignedA σ) :
    ArchFinOk aag K where
  arch a hv := by
    cases a with
    | asidPoolCap p b => exact finArm_pool hK p b
    | asidControlCap => exact finArm_nothing hK fun _ => rfl
    | frameCap p r sz d m => exact finArm_frame hK hRA p r sz d m
    | pageTableCap p t m => exact finArm_pt hK hRA p t m
    | vcpuCap v => exact absurd rfl (hv v)
    | sgiSignalCap i t => exact finArm_nothing hK fun _ => rfl
    | smcCap b => exact finArm_nothing hK fun _ => rfl
    | ext c =>
      cases c with
      | stage2VSpaceCap q m =>
        exact finArm_ext_root hK _ q m (fun fin => by cases m <;> cases fin <;> rfl) (by rintro asid rfl; rfl)
      | highVSpaceCap q m =>
        exact finArm_ext_root hK _ q m (fun fin => by cases m <;> cases fin <;> rfl) (by rintro asid rfl; rfl)
      | stage2FrameCap p r sz d m => exact finArm_s2frame hK p r sz d m

/-- **`ArchFinOk` at `FinK`**: the root alignment is `FinK.rootAligned`. -/
theorem archFinOk_holds_K : ArchFinOk aag FinK :=
  archFinOk_holds (fun _ _ nv hk => hk.of_nv nv) (fun _ h => h.rootAligned)

/-- `ArchFinOk` for S2f's loop invariant `FinK''`. -/
theorem archFinOk_holds_K'' : ArchFinOk aag FinK'' :=
  archFinOk_holds (fun _ _ nv hk => hk.of_nv nv) (fun _ h => h.k.rootAligned)

end

end Fl4ProofsA64.P4
