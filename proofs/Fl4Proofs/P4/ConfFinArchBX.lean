/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, `fpuRelease` and `archFinaliseCap`** (l4v `fpu_release_reads_respects`,
`arch_finalise_cap_reads_respects`).

Premises: `[S] FinArchPre` (label facts of the cap being finalised), `PasRefined`, `RootAlignedA`, `VsAligned` on the first state,
`[P] X86HwP`. No new [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfFinArchX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- `fpu_release` of a readable thread: both runs see whether it owns the FPU. -/
theorem fpuRelease_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {th : ObjRef} (ht : aag.canRead th) : ERun aag l (fpuRelease th : SMonad DetExt Unit) s t := by
  intro x hx y hy
  have hobs : xfr_obs aag l th := Or.inl ht
  have own : s.archState.x64CurrentFpuOwner = some th ↔ t.archState.x64CurrentFpuOwner = some th := by
    have e := (xfr_at hI hA hobs).2
    unfold hwFpuOfX at e
    constructor <;> intro h
    · rw [if_pos h] at e
      by_contra hc
      rw [if_neg hc] at e
      cases e
    · rw [if_pos h] at e
      by_contra hc
      rw [if_neg hc] at e
      cases e
  unfold fpuRelease at hx hy
  obtain ⟨y1, h1, hx1⟩ := bind_mem hx
  obtain ⟨z1, g1, hy1⟩ := bind_mem hy
  have e1 : y1 = (s.archState.x64CurrentFpuOwner, s) := h1
  have e1' : z1 = (t.archState.x64CurrentFpuOwner, t) := g1
  subst e1 e1'
  rcases when_memS hx1 with ⟨hc, hx2⟩ | ⟨hc, ex⟩ <;> rcases when_memS hy1 with ⟨hc', hy2⟩ | ⟨hc', ey⟩
  rotate_left
  · exact absurd (own.mp hc) hc'
  · exact absurd (own.mpr hc') hc
  · rw [ex, ey]; exact ⟨rfl, hI, hA⟩
  have pre : ∀ u : State DetExt, u.archState.x64CurrentFpuOwner = some th →
      ∀ z, u.archState.x64CurrentFpuOwner = some z → xfr_obs aag l z := fun u h z hz => by
    rw [h] at hz; cases hz; exact hobs
  exact xfr_rr_switch none s t hI hA (pre s hc) (pre t hc') x hx2 y hy2

/-- **[S]** The label facts `archFinaliseCap` needs of the cap it finalises. -/
def FinArchPre (aag : PASX L) : ArchCap → Bool → Prop
  | .asidPoolCap _ b, true => ∃ a, a ≠ 0 ∧ asidHighBitsOf a = asidHighBitsOf b ∧ aag.asidAbs a = aag.subject
  | .pml4Cap _ (some a), true => a ≠ 0 ∧ aag.asidAbs a = aag.subject
  | .pdPointerTableCap _ (some (a, _)), true => aag.asidAbs a = aag.subject
  | .pageDirectoryCap _ (some (a, v)), true => aag.asidAbs a = aag.subject ∧ UserPml4 (ucast 9 (getPml4Index v))
  | .pageTableCap p (some (a, v)), true => aag.asidAbs a = aag.subject ∧ UserPml4 (ucast 9 (getPml4Index v)) ∧ aag.canRead p
  | .pageCap _ _ _ _ _ (some (a, v)), _ => aag.asidAbs a = aag.subject ∧ UserPml4 (ucast 9 (getPml4Index v))
  | .eptCap _ level (some (a, _)), true => level = 0 → a ≠ 0 ∧ aag.asidAbs a = aag.subject
  | _, _ => True

theorem xfa_then {α β : Type} {aag : PASX L} {l : L} {s t : State DetExt} {m : SMonad DetExt α} (v : β)
    (hm : ERun aag l m s t) : ERun aag l (m >>= fun _ => pure v : SMonad DetExt β) s t :=
  rr_bind hm fun _ _ _ _ _ hI hA => pureRR hI hA v

/-- **`arch_finalise_cap_reads_respects`**. -/
theorem archFinaliseCap_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hra : RootAlignedA s)
    (hal : VsAligned s) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (c : ArchCap) (f : Bool)
    (h : FinArchPre aag c f) : ERun aag l (archFinaliseCap c f : SMonad DetExt (Cap × Cap)) s t := by
  have skip : ∀ v : Cap × Cap, ERun aag l (pure v : SMonad DetExt (Cap × Cap)) s t := fun v => pureRR hI hA v
  cases c with
  | asidPoolCap p b =>
    cases f
    · exact skip _
    · exact xfa_then _ (deleteAsidPool_rr hI hA p h)
  | pml4Cap p m =>
    rcases m with _ | a <;> cases f <;> first | exact skip _ | exact xfa_then _ (deleteAsid_rr hI hA p h.1 h.2)
  | pdPointerTableCap p m =>
    rcases m with _ | ⟨a, v⟩ <;> cases f <;> first | exact skip _ | exact xfa_then _ (unmapPdpt_rr hp hra hI hA h v p)
  | pageDirectoryCap p m =>
    rcases m with _ | ⟨a, v⟩ <;> cases f <;>
      first | exact skip _ | exact xfa_then _ (unmapPd_rr hp hra hal hI hA h.1 v p h.2)
  | pageTableCap p m =>
    rcases m with _ | ⟨a, v⟩ <;> cases f <;>
      first | exact skip _ | exact xfa_then _ (unmapPageTable_rr hp hra hal hI hA h.1 v p h.2.1 h.2.2)
  | pageCap d p r mt sz m =>
    rcases m with _ | ⟨a, v⟩ <;> cases f <;>
      first | exact skip _ | exact xfa_then _ (unmapPage_rr hp hra hal hI hA sz h.1 v p h.2)
  | eptCap p lv m =>
    rcases m with _ | ⟨a, v⟩ <;> cases f
    · exact skip _
    · exact skip _
    · exact skip _
    · refine xfa_then _ (fun x hx y hy => ?_)
      rcases when_memS hx with ⟨hc, hx'⟩ | ⟨hc, ex⟩ <;> rcases when_memS hy with ⟨hc', hy'⟩ | ⟨hc', ey⟩
      · exact deleteAsid_rr hI hA p (h hc).1 (h hc).2 x hx' y hy'
      · exact absurd hc hc'
      · exact absurd hc' hc
      · rw [ex, ey]; exact ⟨rfl, hI, hA⟩
  | _ => cases f <;> exact skip _

end

end Fl4Proofs.P4
