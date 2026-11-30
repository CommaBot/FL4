/-
# P2 (AArch64 integration, P2-A64X gen 18): **the words of the route-C walks outside an excluded set `Ex`**

The Architect's ruling of 05:59Z, step 2: the generic-set counterpart of `P2/CutRrA.lean`'s `rb_*` / `nv_*` word
lemmas (x86_64 `P2/E2EPSl.lean`'s `RegionOKE` / `KsNoE` approach). Every word lemma here is the original's name with a
`P` suffix and gives **`NvP K Vc vcpuOf Ex b`** (`NvA ∧ ¬ Ex`: outside both the rule-7 / rule-8 lock words and `Ex`),
from the original's `NvA` and the region fact behind it. The facts about `Ex` the walks use:

* **`ExOKA Ex K`** [J]: `reg` — no `Ex` word lies in a region other than `.none` (TCB, slot, node, SC, endpoint /
  reply, notification words); `ks` — no `Ex` word lies in the kernel-state globals `[ksb, ksb + 223488)`;
* `nvP_iff`: `NvP K Vc vcpuOf Ex b ↔ ¬ VEx K Vc vcpuOf Ex b` (`P2/E2EPCutVA.lean`), `nvP_eq` (as functions);
* the PTE instance **`exOKA_pte`**: `reg` from `RegionOKP.none` (a PTE word is region `.none`), `ks` from
  **`KsNoEA`** [J] (no PTE word in the kernel-state globals: an obligation of the epoch contract at `KLayoutP`, the
  ruling's step 3, for A64-S1A + A64-Boot; trivial at `K.ptes = ∅`, `ksNoEA_empty`).

New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.CutNbwA
import Fl4ProofsA64.P2.E2EPCutVA
open Aeneas Aeneas.Std Result
set_option autoImplicit false

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2
open Fl4Proofs.P2.Serial (Owner ClsOwner)
open Fl4ProofsA64.P2.OwnMap
open Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P2.E2EPA (VEx)

noncomputable section
open Classical

/-- A word outside the rule-7 / rule-8 lock words and outside `Ex`. -/
abbrev NvP (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (Ex : U64 → Prop) (b : U64) : Prop :=
  NvA K Vc vcpuOf b ∧ ¬ Ex b

/-- **The facts about the excluded set** [J] (module docstring). -/
structure ExOKA (Ex : U64 → Prop) (K : KLayout) : Prop where
  reg : ∀ b, region K b ≠ .none → ¬ Ex b
  ks : ∀ o : U64, o.val < 223488 → ¬ Ex (core.num.U64.wrapping_add K.ksb o)

section
variable {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64} {Ex : U64 → Prop}

theorem nvP_iff {b : U64} : NvP K Vc vcpuOf Ex b ↔ ¬ VEx K Vc vcpuOf Ex b :=
  ⟨fun ⟨h1, h2⟩ h => Or.elim h h1 h2, fun h => ⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩⟩

theorem nvP_eq : (fun b => ¬ VEx K Vc vcpuOf Ex b) = NvP K Vc vcpuOf Ex :=
  funext fun _ => propext nvP_iff.symm

/-- `R ∧ NvP` is the joint cut of `R`. -/
theorem rsE_nvP {S : Type} (R : S → U64 → Prop) (s : S) :
    E2EVA.rsE (VEx K Vc vcpuOf Ex) R s = fun b => R s b ∧ NvP K Vc vcpuOf Ex b :=
  funext fun _ => propext ⟨fun ⟨h1, h2⟩ => ⟨h1, nvP_iff.mpr h2⟩, fun ⟨h1, h2⟩ => ⟨h1, nvP_iff.mp h2⟩⟩

/-- A word of a region other than `.none`, outside the rule-7 / rule-8 lock words, is outside the joint cut. -/
theorem nvP_reg (hX : ExOKA Ex K) {b : U64} (h : NvA K Vc vcpuOf b) (hr : region K b ≠ .none) :
    NvP K Vc vcpuOf Ex b :=
  ⟨h, hX.reg b hr⟩

end

/-! ## The PTE instance -/

/-- **`KsNoEA`** [J] (the epoch contract at `KLayoutP`, step 3; A64-S1A + A64-Boot): no word of `Ex` lies in the
kernel-state globals `[K.ksb, K.ksb + 223488)`. -/
def KsNoEA (Ex : U64 → Prop) (K : KLayout) : Prop :=
  ∀ o : U64, o.val < 223488 → ¬ Ex (core.num.U64.wrapping_add K.ksb o)

theorem ksNoEA_empty {K : OwnMapP.KLayoutP} (h : K.ptes = ∅) : KsNoEA (· ∈ K.ptes) K.toKLayout :=
  fun _ _ hp => by rw [h] at hp; exact hp

/-- **The PTE words as the excluded set** (`RegionOKP.none`, `KsNoEA`). -/
theorem exOKA_pte {K : OwnMapP.KLayoutP} (hK : OwnMapP.RegionOKP K) (hks : KsNoEA (· ∈ K.ptes) K.toKLayout) :
    ExOKA (· ∈ K.ptes) K.toKLayout :=
  ⟨fun b hr hp => hr (hK.none b hp), hks⟩

/-! ## Words of `VmBase`'s layout outside the joint cut -/

section base
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Vc : Set U64} {vcpuOf : U64 → U64} {s : S} {Ex : U64 → Prop}

theorem rb_nvP (hVn : VcNone K Vc) (hX : ExOKA Ex K) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {y off : U64}
    (hy : y ∈ T) (h1 : 224 ≤ off.val) (h2 : off.val < 4096) (h : vcpuOf y = 0#u64 ∨ ¬ RegOffA off.val) :
    NvP K Vc vcpuOf Ex (fld y off) :=
  nvP_reg hX (rb_nv hVn P hy h1 h2 h) (by rw [rb_reg P hy h1 h2]; intro e; cases e)

theorem rb_nvTP (hVn : VcNone K Vc) (hX : ExOKA Ex K) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {y off : U64}
    (hy : y ∈ T) (h1 : 192 ≤ off.val) (h2 : off.val < 4096) (h0 : vcpuOf y = 0#u64) :
    NvP K Vc vcpuOf Ex (fld y off) := by
  by_cases h : off.val < 224
  · exact nvP_reg hX (rb_nvT hVn P hy h1 h2 h0) (by rw [rb_hv P hy h1 h]; intro e; cases e)
  · exact rb_nvP hVn hX P hy (by omega) h2 (Or.inl h0)

theorem rb_nvRegP (hVn : VcNone K Vc) (hX : ExOKA Ex K) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {y r : U64}
    (hy : y ∈ T) (h0 : vcpuOf y = 0#u64) (hr : r.val < 384) : NvP K Vc vcpuOf Ex (regA y r) := by
  obtain ⟨k, hk, e⟩ := regA_eq (P.tp y hy) hr
  rw [e]; exact rb_nvP hVn hX P (off := k) hy (by omega) (by omega) (Or.inl h0)

theorem rb_nvNodeP (hVn : VcNone K Vc) (hX : ExOKA Ex K) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {o : U64}
    (ho : o.val < 4288) : NvP K Vc vcpuOf Ex (L.nodeAt s (L.cpu s) o) :=
  nvP_reg hX (rb_nvNode hVn P ho) (by rw [P.lay.node _ _ (P.inNode o ho)]; intro e; cases e)

theorem rb_nvKsP (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (hX : ExOKA Ex K) {o : U64} (ho : o.val < 256) (h8 : o.val % 8 = 0) :
    NvP K Vc vcpuOf Ex (core.num.U64.wrapping_add (L.ksb s) o) :=
  ⟨rb_nvKs P hO ho h8, by rw [← P.kb]; exact hX.ks o (by omega)⟩

theorem rb_scCutP (hVn : VcNone K Vc) (hX : ExOKA Ex K) (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {c : U64}
    (hc : c ∈ Scs) : ScAcc (NvP K Vc vcpuOf Ex) (NcW K Vc vcpuOf) c (Z c) :=
  have S := rb_scCut hVn P hc
  ⟨fun b ha hb => nvP_reg hX (S.rd b ha hb) (by rw [rb_scReg P hc hb]; intro e; cases e), S.wr, S.cons⟩

end base

section words
variable {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64} {Ex : U64 → Prop}

theorem nvd_rscP (hVn : VcNone K Vc) (hX : ExOKA Ex K) {b p : U64} (hr : region K b = .sc p) :
    NvP K Vc vcpuOf Ex b :=
  nvP_reg hX (nvd_rsc hVn hr) (by rw [hr]; intro e; cases e)

/-- A capability slot's two cap words are outside the joint cut. -/
theorem nv_slotP (hVn : VcNone K Vc) (hX : ExOKA Ex K) (hl : VmLayA K) {sl : U64} (h : sl ∈ K.slots) :
    NvP K Vc vcpuOf Ex sl ∧ NvP K Vc vcpuOf Ex (core.num.U64.wrapping_add sl 8#u64) := by
  have hf := hl.slotf sl h
  have hv : (core.num.U64.wrapping_add sl 8#u64).val = sl.val + 8 := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  obtain ⟨n0, n8⟩ := nv_slot (vcpuOf := vcpuOf) hVn hl h
  exact ⟨nvP_reg hX n0 (by rw [hl.slotw sl h sl ⟨le_refl _, by omega⟩]; intro e; cases e),
    nvP_reg hX n8 (by rw [hl.slotw sl h _ ⟨by rw [hv]; omega, by rw [hv]; omega⟩]; intro e; cases e)⟩

/-- A word of a notification's 64 bytes is outside the joint cut. -/
theorem nv_ntfnWP (hVn : VcNone K Vc) (hX : ExOKA Ex K) {p : U64}
    (hreg : ∀ b, OwnMap.InW p 64 b → region K b = .ntfn p) (hfit : p.val + 64 ≤ 2 ^ 64) {o : U64}
    (ho : o.val < 64) : NvP K Vc vcpuOf Ex (core.num.U64.wrapping_add p o) := by
  have hv : (core.num.U64.wrapping_add p o).val = p.val + o.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have hr := hreg _ ⟨by rw [hv]; omega, by rw [hv]; omega⟩
  exact nvP_reg hX (nv_ntfnW hVn hreg hfit ho) (by rw [hr]; intro e; cases e)

end words

end
end Fl4ProofsA64.P2.AvoidWA
