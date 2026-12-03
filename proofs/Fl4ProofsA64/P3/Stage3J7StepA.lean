/-
P3 (aarch64, A64-P3 Stage 3, T3 G1 step 2): **J7 from the fixed-witness S1a step**.

`S1aStepFix` (`P1/S1aStepFix`) is the post of `s1aStepFix` at the decode's own `H`, `OS`, `Z.V`, `Pt`. This module turns
it into the concrete J7 slot at the post state.

* **`J7A.of_stepFixedA`**: `J7A st R Z H OS s' σ' m` from `S1aStepFix` at `s'`, the entry's `VrOK` (kept by the
  `Ub' ⊆ Ub` shrink and `ksb s' = ksb s`), the entry's aligned / VCPU-apart `Ub`, and the post-state facts the step does
  not export: `PoolNamed`, the `SchedPageA ⊆ Pt` link (the per-arm `SchedPageA.back*A`), `schedApart`; the remaining slot
  part `R` at `Pt` is a hypothesis.
* **`J7R2K`**: `J7R2A` without its first `KTab ar Kt Lv` conjunct (the one at R2's own level function), and
  **`J7R2K.of_stepFixedA`**: `J7R2K` at the post state from `S1aStepFix` and the entry's `KTab ar Kt KLv`.
  **`J7R2A.toK`**: `J7R2A` gives `J7R2K`. The dropped conjunct is not re-established by the P1 step: its `Lv` is the
  `S1aR2` level function the step returns existentially, and `KTab` constrains that function's value at the kernel
  L1 table. Nothing outside `P3/Stage3J7A` reads it; see the report for the proposed record edit
  (`J7R2A := J7R2K`).

Named premises: none beyond the hypotheses above (decode / post-state facts owed by the arms).
-/
import Fl4ProofsA64.P3.Stage3J7A
import Fl4ProofsA64.P1.S1aStepFix
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `VrOK` at a smaller user-word set. -/
theorem vrOK_ofSubA {Ω Sg Scs : Set U64} {Z : U64 → Nat} {OS Vc Ub Ub' : Set U64} {kb : U64} {Pt : Set U64}
    (h : VrOK Ω Sg Scs Z OS Vc Ub kb Pt) (hs : Ub' ⊆ Ub) : VrOK Ω Sg Scs Z OS Vc Ub' kb Pt :=
  ⟨h.al, h.om, h.sg, h.sc, h.os, h.vc, fun b hb hb' => h.ub b hb (hs hb'), h.ks⟩

/-- **J7 from the fixed-witness S1a step** (module docstring). -/
theorem J7A.of_stepFixedA {R : Set U64 → JSlotA S} {Z : XSetsA} {H : Heap} {OS Pt Kt : Set U64} {Ub0 : Set U64}
    {KLv : U64 → Nat} {ia ie : Nat} {n : U64} {s s' : S} {σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (Fx : S1aStepFix st H Z.Cs OS Z.V Ub0 Pt Kt KLv ia ie n s')
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub0 (L.ksb s) Pt) (hk : L.ksb s' = L.ksb s)
    (hal : ∀ b ∈ Ub0, Aligned b) (hvw : ∀ b, VcW Z.V b → b ∉ Ub0)
    (hPN : PoolNamed st OS s') (hsp : ∀ p, SchedPageA st Z OS s' p → p ∈ Pt)
    (hsa : ∀ b, VcW Z.V b → ∀ o : U64, o.val < 223488 → wa (L.ksb s') o ≠ b)
    (hR : R Pt Z H OS s' σ' m) :
    J7A st R Z H OS s' σ' m := by
  obtain ⟨Ub', ⟨B, Y, sub, vc, C, Kc, pc, hv, hg, df, hi, ep, po, ho⟩, fu, kt, r2, col⟩ := Fx
  rw [← hk] at vr
  exact ⟨Pt, Ub', vrOK_ofSubA vr sub, hPN, C, Kc, vc, df, hi, hsp, hsa, fu, fun b hb => hal b (sub hb),
    fun b hb h => hvw b hb (sub h), hR⟩

end

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **`J7R2A` without its first `KTab` conjunct** (module docstring). -/
def J7R2K {A : Type} (ar : machine.Arch A) (n : U64) (Pt : Set U64) : JSlotA S := fun _ H OS s _ _ =>
  ∃ (Pp Tb Hr Te Kt : Set U64) (Lv Re bits : U64 → Nat),
    S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s ∧ S1aKtUt st OS Kt s ∧
    ∃ KLv : U64 → Nat, KTab ar Kt KLv ∧ S1aHiK st OS Kt KLv s

theorem J7R2A.toK {A : Type} {ar : machine.Arch A} {n : U64} {Pt : Set U64} {Z : XSetsA} {H : Heap} {OS : Set U64}
    {s : S} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} (h : J7R2A st ar n Pt Z H OS s σ m) :
    J7R2K st ar n Pt Z H OS s σ m :=
  let ⟨Pp, Tb, Hr, Te, Kt, Lv, Re, bits, r2, ku, _, KLv, kt, col⟩ := h
  ⟨Pp, Tb, Hr, Te, Kt, Lv, Re, bits, r2, ku, KLv, kt, col⟩

variable {st}

/-- **`J7R2K` from the fixed-witness S1a step** (module docstring). -/
theorem J7R2K.of_stepFixedA {A : Type} {ar : machine.Arch A} {Z : XSetsA} {H : Heap} {OS Pt Kt Ub0 : Set U64}
    {KLv : U64 → Nat} {ia ie : Nat} {n : U64} {s' : S} {σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (Fx : S1aStepFix st H Z.Cs OS Z.V Ub0 Pt Kt KLv ia ie n s') (KT : KTab ar Kt KLv) :
    J7R2K st ar n Pt Z H OS s' σ' m := by
  obtain ⟨Ub', -, -, kt, ⟨Pp, Tb, Hr, Te, Lv, Re, bits, r2⟩, col⟩ := Fx
  exact ⟨Pp, Tb, Hr, Te, Kt, Lv, Re, bits, r2, kt, KLv, KT, col⟩

end

end

end Fl4ProofsA64.P3
