/-
P3 (AArch64, delete hooks W2, Architect ruling E2′ / Option P): **`delete_asid_pool` at the loop record**, and the
window invariant's relaxed J7 slot.

* `J7R2tA`: the R2 part of J7 relaxed to `True` (the window invariant `Wx`'s only difference from `W`);
* `J7R2xA`: R2 over the slots other than a given slot `x` (A64 P1's `S1aDelPn`), carried by `Rd(x)`;
* `JStage3A.mapJ7A`: change the R2 part of the record's J7 slot;
* `VsSpecA.of_dropVmA`, `ClrViewA.of_kheapA`: the spec's `delete_asid_pool` outcome (an ASID-table entry removed, up
  to `VmA`) is a VSpace-word step;
* **`delete_asid_pool_recA`**: `vspace.delete_asid_pool` at `JStage3A` with the relaxed J7 slot, `DStateA`,
  `ParentAdjA`, `ZombieTcbNoVcpuA`, and J7 for any R2 slot the caller can reach (A64 P1's `S1aR2.poolClearedA`).

Named premises as `P3/FinHookRootA`'s. New module.
-/
import Fl4ProofsA64.P3.DelTabKeepA
import Fl4ProofsA64.P3.DelRootA
import Fl4ProofsA64.P3.DelPoolR2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **The relaxed R2 part of J7** (module docstring). -/
def J7R2tA : Set U64 → JSlotA S := fun _ _ _ _ _ _ _ => True

variable (st) in
/-- **R2 over the slots other than `x`** (A64 P1's `S1aDelPn`), with the key/untyped separation over all slots. -/
def J7R2xA (n x : U64) (Pt : Set U64) : JSlotA S := fun _ H OS s _ _ =>
  ∃ (Pp Tb Te Kt : Set U64) (Lv Re bits : U64 → Nat),
    S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits n s x ∧ S1aKtUt st OS Kt s

theorem J7A.mapR {Z : XSetsA} {H : Heap} {OS : Set U64} {R R' : Set U64 → JSlotA S} {s : S}
    {σ : State Unit} {m : McState} (h : J7A st R Z H OS s σ m)
    (hR : ∀ Pt, R Pt Z H OS s σ m → R' Pt Z H OS s σ m) : J7A st R' Z H OS s σ m := by
  obtain ⟨Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks, r⟩ := h
  exact ⟨Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks, hR Pt r⟩

theorem JStage3A.mapJ7A {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {R R' : Set U64 → JSlotA S} {s : S} {a : A} {σ : State Unit}
    {m : McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
    (hR : ∀ Pt, R Pt Z H OS s σ m → R' Pt Z H OS s σ m) :
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R') s a σ m :=
  { J with j7 := J.j7.mapR hR }

/-- The spec step of `delete_asid_pool`'s hit (an ASID-table entry removed, up to `VmA`) is a VSpace-word step. -/
theorem VsSpecA.of_dropVmA {σ σ' : State Unit} {hi : BitVec asidHighBits} (hvm : VmA (dropPoolA σ hi) σ') :
    VsSpecA σ σ' := by
  obtain ⟨mr, am, vt, nv, rfl⟩ := hvm
  refine ⟨rfl, fun _ => Or.inl rfl, fun i p h => ?_⟩
  by_cases e : i = hi
  · subst e
    simp [dropPoolA] at h
  · simpa [dropPoolA, Function.update_of_ne e] using h

theorem ClrViewA.of_kheapA {σ σ' : State Unit} (h : σ'.kheap = σ.kheap) : ClrViewA σ σ' :=
  ⟨fun {p t} e => ⟨t, by rw [h]; exact e, rfl, fun _ => Or.inl rfl⟩,
   fun {p es} e => ⟨es, by rw [h]; exact e, fun _ => Or.inl rfl⟩,
   fun {p l} e => ⟨l, by rw [h]; exact e, fun _ => Or.inl rfl⟩⟩

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {κ : U64 → U64} {n : Nat} {Ac : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64}

/-- **`vspace.delete_asid_pool` at the loop record** (module docstring). -/
theorem delete_asid_pool_recA {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (K : ArchKeepsA ar AR) (Da : DelArchA st ar AR) {s : S} {a : A} {σ : State Unit} {m : McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st hPl.ipa)) s a σ m)
    (D : DStateA st Z.th OS s σ Z.G) (hPA : ParentAdjA st Z.G.chains Z.G.par s) (hZT : ZombieTcbNoVcpuA st OS s)
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s) (peAF y j))
    (halv : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b)
    {base pool : U64} (h16 : base.val < 2 ^ 16) (hb0 : base.val % 512 = 0) (hpool0 : pool ≠ 0#u64) :
    vspace.delete_asid_pool st ar s a base pool ⦃ r => ∃ σ' hw,
      ((), σ') ∈ (deleteAsidPool (Z := Unit) (asidOfA base) (specPtr pool) σ).1 ∧
      DStateA st Z.th OS r.1 σ' Z.G ∧ (∀ y ∈ OS, capA st r.1 y = capA st s y) ∧
      JStage3A st AR { Z with hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st J7R2tA) r.1 r.2 σ' m ∧
      ParentAdjA st Z.G.chains Z.G.par r.1 ∧ ZombieTcbNoVcpuA st OS r.1 ∧
      L.ksb r.1 = L.ksb s ∧ L.cpu r.1 = L.cpu s ∧
      (∀ Rj' : Set U64 → JSlotA S, (∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
        (∀ q, SchedPageA st Z OS s q → q ∈ Pt) → J7R2A st hPl.ipa Pt Z H OS s σ m →
        Rj' Pt { Z with hw := hw } H OS r.1 σ' m) → J7A st Rj' { Z with hw := hw } H OS r.1 σ' m) ∧
      (r.1 = s ∨ ∃ i : U64, i.val < 128 ∧ base.val = i.val * 512 ∧
        r.1 = L.wr s (atAF (L.ksb s) i) 0#u64) ⦄ := by
  obtain ⟨x, hcur⟩ := J.sinv.curTcb
  have Jt : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st J7R2tA) s a σ m :=
    J.mapJ7A fun _ _ => trivial
  refine WP.spec_mono (delete_asid_pool_jA hA K Da J.toJEntA D.sub hT hYAs h16 hb0 hpool0 hcur) ?_
  rintro ⟨s1, a1⟩ ⟨σ', hw', hmem, jx, hform⟩
  dsimp only at jx hform ⊢
  rcases hform with ⟨e, eσ⟩ | ⟨i, hi, hbi, hP, e, hvm⟩
  · subst e
    subst eσ
    refine ⟨_, hw', hmem, D, fun _ _ => rfl, Jt.of_hwA jx.1.ar (fun _ h => h), hPA, hZT, rfl, rfl, ?_, Or.inl rfl⟩
    exact fun Rj' R'' => J7A.ofTabZA J.j7 rfl (fun j => Or.inl rfl) (fun j => Or.inl rfl)
      (fun y hy => ⟨rfl, rfl, rfl, rfl⟩) (fun y hy q mp ad h => rfl) R''
  · subst e
    obtain ⟨D', J', hPA', hZT', osk, J7f⟩ := delTab_zeroKeepHwA Jt J.j7 D hPA hZT hi halv hYAs jx
      (VsSpecA.of_dropVmA hvm) (ClrViewA.of_kheapA hvm.kheap) (fun _ _ _ _ _ => trivial)
    exact ⟨σ', hw', hmem, D', fun y hy => osk.capA hy, J', hPA', hZT', L.ksb_wr _ _ _, L.cpu_wr _ _ _,
      J7f, Or.inr ⟨i, hi, hbi, rfl⟩⟩

end

end

end Fl4ProofsA64.P3
