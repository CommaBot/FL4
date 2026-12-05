/-
P3 (AArch64, delete hooks W2): **the VSpace-root finaliser hooks** `finHookPml4A`, `finHookHighA`, `finHookEptA`
(`FinHookKA .pml4 / .highVSpace / .ept`) at the loop record `DelJWQA s0 (DelXA6 … (J5A st) (J7LA st (J7R2A st ar ipa)))`.

A non-final or unassigned root changes nothing on either side. A final assigned root's `delete_asid` (the pool entry
`ptr ||| tag`, tag `ROOT_S1` / `ROOT_S2` / `ROOT_HIGH`) is `P3/DelRootA`'s `delete_asid_recA`; the pool entry that names
the root is told from the others' by `EntKindA` and the apartness of the Stage-1 / Stage-2 / window objects
(`ExtVsRelA.pgd` / `ypg`).

* `untagA_eq`, `rootOrA`, `rootSplitA`: the entry `ptr ||| tag` and which entries name `ptr`;
* **`finRoot_runA`**: `delete_asid` of `ptr ||| tag` at the loop record, with `Std6KeepA`.

Named premises as `P3/FinHookPtA`'s plus [P] `DelArchA` (E7): `BufOffTabA` [J] (through `DelBufOffA`), `ArchKeepsA`,
`ArchPlat`, `P0.ArchTotal`. Decode-site hypotheses (state-independent): `OffAsE`, the VSpace words' alignment. New module.
-/
import Fl4ProofsA64.P3.DelRootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

theorem untagA_eq (w : U64) : untagA w = w &&& ~~~3#u64 := by
  apply UScalar.eq_of_val_eq
  unfold untagA
  show (w.bv &&& 18446744073709551612#64).toNat = (w.bv &&& ~~~3#64).toNat
  have e : (18446744073709551612#64 : BitVec 64) = ~~~3#64 := by decide
  rw [e]

theorem tagA_eq (w : U64) : tagA w = (w &&& 3#u64).val := by
  unfold tagA
  rw [UScalar.val_and, show (3#u64 : U64).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem rebuildA (w : U64) : w = untagA w ||| (w &&& 3#u64) := by
  rw [untagA_eq]
  apply UScalar.eq_of_val_eq
  change w.bv.toNat = ((w.bv &&& ~~~3#64) ||| (w.bv &&& 3#64)).toNat
  congr 1
  rw [← BitVec.and_or_distrib_left, BitVec.not_or_self, BitVec.and_allOnes]

/-- The pool entry of a root: `ptr ||| tag` untags to `ptr` and tags to `tag`. -/
theorem rootOrA {ptr g : U64} (al : ptr &&& 3#u64 = 0#u64) (hg : g = 0#u64 ∨ g = 1#u64 ∨ g = 2#u64) :
    untagA (ptr ||| g) = ptr ∧ (ptr ||| g) &&& 3#u64 = g := by
  have low : ptr &&& ~~~3#u64 = ptr := maskedRoot al
  have l1 := congrArg UScalar.bv low
  have a1 := congrArg UScalar.bv al
  change ptr.bv &&& ~~~3#64 = ptr.bv at l1
  change ptr.bv &&& 3#64 = 0#64 at a1
  have tags : g.bv &&& ~~~3#64 = 0#64 ∧ g.bv &&& 3#64 = g.bv := by
    rcases hg with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  refine ⟨?_, ?_⟩ <;> apply UScalar.eq_of_val_eq
  · rw [untagA_eq]
    change ((ptr.bv ||| g.bv) &&& ~~~3#64).toNat = ptr.bv.toNat
    rw [BitVec.and_or_distrib_right, l1, tags.1, BitVec.or_zero]
  · change ((ptr.bv ||| g.bv) &&& 3#64).toNat = g.bv.toNat
    rw [BitVec.and_or_distrib_right, a1, tags.2, BitVec.zero_or]

section
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem : U64 → U64} {ksb : U64}
  {σ : Fl4SpecA64.State Unit}

/-- **Which pool entries name a root object**: only `ptr ||| tag` (module docstring). -/
theorem rootSplitA (VR : VsRelA Pp Tb Lv X Y mem ksb σ) (ER : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) {ptr g : U64}
    (al : ptr &&& 3#u64 = 0#u64) (hg : g = 0#u64 ∨ g = 1#u64 ∨ g = 2#u64)
    (hk : (g = 0#u64 ∧ ptr ∈ Tb) ∨ (g = 1#u64 ∧ ptr ∈ X) ∨ (g = 2#u64 ∧ ptr ∈ Y)) :
    ∀ p ∈ Pp, ActivePoolA mem ksb p → ∀ lo : U64, lo.val < 512 → ∀ w, mem (peAF p lo) = w → w ≠ 0#u64 →
      untagA w = ptr → w = ptr ||| g := by
  have aTX : ptr ∈ Tb → ptr ∈ X → False := fun h1 h2 =>
    (ER.pgd ptr (Or.inr ⟨ptr, h2, Or.inl rfl⟩)).1 (Or.inr (Or.inl h1))
  have aTY : ptr ∈ Tb → ptr ∈ Y → False := fun h1 h2 => ER.ypg ptr h2 (Or.inr (Or.inl h1))
  have aXY : ptr ∈ X → ptr ∈ Y → False := fun h1 h2 =>
    (ER.pgd ptr (Or.inr ⟨ptr, h1, Or.inl rfl⟩)).2 h2
  intro p hp hact lo hlo w hw hw0 hu
  have hK := VR.kind p hp hact lo hlo
  rw [hw] at hK
  have fin (t : U64) (ht : tagA w = t.val) (hgt : g = t) : w = ptr ||| g := by
    have e3 : w &&& 3#u64 = g := by
      rw [hgt]; apply UScalar.eq_of_val_eq; rw [← tagA_eq]; exact ht
    conv_lhs => rw [rebuildA w]
    rw [hu, e3]
  rcases hK with rfl | ⟨h0, hT, -⟩ | ⟨h1, hX⟩ | ⟨h2, hY⟩
  · exact absurd rfl hw0
  · rw [hu] at hT
    rcases hk with ⟨hg0, hp'⟩ | ⟨hg1, hp'⟩ | ⟨hg2, hp'⟩
    · exact fin 0#u64 h0 hg0
    · exact (aTX hT hp').elim
    · exact (aTY hT hp').elim
  · rw [hu] at hX
    rcases hk with ⟨hg0, hp'⟩ | ⟨hg1, hp'⟩ | ⟨hg2, hp'⟩
    · exact (aTX hp' hX).elim
    · exact fin 1#u64 h1 hg1
    · exact (aXY hX hp').elim
  · rw [hu] at hY
    rcases hk with ⟨hg0, hp'⟩ | ⟨hg1, hp'⟩ | ⟨hg2, hp'⟩
    · exact (aTY hp' hY).elim
    · exact (aXY hp' hY).elim
    · exact fin 2#u64 h2 hg2

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {κ : U64 → U64} {n : Nat} {Ac : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {stack : U64 → List U64}

/-- **`delete_asid` of a root's pool entry at the loop record** (module docstring). -/
theorem finRoot_runA {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (K : ArchKeepsA ar AR)
    {Clock : A → Fl4SpecA64.MachineState → Prop} (Da : DelArchA st ar AR Clock) {s : S} {a : A} {σ : State Unit} {m : McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa)) s a σ m)
    (D : DStateA st Z.th OS s σ Z.G) (hPA : ParentAdjA st Z.G.chains Z.G.par s) (hZT : ZombieTcbNoVcpuA st OS s)
    {asid ptr g : U64} (h16 : asid.val < 2 ^ 16) (al : ptr &&& 3#u64 = 0#u64)
    (hg : g = 0#u64 ∨ g = 1#u64 ∨ g = 2#u64)
    (hk : (g = 0#u64 ∧ ptr ∈ Z.S1) ∨ (g = 1#u64 ∧ ptr ∈ Z.X) ∨ (g = 2#u64 ∧ ptr ∈ Z.Y))
    (hbf : ∀ p ∈ Z.Pp, ∀ i : U64, i.val < 512 → ¬ BufW Bf (peAF p i))
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s)) :
    vspace.delete_asid st ar s a asid (ptr ||| g) ⦃ r => ∃ σ' hw,
      ((), σ') ∈ (deleteAsid (Z := Unit) (asidOfA asid) (specPtr ptr) σ).1 ∧
      DStateA st Z.th OS r.1 σ' Z.G ∧ (∀ y ∈ OS, capA st r.1 y = capA st s y) ∧
      JStage3TA st AR { Z with hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7LA st (J7R2A st ar hPl.ipa)) r.1 r.2 σ' m ∧
      ParentAdjA st Z.G.chains Z.G.par r.1 ∧ ZombieTcbNoVcpuA st OS r.1 ∧
      L.ksb r.1 = L.ksb s ∧ L.cpu r.1 = L.cpu s ∧
      (∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
        (∀ q, SchedPageA st Z OS s q → q ∈ Pt) → VsZ st (L.ksb s) Pt s r.1) ∧
      (∀ Rj' : Set U64 → JSlotA S, (∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      (∀ q, SchedPageA st Z OS s q → q ∈ Pt) → J7R2A st ar hPl.ipa Pt Z H OS s σ m → Rj' Pt { Z with hw := hw } H OS r.1 σ' m) →
      J7LA st Rj' { Z with hw := hw } H OS r.1 σ' m) ∧ Std6KeepA st Z H OS Bf s σ r.1 σ' ⦄ := by
  have hlov : (asid &&& 511#u64).val = asid.val % 512 := by
    rw [and_maskA asid 9 _ rfl]; rfl
  have hlo : (asid &&& 511#u64).val < 512 := by omega
  obtain ⟨hu, -⟩ := rootOrA al hg
  exact delete_asid_recA hA hPl K Da J D hPA hZT h16 hu
    (fun p hp hact w hw hw0 hu' => rootSplitA J.j.1.vs J.j.1.ext al hg hk p hp hact _ hlo w hw hw0 hu')
    hbf (fun p hp i hi => hT p i hi (Or.inr (Or.inl hp)))

end

end

end Fl4ProofsA64.P3
