/-
P3 (line mmuAD, gen 42b63, the Architect's ruling 08:57Z item 1, option (A)): **the spec side of `CnVtx`** — what
l4v's `decode_cnode_invocation` and `invoke_cnode` do to the VT-x / thread caps (spec side only).

* **`vkey`**: the VT-x / thread view of a spec cap (a thread's or VCPU's object, an EPT table cap whole, an EPT-mapped
  page cap's mapping). Kept by `mask_cap` (**`vkey_mask`**), `update_cap_data` (**`vkey_update`**: an arch cap is
  unchanged, `archUpdateCapData`) and the free-index update (**`vkey_free`**).
* **`CopyOK nc c`**: `derive_cap` of `c` (**`rk_derive`**, l4v `arch_derive_cap`: an unmapped EPT cap is rejected, a
  page cap comes out unmapped) has no view, or `c`'s, and is neither an unmapped EPT cap nor an EPT-mapped page cap.
* **`RK m σ Q`**: every outcome of `m` from `σ` keeps the state, its results satisfying `Q` (combinators `rk_bind`,
  `rk_ret`, `rk_throw`, `rk_whenE`, `rk_unlessE`, `rk_ro` for the read-only lookups of P3/SpecFbX, `rk_getCap`,
  `rk_ensureEmpty`).
* **`CnDecOK σ inv`** / **`rk_decodeCnode`**: a decoded insert / move / rotate reads its source caps at `σ` (non-null),
  its destination empty (a rotate's when it is not the source; the pivot neither source nor destination), and its new
  caps have the views of the sources (a copy: `CopyOK`).
* **`capInsert_capOptV`**, **`capMove_capOpt`**: the caps after `cap_insert` / `cap_move` (P3/SpecGlob's
  `setCap_capOpt`, as `capSwap_capOpt`).

No named premise. New file.
-/
import Fl4Proofs.P3.SpecInvUtZS
import Fl4Proofs.P3.SpecGlob
import Fl4Proofs.P3.CnodeSpec
import Fl4Proofs.P3.CnodeCaps
import Fl4Proofs.P3.InsertSpec
open Classical

namespace Fl4Proofs.P3
open Fl4Spec Fl4Proofs.P3.Vs

noncomputable section

/-- **The VT-x / thread view of a spec cap** (module docstring). -/
def vkey : Cap → Option (Nat × ObjRef × Nat × Option (Asid × VSpaceRef))
  | .threadCap t => some (0, t, 0, none)
  | .archObjectCap (.vcpuCap v) => some (1, v, 0, none)
  | .archObjectCap (.eptCap p l md) => some (2, p, l, md)
  | .archObjectCap (.pageCap _ _ _ .vmEptMap _ md) => some (3, 0, 0, md)
  | _ => none

theorem vkey_mask (R : CapRights) (c : Cap) : vkey (maskCap R c) = vkey c := by
  unfold maskCap
  cases c with
  | archObjectCap ac =>
    cases ac with
    | pageCap d x r mt sz md => cases mt <;> rfl
    | _ => rfl
  | _ => rfl

theorem vkey_update (p : Bool) (w : Data) (c : Cap) : vkey (updateCapData p w c) = vkey c := by
  unfold updateCapData
  cases c <;> simp only [isEpCap, isNtfnCap, isCnodeCap, isArchCap, Bool.false_eq_true, ↓reduceIte,
    archUpdateCapData, Cap.theArchCap] <;> (try split_ifs) <;> rfl

theorem vkey_free (f : Nat → Nat) (c : Cap) : vkey (freeIndexUpdate f c) = vkey c := by
  cases c <;> rfl

/-- **A copy's new cap** (module docstring): neither an unmapped EPT cap nor an EPT-mapped page cap. -/
def NewOKS (c : Cap) : Prop := (∀ p l, vkey c ≠ some (2, p, l, none)) ∧ ∀ x, vkey c ≠ some (3, 0, 0, x)

/-- **`derive_cap`'s outcome** (module docstring). -/
def CopyOK (nc c : Cap) : Prop := vkey nc = none ∨ (vkey nc = vkey c ∧ NewOKS nc)

/-! ## Outcomes keeping the state -/

/-- **Every outcome keeps the state, its results satisfying `Q`** (module docstring). -/
def RK {ε α : Type} (m : NonDetE (State Unit) ε α) (σ : State Unit) (Q : α → Prop) : Prop :=
  ∀ x ∈ (m.run σ).1, x.2 = σ ∧ ∀ a, x.1 = .ok a → Q a

section RK
variable {ε α β : Type} {σ : State Unit}

theorem rk_bind {m : NonDetE (State Unit) ε α} {f : α → NonDetE (State Unit) ε β} {Q1 : α → Prop} {Q2 : β → Prop}
    (hm : RK m σ Q1) (hf : ∀ a, Q1 a → RK (f a) σ Q2) : RK (m >>= f) σ Q2 := by
  intro x hx
  obtain ⟨z, hz, ⟨a, ha, hx'⟩ | ⟨e, he, rfl⟩⟩ := SInv.fbx_mem_bindE hx
  · obtain ⟨h1, h2⟩ := hm z hz
    rw [h1] at hx'
    exact hf a (h2 a ha) x hx'
  · exact ⟨(hm z hz).1, fun a h => by cases h⟩

theorem rk_ret {Q : α → Prop} {a : α} (h : Q a) : RK (NonDetE.returnOk (ε := ε) a) σ Q := by
  intro x hx
  rw [run_returnOk] at hx
  rw [Set.mem_singleton_iff.1 hx]
  exact ⟨rfl, fun b hb => by cases hb; exact h⟩

theorem rk_pure {Q : α → Prop} {a : α} (h : Q a) : RK (pure a : NonDetE (State Unit) ε α) σ Q := rk_ret h

theorem rk_throw {Q : α → Prop} {e : ε} : RK (NonDetE.throwError (α := α) e) σ Q := by
  intro x hx
  rw [run_throwError] at hx
  rw [Set.mem_singleton_iff.1 hx]
  exact ⟨rfl, fun b hb => by cases hb⟩

theorem rk_whenE {P : Prop} [Decidable P] {e : ε} :
    RK (NonDetE.whenE P (NonDetE.throwError e)) σ (fun _ => ¬ P) := by
  unfold NonDetE.whenE
  by_cases h : P
  · rw [if_pos h]; exact rk_throw
  · rw [if_neg h]; exact rk_pure h

theorem rk_unlessE {P : Prop} [Decidable P] {m : NonDetE (State Unit) ε Unit} {Q : Prop} (hm : RK m σ fun _ => Q) :
    RK (NonDetE.unlessE P m) σ (fun _ => P ∨ Q) := by
  unfold NonDetE.unlessE
  by_cases h : P
  · rw [if_pos h]; exact rk_pure (Or.inl h)
  · rw [if_neg h]; exact fun x hx => let ⟨h1, h2⟩ := hm x hx; ⟨h1, fun a ha => Or.inr (h2 a ha)⟩

theorem rk_mono {m : NonDetE (State Unit) ε α} {Q Q' : α → Prop} (h : RK m σ Q) (hq : ∀ a, Q a → Q' a) :
    RK m σ Q' := fun x hx => let ⟨h1, h2⟩ := h x hx; ⟨h1, fun a ha => hq a (h2 a ha)⟩

theorem rk_ro {m : NonDetE (State Unit) ε α} (h : ∀ P, SInv.IKE P m) : RK m σ fun _ => True :=
  fun x hx => ⟨h (· = σ) σ rfl x hx, fun _ _ => trivial⟩

theorem rk_getCap {sl : CslotPtr} :
    RK (NonDetE.liftE (ε := ε) (getCap (Z := Unit) sl)) σ (fun c => capOpt (σ.kheap sl.1) sl.2 = some c) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := SInv.fbx_mem_liftE hx
  obtain ⟨h1, h2⟩ := SInvU.getCap_capAt hy
  exact ⟨h1, fun c hc => by cases hc; rw [← SInvUZ.capAt_capOpt]; exact h2⟩

theorem rk_ensureEmpty {sl : CslotPtr} :
    RK (ensureEmpty (Z := Unit) sl) σ (fun _ => capOpt (σ.kheap sl.1) sl.2 = some .nullCap) := by
  intro x hx
  refine ⟨SInv.fbx_ensureEmpty (P := (· = σ)) sl σ rfl x hx, fun u hu => ?_⟩
  obtain ⟨r, t⟩ := x
  dsimp only at hu
  subst hu
  rw [← SInvUZ.capAt_capOpt]
  exact SInv.fbx_ensureEmpty_null hx

end RK

theorem newOKS_of {c : Cap} {n : Nat} {p : ObjRef} {l : Nat} {md : Option (Asid × VSpaceRef)}
    (h : vkey c = some (n, p, l, md)) (h3 : n ≠ 3) (h2 : n = 2 → md ≠ none) : NewOKS c := by
  refine ⟨fun p' l' e => ?_, fun x e => ?_⟩ <;> rw [h] at e <;> simp only [Option.some.injEq, Prod.mk.injEq] at e
  · obtain ⟨rfl, -, -, rfl⟩ := e; exact h2 rfl rfl
  · exact h3 e.1

theorem rk_derive {σ : State Unit} (sl : CslotPtr) (c : Cap) :
    RK (deriveCap (Z := Unit) sl c) σ (fun nc => CopyOK nc c) := by
  unfold deriveCap
  cases c with
  | archObjectCap ac =>
    unfold archDeriveCap
    cases ac with
    | vcpuCap v => exact rk_ret (Or.inr ⟨rfl, newOKS_of rfl (by decide) (by decide)⟩)
    | eptCap p l md =>
      cases md with
      | none => exact rk_throw
      | some q => exact rk_ret (Or.inr ⟨rfl, newOKS_of rfl (by decide) (fun _ h => by cases h)⟩)
    | pageTableCap p md => cases md <;> first | exact rk_throw | exact rk_ret (Or.inl rfl)
    | pageDirectoryCap p md => cases md <;> first | exact rk_throw | exact rk_ret (Or.inl rfl)
    | pdPointerTableCap p md => cases md <;> first | exact rk_throw | exact rk_ret (Or.inl rfl)
    | pml4Cap p md => cases md <;> first | exact rk_throw | exact rk_ret (Or.inl rfl)
    | _ => exact rk_ret (Or.inl rfl)
  | untypedCap d p b f =>
    refine rk_bind (Q1 := fun _ => True) ?_ fun _ _ => rk_ret (Or.inl rfl)
    unfold ensureNoChildren
    refine rk_bind (Q1 := fun _ => True) (fun x hx => ?_) fun _ _ => rk_mono rk_whenE fun _ _ => trivial
    obtain ⟨y, hy, rfl⟩ := SInv.fbx_mem_liftE hx
    rw [gets_eq] at hy
    rw [Set.mem_singleton_iff.1 hy]
    exact ⟨rfl, fun _ _ => trivial⟩
  | threadCap t => exact rk_ret (Or.inr ⟨rfl, newOKS_of rfl (by decide) (by decide)⟩)
  | _ => exact rk_ret (Or.inl rfl)

/-! ## The decode -/

/-- **What a decoded CNode insert / move / rotate reads at `σ`** (module docstring). -/
def CnDecOK (σ : State Unit) : CnodeInvocation → Prop
  | .insertCall nc a b => ∃ sc, capOpt (σ.kheap a.1) a.2 = some sc ∧ sc ≠ .nullCap ∧
      capOpt (σ.kheap b.1) b.2 = some .nullCap ∧ CopyOK nc sc
  | .moveCall nc a b => ∃ sc, capOpt (σ.kheap a.1) a.2 = some sc ∧ sc ≠ .nullCap ∧
      capOpt (σ.kheap b.1) b.2 = some .nullCap ∧ vkey nc = vkey sc
  | .rotateCall n1 n2 a b d => ∃ s1 s2, capOpt (σ.kheap a.1) a.2 = some s1 ∧ capOpt (σ.kheap b.1) b.2 = some s2 ∧
      s1 ≠ .nullCap ∧ s2 ≠ .nullCap ∧ ¬ (b = a ∨ b = d) ∧ (a = d ∨ capOpt (σ.kheap d.1) d.2 = some .nullCap) ∧
      vkey n1 = vkey s1 ∧ vkey n2 = vkey s2
  | _ => True

set_option maxHeartbeats 4000000 in
/-- **`decode_cnode_invocation`'s outcomes** (module docstring). -/
theorem rk_decodeCnode (σ : State Unit) (label : Data) (args : List Data) (cap : Cap) (excaps : List Cap) :
    RK (decodeCnodeInvocation (Z := Unit) label args cap excaps) σ (CnDecOK σ) := by
  rw [cnodeDecode_eq]
  refine rk_bind (Q1 := fun _ => True) (rk_mono (rk_unlessE (Q := False) rk_throw) fun _ _ => trivial) fun _ _ =>
    rk_bind (Q1 := fun _ => True) (rk_mono rk_whenE fun _ _ => trivial) fun _ _ =>
    rk_bind (Q1 := fun _ => True) (rk_ret trivial) fun _ _ => rk_bind (Q1 := fun _ => True) (rk_ret trivial) fun _ _ =>
    rk_bind (Q1 := fun _ => True) (rk_ret trivial) fun _ _ =>
    rk_bind (rk_ro fun P => SInv.fbx_lookupTargetSlot (P := P) _ _ _) fun dest _ => ?_
  unfold copyTail
  split_ifs
  · unfold copyBody
    refine rk_bind (Q1 := fun _ => True) (rk_ret trivial) fun _ _ => rk_bind (Q1 := fun _ => True) (rk_ret trivial)
      fun _ _ => rk_bind (Q1 := fun _ => True) (rk_ret trivial) fun _ _ =>
      rk_bind (Q1 := fun _ => True) (rk_ret trivial) fun _ _ => rk_bind rk_ensureEmpty fun _ hd =>
      rk_bind (rk_ro fun P => SInv.fbx_lookupSourceSlot (P := P) _ _ _) fun src _ =>
      rk_bind rk_getCap fun sc hsc => rk_bind rk_whenE fun _ hsn => ?_
    unfold copyRest
    refine rk_bind (Q1 := fun _ => True) ?_ fun x _ => ?_
    · split <;> first | exact rk_throw | exact rk_ret trivial |
        exact rk_bind (Q1 := fun _ => True) (rk_ret trivial) fun _ _ => rk_ret trivial
    obtain ⟨r, cd, mv⟩ := x
    refine rk_bind (Q1 := fun x => x = maskCap r sc) (rk_ret rfl) fun msc hm => ?_
    subst hm
    cases cd <;> cases mv <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals first
      | (refine rk_bind (rk_derive _ _) fun nc hnc => rk_bind rk_whenE fun _ _ => rk_ret ⟨sc, hsc, hsn, hd, ?_⟩
         rcases hnc with h | ⟨h, h'⟩
         · exact Or.inl h
         · exact Or.inr ⟨by rw [h]; simp only [vkey_update, vkey_mask], h'⟩)
      | (refine rk_bind (rk_ret rfl) fun nc hnc => rk_bind rk_whenE fun _ _ => rk_ret ⟨sc, hsc, hsn, hd, ?_⟩
         rw [← hnc]; simp only [vkey_update, vkey_mask])
  · exact rk_ret trivial
  · exact rk_ret trivial
  · exact rk_bind rk_getCap fun _ _ => rk_bind (Q1 := fun _ => True)
      (rk_mono (rk_unlessE (Q := False) rk_throw) fun _ _ => trivial) fun _ _ => rk_ret trivial
  · refine rk_bind (Q1 := fun _ => True) (rk_ret trivial) fun _ _ => rk_bind (Q1 := fun _ => True) (rk_ret trivial)
      fun _ _ => rk_bind (Q1 := fun _ => True) (rk_ret trivial) fun _ _ =>
      rk_bind (Q1 := fun _ => True) (rk_ret trivial) fun _ _ => rk_bind (Q1 := fun _ => True) (rk_ret trivial)
      fun _ _ => rk_bind (Q1 := fun _ => True) (rk_ret trivial) fun _ _ =>
      rk_bind (Q1 := fun _ => True) (rk_ret trivial) fun _ _ => rk_bind (Q1 := fun _ => True) (rk_ret trivial)
      fun _ _ => rk_bind (rk_ro fun P => SInv.fbx_lookupSourceSlot (P := P) _ _ _) fun a _ =>
      rk_bind (rk_ro fun P => SInv.fbx_lookupSourceSlot (P := P) _ _ _) fun b _ =>
      rk_bind rk_whenE fun _ hab => rk_bind (rk_unlessE rk_ensureEmpty) fun _ hd =>
      rk_bind rk_getCap fun s1 hs1 => rk_bind rk_whenE fun _ hn1 =>
      rk_bind rk_getCap fun s2 hs2 => rk_bind rk_whenE fun _ hn2 =>
      rk_bind (rk_ret rfl) fun n1 h1 => rk_bind (rk_ret rfl) fun n2 h2 =>
      rk_bind rk_whenE fun _ _ => rk_bind rk_whenE fun _ _ => rk_ret ?_
    subst h1 h2
    exact ⟨s1, s2, hs1, hs2, hn1, hn2, hab, hd, vkey_update _ _ _, vkey_update _ _ _⟩
  · exact rk_throw

/-! ## The caps after `cap_insert` and `cap_move` -/

/-- **The caps after `cap_insert`**: the new cap at the destination, elsewhere a cap of the same view as before (the
source set full when untyped). -/
theorem capInsert_capOptV {c : Cap} {a b : CslotPtr} {σ : State Unit} {x : Unit × State Unit}
    (hx : x ∈ (capInsert (Z := Unit) c a b σ).1) :
    ∀ p cref a', capOpt (x.2.kheap p) cref = some a' →
      ((p, cref) = b ∧ a' = c) ∨ ((p, cref) ≠ b ∧ ∃ a0, capOpt (σ.kheap p) cref = some a0 ∧ vkey a' = vkey a0) := by
  obtain ⟨o1, r1⟩ := a
  obtain ⟨o2, r2⟩ := b
  unfold capInsert at hx
  obtain ⟨z1, hz1, hx⟩ := hx
  obtain ⟨e1, -⟩ := SInvU.getCap_capAt hz1
  have hc1 := (SInvU.getCap_capAt hz1).2
  rw [SInvUZ.capAt_capOpt] at hc1
  obtain ⟨z2, hz2, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hz2
  obtain ⟨z3, hz3, hx⟩ := hx
  obtain ⟨e3, -⟩ := SInvU.getCap_capAt hz3
  obtain ⟨z4, hz4, hx⟩ := hx
  have e4 : z4.2 = z3.2 := by obtain ⟨-, h⟩ := hz4; rw [h]
  obtain ⟨z5, hz5, hx⟩ := hx
  obtain ⟨z6, hz6, hx⟩ := hx
  have hk : x.2.kheap = z6.2.kheap := by
    have H : ∀ {β : Type} {m : NonDet (State Unit) β} (σ0 : State Unit) (z : β × State Unit),
        FK (fun σ : State Unit => σ.kheap) m → z ∈ (m σ0).1 → z.2.kheap = σ0.kheap :=
      fun σ0 z h hz => h σ0 z hz
    exact H z6.2 x (by unfold updateCdt setOriginal; kh_auto) hx
  have hs : z4.2 = σ := by rw [e4, e3]; exact e1
  intro p cref a' ha
  rw [hk] at ha
  rcases setCap_capOpt hz6 _ _ _ ha with ⟨e1', e2', rfl⟩ | ⟨hne2, h2⟩
  · exact Or.inl ⟨by rw [e1', e2'], rfl⟩
  refine Or.inr ⟨fun e => ?_, ?_⟩
  · simp only [Prod.mk.injEq] at e; rcases hne2 with h | h <;> exact h (by first | exact e.1 | exact e.2)
  by_cases hu : isUntypedCap z1.1 = true ∧ isUntypedCap c = true ∧ objRefOf z1.1 = objRefOf c ∧
      capBitsUntyped z1.1 = capBitsUntyped c
  · rw [setUntyped_full hu] at hz5
    rcases setCap_capOpt hz5 _ _ _ h2 with ⟨rfl, rfl, rfl⟩ | ⟨-, h1⟩
    · exact ⟨z1.1, hc1, vkey_free _ _⟩
    · rw [hs] at h1; exact ⟨a', h1, rfl⟩
  · rw [setUntyped_skip hu] at hz5
    rw [congrArg Prod.snd (Set.mem_singleton_iff.1 hz5), hs] at h2
    exact ⟨a', h2, rfl⟩

/-- **The caps after `cap_move`**: the new cap at the destination, null at the source, the old ones elsewhere. -/
theorem capMove_capOpt {c : Cap} {a b : CslotPtr} {σ : State Unit} {x : Unit × State Unit}
    (hx : x ∈ (capMove (Z := Unit) c a b σ).1) :
    ∀ p cref a', capOpt (x.2.kheap p) cref = some a' →
      ((p, cref) = a ∧ a' = .nullCap) ∨ ((p, cref) = b ∧ a' = c) ∨
        ((p, cref) ≠ a ∧ (p, cref) ≠ b ∧ capOpt (σ.kheap p) cref = some a') := by
  obtain ⟨o1, r1⟩ := a
  obtain ⟨o2, r2⟩ := b
  unfold capMove at hx
  obtain ⟨y1, hy1, hx⟩ := hx
  obtain ⟨y2, hy2, hx⟩ := hx
  have H : ∀ {β : Type} {m : NonDet (State Unit) β} (σ0 : State Unit) (z : β × State Unit),
      FK (fun σ : State Unit => σ.kheap) m → z ∈ (m σ0).1 → z.2.kheap = σ0.kheap :=
    fun σ0 z h hz => h σ0 z hz
  have hk : x.2.kheap = y2.2.kheap := H y2.2 x (by unfold setCdt setOriginal; kh_auto) hx
  intro p cref a' ha
  rw [hk] at ha
  rcases setCap_capOpt hy2 _ _ _ ha with ⟨e1, e2, rfl⟩ | ⟨hne2, h2⟩
  · exact Or.inl ⟨by rw [e1, e2], rfl⟩
  rcases setCap_capOpt hy1 _ _ _ h2 with ⟨e1, e2, rfl⟩ | ⟨hne1, h1⟩
  · exact Or.inr (Or.inl ⟨by rw [e1, e2], rfl⟩)
  refine Or.inr (Or.inr ⟨fun e => ?_, fun e => ?_, h1⟩)
  · simp only [Prod.mk.injEq] at e; rcases hne2 with h | h <;> exact h (by first | exact e.1 | exact e.2)
  · simp only [Prod.mk.injEq] at e; rcases hne1 with h | h <;> exact h (by first | exact e.1 | exact e.2)

end

end Fl4Proofs.P3
