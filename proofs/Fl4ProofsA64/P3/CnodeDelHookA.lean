/-
P3 (AArch64, A64-P3 CNode wave 1): **the object-finaliser hook of the deletion** (x86 `P3/DelW`'s
`FinObjHypWRcZG` / `DelHypsWRZG`, over a spec finaliser `Fn`).

* **`FinObjKindA`**: the caps whose finalisation is another line's; the rest (null, untyped, IRQ / SC / domain / ASID
  control, CNode, `Zombie`) only the CSpace sees, and **`finalise_cap_trivA`** proves them (a final CNode cap becomes
  the zombie over it, a `Zombie` stays, the others leave nothing).
* **`FinHookA Fn W Wx Rd Rz`**: FL4's `finalise_cap … f false` of an object cap `c` refines `Fn ac`, `ac` the slot's
  spec cap (`CapEqA c ac`: equal to `absCapA c` but at a mapped Stage-2 table cap; Architect ruling 2026-12-02 22:35Z). Architect ruling of
  2026-12-02 18:58Z (frames): `f` is FL4's flag, equal to `decide (isFinalCap' …)` for the caps that `NeedsFinCA`
  (every kind here but a frame), and the spec outcome is at `decide …`; S3's frame producer accepts either `f`.
  `exposed = false` (cdt.rs `finaliseSlot`).
* The preemption point (**`PPHypDA`**, producer MCS-18), the cleanup (**`PostDelHypA`**, producer the IRQ line),
  the loop's own slot steps as the invariant `W` sees them (**`RdTrivHypA`**, **`ZombieHypA`**, **`SwapHypA`**,
  **`EmptyHypA`**), and the bundle **`DelHypsA`**.

Named premises: those of `DStateA` (`P3/CnodeFinalA`'s [J] facts). The hypotheses here are the Stage-3 hook's.
-/
import Fl4ProofsA64.P3.CnodeDelInvA
import Fl4ProofsA64.P3.DelSpecA
import Fl4ProofsA64.P3.SwapA
import Fl4ProofsA64.P3.FinDefsA
import Fl4ProofsA64.P3.DelStepMdbA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

/-! ## Kinds, remainders, cleanups -/

/-! `FinObjKindA` (the caps whose finalisation is an object's; x86 `FinObjKind`) is S3's, in `P3/FinDefsA`. -/

/-- The remainder of `finalise_cap` with the flag `f`: a final CNode or thread cap leaves the zombie over it, a
`Zombie` stays, nothing else is left (x86 `finRem`). -/
def finRemA (c : capability.Cap) (f : Bool) : capability.Cap :=
  match c with
  | .CNode p r _ _ => if f then .Zombie p r ⟨BitVec.ofNat 64 (2 ^ r.val)⟩ else .Null
  | .Thread t => if f then .Zombie t capability.ZOMBIE_TCB 7#u64 else .Null
  | .Zombie p t n => .Zombie p t n
  | _ => .Null

/-- Cleanup caps: none, or an IRQ handler (x86 `CleanCap`; A64 has no I/O port). -/
def CleanCapA : capability.Cap → Prop
  | .Null | .IrqHandler _ => True
  | _ => False

/-- A removable remainder at `x` (FL4's `cap_removable`; x86 `RmOK`). -/
def RmOKA (rem : capability.Cap) (x : U64) : Prop :=
  rem = .Null ∨ ∃ p zt n, rem = .Zombie p zt n ∧ (n.val = 0 ∨ (n.val = 1 ∧ p = x))

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- The invariant of the loop. -/
abbrev DelWA (S A : Type) := S → A → Fl4SpecA64.State Unit → MdbGhostA → Prop

/-- The invariant after a finalisation with remainder `rem` at `x`: `W` while the loop goes on, the window invariant
`Wx` when the remainder is removable (x86 `WF`). -/
abbrev WFA (W Wx : DelWA S A) (rem : capability.Cap) (x : U64) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (G : MdbGhostA) : Prop :=
  (¬ RmOKA rem x → W s a σ G) ∧ (RmOKA rem x → Wx s a σ G)

/-- A write of slot words only (TCB words and `OS` slot words). -/
abbrev SlotFrameA (T OS : Set U64) (s s' : S) : Prop := WritesIn st s s' (W7.CapW T {b | InOS OS b} ∅)

variable (st) in
/-- **The object finaliser** (module docstring; x86 `FinObjHypWRcZG`). -/
def FinHookA (ar : machine.Arch A) (th : TypedHeapA) (OS : Set U64) (Fn : FinFnA) (W Wx : DelWA S A)
    (Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop) : Prop :=
  ∀ (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (G : MdbGhostA) (sl : CslotPtr) (c : capability.Cap)
    (ac : Fl4SpecA64.Cap) (f : Bool),
    DStateA st th OS s σ G → W s a σ G → AbsSlotA th sl → capA st s (cslotAddrA sl) = c → FinObjKindA c →
    getCap (Z := Unit) sl σ = ({(ac, σ)}, False) → CapEqA c ac →
    (NeedsFinCA c → (f = true ↔ isFinalCap' ac σ)) →
    objects.finalise_cap st ar s a c f false ⦃ r =>
      r.1.1 = finRemA c f ∧ CleanCapA r.1.2 ∧ CapWfA r.1.2 ∧
      ∃ σ' G', (∃ d : Bool, (d = true ↔ isFinalCap' ac σ) ∧
          ((absCapA r.1.1, absCapA r.1.2), σ') ∈ (Fn ac d σ).1) ∧
        DStateA st th OS r.2.1 σ' G' ∧ capA st r.2.1 (cslotAddrA sl) = c ∧
        (∀ y ∈ OS, y ≠ cslotAddrA sl → capA st r.2.1 y = capA st s y ∨
          (capA st r.2.1 y = .Null ∧ ¬ IsZombieA (capA st s y))) ∧
        WFA W Wx r.1.1 (cslotAddrA sl) r.2.1 r.2.2 σ' G' ∧
        (RmOKA r.1.1 (cslotAddrA sl) → Rd r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ∧
        (∀ p zt n, r.1.1 = .Zombie p zt n → Rz r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ⦄

/-- **`Fn` is FL4's spec finaliser on the caps the loop finalises itself** (x86 `FinAgree`). -/
def FinAgreeA (Fn : FinFnA) : Prop :=
  ∀ c : capability.Cap, ¬ FinObjKindA c → CapWfA c → Fn (absCapA c) = fl4FinaliseCap (Z := Unit) (absCapA c)

theorem finAgreeA_fl4 : FinAgreeA fl4FinaliseCap := fun _ _ _ => rfl

variable (st) in
/-- **The preemption point** (producer MCS-18; x86 `PPHypDW`): every cap kept, a spec outcome of the same kind, `W`
after `Ok`, `Wp` after a preemption. -/
def PPHypDA (ar : machine.Arch A) (th : TypedHeapA) (OS : Set U64) (W Wp : DelWA S A) : Prop :=
  ∀ (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (G : MdbGhostA), DStateA st th OS s σ G → W s a σ G →
    sched.preemption_point st ar s a ⦃ r =>
      (∀ y ∈ OS, capA st r.2.1 y = capA st s y) ∧ ∃ σ',
        DStateA st th OS r.2.1 σ' G ∧
        ((r.1 = .Ok () ∧ (.ok (), σ') ∈ ((preemptionPoint (Z := Unit)).run σ).1 ∧ W r.2.1 r.2.2 σ' G) ∨
          (r.1 = .Err .Preempted ∧ (.error (), σ') ∈ ((preemptionPoint (Z := Unit)).run σ).1 ∧
            Wp r.2.1 r.2.2 σ' G)) ⦄

variable (st) in
/-- **The cleanup of a deleted cap** (producer the IRQ line; x86 `PostDelHypW`). No slot still holds the cleanup's IRQ
handler (the deleted cap was the final one, seL4 `isFinalCap`; Architect, 2026-12-04): the cleanup makes the IRQ
inactive, and `HandlersActiveA` asks every handler cap's IRQ active. -/
def PostDelHypA (ar : machine.Arch A) (th : TypedHeapA) (OS : Set U64) (W : DelWA S A) : Prop :=
  ∀ (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (G : MdbGhostA) (cl : capability.Cap),
    DStateA st th OS s σ G → W s a σ G → CleanCapA cl → cl ≠ .Null → CapWfA cl →
    (∀ i, cl = .IrqHandler i → ∀ y ∈ OS, capA st s y ≠ .IrqHandler i) →
    objects.post_cap_deletion st ar s a cl ⦃ r =>
      (∀ y ∈ OS, capA st r.1 y = capA st s y) ∧ ∃ σ',
        ((), σ') ∈ (postCapDeletion (Z := Unit) (absCapA cl) σ).1 ∧ DStateA st th OS r.1 σ' G ∧ W r.1 r.2 σ' G ⦄

variable (st) in
/-- **`Rd` at the slot of a removable cap the loop finalises itself** (x86 `RdTrivHyp`). -/
def RdTrivHypA (th : TypedHeapA) (OS : Set U64) (W : DelWA S A)
    (Rd : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop) : Prop :=
  ∀ (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (G : MdbGhostA) (sl : CslotPtr) (c : capability.Cap),
    DStateA st th OS s σ G → W s a σ G → AbsSlotA th sl → capA st s (cslotAddrA sl) = c → c ≠ .Null →
    ¬ FinObjKindA c →
    (∀ p r gs g, c = .CNode p r gs g → isFinalCap' (absCapA c) σ → r.val = 0 ∧ p = cslotAddrA sl) →
    (∀ p zt n, c = .Zombie p zt n → n.val = 0 ∨ (n.val = 1 ∧ p = cslotAddrA sl)) →
    Rd s a σ G (cslotAddrA sl)

variable (st) in
/-- **A zombie written over the slot keeps `W`** (x86 `ZombieHypWZ`): the same zombie, the same counted down with the
deleted end slot null, or a thread / CNode cap replaced by a zombie covering its object. -/
def ZombieHypA (T : Set U64) (th : TypedHeapA) (OS : Set U64) (W : DelWA S A)
    (Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop) : Prop :=
  ∀ (s s' : S) (a : A) (σ σ' : Fl4SpecA64.State Unit) (G : MdbGhostA) (sl : CslotPtr) (p zt n : U64),
    W s a σ G → (∀ q, capA st s (cslotAddrA sl) = .Thread q → Rz s a σ G (cslotAddrA sl)) →
    (∀ p' zt' n', capA st s (cslotAddrA sl) = .Zombie p' zt' n' → p' = p ∧ zt' = zt ∧
      (n'.val = n.val ∨ (n'.val = n.val + 1 ∧
        capA st s (cslotAddrA (specPtr p, natToCref (zombieCteBits (zombieBitsA zt)) n.val)) = .Null))) →
    (¬ IsZombieA (capA st s (cslotAddrA sl)) →
      (∃ q, capA st s (cslotAddrA sl) = .Thread q) ∨ ∃ q r gs g, capA st s (cslotAddrA sl) = .CNode q r gs g) →
    DStateA st th OS s σ G → DStateA st th OS s' σ' G → SlotFrameA (st := st) T OS s s' → SpecSlotA σ σ' →
    setCap (Z := Unit) (absCapA (.Zombie p zt n)) sl σ = ({((), σ')}, False) → AbsSlotA th sl →
    capA st s (cslotAddrA sl) ≠ .Null → capA st s' (cslotAddrA sl) = .Zombie p zt n →
    (∀ y ∈ OS, y ≠ cslotAddrA sl → capA st s' y = capA st s y) →
    ZombMdbA st G.chains (cslotAddrA sl) s s' →
    W s' a σ' G

variable (st) in
/-- **A zombie swapped into its first slot keeps `W`** (x86 `SwapHypWZ`; the leaf `cap_swap_for_delete_jA`). -/
def SwapHypA (T : Set U64) (th : TypedHeapA) (OS : Set U64) (W : DelWA S A) : Prop :=
  ∀ (s s' : S) (a : A) (σ σ' : Fl4SpecA64.State Unit) (G : MdbGhostA) (sl : CslotPtr) (p zt n : U64),
    W s a σ G → 1 ≤ n.val → DStateA st th OS s σ G →
    DStateA st th OS s' σ' (swGA G p (cslotAddrA sl)) → SlotFrameA (st := st) T OS s s' → SpecSlotA σ σ' →
    ((), σ') ∈ (capSwapForDelete (Z := Unit) (homeSlA p zt) sl σ).1 → AbsSlotA th sl →
    capA st s (cslotAddrA sl) = .Zombie p zt n → p ≠ cslotAddrA sl →
    (∀ y ∈ OS, capA st s' y = if y = cslotAddrA sl then capA st s p
      else if y = p then capA st s (cslotAddrA sl) else capA st s y) →
    SwapMdbA st G.chains p (cslotAddrA sl) s s' →
    W s' a σ' (swGA G p (cslotAddrA sl))

variable (st) in
/-- **A ready non-null slot emptied keeps `W`** (x86 `EmptyHypWR`; `empty_slot` with a `Null` cleanup, the leaf
`empty_slot_jA`). -/
def EmptyHypA (T : Set U64) (th : TypedHeapA) (OS : Set U64) (W Wx : DelWA S A)
    (Rd : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop) : Prop :=
  ∀ (s s' : S) (a : A) (σ σ' : Fl4SpecA64.State Unit) (G : MdbGhostA) (sl : CslotPtr),
    Wx s a σ G → Rd s a σ G (cslotAddrA sl) → DStateA st th OS s σ G →
    DStateA st th OS s' σ' (remGA G (cslotAddrA sl)) → SlotFrameA (st := st) T OS s s' → SpecSlotA σ σ' →
    ((), σ') ∈ (emptySlot (Z := Unit) sl .nullCap σ).1 → AbsSlotA th sl →
    capA st s (cslotAddrA sl) ≠ .Null → capA st s' (cslotAddrA sl) = .Null →
    (∀ y ∈ OS, y ≠ cslotAddrA sl → capA st s' y = capA st s y) →
    EmpMdbA st G.chains (cslotAddrA sl) s s' →
    W s' a σ' (remGA G (cslotAddrA sl))

variable (st) in
/-- **The deletion's hypotheses over a spec finaliser `Fn`** (x86 `DelHypsWRZG`). -/
structure DelHypsA (ar : machine.Arch A) (T : Set U64) (th : TypedHeapA) (OS : Set U64) (Fn : FinFnA)
    (W Wx Wp : DelWA S A) (Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop) : Prop where
  agree : FinAgreeA Fn
  fin : FinHookA st ar th OS Fn W Wx Rd Rz
  triv : RdTrivHypA st th OS W Rd
  pp : PPHypDA st ar th OS W Wp
  post : PostDelHypA st ar th OS W
  zomb : ZombieHypA st T th OS W Rz
  swap : SwapHypA st T th OS W
  empty : EmptyHypA st T th OS W Wx Rd
  /-- The loop's invariant gives the window's. -/
  wx : ∀ s a σ G, W s a σ G → Wx s a σ G

/-! ## The caps the loop finalises itself -/

theorem shl_radixA {r : U64} (hr : r.val < 64) :
    (1#u64 <<< (r &&& 63#u64)) = ok (⟨BitVec.ofNat 64 (2 ^ r.val)⟩ : U64) := by
  have h63 : (r &&& 63#u64).val = r.val := by
    have : (r &&& 63#u64).val = r.val % 64 := by simp; exact Nat.and_two_pow_sub_one_eq_mod r.val 6
    rw [this]; exact Nat.mod_eq_of_lt hr
  obtain ⟨z, hz, hv, -⟩ := spec_existsA (U64.ShiftLeft_spec 1#u64 (r &&& 63#u64) (by rw [h63]; omega))
  rw [hz]
  congr 1
  apply UScalar.eq_of_val_eq
  have hlt : 2 ^ r.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hr
  have h1 : (1#u64 : U64).val = 1 := rfl
  rw [hv, h63, Nat.shiftLeft_eq, h1, Nat.one_mul]
  show _ = (BitVec.ofNat 64 (2 ^ r.val)).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using hlt)

/-- **The caps only the CSpace sees** (module docstring): FL4's `finalise_cap` returns the remainder `finRemA c f`
with no effect, and the spec's `finalise_cap` has that outcome at the spec's finality. -/
theorem finalise_cap_trivA (ar : machine.Arch A) {th : TypedHeapA} {OS : Set U64} {s : S} {σ : Fl4SpecA64.State Unit}
    {G : MdbGhostA} (D : DStateA st th OS s σ G) (a : A) {sl : CslotPtr} (hsl : AbsSlotA th sl)
    {c : capability.Cap} (hc : capA st s (cslotAddrA sl) = c) (hk : ¬ FinObjKindA c) {f : Bool}
    (hf : NeedsFinCA c → (f = true ↔ isFinalCap' (absCapA c) σ)) {d : Bool}
    (hd : d = true ↔ isFinalCap' (absCapA c) σ) :
    objects.finalise_cap st ar s a c f false = ok ((finRemA c f, .Null), s, a) ∧
      ((absCapA (finRemA c f), Cap.nullCap), σ) ∈ (fl4FinaliseCap (Z := Unit) (absCapA c) d σ).1 ∧
      CapWfA (finRemA c f) := by
  have hwf : CapWfA c := hc ▸ D.wf (D.mem_slot hsl)
  have plain : ¬ Fl4HookCapA (absCapA c) → fl4FinaliseCap (Z := Unit) (absCapA c) d = finaliseCap (absCapA c) d :=
    fun h => fl4FinaliseCap_plainA h d
  have fd : NeedsFinCA c → f = d := fun h => Bool.eq_iff_iff.2 ((hf h).trans hd.symm)
  cases c <;> simp only [FinObjKindA, not_true_eq_false] at hk <;> simp only [CapWfA] at hwf
  case Null =>
    exact ⟨by simp [objects.finalise_cap, objects.finalise_cap_object, finRemA, uncurry_apply_pair], by rw [plain (by simp [absCapA, Fl4HookCapA])]; exact rfl, trivial⟩
  case Untyped => exact ⟨by simp [objects.finalise_cap, objects.finalise_cap_object, finRemA, uncurry_apply_pair], by rw [plain (by simp [absCapA, Fl4HookCapA])]; exact rfl, trivial⟩
  case IrqControl => exact ⟨by simp [objects.finalise_cap, objects.finalise_cap_object, finRemA, uncurry_apply_pair], by rw [plain (by simp [absCapA, Fl4HookCapA])]; exact rfl, trivial⟩
  case Domain => exact ⟨by simp [objects.finalise_cap, objects.finalise_cap_object, finRemA, uncurry_apply_pair], by rw [plain (by simp [absCapA, Fl4HookCapA])]; exact rfl, trivial⟩
  case SchedControl => exact ⟨by simp [objects.finalise_cap, objects.finalise_cap_object, finRemA, uncurry_apply_pair], by rw [plain (by simp [absCapA, Fl4HookCapA])]; exact rfl, trivial⟩
  case AsidControl => exact ⟨by simp [objects.finalise_cap, objects.finalise_cap_object, finRemA, uncurry_apply_pair], by rw [plain (by simp [absCapA, Fl4HookCapA])]; exact rfl, trivial⟩
  case CNode p r gs g =>
    have e := fd trivial
    subst e
    have h63 : (r &&& 63#u64).val < 64 := by
      have : (r &&& 63#u64).val = r.val % 64 := by simp; exact Nat.and_two_pow_sub_one_eq_mod r.val 6
      omega
    refine ⟨?_, ?_, ?_⟩
    · cases f
      · simp [objects.finalise_cap, objects.finalise_cap_object, finRemA, uncurry_apply_pair]
      · simp only [objects.finalise_cap, objects.finalise_cap_object, bind_ok, uncurry_apply_pair, ↓reduceIte,
          lift, shl_radixA hwf.1, finRemA]
    · rw [plain (by simp [absCapA, Fl4HookCapA])]
      cases f
      · exact rfl
      · have hz : zombieBitsA r = some r.val := by
          unfold zombieBitsA; rw [if_neg (by omega)]
        have hn : (⟨BitVec.ofNat 64 (2 ^ r.val)⟩ : U64).val = 2 ^ r.val := by
          show (BitVec.ofNat 64 (2 ^ r.val)).toNat = _
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hwf.1)]
        simp only [finRemA, ↓reduceIte, absCapA, hz, hn]
        exact rfl
    · cases f
      · trivial
      · exact Or.inl (by omega)
  case Zombie p zt n =>
    have hfin : isFinalCap' (absCapA (.Zombie p zt n)) σ :=
      (finalHypA (st := st) th OS G.chains s σ sl _ D.toFinStA hsl hc trivial).2 ⟨p, zt, n, rfl⟩
    have e : d = true := hd.2 hfin
    subst e
    refine ⟨by simp [objects.finalise_cap, objects.finalise_cap_object, finRemA, uncurry_apply_pair], ?_, hwf⟩
    rw [plain (by simp [absCapA, Fl4HookCapA])]
    show _ ∈ ((NonDet.assert (true = true) >>= fun _ => _) σ).1
    exact mem_bind_ndD (x := ((), σ)) (by simp [NonDet.assert]) rfl
  all_goals exact absurd hwf id

end

end

end Fl4ProofsA64.P3
