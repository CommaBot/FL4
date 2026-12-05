/-
P3 (AArch64, A64-P3 CNode wave 3): **FL4's `finalise_slot_immediate` refines `finalise_slot slot True`** (x86
`P3/DelImm.immediate_loopZG`). Each round finalises the cap; a zombie that is not removable deletes its last slot
(`delete_deferred`, l4v `reduce_zombie slot True`: `cte_delete end_slot False`, `P3/CnodeEmptyClA`) and, if the slot
still holds it, counts it down; then the preemption point.

* A zombie's slots (`zSlotA`, `zSlot_absA`, `zslot_valA`) and **`zlast_nullA`**: after the last slot's deletion it is
  null (a zombie at home there would be the same zombie at home with count `1`, removable, or a second zombie to the
  same object, `DStateA.zu`).
* The measure **`muIA`** of the slot alone (`0` empty, the count of a zombie at home, `2^59 + 1 +` the count of a
  zombie elsewhere, `2^60 + 2` otherwise; zombie counts are at most `2^59`, `zcount_leA`, as a CNode's radix is at
  most `59`): every round lowers it, so `WALK_FUEL` never runs out.
* **`immediate_loopZGA`** (`ImmInvGA` → `ImmPostGA`) over a spec finaliser `Fn` and `DelHypsA`, and
  **`finalise_slot_immediate_refinesGA`** from `WALK_FUEL`.

`hCan` (every `OS` slot is a canonical address, P1 `DCan OS`): the inner `delete_deferred` of a zombie's last slot needs
it for that slot (the same row as `deferred_loopZGA`'s `hsl` in the Stage-3 ledger; P1 `OSOK.canon` gives it from
`WinOK`). Named premises: none new (`DelHypsA`'s hooks; `DStateA`'s [J] facts).
-/
import Fl4ProofsA64.P3.CnodeEmptyClA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

/-! ## A zombie's slots -/

theorem natToCref_eqA (r i : Nat) (hr : r ≤ 64) : Fl4SpecA64.natToCref r i = bitsOfA (i % 2 ^ 64) r := by
  unfold Fl4SpecA64.natToCref
  rw [show Fl4SpecA64.wordBits = 64 from rfl, toBl_dropA _ _ hr]
  simp

theorem natToCref_length_cnA (r i : Nat) (hr : r ≤ 64) : (Fl4SpecA64.natToCref r i).length = r := by
  rw [natToCref_eqA _ _ hr, length_bitsOfA]

theorem cslotAddrA_natToCrefA (p : BitVec 64) (r i : Nat) (hr : r ≤ 64) (hi : i < 2 ^ r) :
    cslotAddrA (p, Fl4SpecA64.natToCref r i) = slotAddrA p (BitVec.ofNat 64 i) := by
  show slotAddrA p (Fl4SpecA64.ofBl (Fl4SpecA64.natToCref r i)) = _
  rw [natToCref_eqA _ _ hr, ofBl_bitsOfA _ _ hr]
  have h1 : i < 2 ^ 64 := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) hr)
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hi]

theorem natToCref_tcbA : ∀ i < 7, Fl4SpecA64.natToCref 3 i = Fl4SpecA64.tcbCnodeIndex i := by
  intro i hi
  rw [natToCref_eqA _ _ (by decide)]
  interval_cases i <;> first | rfl | decide

/-- The zombie's slot `i` as the spec names it (`(ptr, nat_to_cref (zombie_cte_bits bits) i)`). -/
abbrev zSlotA (p zt : U64) (i : Nat) : CslotPtr :=
  (specPtr p, Fl4SpecA64.natToCref (zombieCteBits (zombieBitsA zt)) i)

section
variable {th : TypedHeapA}

theorem zSlot_absA {p zt n : U64} (h : ZOKA th p zt n) {i : Nat} (hi : i < n.val) :
    AbsSlotA th (zSlotA p zt i) ∧ cslotAddrA (zSlotA p zt i) = slotAddrA (specPtr p) (BitVec.ofNat 64 i) := by
  rcases h with ⟨h65, ht, hn⟩ | ⟨h64, hc, hn⟩
  · have hz : zombieBitsA zt = none := by simp [zombieBitsA, h65]
    have e : zombieCteBits (zombieBitsA zt) = 3 := by rw [hz]; rfl
    have hi7 : i < tcbSlotsA := lt_of_lt_of_le hi hn
    have hi7' : i < 7 := hi7
    refine ⟨⟨p, rfl, Or.inr ⟨ht, i, hi7, ?_⟩⟩, ?_⟩
    · show Fl4SpecA64.natToCref (zombieCteBits (zombieBitsA zt)) i = _
      rw [e]; exact natToCref_tcbA i hi7'
    · show cslotAddrA (specPtr p, Fl4SpecA64.natToCref (zombieCteBits (zombieBitsA zt)) i) = _
      rw [e]
      exact cslotAddrA_natToCrefA _ 3 i (by decide) (by omega)
  · have hz : zombieBitsA zt = some zt.val := by unfold zombieBitsA; rw [if_neg (by omega)]
    have e : zombieCteBits (zombieBitsA zt) = zt.val := by rw [hz]; rfl
    refine ⟨⟨p, rfl, Or.inl ?_⟩, ?_⟩
    · show th p = some (.cnode (Fl4SpecA64.natToCref (zombieCteBits (zombieBitsA zt)) i).length)
      rw [e, natToCref_length_cnA _ _ h64]; exact hc
    · show cslotAddrA (specPtr p, Fl4SpecA64.natToCref (zombieCteBits (zombieBitsA zt)) i) = _
      rw [e]
      exact cslotAddrA_natToCrefA _ zt.val i h64 (by omega)

/-- A zombie's slot `i` is at `p + 32 i`, inside the zombie's object. -/
theorem zslot_valA {kb : U64} (hP : PlaceA th kb) {p zt n : U64} (h : ZOKA th p zt n) {i : Nat} (hi : i < n.val) :
    (cslotAddrA (zSlotA p zt i)).val = p.val + i * 32 ∧ ∃ k, th p = some k ∧ i * 32 + 32 ≤ k.size := by
  obtain ⟨-, hE⟩ := zSlot_absA h hi
  obtain ⟨k, hk, hb⟩ : ∃ k, th p = some k ∧ i * 32 + 32 ≤ k.size := by
    rcases h with ⟨-, ht, hn⟩ | ⟨-, hc, hn⟩
    · refine ⟨_, ht, ?_⟩
      show i * 32 + 32 ≤ 4096
      unfold tcbSlotsA at hn; omega
    · refine ⟨_, hc, ?_⟩
      have e : (ObjKindA.cnode zt.val).size = 2 ^ zt.val * 32 := by
        show 2 ^ (zt.val + 5) = _
        rw [pow_add]; norm_num
      rw [e]
      have h1 : i + 1 ≤ 2 ^ zt.val := by omega
      have h2 := Nat.mul_le_mul_right 32 h1
      omega
  refine ⟨?_, k, hk, hb⟩
  have hf := hP.fit p k hk
  have hlt : p.val + i * 32 < 2 ^ 64 := by omega
  rw [hE, slotAddrA_sp]
  show (p.bv + BitVec.ofNat 64 i * 32#64).toNat = _
  have hp' : p.bv.toNat = p.val := rfl
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hp']
  have h32 : (32#64).toNat = 32 := rfl
  rw [h32, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show i * 32 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hlt]

theorem cnode_radix_leA {kb : U64} (hP : PlaceA th kb) {p : U64} {r : Nat} (h : th p = some (.cnode r)) :
    r ≤ 59 := by
  have hf := hP.fit p _ h
  have e : (ObjKindA.cnode r).size = 2 ^ (r + 5) := rfl
  rw [e] at hf
  by_contra hc
  have : 2 ^ 65 ≤ 2 ^ (r + 5) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : (2 : Nat) ^ 64 < 2 ^ 65 := by norm_num
  omega

end

theorem wsub1A (n : U64) (h : 1 ≤ n.val) : (core.num.U64.wrapping_sub n 1#u64).val = n.val - 1 := by
  rw [core.num.U64.wrapping_sub_val_eq]
  have hb : n.val < 2 ^ 64 := n.hBounds
  have hs : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
  rw [hs, show (1#u64 : U64).val = 1 from rfl]
  rw [show n.val + (2 ^ 64 - 1) = (n.val - 1) + 2 ^ 64 by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {th : TypedHeapA} {OS : Set U64} {s : S} {σ : Fl4SpecA64.State Unit} {G : MdbGhostA}

/-- A zombie's count is at most `2 ^ 59`. -/
theorem zcount_leA (D : DStateA st th OS s σ G) {x p zt n : U64} (hx : x ∈ OS)
    (h : capA st s x = .Zombie p zt n) : n.val ≤ 2 ^ 59 := by
  have hxs : IsSlotA th x := D.isSlot_of hx (fun e => by rw [h] at e; cases e)
  rcases D.zw x hxs p zt n h with ⟨-, -, hn⟩ | ⟨-, hc, hn⟩
  · unfold tcbSlotsA at hn; omega
  · have h1 := cnode_radix_leA D.place hc
    have h2 : 2 ^ zt.val ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) h1
    omega

/-- **A zombie counted down leaves its last slot null** (module docstring; x86 `zlast_null`). -/
theorem zlast_nullA (D : DStateA st th OS s σ G) {x p zt n : U64} (hxO : x ∈ OS)
    (hx : capA st s x = .Zombie p zt n) {m : Nat} (hm : m + 1 = n.val) (hrm : ¬ (n.val = 1 ∧ p = x))
    (h : capA st s (cslotAddrA (zSlotA p zt m)) = .Null ∨ HomeZA st s (cslotAddrA (zSlotA p zt m))) :
    capA st s (cslotAddrA (zSlotA p zt m)) = .Null := by
  rcases h with h | ⟨zt', n', e⟩
  · exact h
  exfalso
  have hxs : IsSlotA th x := D.isSlot_of hxO (fun e => by rw [hx] at e; cases e)
  have hz := D.zw x hxs p zt n hx
  have hmn : m < n.val := by omega
  obtain ⟨hEa, -⟩ := zSlot_absA hz hmn
  obtain ⟨hyv, kp, hkp, hb⟩ := zslot_valA D.place hz hmn
  have hyO := D.mem_slot hEa
  have hys : IsSlotA th (cslotAddrA (zSlotA p zt m)) := hEa.isSlot D.place
  have hz' := D.zw _ hys _ _ _ e
  by_cases hyp : cslotAddrA (zSlotA p zt m) = p
  · have hm0 : m = 0 := by
      have := congrArg UScalar.val hyp
      omega
    by_cases hxy : x = cslotAddrA (zSlotA p zt m)
    · rw [← hxy, hx] at e
      simp only [capability.Cap.Zombie.injEq] at e
      exact hrm ⟨by omega, e.1⟩
    · exact D.zu hxO hyO hxy hx e hyp.symm
  · obtain ⟨k, hk⟩ : ∃ k, th (cslotAddrA (zSlotA p zt m)) = some k := by
      rcases hz' with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> exact ⟨_, h1⟩
    rcases D.place.apart p _ kp k hkp hk (Ne.symm hyp) with h1 | h1
    · omega
    · exact hyp (UScalar.eq_of_val_eq (by omega))

/-! ## The measure of the immediate loop -/

variable (st) in
/-- **The measure of the immediate loop at the slot `x`** (module docstring; x86 `muI` at `K = 2 ^ 59`). -/
def muIA (s : S) (x : U64) : Nat :=
  match capA st s x with
  | .Null => 0
  | .Zombie p _ n => if p = x then n.val else 2 ^ 59 + 1 + n.val
  | _ => 2 ^ 60 + 2

theorem muIA_zombie {x p zt n : U64} (h : capA st s x = .Zombie p zt n) :
    muIA st s x = if p = x then n.val else 2 ^ 59 + 1 + n.val := by
  unfold muIA; rw [h]

theorem muIA_null {x : U64} (h : capA st s x = .Null) : muIA st s x = 0 := by
  unfold muIA; rw [h]

theorem muIA_other {x : U64} {c : capability.Cap} (h : capA st s x = c) (hn : c ≠ .Null) (hz : ¬ IsZombieA c) :
    muIA st s x = 2 ^ 60 + 2 := by
  unfold muIA; rw [h]
  cases c <;> first | rfl | exact absurd rfl hn | exact absurd ⟨_, _, _, rfl⟩ hz

theorem muIA_leA (D : DStateA st th OS s σ G) {x : U64} (hx : x ∈ OS) : muIA st s x ≤ 2 ^ 60 + 2 := by
  by_cases hz : IsZombieA (capA st s x)
  · obtain ⟨p, zt, n, e⟩ := hz
    have := zcount_leA D hx e
    rw [muIA_zombie e]; split_ifs <;> omega
  · by_cases hn : capA st s x = .Null
    · rw [muIA_null hn]; omega
    · rw [muIA_other rfl hn hz]

/-- A round that counts the zombie in the slot down lowers `muIA` (x86 `muI_dec`). -/
theorem muI_decA {s s' : S} {x p zt n w : U64} {c : capability.Cap} (hc : capA st s x = c) (hcn : c ≠ .Null)
    (hzr : IsZombieA c → c = .Zombie p zt n) (hnK : n.val ≤ 2 ^ 59) (hn1 : 1 ≤ n.val)
    (h' : capA st s' x = .Zombie p zt w) (hw : w.val = n.val - 1) : muIA st s' x + 1 ≤ muIA st s x := by
  rw [muIA_zombie h', hw]
  by_cases hzc : IsZombieA c
  · rw [muIA_zombie (hc.trans (hzr hzc))]; split_ifs <;> omega
  · rw [muIA_other hc hcn hzc]; split_ifs <;> omega

/-- A round after which the slot is empty or holds a zombie at home, when the zombie it made was not at home, lowers
`muIA` (x86 `muI_chg`). -/
theorem muI_chgA {s s' : S} {x p zt n : U64} {c : capability.Cap} (hc : capA st s x = c) (hcn : c ≠ .Null)
    (hzr : IsZombieA c → c = .Zombie p zt n) (hpx : p ≠ x)
    (h' : capA st s' x = .Null ∨ HomeZA st s' x)
    (hle : ∀ p' zt' n', capA st s' x = .Zombie p' zt' n' → n'.val ≤ 2 ^ 59) :
    muIA st s' x + 1 ≤ muIA st s x := by
  have h1 : muIA st s' x ≤ 2 ^ 59 := by
    rcases h' with e | ⟨zt', n', e⟩
    · rw [muIA_null e]; omega
    · rw [muIA_zombie e, if_pos rfl]; exact hle _ _ _ e
  by_cases hzc : IsZombieA c
  · rw [muIA_zombie (hc.trans (hzr hzc)), if_neg hpx]; omega
  · rw [muIA_other hc hcn hzc]; omega

/-! ## How the other slots change -/

variable (st) in
/-- A slot's cap kept, emptied, or a zombie at home (x86 `ChgZ`). -/
def ChgZA (s0 s : S) (y : U64) : Prop :=
  capA st s y = capA st s0 y ∨ capA st s y = .Null ∨ HomeZA st s y

theorem ChgZA.trans {s0 s1 s2 : S} {y : U64} (h1 : ChgZA st s0 s1 y) (h2 : ChgZA st s1 s2 y) : ChgZA st s0 s2 y := by
  rcases h2 with e | h | h
  · rcases h1 with e1 | n1 | ⟨zt, n, z1⟩
    · exact Or.inl (e.trans e1)
    · exact Or.inr (Or.inl (e.trans n1))
    · exact Or.inr (Or.inr ⟨zt, n, e.trans z1⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem ChgZA.of_eq {s0 s1 : S} {y : U64} (h : capA st s1 y = capA st s0 y) : ChgZA st s0 s1 y := Or.inl h

theorem ChgZA.of_chgOK {s0 s1 : S} {y : U64} (h : ChgOKA st s0 s1 y) : ChgZA st s0 s1 y := by
  rcases h with e | ⟨h | h, -⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem ChgZA.of_fin {s0 s1 : S} {y : U64}
    (h : capA st s1 y = capA st s0 y ∨ (capA st s1 y = .Null ∧ ¬ IsZombieA (capA st s0 y))) : ChgZA st s0 s1 y := by
  rcases h with e | ⟨e, -⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)

end

/-! ## The immediate loop -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

variable (st) in
/-- **The immediate loop's invariant** (x86 `ImmInvG`). -/
def ImmInvGA (Fn : FinFnA) (W : DelWA S A) (th : TypedHeapA) (OS : Set U64) (sl : CslotPtr) (s0 : S)
    (σ0 : Fl4SpecA64.State Unit) (G0 : MdbGhostA) (x : S × A × U64) : Prop :=
  ∃ σ G, DStateA st th OS x.1 σ G ∧ muIA st x.1 (cslotAddrA sl) < x.2.2.val ∧ (nnSA G).card ≤ (nnSA G0).card ∧
    psiDA st x.1 G ≤ psiDA st s0 G0 ∧
    (capA st s0 (cslotAddrA sl) ≠ .Null → capA st x.1 (cslotAddrA sl) = .Null → psiDA st x.1 G < psiDA st s0 G0) ∧
    (∀ y, RDGA Fn (.finaliseSlotCall sl true) σ y → RDGA Fn (.finaliseSlotCall sl true) σ0 y) ∧
    (∀ y ∈ OS, y ≠ cslotAddrA sl → ChgZA st s0 x.1 y) ∧ W x.1 x.2.1 σ G

variable (st) in
/-- **What the immediate loop ends with** (x86 `ImmPostG`). -/
def ImmPostGA (Fn : FinFnA) (W Wx Wp : DelWA S A) (Rd : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop)
    (th : TypedHeapA) (OS : Set U64) (sl : CslotPtr) (s0 : S) (σ0 : Fl4SpecA64.State Unit) (G0 : MdbGhostA)
    (res : core.result.Result cdt.Finalised error.Exc × S × A) : Prop :=
  ∃ σ' G', DStateA st th OS res.2.1 σ' G' ∧ (nnSA G').card ≤ (nnSA G0).card ∧
    psiDA st res.2.1 G' ≤ psiDA st s0 G0 ∧
    (capA st s0 (cslotAddrA sl) ≠ .Null → capA st res.2.1 (cslotAddrA sl) = .Null →
      psiDA st res.2.1 G' < psiDA st s0 G0) ∧
    ((∃ f, res.1 = .Ok f ∧ CleanCapA f.cleanup ∧ CapWfA f.cleanup ∧
        (∀ i, f.cleanup = .IrqHandler i → ∀ y ∈ OS, y ≠ cslotAddrA sl → capA st res.2.1 y ≠ .IrqHandler i) ∧
        RDGA Fn (.finaliseSlotCall sl true) σ0 (.ok (true, absCapA f.cleanup), σ') ∧
        (∀ y ∈ OS, y ≠ cslotAddrA sl → ChgZA st s0 res.2.1 y) ∧
        (capA st res.2.1 (cslotAddrA sl) ≠ .Null → Rd res.2.1 res.2.2 σ' G' (cslotAddrA sl)) ∧
        (capA st res.2.1 (cslotAddrA sl) = .Null → W res.2.1 res.2.2 σ' G')) ∨
      (res.1 = .Err .Preempted ∧ RDGA Fn (.finaliseSlotCall sl true) σ0 (.error (), σ'))) ∧
    WPostA Wx Wp res.1 res.2.1 res.2.2 σ' G'

section
open Classical

set_option maxHeartbeats 8000000 in
/-- **FL4's immediate finalisation loop refines `finalise_slot slot True`** (module docstring; x86
`immediate_loopZG`). -/
theorem immediate_loopZGA {ar : machine.Arch A} {T Ω Sg OS : Set U64} {th : TypedHeapA}
    (hO : OSOK T Ω Sg OS) (hCan : ∀ x ∈ OS, obj.sext48 x = ok x) {Fn : FinFnA} {W Wx Wp : DelWA S A}
    {Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}
    (H : DelHypsA st ar T th OS Fn W Wx Wp Rd Rz)
    (sl : CslotPtr) (hA : AbsSlotA th sl)
    (s0 : S) (σ0 : Fl4SpecA64.State Unit) (G0 : MdbGhostA) (s : S) (a : A) (fuel : U64)
    (hinv : ImmInvGA st Fn W th OS sl s0 σ0 G0 (s, a, fuel)) :
    cdt.finalise_slot_immediate_loop st ar s a (cslotAddrA sl) fuel ⦃ res =>
      ImmPostGA st Fn W Wx Wp Rd th OS sl s0 σ0 G0 res ⦄ := by
  unfold cdt.finalise_slot_immediate_loop
  refine loop.spec_decr_nat (fun x => x.2.2.val) (ImmInvGA st Fn W th OS sl s0 σ0 G0) _ _ _ ?_ hinv
  rintro ⟨s, a, fuel⟩ ⟨σ, G, hDS, hlt, hcd, hps, hnul, htr, hcz, hW⟩
  replace hlt : muIA st s (cslotAddrA sl) < fuel.val := hlt
  replace hcd : (nnSA G).card ≤ (nnSA G0).card := hcd
  replace hps : psiDA st s G ≤ psiDA st s0 G0 := hps
  replace hnul : capA st s0 (cslotAddrA sl) ≠ .Null → capA st s (cslotAddrA sl) = .Null →
    psiDA st s G < psiDA st s0 G0 := hnul
  replace hcz : ∀ y ∈ OS, y ≠ cslotAddrA sl → ChgZA st s0 s y := hcz
  replace hW : W s a σ G := hW
  unfold cdt.finalise_slot_immediate_loop.body
  have hf : fuel > 0#u64 := by scalar_tac
  obtain ⟨fuel1, hv, hv1⟩ := spec_existsA (U64.sub_spec (x := fuel) (y := 1#u64) (by scalar_tac))
  have hv1' : fuel1.val + 1 = fuel.val := by scalar_tac
  simp only [hf, ↓reduceIte, hv, bind_ok, capA_eq]
  have hxO := hDS.mem_slot hA
  obtain ⟨ac, hg, hace⟩ := getCapOne_eqA hDS.rel hA
  obtain ⟨c, hc⟩ : ∃ c, capA st s (cslotAddrA sl) = c := ⟨_, rfl⟩
  rw [hc] at hace ⊢
  try simp only [bind_ok]
  by_cases hcn : c = .Null
  · subst hcn
    have hacn : ac = Fl4SpecA64.Cap.nullCap := (hace.eq_abs fun _ _ _ e => by cases e).symm
    rw [hacn] at hg
    rw [cap_is_null_nullA]; simp only [bind_ok, ↓reduceIte, WP.spec_ok]
    exact ⟨σ, G, hDS, hcd, hps, hnul, Or.inl ⟨_, rfl, trivial, trivial, (fun _ h => by cases h), htr _ (rd_fin_nullGA hg), hcz,
      fun h => absurd hc h, fun _ => hW⟩, H.wx _ _ _ _ hW⟩
  rw [cap_is_null_neA hcn]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  have hcan : ac ≠ .nullCap := hace.ne_null hcn (hc ▸ hDS.wf hxO)
  obtain ⟨bf, hbf1, hbf2a⟩ : ∃ bf : Bool, cdt.is_final_capability_with_cap st s (cslotAddrA sl) c = ok bf ∧
      (NeedsFinCA c → (bf = true ↔ isFinalCap' (absCapA c) σ)) := by
    by_cases hN : NeedsFinCA c
    · obtain ⟨⟨b, hb, e⟩, -⟩ := finalHypA th OS G.chains s σ sl c hDS.toFinStA hA hc hN
      exact ⟨b, hb, fun _ => e⟩
    · obtain ⟨b, hb, -⟩ := spec_existsA (P0.cdt.is_final_capability_with_cap.p0 st s (cslotAddrA sl) c L.total)
      exact ⟨b, hb, fun h => absurd h hN⟩
  rw [hbf1]; simp only [bind_ok]
  have hbf2 : NeedsFinCA c → (bf = true ↔ isFinalCap' ac σ) := fun h => (hbf2a h).trans (isFinalCap'_eqA hace σ).symm
  apply WP.spec_bind (fin_stepA H hDS hW hA hc hcn hg hace hbf2)
  rintro ⟨⟨rem, cl⟩, s1, a1⟩ ⟨hrem, hcl, hclw, σ1, G1, ⟨d, hd, hfc⟩, D1, hx1, hch1, hWF, hRd1, hRz1, hirq1⟩
  try simp only [uncurry_apply_pair] at hrem hcl hclw hx1 hch1 hWF hRd1 hRz1 hfc D1 ⊢
  try dsimp only at hrem hcl hclw hx1 hch1 hWF hRd1 hRz1 hfc D1 ⊢
  have hdd : d = decide (isFinalCap' ac σ) := Bool.eq_iff_iff.2 (hd.trans decide_eq_true_iff.symm)
  have hfc' : ((absCapA rem, absCapA cl), σ1) ∈ (Fn ac (decide (isFinalCap' ac σ)) σ).1 := by
    rw [← hdd]; exact hfc
  have hx1' : capA st s1 (cslotAddrA sl) = capA st s (cslotAddrA sl) := hx1.trans hc.symm
  obtain ⟨hps1, hcd1⟩ := psiD_finA hDS.lk D1.lk hx1' hch1
  have hcz1 : ∀ y ∈ OS, y ≠ cslotAddrA sl → ChgZA st s0 s1 y :=
    fun y hy hyx => (hcz y hy hyx).trans (ChgZA.of_fin (hch1 y hy hyx))
  have hnul1 : capA st s0 (cslotAddrA sl) ≠ .Null → capA st s1 (cslotAddrA sl) = .Null →
      psiDA st s1 G1 < psiDA st s0 G0 :=
    fun _ h => absurd (hx1.symm.trans h) hcn
  rcases finRemA_cases c bf with hN | ⟨p, zt, n, hZ⟩
  · have hN' : rem = .Null := hrem.trans hN
    subst hN'
    simp only [cdt.cap_removable, bind_ok, ↓reduceIte, WP.spec_ok]
    exact ⟨σ1, G1, D1, le_trans hcd1 hcd, le_trans hps1 hps, hnul1, Or.inl ⟨_, rfl, hcl, hclw, hirq1,
      htr _ (rd_fin_removableGA hg hcan hfc' trivial), hcz1, fun _ => hRd1 (Or.inl rfl),
      fun h => absurd (hx1.symm.trans h) hcn⟩, hWF.2 (Or.inl rfl)⟩
  -- a zombie remains
  have hZ' : rem = .Zombie p zt n := hrem.trans hZ
  subst hZ'
  obtain ⟨hcanp, hwfz, hzok, hRk, hpc, hcls, hu⟩ := zombie_factsA hDS hA hc hbf2a hZ
    (fun y hy hne => (hch1 y hy hne).imp_right And.left)
  obtain ⟨b, hrm, hrmS⟩ := cap_removable_zombieA hDS.place hzok hA
  have hrmv' := capRemoveable_zombieA hDS.place hzok hA
  rw [hrm]; simp only [bind_ok]
  by_cases hb : b = true
  · rw [if_pos hb]
    simp only [WP.spec_ok]
    have hrmv : n.val = 0 ∨ (n.val = 1 ∧ p = cslotAddrA sl) := hrmv'.1 (hrmS.1 hb)
    exact ⟨σ1, G1, D1, le_trans hcd1 hcd, le_trans hps1 hps, hnul1, Or.inl ⟨_, rfl, hcl, hclw, hirq1,
      htr _ (rd_fin_removableGA hg hcan hfc' (hrmv'.2 hrmv)), hcz1,
      fun _ => hRd1 (Or.inr ⟨p, zt, n, rfl, hrmv⟩), fun h => absurd (hx1.symm.trans h) hcn⟩,
      hWF.2 (Or.inr ⟨p, zt, n, rfl, hrmv⟩)⟩
  rw [if_neg hb]
  have hrmv : ¬ (n.val = 0 ∨ (n.val = 1 ∧ p = cslotAddrA sl)) := fun h => hb (hrmS.2 (hrmv'.2 h))
  have hnrm : ¬ capRemoveable (absCapA (.Zombie p zt n)) sl := fun h => hrmv (hrmv'.1 h)
  have hW1 := hWF.1 (fun h => by
    rcases h with e | ⟨p', zt', n', e, h⟩
    · cases e
    · cases e; exact hrmv h)
  have hxn1 : capA st s1 (cslotAddrA sl) ≠ .Null := by rw [hx1]; exact hcn
  have hsame : ∀ p' zt' n', capA st s1 (cslotAddrA sl) = .Zombie p' zt' n' → p' = p ∧ zt' = zt ∧ n' = n := by
    intro p' zt' n' hq
    have hc' : c = .Zombie p' zt' n' := hx1.symm.trans hq
    have hZ2 := hZ
    rw [hc'] at hZ2
    simp only [finRemA, capability.Cap.Zombie.injEq] at hZ2
    exact hZ2
  have hshape : ∀ p' zt' n', capA st s1 (cslotAddrA sl) = .Zombie p' zt' n' → p' = p ∧ zt' = zt ∧
      (n'.val = n.val ∨ (n'.val = n.val + 1 ∧
        capA st s1 (cslotAddrA (specPtr p, natToCref (zombieCteBits (zombieBitsA zt)) n.val)) = .Null)) := by
    intro p' zt' n' hq
    obtain ⟨e1, e2, e3⟩ := hsame p' zt' n' hq
    exact ⟨e1, e2, Or.inl (by rw [e3])⟩
  have hsrc := finRemA_zombie hZ
  have hnz : ¬ IsZombieA (capA st s1 (cslotAddrA sl)) → (∃ q, capA st s1 (cslotAddrA sl) = .Thread q) ∨
      ∃ q r gs g, capA st s1 (cslotAddrA sl) = .CNode q r gs g := by
    intro hnz
    rcases hsrc with ⟨q, hq⟩ | ⟨q, r, gs, g, hq⟩ | ⟨m, hq, -⟩
    · exact Or.inl ⟨q, by rw [hx1, hq]⟩
    · exact Or.inr ⟨q, r, gs, g, by rw [hx1, hq]⟩
    · exact absurd ⟨p, zt, m, by rw [hx1, hq]⟩ hnz
  have hzr : IsZombieA c → c = .Zombie p zt n := by
    rintro ⟨p', t', n', hq⟩
    rcases hsrc with ⟨q, h⟩ | ⟨q, r, gs, g, h⟩ | ⟨m, h, hm⟩
    · rw [h] at hq; cases hq
    · rw [h] at hq; cases hq
    · rw [h, hm]
  apply WP.spec_bind (set_zombie_sA hO D1 hA hcanp hwfz hzok (by rw [hx1]; exact hRk) (by rw [hx1]; exact hpc)
    (by rw [hx1]; exact hcls) (hu.imp_right fun ⟨n0, h⟩ => ⟨n0, by rw [hx1]; exact h⟩))
  rintro s2 ⟨hwp, cx, co, σ2, hset, hSS2, D2, hZm⟩
  have hW2 : W s2 a1 σ2 G1 := H.zomb s1 s2 a1 σ1 σ2 G1 sl p zt n hW1
    (fun q hq => hRz1 q (hx1.symm.trans hq) p zt n rfl) hshape hnz D1 D2 hwp hSS2 hset hA hxn1 cx co hZm
  have hps2 : psiDA st s2 G1 ≤ psiDA st s1 G1 := by
    refine psiDA_le D1.lk D2.lk (fun y hy h => ?_) (fun y hy _ hh => ?_)
    · by_cases e : y = cslotAddrA sl
      · rw [e]; exact hxn1
      · rw [← co y hy e]; exact h
    · by_cases e : y = cslotAddrA sl
      · subst e
        rintro ⟨zt', n', hq⟩
        obtain ⟨e1, e2, -⟩ := hsame _ zt' n' hq
        exact hh ⟨zt, n, by rw [cx, ← e1]⟩
      · rintro ⟨zt', n', hq⟩
        exact hh ⟨zt', n', by rw [co y hy e]; exact hq⟩
  have hcz2 : ∀ y ∈ OS, y ≠ cslotAddrA sl → ChgZA st s0 s2 y :=
    fun y hy hyx => (hcz1 y hy hyx).trans (ChgZA.of_eq (co y hy hyx))
  have hnK : n.val ≤ 2 ^ 59 := zcount_leA D2 hxO cx
  -- the zombie's last slot
  have hn1 : 1 ≤ n.val := by
    by_contra h; exact hrmv (Or.inl (by omega))
  obtain ⟨m, hm⟩ : ∃ m, n.val = m + 1 := ⟨n.val - 1, by omega⟩
  have hwv := wsub1A n hn1
  have hmn : m < n.val := by omega
  obtain ⟨hEa, hEaddr⟩ := zSlot_absA hzok hmn
  have hidx : obj.Slot.index p (core.num.U64.wrapping_sub n 1#u64) = ok (cslotAddrA (zSlotA p zt m)) := by
    obtain ⟨v, hv0, hve⟩ := spec_existsA (slot_index_specA p (core.num.U64.wrapping_sub n 1#u64))
    rw [hv0, hve, hEaddr]
    congr 2
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have hb : n.val < 2 ^ 64 := n.hBounds; omega)]
    show (core.num.U64.wrapping_sub n 1#u64).val = m
    omega
  simp only [lift, bind_ok, hidx]
  have hzS : absCapA (.Zombie p zt n) = Fl4SpecA64.Cap.zombie (specPtr p) (zombieBitsA zt) (m + 1) := by
    show Fl4SpecA64.Cap.zombie (specPtr p) (zombieBitsA zt) n.val = _
    rw [hm]
  have hcy' : ¬ (capCyclicZombie (absCapA (.Zombie p zt n)) sl ∧ true = false) := fun h => by simp at h
  have hEO : cslotAddrA (zSlotA p zt m) ∈ OS := D2.mem_slot hEa
  apply WP.spec_bind (delete_deferred_refinesGA hO H (zSlotA p zt m) hEa (hCan _ hEO) s2 a1 σ2 G1 D2 hW2)
  rintro ⟨r3, s3, a3⟩ ⟨σ3, G3, D3, hcd3, hps3, hch3, hsc3, hres3, hW3⟩
  simp only [uncurry_apply_pair] at D3 hcd3 hps3 hch3 hsc3 hres3 hW3 ⊢
  have hle2 : psiDA st s2 G1 ≤ psiDA st s0 G0 := le_trans hps2 (le_trans hps1 hps)
  have hcd3' : (nnSA G3).card ≤ (nnSA G0).card := le_trans hcd3 (le_trans hcd1 hcd)
  -- a changed cap at the slot comes with a strictly smaller `psiDA`
  have hstr : capA st s3 (cslotAddrA sl) ≠ capA st s2 (cslotAddrA sl) → psiDA st s3 G3 < psiDA st s2 G1 := by
    intro hne
    refine hsc3 (cslotAddrA sl) hxO hne ?_
    by_cases he : cslotAddrA sl = cslotAddrA (zSlotA p zt m)
    · right; rw [← he, cx]; exact ⟨p, zt, n, rfl⟩
    · left; exact he
  rcases hres3 with ⟨rfl, ⟨v3, hrd3⟩, hxend⟩ | ⟨rfl, hrd3⟩
  swap
  · -- the deletion of the last slot was preempted
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_ok, bind_tc_ok, WP.spec_ok]
    have hz3 : RDGA Fn (.reduceZombieCall (absCapA (.Zombie p zt n)) sl true) σ2 (.error (), σ3) := by
      rw [hzS]; exact rd_reduce_true_errGA (ptr := specPtr p) (bits := zombieBitsA zt) (n := m) hrd3
    refine ⟨σ3, G3, D3, hcd3', le_trans hps3 hle2, fun _ h => ?_, Or.inr ⟨rfl,
      htr _ (rd_fin_reduce_errGA hg hcan hfc' hnrm hcy' hset hz3)⟩, hW3⟩
    have hne : capA st s3 (cslotAddrA sl) ≠ capA st s2 (cslotAddrA sl) := by
      rw [h, cx]; exact fun e => by cases e
    exact lt_of_lt_of_le (hstr hne) hle2
  -- the last slot deleted: the cap in the slot now
  have hcz3 : ∀ y ∈ OS, y ≠ cslotAddrA sl → ChgZA st s0 s3 y := by
    intro y hy hyx
    by_cases hye : y = cslotAddrA (zSlotA p zt m)
    · rw [hye]
      rcases hxend with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exact (hcz2 y hy hyx).trans (ChgZA.of_chgOK (hch3 y hy hye))
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, capA_eq]
  obtain ⟨c3, hc3⟩ : ∃ c3, capA st s3 (cslotAddrA sl) = c3 := ⟨_, rfl⟩
  have hg3x : (∀ p asid va, c3 ≠ .PageTable p true asid va) →
      getCap (Z := Unit) sl σ3 = ({(absCapA c3, σ3)}, False) := fun hne => by
    obtain ⟨ac3, h, hr⟩ := getCapOne_eqA (st := st) D3.rel hA
    rw [hc3] at hr
    rw [← hr.eq_abs hne] at h; exact h
  rw [hc3]
  by_cases hun : c3 = .Zombie p zt n
  · -- unchanged: count the zombie down
    subst hun
    have hg3 := hg3x fun _ _ _ e => by cases e
    have hwm : (core.num.U64.wrapping_sub n 1#u64).val = m := by rw [hwv]; omega
    have hzokw : ZOKA th p zt (core.num.U64.wrapping_sub n 1#u64) := by
      rcases hzok with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, h2, by omega⟩
      · exact Or.inr ⟨h1, h2, by omega⟩
    have hsz : sizeA (.Zombie p zt (core.num.U64.wrapping_sub n 1#u64)) = sizeA (.Zombie p zt n) := by
      have h : objects.cap_size_bits (.Zombie p zt (core.num.U64.wrapping_sub n 1#u64)) =
          objects.cap_size_bits (.Zombie p zt n) := rfl
      exact okinj ((sizeA_eq _).symm.trans (h.trans (sizeA_eq _)))
    have hclsw : clsA (.Zombie p zt (core.num.U64.wrapping_sub n 1#u64)) = clsA (capA st s3 (cslotAddrA sl)) := by
      rw [hc3]; unfold clsA; rw [ptrA_zombie, ptrA_zombie, hsz]
    have hxn3 : capA st s3 (cslotAddrA sl) ≠ .Null := by rw [hc3]; exact fun e => by cases e
    obtain ⟨s4, hs4, hwp4, cx4, co4, σ4, hset4, hSS4, D4, hZm4⟩ := spec_existsA (set_zombie_sA (n := core.num.U64.wrapping_sub n 1#u64) hO D3 hA hcanp hwfz hzokw
      (by rw [hc3]; exact RngKeyA.zombie _ _ _) (by rw [hc3, ptrA_zombie]) hclsw (Or.inr ⟨n, hc3⟩))
    simp only [↓reduceIte, if_true, eq_self_iff_true, lift, bind_ok, hs4, uncurry_apply_pair]
    have hW4 : W s4 a3 σ4 G3 := H.zomb s3 s4 a3 σ3 σ4 G3 sl p zt (core.num.U64.wrapping_sub n 1#u64) hW3 (fun q hq => by rw [hc3] at hq; cases hq)
      (fun p' zt' n' hq => by
        rw [hc3] at hq
        simp only [capability.Cap.Zombie.injEq] at hq
        obtain ⟨rfl, rfl, rfl⟩ := hq
        refine ⟨rfl, rfl, Or.inr ⟨by omega, ?_⟩⟩
        rw [hwm]
        exact zlast_nullA D3 hxO hc3 hm.symm (fun h => hrmv (Or.inr h)) hxend)
      (fun h => absurd ⟨p, zt, n, hc3⟩ h) D3 D4 hwp4 hSS4 hset4 hA hxn3 cx4 co4 hZm4
    have hcz4 : ∀ y ∈ OS, y ≠ cslotAddrA sl → ChgZA st s0 s4 y :=
      fun y hy hyx => (hcz3 y hy hyx).trans (ChgZA.of_eq (co4 y hy hyx))
    have habs4 : absCapA (.Zombie p zt (core.num.U64.wrapping_sub n 1#u64)) =
        Fl4SpecA64.Cap.zombie (specPtr p) (zombieBitsA zt) m := by
      show Fl4SpecA64.Cap.zombie (specPtr p) (zombieBitsA zt) (core.num.U64.wrapping_sub n 1#u64).val = _
      rw [hwm]
    have hset4' : setCap (Z := Unit) (Fl4SpecA64.Cap.zombie (specPtr p) (zombieBitsA zt) m) sl σ3 =
        ({((), σ4)}, False) := by rw [← habs4]; exact hset4
    have hg3' : getCap (Z := Unit) sl σ3 =
        ({(Fl4SpecA64.Cap.zombie (specPtr p) (zombieBitsA zt) (m + 1), σ3)}, False) := by rw [hg3, hzS]
    obtain ⟨v4, hz4⟩ := rd_reduce_true_decGA (Fn := Fn) (ptr := specPtr p) (bits := zombieBitsA zt) (n := m)
      (sl := sl) (σ := σ2) (σ1 := σ3) (σ2 := σ4) hrd3 hg3' hset4'
    rw [← hzS] at hz4
    have hphi : muIA st s4 (cslotAddrA sl) + 1 ≤ muIA st s (cslotAddrA sl) :=
      muI_decA hc hcn hzr hnK hn1 cx4 hwv
    have hps4 : psiDA st s4 G3 ≤ psiDA st s3 G3 := by
      refine psiDA_le D3.lk D4.lk (fun y hy h => ?_) (fun y hy _ hh => ?_)
      · by_cases e : y = cslotAddrA sl
        · rw [e]; exact hxn3
        · rw [← co4 y hy e]; exact h
      · by_cases e : y = cslotAddrA sl
        · subst e
          rintro ⟨zt', n', hq⟩
          rw [hc3] at hq
          simp only [capability.Cap.Zombie.injEq] at hq
          exact hh ⟨zt, core.num.U64.wrapping_sub n 1#u64, by rw [cx4, hq.1]⟩
        · rintro ⟨zt', n', hq⟩
          exact hh ⟨zt', n', by rw [co4 y hy e]; exact hq⟩
    apply WP.spec_bind (H.pp s4 a3 σ4 G3 D4 hW4)
    rintro ⟨r5, s5, a5⟩ ⟨hk5, σ5, D5, hcase⟩
    simp only at hk5 D5 hcase ⊢
    have hps5 : psiDA st s5 G3 = psiDA st s4 G3 := psiDA_sameA D4.lk D5.lk hk5
    have hmu5 : muIA st s5 (cslotAddrA sl) = muIA st s4 (cslotAddrA sl) := by
      unfold muIA; rw [hk5 _ hxO]
    have hle5 : psiDA st s5 G3 ≤ psiDA st s0 G0 := by
      rw [hps5]; exact le_trans hps4 (le_trans hps3 hle2)
    have hnul5 : capA st s0 (cslotAddrA sl) ≠ .Null → capA st s5 (cslotAddrA sl) = .Null →
        psiDA st s5 G3 < psiDA st s0 G0 := by
      intro _ h; rw [hk5 _ hxO, cx4] at h; cases h
    have hcz5 : ∀ y ∈ OS, y ≠ cslotAddrA sl → ChgZA st s0 s5 y :=
      fun y hy hyx => (hcz4 y hy hyx).trans (ChgZA.of_eq (hk5 y hy))
    rcases hcase with ⟨rfl, hpm, hW5⟩ | ⟨rfl, hpm, hW5⟩
    · simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
      refine ⟨⟨σ5, G3, D5, ?_, hcd3', hle5, hnul5, fun y hy => ?_, hcz5, hW5⟩, ?_⟩
      · show muIA st s5 (cslotAddrA sl) < fuel1.val
        rw [hmu5]; omega
      · exact htr _ (rd_fin_reduceGA hg hcan hfc' hnrm hcy' hset hz4 hpm hy)
      · show fuel1.val < fuel.val; omega
    · simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok, bind_tc_ok, WP.spec_ok]
      exact ⟨σ5, G3, D5, hcd3', hle5, hnul5,
        Or.inr ⟨rfl, htr _ (rd_fin_pp_errGA hg hcan hfc' hnrm hcy' hset hz4 hpm)⟩, hW5⟩
  · -- changed: the spec's assertion
    apply WP.spec_bind (Pₘ := fun r => r = (s3, a3)) (by
      cases c3 <;> simp only [WP.spec_ok]
      case Zombie p2 t2 n2 =>
        split_ifs with h1 h2 h3
        · exact absurd (by rw [h1, h2, h3]) hun
        · simp only [bind_ok, WP.spec_ok]
        · simp only [WP.spec_ok]
        · simp only [WP.spec_ok])
    rintro _ rfl
    simp only [uncurry_apply_pair]
    -- the slot is empty or holds a zombie at home, and the zombie made was not at home
    have hchg : (capA st s3 (cslotAddrA sl) = .Null ∨ HomeZA st s3 (cslotAddrA sl)) ∧ p ≠ cslotAddrA sl := by
      by_cases he : cslotAddrA sl = cslotAddrA (zSlotA p zt m)
      · rw [he]
        refine ⟨hxend, fun hpx => ?_⟩
        have hv := (zslot_valA D3.place hzok hmn).1
        have hm0 : m = 0 := by
          have := congrArg UScalar.val hpx
          omega
        exact hrmv (Or.inr ⟨by omega, hpx.trans he.symm⟩)
      · rcases hch3 _ hxO he with e | ⟨h, hh⟩
        · rw [hc3, cx] at e; exact absurd e hun
        · exact ⟨h, fun hpx => hh ⟨zt, n, by rw [cx, hpx]⟩⟩
    have hnc : absCapA c3 ≠ Fl4SpecA64.Cap.zombie (specPtr p) (zombieBitsA zt) (m + 1) := by
      rcases hchg.1 with h0 | ⟨zt', n', e⟩
      · rw [hc3] at h0; subst h0; exact fun h => by cases h
      · rw [hc3] at e; subst e
        intro h
        simp only [absCapA, Fl4SpecA64.Cap.zombie.injEq] at h
        exact hchg.2 (specPtr_inj h.1).symm
    have ha : absCapA c3 = .nullCap ∨ isZombie (absCapA c3) ∧ firstCslotOf (absCapA c3) = sl ∧
        firstCslotOf (Fl4SpecA64.Cap.zombie (specPtr p) (zombieBitsA zt) (m + 1)) ≠ sl := by
      rcases hchg.1 with h0 | ⟨zt', n', e⟩
      · rw [hc3] at h0; subst h0; exact Or.inl rfl
      · have hz3 := D3.zw _ (hA.isSlot D3.place) _ _ _ e
        rw [hc3] at e; subst e
        refine Or.inr ⟨rfl, (home_iffA D3.place hz3 hA).2 rfl, ?_⟩
        rw [← hzS, firstCslot_zombieA]
        exact fun h => hchg.2 ((home_iffA D3.place hzok hA).1 h)
    have hg3 := hg3x (by
      rcases hchg.1 with h | ⟨zt', n', h⟩ <;> rw [hc3] at h <;> (rw [h]; intro p' asid va e; cases e))
    obtain ⟨v4, hz4⟩ := rd_reduce_true_chgGA (Fn := Fn) (ptr := specPtr p) (bits := zombieBitsA zt) (n := m)
      (sl := sl) (σ := σ2) (σ1 := σ3) hrd3 hg3 hnc ha
    rw [← hzS] at hz4
    have hstr3 : psiDA st s3 G3 < psiDA st s2 G1 := hstr (by rw [hc3, cx]; exact hun)
    have hphi : muIA st s3 (cslotAddrA sl) + 1 ≤ muIA st s (cslotAddrA sl) :=
      muI_chgA hc hcn hzr hchg.2 hchg.1 (fun _ _ _ e => zcount_leA D3 hxO e)
    apply WP.spec_bind (H.pp s3 a3 σ3 G3 D3 hW3)
    rintro ⟨r5, s5, a5⟩ ⟨hk5, σ5, D5, hcase⟩
    simp only at hk5 D5 hcase ⊢
    have hps5 : psiDA st s5 G3 = psiDA st s3 G3 := psiDA_sameA D3.lk D5.lk hk5
    have hmu5 : muIA st s5 (cslotAddrA sl) = muIA st s3 (cslotAddrA sl) := by
      unfold muIA; rw [hk5 _ hxO]
    have hlt5 : psiDA st s5 G3 < psiDA st s0 G0 := by
      rw [hps5]; exact lt_of_lt_of_le hstr3 hle2
    have hcz5 : ∀ y ∈ OS, y ≠ cslotAddrA sl → ChgZA st s0 s5 y :=
      fun y hy hyx => (hcz3 y hy hyx).trans (ChgZA.of_eq (hk5 y hy))
    rcases hcase with ⟨rfl, hpm, hW5⟩ | ⟨rfl, hpm, hW5⟩
    · simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
      refine ⟨⟨σ5, G3, D5, ?_, hcd3', hlt5.le, fun _ _ => hlt5, fun y hy => ?_, hcz5, hW5⟩, ?_⟩
      · show muIA st s5 (cslotAddrA sl) < fuel1.val
        rw [hmu5]; omega
      · exact htr _ (rd_fin_reduceGA hg hcan hfc' hnrm hcy' hset hz4 hpm hy)
      · show fuel1.val < fuel.val; omega
    · simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok, bind_tc_ok, WP.spec_ok]
      exact ⟨σ5, G3, D5, hcd3', hlt5.le, fun _ _ => hlt5,
        Or.inr ⟨rfl, htr _ (rd_fin_pp_errGA hg hcan hfc' hnrm hcy' hset hz4 hpm)⟩, hW5⟩

end

/-- **FL4's `finalise_slot_immediate` refines `finalise_slot slot True`** from `WALK_FUEL`. -/
theorem finalise_slot_immediate_refinesGA {ar : machine.Arch A} {T Ω Sg OS : Set U64} {th : TypedHeapA}
    (hO : OSOK T Ω Sg OS) (hCan : ∀ x ∈ OS, obj.sext48 x = ok x) {Fn : FinFnA} {W Wx Wp : DelWA S A}
    {Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}
    (H : DelHypsA st ar T th OS Fn W Wx Wp Rd Rz) (sl : CslotPtr) (hA : AbsSlotA th sl)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (G : MdbGhostA) (D : DStateA st th OS s σ G) (hW : W s a σ G) :
    cdt.finalise_slot_immediate st ar s a (cslotAddrA sl) ⦃ res =>
      ImmPostGA st Fn W Wx Wp Rd th OS sl s σ G res ⦄ := by
  unfold cdt.finalise_slot_immediate
  have hWF : layout.WALK_FUEL.val = 2 ^ 64 - 1 := by simp [layout.WALK_FUEL, U64.rMax]
  refine immediate_loopZGA hO hCan H sl hA s σ G s a layout.WALK_FUEL
    ⟨σ, G, D, ?_, le_refl _, le_refl _, fun h0 h => absurd h h0, fun _ h => h, fun _ _ _ => Or.inl rfl, hW⟩
  show muIA st s (cslotAddrA sl) < layout.WALK_FUEL.val
  rw [hWF]
  have := muIA_leA D (D.mem_slot hA)
  omega

end

end

end Fl4ProofsA64.P3
