/-
P3 (AArch64, delete hooks E4): **container caps' slots off the IRQ node across the loop's three slot steps, and the
IRQ node off both slots of the swap**.

The loop record carries A64 P1's `CtOff` (a CNode cap's slots and a zombie's first `n` slots are no IRQ-node slot; at
loop entry it is `SysL.ct`).

* **`ctOff_emptyA`**, **`ctOff_swapA`**, **`ctOff_zombieA`** (the written zombie's slots: in a TCB by placement, in a
  CNode from the replaced CNode / zombie cap's `CtOff`).
* **`offNode_homeA`**: the zombie's home slot is in no IRQ-node CNode (`CtOff`, `1 ≤ n`).
* **`offNode_slotA`**: a slot holding a zombie is in no IRQ-node CNode (`SpecIrqA.slot`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.CnodeDelInvA
import Fl4ProofsA64.P3.SpecFrA
import Fl4ProofsA64.P3.JointA
import Fl4ProofsA64.P1.MdbCtOff

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {OS : Set U64} {th : TypedHeapA} {s r : S} {σ σ' : State Unit} {G G' : MdbGhostA}

variable (st) in
/-- `CtOff` across a step that keeps the state-block base and every slot's cap. -/
theorem ctOff_sameA (h : CtOff st (L.ksb s) OS s) (hk : L.ksb r = L.ksb s)
    (k : ∀ y ∈ OS, capA st r y = capA st s y) : CtOff st (L.ksb r) OS r := fun y hy => by
  rw [hk, k y hy]; exact h y hy

theorem ctOff_emptyA {x : U64} (h : CtOff st (L.ksb s) OS s) (hk : L.ksb r = L.ksb s) (h0 : capA st r x = .Null)
    (hcap : ∀ y ∈ OS, y ≠ x → capA st r y = capA st s y) : CtOff st (L.ksb r) OS r := fun y hy => by
  rw [hk]
  by_cases e : y = x
  · subst e; rw [h0]; exact CtOffP.null _
  · rw [hcap y hy e]; exact h y hy

theorem ctOff_swapA {x p : U64} (h : CtOff st (L.ksb s) OS s) (hk : L.ksb r = L.ksb s) (hx : x ∈ OS) (hp : p ∈ OS)
    (hcap : ∀ y ∈ OS, capA st r y = if y = x then capA st s p else if y = p then capA st s x else capA st s y) :
    CtOff st (L.ksb r) OS r := fun y hy => by
  rw [hk, hcap y hy]
  split_ifs
  · exact h p hp
  · exact h x hx
  · exact h y hy

/-- No slot of a TCB of `th` is an IRQ-node slot. -/
theorem tcb_slot_off_nodeA {kb q i : U64} (P : PlaceA th kb) (hq : th q = some .tcb) (hi : i.val < tcbSlotsA) :
    ¬ IslN kb (slotIdx q i) := by
  rintro ⟨a, ha, e⟩
  have hf := P.fit q _ hq
  simp only [ObjKindA.size] at hf
  have hi7 : i.val < 7 := hi
  have hv : (slotIdx q i).val = q.val + 32 * i.val := by
    unfold slotIdx
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
  have hn := P.irq a ha
  rw [← e] at hn
  by_cases eq : slotIdx q i = q
  · rw [eq, hq] at hn; cases hn
  · rcases P.apart _ _ _ _ hn hq eq with h | h
    · simp only [ObjKindA.size] at h; omega
    · simp only [ObjKindA.size] at h; omega

/-- **`CtOff` across the zombie write** at `x`. -/
theorem ctOff_zombieA {x q zt n : U64} (h : CtOff st (L.ksb s) OS s) (hk : L.ksb r = L.ksb s)
    (P : PlaceA th (L.ksb s)) (hx : x ∈ OS) (new : capA st r x = .Zombie q zt n)
    (z : ZOKA th q zt n) (cv : CapValidA th (capA st s x))
    (same : ∀ p' zt' n', capA st s x = .Zombie p' zt' n' → p' = q ∧ zt' = zt ∧ n.val ≤ n'.val)
    (old : ¬ IsZombieA (capA st s x) →
      (∃ t, capA st s x = .Thread t) ∨ ∃ q rb gs g, capA st s x = .CNode q rb gs g)
    (cov : ¬ IsZombieA (capA st s x) → ptrA (capA st r x) = ptrA (capA st s x))
    (hcap : ∀ y ∈ OS, y ≠ x → capA st r y = capA st s y) : CtOff st (L.ksb r) OS r := fun y hy => by
  rw [hk]
  by_cases e : y = x
  swap
  · rw [hcap y hy e]; exact h y hy
  subst e
  rw [new]
  refine ⟨fun _ _ _ _ e' => (by cases e'), fun p t k e' i hi => ?_⟩
  injection e' with e1 e2 e3
  subst e1 e2 e3
  rcases z with ⟨-, hq, hn⟩ | ⟨-, hq, hn⟩
  · exact tcb_slot_off_nodeA P hq (Nat.lt_of_lt_of_le hi hn)
  by_cases hz : IsZombieA (capA st s y)
  · obtain ⟨p', zt', n', ez⟩ := hz
    obtain ⟨e1, -, le⟩ := same p' zt' n' ez
    have := h y hy
    rw [ez, e1] at this
    exact this.2 _ _ _ rfl i (Nat.lt_of_lt_of_le hi le)
  have c := cov hz
  rw [new] at c
  have co := h y hy
  rcases old hz with ⟨t', et⟩ | ⟨q', rb, gs, g, et⟩
  · rw [et] at c cv
    have eq : q = t' := by
      have a : ptrA (.Zombie q zt n) = q :=
        ok_inj_ff ((ptrA_eq _).symm.trans (by first | rfl | simp [capability.Cap.ptr]))
      have b : ptrA (.Thread t') = t' :=
        ok_inj_ff ((ptrA_eq _).symm.trans (by first | rfl | simp [capability.Cap.ptr]))
      exact a.symm.trans (c.trans b)
    subst eq
    have : th q = some .tcb := cv
    rw [hq] at this; cases this
  · rw [et] at c cv co
    have eq : q = q' := by
      have a : ptrA (.Zombie q zt n) = q :=
        ok_inj_ff ((ptrA_eq _).symm.trans (by first | rfl | simp [capability.Cap.ptr]))
      have b : ptrA (.CNode q' rb gs g) = q' :=
        ok_inj_ff ((ptrA_eq _).symm.trans (by first | rfl | simp [capability.Cap.ptr]))
      exact a.symm.trans (c.trans b)
    subst eq
    have hr : th q = some (.cnode rb.val) := cv.1
    have ez : zt.val = rb.val := by
      rw [hq] at hr; injection hr with hr; injection hr
    have hf := P.fit q _ hq
    simp only [ObjKindA.size] at hf
    have hlt : rb.val < 64 := by
      by_contra hc
      have : 2 ^ 64 < 2 ^ (zt.val + 5) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    refine co.1 _ _ _ _ rfl i ?_
    rw [Nat.mod_eq_of_lt hlt, ← ez]
    exact Nat.lt_of_lt_of_le hi hn

/-! ## The IRQ node off the swapped slots -/

/-- **The zombie's home slot is in no IRQ-node CNode.** -/
theorem offNode_homeA {kb p zt n : U64} {mem : U64 → U64} (I : IrqRelA mem kb σ)
    (h : CtOffP kb (.Zombie p zt n)) (hn : 1 ≤ n.val) : OffNodeA σ.interruptIrqNode (specPtr p) := by
  intro irq hirq e
  have hi : irq.toNat < 5376 := hirq
  have hv : (⟨BitVec.ofNat 64 irq.toNat⟩ : U64).val = irq.toNat := by
    show (BitVec.ofNat 64 irq.toNat).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hb : (BitVec.ofNat 13 (⟨BitVec.ofNat 64 irq.toNat⟩ : U64).val) = irq := by
    rw [hv]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hnode := I.node ⟨BitVec.ofNat 64 irq.toNat⟩ (by rw [hv]; exact hi)
  rw [hb] at hnode
  have ep := specPtr_inj (e.trans hnode)
  have h0 : slotIdx p 0#u64 = p := by
    unfold slotIdx
    apply UScalar.eq_of_val_eq
    have := p.hBounds
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    all_goals (simp [U64.numBits] at this; try omega)
  refine h.2 _ _ _ rfl 0#u64 (by have e0 : (0#u64 : U64).val = 0 := rfl; omega) ?_
  rw [h0]
  exact ⟨_, by rw [hv]; exact hi, ep⟩

/-- **A slot holding a zombie is in no IRQ-node CNode** (`SpecIrqA.slot`). -/
theorem offNode_slotA {kb p zt n : U64} {sl : CslotPtr} (P : PlaceA th kb) (R : StateRelA th (L.mem s) σ)
    (I : IrqRelA (L.mem s) kb σ) (J : SpecIrqA σ) (hA : AbsSlotA th sl)
    (hz : capA st s (cslotAddrA sl) = .Zombie p zt n) : OffNodeA σ.interruptIrqNode sl.1 := by
  intro irq hirq e
  have hi : irq.toNat < 5376 := hirq
  have hv : (⟨BitVec.ofNat 64 irq.toNat⟩ : U64).val = irq.toNat := by
    show (BitVec.ofNat 64 irq.toNat).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hb : (BitVec.ofNat 13 (⟨BitVec.ofNat 64 irq.toNat⟩ : U64).val) = irq := by
    rw [hv]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hnode := I.node ⟨BitVec.ofNat 64 irq.toNat⟩ (by rw [hv]; exact hi)
  rw [hb] at hnode
  have hth := P.irq ⟨BitVec.ofNat 64 irq.toNat⟩ (by rw [hv]; exact hi)
  obtain ⟨q, eq, hq⟩ := hA
  have eqq : q = irqSlotA kb ⟨BitVec.ofNat 64 irq.toNat⟩ := specPtr_inj (eq.symm.trans (e.trans hnode))
  rw [← eqq] at hth
  have hlen : sl.2.length = 0 := by
    rcases hq with hq | ⟨hq, -⟩
    · rw [hth] at hq
      injection hq with hq; injection hq with hq; exact hq.symm
    · rw [hth] at hq; cases hq
  obtain ⟨cs, hk, -, hs⟩ := R.cnode q 0 hth
  obtain ⟨ac, hac, hr⟩ := hs sl.2 hlen
  have ha : slotAddrA (specPtr q) (Fl4SpecA64.ofBl sl.2) = cslotAddrA sl := by unfold cslotAddrA; rw [eq]
  rw [ha, capAtA_eq (st := st), hz] at hr
  have eac : ac = .zombie (specPtr p) (zombieBitsA zt) n.val := by
    rcases hr.2.eq_or_pt with h | ⟨_, _, _, h⟩
    · exact h
    · have h2 := hr.2
      rw [h] at h2
      cases h2
  have hk' : σ.kheap (σ.interruptIrqNode irq) = some (.cnode 0 cs) := by rw [← e, eq]; exact hk
  rcases J.slot irq hirq _ sl.2 ac hk' hac with h | ⟨_, _, _, h⟩ <;> rw [eac] at h <;> cases h

end

end

end Fl4ProofsA64.P3
