/-
P3 (aarch64, record edit #5): **keeping the record's slot-cap fields** (`zwf`, `fhOK`) across a step that keeps the
caps of every typed slot.
-/
import Fl4ProofsA64.P3.CnodeDelInvA
import Fl4ProofsA64.P3.FinKeepA
import Fl4ProofsA64.P1.MdbEptS
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- A TCB's fault-handler slot, as `slotIdx` and as the spec names it. -/
theorem slotIdx_fhA (t : U64) :
    slotIdx t layout.tcb.SLOT_FAULT_HANDLER = slotAddrA (specPtr t) (BitVec.ofNat 64 3) := by
  rw [slotAddrA_sp]
  apply UScalar.eq_of_val_eq
  have e : layout.tcb.SLOT_FAULT_HANDLER.val = 3 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  rw [slotIdx_valm t _ (by rw [e]; omega), e]
  show _ = (t.bv + BitVec.ofNat 64 3 * 32#64).toNat
  rw [BitVec.toNat_add, show (BitVec.ofNat 64 3 * 32#64).toNat = 96 by decide]
  rfl

theorem isSlot_fhA {th : TypedHeapA} {t : U64} (h : th t = some .tcb) :
    IsSlotA th (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) :=
  ⟨t, Or.inr ⟨h, 3, by unfold tcbSlotsA; omega, slotIdx_fhA t⟩⟩

/-- A TCB's timeout-handler slot, as `slotIdx` and as the spec names it. -/
theorem slotIdx_tmoA (t : U64) :
    slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER = slotAddrA (specPtr t) (BitVec.ofNat 64 4) := by
  rw [slotAddrA_sp]
  apply UScalar.eq_of_val_eq
  have e : layout.tcb.SLOT_TIMEOUT_HANDLER.val = 4 := by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]
  rw [slotIdx_valm t _ (by rw [e]; omega), e]
  show _ = (t.bv + BitVec.ofNat 64 4 * 32#64).toNat
  rw [BitVec.toNat_add, show (BitVec.ofNat 64 4 * 32#64).toNat = 128 by decide]
  rfl

theorem isSlot_tmoA {th : TypedHeapA} {t : U64} (h : th t = some .tcb) :
    IsSlotA th (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) :=
  ⟨t, Or.inr ⟨h, 4, by unfold tcbSlotsA; omega, slotIdx_tmoA t⟩⟩

/-- **(VfhA) A cap that passes Rust `faults::valid_fault_handler`**: `Null`, or an endpoint cap with `send` and
`grant ∨ grant_reply`. -/
def VfhC (c : capability.Cap) : Prop := faults.valid_fault_handler c = ok true

theorem VfhC.null : VfhC .Null := rfl

theorem VfhC.shape {c : capability.Cap} (h : VfhC c) :
    c = .Null ∨ ∃ ep b0 b1 b2 b3 b4, c = .Endpoint ep b0 b1 b2 b3 b4 := by
  cases c <;> simp_all [VfhC, faults.valid_fault_handler]

theorem VfhC.ep {ep b0 : U64} {send recv g gr : Bool}
    (h : send = true ∧ (g = true ∨ gr = true)) : VfhC (.Endpoint ep b0 send recv g gr) := by
  obtain ⟨rfl, h⟩ := h
  unfold VfhC faults.valid_fault_handler
  cases g <;> cases gr <;> simp_all

/-- **`VfhA`** (record field `vfh`): every TCB of `T` holds `Null` or a valid fault-handler endpoint cap
(`send ∧ (grant ∨ grant_reply)`) in its fault-handler slot and in its timeout-handler slot. Rust checks
`valid_fault_handler` only at install time (`tcb.rs`); `send_fault_ipc` / `handle_timeout` rely on it.
For the timeout-handler slot this is stronger than what Rust's `valid_timeout_handler` asks (only an endpoint cap):
installation enforces the stronger check (`tcb.rs:654`), and it is proved here, not assumed. -/
def VfhA (st : machine.Store S) [L : LawfulStore st] (T : Set U64) (s : S) : Prop :=
  ∀ t ∈ T, VfhC (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) ∧
    VfhC (capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER))

theorem VfhA.keepW {T : Set U64} {th : TypedHeapA} {s s' : S} (h : VfhA st T s)
    (hT : ∀ t ∈ T, th t = some .tcb) (e : ∀ y, IsSlotA th y → capA st s' y = capA st s y) : VfhA st T s' :=
  fun t ht => by
    rw [e _ (isSlot_fhA (hT t ht)), e _ (isSlot_tmoA (hT t ht))]
    exact h t ht

theorem VfhA.mono {T T' : Set U64} {s : S} (h : VfhA st T s) (sub : T' ⊆ T) : VfhA st T' s :=
  fun t ht => h t (sub ht)

/-- **`VfhA` across a step that keeps every `Null` / endpoint cap of an `OS` slot** (a `CapsMapA`-style forward map). -/
theorem VfhA.of_fwd {T : Set U64} {th : TypedHeapA} {OS : Set U64} {s s' : S} (h : VfhA st T s)
    (hT : ∀ t ∈ T, th t = some .tcb) (sub : ∀ y, IsSlotA th y → y ∈ OS)
    (fwd : ∀ y ∈ OS, ∀ c : capability.Cap, (c = .Null ∨ ∃ ep b0 b1 b2 b3 b4, c = .Endpoint ep b0 b1 b2 b3 b4) →
      capA st s y = c → capA st s' y = c) : VfhA st T s' := fun t ht => by
  have key : ∀ y ∈ OS, VfhC (capA st s y) → VfhC (capA st s' y) := fun y hy hv => by
    rw [fwd y hy _ hv.shape rfl]; exact hv
  exact ⟨key _ (sub _ (isSlot_fhA (hT t ht))) (h t ht).1, key _ (sub _ (isSlot_tmoA (hT t ht))) (h t ht).2⟩

/-- A TCB set whose two handler slots are `Null`. -/
theorem VfhA.of_null {T : Set U64} {s : S}
    (h : ∀ t ∈ T, capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) = .Null ∧
      capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) = .Null) : VfhA st T s :=
  fun t ht => by rw [(h t ht).1, (h t ht).2]; exact ⟨VfhC.null, VfhC.null⟩

/-- **A slot written with a non-handler cap is no handler slot.** -/
theorem VfhA.ne_slot {T : Set U64} {s : S} (h : VfhA st T s) {y : U64} (c : ¬ VfhC (capA st s y)) :
    ∀ t ∈ T, y ≠ slotIdx t layout.tcb.SLOT_FAULT_HANDLER ∧ y ≠ slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER :=
  fun t ht => ⟨fun e => c (e ▸ (h t ht).1), fun e => c (e ▸ (h t ht).2)⟩

/-- The two handler slots of different TCBs, or of one TCB, are distinct slots from a slot `y` of another index
(used by the install writers). -/
theorem VfhA.set_other {T : Set U64} {th : TypedHeapA} {s s' : S} (h : VfhA st T s)
    (hT : ∀ t ∈ T, th t = some .tcb) {y : U64}
    (e : ∀ x, IsSlotA th x → x ≠ y → capA st s' x = capA st s x)
    (nf : ∀ t ∈ T, slotIdx t layout.tcb.SLOT_FAULT_HANDLER = y →
      VfhC (capA st s' y))
    (nt : ∀ t ∈ T, slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER = y → VfhC (capA st s' y)) : VfhA st T s' :=
  fun t ht => by
    refine ⟨?_, ?_⟩
    · by_cases hy : slotIdx t layout.tcb.SLOT_FAULT_HANDLER = y
      · rw [hy]; exact nf t ht hy
      · rw [e _ (isSlot_fhA (hT t ht)) hy]; exact (h t ht).1
    · by_cases hy : slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER = y
      · rw [hy]; exact nt t ht hy
      · rw [e _ (isSlot_tmoA (hT t ht)) hy]; exact (h t ht).2

theorem DelInvA.keepW {th : TypedHeapA} {s s' : S} (h : DelInvA st th s)
    (e : ∀ y, IsSlotA th y → capA st s' y = capA st s y) : DelInvA st th s' :=
  fun y hy p zt n hc => h y hy p zt n (by rw [← e y hy]; exact hc)

end

end Fl4ProofsA64.P3
