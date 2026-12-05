/-
P3 (aarch64, A64-P3 Untyped W3, closure item D): **the typed heap after a Retype** (contract §3: `cnode us`, `tcb`,
`other (2^bits)` for every other RAM object), and its `Z.th` split (lead 01:24Z).

* `utRtThA`: `th` with the RAM retype's new bases at their kinds (`utKindA`); an untyped or device retype adds none.
* `utRtTh_splitA` (the split), `utRtTh_oldA` / `utRtTh_growA` (old entries kept), `utRtTh_posA` (**D**:
  `JStage3A.thPos`).
* `utRtTh_tcbA` (`thT`'s split), `utRtTh_ipcA` (new notifications, endpoints and replies are `other 64 / 16 / 32`).
* `utRtTh_placeA`: `PlaceA` is kept.
* `utEnd_thDisjA`: every old entry is off the new objects' window, from `ObjAllocA` at the creation's start.

No named premise. New definitions and theorems only.
-/
import Fl4ProofsA64.P3.UtRtEndA
import Fl4ProofsA64.P3.UtDecodeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

/-- The typed-heap kind of a new object of A64 type number `nt`. -/
def utKindA (nt us : U64) : ObjKindA :=
  if nt.val = 1 then .tcb else if nt.val = 4 then .cnode us.val else .other (2 ^ (zA nt.val us).val)

/-- The new objects' bases in the typed heap: a RAM retype of a type other than untyped, SchedContext (an SC is no
object of `th`: `ScPlacedA.out` keeps every SC off `th`) and the translation tables and roots (types 8, 11, 13, 14:
`TabOffA.obj` and `ExtTabOffA` keep every table off `th`). -/
def UtNewA (dev : Bool) (nt us aligned : U64) (win : Nat) (p : U64) : Prop :=
  dev = false ∧ nt.val ≠ 0 ∧ (nt.val ≠ 5 ∧ nt.val ≠ 8 ∧ nt.val ≠ 11 ∧ nt.val ≠ 13 ∧ nt.val ≠ 14) ∧
    ∃ j < win, p = bjA aligned (zA nt.val us) j

/-- **The typed heap after the creation.** -/
def utRtThA (th : TypedHeapA) (dev : Bool) (nt us aligned : U64) (win : Nat) : TypedHeapA := fun p =>
  if UtNewA dev nt us aligned win p then some (utKindA nt us) else th p

section
variable {th : TypedHeapA} {dev : Bool} {nt us aligned : U64} {win : Nat}

theorem utRtTh_splitA {p : U64} {k : ObjKindA} (h : utRtThA th dev nt us aligned win p = some k) :
    (¬ UtNewA dev nt us aligned win p ∧ th p = some k) ∨
      (UtNewA dev nt us aligned win p ∧ k = utKindA nt us) := by
  unfold utRtThA at h
  split_ifs at h with c
  · exact Or.inr ⟨c, (Option.some.inj h).symm⟩
  · exact Or.inl ⟨c, h⟩

theorem utRtTh_oldA {p : U64} (h : ¬ UtNewA dev nt us aligned win p) :
    utRtThA th dev nt us aligned win p = th p := ite_eq_right h

theorem utRtTh_newA {p : U64} (h : UtNewA dev nt us aligned win p) :
    utRtThA th dev nt us aligned win p = some (utKindA nt us) := ite_eq_left h

theorem utRtTh_growA (hfree : ∀ p, UtNewA dev nt us aligned win p → th p = none) {p : U64} {k : ObjKindA}
    (h : th p = some k) : utRtThA th dev nt us aligned win p = some k := by
  rw [utRtTh_oldA (fun c => by rw [hfree p c] at h; cases h)]; exact h

/-- **D**: no `other` object of the new typed heap is empty. -/
theorem utRtTh_posA (h : ∀ p z, th p = some (.other z) → 0 < z) :
    ∀ p z, utRtThA th dev nt us aligned win p = some (.other z) → 0 < z := fun p z hz => by
  rcases utRtTh_splitA hz with ⟨-, k⟩ | ⟨-, k⟩
  · exact h p z k
  · unfold utKindA at k
    split_ifs at k
    cases k
    exact Nat.two_pow_pos _

/-- `thT`'s split: the TCBs are the old ones and, for a RAM TCB retype, the new ones. -/
theorem utRtTh_tcbA {T : Set U64} (h : ∀ t, th t = some .tcb ↔ t ∈ T)
    (hfree : ∀ p, UtNewA dev nt us aligned win p → th p = none) (t : U64) :
    utRtThA th dev nt us aligned win t = some .tcb ↔
      t ∈ T ∨ (UtNewA dev nt us aligned win t ∧ nt.val = 1) := by
  by_cases c : UtNewA dev nt us aligned win t
  · rw [utRtTh_newA c]
    have nt' : t ∉ T := fun m => by rw [← h t, hfree t c] at m; cases m
    unfold utKindA
    split_ifs with h1 h4
    · exact ⟨fun _ => Or.inr ⟨c, h1⟩, fun _ => rfl⟩
    · exact ⟨fun e => (by cases e), fun m => m.elim (fun m => absurd m nt') (fun m => absurd m.2 h1)⟩
    · exact ⟨fun e => (by cases e), fun m => m.elim (fun m => absurd m nt') (fun m => absurd m.2 h1)⟩
  · rw [utRtTh_oldA c, h]
    exact ⟨Or.inl, fun m => m.elim id (fun m => absurd m.1 c)⟩

/-- The IPC objects' kinds: notification 64, endpoint 16, reply 32 bytes. -/
theorem utRtTh_ipcA {p : U64} (c : UtNewA dev nt us aligned win p) :
    (nt.val = 3 → utRtThA th dev nt us aligned win p = some (.other 64)) ∧
      (nt.val = 2 → utRtThA th dev nt us aligned win p = some (.other 16)) ∧
      (nt.val = 6 → utRtThA th dev nt us aligned win p = some (.other 32)) := by
  rw [utRtTh_newA c]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [utKindA, zA, h]

/-- A new object's size is `2 ^ zA`. -/
theorem utKind_sizeA (hn : nt.val < 15) (_ : nt.val ≠ 0) (hus : us.val < 64) :
    (utKindA nt us).size = 2 ^ (zA nt.val us).val := by
  unfold utKindA
  split_ifs with h1 h4
  · simp [ObjKindA.size, zA, h1]
  · have e : (zA nt.val us).val = us.val + 5 := by
      rw [zA_valA nt us hn hus]; simp [zOfA, h4, Nat.add_comm]
    simp [ObjKindA.size, e]
  · rfl

/-- **`PlaceA` is kept**: the new objects are aligned, fit, are off every old object and the kernel-state block, and
none is at address 0. -/
theorem utRtTh_placeA {ksb : U64} (P : PlaceA th ksb) (hn : nt.val < 15) (hus : us.val < 64)
    (hal : aligned.val % 2 ^ (zA nt.val us).val = 0) (hnz : 0 < aligned.val)
    (hfit : aligned.val + win * 2 ^ (zA nt.val us).val ≤ 2 ^ 64)
    (hks : ksb.val + ksSizeA ≤ aligned.val ∨ aligned.val + win * 2 ^ (zA nt.val us).val ≤ ksb.val)
    (hlt : ∀ j, j < win → aligned.val + j * 2 ^ (zA nt.val us).val < 2 ^ 64)
    (hdisj : ∀ p k, th p = some k →
      p.val + k.size ≤ aligned.val ∨ aligned.val + win * 2 ^ (zA nt.val us).val ≤ p.val)
    (hpos : ∀ p k, th p = some k → 0 < k.size) :
    PlaceA (utRtThA th dev nt us aligned win) ksb := by
  have hX : 0 < 2 ^ (zA nt.val us).val := Nat.two_pow_pos _
  have nw : ∀ p, UtNewA dev nt us aligned win p → (utKindA nt us).size = 2 ^ (zA nt.val us).val ∧
      ∃ j < win, p.val = aligned.val + j * 2 ^ (zA nt.val us).val ∧
        aligned.val + j * 2 ^ (zA nt.val us).val + 2 ^ (zA nt.val us).val ≤
          aligned.val + win * 2 ^ (zA nt.val us).val := by
    rintro p ⟨-, h0, -, j, hj, rfl⟩
    have h1 : j * 2 ^ (zA nt.val us).val + 2 ^ (zA nt.val us).val ≤ win * 2 ^ (zA nt.val us).val := by
      have := Nat.mul_le_mul_right (2 ^ (zA nt.val us).val) (Nat.succ_le_of_lt hj)
      rwa [Nat.succ_mul] at this
    exact ⟨utKind_sizeA hn h0 hus, j, hj, bjA_val (hlt j hj), by omega⟩
  have old : ∀ p k, ¬ UtNewA dev nt us aligned win p → utRtThA th dev nt us aligned win p = some k →
      th p = some k := fun p k c h => by rwa [utRtTh_oldA c] at h
  refine ⟨fun p k h => ?_, fun p k h => ?_, fun p q kp kq hp hq hne => ?_, fun p k h hirq => ?_,
    fun i hi => ?_, fun p k h => ?_⟩
  · rcases utRtTh_splitA h with ⟨-, o⟩ | ⟨c, rfl⟩
    · exact P.align p k o
    · obtain ⟨es, j, -, ev, -⟩ := nw p c
      rw [es, ev, Nat.add_mul_mod_self_right]; exact hal
  · rcases utRtTh_splitA h with ⟨-, o⟩ | ⟨c, rfl⟩
    · exact P.fit p k o
    · obtain ⟨es, j, -, ev, hle⟩ := nw p c
      rw [es, ev]; omega
  · rcases utRtTh_splitA hp with ⟨-, op⟩ | ⟨cp, rfl⟩ <;> rcases utRtTh_splitA hq with ⟨-, oq⟩ | ⟨cq, rfl⟩
    · exact P.apart p q kp kq op oq hne
    · obtain ⟨es, j, -, ev, hle⟩ := nw q cq
      have := hpos p kp op
      rw [es, ev]
      rcases hdisj p kp op with d | d <;> omega
    · obtain ⟨es, j, -, ev, hle⟩ := nw p cp
      have := hpos q kq oq
      rw [es, ev]
      rcases hdisj q kq oq with d | d <;> omega
    · obtain ⟨es, j, -, ev, -⟩ := nw p cp
      obtain ⟨-, l, -, ew, -⟩ := nw q cq
      have hjl : j ≠ l := fun e => hne (UScalar.eq_of_val_eq (by rw [ev, ew, e]))
      rw [es, ev, ew]
      rcases Nat.lt_or_ge j l with g | g
      · have := Nat.mul_le_mul_right (2 ^ (zA nt.val us).val) (Nat.succ_le_of_lt g)
        rw [Nat.succ_mul] at this
        omega
      · have := Nat.mul_le_mul_right (2 ^ (zA nt.val us).val) (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne g hjl.symm))
        rw [Nat.succ_mul] at this
        omega
  · rcases utRtTh_splitA h with ⟨-, o⟩ | ⟨c, rfl⟩
    · exact P.ks p k o hirq
    · obtain ⟨es, j, -, ev, hle⟩ := nw p c
      rw [es, ev]
      rcases hks with d | d
      · right; omega
      · left; omega
  · have h := P.irq i hi
    have c : ¬ UtNewA dev nt us aligned win (Fl4ProofsA64.P1.irqSlotA ksb i) := fun c => by
      obtain ⟨-, j, -, ev, hle⟩ := nw _ c
      have := hpos _ _ h
      rcases hdisj _ _ h with d | d <;> omega
    rw [utRtTh_oldA c]; exact h
  · rcases utRtTh_splitA h with ⟨-, o⟩ | ⟨c, rfl⟩
    · exact P.nz p k o
    · obtain ⟨-, j, -, ev, -⟩ := nw p c
      intro e
      rw [e] at ev
      have : (0#u64 : U64).val = 0 := rfl
      omega

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- Every old typed-heap entry is off the new objects' window (`ObjAllocA` at the creation's start: the window lies
in the untyped's free part). -/
theorem utEnd_thDisjA {Z : XSetsA} {H1 : Heap} {OS1 : Set U64} {s1 : S} (ha : ObjAllocA (st := st) Z H1 OS1 s1)
    {slot p sb fi1 aligned : U64} {dev : Bool} (hs : slot ∈ OS1) (hc : capA st s1 slot = .Untyped p sb fi1 dev)
    (hfa : p.val + fi1.val ≤ aligned.val) {w : Nat} (haw : aligned.val + w ≤ p.val + 2 ^ sb.val) :
    ∀ q k, Z.th q = some k → q.val + k.size ≤ aligned.val ∨ aligned.val + w ≤ q.val := by
  intro q k hq
  rcases ha q k.size (Or.inr (Or.inr (Or.inl ⟨k, hq, rfl⟩))) slot hs p sb fi1 dev hc with h | h | ⟨-, h⟩
  · left; omega
  · right; omega
  · left; omega

end

end

end Fl4ProofsA64.P3
