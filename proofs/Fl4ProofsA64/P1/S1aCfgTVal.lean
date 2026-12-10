import Fl4ProofsA64.P1.S1aSspVal
import Fl4ProofsA64.P3.InsertA
import Fl4ProofsA64.P1.S1aEntryW22S5TmoOk

/-!
P1 (aarch64, Wave 36 slot 5): **`TCBConfigure`, the success path as values** (store-generic), part 1: **`cdt.insert_with_cap` as a chain of writes** (`cdt.insert_with_cap.val`).

For a source slot `src` holding a non-`Untyped` cap `c` with no CDT successor (`next = 0`), inserted unchanged (`new_cap = src_cap = c`, not revocable: `is_cap_revocable_eqA`) into the slot `dest`:
`set_untyped_cap_as_full` is the identity, and the slot's words after are
`dest`: cap words `encode c`, `PREV := src`, `NEXT := (old NEXT word) with its pointer / revocable / first-badged bits cleared`; `src`: `NEXT := (old NEXT word with the pointer bits replaced by dest)`.

Premises: hypotheses only (the reads of `src`: cap, `next = 0`; `encode c = (w0, w1)`). No [S]/[J]/[W]. Not covered: an `Untyped` source (`set_untyped_cap_as_full`), a revocable insert, a source with a successor (the extra `prev` write). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

/-- The slot words (`Slot::set_cap` / `set_prev` / `set_next`, `next_word`) as writes and reads. -/
theorem obj.Slot.set_cap.val (s : S) (self w0 w1 : U64) {c : capability.Cap} (hE : capability.Cap.encode c = ok (w0, w1)) :
    obj.Slot.set_cap st self s c = ok (L.wr (L.wr s self w0) (wa self 8#u64) w1) := by
  unfold obj.Slot.set_cap
  rw [hE]
  simp only [bind_ok, lift, L.write_eq]
  rfl

theorem obj.Slot.set_prev.val (s : S) (self p : U64) :
    obj.Slot.set_prev st self s p = ok (L.wr s (wa self 16#u64) p) := by
  have e : layout.cte.PREV = 16#u64 := by simp [layout.cte.PREV]
  unfold obj.Slot.set_prev
  simp only [bind_ok, lift, L.write_eq, e]

theorem obj.Slot.next_word.val (s : S) (self : U64) : obj.Slot.next_word st self s = ok (L.mem s (wa self 24#u64)) := by
  have e : layout.cte.NEXT = 24#u64 := by simp [layout.cte.NEXT]
  unfold obj.Slot.next_word
  simp only [bind_ok, lift, L.read_eq, e]

theorem obj.Slot.set_next.val (s : S) (self n : U64) :
    obj.Slot.set_next st self s n = ok (L.wr s (wa self 24#u64)
      ((L.mem s (wa self 24#u64) &&& ~~~ 281474976710655#u64) ||| (n &&& 281474976710655#u64))) := by
  have e : layout.cte.NEXT = 24#u64 := by simp [layout.cte.NEXT]
  have m : obj.MDB_PTR_MASK = 281474976710655#u64 := by simp [obj.MDB_PTR_MASK]
  unfold obj.Slot.set_next
  simp only [obj.Slot.next_word.val, bind_ok, lift, L.write_eq, e, m]

/-- `set_next_flags` with neither flag: the pointer and flag bits of the `NEXT` word are replaced by `n`. -/
theorem obj.Slot.set_next_flags.val0 (s : S) (self n : U64) :
    obj.Slot.set_next_flags st self s n false false = ok (L.wr s (wa self 24#u64)
      ((L.mem s (wa self 24#u64) &&& ~~~ (281474976710655#u64 ||| 281474976710656#u64 ||| 562949953421312#u64)) |||
        (n &&& 281474976710655#u64))) := by
  have e : layout.cte.NEXT = 24#u64 := by simp [layout.cte.NEXT]
  have m : obj.MDB_PTR_MASK = 281474976710655#u64 := by simp [obj.MDB_PTR_MASK]
  have r : obj.MDB_REVOCABLE = ok 281474976710656#u64 := by unfold obj.MDB_REVOCABLE; rfl
  have f : obj.MDB_FIRST_BADGED = ok 562949953421312#u64 := by unfold obj.MDB_FIRST_BADGED; rfl
  unfold obj.Slot.set_next_flags
  have z : ∀ x : U64, x ||| 0#u64 = x := fun x => by
    apply UScalar.eq_of_val_eq; rw [UScalar.val_or]; simp
  simp only [obj.Slot.next_word.val, bind_ok, lift, L.write_eq, e, m, r, f, Bool.false_eq_true, ↓reduceIte, z]

set_option maxHeartbeats 2000000 in
/-- **`cdt.insert_with_cap` of a non-`Untyped`, non-revocable cap, as writes** (module docstring): `nx` the source's old successor (`next`). -/
theorem cdt.insert_with_cap.val (s : S) {c : capability.Cap} {src dest nx w0 w1 : U64}
    (hfull : cdt.set_untyped_cap_as_full st s c c src = ok s) (hrev : objects.is_cap_revocable c c = ok false)
    (hE : capability.Cap.encode c = ok (w0, w1)) (hnx : obj.sext48 (L.mem s (wa src 24#u64)) = ok nx) :
    cdt.insert_with_cap st s c c src dest =
      ok (let s2 := L.wr (L.wr s dest w0) (wa dest 8#u64) w1
          let s3 := L.wr s2 (wa dest 16#u64) src
          let s4 := L.wr s3 (wa dest 24#u64) ((L.mem s3 (wa dest 24#u64) &&&
            ~~~ (281474976710655#u64 ||| 281474976710656#u64 ||| 562949953421312#u64)) ||| (nx &&& 281474976710655#u64))
          let s5 := L.wr s4 (wa src 24#u64) ((L.mem s4 (wa src 24#u64) &&& ~~~ 281474976710655#u64) |||
            (dest &&& 281474976710655#u64))
          if nx = 0#u64 then s5 else L.wr s5 (wa nx 16#u64) dest) := by
  have nl : obj.Slot.is_null nx = ok (decide (nx = 0#u64)) := rfl
  have nxr : obj.Slot.next st src s = ok nx := by
    unfold obj.Slot.next
    rw [obj.Slot.next_word.val, bind_ok, hnx]
    simp only [bind_ok]
  unfold cdt.insert_with_cap
  simp only [hrev, nxr, hfull, obj.Slot.set_cap.val s dest w0 w1 hE, obj.Slot.set_prev.val, obj.Slot.set_next_flags.val0,
    obj.Slot.set_next.val, nl, bind_ok]
  by_cases h : nx = 0#u64 <;> simp [h]

/-- **A cap is the same object as itself** (`CNode`, `Pml4`, `Thread`). -/
theorem same_object_as.cnode (p r g d : U64) :
    objects.same_object_as (.CNode p r g d) (.CNode p r g d) = ok true := by
  simp [objects.same_object_as, objects.same_region_as]
theorem same_object_as.pml4 (p : U64) (m : Bool) (a : U64) :
    objects.same_object_as (.Pml4 p m a) (.Pml4 p m a) = ok true := by
  simp [objects.same_object_as, objects.same_region_as]
theorem same_object_as.thread (p : U64) :
    objects.same_object_as (.Thread p) (.Thread p) = ok true := by
  simp [objects.same_object_as, objects.same_region_as]

/-- **`still_valid` holds**: the source is non-null and still holds the cap, and the invoked TCB cap is still in place. -/
theorem tcb.still_valid.true (s : S) (target slot src c : U64) {cap : capability.Cap} (hs : src ≠ 0#u64)
    (hcs : obj.Slot.cap st src s = ok cap) (hso : objects.same_object_as cap cap = ok true)
    (hsl : obj.Slot.cap st slot s = ok (.Thread target)) :
    tcb.still_valid st s target slot cap src = ok true := by
  have nul : obj.Slot.is_null src = ok false := by
    unfold obj.Slot.is_null; exact congrArg ok (decide_eq_false hs)
  unfold tcb.still_valid
  simp only [nul, hcs, hso, hsl, same_object_as.thread, bind_ok, Bool.false_eq_true, ↓reduceIte]

end

end Fl4ProofsA64.P1.W7.R.ST
