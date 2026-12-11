import Fl4ProofsA64.P3.S1aRunRead

/-!
P3 (aarch64, W36 slot 2): **`lookup_extra_caps` with three extra caps** (main-line steps 4 and 5: `hex`, `hexv` of the entries).
**`rc_extra3`**: if the three cptr words of the IPC buffer resolve to the slots `sa0 sa1 sa2`, the lookup returns exactly these three.

Premises: hypotheses only. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

local notation "wa" => core.num.U64.wrapping_add

theorem rc_extra3 {S : Type _} (st : machine.Store S) (s : S) {c buf bc cp0 cp1 cp2 sa0 sa1 sa2 b0 b1 b2 : U64}
    {info : msginfo.MessageInfo} (h3 : info.extra_caps = 3#u64) (hbuf : buf ≠ 0#u64) (hbc : msg.BUF_CAPS = ok bc)
    (g0 : msg.buf_get st s buf (wa bc 0#u64) = ok cp0) (g1 : msg.buf_get st s buf (wa bc 1#u64) = ok cp1)
    (g2 : msg.buf_get st s buf (wa bc 2#u64) = ok cp2)
    (l0 : cspace.lookup_slot st s c cp0 = ok (.Ok { slot := sa0, bits_left := b0 }))
    (l1 : cspace.lookup_slot st s c cp1 = ok (.Ok { slot := sa1, bits_left := b1 }))
    (l2 : cspace.lookup_slot st s c cp2 = ok (.Ok { slot := sa2, bits_left := b2 })) :
    ∃ ex : Aeneas.Std.Array obj.Slot 3#usize,
      ipc.lookup_extra_caps st s c buf info = ok (.Ok ex) ∧ ex.val = [sa0, sa1, sa2] := by
  have step : ∀ (caps : Aeneas.Std.Array obj.Slot 3#usize) (i j cp sa bl : U64), i.val < 3 → j.val = i.val + 1 →
      msg.buf_get st s buf (wa bc i) = ok cp → cspace.lookup_slot st s c cp = ok (.Ok { slot := sa, bits_left := bl }) →
      ipc.lookup_extra_caps_loop.body st s c buf 3#u64 caps i =
        ok (ControlFlow.cont (caps.set (UScalar.cast .Usize i) sa, j)) := by
    intro caps i j cp sa bl hi hj g l
    have u : Array.update caps (UScalar.cast .Usize i) sa = ok (caps.set (UScalar.cast .Usize i) sa) := by
      obtain ⟨a', ha', ha'v⟩ := spec_ex (Aeneas.Std.Array.update_spec caps (UScalar.cast .Usize i) sa
        (by have hl : caps.val.length = 3 := by simp
            rw [cast_us3 i hi]; simp [Aeneas.Std.Array.length, hl]; omega))
      rw [ha', ha'v]
    have a : i + 1#u64 = ok j := by
      obtain ⟨i4, h4e, h4v⟩ := spec_ex (U64.add_spec (x := i) (y := 1#u64) (by scalar_tac))
      have h4 : i4.val = i.val + 1 := by simpa using h4v
      rw [h4e]; exact congrArg ok (UScalar.eq_of_val_eq (by rw [h4, hj]))
    have hi3 : i < 3#u64 := by scalar_tac
    unfold ipc.lookup_extra_caps_loop.body
    simp only [hi3, ↓reduceIte, hbc, bind_ok, lift, g, l, u, a]
  have stop : ∀ caps, ipc.lookup_extra_caps_loop.body st s c buf 3#u64 caps 3#u64 = ok (ControlFlow.done (.Ok caps)) := by -- audit:sat-ok proved here (a local fact, not a premise)
    intro caps
    unfold ipc.lookup_extra_caps_loop.body
    rw [if_neg (by simp)]
  refine ⟨((ipc.NO_EXTRA_CAPS.set (UScalar.cast .Usize 0#u64) sa0).set (UScalar.cast .Usize 1#u64) sa1).set
    (UScalar.cast .Usize 2#u64) sa2, ?_, ?_⟩
  · unfold ipc.lookup_extra_caps
    rw [if_neg hbuf, h3]
    unfold ipc.lookup_extra_caps_loop
    rw [loop.eq_def]; simp only [step _ 0#u64 1#u64 cp0 sa0 b0 (by simp) (by simp) g0 l0, bind_ok]
    rw [loop.eq_def]; simp only [step _ 1#u64 2#u64 cp1 sa1 b1 (by simp) (by simp) g1 l1, bind_ok]
    rw [loop.eq_def]; simp only [step _ 2#u64 3#u64 cp2 sa2 b2 (by simp) (by simp) g2 l2, bind_ok]
    rw [loop.eq_def]; simp only [stop, bind_ok]
  · rw [Aeneas.Std.Array.set_val_eq, Aeneas.Std.Array.set_val_eq, Aeneas.Std.Array.set_val_eq,
      cast_us3 0#u64 (by simp), cast_us3 1#u64 (by simp), cast_us3 2#u64 (by simp)]
    simp [ipc.NO_EXTRA_CAPS, Aeneas.Std.Array.make]

end Fl4ProofsA64.P3
