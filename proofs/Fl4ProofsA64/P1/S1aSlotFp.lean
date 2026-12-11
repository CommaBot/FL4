import Fl4ProofsA64.P1.S1aInsFoot
import Fl4ProofsA64.P1.QueueDelFin

/-!
P1 (aarch64, Wave 36 slot 5): **the exact words the CDT slot setters write** (`obj.Slot.set_cap / set_prev / set_next / set_next_flags`), as `WritesIn` of one or two words — the exact-footprint twins of the `.capw` lemmas (`QueueDelFin` / `QueueSlots7`), whose coarse `CapW` frame they imply for cap slots.

* `set_cap.fp`: `{x, x+8}`; `set_prev.fp`: `{x+16}`; `set_next.fp`, `set_next_flags.fp`: `{x+24}`.
Premises: the slot address is aligned. No [S]/[J]/[W]. Not covered: values (`S1aCfgTVal`). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

theorem slot_wr_fp {s : S} {x o v : U64} (hx : Aligned x) (ho : o.val % 8 = 0) :
    st.write s (wa x o) v ⦃ s' => WritesIn st s s' (fun b => b = wa x o) ⦄ :=
  WP.spec_mono (LawfulStore.write_spec _ _ _) fun s' e => by subst e; exact writesIn_wr (al_wa hx ho)

theorem obj.Slot.set_cap.fp {s : S} {x : U64} {c : capability.Cap} (hx : Aligned x) :
    obj.Slot.set_cap st x s c ⦃ s' => WritesIn st s s' (fun b => b = x ∨ b = wa x 8#u64) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold obj.Slot.set_cap
  refine WP.spec_bind (P0.capability.Cap.encode.p0 c) ?_
  rintro ⟨w0, w1⟩ -
  try simp only [uncurry_apply_pair]
  refine WP.spec_bind (LawfulStore.write_spec s x w0) fun s1 e1 => ?_
  subst e1
  simp only [lift, bind_ok]
  refine WP.spec_mono (LawfulStore.write_spec _ _ w1) fun s2 e2 => ?_
  subst e2
  exact ((writesIn_wr hx).trans (writesIn_wr (al_wa hx (k := 8#u64) (by simp)))).mono fun b hb => hb

theorem obj.Slot.set_prev.fp {s : S} {x n : U64} (hx : Aligned x) :
    obj.Slot.set_prev st x s n ⦃ s' => WritesIn st s s' (fun b => b = wa x 16#u64) ⦄ := by
  have e : layout.cte.PREV = 16#u64 := by simp [layout.cte.PREV]
  unfold obj.Slot.set_prev
  simp only [lift, bind_ok, e]
  exact slot_wr_fp hx (by simp)

theorem obj.Slot.set_next.fp {s : S} {x n : U64} (hx : Aligned x) :
    obj.Slot.set_next st x s n ⦃ s' => WritesIn st s s' (fun b => b = wa x 24#u64) ⦄ := by
  have e : layout.cte.NEXT = 24#u64 := by simp [layout.cte.NEXT]
  unfold obj.Slot.set_next obj.Slot.next_word
  simp only [lift, bind_ok, e]
  refine WP.spec_bind (LawfulStore.read_spec _ _) fun w _ => ?_
  exact slot_wr_fp hx (by simp)

theorem obj.Slot.set_next_flags.fp {s : S} {x n : U64} {r f : Bool} (hx : Aligned x) :
    obj.Slot.set_next_flags st x s n r f ⦃ s' => WritesIn st s s' (fun b => b = wa x 24#u64) ⦄ := by
  have e : layout.cte.NEXT = 24#u64 := by simp [layout.cte.NEXT]
  unfold obj.Slot.set_next_flags obj.Slot.next_word
  simp only [lift, bind_ok, e]
  refine WP.spec_bind (LawfulStore.read_spec _ _) fun w _ => ?_
  refine WP.spec_bind P0.Consts.obj.MDB_REVOCABLE.spec fun i1 _ => ?_
  refine WP.spec_bind P0.Consts.obj.MDB_FIRST_BADGED.spec fun i3 _ => ?_
  refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun _ _ => ?_
  refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun _ _ => ?_
  exact slot_wr_fp hx (by simp)

end

end Fl4ProofsA64.P1.W7.R.ST
