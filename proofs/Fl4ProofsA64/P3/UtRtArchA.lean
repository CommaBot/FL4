/-
P3 (aarch64, A64-P3 Untyped; lead 10:53:55Z item 2, the `hAR` audit): **FL4's `retype` without a reset returns the
arch state it was given.**

On that path the only arch operations are reads (`vcpu_vgic_vtr`, `vcpu_gic_version`, `vcpu_midr`,
`kernel_ttbr1_entry`), none of which returns an arch state. Partial correctness over the extracted code:

* `ut_initHigh_archA`, `ut_createObject_archA`, `ut_createNew_archA`;
* **`utRetype_archA`**: `retype … reset = false … = ok r → r.2.2 = a`;
* `utRetype_keepArA`: a total spec of that call may add `AR r.2.2 hw` from `AR a hw`, for any arch relation `AR`.

With a reset, FL4's preemption point updates the arch state (`now`, `irq_pending`); that is not covered here.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtRtCdtA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section
variable {S : Type} {st : machine.Store S} {A : Type} {ar : machine.Arch A}

theorem ut_bind_okA {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : (m >>= f) = ok y) :
    ∃ x, m = ok x ∧ f x = ok y := by
  obtain ⟨x, e, hx⟩ := spec_bind_inv (spec_of_eq_fd (show Std.bind m f = ok y from h))
  exact ⟨x, e, eq_of_spec_fd hx⟩

theorem ut_initHigh_archA {s : S} {a : A} {base : U64} {r : S × A}
    (h : vspace.init_high_vspace st ar s a base = ok r) : r.2 = a := by
  unfold vspace.init_high_vspace at h
  repeat obtain ⟨_, _, h⟩ := ut_bind_okA h
  rw [← okinj h]

theorem ut_createArchObject_archA {s : S} {a : A} {t base : U64} {dev : Bool} {r : capability.Cap × S × A}
    (h : objects.create_arch_object st ar s a t base dev = ok r) : r.2.2 = a := by
  unfold objects.create_arch_object at h
  split at h
  · rw [← okinj h]
  split at h
  · rw [← okinj h]
  split at h
  · obtain ⟨_, _, h⟩ := ut_bind_okA h
    rw [← okinj h]
  split at h
  · rw [← okinj h]
  split at h
  · obtain ⟨x, hx, h⟩ := ut_bind_okA h
    obtain ⟨s1, a1⟩ := x
    have e := ut_initHigh_archA hx
    rw [← okinj h]
    exact e
  split at h
  · rw [← okinj h]
  split at h
  · rw [← okinj h]
  · rw [← okinj h]

theorem ut_createObject_archA {s : S} {a : A} {t base us : U64} {dev : Bool} {r : capability.Cap × S × A}
    (h : objects.create_object st ar s a t base us dev = ok r) : r.2.2 = a := by
  unfold objects.create_object at h
  split at h
  · repeat obtain ⟨_, _, h⟩ := ut_bind_okA h
    rw [← okinj h]
  split at h
  · rw [← okinj h]
  split at h
  · rw [← okinj h]
  split at h
  · rw [← okinj h]
  split at h
  · rw [← okinj h]
  split at h
  · rw [← okinj h]
  split at h
  · rw [← okinj h]
  · exact ut_createArchObject_archA h

theorem ut_createNewLoop_archA {a : A} {t src dcn off len base us size : U64} {dev : Bool} :
    ∀ (k : Nat) (s : S) (i : U64) (r : S × A), len.val - i.val = k →
      objects.create_new_objects_loop st ar s a t src dcn off len base us dev size i = ok r → r.2 = a := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s i r hk h
    unfold objects.create_new_objects_loop at h
    rw [loop.eq_def] at h
    obtain ⟨cf, hb, hn⟩ := ut_bind_okA h
    change objects.create_new_objects_loop.body st ar t src dcn off len base us dev size s a i = ok cf at hb
    unfold objects.create_new_objects_loop.body at hb
    split at hb
    case isTrue hlt =>
      obtain ⟨_, -, hb⟩ := ut_bind_okA hb
      obtain ⟨_, -, hb⟩ := ut_bind_okA hb
      obtain ⟨_, -, hb⟩ := ut_bind_okA hb
      obtain ⟨x, hx, hb⟩ := ut_bind_okA hb
      obtain ⟨cap, s1, a1⟩ := x
      have ea : a1 = a := ut_createObject_archA hx
      obtain ⟨_, -, hb⟩ := ut_bind_okA hb
      obtain ⟨_, -, hb⟩ := ut_bind_okA hb
      obtain ⟨s3, -, hb⟩ := ut_bind_okA hb
      obtain ⟨i5, hi5, hb⟩ := ut_bind_okA hb
      obtain rfl := okinj hb
      subst ea
      have hv : i5.val = i.val + 1 := by
        have g := UScalar.add_equiv i 1#u64
        rw [hi5] at g
        exact g.2.1
      have hlt' : i.val < len.val := hlt
      exact ih (len.val - i5.val) (by omega) s3 i5 r rfl (by
        unfold objects.create_new_objects_loop
        exact hn)
    case isFalse =>
      obtain rfl := okinj hb
      rw [← okinj (show (ok (s, a) : Result (S × A)) = ok r from hn)]

theorem ut_createNew_archA {s : S} {a : A} {t src dcn off len base us : U64} {dev : Bool} {r : S × A}
    (h : objects.create_new_objects st ar s a t src dcn off len base us dev = ok r) : r.2 = a := by
  unfold objects.create_new_objects at h
  obtain ⟨o, -, h⟩ := ut_bind_okA h
  cases o with
  | none => rw [← okinj (show (ok (s, a) : Result (S × A)) = ok r from h)]
  | some z => exact ut_createNewLoop_archA _ s _ r rfl h

/-- **`retype` without a reset returns its arch state** (module docstring). -/
theorem utRetype_archA {s : S} {a : A} {slot base nt us dest off len : U64} {dev : Bool}
    {r : core.result.Result Unit error.Exc × S × A}
    (h : untyped.retype st ar s a slot false base nt us dest off len dev = ok r) : r.2.2 = a := by
  unfold untyped.retype at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, -, h⟩ := ut_bind_okA h
  obtain ⟨_, -, h⟩ := ut_bind_okA h
  obtain ⟨_, -, h⟩ := ut_bind_okA h
  obtain ⟨_, -, h⟩ := ut_bind_okA h
  obtain ⟨_, -, h⟩ := ut_bind_okA h
  obtain ⟨_, -, h⟩ := ut_bind_okA h
  obtain ⟨x, hx, h⟩ := ut_bind_okA h
  obtain ⟨s3, a2⟩ := x
  have e := ut_createNew_archA hx
  rw [← okinj h]
  exact e

/-- A total spec of `retype` without a reset keeps any arch relation. -/
theorem utRetype_keepArA {s : S} {a : A} {slot base nt us dest off len : U64} {dev : Bool}
    {Q : core.result.Result Unit error.Exc × S × A → Prop} {R : A → Prop} (hR : R a)
    (h : WP.spec (untyped.retype st ar s a slot false base nt us dest off len dev) Q) :
    WP.spec (untyped.retype st ar s a slot false base nt us dest off len dev) (fun r => R r.2.2) := by
  obtain ⟨y, hy, -⟩ := spec_exists_dut h
  rw [hy, WP.spec_ok, utRetype_archA hy]
  exact hR

end

end Fl4ProofsA64.P3
