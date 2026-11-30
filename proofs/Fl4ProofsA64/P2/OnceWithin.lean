/-
# P2 (AArch64): `E2E.Once` helpers beside the generated `OnceTree` (AArch64's own text)

Hand-written additions on top of the generated `P2/OnceGuard.lean` / `P2/OnceTree.lean` (`port_p2_a64.py`):

* **`once_of_within`**: a run whose accesses lie in a user-free `R` (`Within`) is `Once` (by `interp_guard_of`);
* `bind_shape`, `interp_liftR_ok`: the two pure-step helpers of x86_64 `P2/VmOnce.lean`;
* **`once_ro`**: one walk step over a read-only callee given by its `R.<f>_eq` lemma and its guard equation.

No premises.
-/
import Fl4ProofsA64.P2.AgreeRun
import Fl4ProofsA64.P2.OnceTree
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.E2E (Once)

section ro
open Classical
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A} {R User : U64 → Prop}

/-- **A run whose accesses lie in a user-free `R` is `Once`** (any written set `W`). -/
theorem once_of_within {X : Type} {W : U64 → Prop} (hU : ∀ q, R q → ¬ User q) (p : SProg X) (hz : NoZero p)
    (Wd T : Set U64) (s : S) (a : A) (r : X × S × A) (hW : Within st ar R W p s a)
    (h : interp st ar p s a = ok r) : Once st ar R User Wd T p s a :=
  once_of_guardG (W := W) hU p hz Wd T s a r (interp_guard_of p hz s a r hW h)

theorem bind_shape {T U : Type} {m : Result T} {g : T → U} {y : U} (h : (m >>= fun r => ok (g r)) = ok y) :
    ∃ v, m = ok v ∧ g v = y := by
  obtain ⟨v, hv, e⟩ := bind_eq_ok' h
  exact ⟨v, hv, ok_inj_ff e⟩

theorem interp_liftR_ok {X : Type} {m : machine.Store S} {e : Result X} {s : S} {a : A} {r : X × S × A}
    (h : interp m ar (SProg.liftR e) s a = ok r) : e = ok r.1 ∧ r.2.1 = s ∧ r.2.2 = a := by
  unfold SProg.liftR at h
  split_ifs at h with h1 h2
  · rw [interp_ret'] at h
    have e := ok_inj_ff h
    subst e
    exact ⟨h1.choose_spec, rfl, rfl⟩
  · rw [interp_err'] at h; exact absurd h fail_not_ok
  · rw [interp_err'] at h; exact absurd h fail_not_ok

/-- **One walk step over a read-only callee** `F` (its tree `q`, `R.<f>_eq`, and the guard equation at `s`):
the continuation is walked at the same state, at the value `F st` answers. -/
theorem once_ro {X Y : Type} {R0 W0 : U64 → Prop} (hR0 : ∀ q, R0 q → R q ∧ ¬ User q)
    (hW0 : ∀ q, W0 q → ¬ User q) {q : SProg X} {F : machine.Store S → Result X} {s : S} {a : A}
    (hq : ∀ m : machine.Store S, interp m ar q s a = (F m >>= fun v => ok (v, s, a))) (hz : NoZero q)
    (hgF : F (guard st R0 W0) = F st) {f : X → SProg Y} {Wd T : Set U64} {r' : Y × S × A}
    (h : interp st ar (q.sbind f) s a = ok r')
    (hk : ∀ v, F st = ok v → interp st ar (f v) s a = ok r' →
      ∀ Wd', Wd ⊆ Wd' → Once st ar R User Wd' T (f v) s a) :
    Once st ar R User Wd T (q.sbind f) s a := by
  refine once_step hR0 hW0 hz h (fun r h1 => by rw [hq] at h1 ⊢; rw [hgF]; exact h1) (fun r h1 h2 => ?_)
  rw [hq] at h1
  obtain ⟨v, hv, rfl⟩ := bind_shape h1
  exact hk v hv h2

end ro

end Fl4ProofsA64.P2.PathObl
