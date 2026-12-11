import Fl4ProofsA64.P3.S1aMainW3Apart
import Fl4ProofsA64.P3.S1aWaitStep

/-!
P3 (aarch64, W36 slot 1): **one write-set obligation per step** (`Avoids`): a write set that avoids a fixed address set keeps every word of it.
Both sets are covered by tables of intervals `(lo, len)` and the tables are compared once, by `decide`.
**Only for the concrete witness values** (boot literals): a step that changes `g` needs a new table, and symbolic records
(`S1aPin8Keep`) are out of scope. No premise, no [S]/[J]/[W]. New file only.
-/
open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts Fl4Proofs.P3

/-- The write set `W` meets no word of `P`. -/
def Avoids (W P : U64 → Prop) : Prop := ∀ b, W b → ¬ P b
theorem Avoids.keep {S : Type} {st : machine.Store S} [L : LawfulStore st] {y y' : S} {W P : U64 → Prop} (d : Avoids W P)
    (w : WritesIn st y y' W) {b : U64} (al : Aligned b) (p : P b) : L.mem y' b = L.mem y b :=
  w.2.2 b al (fun h => d b h p)
/-- `n` lies in one of the intervals `(lo, len)`. -/
def InR (R : List (Nat × Nat)) (n : Nat) : Prop := ∃ r ∈ R, r.1 ≤ n ∧ n < r.1 + r.2

abbrev Apart (R Q : List (Nat × Nat)) : Prop := ∀ r ∈ R, ∀ q ∈ Q, r.1 + r.2 ≤ q.1 ∨ q.1 + q.2 ≤ r.1
theorem Avoids.of_ranges {W P : U64 → Prop} {R Q : List (Nat × Nat)} (w : ∀ b, W b → InR R b.val) (p : ∀ b, P b → InR Q b.val)
    (d : Apart R Q) : Avoids W P := fun b hw hp => by
  obtain ⟨r, hr, h1, h2⟩ := w b hw
  obtain ⟨q, hq, h3, h4⟩ := p b hp
  have := d r hr q hq
  omega

/-- The words the main line keeps across step 10: the pinned words of `MainOld`, the new thread's words and CTEs, the root CNode. -/
abbrev pin10R : List (Nat × Nat) :=
  [(UTb, 128), (SCb, 128), (RTb + 3368, 8), (RTb + 3432, 24), (RTb + 3464, 8), (RTb + 3520, 8), (IBn + 3440, 8), (RRb, 2 ^ 18),
    (KBn, 24), (KBn + 223488 + 8, 8), (KBn + 223488 + 32, 24), (UTb + 4096, 80), (UTb + 4096 + 3376, 8), (UTb + 4096 + 3432, 24),
    (UTb + 4096 + 3464, 8), (UTb + 4096 + 3520, 8)]

/-- The words step 10 writes (`WaitW` but `CONSUMED`): root thread, new thread, endpoint, core node. -/
abbrev wait10R : List (Nat × Nat) :=
  [(RTb + 3328, 16), (RTb + 3360, 8), (RTb + 3480, 32), (UTb + 4096 + 3480, 16), (UTb + 4096 + 3592, 8), (UTb + 8192, 16),
    (KBn + 223488, 8), (KBn + 223488 + 16, 16), (KBn + 223488 + 56, 8), (KBn + 223488 + 80, 8), (KBn + 223488 + 120, 16),
    (KBn + 223488 + 136, 4152)]

theorem apart10 : Apart wait10R pin10R := by decide
/-- The pinned words of `MainOld` lie in `pin10R`. -/
theorem pinOld_sub {p : MainP} {cf : Tcb3Cfg} {s y : BS} (G : W3Geo p cf s y) {b : U64} (h : MainPinOld p y b) : InR pin10R b.val := by
  have pt : ∀ lo len : Nat, (lo, len) ∈ pin10R → lo ≤ b.val → b.val < lo + len → InR pin10R b.val := fun lo len m a c => ⟨(lo, len), m, a, c⟩
  rcases G.pin_num h with ⟨h1, h2, -⟩ | ⟨h1, h2⟩ | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact pt UTb 128 (by decide) h1 h2
  · exact pt SCb 128 (by decide) h1 h2
  iterate 2 exact pt (RTb + 3432) 24 (by decide) (by omega) (by omega)
  · exact pt (RTb + 3520) 8 (by decide) (by omega) (by omega)
  · exact pt (IBn + 3440) 8 (by decide) (by omega) (by omega)
  iterate 10 exact pt RRb (2 ^ 18) (by decide) (by omega) (by omega)
  iterate 3 exact pt (KBn + 223488 + 32) 24 (by decide) (by omega) (by omega)
  iterate 2 exact pt KBn 24 (by decide) (by omega) (by omega)
  · exact pt (KBn + 223488 + 8) 8 (by decide) (by omega) (by omega)
  · exact pt (RTb + 3432) 24 (by decide) (by omega) (by omega)
  · exact pt (RTb + 3368) 8 (by decide) (by omega) (by omega)

end Fl4ProofsA64.P3
