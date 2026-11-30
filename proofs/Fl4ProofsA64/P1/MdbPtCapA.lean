/-
P1 (aarch64, gen 160, Architect 15:34Z / 15:44Z ruling item 1): **the `OS`-wide `PtCap` invariant on the a64 side**
(the definition A64-S1A's `S1aPtCap` gives on `par/a64-s1a`, text identical, so S1A imports this module at the merge
and drops its copies of `PtCapP`, `PtCap`, `PtCapP.null` / `.zombie` / `.ut` / `.mono` / `.al`, `al_pt`,
`PtCap.invoked`, `PtCap.ofOSK`), and its **relational carry** used by `ArmQIAt`'s new clause.

* **`PtCapP Pt c`** / **`PtCap st Pt OS s`**: a `PageTable p …` cap names a table of the ghost set `Pt`
  (`CapInv (PtCapP Pt)`), with the cap-class facts.
* **`PtSrc st OS s0 c`** (the carry's cap predicate): a `PageTable p …` cap names a table that some `OS` slot named
  by a `PageTable p …` cap at `s0`. It holds of `Null` / `Zombie` / `Untyped` caps, passes along `AlikeA ∧ FE`
  (**`PtSrc.al`**), and `CapInv (PtSrc s0) OS s` gives **`PtSrc.ptCap`**: `∀ Pt, PtCap Pt OS s0 → PtCap Pt OS s`,
  `ArmQIAt`'s clause (MdbPoolA). **`PtSrc.refl`**, **`PtSrc.trans`**, **`PtSrc.keepO`** (along `OSKeep`),
  **`PtSrc.setc`** (one `OS` slot written with a cap satisfying `PtSrc s0`, the others kept).

Named premises: none. Case facts: none.
-/
import Fl4ProofsA64.P1.MdbScP
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

namespace W7
namespace R
namespace ST

variable {OS Pt : Set U64}

/-! ## The invariant (S1A's `S1aPtCap` text) -/

/-- **A page-table cap names a table of `Pt`** (module docstring). -/
def PtCapP (Pt : Set U64) (c : capability.Cap) : Prop := ∀ p m a v, c = .PageTable p m a v → p ∈ Pt

/-- **Every `OS` slot's page-table cap names a table of `Pt`** (module docstring; flat, as `VcCap`). -/
def PtCap (st : machine.Store S) [L : LawfulStore st] (Pt OS : Set U64) (s : S) : Prop :=
  CapInv st (PtCapP Pt) OS s

theorem PtCapP.null (Pt : Set U64) : PtCapP Pt .Null := fun _ _ _ _ h => by cases h

theorem PtCapP.zombie (Pt : Set U64) (p t n : U64) : PtCapP Pt (.Zombie p t n) := fun _ _ _ _ h => by cases h

theorem PtCapP.ut (Pt : Set U64) (p b i : U64) (e : Bool) : PtCapP Pt (.Untyped p b i e) := fun _ _ _ _ h => by
  cases h

theorem PtCapP.mono {Pt' : Set U64} (hs : Pt ⊆ Pt') {c : capability.Cap} (h : PtCapP Pt c) : PtCapP Pt' c :=
  fun p m a v e => hs (h p m a v e)

/-- A cap alike a page-table cap is a page-table cap of the same table. -/
theorem al_pt {p : U64} {m : Bool} {a v : U64} {c : capability.Cap} (ha : AlikeA (.PageTable p m a v) c) :
    ∃ m' a' v', c = .PageTable p m' a' v' := by
  obtain ⟨hcl, hkd⟩ := ha.2 (ha.1.1 (RngKeyA.pt p m a v))
  cases c
  all_goals (try (exfalso; simp [kindA] at hkd; done))
  rename_i p' m' a' v'
  have hp := ptrA_of_cls hcl
  rw [ptrA_pt, ptrA_pt] at hp
  exact ⟨m', a', v', by rw [hp]⟩

/-- **`PtCapP` passes along `AlikeA ∧ FE`** (`Null` included). -/
theorem PtCapP.al {d c : capability.Cap} (ha : AlikeA d c ∨ d = .Null) (_hf : FE d c) (h : PtCapP Pt c) :
    PtCapP Pt d := by
  rcases ha with ha | rfl
  · rintro p m a v rfl
    obtain ⟨m', a', v', e⟩ := al_pt ha
    exact h p m' a' v' e
  · exact PtCapP.null Pt

/-- **The invoked cap** of an `OS` slot (a64's `ArmDecHyps.ptCap` shape). -/
theorem PtCap.invoked {s : S} (h : PtCap st Pt OS s) {slot : U64} (hx : slot ∈ OS) {cap : capability.Cap}
    (hcap : obj.Slot.cap st slot s = ok cap) : ∀ p m a v, cap = .PageTable p m a v → p ∈ Pt := by
  have e : capA st s slot = cap := okinj ((capA_eq s slot).symm.trans hcap)
  rw [← e]
  exact h slot hx

/-- An `OSKeep` step keeps `PtCap`. -/
theorem PtCap.ofOSK {s s' : S} (k : OSKeep st OS s s') (h : PtCap st Pt OS s) : PtCap st Pt OS s' :=
  fun y hy => by rw [k.capA hy]; exact h y hy

/-! ## The relational carry -/

/-- **A page-table cap names a table some `OS` slot's page-table cap named at `s0`** (module docstring). -/
def PtSrc (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s0 : S) (c : capability.Cap) : Prop :=
  ∀ p m a v, c = .PageTable p m a v → ∃ y0 ∈ OS, ∃ m0 a0 v0, capA st s0 y0 = .PageTable p m0 a0 v0

theorem PtSrc.null (s0 : S) : PtSrc st OS s0 .Null := fun _ _ _ _ h => by cases h

theorem PtSrc.zombie (s0 : S) (p t n : U64) : PtSrc st OS s0 (.Zombie p t n) := fun _ _ _ _ h => by cases h

theorem PtSrc.ut (s0 : S) (p b i : U64) (e : Bool) : PtSrc st OS s0 (.Untyped p b i e) := fun _ _ _ _ h => by
  cases h

/-- **`PtSrc` passes along `AlikeA ∧ FE`** (`Null` included). -/
theorem PtSrc.al {s0 : S} {d c : capability.Cap} (ha : AlikeA d c ∨ d = .Null) (_hf : FE d c)
    (h : PtSrc st OS s0 c) : PtSrc st OS s0 d := by
  rcases ha with ha | rfl
  · rintro p m a v rfl
    obtain ⟨m', a', v', e⟩ := al_pt ha
    exact h p m' a' v' e
  · exact PtSrc.null s0

/-- A page-table cap of an `OS` slot at `s0` satisfies `PtSrc s0`. -/
theorem PtSrc.of_slot {s0 : S} {y : U64} (hy : y ∈ OS) {c : capability.Cap} (hc : capA st s0 y = c) :
    PtSrc st OS s0 c := fun p m a v e => ⟨y, hy, m, a, v, by rw [hc, e]⟩

theorem PtSrc.refl (s : S) : CapInv st (PtSrc st OS s) OS s := fun y hy => PtSrc.of_slot hy rfl

theorem PtSrc.trans {s0 s1 s2 : S} (h1 : CapInv st (PtSrc st OS s0) OS s1) (h2 : CapInv st (PtSrc st OS s1) OS s2) :
    CapInv st (PtSrc st OS s0) OS s2 := fun y hy p m a v e => by
  obtain ⟨y1, hy1, m1, a1, v1, e1⟩ := h2 y hy p m a v e
  exact h1 y1 hy1 p m1 a1 v1 e1

theorem PtSrc.keepO {s0 s s' : S} (h : CapInv st (PtSrc st OS s0) OS s) (k : OSKeep st OS s s') :
    CapInv st (PtSrc st OS s0) OS s' :=
  CapInv.keepO h k

/-- `PtSrc` from `s` along `OSKeep`. -/
theorem PtSrc.ofOSK {s s' : S} (k : OSKeep st OS s s') : CapInv st (PtSrc st OS s) OS s' :=
  CapInv.keepO (PtSrc.refl s) k

/-- **One `OS` slot written with a `PtSrc s0` cap, the other `OS` slots kept.** -/
theorem PtSrc.setc {s0 s s' : S} (h : CapInv st (PtSrc st OS s0) OS s) {x : U64} {nc : capability.Cap}
    (ex : capA st s' x = nc) (hn : PtSrc st OS s0 nc) (ek : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y) :
    CapInv st (PtSrc st OS s0) OS s' := fun y hy => by
  by_cases e : y = x
  · rw [e, ex]; exact hn
  · rw [ek y hy e]; exact h y hy

/-- **The carry gives `ArmQIAt`'s clause** (module docstring). -/
theorem PtSrc.ptCap {s0 s : S} (h : CapInv st (PtSrc st OS s0) OS s) :
    ∀ Pt, PtCap st Pt OS s0 → PtCap st Pt OS s := fun Pt h0 y hy p m a v e => by
  obtain ⟨y0, hy0, m0, a0, v0, e0⟩ := h y hy p m a v e
  exact h0 y0 hy0 p m0 a0 v0 e0

end ST
end R
end W7

end

end Fl4ProofsA64.P1
