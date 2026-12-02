/-
P1 (aarch64, A64-P1-MDB wave 3): **zombie cap validity `DelInvP1` / `ZOKP1`**
(x86 counterpart: `Fl4Proofs.P3.CnDelInv` `ZOK` / `DelInv.zwf`; l4v source: `Invariants_AI.thy` `valid_cap`
for `ZombieCap`, `well_formed_cnode_n`, `tcb_at`).

* **`ZOKP1 isTcb isCnode p zt n`** (Architect ruling F3, parametric over `(isTcb, isCnode)`):
  a TCB zombie (`zt = 65`) names a TCB (`isTcb p`) with `n ≤ 7` (`tcbSlotsA`); a CNode zombie (`zt ≤ 64`)
  names a CNode of radix `zt` (`isCnode p zt`) with `n ≤ 2 ^ zt`.
  At Stage-3 merge, instantiating with `(fun p => th p = some .tcb, fun p r => th p = some (.cnode r))` is
  definitionally equal to CNode's `ZOKA th p zt n` (`CnodeDelInvA.lean`), and `DelInvP1` directly implies
  `DelInvA st th s`.
* **`DelInvH st H OS s`**: P1 heap specialisation (`H p = some .tcb`, `H p = some (.other (r + 5))`).
* **`CapTcbCn st isTcb isCnode OS s`**: cap-validity precondition on `Thread` and `CNode` caps needed when
  `finalise_cap` turns a final `Thread` or `CNode` into a `Zombie`.
* Preservation across every A64 cap-mutating step: `empty`, `of_no_zombie`, `keepO`, `of_kept`, `rename`,
  `remove`, `set_zombie_tcb`, `set_zombie_cnode`, `set_zombie_dec`, `recap_non_zombie`, `insert_non_zombie`,
  `retype` (monotone `(isTcb, isCnode)`), and `reset` (frame on every existing zombie's `p`, discharged by
  `ensure_no_children` + `RngKeyA`).

No named premise. New P1 module; zero edits to existing files.
-/
import Fl4ProofsA64.P1.MdbTreeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

namespace W7
namespace R
namespace ST

noncomputable section

/-! ## Definitions -/

/-- **A well-formed zombie**, parametric over `(isTcb, isCnode)` (Architect ruling F3; x86 `ZOK`; defeq to
CNode's `ZOKA th` at `isTcb p := th p = some .tcb`, `isCnode p r := th p = some (.cnode r)`). -/
def ZOKP1 (isTcb : U64 → Prop) (isCnode : U64 → Nat → Prop) (p zt n : U64) : Prop :=
  (zt.val = 65 ∧ isTcb p ∧ n.val ≤ 7) ∨
  (zt.val ≤ 64 ∧ isCnode p zt.val ∧ n.val ≤ 2 ^ zt.val)

/-- **Every `OS` slot's zombie is well formed** (x86 `DelInv.zwf`; implies CNode's `DelInvA st th s`). -/
def DelInvP1 (st : machine.Store S) [L : LawfulStore st]
    (isTcb : U64 → Prop) (isCnode : U64 → Nat → Prop) (OS : Set U64) (s : S) : Prop :=
  ∀ y ∈ OS, ∀ p zt n, capA st s y = .Zombie p zt n → ZOKP1 isTcb isCnode p zt n

/-- P1 heap specialisation of `DelInvP1` (strengthens `CnOmega`'s zombie clause). -/
def DelInvH (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS : Set U64) (s : S) : Prop :=
  DelInvP1 st (fun p => H p = some .tcb) (fun p r => H p = some (.other (r + 5))) OS s

/-- `Thread` and `CNode` cap-validity precondition for `finalise_cap` zombie creation. -/
def CapTcbCn (st : machine.Store S) [L : LawfulStore st]
    (isTcb : U64 → Prop) (isCnode : U64 → Nat → Prop) (OS : Set U64) (s : S) : Prop :=
  (∀ y ∈ OS, ∀ p, capA st s y = .Thread p → isTcb p) ∧
  (∀ y ∈ OS, ∀ p r g b, capA st s y = .CNode p r g b → r.val ≤ 64 ∧ isCnode p r.val)

variable {isTcb isTcb' : U64 → Prop} {isCnode isCnode' : U64 → Nat → Prop} {OS : Set U64}

/-! ## Boot and generic preservation -/

theorem DelInvP1.of_no_zombie {s : S} (h : ∀ y ∈ OS, ∀ p zt n, capA st s y ≠ .Zombie p zt n) :
    DelInvP1 st isTcb isCnode OS s :=
  fun y hy p zt n hc => absurd hc (h y hy p zt n)

theorem DelInvP1.empty {s : S} (h : ∀ y ∈ OS, capA st s y = .Null) : DelInvP1 st isTcb isCnode OS s :=
  DelInvP1.of_no_zombie fun y hy _ _ _ hc => by rw [h y hy] at hc; cases hc

/-- Monotonicity in `(isTcb, isCnode)` (used by `untyped::retype`). -/
theorem ZOKP1.mono {p zt n : U64} (h : ZOKP1 isTcb isCnode p zt n)
    (ht : ∀ q, isTcb q → isTcb' q) (hc : ∀ q r, isCnode q r → isCnode' q r) :
    ZOKP1 isTcb' isCnode' p zt n := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, ht p h2, h3⟩
  · exact Or.inr ⟨h1, hc p zt.val h2, h3⟩

/-- Generic transfer: every zombie after comes from a zombie before at some `OS` slot. -/
theorem DelInvP1.of_kept {s s' : S} (hD : DelInvP1 st isTcb isCnode OS s)
    (h : ∀ y ∈ OS, ∀ p zt n, capA st s' y = .Zombie p zt n →
      ∃ y0 ∈ OS, capA st s y0 = .Zombie p zt n) :
    DelInvP1 st isTcb isCnode OS s' := fun y hy p zt n hc => by
  obtain ⟨y0, hy0, hc0⟩ := h y hy p zt n hc
  exact hD y0 hy0 p zt n hc0

theorem DelInvP1.keepO {s s' : S} (hD : DelInvP1 st isTcb isCnode OS s) (k : OSKeep st OS s s') :
    DelInvP1 st isTcb isCnode OS s' :=
  hD.of_kept fun y hy _ _ _ hc => ⟨y, hy, by rw [← k.capA hy]; exact hc⟩

/-! ## Primitive cap operations -/

/-- `cdt::move_cap`, `cdt::swap`, `cdt::cap_swap_for_delete`: any permutation `e` of `OS` preserving zombies. -/
theorem DelInvP1.rename {s s' : S} (hD : DelInvP1 st isTcb isCnode OS s) (e : U64 → U64)
    (he : ∀ y ∈ OS, e y ∈ OS)
    (hc : ∀ y ∈ OS, ∀ p zt n, capA st s' y = .Zombie p zt n → capA st s (e y) = .Zombie p zt n) :
    DelInvP1 st isTcb isCnode OS s' :=
  hD.of_kept fun y hy p zt n h => ⟨e y, he y hy, hc y hy p zt n h⟩

/-- `cdt::empty_slot`: slot `x` becomes `Null`, other `OS` slots keep their caps. -/
theorem DelInvP1.remove {s s' : S} (hD : DelInvP1 st isTcb isCnode OS s) {x : U64}
    (hx : capA st s' x = .Null) (hoth : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y) :
    DelInvP1 st isTcb isCnode OS s' :=
  hD.of_kept fun y hy p zt n h => by
    by_cases e : y = x
    · subst e; rw [hx] at h; cases h
    · exact ⟨y, hy, by rw [← hoth y hy e]; exact h⟩

/-- In-place `set_cap` of a non-zombie cap (`Untyped` free-index raise, VSpace / EPT / ASIDPool map / unmap). -/
theorem DelInvP1.recap_non_zombie {s s' : S} (hD : DelInvP1 st isTcb isCnode OS s) {x : U64} {c : capability.Cap}
    (hnz : ∀ p zt n, c ≠ .Zombie p zt n) (hx : capA st s' x = c)
    (hoth : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y) :
    DelInvP1 st isTcb isCnode OS s' :=
  hD.of_kept fun y hy p zt n h => by
    by_cases e : y = x
    · subst e; rw [hx] at h; exact absurd h (hnz p zt n)
    · exact ⟨y, hy, by rw [← hoth y hy e]; exact h⟩

/-- `cdt::insert` / `insert_with_cap` / `insert_new_cap` of a non-zombie cap (source may become full untyped). -/
theorem DelInvP1.insert_non_zombie {s s' : S} (hD : DelInvP1 st isTcb isCnode OS s) {src dest : U64}
    {nc : capability.Cap} (hnz : ∀ p zt n, nc ≠ .Zombie p zt n) (hd : capA st s' dest = nc)
    (hs : ∀ p zt n, capA st s' src = .Zombie p zt n → capA st s src = .Zombie p zt n)
    (hoth : ∀ y ∈ OS, y ≠ src → y ≠ dest → capA st s' y = capA st s y) :
    DelInvP1 st isTcb isCnode OS s' :=
  hD.of_kept fun y hy p zt n h => by
    by_cases e1 : y = dest
    · subst e1; rw [hd] at h; exact absurd h (hnz p zt n)
    · by_cases e2 : y = src
      · subst e2; exact ⟨y, hy, hs p zt n h⟩
      · exact ⟨y, hy, by rw [← hoth y hy e2 e1]; exact h⟩

/-- `finalise_cap` turning a `Thread p` cap into `Zombie p 65 7` (or any `n ≤ 7`). -/
theorem DelInvP1.set_zombie_tcb {s s' : S} (hD : DelInvP1 st isTcb isCnode OS s)
    (hC : CapTcbCn st isTcb isCnode OS s) {sl p n : U64} (hsl : sl ∈ OS)
    (hold : capA st s sl = .Thread p) (hn : n.val ≤ 7)
    (hnew : capA st s' sl = .Zombie p 65#u64 n)
    (hoth : ∀ y ∈ OS, y ≠ sl → capA st s' y = capA st s y) :
    DelInvP1 st isTcb isCnode OS s' := by
  intro y hy q zt m hc
  by_cases e : y = sl
  · subst e; rw [hnew] at hc
    injection hc with e1 e2 e3; subst e1 e2 e3
    exact Or.inl ⟨rfl, hC.1 y hy p hold, hn⟩
  · rw [hoth y hy e] at hc; exact hD y hy q zt m hc

/-- `finalise_cap` turning a `CNode p r g b` cap into `Zombie p r n` with `n ≤ 2^r`. -/
theorem DelInvP1.set_zombie_cnode {s s' : S} (hD : DelInvP1 st isTcb isCnode OS s)
    (hC : CapTcbCn st isTcb isCnode OS s) {sl p r g b n : U64} (hsl : sl ∈ OS)
    (hold : capA st s sl = .CNode p r g b) (hn : n.val ≤ 2 ^ r.val)
    (hnew : capA st s' sl = .Zombie p r n)
    (hoth : ∀ y ∈ OS, y ≠ sl → capA st s' y = capA st s y) :
    DelInvP1 st isTcb isCnode OS s' := by
  intro y hy q zt m hc
  by_cases e : y = sl
  · subst e; rw [hnew] at hc
    injection hc with e1 e2 e3; subst e1 e2 e3
    obtain ⟨hr, hcn⟩ := hC.2 y hy p r g b hold
    exact Or.inr ⟨hr, hcn, hn⟩
  · rw [hoth y hy e] at hc; exact hD y hy q zt m hc

/-- `reduce_zombie` decrementing a zombie's count (`n' ≤ n`). -/
theorem DelInvP1.set_zombie_dec {s s' : S} (hD : DelInvP1 st isTcb isCnode OS s)
    {sl p zt n n' : U64} (hsl : sl ∈ OS)
    (hold : capA st s sl = .Zombie p zt n) (hle : n'.val ≤ n.val)
    (hnew : capA st s' sl = .Zombie p zt n')
    (hoth : ∀ y ∈ OS, y ≠ sl → capA st s' y = capA st s y) :
    DelInvP1 st isTcb isCnode OS s' := by
  intro y hy q zt' m hc
  by_cases e : y = sl
  · subst e; rw [hnew] at hc
    injection hc with e1 e2 e3; subst e1 e2 e3
    rcases hD y hy p zt n hold with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, le_trans hle h3⟩
    · exact Or.inr ⟨h1, h2, le_trans hle h3⟩
  · rw [hoth y hy e] at hc; exact hD y hy q zt' m hc

/-- **`untyped::retype`**: `(isTcb, isCnode)` grow monotonically, and new caps are never `Zombie`. -/
theorem DelInvP1.retype {s s' : S} (hD : DelInvP1 st isTcb isCnode OS s)
    (ht : ∀ q, isTcb q → isTcb' q) (hc : ∀ q r, isCnode q r → isCnode' q r)
    (hz : ∀ y ∈ OS, ∀ p zt n, capA st s' y = .Zombie p zt n → capA st s y = .Zombie p zt n) :
    DelInvP1 st isTcb' isCnode' OS s' :=
  fun y hy p zt n h => (hD y hy p zt n (hz y hy p zt n h)).mono ht hc

/-- **`untyped::reset`** (Architect ruling #3): `(isTcb, isCnode)` are unchanged on every existing zombie's
object pointer `p` (discharged by `ensure_no_children` + `RngKeyA`: no zombie lies in the dropped region). -/
theorem DelInvP1.reset {s s' : S} (hD : DelInvP1 st isTcb isCnode OS s)
    (hz : ∀ y ∈ OS, ∀ p zt n, capA st s' y = .Zombie p zt n → capA st s y = .Zombie p zt n)
    (ht : ∀ y ∈ OS, ∀ p zt n, capA st s y = .Zombie p zt n → isTcb p → isTcb' p)
    (hc : ∀ y ∈ OS, ∀ p zt n, capA st s y = .Zombie p zt n → ∀ r, isCnode p r → isCnode' p r) :
    DelInvP1 st isTcb' isCnode' OS s' := by
  intro y hy p zt n h
  have h0 := hz y hy p zt n h
  rcases hD y hy p zt n h0 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, ht y hy p zt n h0 h2, h3⟩
  · exact Or.inr ⟨h1, hc y hy p zt n h0 zt.val h2, h3⟩

end

end ST
end R
end W7

end

end Fl4ProofsA64.P1
