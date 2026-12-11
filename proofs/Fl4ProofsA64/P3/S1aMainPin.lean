import Fl4ProofsA64.P3.S1aMainKeep

/-!
P3 (aarch64, W36 slot 4): **`Pin`: the main line's cross-step facts as one list of pinned words** (`Pin st y ws`), and its propagation along a step (`Pin.keep`, from S2's `KeepW`).

`Pin st y ws`: every pair `(addr, val)` of `ws` is a word of `y` with that value. A cross-step fact the main line reads (a boot cap word, a `NewTcbZero` word, a root SC word, `CONSUMED`) is such a pair; a cap is two pairs (`capA_of_pin`).
* `Pin.keep`: `Pin x ws` and `KeepW x y (word is an address of ws)` give `Pin y ws` (the step's write set is disjoint from the addresses, `KeepW.of_writes`);
* `Pin.mono` / `Pin.append` / `Pin.nil` / `Pin.cons`: the list algebra;
* `Pin.mem`: read a pinned word; `capA_of_pin`: a slot whose two words are pinned has the cap the two values decode to (stated as: equal to the cap at any state with the same two words).
Premises: hypotheses only. No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

/-- **The pinned words**: each `(addr, val)` of `ws` is a word of `y` with that value. -/
def Pin (st : machine.Store S) [L : LawfulStore st] (y : S) (ws : List (U64 × U64)) : Prop :=
  ∀ p ∈ ws, L.mem y p.1 = p.2

theorem Pin.nil (y : S) : Pin st y [] := fun _ h => absurd h List.not_mem_nil

theorem Pin.cons {y : S} {p : U64 × U64} {ws : List (U64 × U64)} (h : L.mem y p.1 = p.2) (h' : Pin st y ws) : Pin st y (p :: ws) := by
  intro q hq
  rcases List.mem_cons.1 hq with rfl | hq'
  · exact h
  · exact h' q hq'

theorem Pin.append {y : S} {ws vs : List (U64 × U64)} (h : Pin st y ws) (h' : Pin st y vs) : Pin st y (ws ++ vs) := by
  intro q hq
  rcases List.mem_append.1 hq with hq | hq
  · exact h q hq
  · exact h' q hq

theorem Pin.mono {y : S} {ws vs : List (U64 × U64)} (h : Pin st y ws) (hs : ∀ p ∈ vs, p ∈ ws) : Pin st y vs :=
  fun p hp => h p (hs p hp)

theorem Pin.mem {y : S} {ws : List (U64 × U64)} (h : Pin st y ws) {a v : U64} (hm : (a, v) ∈ ws) : L.mem y a = v := h (a, v) hm

/-- **A step that writes none of the pinned addresses keeps the pins** (`KeepW` of S2). -/
theorem Pin.keep {x y : S} {ws : List (U64 × U64)} (h : Pin st x ws) (hal : ∀ p ∈ ws, Aligned p.1)
    (k : KeepW st x y (fun b => ∃ p ∈ ws, p.1 = b)) : Pin st y ws := fun p hp =>
  (k p.1 (hal p hp) ⟨p, hp, rfl⟩).trans (h p hp)

/-- **A step whose write set `W` misses the pinned addresses keeps the pins.** -/
theorem Pin.keepW {x y : S} {W : U64 → Prop} {ws : List (U64 × U64)} (h : Pin st x ws) (hal : ∀ p ∈ ws, Aligned p.1)
    (w : WritesIn st x y W) (hd : ∀ p ∈ ws, ¬ W p.1) : Pin st y ws :=
  h.keep hal (KeepW.of_writes w (fun b _ ⟨p, hp, e⟩ => e ▸ hd p hp))

/-- **A cap slot whose two words are pinned to the words of `z`'s slot has the cap of `z`'s slot.** -/
theorem capA_of_pin {y z : S} {p : U64} (h : Pin st y [(p, L.mem z p), (wa p 8#u64, L.mem z (wa p 8#u64))]) :
    capA st y p = capA st z p := by
  unfold capA
  rw [h (p, L.mem z p) (by simp), h (wa p 8#u64, L.mem z (wa p 8#u64)) (by simp)]

/-- **The converse: a state's cap slot gives the two pins.** -/
theorem pin_of_cap {y : S} (p : U64) : Pin st y [(p, L.mem y p), (wa p 8#u64, L.mem y (wa p 8#u64))] := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> rfl

end

end Fl4ProofsA64.P3
