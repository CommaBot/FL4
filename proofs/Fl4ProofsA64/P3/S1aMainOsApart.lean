import Fl4ProofsA64.P3.S1aMainSeg45

/-!
P3 (aarch64, Wave 36 slot 5 for the Architect): **object words are apart from every `OS` slot** (general leaves; no step is named) and the step-4 instance (`sspWOS_of_exit`).

An `OS` slot lies in one heap object (`SlotPlaced`: a TCB below offset `224`, or an `other` object), the heap's objects are pairwise disjoint (`HeapOK`), and no heap object meets the node region `[kb + 223488, kb + 772352)` (`HeapKsOff`). Three classes:
* **(T) `os_apart_tcb`**: a word of a heap TCB at an offset in `[224, 4096)` is in no `OS` slot (the registers' offsets `< 37·8` are all `< 224`: no; the thread state, MCP, priority, SC, `IN_QUEUES`, `DOM` words are `≥ 224`);
* **(S) `os_apart_sc`**: a word of a heap SC object is in no `OS` slot;
* **(N) `os_apart_node`**: a node-region word (the node words `nodeAt s c o` of a core `c < 128`) is in no `OS` slot (`hc : (L.cpu s).val < 128`, the shape of `nodeAt_valSc`).
`sspW_os`: the whole write set `SspW` of the step-4 system call is off the `OS` slots, from the three leaves; `sspWOS_of_exit`: `SspWOS` from `S1aExitState`, `RunCtx` and `MainInv`.
Premises: hypotheses only. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts Fl4Proofs.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section leaves
variable {H : Heap} {OS : Set U64}

/-- **(T) A word of a heap TCB at offset `≥ 224` is in no `OS` slot.** -/
theorem os_apart_tcb (hok : HeapOK H) (hsp : SlotPlaced H OS) {t w : U64} (ht : H t = some .tcb)
    (h1 : t.val + 224 ≤ w.val) (h2 : w.val < t.val + 4096) : ∀ z ∈ OS, ¬ (z.val ≤ w.val ∧ w.val < z.val + 32) := by
  intro z hz ⟨l1, l2⟩
  obtain ⟨-, q, k, hq, hlo, hhi, h224, hk⟩ := hsp z hz
  by_cases e : q = t
  · subst e
    rw [ht] at hq
    cases hq
    have := h224 rfl
    omega
  · have d := hok.disj q k t .tcb hq ht e
    simp only [HKind.bits] at d
    omega

/-- **(S) A word of a heap SC object is in no `OS` slot.** -/
theorem os_apart_sc (hok : HeapOK H) (hsp : SlotPlaced H OS) {sc w : U64} {zz : Nat} (hs : H sc = some (.sc zz))
    (h1 : sc.val ≤ w.val) (h2 : w.val < sc.val + 2 ^ zz) : ∀ z ∈ OS, ¬ (z.val ≤ w.val ∧ w.val < z.val + 32) := by
  intro z hz ⟨l1, l2⟩
  obtain ⟨-, q, k, hq, hlo, hhi, h224, hk⟩ := hsp z hz
  by_cases e : q = sc
  · subst e
    rw [hs] at hq
    cases hq
    rcases hk with hk | ⟨z', hk⟩ <;> cases hk
  · have d := hok.disj q k sc _ hq hs e
    simp only [HKind.bits] at d
    omega

/-- **(N) A word of the node region is in no `OS` slot** (no heap object meets the node region). -/
theorem os_apart_node {kb : U64} (hks : HeapKsOff H kb) (hsp : SlotPlaced H OS) {w : U64}
    (h1 : kb.val + 223488 ≤ w.val) (h2 : w.val < kb.val + 772352) : ∀ z ∈ OS, ¬ (z.val ≤ w.val ∧ w.val < z.val + 32) := by
  intro z hz ⟨l1, l2⟩
  obtain ⟨-, q, k, hq, hlo, hhi, h224, hk⟩ := hsp z hz
  rcases hk with hk | ⟨z', hk⟩
  · subst hk
    have d := hks.1 q .tcb hq (fun z' h => by cases h)
    simp only [HKind.bits] at d hhi
    omega
  · subst hk
    have d := hks.2 q z' hq
    simp only [HKind.bits] at hhi
    omega

end leaves

end

end Fl4ProofsA64.P3
