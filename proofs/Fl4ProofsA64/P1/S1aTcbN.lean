/-
P1 (aarch64, A64-S1A gen 5): **`TcbSlotsOS` at a creation's end over the grown slot set `OS1 ∪ NewSl …`**
(Architect ruling for gen 5, item 1; MdbGrowN's R2 set).

* **`UtEnd.tcbSlotsN`**: from MdbDomQ's `TcbSlotsOS H.tcbs OS` (the entry case fact `hTS`) and `HeapOK H`, every TCB of
  the grown heap `H'` has its seven slots in `OS1 ∪ NewSl dev nt us aligned win`:
  * a new TCB (`UtEnd.ex`'s second disjunct, `nt = 1`) at `b_j`: its slots `b_j + 32 i`, `i < 7`, are `NewSl`'s
    (no wrap: `b_j + 4096 ≤ aligned + win · 4096 ≤ 2^64`, `bj_facts`);
  * a kept TCB (`H1 t = some .tcb`, so `H t = some .tcb` by `UtEnd.sub`): its slots are `OS` slots (`hTS`) lying off
    the creation's hole (`UtEnd.hole` at `t`, `HeapOK.fits` for the no-wrap), so they are `OS1` slots by **`hK`**.
* **`hK`** (`∀ x ∈ OS, (x + 32 ≤ lo ∨ hi ≤ x) → x ∈ OS1`, i.e. `OffR lo hi OS ⊆ OS1`) is a hypothesis of this lemma,
  not a named premise: it is a creation-record fact true at every `UtEnd` constructor site (`OS1 = OS` with no reset
  and at the device reset, `OS1 = OffR p (p + 2^sb) OS` at the RAM reset and its preempted exit `UtEnd.drop0`), but
  `UtEnd` does not export it (its `nn` covers non-null slots only; a null TCB slot off the hole is not forced into
  `OS1`). So the decode-level top over `untyped.decode.sysLN` is not stated this gen (stop-first report, handoff
  `# A64-S1A gen 5`): it is one line once `UtEnd` carries `hK`.

Named premises: none. Case facts: none new (`hTS` as at the entry).
-/
import Fl4ProofsA64.P1.MdbGrowN
import Fl4ProofsA64.P1.S1aTcbRt
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs OS : Set U64}

namespace W7
namespace R
namespace ST

theorem newKind_tcb {n us : Nat} (h : newKind n us = some .tcb) : n = 1 := by
  unfold newKind at h
  split_ifs at h <;> simp_all

/-- **`TcbSlotsOS` at a creation's end over `OS1 ∪ NewSl …`** (module docstring; `hK` is `OffR lo hi OS ⊆ OS1`). -/
theorem UtEnd.tcbSlotsN {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat} {s0 s1 s' : S} {slot p sb : U64}
    {dev : Bool} {aligned nt us dest off win : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hH : HeapOK H) (hK : ∀ x ∈ OS, (x.val + 32 ≤ lo ∨ hi ≤ x.val) → x ∈ OS1)
    (hTS : TcbSlotsOS H.tcbs OS) : TcbSlotsOS H'.tcbs (OS1 ∪ NewSl dev nt us aligned win) := by
  intro t ht i hi
  have hv := slotIdx_valm t i hi
  rcases U.ex t .tcb ht with h1 | ⟨hd, j, hj, rfl, hk⟩
  · left
    have h0 : H t = some .tcb := U.sub _ _ h1
    have hf := hH.fits _ _ h0
    have hh := U.hole _ _ h1
    simp only [HKind.bits] at hf hh
    have e12 : (2 : Nat) ^ 12 = 4096 := by norm_num
    rw [e12] at hf hh
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    exact hK _ (hTS t h0 i hi) (by omega)
  · right
    have h1 := newKind_tcb hk
    have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
    obtain ⟨-, e2⟩ := bj_facts hj hfit
    have hz : (zA nt.val us).val = 12 := by rw [h1]; exact zA_1 us
    rw [hz, show (2 : Nat) ^ 12 = 4096 by norm_num] at e2 hfit
    refine ⟨hd, j, hj, i.val, Or.inl ⟨h1, hi⟩, ?_⟩
    rw [hv, Nat.mod_eq_of_lt (by omega)]
    omega

end ST
end R
end W7

end

end Fl4ProofsA64.P1
