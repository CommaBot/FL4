import Fl4ProofsA64.P3.S1aMainUsr6
import Fl4ProofsA64.P3.S1aMainBufOff
import Fl4ProofsA64.P3.S1aActUtStep3
import Fl4ProofsA64.P3.S1aMainOldY2Run

/-!
P3 (aarch64, W36 slot 5): **the user-word premises of the main line from the step-3 record** `tcbG g H' q t`.
* `usrApart_of`: `UsrApart` (steps 4 and 5) at the boot parameters and the root IPC buffer page `IPb`;
* `usr6_of_step3`: `Usr6` (step 6), with `HeapOK` / `SlotPlaced` read off the exit state;
* the supply lemmas for those facts: `heap_slots_of_exit` (`HeapOK`, `SlotPlaced` from any exit state), `usrFacts_y2` (`OS`, `Uq`, the page object after step 2, from `MainOldY2Post`), `slot2_step3` / `ipbPage_step3` (slot 2 in `OS` and the page object after step 3).
Premises: hypotheses only: the record's form, the three facts of `g` that `mainOld_y2` gives (`OS`, `Uq`, the page object), `Post3`'s heap agreement, `RunCtx` at `y`. No [P]/[S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add
local notation "RT" => (bwv RTb)

variable {g g1 : S1aG BS} {H' : Heap} {q y : BS} {t : U64}

/-- A word the user steps write is below the RAM untyped region. -/
theorem usrAW_below {bl rl : List (U64 × U64)} (hbl : ∀ p ∈ bl, IPb ≤ p.1.val ∧ p.1.val < IPb + 4096)
    (hrl : ∀ p ∈ rl, p.1.val < 37) {b : U64} (h : UsrAW bl rl RT b) : b.val < UTb := by
  rcases h with ⟨p, hp, e⟩ | ⟨p, hp, e⟩ | e
  · have := hbl p hp
    rw [e] at this; omega
  · rw [e, ut_regVal p.1 (hrl p hp)]; have := hrl p hp; omega
  · rw [e, ut_regVal layout.reg.FAULT_IP (by simp [layout.reg.FAULT_IP])]
    simp [layout.reg.FAULT_IP]

theorem bl4_ipb : ∀ p ∈ bl4 (bwv IPb), Aligned p.1 ∧ IPb ≤ p.1.val ∧ p.1.val < IPb + 4096 := by
  intro p hp
  have eI : (bwv IPb).val = IPb := vIP
  have at_ : ∀ k : U64, k.val < 4096 → k.val % 8 = 0 →
      Aligned (wa (bwv IPb) k) ∧ IPb ≤ (wa (bwv IPb) k).val ∧ (wa (bwv IPb) k).val < IPb + 4096 := by
    intro k hk h8
    have e : (wa (bwv IPb) k).val = IPb + k.val := by
      rw [core.num.U64.wrapping_add_val_eq, eI]
      exact Nat.mod_eq_of_lt (by simp only [U64.size_def, U64.numBits, UScalar.size, UScalarTy.numBits]; omega)
    refine ⟨?_, by omega, by omega⟩
    show (wa (bwv IPb) k).val % 8 = 0
    omega
  simp only [bl4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact at_ _ (by simp) (by simp)

/-- The slot-2 cap slot of the root thread is an `OS` slot after step 3. -/
theorem slot2_step3 (hg : g1 = tcbG g H' q t) (hOS : g.OS = w1OS KB IB 1) : slotIdx RT 2#u64 ∈ g1.OS := by
  rw [hg]
  refine s1aRtSlots_sub _ _ ?_
  rw [hOS]; exact Or.inl (Or.inr ⟨2#u64, by simp, rfl⟩)

/-- The IPC-buffer page object is kept by step 3. -/
theorem ipbPage_step3 (hheap : ∀ x, x ≠ t → g1.H x = g.H x) (hIP : g.H (bwv IPb) = some (.other 12))
    (ht : UTb + 128 ≤ t.val) : g1.H (bwv IPb) = some (.other 12) := by
  rw [hheap _ (fun h => by have := congrArg UScalar.val h; rw [vIP] at this; omega), hIP]

/-- `HeapOK` and `SlotPlaced` at any exit state of the run. -/
theorem heap_slots_of_exit {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    (exit : S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y) :
    HeapOK g1.H ∧ SlotPlaced g1.H g1.OS := by
  obtain ⟨⟨Ac, Ub, D⟩, -⟩ := exit
  exact ⟨D.ch.del.heap, D.ch.col.«case».slot⟩

/-- The record facts `usrApart_of` and `usr6_of_step3` ask of `g`, at the record after step 2. -/
theorem usrFacts_y2 {r mt sl : U64} {uw : U64 → U64} {Re bits : U64 → Nat} {n : U64} {a : WA} {Pp : Set U64} {H'' : Heap}
    {OS1 : Set U64} {q0 : BS} {aligned nt us win : U64} {g' : S1aG BS} {res : Bool} {s' : BS} {a' a1 a2 : WA} {y2 : BS} {a4 : WA}
    (P : MainOldY2Post r mt sl uw Re bits n a Pp H'' OS1 q0 aligned nt us win g' res s' a' a1 a2 y2 a4) :
    g'.OS = w1OS KB IB 1 ∧ g'.Uq = w1Ub ∧ g'.H (bwv IPb) = some (.other 12) := by
  obtain ⟨c, -⟩ := P
  unfold CfgTwoPost at c
  obtain ⟨-, -, -, -, -, -, -, -, hframe, hg', -, -, -, -, -, -, -, -, -, hOS, -⟩ := c
  refine ⟨hOS, by rw [hg'], ?_⟩
  rw [hframe _ (fun h => by have := congrArg UScalar.val h; rw [vIP, vUT] at this; omega)]
  exact ipb_heap

theorem usrApart_of {sl mcp : U64} (hg : g1 = tcbG g H' q t) (hOS : g.OS = w1OS KB IB 1) (hUq : g.Uq = w1Ub)
    (hIP : g.H (bwv IPb) = some (.other 12)) (hheap : ∀ x, x ≠ t → g1.H x = g.H x) (ht : UTb + 128 ≤ t.val)
    (R : RunCtx bst g1.H.tcbs (bwv RTb) (bwv SCb) (bwv RRb) (bwv IPb) y) (hk : bL.ksb y = KB) (hc : bL.cpu y = 0#u64) :
    UsrApart g1 (mainBootP t sl) y (bwv IPb) mcp := by
  have hUq1 : g1.Uq = w1Ub := by rw [hg]; exact hUq
  have hOS1 : ∀ z ∈ g1.OS, z ∈ w1OS KB IB 1 ∨ (t.val ≤ z.val ∧ z.val + 32 ≤ t.val + 4096) := by
    intro z hz
    rw [hg] at hz
    exact (s1aRtSlots_tcb z hz).imp_left (fun h => hOS ▸ h)
  have h4 : ∀ p ∈ bl4 (bwv IPb), IPb ≤ p.1.val ∧ p.1.val < IPb + 4096 := fun p hp => (bl4_ipb p hp).2
  have h5 : ∀ p ∈ bl5 (bwv IPb), IPb ≤ p.1.val ∧ p.1.val < IPb + 4096 := fun p hp => by
    obtain ⟨p', hp', e⟩ := bl5_addr hp
    rw [← e]; exact h4 p' hp'
  have ap : ∀ bl rl : List (U64 × U64), (∀ p ∈ bl, IPb ≤ p.1.val ∧ p.1.val < IPb + 4096) → (∀ p ∈ rl, p.1.val < 37) →
      ∀ b, UsrAW bl rl RT b → ∀ z ∈ g1.OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32) := by
    intro bl rl hbl hrl b hb z hz
    rcases hOS1 z hz with h | h
    · exact usrAW_osApart hbl hrl hb h
    · have := usrAW_below hbl hrl hb
      omega
  refine { page := ?_, off := bufOff_bl4 hk hc ht, os := ?_ }
  · refine ⟨⟨bwv IPb, slotIdx RT 2#u64, .Small, 3#u64, false, false, 0#u64, 0#u64, 12#u64,
      ipbPage_step3 hheap hIP ht, slot2_step3 hg hOS, R.ibcap, rfl, by simp, ?_⟩⟩
    intro p hp
    have hp' := bl4_ipb p hp
    refine ⟨?_, hp'.1, ?_, ?_, ?_⟩
    · rw [hUq1]; exact ⟨hp'.1, Or.inr (Or.inl ⟨hp'.2.1, by have := hp'.2.2; omega⟩)⟩
    · rw [vIP]; exact hp'.2.1
    · rw [vIP]; have := hp'.2.2; omega
    · intro z hz
      rcases hOS1 z hz with h | h
      · exact ipb_pageOsApart hp'.2.1 hp'.2.2 h
      · have := hp'.2.2
        omega
  · intro b hb z hz
    rcases hb with hb | hb
    · exact ap _ _ h4 (rl4_lt mcp) b hb z hz
    · exact ap _ _ h5 rl5_lt b hb z hz

theorem usr6_of_step3 {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    {sl ip sp : U64} (hg : g1 = tcbG g H' q t) (hOS : g.OS = w1OS KB IB 1)
    (hIP : g.H (bwv IPb) = some (.other 12)) (hheap : ∀ x, x ≠ t → g1.H x = g.H x) (ht : UTb + 128 ≤ t.val)
    (exit : S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y)
    (R : RunCtx bst g1.H.tcbs (bwv RTb) (bwv SCb) (bwv RRb) (bwv IPb) y) :
    Usr6 g1 (mainBootP t sl) y ip sp := by
  have h := heap_slots_of_exit exit
  exact usr6_of h.1 h.2 R.inT R.taddr (ipbPage_step3 hheap hIP ht) (slot2_step3 hg hOS) R.ibcap

end

end Fl4ProofsA64.P3.Wit
