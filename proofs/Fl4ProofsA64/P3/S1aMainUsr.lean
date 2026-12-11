import Fl4ProofsA64.P3.S1aRunUser2
import Fl4ProofsA64.P3.S1aActCfgPre

/-!
P3 (aarch64, W36 slot 4): **the user step of the main line, for any lists of IPC-buffer words and registers** (`ipb_pageOsApart`, `usrAW_osApart`, `ipb_usrPage`) — the witness facts `run_next_user` needs, step independent.

The root thread's IPC buffer is the page object `IPb` (`.other 12`, `w1H_pg`, `HK`); its words are `Uq` words (`w1Ub`), off every `OS` slot, and covered by the `Frame` cap of the thread's slot 2.
* `ipb_pageOsApart`: a word of the page lies in no `OS` slot;
* `usrAW_osApart`: the written words (`UsrAW bl rl RT`: buffer words in the page, registers `< 37` of the root thread, the prefix's `FAULT_IP`) lie in no `OS` slot (the hypothesis `hAp` of `run_next_user`);
* `ipb_usrPage`: `UsrPage g₁ y bl` for the root thread of the witness: `g₁.H IPb = other 12`, `g₁.OS = w1OS`, `g₁.Uq = w1Ub`, slot 2 `= Frame IPb`, buffer words in the page.
Premises: hypotheses only. No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "RT" => (bwv RTb)

/-- **A word of the IPC-buffer page lies in no `OS` slot.** -/
theorem ipb_pageOsApart {b z : U64} (hb1 : IPb ≤ b.val) (hb2 : b.val < IPb + 4096) (hz : z ∈ w1OS KB IB 1) :
    ¬ (z.val ≤ b.val ∧ b.val < z.val + 32) := by
  have hk := kbv
  have hi := ibv
  rcases w1OS_val lay1 hz with ⟨t, c, i, -, hc, et, hi', -, ex⟩ | ⟨i, hi', -, ex⟩ | ⟨i, hi', ex⟩ | ⟨j, hj, -, ex⟩ <;>
    (intro ⟨h1, h2⟩; omega)

/-- **The written words of a user step lie in no `OS` slot** (buffer words in the page, registers `< 37` of the root thread). -/
theorem usrAW_osApart {bl rl : List (U64 × U64)} (hbl : ∀ p ∈ bl, IPb ≤ p.1.val ∧ p.1.val < IPb + 4096)
    (hrl : ∀ p ∈ rl, p.1.val < 37) {b z : U64} (h : UsrAW bl rl RT b) (hz : z ∈ w1OS KB IB 1) :
    ¬ (z.val ≤ b.val ∧ b.val < z.val + 32) := by
  have hk := kbv
  have hi := ibv
  have hb : (IPb ≤ b.val ∧ b.val < IPb + 4096) ∨ (RTb + 256 ≤ b.val ∧ b.val < RTb + 256 + 8 * 37) := by
    rcases h with ⟨p, hp, e⟩ | ⟨p, hp, e⟩ | e
    · exact Or.inl (e ▸ hbl p hp)
    · right; rw [e, ut_regVal p.1 (hrl p hp)]; have := hrl p hp; omega
    · right; rw [e, ut_regVal layout.reg.FAULT_IP (by simp [layout.reg.FAULT_IP])]
      have : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
      omega
  rcases w1OS_val lay1 hz with ⟨t, c, i, -, hc, et, hi', -, ex⟩ | ⟨i, hi', -, ex⟩ | ⟨i, hi', ex⟩ | ⟨j, hj, -, ex⟩ <;>
    (intro ⟨h1, h2⟩; omega)

/-- **`UsrPage` at the root thread of the witness** (module docstring). -/
theorem ipb_usrPage {g1 : S1aG BS} {y : BS} {bl : List (U64 × U64)} (hH : g1.H (bwv IPb) = some (.other 12))
    (hOS : g1.OS = w1OS KB IB 1) (hUq : g1.Uq = w1Ub)
    (hc : capA bst y (slotIdx RT 2#u64) = .Frame (bwv IPb) .Small 3#u64 false false false 0#u64 0#u64)
    (hal : ∀ p ∈ bl, Aligned p.1) (hbl : ∀ p ∈ bl, IPb ≤ p.1.val ∧ p.1.val < IPb + 4096) : UsrPage g1 y bl := by
  refine ⟨⟨bwv IPb, slotIdx RT 2#u64, .Small, 3#u64, false, false, 0#u64, 0#u64, 12#u64, hH, ?_, hc, rfl, by simp, ?_⟩⟩
  · rw [hOS]; exact Or.inl (Or.inr ⟨2#u64, by simp, rfl⟩)
  · intro p hp
    refine ⟨?_, hal p hp, ?_, ?_, ?_⟩
    · rw [hUq]; exact ⟨hal p hp, Or.inr (Or.inl ⟨(hbl p hp).1, by have := (hbl p hp).2; omega⟩)⟩
    · rw [vIP]; exact (hbl p hp).1
    · rw [vIP]; have := (hbl p hp).2; omega
    · intro z hz
      rw [hOS] at hz
      exact ipb_pageOsApart (hbl p hp).1 (hbl p hp).2 hz

end

end Fl4ProofsA64.P3.Wit
