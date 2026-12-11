import Fl4ProofsA64.P3.S1aMainKeep

/-!
P3 (aarch64, W36 slot 2): **`MainDisj`: the main line's address regions are pairwise disjoint** (step-independent), and the word-value lemmas the steps' disjointness premises are proved from.

The mainline objects live in fixed regions: the root thread's TCB `r` (4 KiB), the new TCB `t` (4 KiB), the root thread's SC `rsc` (128 bytes), the root CNode `cn` (`2 ^ 18` bytes), and the node of the current core (`4288` bytes at `nodeAt s cpu 0`). `MainDisj s r t rsc cn` holds their pairwise
disjointness as numeric facts (the regions are address facts, built once from the boot layout and the retype placement; they move with the state only through `ksb` / `cpu`, `MainDisj.node_congr`).
**`RcFoot.val`**: every word of `RcFoot r s` is a TCB-`r` word at one of ten offsets or a node word at one of seven offsets. `waV` / `vStA`: the word values the premises' `omega` steps need.
**`Slots3 cn a b c`**: three root-CNode slots lie in `cn` and are pairwise 32 bytes apart (`OSOK.fit`, `OSOK.disj`).

Instances of `MainDisj` and `Slots3` on the boot witness `w1` are in `S1aMainWit`. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

theorem waV {u k : U64} (h : u.val + k.val < 2 ^ 64) : (wa u k).val = u.val + k.val := by
  rw [wa_valP]; exact Nat.mod_eq_of_lt h

theorem vStA {u : U64} (h : TcbAddr u) : (stA u).val = u.val + 3328 := by
  rw [stA_eq, waV (by have := h.fits; simp; omega)]; simp

/-- **The regions** (module docstring). -/
structure MainDisj (st : machine.Store S) [L : LawfulStore st] (s : S) (r t rsc cn : U64) : Prop where
  tr : TcbAddr r
  tt : TcbAddr t
  trne : t.val ≠ r.val
  scT : rsc.val + 128 ≤ t.val ∨ t.val + 4096 ≤ rsc.val
  scR : rsc.val + 128 ≤ r.val ∨ r.val + 4096 ≤ rsc.val
  cnT : cn.val + 2 ^ 18 ≤ t.val ∨ t.val + 4096 ≤ cn.val
  cnR : cn.val + 2 ^ 18 ≤ r.val ∨ r.val + 4096 ≤ cn.val
  cnSc : cn.val + 2 ^ 18 ≤ rsc.val ∨ rsc.val + 128 ≤ cn.val
  scFit : rsc.val + 128 ≤ 2 ^ 64
  cnFit : cn.val + 2 ^ 18 ≤ 2 ^ 64
  nT : ∀ o : U64, o.val < 4288 → (L.nodeAt s (L.cpu s) o).val < t.val ∨ t.val + 4096 ≤ (L.nodeAt s (L.cpu s) o).val
  nR : ∀ o : U64, o.val < 4288 → (L.nodeAt s (L.cpu s) o).val < r.val ∨ r.val + 4096 ≤ (L.nodeAt s (L.cpu s) o).val
  nSc : ∀ o : U64, o.val < 4288 → (L.nodeAt s (L.cpu s) o).val < rsc.val ∨ rsc.val + 128 ≤ (L.nodeAt s (L.cpu s) o).val
  nCn : ∀ o : U64, o.val < 4288 → (L.nodeAt s (L.cpu s) o).val < cn.val ∨ cn.val + 2 ^ 18 ≤ (L.nodeAt s (L.cpu s) o).val

/-- **The regions move with the state only through `ksb` and `cpu`.** -/
theorem MainDisj.node_congr {s s' : S} {r t rsc cn : U64} (M : MainDisj st s r t rsc cn) (hk : L.ksb s' = L.ksb s)
    (hc : L.cpu s' = L.cpu s) : MainDisj st s' r t rsc cn := by
  have e : ∀ o, L.nodeAt s' (L.cpu s') o = L.nodeAt s (L.cpu s) o := fun o => by rw [hc, nodeAt_of_ksb hk]
  exact { M with
    nT := fun o ho => by rw [e]; exact M.nT o ho
    nR := fun o ho => by rw [e]; exact M.nR o ho
    nSc := fun o ho => by rw [e]; exact M.nSc o ho
    nCn := fun o ho => by rw [e]; exact M.nCn o ho }

/-- **Three root-CNode slots** (module docstring). -/
structure Slots3 (cn a b c : U64) : Prop where
  ha : cn.val ≤ a.val ∧ a.val + 32 ≤ cn.val + 2 ^ 18
  hb : cn.val ≤ b.val ∧ b.val + 32 ≤ cn.val + 2 ^ 18
  hc : cn.val ≤ c.val ∧ c.val + 32 ≤ cn.val + 2 ^ 18
  ab : a.val + 32 ≤ b.val ∨ b.val + 32 ≤ a.val
  ac : a.val + 32 ≤ c.val ∨ c.val + 32 ≤ a.val
  bc : b.val + 32 ≤ c.val ∨ c.val + 32 ≤ b.val

/-- `RcFoot c s` words by value, with the node word's offset (the offset is none of `DEBUG_TCBS`). -/
theorem rcFoot_val' {c : U64} {s : S} {b : U64} (hc : TcbAddr c) (h : RcFoot st c s b) :
    (∃ K : Nat, b.val = c.val + K ∧ (K = 0 ∨ K = 8 ∨ K = 64 ∨ K = 72 ∨ K = 3328 ∨ K = 3456 ∨ K = 3464 ∨ K = 3472 ∨
      K = 3512 ∨ K = 3592)) ∨
    ∃ o : U64, o.val < 4288 ∧ o ≠ layout.node.DEBUG_TCBS ∧ b = L.nodeAt s (L.cpu s) o := by
  have f := hc.fits
  have s0 : (slotIdx c 0#u64).val = c.val := by
    have := slotIdx_val (t := c) (i := 0#u64) f (by simp); simpa using this
  have s2 : (slotIdx c 2#u64).val = c.val + 64 := by
    have := slotIdx_val (t := c) (i := 2#u64) f (by simp); simpa using this
  have w : ∀ k : U64, k.val < 4096 → (wa c k).val = c.val + k.val := fun k hk => waV (by omega)
  have w8 : ∀ y : U64, y.val + 8 < 2 ^ 64 → (wa y 8#u64).val = y.val + 8 := fun y hy => waV (by simpa using hy)
  have vst := vStA hc
  have vin := inqA_val hc
  have vsc : (scA c).val = c.val + 3464 := by unfold scA; rw [w _ (by simp)]; simp
  have vy : (yieldA c).val = c.val + 3472 := by
    show (wa c 3472#u64).val = _; rw [w _ (by simp)]; simp
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · left; exact ⟨0, by rw [h, s0]; simp, Or.inl rfl⟩
  · left; refine ⟨8, ?_, by simp⟩; rw [h, w8 _ (by omega), s0]
  · left; exact ⟨64, by rw [h, s2], by simp⟩
  · left; refine ⟨72, ?_, by simp⟩; rw [h, w8 _ (by omega), s2]
  · left; exact ⟨3328, by rw [h, vst], by simp⟩
  · left; refine ⟨3456, ?_, by simp⟩; rw [h, w _ (by simp)]; simp
  · left; exact ⟨3464, by rw [h, vsc], by simp⟩
  · left; exact ⟨3472, by rw [h, vy], by simp⟩
  · left; refine ⟨3512, ?_, by simp⟩; rw [h, w _ (by simp)]; simp
  · left; exact ⟨3592, by rw [h, vin], by simp⟩
  all_goals
    right
    first
    | exact ⟨layout.node.CUR_THREAD, by simp [layout.node.CUR_THREAD], by simp [layout.node.CUR_THREAD, layout.node.DEBUG_TCBS], h⟩
    | exact ⟨layout.node.IDLE_THREAD, by simp [layout.node.IDLE_THREAD], by simp [layout.node.IDLE_THREAD, layout.node.DEBUG_TCBS], h⟩
    | exact ⟨layout.node.SCHED_ACTION, by simp [layout.node.SCHED_ACTION], by simp [layout.node.SCHED_ACTION, layout.node.DEBUG_TCBS], h⟩
    | exact ⟨layout.node.CUR_SC, by simp [layout.node.CUR_SC], by simp [layout.node.CUR_SC, layout.node.DEBUG_TCBS], h⟩
    | exact ⟨layout.node.REPROGRAM, by simp [layout.node.REPROGRAM], by simp [layout.node.REPROGRAM, layout.node.DEBUG_TCBS], h⟩
    | exact ⟨layout.node.TIMER_MIN, by simp [layout.node.TIMER_MIN], by simp [layout.node.TIMER_MIN, layout.node.DEBUG_TCBS], h⟩
    | exact ⟨layout.node.RELEASE_HEAD, by simp [layout.node.RELEASE_HEAD], by simp [layout.node.RELEASE_HEAD, layout.node.DEBUG_TCBS], h⟩

/-- **`RcFoot r s` words by value.** -/
theorem RcFoot.val {c : U64} {s : S} {b : U64} (hc : TcbAddr c) (h : RcFoot st c s b) :
    (∃ K : Nat, b.val = c.val + K ∧ (K = 0 ∨ K = 8 ∨ K = 64 ∨ K = 72 ∨ K = 3328 ∨ K = 3456 ∨ K = 3464 ∨ K = 3472 ∨
      K = 3512 ∨ K = 3592)) ∨
    ∃ o : U64, o.val < 4288 ∧ b = L.nodeAt s (L.cpu s) o := by
  rcases rcFoot_val' hc h with hl | ⟨o, ho, -, e⟩
  · exact Or.inl hl
  · exact Or.inr ⟨o, ho, e⟩

end

end Fl4ProofsA64.P3
