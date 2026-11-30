/-
P1 (aarch64, gen 139, item 3): **`OSOK` over the grown slot set `OS1 ∪ NewSl …` at a creation's end** (the S1a
interface's `EntryInvA.os` after a retype; MdbGrowN's `NewSl`).

Route: MdbLiveU's `UtEnd` gains two creation-start fields (ruled-OK, as R3): **`os1`** (`OSOK H1.tcbs H1.omega
H.frame OS1`, `CrtP.os`; at the reset's preempted exit `OSOK.dropR`) and **`hp1`** (`HeapOK H1`, `CrtP.heap` /
`HeapOK.drop`). No `HeapOK H'` is needed: the new objects of one retype all have the one kind `newKind nt` (TCBs or
`other` CNodes for the slot-holding kinds), and they lie in the window inside the hole.

* `UtEnd.wordOff`: every word of a kept slot lies in a kept object, so off the hole (`hole`, `hp1.fits` for the TCB
  words).
* **`UtEnd.osok`**: `OSOK H'.tcbs H'.omega H'.frame (OS1 ∪ NewSl dev nt us aligned win)` — the kept slots by
  `os1.mono` (`CapW` over the grown sets: a TCB stays a TCB, an `Ω` word stays one, and a new frame-kind object lies
  in the hole, off every kept word); the new TCB slots `t + 32 i` (`i < 7`) are `TLow` words of a new TCB
  (`UtEnd.hn`), the new CNode slots are `Ω \ frame` words of the new `other (us + 5)` object (`UtEnd.newo`; an old
  object is off the hole, a new one is `other`); fit / pairwise apartness by the window arithmetic (`bj_facts`); the
  kept slots apart from the new ones by `wordOff` and 8-alignment; nonzero from `0 < aligned`.
* Top **`untyped.decode.osokN`**: `untyped::decode` ends (every creation end and error exit) with `SysL` and `OSOK` of
  the grown slot set over the grown heap (MdbGrowN's `sysLN`; `0 < aligned` from `A64Layout.ut0` and `CrtA.pa`).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbFrUt
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs Rp Nt OS : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

section ends
variable {s0 s1 s' : S} {slot p sb aligned nt us dest off win : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64}
  {lo hi : Nat}

/-- **Every word of a kept slot is off the hole** (it lies in a kept object). -/
theorem UtEnd.wordOff (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    {x : U64} (hx : x ∈ OS1) {o : U64} (ho : o.val < 32) (h8 : o.val % 8 = 0) :
    ¬ (lo ≤ x.val + o.val ∧ x.val + o.val < hi) := by
  rintro ⟨g1, g2⟩
  have hv : (wa x o).val = x.val + o.val := wv (U.os1.fit x hx) ho
  rcases U.os1.cw hx ho h8 with ⟨t, ht, K, hK, e⟩ | ⟨⟨-, q, k, hq, -, h1, h2⟩, -⟩
  · have ht' : H1 t = some .tcb := ht
    have hf := U.hp1.fits t _ ht'
    have hh := U.hole t _ ht'
    have h4 : (2 : Nat) ^ HKind.tcb.bits = 4096 := rfl
    rw [h4] at hf hh
    have ev : (wa x o).val = t.val + K.val := by rw [e, wa_val]; exact Nat.mod_eq_of_lt (by omega)
    omega
  · have := U.hole q k hq; omega

set_option maxHeartbeats 4000000 in
/-- **`OSOK` of the grown slot set over the grown heap** (module docstring). -/
theorem UtEnd.osok (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (X : UtX H H1 lo hi us) (hp : 0 < aligned.val) :
    OSOK H'.tcbs H'.omega H'.frame (OS1 ∪ NewSl dev nt us aligned win) := by
  have hpf := U.A.pf
  have haw := U.A.aw
  have hal := U.A.al
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := by omega
  have hz4 := U.A.z4
  have hz12 : nt.val = 1 → (zA nt.val us).val = 12 := fun h1 => by rw [h1]; exact zA_1 us
  have hz5 : nt.val = 4 → (zA nt.val us).val = us.val + 5 := fun h4 => by
    rw [h4]; simp [zA, core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; have := X.us64; omega
  have hP : 2 ^ (us.val + 5) = 2 ^ us.val * 32 := by rw [pow_add]; norm_num
  -- the old words keep their class over the grown sets
  have old : ∀ w, W7.CapW H1.tcbs H1.omega H.frame w → W7.CapW H'.tcbs H'.omega H'.frame w := by
    rintro w (⟨t, ht, K, hK, e⟩ | ⟨⟨ha, q, k, hq, hk, hin⟩, hn⟩)
    · exact Or.inl ⟨t, U.grow t .tcb ht, K, hK, e⟩
    · refine Or.inr ⟨⟨ha, q, k, U.grow q k hq, hk, hin⟩, ?_⟩
      rintro ⟨-, q', k', hq', hk', hin'⟩
      rcases U.ex q' k' hq' with h1 | ⟨hd, j, hj, rfl, hk2⟩
      · exact hn ⟨ha, q', k', U.sub q' k' h1, hk', hin'⟩
      · have hb := newKind_bitsA hk2 U.A.hn X.us64
        obtain ⟨hv, hle⟩ := bj_facts hj hfit
        obtain ⟨wl, wh⟩ := U.whR hd
        have := U.hole q k hq
        obtain ⟨i1, i2⟩ := hin
        obtain ⟨i1', i2'⟩ := hin'
        rw [hb] at i2'
        omega
  -- a new slot: its place in the window
  have pl : ∀ y ∈ NewSl dev nt us aligned win, dev = false ∧ ∃ j, j < win.val ∧ ∃ i : Nat,
      y.val = aligned.val + j * 2 ^ (zA nt.val us).val + 32 * i ∧ 32 * i + 32 ≤ 2 ^ (zA nt.val us).val ∧
      aligned.val + j * 2 ^ (zA nt.val us).val + 2 ^ (zA nt.val us).val ≤
        aligned.val + win.val * 2 ^ (zA nt.val us).val := by
    rintro y ⟨hd, j, hj, i, hi, hy⟩
    obtain ⟨hv, hle⟩ := bj_facts hj hfit
    refine ⟨hd, j, hj, i, by rw [hy, hv], ?_, by rw [← hv]; exact hle⟩
    rcases hi with ⟨h1, hi⟩ | ⟨h4, hi⟩
    · rw [hz12 h1, show (2 : Nat) ^ 12 = 4096 by norm_num]; omega
    · rw [hz5 h4, hP]
      have : (i + 1) * 32 ≤ 2 ^ us.val * 32 := Nat.mul_le_mul_right _ hi
      omega
  have hjz : ∀ j : Nat, (j * 2 ^ (zA nt.val us).val) % 8 = 0 := fun j => by
    have h8 : 2 ^ 3 ∣ 2 ^ (zA nt.val us).val := Nat.pow_dvd_pow 2 (by omega)
    exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left h8 j)
  have hy8 : ∀ y ∈ NewSl dev nt us aligned win, y.val % 8 = 0 := fun y hy => by
    obtain ⟨-, j, -, i, hyv, -⟩ := pl y hy
    have := hjz j
    omega
  -- the new slots' words
  have nw : ∀ y ∈ NewSl dev nt us aligned win, W7.SlotW H'.tcbs H'.omega H'.frame y := by
    intro y hy
    refine ⟨hy8 y hy, fun o ho h8 => ?_⟩
    obtain ⟨hd, j, hj, i, hi, hyv⟩ := hy
    obtain ⟨hv, hle⟩ := bj_facts hj hfit
    obtain ⟨wl, wh⟩ := U.whR hd
    rcases hi with ⟨h1, hi⟩ | ⟨h4, hi⟩
    · -- a TCB slot: low words of the new TCB
      have h4096 : 2 ^ (zA nt.val us).val = 4096 := by rw [hz12 h1]; norm_num
      have hyo : (wa y o).val = y.val + o.val := by rw [wa_val]; exact Nat.mod_eq_of_lt (by omega)
      have hT : H' (bjA aligned (zA nt.val us) j) = some .tcb := U.hn hd j hj .tcb (by rw [h1]; simp [newKind])
      refine Or.inl ⟨bjA aligned (zA nt.val us) j, hT, ⟨BitVec.ofNat 64 (32 * i + o.val)⟩, ?_, ?_⟩
      · show (BitVec.ofNat 64 (32 * i + o.val)).toNat < 224
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * i + o.val < 2 ^ 64)]; omega
      · apply UScalar.eq_of_val_eq
        rw [hyo, wa_val]
        show _ = ((bjA aligned (zA nt.val us) j).val + (BitVec.ofNat 64 (32 * i + o.val)).toNat) % 2 ^ 64
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * i + o.val < 2 ^ 64)]
        rw [Nat.mod_eq_of_lt (by omega : (bjA aligned (zA nt.val us) j).val + (32 * i + o.val) < 2 ^ 64)]
        omega
    · -- a CNode slot: a word of the new `other` object, of no frame object
      have hZ : 2 ^ (zA nt.val us).val = 2 ^ us.val * 32 := by rw [hz5 h4, hP]
      have hi32 : (i + 1) * 32 ≤ 2 ^ us.val * 32 := Nat.mul_le_mul_right _ hi
      have hyo : (wa y o).val = y.val + o.val := by rw [wa_val]; exact Nat.mod_eq_of_lt (by omega)
      have hO : H' (bjA aligned (zA nt.val us) j) = some (.other (us.val + 5)) := (U.newo j hj h4).2
      have hj8 := hjz j
      have hIn : InObj (bjA aligned (zA nt.val us) j) (.other (us.val + 5)) (wa y o) := by
        unfold InObj; rw [hyo]; simp only [HKind.bits]; rw [hP]; constructor <;> omega
      have hA8 : Aligned (wa y o) := by show (wa y o).val % 8 = 0; rw [hyo]; omega
      refine Or.inr ⟨⟨hA8, bjA aligned (zA nt.val us) j, _, hO, Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)), hIn⟩, ?_⟩
      rintro ⟨-, q', k', hq', hk', hin'⟩
      obtain ⟨i1, i2⟩ := hin'
      rw [hyo] at i1 i2
      rcases U.ex q' k' hq' with h1 | ⟨-, j2, -, rfl, hk2⟩
      · have := U.hole q' k' h1; omega
      · rw [h4] at hk2
        have ek : k' = .other (us.val + 5) := by
          simp [newKind] at hk2; first | exact hk2.symm | exact hk2
        subst ek
        rcases hk' with h | ⟨z, h⟩ | ⟨h, -⟩ <;> cases h
  -- the new slot set
  have N : OSOK H'.tcbs H'.omega H'.frame (NewSl dev nt us aligned win) := by
    refine ⟨nw, fun y hy => ?_, fun y hy y' hy' hne => ?_, fun y hy => ?_⟩
    · obtain ⟨-, j, -, i, hyv, h2, h3⟩ := pl y hy; omega
    · obtain ⟨-, j, -, i, hyv, h2, h3⟩ := pl y hy
      obtain ⟨-, j', -, i', hyv', h2', h3'⟩ := pl y' hy'
      have hne' : y.val ≠ y'.val := fun e => hne (UScalar.eq_of_val_eq e)
      rcases lt_trichotomy j j' with h | rfl | h
      · have := Nat.mul_le_mul_right (2 ^ (zA nt.val us).val) (show j + 1 ≤ j' by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      · omega
      · have := Nat.mul_le_mul_right (2 ^ (zA nt.val us).val) (show j' + 1 ≤ j by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
    · obtain ⟨-, j, -, i, hyv, -, -⟩ := pl y hy
      intro e
      have : y.val = 0 := by rw [e]; rfl
      omega
  refine OSOK.union (U.os1.mono old) N fun x hx y hy => ?_
  obtain ⟨hd, j, -, i, hyv, h2, h3⟩ := pl y hy
  obtain ⟨wl, wh⟩ := U.whR hd
  have hx8 : x.val % 8 = 0 := (U.os1.slot x hx).1
  have h8y := hy8 y hy
  have W0 := U.wordOff hx (o := 0#u64) (by simp) (by simp)
  have W8 := U.wordOff hx (o := 8#u64) (by simp) (by simp)
  have W16 := U.wordOff hx (o := 16#u64) (by simp) (by simp)
  have W24 := U.wordOff hx (o := 24#u64) (by simp) (by simp)
  simp only [show (0#u64 : U64).val = 0 from rfl, show (8#u64 : U64).val = 8 from rfl,
    show (16#u64 : U64).val = 16 from rfl, show (24#u64 : U64).val = 24 from rfl] at W0 W8 W16 W24
  omega

end ends

section top
variable {A : Type _} {ar : machine.Arch A} {ia ie : Nat}

/-- **`untyped::decode` ends with `SysL` and `OSOK` of the grown slot set over the grown heap** (module docstring). -/
theorem untyped.decode.osokN (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ OSOK H'.tcbs H'.omega H'.frame OS' ⦄ := by
  have hc0 : capA st s0 slot = .Untyped p sb fi dev := okinj ((capA_eq s0 slot).symm.trans hcap)
  have hp0 : dev = false → 0 < p.val := fun hd => by
    subst hd; exact B.ly.ut0 slot P.src p sb fi hc0
  have hI : ∀ (H1 H' : Heap) (OS1 : Set U64) (s1 s' : S) (lo hi : Nat) (aligned nt us dest off win : U64),
      UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win → UtX H H1 lo hi us →
        OSOK H'.tcbs H'.omega H'.frame (OS1 ∪ NewSl dev nt us aligned win) := by
    intro H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X
    by_cases hd : dev = false
    · exact E.osok X (lt_of_lt_of_le (hp0 hd) E.A.pa)
    · have hN : NewSl dev nt us aligned win = ∅ := by
        ext y; simp only [Set.mem_empty_iff_false, iff_false]; exact fun hy => hd hy.1
      rw [hN, Set.union_empty]
      refine E.os1.mono fun w hw => ?_
      rcases hw with ⟨t, ht, K, hK, e⟩ | ⟨⟨ha, q, k, hq, hk, hin⟩, hn⟩
      · exact Or.inl ⟨t, E.grow t .tcb ht, K, hK, e⟩
      · refine Or.inr ⟨⟨ha, q, k, E.grow q k hq, hk, hin⟩, ?_⟩
        rintro ⟨-, q', k', hq', hk', hin'⟩
        rcases E.ex q' k' hq' with h1 | ⟨hd', -⟩
        · exact hn ⟨ha, q', k', E.sub q' k' h1, hk', hin'⟩
        · exact hd hd'
  refine WP.spec_mono (untyped.decode.sysLN hA D P B hcap hfm a lbl len buf
    (fun H' OS' _ => OSOK H'.tcbs H'.omega H'.frame OS') P.os
    (fun H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X _ _ =>
      hI H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X)) ?_
  rintro ⟨_, _, _⟩ ⟨H', OS', B', hO'⟩
  exact ⟨H', OS', B', hO'⟩

end top

end ST
end R
end W7

end

end Fl4ProofsA64.P1
