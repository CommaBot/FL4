/-
P1 (aarch64, V2 S6): **`UserOK` across the heap-growing arms** (Untyped Retype, ASIDControl MakePool), the gap
`S1aCEnt.lean` and `S1aRetype.lean` record.

**Finding.** `UserOK` over the grown heap does not follow from `UserOK` over the old one *at the same user words
`U`*, and no premise on `U` can fix that at the boot witness: at `w1` the user words `w1U` are exactly the RAM
untyped region `[UTb, UTb + 2^20)` (`BootW1.w1U`), so a premise "`U` misses the source untyped's region" is false
there (`epw_premise_false_at_w1`). A retype of a kernel object inside the region makes some words of `U` object words.
The true statement shrinks `U`: the words left are those off the created window. It needs no premise.

* **`UtEnd.userOK`**: at a creation's end (`UtEnd`, `UtX`), `UserOK` over `H'` for `U` minus the window
  `[aligned, aligned + win · 2^z)` the new objects fill (all of them lie in it, inside the source region).
* **`UtEnd.userOK_of_disj`**: with the premise "`U` misses the source region" `U` itself (`UserOK.mono`).
* **`untyped.decode.s1aUser`** / **`syscall.decode_invocation.untyped_s1aUser`**: the untyped arm: some `H'`, `OS'`
  with `SysL` and `UserOK` for `U` minus an interval inside the source region (empty if nothing was created).
* **`UserOK.poolH`** / **`vspace.makePool.finUser`**: MakePool: `UserOK` over `PoolH (H.drop R) p sb` for `U` minus the
  pool's region `[p, p + 2^sb)`.

Named premises: none beyond the arms' own (`DecPre`, `SysPlace`, `SysL`, ...). New module; no existing statement changes.
-/
import Fl4ProofsA64.P1.S1aRetype
import Fl4ProofsA64.P1.MdbPoolA
import Fl4ProofsA64.P1.BootW1
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Rp Nt : Set U64}

/-- `UserOK` is monotone in the user words. -/
theorem UserOK.mono {T Ω : Set U64} {H : Heap} {U1 U2 : Set U64} {s : S} (h : UserOK st T Cs Ω H U2 s)
    (hs : U1 ⊆ U2) : UserOK st T Cs Ω H U1 s := fun b hb => h b (hs hb)

namespace W7
namespace R
namespace ST

section ends
variable {s0 s1 s' : S} {slot p sb aligned nt us dest off win : U64} {dev : Bool} {H1 H' : Heap} {OS OS1 : Set U64}
  {lo hi : Nat}

/-- **`UserOK` at a creation's end, for `U` minus the created window** (module docstring). -/
theorem UtEnd.userOK {Uw : Set U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hU : UserOK st H.tcbs Cs H.omega H Uw s0) :
    UserOK st H'.tcbs Cs H'.omega H' {b | b ∈ Uw ∧ ¬ (aligned.val ≤ b.val ∧
      b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val)} s' := by
  have hks := U.ksb
  have new : ∀ q k, H' q = some k → H q = some k ∨ (aligned.val ≤ q.val ∧
      q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val ∧ q.val % 8 = 0) := by
    intro q k hq
    rcases U.ex q k hq with h1 | ⟨hd, j, hj, rfl, hk⟩
    · exact Or.inl (U.sub q k h1)
    right
    have hb := newKind_bitsA hk U.A.hn X.us64
    have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
    obtain ⟨e1, e2⟩ := bj_facts hj hfit
    have h8 : 8 ∣ 2 ^ (zA nt.val us).val := by
      have := Nat.pow_dvd_pow 2 (show 3 ≤ (zA nt.val us).val by have := U.A.z4; omega)
      simpa using this
    have h8j : 8 ∣ j * 2 ^ (zA nt.val us).val := Dvd.dvd.mul_left h8 j
    have hal := U.A.al
    rw [hb]
    refine ⟨?_, e2, ?_⟩
    · rw [e1]; omega
    · rw [e1]; omega
  intro b hb
  obtain ⟨hb1, hb2⟩ := hb
  have h0 := hU b hb1
  have hO : OutsideObjs st H.tcbs Cs s' b := h0.1.ksb hks
  refine ⟨⟨hO.1, fun t ht => ?_, hO.2.2⟩, fun hom => ?_, fun e he => ?_⟩
  · have ht' : H' t = some .tcb := ht
    rcases new t _ ht' with h | ⟨l1, l2, -⟩
    · exact hO.2.1 t h
    · have : HKind.bits .tcb = 12 := rfl
      rw [this] at l2
      omega
  · obtain ⟨hal, q, k, hq, hk, hin⟩ := hom
    rcases new q k hq with h | ⟨l1, l2, -⟩
    · exact h0.2.1 ⟨hal, q, k, h, hk, hin⟩
    · exact hb2 ⟨by have := hin.1; omega, by have := hin.2; omega⟩
  · have hal : b.val % 8 = 0 := h0.1.1
    rcases he with he | he
    · rcases new e _ he with h | ⟨l1, l2, l3⟩
      · exact h0.2.2 e (Or.inl h)
      · have : HKind.bits .ep = 4 := rfl
        rw [this] at l2
        omega
    · rcases new e _ he with h | ⟨l1, l2, l3⟩
      · exact h0.2.2 e (Or.inr h)
      · have : HKind.bits .ntfn = 6 := rfl
        rw [this] at l2
        omega

/-- **With the premise that `U` misses the source region** `U` itself is kept. -/
theorem UtEnd.userOK_of_disj {Uw : Set U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hU : UserOK st H.tcbs Cs H.omega H Uw s0) (hUt : ∀ b ∈ Uw, ¬ (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val)) :
    UserOK st H'.tcbs Cs H'.omega H' Uw s' :=
  (U.userOK X hU).mono fun b hb => ⟨hb, fun ⟨h1, h2⟩ => hUt b hb ⟨le_trans U.A.pa h1,
    lt_of_lt_of_le h2 U.A.aw⟩⟩

end ends

/-! ## The untyped arm -/

section top
variable {A : Type _} {ar : machine.Arch A}

/-- **The untyped arm keeps `UserOK` for `U` minus the window it created** (module docstring): the window
`[lo, hi)` lies in the source untyped's region (empty if nothing is created). -/
theorem untyped.decode.s1aUser (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64) (lo hi : Nat), SysL st H' Cs OS' ia ie s' ∧
        (lo < hi → p.val ≤ lo ∧ hi ≤ p.val + 2 ^ sb.val) ∧
        UserOK st H'.tcbs Cs H'.omega H' {b | b ∈ U ∧ ¬ (lo ≤ b.val ∧ b.val < hi)} s' ⦄ := by
  have := untyped.decode.sysLX hA D P B hcap hfm a lbl len buf
    (fun H' _ s' => ∃ lo hi : Nat, (lo < hi → p.val ≤ lo ∧ hi ≤ p.val + 2 ^ sb.val) ∧
      UserOK st H'.tcbs Cs H'.omega H' {b | b ∈ U ∧ ¬ (lo ≤ b.val ∧ b.val < hi)} s')
    ⟨0, 0, fun h => absurd h (lt_irrefl _), D.user.mono (U1 := {b | b ∈ U ∧ ¬ ((0 : Nat) ≤ b.val ∧ b.val < 0)}) fun b hb => hb.1⟩
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ E X =>
      ⟨_, _, fun _ => ⟨E.A.pa, E.A.aw⟩, E.userOK X D.user⟩
  exact WP.spec_mono this fun r h => by
    obtain ⟨H', OS', hS, lo, hi, h1, h2⟩ := h
    exact ⟨H', OS', lo, hi, hS, h1, h2⟩

/-- **The untyped arm of `decode_invocation`** (as `untyped_s1a`). -/
theorem syscall.decode_invocation.untyped_s1aUser (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s0 a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64) (lo hi : Nat), SysL st H' Cs OS' ia ie s' ∧
        (lo < hi → p.val ≤ lo ∧ hi ≤ p.val + 2 ^ sb.val) ∧
        UserOK st H'.tcbs Cs H'.omega H' {b | b ∈ U ∧ ¬ (lo ≤ b.val ∧ b.val < hi)} s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  exact untyped.decode.s1aUser hA D P B hcap hfm a lbl len buf

end top

/-! ## MakePool -/

section pool
variable {OS Vc Ub Pt U Ac : Set U64} {ia ie : Nat} {R : U64 → Prop}

/-- **`UserOK` over the pool heap**, for `U` minus the pool's region. -/
theorem UserOK.poolH {Uw : Set U64} {p : U64} {sb : Nat} {s s' : S}
    (hU : UserOK st H.tcbs Cs H.omega H Uw s) (hks : L.ksb s' = L.ksb s) :
    UserOK st (PoolH (H.drop R) p sb).tcbs Cs (PoolH (H.drop R) p sb).omega (PoolH (H.drop R) p sb)
      {b | b ∈ Uw ∧ ¬ (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb)} s' := by
  have hc : ∀ q k, PoolH (H.drop R) p sb q = some k → (q = p ∧ k = .other sb) ∨ H q = some k := by
    intro q k h
    rcases Heap.add_eq_some.1 h with ⟨h1, h2⟩ | ⟨-, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Heap.drop_eq_some.1 h2).2
  intro b ⟨hb1, hb2⟩
  have h0 := hU b hb1
  have hO := h0.1.ksb hks
  refine ⟨⟨hO.1, fun t ht => ?_, hO.2.2⟩, fun hom => ?_, fun e he => ?_⟩
  · have ht' : PoolH (H.drop R) p sb t = some .tcb := ht
    rcases hc t _ ht' with ⟨-, h⟩ | h
    · cases h
    · exact hO.2.1 t h
  · obtain ⟨hal, q, k, hq, hk, hin⟩ := hom
    rcases hc q k hq with ⟨rfl, rfl⟩ | h
    · exact hb2 hin
    · exact h0.2.1 ⟨hal, q, k, h, hk, hin⟩
  · rcases he with he | he
    · rcases hc e _ he with ⟨-, h⟩ | h
      · cases h
      · exact h0.2.2 e (Or.inl h)
    · rcases hc e _ he with ⟨-, h⟩ | h
      · cases h
      · exact h0.2.2 e (Or.inr h)

set_option maxHeartbeats 4000000 in
/-- **ASIDControl MakePool keeps `UserOK` for `U` minus the pool's region** (`finWIX`'s hypotheses; the pool heap). -/
theorem vspace.makePool.finUser {s0 : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot x v p sb fi base i : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (Y : SymL st H Cs s0) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hx : x ∈ OS) (hxc : SlotCov st OS s0 x) (hcx : capA st s0 x = .Untyped p sb fi false)
    (hsb : sb = fl4_abi.consts.bits.ASID_POOL)
    (he : cdt.ensure_no_children st s0 x = ok (core.result.Result.Ok ()))
    (hv : v ∈ OS) (hvc : SlotCov st OS s0 v) (hvB : v ∉ BufS H.tcbs) (hvE : v ∉ EptS H.tcbs)
    (hv0 : capA st s0 v = .Null) :
    sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART ⦃ s1 =>
      obj.Slot.set_cap st x s1 (.Untyped p sb 4096#u64 false) ⦃ s2 => st.clear_free s2 p 4096#u64 ⦃ s3 =>
        cdt.insert st s3 (.AsidPool p base) x v ⦃ s4 => vspace.set_asid_table st s4 i p ⦃ s5 =>
          UserOK st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).tcbs Cs
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).omega
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val)
            {b | b ∈ U ∧ ¬ (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val)} s5 ⦄ ⦄ ⦄ ⦄ ⦄ :=
  WP.spec_mono (vspace.makePool.finWIX (base := base) (i := i) D P B Y hvr hx hxc hcx hsb he hv hvc hvB hvE hv0)
    fun _ h1 => WP.spec_mono h1 fun _ h2 => WP.spec_mono h2 fun _ h3 => WP.spec_mono h3 fun _ h4 =>
      WP.spec_mono h4 fun _ h5 => UserOK.poolH D.user h5.2.2.1.ksb

end pool


end ST
end R
end W7

end

end Fl4ProofsA64.P1

/-! ## Non-vacuity at `w1` -/

namespace Fl4ProofsA64.P1.W7.R.ST.BootWit
open Fl4ProofsA64.P1.W7.R.ST

/-- **A premise "`U` misses the source untyped's region" is false at `w1`**: its user words `w1U` are the RAM
untyped's region `[UTb, UTb + 2^20)` itself. -/
theorem w1U_meets_region : ∃ b ∈ w1U, UTb ≤ b.val ∧ b.val < UTb + 2 ^ 20 :=
  ⟨18446605535244451840#u64, ⟨by decide, by decide, by decide⟩, by decide, by decide⟩

/-- **The shrunk user set is not empty at `w1`**: retyping one 4 KiB object at the region's base leaves user words
(`w1U` minus the window `[UTb, UTb + 1 · 2^12)`). -/
theorem w1U_window_nonempty :
    ∃ b, b ∈ {b | b ∈ w1U ∧ ¬ (UTb ≤ b.val ∧ b.val < UTb + 1 * 2 ^ 12)} :=
  ⟨18446605535244455936#u64, ⟨⟨by decide, by decide, by decide⟩, by decide⟩⟩

end Fl4ProofsA64.P1.W7.R.ST.BootWit
