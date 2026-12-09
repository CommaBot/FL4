/-
P1 (aarch64, A64-P1 completion, Slot 3b): **the entry facts after every decode arm, heap-growing arms included**
(`S1aStepEntGrow`; the sibling of `S1aCEnt`'s `S1aStepEnt`, which covers the heap-keeping arms only).

* **`S1aStepEntGrow st H Cs OS U ia ie s'`**: some heap `H'`, slots `OS'` and user words `U' ⊆ U` with `S1aStepEnt` at
  `H'` / `OS'` / `U'`. The heap-keeping arms take `H' = H`, `OS' = OS`, `U' = U` (`S1aStepEnt.grow`).
* **`untyped.decode.s1aEnt`** / **`syscall.decode_invocation.untyped_s1aEnt`**: the Untyped Retype arm: at every creation's
  end (`sysLNB`, the grown slots `OS1 ∪ NewSl`) `SysL`, `HeapOK` (`S1aRtIn.heapOK`), `BXI` (`UtEnd.blk`), `OSOK`
  (`UtEnd.osok`) and `UserOK` for `U` minus the created window (`UtEnd.userOK`).
* **`OSOK.poolDrop`**, **`syscall.decode_invocation.makePool_s1aEnt`**: the ASIDControl MakePool arm over the pool heap
  `PoolH (H.drop R) p sb`: `SysL` and `BlkOK` from `ArmQIEnd`, `HeapOK` / `ksb` from `PoolPost`, `OSOK` from `OSOK.dropR`,
  `UserOK` for `U` minus the pool's region (`UserOK.poolH`).
* **`syscall.decode_invocation.s1aStepEntGrowAll`**: `s1aStepR2All`'s hypotheses and post over **every**
  `DecArmS1aAll` arm, and `S1aStepEntGrow` (`VsTy` from `S1aStepR2K.vsTy`, the `ks::SIZE` width from `SysL.ly.ksw`).

Named premises: those of `s1aStepR2All`. No new premise. New module; no existing statement changes.
-/
import Fl4ProofsA64.P1.S1aCEnt
import Fl4ProofsA64.P1.S1aCUtDisj
import Fl4ProofsA64.P1.S1aR2RetypeNew
import Fl4ProofsA64.P1.MdbRtBlk
import Fl4ProofsA64.P1.MdbGrowO

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt Pp Tb Hr Te Kt Uq : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add

variable (st) in
/-- **The entry facts after a step that may grow the heap** (module docstring). -/
def S1aStepEntGrow (H : Heap) (Cs OS U : Set U64) (ia ie : Nat) (s' : S) : Prop :=
  ∃ (H' : Heap) (OS' U' : Set U64), U' ⊆ U ∧ S1aStepEnt st H' Cs OS' U' ia ie s'

variable (st) in
/-- **`S1aStepEnt` but for `VsTy` and the width** (the facts an arm's own proof gives). -/
def S1aEntGrowPost (H : Heap) (Cs OS U : Set U64) (ia ie : Nat) (s' : S) : Prop :=
  ∃ (H' : Heap) (OS' U' : Set U64), U' ⊆ U ∧ SysL st H' Cs OS' ia ie s' ∧ HeapOK H' ∧
    (∃ Ac', BXI st H'.tcbs Cs H'.omega H' H'.frame H'.replies H'.scs H'.ntfns H'.scBits Ac' s') ∧
    OSOK H'.tcbs H'.omega H'.frame OS' ∧ UserOK st H'.tcbs Cs H'.omega H' U' s'

/-- The heap-keeping arms: `H' = H`, `OS' = OS`, `U' = U`. -/
theorem S1aStepEnt.grow {s' : S} (h : S1aStepEnt st H Cs OS U ia ie s') : S1aStepEntGrow st H Cs OS U ia ie s' :=
  ⟨H, OS, U, Set.Subset.refl _, h⟩

/-- **`DecArmS1aAll` is the heap-keeping arms, Untyped, and ASIDControl MakePool.** -/
theorem DecArmS1aAll.split {cap : capability.Cap} {lbl : U64} (h : DecArmS1aAll cap lbl) :
    DecArmS1aEnt cap lbl ∨ (∃ p sb fi dev, cap = .Untyped p sb fi dev) ∨
      (cap = .AsidControl ∧ lbl = fl4_abi.label.ARMASIDControlMakePool) := by
  rcases h with (h | h | h | h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr h)
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))

/-! ## The Untyped Retype arm -/

/-- **The Untyped decode keeps the entry facts over the grown heap** (module docstring). -/
theorem untyped.decode.s1aEnt (hA : P0.ArchTotal ar) {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      S1aEntGrowPost st H Cs OS U ia ie s' ⦄ := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  have hc0 : capA st s0 slot = .Untyped p sb fi dev := okinj ((capA_eq s0 slot).symm.trans hcap)
  have hp0 : dev = false → 0 < p.val := fun hd => by
    subst hd; exact B.ly.ut0 slot P.src p sb fi hc0
  refine WP.spec_mono (untyped.decode.sysLNB hA D P B hcap hfm a lbl len buf
    (fun H' O s' => HeapOK H' ∧
      (∃ Ac', BXI st H'.tcbs Cs H'.omega H' H'.frame H'.replies H'.scs H'.ntfns H'.scBits Ac' s') ∧
      OSOK H'.tcbs H'.omega H'.frame O ∧ ∃ U', U' ⊆ U ∧ UserOK st H'.tcbs Cs H'.omega H' U' s')
    ⟨R.heap, R.bxi, P.os, U, Set.Subset.refl _, D.user⟩ ?_) ?_
  · intro H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hr UB
    have rt : S1aRtIn st H Cs OS U Ac s0 ia ie slot p sb fi dev extra H1 H' OS1 s1 s' lo hi aligned nt us dest off win :=
      { pre := D, place := P, sys := B, source := hcap, creation := E, kept := X, window := hw, reset := hr }
    obtain ⟨Ac', hb⟩ := UtEnd.blk R B.ly E X hw UB
    have hO : OSOK H'.tcbs H'.omega H'.frame (OS1 ∪ NewSl dev nt us aligned win) := by
      by_cases hd : dev = false
      · exact E.osok X (lt_of_lt_of_le (hp0 hd) E.A.pa)
      · have hN : NewSl dev nt us aligned win = ∅ := by
          ext y; simp only [Set.mem_empty_iff_false, iff_false]; exact fun hy => hd hy.1
        rw [hN, Set.union_empty]
        refine E.os1.mono fun w hw' => ?_
        rcases hw' with ⟨t, ht, K, hK, e⟩ | ⟨⟨ha, q, k, hq, hk, hin⟩, hn⟩
        · exact Or.inl ⟨t, E.grow t .tcb ht, K, hK, e⟩
        · refine Or.inr ⟨⟨ha, q, k, E.grow q k hq, hk, hin⟩, ?_⟩
          rintro ⟨-, q', k', hq', hk', hin'⟩
          rcases E.ex q' k' hq' with h1 | ⟨hd', -⟩
          · exact hn ⟨ha, q', k', E.sub q' k' h1, hk', hin'⟩
          · exact hd hd'
    exact ⟨rt.heapOK, ⟨Ac', BlkOK.bxi hb⟩, hO, {b | b ∈ U ∧ ¬ (aligned.val ≤ b.val ∧
      b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val)}, fun b hb => hb.1, E.userOK X D.user⟩
  · rintro ⟨_, _, _⟩ ⟨H', OS', hS, hH, hb, hO, U', hU, hu⟩
    exact ⟨H', OS', U', hU, hS, hH, hb, hO, hu⟩

/-- **The Untyped arm of `decode_invocation`** (as `untyped_s1aUser`). -/
theorem syscall.decode_invocation.untyped_s1aEnt (hA : P0.ArchTotal ar) {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s0 a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ r s' _ =>
      S1aEntGrowPost st H Cs OS U ia ie s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  exact untyped.decode.s1aEnt hA D P B hcap hfm a lbl len buf

/-! ## The ASIDControl MakePool arm -/

/-- **The slots off the pool region are placed over the pool heap** (`OSOK.dropR`, then the pool object, which adds no
TCB and no frame word: `H1 p = none`). -/
theorem OSOK.poolDrop {R : U64 → Prop} {p : U64} {sb : Nat} {OS1 : Set U64}
    (hO : OSOK (H.drop R).tcbs (H.drop R).omega H.frame OS1) (hfr : (H.drop R) p = none) :
    OSOK (PoolH (H.drop R) p sb).tcbs (PoolH (H.drop R) p sb).omega (PoolH (H.drop R) p sb).frame OS1 := by
  have keep : ∀ q k, (H.drop R) q = some k → PoolH (H.drop R) p sb q = some k := fun q k hq =>
    Heap.add_eq_some.2 (Or.inr ⟨fun e => (by rw [show q = p from e, hfr] at hq; cases hq), hq⟩)
  refine hO.mono fun b hb => ?_
  rcases hb with ⟨t, ht, K, hK, e⟩ | ⟨⟨ha, q, k, hq, hk, hin⟩, hn⟩
  · exact Or.inl ⟨t, keep t .tcb ht, K, hK, e⟩
  · refine Or.inr ⟨⟨ha, q, k, keep q k hq, hk, hin⟩, fun ⟨hfa, q', k', hq', hk', hin'⟩ => hn ⟨hfa, q', k', ?_, hk', hin'⟩⟩
    rcases Heap.add_eq_some.1 hq' with ⟨-, rfl⟩ | ⟨-, h⟩
    · rcases hk' with h | ⟨z, h⟩ | ⟨h, -⟩ <;> cases h
    · exact (Heap.drop_eq_some.1 h).2

set_option maxHeartbeats 4000000 in
/-- **MakePool keeps the entry facts over the pool heap** (module docstring). -/
theorem syscall.decode_invocation.makePool_s1aEnt {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .AsidControl blk call don fp buf extra ⦃ _ s' _ =>
      S1aEntGrowPost st H Cs OS U ia ie s' ⦄ := by
  refine WP.spec_mono (syscall.decode_invocation.makePoolLIEAtX D P B Y hvr hSC a hl len blk call don fp buf) ?_
  rintro ⟨_, q, _⟩ (⟨rfl, _⟩ | ⟨x, hx, _, p, sb, fi, source, size, childless, v, i, base, small, low, free, post,
    E, kept, sourceAfter, sourceKept, empty⟩)
  · exact ⟨H, OS, U, Set.Subset.refl _, B, P.heap, ⟨Ac, D.bxi⟩, P.os, D.user⟩
  · obtain ⟨hS, -, ⟨Ac', hb⟩, -⟩ := E
    have hfr : (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p = none := by
      cases hh : (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p with
      | none => rfl
      | some k =>
        obtain ⟨hn, hk⟩ := Heap.drop_eq_some.1 hh
        exfalso
        apply hn
        unfold RegionD MeetsR
        rw [hk]
        simp only [Option.elim]
        have := Nat.two_pow_pos k.bits
        have := Nat.two_pow_pos sb.val
        omega
    have region := B.sys.ur.rin hx source
    exact ⟨_, _, {b | b ∈ U ∧ ¬ (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val)}, fun b hb => hb.1, hS, post.heap,
      ⟨Ac', BlkOK.bxi hb⟩, OSOK.poolDrop (OSOK.dropR P.heap P.os region) hfr, UserOK.poolH D.user post.ksb⟩

/-! ## The top over every arm -/

set_option maxHeartbeats 4000000 in
/-- **The S1a step and the entry facts over every `DecArmS1aAll` arm** (module docstring): `s1aStepR2All`'s hypotheses;
its post and `S1aStepEntGrow` at the decode's `H` and the entry's user words `U`. -/
theorem syscall.decode_invocation.s1aStepEntGrowAll (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (KT : KTab ar Kt KLv) {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (hfm : A64FrameMasks st s) (hPN : PoolNamed st OS s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (hal : ∀ b ∈ Ub, Aligned b) (a : A)
    {lbl : U64} (hc : DecArmS1aAll cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (mcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (cs : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (fh : ∀ t, cap = .Thread t → NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (hScC : ∀ cpu, cap = .SchedControl cpu → cpu ∈ Cs ∧
      ∀ x ∈ extra.val, x ≠ 0#u64 → ∀ p sz, capA st s x = .SchedContext p sz → sz.val = H.scBits p)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (sep : S1aKtUt st OS Kt s)
    (Df : DevFrAl st OS s) (KC : S1aHiK st OS Kt KLv s) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aStepR2K st Cs Ub Kt KLv ia ie hPl.ipa s' ∧ S1aStepEntGrow st H Cs OS U ia ie s' ⦄ := by
  have top := syscall.decode_invocation.s1aStepR2All hA hM hPl KT I hPI D P B Y hcap hks hfm hPN C Kc hal a hc hIq hSC
    mcp cs fh hScC R sep Df KC len blk call don fp buf
  have fin : ∀ {s' : S}, S1aStepR2K st Cs Ub Kt KLv ia ie hPl.ipa s' → S1aEntGrowPost st H Cs OS U ia ie s' →
      S1aStepR2K st Cs Ub Kt KLv ia ie hPl.ipa s' ∧ S1aStepEntGrow st H Cs OS U ia ie s' :=
    fun k ⟨H', OS', U', hU, hS, hH, hb, hO, hu⟩ => ⟨k, H', OS', U', hU, hS, hH, hb, hO, hu, k.vsTy, hS.ly.ksw⟩
  rcases DecArmS1aAll.split hc with he | ⟨p, sb, fi, dev, rfl⟩ | ⟨rfl, hl⟩
  · exact WP.spec_mono (syscall.decode_invocation.s1aStepEntAll hA hM hPl KT I hPI D P B Y hcap hks hfm hPN C Kc hal a
      he hIq hSC mcp cs fh hScC R sep Df KC len blk call don fp buf) fun r ⟨k, e⟩ => ⟨k, e.grow⟩
  · exact WP.spec_mono (WP.spec_and top
      (syscall.decode_invocation.untyped_s1aEnt hA D P B hcap hfm a lbl len blk call don fp buf))
      fun r ⟨k, g⟩ => fin k g
  · exact WP.spec_mono (WP.spec_and top
      (syscall.decode_invocation.makePool_s1aEnt D P B Y I.del.vr hSC a hl len blk call don fp buf))
      fun r ⟨k, g⟩ => fin k g

end Fl4ProofsA64.P1.W7.R.ST
