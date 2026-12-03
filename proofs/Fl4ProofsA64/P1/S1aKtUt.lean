/-
P1 (aarch64): the Untyped separation clause of KtOut and its transport through Retype and CNode moves.
Named premises: none.
-/
import Fl4ProofsA64.P1.MdbCapI
import Fl4ProofsA64.P1.MdbLook
import Fl4ProofsA64.P1.MdbRtArm

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {OS O Kt : Set U64} {s q : S}

/-- Every kernel table lies outside every live Untyped extent, including device Untyped. -/
def S1aKtUt (st : machine.Store S) [LawfulStore st] (OS Kt : Set U64) (s : S) : Prop :=
  ∀ k ∈ Kt, ∀ x ∈ OS, ∀ p b i d, capA st s x = .Untyped p b i d →
    k.val + 4096 ≤ p.val ∨ p.val + 2 ^ b.val ≤ k.val

/-- Separation persists when every post-state Untyped extent lies inside a prior Untyped extent. -/
theorem S1aKtUt.ofRanges (h : S1aKtUt st OS Kt s)
    (back : ∀ x ∈ O, ∀ p b i d, capA st q x = .Untyped p b i d →
      ∃ y ∈ OS, ∃ p₀ b₀ i₀ d₀, capA st s y = .Untyped p₀ b₀ i₀ d₀ ∧
        p₀.val ≤ p.val ∧ p.val + 2 ^ b.val ≤ p₀.val + 2 ^ b₀.val) :
    S1aKtUt st O Kt q := by
  intro k hk x hx p b i d cap
  obtain ⟨y, hy, p₀, b₀, i₀, d₀, old, lo, hi⟩ := back x hx p b i d cap
  exact (h k hk y hy p₀ b₀ i₀ d₀ old).imp (·.trans lo) (hi.trans ·)

theorem S1aKtUt.keep (h : S1aKtUt st OS Kt s) (frame : OSKeep st OS s q) :
    S1aKtUt st OS Kt q :=
  fun k hk x hx p b i d cap => h k hk x hx p b i d ((frame.capA hx).symm.trans cap)

/-- The cap-local form used by the existing CNode and deletion hooks. -/
def S1aKtUtCap (Kt : Set U64) (c : capability.Cap) : Prop :=
  ∀ p b i d, c = .Untyped p b i d →
    ∀ k ∈ Kt, k.val + 4096 ≤ p.val ∨ p.val + 2 ^ b.val ≤ k.val

theorem S1aKtUt.iff_capInv :
    S1aKtUt st OS Kt s ↔ CapInv st (S1aKtUtCap Kt) OS s :=
  ⟨fun h x hx p b i d eq k hk => h k hk x hx p b i d eq,
   fun h k hk x hx p b i d eq => h x hx p b i d eq k hk⟩

theorem S1aKtUtCap.fe {c d : capability.Cap} (rel : FE d c) (h : S1aKtUtCap Kt c) :
    S1aKtUtCap Kt d := by
  intro p b i dev cap
  obtain ⟨i₀, old⟩ := rel.2.2.1 p b i dev cap
  exact h p b i₀ dev old

section cnode

variable {H : Heap} {Cs Rp Nt : Set U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A}

/-- Copy, Mint, Move, Mutate and Rotate preserve the extents of all Untyped caps. -/
theorem syscall.decode_invocation.cnode_s1aKtUt {U Ac : Set U64} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : obj.Slot}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (h : S1aKtUt st OS Kt s) (a : A) {lbl : U64} (len : U64) (blk call don fp : Bool) (buf : U64)
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (hf : capFam cap = .cnode) (hcap : obj.Slot.cap st slot s = ok cap) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      S1aKtUt st OS Kt s' ⦄ := by
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have root : RootOK OS cap := RootOK.of_slot P.ty P.src hcap
  have keep := cnode.decode.cnode_ci (ar := ar) (len := len) (buf := buf) S1aKtUtCap.fe P.os P.win q P.ty B.sys.stz.1.1
    (S1aKtUt.iff_capInv.mp h) a hl cap root P.ext
  exact syscall.decode_invocation.cnodeG h a len slot cap blk call don fp buf extra hf
    (WP.spec_mono keep fun _ hc => S1aKtUt.iff_capInv.mpr hc)

end cnode

variable {H H₁ H' : Heap} {Cs O₁ : Set U64} {s₁ : S}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} {lo hi : Nat}

/-- A new Untyped child uses a complete, non-wrapping piece of the source extent. -/
private theorem CrtA.untypedChildRange (h : CrtA st s p sb aligned nt us dest off win)
    {j : Nat} (hj : j < win.val) (typ : nt.val = 0) :
    let child := bjA aligned (zA nt.val us) j
    p.val ≤ child.val ∧ child.val + 2 ^ us.val ≤ p.val + 2 ^ sb.val := by
  obtain ⟨base, endLe⟩ :=
    bj_facts (aligned := aligned) (z := zA nt.val us) hj (h.aw.trans h.pf)
  have sizeEq : zA nt.val us = us := by simp [zA, typ]
  have last := endLe.trans h.aw
  refine ⟨?_, ?_⟩
  · rw [base]
    exact h.pa.trans (Nat.le_add_right _ _)
  · simpa only [sizeEq] using last

/-- Retype preserves the same kernel-table set over the exact grown slot witness.
The reset can change the source cursor and add null slots. Any new Untyped cap
describes a child range of the original source. -/
theorem UtEnd.s1aKtUt
    (U : UtEnd st H Cs OS s slot p sb dev H₁ H' O₁ s₁ q lo hi aligned nt us dest off win)
    (X : UtX H H₁ lo hi us) (hksw : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    (capSrc : capA st s slot = .Untyped p sb fi dev) (h : S1aKtUt st OS Kt s) :
    S1aKtUt st (O₁ ∪ NewSl dev nt us aligned win) Kt q := by
  have hk : (L.ksb q).val + 788736 ≤ 2 ^ 64 := by rw [U.E.fr.1.trans U.w1.1]; exact hksw
  apply h.ofRanges
  rintro y (hy | hy) p' b' i' d' cap
  · by_cases ys : y = slot
    · subst y
      obtain ⟨_, hw⟩ := U.E.src
      rw [hw] at cap
      cases cap
      exact ⟨slot, U.os slot U.src, p, sb, fi, dev, capSrc, le_rfl, le_rfl⟩
    · by_cases yd : ∃ j, j < win.val ∧ y = djA dest off j
      · obtain ⟨j, hj, rfl⟩ := yd
        rw [U.E.new j hj] at cap
        obtain ⟨typ, rfl, rfl, _⟩ := newCapA_utE cap
        exact ⟨slot, U.os slot U.src, p, sb, fi, dev, capSrc, U.A.untypedChildRange hj typ⟩
      · rw [U.E.keep y hy ys (fun j hj he => yd ⟨j, hj, he⟩), U.k1 y hy ys] at cap
        exact ⟨y, U.os y hy, p', b', i', d', cap, le_rfl, le_rfl⟩
  · rw [(U.freshN X hk).null y hy] at cap
    cases cap

/-- The reset and creation preserve every kernel page and keep it outside the hole. -/
theorem UtEnd.kernelTables
    (U : UtEnd st H Cs OS s slot p sb dev H₁ H' O₁ s₁ q lo hi aligned nt us dest off win)
    (X : UtX H H₁ lo hi us)
    (reset : H₁ = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s slot = ok (.Ok v)) ∧
      lo = p.val ∧ hi = p.val + 2 ^ sb.val))
    (capSrc : capA st s slot = .Untyped p sb fi dev) (h : S1aKtUt st OS Kt s)
    {k : U64} (hk : k ∈ Kt) (obj : H k = some (.other 12)) :
    H' k = some (.other 12) ∧ (k.val + 4096 ≤ lo ∨ hi ≤ k.val) := by
  have keep : H₁ k = some (.other 12) := by
    rcases reset with same | ⟨_, _, start, finish⟩
    · exact same.symm ▸ obj
    · rcases X.kept k (.other 12) obj with present | inside
      · exact present
      · have sep := h k hk slot (U.os slot U.src) p sb fi dev capSrc
        change lo ≤ k.val ∧ k.val + 4096 ≤ hi at inside
        rcases sep with left | right <;> omega
  exact ⟨U.grow k (.other 12) keep, U.hole k (.other 12) keep⟩

section retype

variable {Rp Nt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

/-- At Retype dispatch, the separation and the post heap and slots use the same closure witness. -/
theorem syscall.decode_invocation.untyped_s1aKtUt (total : P0.ArchTotal ar) {U Ac : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (masks : A64FrameMasks st s)
    (h : S1aKtUt st OS Kt s) (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ r s' _ =>
      ∃ H' O, SysL st H' Cs O ia ie s' ∧ S1aKtUt st O Kt s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  have capSrc := okinj ((capA_eq s slot).symm.trans cap)
  exact WP.spec_mono (untyped.decode.blkI total D P B cap masks a lbl len buf
    (fun _ O s' => S1aKtUt st O Kt s') h
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ E X _ _ => E.s1aKtUt X B.ly.ksw capSrc h))
    fun _ ⟨H', O, sys, _, sep⟩ => ⟨H', O, sys, sep⟩

end retype

end Fl4ProofsA64.P1.W7.R.ST
