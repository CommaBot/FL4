/-
P1 (aarch64, A64-S1A gen 39, Architect ruling L1 02:19Z): **`HvPt` — every `HighVSpace` cap's root is a placed table
of `Pt`**, the S1A clause that puts a root's level-0 page (and so its `+ 4088` word) under `ArmVsK` / `ArmVs` /
`PoolPost.vs`, carried in S1aStep's `S1aStep` post beside `PtCap`.

* **`HvPt st Pt OS s`** := `CapInv st (fun c => ∀ p m a, c = .HighVSpace p m a → p ∈ Pt) OS s` (as ruled; a
  `CapSrcClosed` instance with zero new fields: S1aHiCap's `HvRootP.closed`). **`HvPt.rt`**: `HvRt OS s ⊆ Pt` (the
  `hR` of S1aHiCap's `HiCap511.ofArmVsK`); **`HvPt.mono`**, **`HvPt.ofNoHv`** (boot: no `HighVSpace` cap; `w1` by
  S1aBootW1's `w1_ptCapK`).
* **The `ArmQIAt` arms**: **`ArmQIAt.hvPt`** (the cap-source clause at the class).
* **ASIDPool Assign**: **`AsgPost.hvPt`** (MdbAsidA's `AsgPost.al`, gen 39: a rewritten root cap is `AlikeA` its old
  cap, so it names the same root, `al_hv`).
* **MakePool**: **`HvPt.poolEnd`** (S1aDevFr's `CapInv.poolEnd`: the new `AsidPool` cap and untyped caps are no
  `HighVSpace` caps); top **`syscall.decode_invocation.makePool_s1aHv`** (S1aDevFr's `makePool_s1aDf` post with
  `HvPt` at the pool end, same `Pt`).
* **Retype** (`NewPt` widened to types 11 and 14, gen 39): **`newCapA_hv`** (a retype's new `HighVSpace` cap is type
  14's at the creation base), **`UtEnd.hvPt`** (at the creation's end over `PtOffR Pt lo hi ∪ NewPt …`: a kept root is
  off the region by S1aPtStep's `UtEnd.keyOff` at `RngKeyA.hv`), **`UtEnd.hvPtN`** (over the grown slot set); top
  **`syscall.decode_invocation.untyped_s1aRtVHv`** (S1aDevFr's `untyped_s1aRtVDf` with `HvPt` in S1aRtV's end
  predicate, at the one `Pt'` of `PtCap ∧ PtHG`).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.S1aHiCap
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs Rp Nt : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Pt : Set U64}

variable (st) in
/-- **Every `HighVSpace` cap of an `OS` slot names a root in `Pt`** (module docstring; Architect ruling L1). -/
def HvPt (Pt OS : Set U64) (s : S) : Prop :=
  CapInv st (fun c => ∀ p m a, c = .HighVSpace p m a → p ∈ Pt) OS s

/-- **The roots of the `HighVSpace` caps lie in `Pt`.** -/
theorem HvPt.rt {s : S} (h : HvPt st Pt OS s) : HvRt st OS s ⊆ Pt :=
  fun p ⟨y, hy, m, a, e⟩ => h y hy p m a e

theorem HvPt.mono {Pt' : Set U64} {s : S} (hs : Pt ⊆ Pt') (h : HvPt st Pt OS s) : HvPt st Pt' OS s :=
  fun y hy p m a e => hs (h y hy p m a e)

/-- **No `HighVSpace` cap in `OS`** (boot). -/
theorem HvPt.ofNoHv {s : S} (h : ∀ y ∈ OS, ∀ p m a, capA st s y ≠ .HighVSpace p m a) : HvPt st Pt OS s :=
  fun y hy p m a e => absurd e (h y hy p m a)

/-- **An `ArmQIAt` step keeps `HvPt`** (its cap-source clause, `HvRootP.closed`). -/
theorem ArmQIAt.hvPt {ia ie : Nat} {Vc : Set U64} {s0 s : S} (h : ArmQIAt st H Cs OS Vc ia ie s0 s)
    (h0 : HvPt st Pt OS s0) : HvPt st Pt OS s :=
  h.capInv (HvRootP.closed _) h0

/-- **ASIDPool Assign keeps `HvPt`** (`AsgPost.al`: a rewritten root cap names the same root). -/
theorem AsgPost.hvPt {s s' : S} (A : AsgPost st H OS s s') (h : HvPt st Pt OS s) : HvPt st Pt OS s' := by
  intro y hy p m a e
  rcases A.al y hy with h1 | h1
  · rw [h1] at e; exact h y hy p m a e
  · rw [e] at h1
    obtain ⟨m', a', hc⟩ := al_hv h1
    exact h y hy p m' a' hc

/-- **MakePool keeps `HvPt` over `OffR`.** -/
theorem HvPt.poolEnd {s s' : S} {x v p sb i base : U64} (Pp : PoolPost st H OS s s' x v p sb i base)
    (hk : ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ v →
      capA st s' y = capA st s y ∨ ∃ p' b' i' d', capA st s' y = .Untyped p' b' i' d')
    (C : HvPt st Pt OS s) : HvPt st Pt (OffR p.val (p.val + 2 ^ sb.val) OS) s' :=
  CapInv.poolEnd Pp hk (fun _ _ _ _ e => by cases e) (fun _ _ _ _ _ _ _ e => by cases e) C

/-- **A retype's new `HighVSpace` cap is type 14's**, at the creation base. -/
theorem newCapA_hv {n : Nat} (hn : n < 15) {base us p : U64} {m : Bool} {a : U64} {dev : Bool}
    (h : newCapA n base us dev = .HighVSpace p m a) : n = 14 ∧ p = base := by
  interval_cases n <;> simp [newCapA] at h ⊢
  obtain ⟨h1, -⟩ := h
  exact h1.symm

section rt
variable {ia ie : Nat}

/-- **`HvPt` at a creation's end over the kept and the new roots** (module docstring). -/
theorem UtEnd.hvPt {U0 Ac : Set U64} {s0 s1 s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat}
    {aligned nt us dest off win : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev))
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hR : H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
      hi = p.val + 2 ^ sb.val))
    (hG : PtHG H Pt) (C0 : HvPt st Pt OS s0) :
    HvPt st (PtOffR Pt lo hi ∪ NewPt nt aligned us win) OS1 s' := by
  intro x hx
  by_cases hxs : x = slot
  · subst hxs
    obtain ⟨nfi, hc⟩ := U.E.src
    rw [hc]
    intro _ _ _ e
    cases e
  by_cases hw : ∃ j, j < win.val ∧ x = djA dest off j
  · obtain ⟨j, hj, rfl⟩ := hw
    rw [U.E.new j hj]
    intro q m a hc
    obtain ⟨h14, rfl⟩ := newCapA_hv U.A.hn hc
    exact Or.inr ⟨Or.inr h14, j, hj, rfl⟩
  · have hk : capA st s' x = capA st s0 x := by
      rw [U.E.keep x hx hxs (fun j hj e => hw ⟨j, hj, e⟩), U.k1 x hx hxs]
    rw [hk]
    intro q m a hc
    have hy := U.os x hx
    exact Or.inl ⟨C0 x hy q m a hc, UtEnd.keyOff D P B hcap U hR hG hy (by rw [hc]; exact RngKeyA.hv q m a)
      (by rw [hc, ptrA_hv]) (C0 x hy q m a hc)⟩

/-- **`HvPt` at a creation's end over the grown slot set** (module docstring). -/
theorem UtEnd.hvPtN {U0 Ac : Set U64} {s0 s1 s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat}
    {aligned nt us dest off win : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev))
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hR : H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
      hi = p.val + 2 ^ sb.val))
    (hG : PtHG H Pt) (C0 : HvPt st Pt OS s0) :
    HvPt st (PtOffR Pt lo hi ∪ NewPt nt aligned us win) (OS1 ∪ NewSl dev nt us aligned win) s' := by
  have hk : (L.ksb s').val + 788736 ≤ 2 ^ 64 := by rw [U.E.fr.1.trans U.w1.1]; exact B.ly.ksw
  exact CapInv.growN (UtEnd.hvPt D P B hcap U hR hG C0) (fun _ _ _ e => by cases e) (U.freshN X hk)

/-- **The untyped arm with `HvPt` beside `PtCap ∧ PtHG` and `DevFrAl`** at the one end `(H', OS')`, at the one `Pt'`
(module docstring). -/
theorem syscall.decode_invocation.untyped_s1aRtVHv {A : Type _} {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) {U Ac Sg Scs Vc' Ub' Pq Vc Ub : Set U64}
    {Z : U64 → Nat} {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0) (Y : SymL st H Cs s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (hvr : VrOK H.omega Sg Scs Z OS Vc' Ub' (L.ksb s0) Pq) (hPN : PoolNamed st OS s0)
    (C : S1aArmCol st H Cs OS Vc Ub s0) (K : S1aCapCol st H OS Ub s0) (hal : ∀ b ∈ Ub, Aligned b)
    (hVC : VcCap st Vc OS s0) (Cp : PtCap st Pt OS s0 ∧ PtHG H Pt) (Df : DevFrAl st OS s0)
    (Hv : HvPt st Pt OS s0) (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s0 a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' Vn Vc'' Pt' : Set U64), ArmQIVAt st H Cs OS ia ie s0 H' OS' Vn s' ∧ TabKeep st s0 s' ∧
        Vc'' ⊆ Vc ∪ Vn ∧ VcCap st Vc'' OS' s' ∧ S1aArmCol st H' Cs OS' Vc'' Ub s' ∧ S1aCapCol st H' OS' Ub s' ∧
        PtCap st Pt' OS' s' ∧ HvPt st Pt' OS' s' ∧ PtHG H' Pt' ∧ DevFrAl st OS' s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  exact WP.spec_mono (untyped.decode.s1aRtVJ hA D P B Y hcap hfm hvr hPN C K hal hVC a lbl len buf
    (fun H' O s' => ∃ Pt' : Set U64, (PtCap st Pt' O s' ∧ PtHG H' Pt') ∧ HvPt st Pt' O s' ∧ DevFrAl st O s')
    ⟨Pt, Cp, Hv, Df⟩
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ E X hw hp =>
      ⟨_, UtEnd.ptCapHG D P B hcap E X hw hp Cp.1 Cp.2, UtEnd.hvPtN D P B hcap E X hp Cp.2 Hv,
        UtEnd.devFrN D P B hcap E X hw Df⟩)
    fun _ ⟨H', OS', Vn, Vc'', ⟨h1, h2, h3, h4, h5, h6⟩, Pt', ⟨h7, h8⟩, h9, h10⟩ =>
      ⟨H', OS', Vn, Vc'', Pt', h1, h2, h3, h4, h5, h6, h7, h9, h8, h10⟩

end rt

/-- **The MakePool arm with `HvPt` at its end** (S1aDevFr's `makePool_s1aDf` post with `HvPt.poolEnd`, same `Pt`). -/
theorem syscall.decode_invocation.makePool_s1aHv {A : Type _} {ar : machine.Arch A} {ia ie : Nat} {U Ac : Set U64}
    {Vc Ub Vq Uq Pq : Set U64} {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vq Uq (L.ksb s) Pq)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (hal : ∀ b ∈ Ub, Aligned b)
    (Cp : PtCap st Pt OS s ∧ PtHG H Pt) (Df : DevFrAl st OS s) (Hv : HvPt st Pt OS s) (a : A)
    {lbl : U64} (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .AsidControl blk call don fp buf extra ⦃ r s' _ =>
      s' = s ∨ ∃ (H' : Heap) (OS' : Set U64), ArmQIEnd st H Cs OS Vq ia ie s H' OS' s' ∧
        S1aArmCol st H' Cs OS' Vc Ub s' ∧ (PtCap st Pt OS' s' ∧ PtHG H' Pt) ∧ HvPt st Pt OS' s' ∧
        DevFrAl st OS' s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.makePoolLIEAt D P B Y hvr hSC a hl len blk call don fp buf)
    fun r h => by
      obtain ⟨_, s', _⟩ := r
      rcases h with ⟨e, -⟩ | ⟨x, hx, -, p, sb, fi, hcx, hsb, he, v, i, base, Pp, E, hk⟩
      · exact Or.inl e
      · exact Or.inr ⟨_, _, E, S1aArmCol.poolEnd P B hvr C Kc hal hx hcx hsb he Pp E,
          ⟨PtCap.poolEnd Pp hk Cp.1, PtHG.poolEnd B hx hcx hsb Cp.2⟩, HvPt.poolEnd Pp hk Hv, DevFrAl.poolEnd Pp hk Df⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
