/-
P1 (aarch64, A64-S1A gen 11): **one S1a step top over the `DecArmQZ2` arms, Untyped and ASIDPool Assign**
(Architect ruling for gen 11, item 4: S1A dispatches across a64's tops; a64 does not weaken them into one table post).

* **`S1aStep … s'`** (def, the common post): at some end heap `H'`, slots `OS'`, VCPU set `Vc'` and word set
  `Ub' ⊆ Ub`: `SysL ∧ SymL`, `VcCap Vc' OS'`, S1aArmCol's column and S1aArmTop's `S1aCapCol`. Each arm's own top
  keeps its stronger form; this is their common weakening for the dispatch:
  * `DecArmQZ2` (S1aArmZ2's `armQZ2_s1a`): `H' = H`, `OS' = OS`, `Vc' = Vc` (DelIn's `vcc`, kept by `ArmQIAt`),
    `Ub'` the ruled `S1aColU` witness;
  * Untyped (S1aRtV's `untyped_s1aRtV`, one shared `Vn`): its `(H', OS', Vc'')`, `Ub' = Ub`;
  * ASIDPool Assign (a64's `assignLW`, `AsgPost`): `H`, `OS`, `Vc`; the table is kept (`AsgPost.tab`), so the column
    by S1aArmCol's `ofTab`; `S1aCapCol` at `Ub ∩ FrameWords` by S1aArmDelU's `S1aColU.of` (an Assign rewrites VSpace
    root caps, so the cap-reading facts are not claimed at the fixed `Ub`).
  * (gen 13) ASIDControl MakePool (S1aPoolEnd's `makePool_s1aEnd` over a64's `makePoolLIEAt`): the error exits keep
    the state (`H`, `OS`, `Vc`, `Ub`); the success exit is at the pool end `(PoolH (H.drop R) p 12, OffR …)` with
    the same `Vc` (`ArmQIEnd`'s `VcCap` clause) and `Ub'` by `S1aColU.of` at the end's `SysL`.
* (gen 21, Architect 16:30Z) **`PtCap st Pt' OS' s' ∧ PtHG H' Pt'`** (S1aPtCol's column without `HiCap511`, which
  is deferred) at the same end, from `Cp : PtCap st Pt OS s ∧ PtHG H Pt` at the start: `DecArmQZ2` by a64's
  `ArmQIAt.ptCap` (same `H`, `Pt`); Untyped by S1aPtStep's `untyped_s1aRtVPt` (`Pt' = PtOffR Pt lo hi ∪ NewPt …`);
  Assign by S1aPtCap's `AsgPost.ptCap` (same `H`, `Pt`); MakePool by S1aPtStep's `makePool_s1aPt` (same `Pt` at the
  pool heap and `OffR`).
* (gen 37, Architect 01:01Z item 1, closing I1) **`DevFrAl st OS' s'`** (S1aPtStep's) at the same end, from
  `Df : DevFrAl st OS s` (new binder after `Cp`): `DecArmQZ2` by `ArmQIAt.devFr` (the cap-source clause at
  `DevFrP`); Untyped by S1aDevFr's `untyped_s1aRtVDf` (`UtEnd.devFrN`); Assign by `AsgPost.devFr`; MakePool by
  S1aDevFr's `makePool_s1aDf` (`DevFrAl.poolEnd`).
* **`DecArmS1a`** := `DecArmQZ2 ∨ Untyped ∨ ASIDPool Assign ∨ ASIDControl MakePool` (gen 13: MakePool added);
  top **`syscall.decode_invocation.s1aStep`** (statement unchanged).

* (gen 39, Architect ruling L1) **`HvPt st Pt' OS' s'`** (S1aHvPt's: every `HighVSpace` cap's root in `Pt'`) beside
  `PtCap`, from `Hv : HvPt st Pt OS s` (new binder after `Df`): `DecArmQZ2` by `ArmQIAt.hvPt`; Untyped by S1aHvPt's
  `untyped_s1aRtVHv` (`UtEnd.hvPtN`, `Pt'` with the widened `NewPt`); Assign by `AsgPost.hvPt`; MakePool by S1aHvPt's
  `makePool_s1aHv` (`HvPt.poolEnd`).

Gen 41: the common post includes `HiCap511`, carried from `Hi` via the concrete Retype,
Assign and MakePool posts and the typed deletion / keeping dispatcher.

Named premises: none new (MdbSysZ's [P] `A64FrameMasks`, as `blkI`). Case facts: none new (a64's `armQZ2At`
hypotheses, MdbPoolN's `PoolNamed`, and the column with `S1aCapCol` and aligned `Ub` at the start, as S1aRtTop).
-/
import Fl4ProofsA64.P1.S1aArmZ2
import Fl4ProofsA64.P1.S1aRtV
import Fl4ProofsA64.P1.S1aPoolEnd
import Fl4ProofsA64.P1.S1aPtStep
import Fl4ProofsA64.P1.S1aDevFr
import Fl4ProofsA64.P1.S1aHiAsg
import Fl4ProofsA64.P1.S1aHiRetype
import Fl4ProofsA64.P1.S1aHiDispatch
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

variable (st) in
/-- **The common S1a step post** (module docstring). -/
def S1aStep (Cs Ub : Set U64) (ia ie : Nat) (s' : S) : Prop :=
  ∃ (H' : Heap) (OS' Vc' Ub' Pt' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ∧ Ub' ⊆ Ub ∧
    VcCap st Vc' OS' s' ∧ S1aArmCol st H' Cs OS' Vc' Ub' s' ∧ S1aCapCol st H' OS' Ub' s' ∧
    PtCap st Pt' OS' s' ∧ HvPt st Pt' OS' s' ∧ PtHG H' Pt' ∧ DevFrAl st OS' s' ∧ HiCap511 st OS' s' ∧
    EptPlaced st H' OS' Pt' s' ∧ PtObjects st H' OS' s' ∧ HvObjects st H' OS' s'

/-- **The arms of the S1a step top** (module docstring). -/
def DecArmS1a (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmQZ2 cap lbl ∨ (∃ p sb fi dev, cap = .Untyped p sb fi dev) ∨
    (∃ pp ab, cap = .AsidPool pp ab ∧ lbl = fl4_abi.label.ARMASIDPoolAssign) ∨
    (cap = .AsidControl ∧ lbl = fl4_abi.label.ARMASIDControlMakePool)

variable {Uq Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The S1a step top** (module docstring). -/
theorem syscall.decode_invocation.s1aStep {Pp Tb Hr Te : Set U64} {Lv Re bits : U64 → Nat}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (hfm : A64FrameMasks st s) (hPN : PoolNamed st OS s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (hal : ∀ b ∈ Ub, Aligned b)
    (Cp : PtCap st Pt OS s ∧ PtHG H Pt) (Df : DevFrAl st OS s) (Hv : HvPt st Pt OS s) (Hi : HiCap511 st OS s)
    (Ep : EptPlaced st H OS Pt s) (objects : PtObjects st H OS s)
    (highObjects : HvObjects st H OS s) (a : A) {lbl : U64}
    (hc : DecArmS1a cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      S1aStep st Cs Ub ia ie s' ⦄ := by
  rcases hc with hc | ⟨p, sb, fi, dev, rfl⟩ | ⟨pp, ab, rfl, hl⟩ | ⟨rfl, hl⟩
  · refine WP.spec_mono (WP.spec_and
      (syscall.decode_invocation.armQZ2_s1a (Vc := Vc) (Ub := Ub) hA I hKZ hPI D P B Y hcap hks
        a hc hIq hSC len blk call don fp buf)
      (syscall.decode_invocation.armQZ2_hi hA hPl I W Hv hPI D P B Y hcap hks a hc hIq hSC len blk call don fp buf))
      fun r ⟨d, hi⟩ => ?_
    obtain ⟨_, _, _⟩ := r
    obtain ⟨Ub', hsub, hC, hK⟩ := (d.2.2.1 C).2
    exact ⟨H, OS, Vc, Ub', Pt, d.1.1, d.1.2.1, hsub, d.1.2.2.2.1 I.vcc, hC, hK, ArmQIAt.ptCap d.1 Cp.1, d.1.hvPt Hv, Cp.2,
      d.1.devFr Df, hi Hi, d.1.eptPlaced Ep, d.1.ptCap objects, d.1.hvObjects highObjects⟩
  · refine WP.spec_mono (syscall.decode_invocation.retype_eptPlaced hA D P B Y hcap hfm I.del.vr hPN C Kc hal I.vcc
      Cp.1 Cp.2 Ep Df Hv Hi objects highObjects a lbl len blk call don fp buf) fun r d => ?_
    obtain ⟨_, _, _⟩ := r
    obtain ⟨H', OS', Vn, Vc'', Pt', hQ, -, -, hV, hC, hK, hEp, hPc, hHv, hPg, hDf, hHi, objects', highObjects'⟩ := d
    exact ⟨H', OS', Vc'', Ub, Pt', hQ.1, hQ.2.1, Set.Subset.refl _, hV, hC, hK, hPc, hHv, hPg, hDf, hHi, hEp, objects', highObjects'⟩
  · refine WP.spec_mono (syscall.decode_invocation.assignHi W I D P B Y C.case.po a hl len blk call don fp buf)
      fun r d => ?_
    obtain ⟨_, s', _⟩ := r
    have tk : TabKeep st s s' := ⟨d.2.1.ksb, fun j => by rw [d.2.1.ksb]; exact d.2.1.tab I.del.vr j⟩
    obtain ⟨Ub', hsub, hC, hK⟩ := S1aColU.of d.1.1 (S1aArmCol.ofTab tk C)
    exact ⟨H, OS, Vc, Ub', Pt, d.1.1, d.1.2, hsub, d.2.1.vcCap I.vcc, hC, hK, d.2.1.ptCap Cp.1, d.2.1.hvPt Hv, Cp.2,
      d.2.1.devFr Df, d.2.2 Hi, d.2.1.eptPlaced Ep, d.2.1.ptCap objects, d.2.1.hvObjects highObjects⟩
  · refine WP.spec_mono (syscall.decode_invocation.makePool_s1aHi W I D P B Y hSC C Kc hal Cp Df Hv Hi Ep objects highObjects a hl len
      blk call don fp buf) fun r d => ?_
    obtain ⟨_, s', _⟩ := r
    rcases d with rfl | ⟨H', OS', E, hC, ⟨hPc, hPg⟩, hHv, hDf, hHi, hEp, objects', highObjects'⟩
    · exact ⟨H, OS, Vc, Ub, Pt, B, Y, Set.Subset.refl _, I.vcc, C, Kc, Cp.1, Hv, Cp.2, Df, Hi, Ep, objects, highObjects⟩
    · obtain ⟨Ub', hsub, hC', hK⟩ := S1aColU.of E.1 hC
      exact ⟨H', OS', Vc, Ub', Pt, E.1, E.2.1, hsub, E.2.2.2.1 I.vcc, hC', hK, hPc, hHv, hPg, hDf, hHi, hEp, objects', highObjects'⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
