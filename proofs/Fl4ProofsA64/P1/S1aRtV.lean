/-
P1 (aarch64, A64-S1A gen 11): **the joint retype top with one shared `Vn`** (Architect ruling for gen 11, item 3;
a64 gen 147's factored retype hook, MdbRtArm's `RtArmI` / `UtEnd.rtArmI` / `RtArmI.fin` / `ArmQIVAt`).

One MdbRtBlk `untyped.decode.blkI` call with the hook `RtArmI ∧ S1aEndV` (`hI0` / `hI` the pairs of a64's
`RtArmI.init` / `UtEnd.rtArmI` and S1aRtTop's `S1aEndV.init` / `UtEnd.s1aEndV`; no hook body copied). At the one
`(H', OS')` it returns:
* a64's `RtArmI.fin` gives `ArmQIVAt … H' OS' Vn₀ s'` (with `TabKeep` from S1aPoolRt's `tabK`, as `armQIV`);
* S1aRtTop's `S1aEndV.fin` gives the column at `H'`, `OS'`, `Vc''` with `Vc'' ⊆ Vc ∪ Vn`, `S1aCapCol`, and for
  the same `Vn` the two `Vn`-reading fields of `ArmQIVAt` (`VcCap` over `V ∪ Vn`, `Vn` new `other 12` objects).
`ArmQIVAt`'s other fields do not read `Vn`, so it is restated at `Vn` (both witnesses are MdbRtArm's `NewVc` at the
hook): **`ArmQIVAt.reVn`**. Hence one `Vn` serves `ArmQIV` and the ruled `VcH` / `∃ Vc''` witness.

* **`S1aRtVAt`** (def, the post): `∃ H' OS' Vn Vc'', ArmQIVAt … H' OS' Vn s' ∧ TabKeep s0 s' ∧ Vc'' ⊆ Vc ∪ Vn ∧
  VcCap Vc'' OS' s' ∧ S1aArmCol … H' Cs OS' Vc'' Ub s' ∧ S1aCapCol … H' OS' Ub s'`.
* (gen 21) **`untyped.decode.s1aRtVJ`**: the same top with one more creation-end hook `J` (any `blkI` hook)
  returned at the same `(H', OS')`; `s1aRtV` is its instance at `J = True` (S1aPtStep uses it at `PtCap ∧ PtHG`).
* Tops **`untyped.decode.s1aRtV`** and **`syscall.decode_invocation.untyped_s1aRtV`**: a64's `armQIV` hypotheses
  (`PoolObj` from the column) and S1aRtTop's `s1aColV` ones (`S1aCapCol`, aligned `Ub`, `VcCap Vc OS s0`).

Named premises: none new (MdbSysZ's [P] `A64FrameMasks`, as `blkI`). Case facts: none new (MdbPoolN's `PoolNamed`).
-/
import Fl4ProofsA64.P1.S1aRtTop
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Rp Nt : Set U64}

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}

/-- **`ArmQIVAt` at another `Vn` with the same two `Vn`-reading facts** (module docstring). -/
theorem ArmQIVAt.reVn {s0 s : S} {H' : Heap} {OS' Vn Vn' : Set U64} (h : ArmQIVAt st H Cs OS ia ie s0 H' OS' Vn s)
    (hV : ∀ V, VcCap st V OS s0 → VcCap st (V ∪ Vn') OS' s) (hN : ∀ v ∈ Vn', H' v = some (.other 12)) :
    ArmQIVAt st H Cs OS ia ie s0 H' OS' Vn' s :=
  ⟨h.1, h.2.1, h.2.2.1, hV, hN, h.2.2.2.2.2⟩

variable (st) in
/-- **The joint retype post at one `(H', OS', Vn)`** (module docstring). -/
def S1aRtVAt (H : Heap) (Cs OS Vc Ub : Set U64) (ia ie : Nat) (s0 s' : S) : Prop :=
  ∃ (H' : Heap) (OS' Vn Vc'' : Set U64), ArmQIVAt st H Cs OS ia ie s0 H' OS' Vn s' ∧ TabKeep st s0 s' ∧
    Vc'' ⊆ Vc ∪ Vn ∧ VcCap st Vc'' OS' s' ∧ S1aArmCol st H' Cs OS' Vc'' Ub s' ∧ S1aCapCol st H' OS' Ub s'

section top
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 2000000 in
/-- (gen 21) **The joint retype top with one more creation-end hook `J`** at the same `(H', OS')` (module docstring;
`s1aRtV` is its instance at `J = True`; S1aPtStep's `untyped_s1aRtVPt` at `PtCap ∧ PtHG`). -/
theorem untyped.decode.s1aRtVJH (hA : P0.ArchTotal ar) {U Ac Sg Scs Vc' Ub' Pt Vc Ub : Set U64} {Z : U64 → Nat}
    {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0) (Y : SymL st H Cs s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (hvr : VrOK H.omega Sg Scs Z OS Vc' Ub' (L.ksb s0) Pt) (hPN : PoolNamed st OS s0)
    (C : S1aArmCol st H Cs OS Vc Ub s0) (K : S1aCapCol st H OS Ub s0) (hal : ∀ b ∈ Ub, Aligned b)
    (hVC : VcCap st Vc OS s0) (a : A) (lbl len buf : U64) (J : Heap → Set U64 → S → Prop) (hJ0 : J H OS s0)
    (hJ : ∀ (H1 H' : Heap) (OS1 : Set U64) (s1 s' : S) (lo hi : Nat) (aligned nt us dest off win : U64),
      UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win → UtX H H1 lo hi us →
        (win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) →
        (H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
          hi = p.val + 2 ^ sb.val)) →
        WinHi st s' aligned nt us win.val → J H' (OS1 ∪ NewSl dev nt us aligned win) s') :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' Vn Vc'' : Set U64), (ArmQIVAt st H Cs OS ia ie s0 H' OS' Vn s' ∧ TabKeep st s0 s' ∧
        Vc'' ⊆ Vc ∪ Vn ∧ VcCap st Vc'' OS' s' ∧ S1aArmCol st H' Cs OS' Vc'' Ub s' ∧ S1aCapCol st H' OS' Ub s') ∧
        J H' OS' s' ⦄ := by
  refine WP.spec_mono (WP.spec_and (untyped.decode.blkIH hA D P B hcap hfm a lbl len buf
    (fun H' O s' => (RtArmI st H Cs OS s0 H' O s' ∧ S1aEndV st H Cs OS Vc Ub s0 H' O s') ∧ J H' O s')
    ⟨⟨RtArmI.init Y, S1aEndV.init C K hVC⟩, hJ0⟩
    fun H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp WH =>
      ⟨⟨UtEnd.rtArmI D P B Y hcap H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp,
        UtEnd.s1aEndV D P B hcap C K hal hVC H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp⟩,
        hJ H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp WH⟩)
    (untyped.decode.tabK hA D P B hcap hfm hvr a lbl len buf)) ?_
  rintro ⟨r, s', a'⟩ ⟨⟨H', OS', B', hb', ⟨hR, hE⟩, hJ'⟩, hW⟩
  have tk : TabKeep st s0 s' := TabKeep.ofW hvr hW fun _ h => h
  obtain ⟨_, hQ⟩ := RtArmI.fin P.heap hPN C.case.pobj B' hb' hR tk
  obtain ⟨Vn, Vc'', hVn, hVT, hsub, hC, hcol, hK⟩ := S1aEndV.fin P hvr hPN C B' hW hE
  exact ⟨H', OS', Vn, Vc'', ⟨hQ.reVn hVT hVn, tk, hsub, hC, hcol, hK⟩, hJ'⟩

/-- The original post follows from the shared creation proof. -/
theorem untyped.decode.s1aRtVJ (hA : P0.ArchTotal ar) {U Ac Sg Scs Vc' Ub' Pt Vc Ub : Set U64} {Z : U64 → Nat}
    {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0) (Y : SymL st H Cs s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (hvr : VrOK H.omega Sg Scs Z OS Vc' Ub' (L.ksb s0) Pt) (hPN : PoolNamed st OS s0)
    (C : S1aArmCol st H Cs OS Vc Ub s0) (K : S1aCapCol st H OS Ub s0) (hal : ∀ b ∈ Ub, Aligned b)
    (hVC : VcCap st Vc OS s0) (a : A) (lbl len buf : U64) (J : Heap → Set U64 → S → Prop) (hJ0 : J H OS s0)
    (hJ : ∀ (H1 H' : Heap) (OS1 : Set U64) (s1 s' : S) (lo hi : Nat) (aligned nt us dest off win : U64),
      UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win → UtX H H1 lo hi us →
        (win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) →
        (H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
          hi = p.val + 2 ^ sb.val)) →
        J H' (OS1 ∪ NewSl dev nt us aligned win) s') :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' Vn Vc'' : Set U64), (ArmQIVAt st H Cs OS ia ie s0 H' OS' Vn s' ∧ TabKeep st s0 s' ∧
        Vc'' ⊆ Vc ∪ Vn ∧ VcCap st Vc'' OS' s' ∧ S1aArmCol st H' Cs OS' Vc'' Ub s' ∧ S1aCapCol st H' OS' Ub s') ∧
        J H' OS' s' ⦄ :=
  untyped.decode.s1aRtVJH hA D P B Y hcap hfm hvr hPN C K hal hVC a lbl len buf J hJ0
    fun H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp _ =>
      hJ H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp

/-- **The joint retype top with one shared `Vn`** (module docstring; gen 21: `s1aRtVJ` at `J = True`). -/
theorem untyped.decode.s1aRtV (hA : P0.ArchTotal ar) {U Ac Sg Scs Vc' Ub' Pt Vc Ub : Set U64} {Z : U64 → Nat}
    {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0) (Y : SymL st H Cs s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (hvr : VrOK H.omega Sg Scs Z OS Vc' Ub' (L.ksb s0) Pt) (hPN : PoolNamed st OS s0)
    (C : S1aArmCol st H Cs OS Vc Ub s0) (K : S1aCapCol st H OS Ub s0) (hal : ∀ b ∈ Ub, Aligned b)
    (hVC : VcCap st Vc OS s0) (a : A) (lbl len buf : U64) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      S1aRtVAt st H Cs OS Vc Ub ia ie s0 s' ⦄ :=
  WP.spec_mono (untyped.decode.s1aRtVJ hA D P B Y hcap hfm hvr hPN C K hal hVC a lbl len buf (fun _ _ _ => True)
    trivial fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) fun _ ⟨H', OS', Vn, Vc'', h, _⟩ => ⟨H', OS', Vn, Vc'', h⟩

/-- **The untyped arm of `decode_invocation`, joint retype post with one shared `Vn`** (`untyped.decode.s1aRtV`). -/
theorem syscall.decode_invocation.untyped_s1aRtV (hA : P0.ArchTotal ar) {U Ac Sg Scs Vc' Ub' Pt Vc Ub : Set U64}
    {Z : U64 → Nat} {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0) (Y : SymL st H Cs s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (hvr : VrOK H.omega Sg Scs Z OS Vc' Ub' (L.ksb s0) Pt) (hPN : PoolNamed st OS s0)
    (C : S1aArmCol st H Cs OS Vc Ub s0) (K : S1aCapCol st H OS Ub s0) (hal : ∀ b ∈ Ub, Aligned b)
    (hVC : VcCap st Vc OS s0) (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s0 a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ r s' _ =>
      S1aRtVAt st H Cs OS Vc Ub ia ie s0 s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  exact untyped.decode.s1aRtV hA D P B Y hcap hfm hvr hPN C K hal hVC a lbl len buf

end top

end ST
end R
end W7

end

end Fl4ProofsA64.P1
