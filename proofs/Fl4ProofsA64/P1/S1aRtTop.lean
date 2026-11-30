/-
P1 (aarch64, A64-S1A gen 9): **the joint retype top: S1aArmCol's column across `untyped::decode`** over the grown
heap and slot set (Architect ruling for gen 9, item 1; gen 8's item-4 finding, its `VcH` shape approved).

One MdbRtBlk `untyped.decode.blkI` call, with one end-state hook **`S1aEndI`**, which holds every heap- or slot-reading
field of the column at one creation end `H'`, `OS1 ∪ NewSl …`:
* `SlotPlaced`: S1aRtCol's `UtEnd.slotPlacedN`, with `hza` from MdbUtV's `UtArgs.zalA` (at an empty window no new
  slot exists, and S1aRetype's `UtEnd.slotPlaced` covers the kept ones);
* `TcbSlotsOS`: S1aTcbN's `UtEnd.tcbSlotsN`;
* `HeapKsOff`: S1aRetype's `UtEnd.heapKsOff`; `SlotKs`: S1aRtCol's `UtEnd.slotKsN`;
* `TabOm`: **`UtEnd.tabOm`**. A table word's `Ω` object is kept: it is the decode's own (no reset), or it meets the
  state block, which a RAM reset's region avoids (MdbUZD's `KsOffA`, the same `hks` as `heapKsOff`);
* `NtOffU`: S1aUser's `UtEnd.ntOffU` (its `UserOffUt` input from `SysL.userOffUb`, below); `UbFr`: `UtEnd.ubFr`;
* **`VcH` in the ruled shape** `∃ Vn Vc', (∀ v ∈ Vn, H' v = some (.other 12)) ∧ Vc' ⊆ Vc ∪ Vn ∧ VcCap Vc' OS' s' ∧
  VcH H' Vc'`, at `Vn = NewVc …` (MdbRtArm's `UtEnd.vcN`) and `Vc' = VcKeptR H Vc lo hi ∪ NewVc …` (S1aRtCol's
  `UtEnd.vcCapHN`). `VcKeptR ⊆ Vc` is immediate;
* the pool facts: S1aPoolOff's **`PoolEnd`** over the grown set, from a64's `UtEnd.poolW` at a kept-heap pool
  (S1aPoolOff's `UtX.poolH1`).

After the call, the ASID table is kept (S1aPoolRt's `untyped.decode.tabK`), so S1aPoolOff's **`PoolEnd.post`** gives
`PoolObj` and `PoolOff`, S1aUbRt's `UbPoolT.keep` gives `UbPoolT`, and S1aKsBr's `KsBridge.of` rebuilds `KsBridge` at
the kept block base.

**Item 2: `S1aCapCol` across retype at the grown set** (sized first: small, done here). `FrameOK` and `UserOffFr`
hold at every `SysL` state (MdbSysZ's `SysZ.fr`; MdbFrUt's `SysL.userOffFr`, from the carried tree), so they come
from the end's `SysL`. `UbFr` is kept: a frame cap covering a `Ub` word is non-null and not the source, so it is
kept with its cap (**`UtEnd.capFwd`**, as a64's `UtEnd.apFwd` for any cap; **`UtEnd.ubFr`**). The new frame caps
need nothing: `UbFr` asks for one covering cap. `NtOffU`'s `UserOffUt` input is then MdbFrUt's `SysL.userOffUb` at
the start (from `UbFr` and aligned `Ub`), not a case-fact hypothesis.

Tops: **`untyped.decode.s1aColV`** and **`syscall.decode_invocation.untyped_s1aColV`**. They take the hypotheses of
a64's `untyped.decode.armQIV` (without `SymL` / `PoolObj`, which the column carries) plus the column and
`S1aCapCol` at the start, aligned `Ub` and `VcCap Vc OS s0`, and post `SysL`, the ruled `Vc'`, the column at `H'`,
`OS'`, `Vc'` and `S1aCapCol` at `H'`, `OS'`.

(gen 11, item 3) **The hook factored** (as a64's MdbRtArm gen 147), so S1aRtV's shared-`Vn` top reuses it:
**`S1aEnd0`** (the hook's `Vn`-free fields), **`S1aEndV`** (`S1aEnd0` and one `Vn` carrying both `VcCap` over `V ∪ Vn`
and the ruled `VcH` witness), **`S1aEndV.init`** (`hI0`), **`UtEnd.s1aEndV`** (`hI`, the former lambda),
**`S1aEndV.fin`** (the former end). `untyped.decode.s1aColV`'s body now uses them (statement unchanged; `S1aEndI`
kept, no longer used here).

Named premises: none new (MdbSysZ's [P] `A64FrameMasks`, as `blkI`). Case facts: none new (MdbPoolN's `PoolNamed`
as read by S1aPoolOff's top).
-/
import Fl4ProofsA64.P1.S1aRtCol
import Fl4ProofsA64.P1.MdbRtArm
import Fl4ProofsA64.P1.S1aPoolOff
import Fl4ProofsA64.P1.S1aArmCol
import Fl4ProofsA64.P1.S1aUser
import Fl4ProofsA64.P1.S1aTcbN
import Fl4ProofsA64.P1.S1aKsBr
import Fl4ProofsA64.P1.S1aArmTop
import Fl4ProofsA64.P1.MdbFrUt
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

section ends
variable {s0 s1 s' : S} {slot p sb aligned nt us dest off win : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64}
  {lo hi : Nat}

/-- **`TabOm` at a creation's end** (module docstring). -/
theorem UtEnd.tabOm {kb : U64} (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (X : UtX H H1 lo hi us)
    (hR : H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
      hi = p.val + 2 ^ sb.val))
    (hks : dev = false → kb.val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ kb.val) (hkw : kb.val + 788736 ≤ 2 ^ 64)
    (h : TabOm H kb) : TabOm H' kb := by
  intro b hb
  obtain ⟨ha, q, k, hq, hk, hin⟩ := h b hb
  have hq1 : H1 q = some k := by
    rcases hR with rfl | ⟨hd, -, rfl, rfl⟩
    · exact hq
    · rcases X.kept q k hq with g | ⟨i1, i2⟩
      · exact g
      · exfalso
        obtain ⟨o, o1, o2, -, rfl⟩ := hb
        have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
        obtain ⟨j1, j2⟩ := hin
        have := hks hd
        rw [hv] at j1 j2
        omega
  exact ⟨ha, q, k, U.grow q k hq1, hk, hin⟩

/-- **A non-null decode slot other than the source keeps its cap** to the creation's end (as MdbRtArm's
`UtEnd.apFwd`, for any cap: a destination is null at the start, `CrtA.dn0`). -/
theorem UtEnd.capFwd (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    {y : U64} (hy : y ∈ OS) (hN : capA st s0 y ≠ .Null) (hne : y ≠ slot) :
    y ∈ OS1 ∧ capA st s' y = capA st s0 y := by
  have hy1 : y ∈ OS1 := U.nn y hy hN
  have hnd : ∀ j, j < win.val → y ≠ djA dest off j := by
    rintro j hj rfl; exact hN (U.A.dn0 j hj)
  exact ⟨hy1, (U.E.keep y hy1 hne hnd).trans (U.k1 y hy1 hne)⟩

/-- **`UbFr` at a creation's end over the grown slot set**: each frame cap covering a `Ub` word is kept
(`UtEnd.capFwd`; the source holds an `Untyped`). -/
theorem UtEnd.ubFr {fi : U64} {Ub : Set U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hsc : capA st s0 slot = .Untyped p sb fi dev) (h : UbFr st OS Ub s0) :
    UbFr st (OS1 ∪ NewSl dev nt us aligned win) Ub s' := fun b hb => by
  obtain ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, hr⟩ := h b hb
  have hne : y ≠ slot := by rintro rfl; rw [hsc] at hc; cases hc
  obtain ⟨hy1, he⟩ := U.capFwd hy (by rw [hc]; exact fun e => by cases e) hne
  exact ⟨y, Or.inl hy1, ptr, size, rights, x1, x2, x3, x4, bits, he.trans hc, hr⟩

end ends

variable (st) in
/-- **The column's heap- and slot-reading fields at a creation end** (module docstring; the `I` of the joint top's
`blkI` call). -/
def S1aEndI (H : Heap) (Cs OS Vc Ub : Set U64) (s0 : S) (H' : Heap) (O : Set U64) (s' : S) : Prop :=
  SlotPlaced H' O ∧ TcbSlotsOS H'.tcbs O ∧ HeapKsOff H' (L.ksb s0) ∧ SlotKs O (L.ksb s0) ∧ TabOm H' (L.ksb s0) ∧
    NtOffU H' Ub ∧ UbFr st O Ub s' ∧
    (∃ Vn Vc' : Set U64, (∀ v ∈ Vn, H' v = some (.other 12)) ∧ Vc' ⊆ Vc ∪ Vn ∧ VcCap st Vc' O s' ∧ VcH H' Vc') ∧
    PoolEnd st H Cs OS s0 H' O s'

/-! ## The end-state hook, factored (gen 11, item 3) -/

variable (st) in
/-- (gen 11) **The hook's `Vn`-free fields** (`S1aEndI` without its `VcH` clause). -/
def S1aEnd0 (H : Heap) (Cs OS Ub : Set U64) (s0 : S) (H' : Heap) (O : Set U64) (s' : S) : Prop :=
  SlotPlaced H' O ∧ TcbSlotsOS H'.tcbs O ∧ HeapKsOff H' (L.ksb s0) ∧ SlotKs O (L.ksb s0) ∧ TabOm H' (L.ksb s0) ∧
    NtOffU H' Ub ∧ UbFr st O Ub s' ∧ PoolEnd st H Cs OS s0 H' O s'

variable (st) in
/-- (gen 11) **The hook with the new VCPUs named** (module docstring, item 3): `S1aEnd0` and one `Vn` of new
`other 12` objects carrying both `VcCap` over `V ∪ Vn` (as MdbRtArm's `RtArmI`) and the ruled `VcH` witness
`Vc' ⊆ Vc ∪ Vn`. -/
def S1aEndV (H : Heap) (Cs OS Vc Ub : Set U64) (s0 : S) (H' : Heap) (O : Set U64) (s' : S) : Prop :=
  S1aEnd0 st H Cs OS Ub s0 H' O s' ∧
    ∃ Vn Vc' : Set U64, (∀ v ∈ Vn, H' v = some (.other 12)) ∧ (∀ V, VcCap st V OS s0 → VcCap st (V ∪ Vn) O s') ∧
      Vc' ⊆ Vc ∪ Vn ∧ VcCap st Vc' O s' ∧ VcH H' Vc'

section hookV
variable {U Ac Vc Ub : Set U64} {ia ie : Nat} {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
  {slot p sb fi : U64} {dev : Bool}

/-- (gen 11) **The hook at the decode's start** (`blkI`'s `hI0`). -/
theorem S1aEndV.init (C : S1aArmCol st H Cs OS Vc Ub s0) (K : S1aCapCol st H OS Ub s0) (hVC : VcCap st Vc OS s0) :
    S1aEndV st H Cs OS Vc Ub s0 H OS s0 :=
  ⟨⟨C.case.slot, C.case.ts, ⟨C.kb.ks, C.kb.ksIn⟩, C.kb.slotKs,
      fun b h => (by obtain ⟨hi, hh, rfl⟩ := asW_iff_atAF.1 h; exact C.kb.hT hi hh), C.nt, K.uf,
      fun _ _ hq => ⟨hq, fun _ hb _ _ => hb⟩⟩,
    ∅, Vc, fun _ h => absurd h (Set.notMem_empty _), fun V h => by rw [Set.union_empty]; exact h,
    Set.subset_union_left, hVC, C.vh⟩

/-- (gen 11) **The hook at every creation end** (`blkI`'s `hI`; the gen-9 `s1aColV` lambda, moved). -/
theorem UtEnd.s1aEndV
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev))
    (C : S1aArmCol st H Cs OS Vc Ub s0) (K : S1aCapCol st H OS Ub s0) (hal : ∀ b ∈ Ub, Aligned b)
    (hVC : VcCap st Vc OS s0) :
    ∀ (H1 H' : Heap) (OS1 : Set U64) (s1 s' : S) (lo hi : Nat) (aligned nt us dest off win : U64),
      UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win → UtX H H1 lo hi us →
        (win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) →
        (H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
          hi = p.val + 2 ^ sb.val)) →
        S1aEndV st H Cs OS Vc Ub s0 H' (OS1 ∪ NewSl dev nt us aligned win) s' := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  have hksw := B.ly.ksw
  have hks : dev = false → (L.ksb s0).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s0).val := fun hd => by
    subst hd
    exact (R.stz.2.2 slot R.src p sb fi R.cap).2
  have I0 := (S1aEndV.init C K hVC).1
  have hUO : UserOffUt st OS Ub s0 := B.userOffUb K.uf hal
  intro H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp
  have hSP : SlotPlaced H' (OS1 ∪ NewSl dev nt us aligned win) := by
    rcases hw with h0 | ⟨reset, hU⟩
    · rintro y (hy | ⟨-, j, hj, -⟩)
      · exact E.slotPlaced X C.case.slot y hy
      · omega
    · exact E.slotPlacedN X (fun _ => (UtArgs.zalA R.ty R.ext R.cap R.utv hU).1) C.case.slot
  obtain ⟨hc, hv⟩ := UtEnd.vcCapHN D P B hcap E X hw hp hVC C.vh
  refine ⟨⟨hSP, E.tcbSlotsN P.heap E.kin C.case.ts, E.heapKsOff X hks I0.2.2.1, E.slotKsN X hks C.kb.slotKs,
    E.tabOm X hp hks hksw I0.2.2.2.2.1, E.ntOffU R X hw hUO C.nt, E.ubFr R.cap K.uf, ?_⟩,
    _, _, (E.vcN X hw hksw).1, (E.vcN X hw hksw).2,
    Set.union_subset_union_left _ fun v (hv : v ∈ VcKeptR H Vc lo hi) => hv.1, hc, hv⟩
  intro q hn hq
  have hq1 := X.poolH1 D P B hcap hp hn hq
  exact ⟨E.grow q _ hq1, fun b w g1 g2 => E.poolW X hq1 w g1 g2⟩

/-- (gen 11) **From the hook at the end to the column at the same `(H', OS')`** (the gen-9 `s1aColV` end, moved):
the ASID table kept (S1aPoolRt's `tabK` post), `PoolEnd.post`, `UbPoolT.keep`, `KsBridge.of`; `S1aCapCol` from the
end's `SysL`. -/
theorem S1aEndV.fin {Sg Scs Vc' Ub' Pt : Set U64} {Z : U64 → Nat} {s' : S} {H' : Heap} {OS' : Set U64}
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot)
    (hvr : VrOK H.omega Sg Scs Z OS Vc' Ub' (L.ksb s0) Pt) (hPN : PoolNamed st OS s0)
    (C : S1aArmCol st H Cs OS Vc Ub s0) (B' : SysL st H' Cs OS' ia ie s')
    (hW : WritesIn st s0 s' (fun b => ¬ AsW (L.ksb s0) b)) (E : S1aEndV st H Cs OS Vc Ub s0 H' OS' s') :
    ∃ Vn Vc'' : Set U64, (∀ v ∈ Vn, H' v = some (.other 12)) ∧ (∀ V, VcCap st V OS s0 → VcCap st (V ∪ Vn) OS' s') ∧
      Vc'' ⊆ Vc ∪ Vn ∧ VcCap st Vc'' OS' s' ∧ S1aArmCol st H' Cs OS' Vc'' Ub s' ∧ S1aCapCol st H' OS' Ub s' := by
  obtain ⟨⟨hSP, hTS, hKO', hSK, hTO', hNT, hUF, hPE⟩, Vn, Vc'', hVn, hVT, hsub, hC, hV⟩ := E
  have hfit : ∀ q, H q = some (.other 12) → q.val + 4096 ≤ 2 ^ 64 := fun q hq => by
    have := P.heap.fits q _ hq
    simpa only [HKind.bits, Nat.reducePow] using this
  have hta : ∀ i, Aligned (wa (L.ksb s0) (AtOff i)) := fun i => hvr.al _ (Or.inr (asW_at _ i))
  have hk : L.ksb s' = L.ksb s0 := hW.1
  obtain ⟨hpo1, hpo2⟩ := PoolEnd.post hfit (asid_table_keep hW hta) hPN hPE
  exact ⟨Vn, Vc'', hVn, hVT, hsub, hC, ⟨⟨hSP, hTS, hpo2 C.case.pobj C.case.po, hpo1 C.case.pobj⟩,
    KsBridge.of (by rw [hk]; exact hKO') (by rw [hk]; exact hSK) (by rw [hk]; exact C.kb.ksU)
      (by rw [hk]; exact hTO'), hNT, UbPoolT.keep hW hta C.pool, hV⟩, hUF, B'.userOffFr, B'.sys.fr⟩

end hookV

section top
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 2000000 in
/-- **The joint retype top: the S1a column across `untyped::decode`** (module docstring). -/
theorem untyped.decode.s1aColV (hA : P0.ArchTotal ar) {U Ac Sg Scs Vc' Ub' Pt Vc Ub : Set U64} {Z : U64 → Nat}
    {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (hvr : VrOK H.omega Sg Scs Z OS Vc' Ub' (L.ksb s0) Pt) (hPN : PoolNamed st OS s0)
    (C : S1aArmCol st H Cs OS Vc Ub s0) (K : S1aCapCol st H OS Ub s0) (hal : ∀ b ∈ Ub, Aligned b)
    (hVC : VcCap st Vc OS s0)
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' Vn Vc'' : Set U64), SysL st H' Cs OS' ia ie s' ∧ (∀ v ∈ Vn, H' v = some (.other 12)) ∧
        Vc'' ⊆ Vc ∪ Vn ∧ VcCap st Vc'' OS' s' ∧ S1aArmCol st H' Cs OS' Vc'' Ub s' ∧ S1aCapCol st H' OS' Ub s' ⦄ := by
  refine WP.spec_mono (WP.spec_and (untyped.decode.blkI hA D P B hcap hfm a lbl len buf
    (S1aEndV st H Cs OS Vc Ub s0) (S1aEndV.init C K hVC) (UtEnd.s1aEndV D P B hcap C K hal hVC))
    (untyped.decode.tabK hA D P B hcap hfm hvr a lbl len buf)) ?_
  rintro ⟨r, s', a'⟩ ⟨⟨H', OS', B', -, hE⟩, hW⟩
  obtain ⟨Vn, Vc'', hVn, -, hsub, hC, hcol, hK⟩ := S1aEndV.fin P hvr hPN C B' hW hE
  exact ⟨H', OS', Vn, Vc'', B', hVn, hsub, hC, hcol, hK⟩

/-- **The untyped arm of `decode_invocation` carries the S1a column** (`untyped.decode.s1aColV`). -/
theorem syscall.decode_invocation.untyped_s1aColV (hA : P0.ArchTotal ar) {U Ac Sg Scs Vc' Ub' Pt Vc Ub : Set U64}
    {Z : U64 → Nat} {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (hvr : VrOK H.omega Sg Scs Z OS Vc' Ub' (L.ksb s0) Pt) (hPN : PoolNamed st OS s0)
    (C : S1aArmCol st H Cs OS Vc Ub s0) (K : S1aCapCol st H OS Ub s0) (hal : ∀ b ∈ Ub, Aligned b)
    (hVC : VcCap st Vc OS s0)
    (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s0 a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' Vn Vc'' : Set U64), SysL st H' Cs OS' ia ie s' ∧ (∀ v ∈ Vn, H' v = some (.other 12)) ∧
        Vc'' ⊆ Vc ∪ Vn ∧ VcCap st Vc'' OS' s' ∧ S1aArmCol st H' Cs OS' Vc'' Ub s' ∧ S1aCapCol st H' OS' Ub s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  exact untyped.decode.s1aColV hA D P B hcap hfm hvr hPN C K hal hVC a lbl len buf

end top

end ST
end R
end W7

end

end Fl4ProofsA64.P1
