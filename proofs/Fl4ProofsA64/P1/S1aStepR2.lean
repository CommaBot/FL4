/-
P1 (aarch64): the S1a step with R2 (A64-S1A gen 41, closing B2).

`S1aStepR2` is S1aStep's common post together with R2 and the kernel-table / Untyped separation (`S1aKtUt`) at the
same end heap, slots and footprint, over the same fixed kernel table set. `s1aStepR2` proves it on every arm of
`DecArmS1aH` from R2 at entry: the decoder typing is derived from R2 (`S1aR2Core.hvs`), and every column of the post
that R2 states is taken from it or kept beside it.

Named premises: [P] `P0.ArchTotal`, [P] `MaxSpi` (IrqControl), [P] `ArchPlat`, [P] `KTab` (Retype),
[P] `A64FrameMasks` (Retype), as in the arms' tops.
Case facts: the existing deletion typing `HiDelTy` at R2's witnesses (`W`), as the arms' tops take it.
-/
import Fl4ProofsA64.P1.S1aStepH
import Fl4ProofsA64.P1.S1aPtCol
import Fl4ProofsA64.P1.S1aR2KtDel
import Fl4ProofsA64.P1.S1aKtUtArms
import Fl4ProofsA64.P1.S1aR2Transport
import Fl4ProofsA64.P1.S1aR2AssignPost
import Fl4ProofsA64.P1.S1aR2MakePool
import Fl4ProofsA64.P1.S1aR2RetypeTop

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt Pp Tb Hr Te Kt Uq : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- R2 at some witnesses of the walks. -/
def S1aR2Ex (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS Pt Kt : Set U64) (n : U64) (s : S) : Prop :=
  ∃ (Pp Tb Hr Te : Set U64) (Lv Re bits : U64 → Nat), S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s

theorem S1aR2.ex {s : S} (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) : S1aR2Ex st H OS Pt Kt n s :=
  ⟨_, _, _, _, _, _, _, h⟩

theorem S1aDelKt.ex {s : S} (h : S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) :
    S1aKtUt st OS Kt s ∧ S1aR2Ex st H OS Pt Kt n s :=
  ⟨h.2, S1aR2.ex h.1.1⟩

/-- Every `HighVSpace` root is in the footprint. -/
theorem S1aR2.hvPt {s : S} (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) : HvPt st Pt OS s := by
  intro y hy p m a cap
  have held : p ∈ Hr := by
    rw [h.highRoots]
    exact ⟨y, hy, m, a, cap⟩
  exact h.highFootprint ⟨p, held, Or.inl rfl⟩

/-- The separation and R2, proved separately, of one invocation. -/
private theorem both {α β : Type _} {m : Result (α × S × β)} {X : S → Prop}
    (r2 : m ⦃ _ s' _ => X s' ⦄) (kt : m ⦃ _ s' _ => S1aKtUt st OS Kt s' ⦄)
    (ex : ∀ s', X s' → S1aR2Ex st H OS Pt Kt n s') :
    m ⦃ _ s' _ => S1aKtUt st OS Kt s' ∧ S1aR2Ex st H OS Pt Kt n s' ⦄ :=
  WP.spec_mono (WP.spec_and r2 kt) fun r h => by
    obtain ⟨_, _, _⟩ := r
    exact ⟨h.2, ex _ h.1⟩

private theorem deletion {α β : Type _} {m : Result (α × S × β)}
    (d : m ⦃ _ s' _ => S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s' ⦄) :
    m ⦃ _ s' _ => S1aKtUt st OS Kt s' ∧ S1aR2Ex st H OS Pt Kt n s' ⦄ :=
  WP.spec_mono d fun r h => by
    obtain ⟨_, _, _⟩ := r
    exact h.ex

set_option maxHeartbeats 4000000 in
/-- **R2 and the separation on every `DecArmQH` arm**, at the entry's heap, slots and footprint. -/
theorem syscall.decode_invocation.armQH_r2 (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar) {s : S}
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (sep : S1aKtUt st OS Kt s)
    (Df : DevFrAl st OS s) (Hy : S1aDecHyps st H Pt hPl.ipa s cap) (a : A) {lbl : U64} (hc : DecArmQH cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aKtUt st OS Kt s' ∧ S1aR2Ex st H OS Pt Kt hPl.ipa s' ⦄ := by
  have place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s) :=
    ⟨W.pools, W.tables, W.granules, W.high, W.stage2⟩
  have ptKs := hks.ptAsWG R.footprint B.ly.ksw (R.footprint.fit I.del.heap)
  have vr := I.del.vr
  have kept (arm : DecArmR2Keep cap lbl) :
      syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
        S1aKtUt st OS Kt s' ∧ S1aR2Ex st H OS Pt Kt hPl.ipa s' ⦄ :=
    both (syscall.decode_invocation.keepSlotsExactR2 hA R I D P B Y hks hcap arm a len blk call don fp buf)
      (syscall.decode_invocation.keepSlots_ktUt hA sep I D P B Y hks hcap arm a len blk call don fp buf)
      fun _ h => h.ex
  have cache (arm : DecArmR2Cache cap lbl) :
      syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
        S1aKtUt st OS Kt s' ∧ S1aR2Ex st H OS Pt Kt hPl.ipa s' ⦄ :=
    both (syscall.decode_invocation.cacheExactR2 R place I D hA a arm len blk call don fp buf)
      (syscall.decode_invocation.cache_ktUt sep I D hA a arm len slot blk call don fp buf) fun _ h => h.ex
  rcases hc with (hc | hc) | ⟨t, rfl, hl⟩ | rfl | ⟨nt, b, sd, rv, rfl⟩ | ⟨e, b, sd, rv, g, gr, rfl⟩ | ⟨t, rfl, hl⟩ |
    ⟨t, rfl, hl⟩ | ⟨v, rfl, hl⟩ | ⟨v, rfl, hl⟩ | ⟨v, rfl, hl⟩ | ⟨v, rfl, hl⟩ | ⟨v, rfl, hl⟩ |
    ⟨p, m, x, rfl⟩ | ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ | hc | ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ |
    ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ | ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ |
    ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ | ⟨p, m, x, v, rfl, hl⟩ | ⟨p, m, x, v, rfl, hl⟩ |
    ⟨p, l, m, x, v, rfl⟩
  · rcases hc with ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ |
      ⟨t, rfl, hl⟩ | ⟨irq, rfl, hl⟩ | ⟨irq, rfl, hl⟩ | ⟨hf, hl⟩
    · exact deletion (syscall.decode_invocation.tcbInstall_kt hA I hPl W hPI D P B Y hks R sep a (Or.inl hl)
        len blk call don fp buf)
    · exact deletion (syscall.decode_invocation.tcbInstall_kt hA I hPl W hPI D P B Y hks R sep a
        (Or.inr (Or.inl hl)) len blk call don fp buf)
    · exact deletion (syscall.decode_invocation.tcbInstall_kt hA I hPl W hPI D P B Y hks R sep a
        (Or.inr (Or.inr (Or.inl hl))) len blk call don fp buf)
    · exact deletion (syscall.decode_invocation.tcbInstall_kt hA I hPl W hPI D P B Y hks R sep a
        (Or.inr (Or.inr (Or.inr (Or.inl hl)))) len blk call don fp buf)
    · subst lbl
      exact deletion (syscall.decode_invocation.setEpt_kt hA I hPl W D P B Y hks R sep a
        (fun x hx h0 => (SlotCov.offs P.heap B (hSC x hx h0)).2.1) len blk call don fp buf)
    · exact deletion (syscall.decode_invocation.tcbInstall_kt hA I hPl W hPI D P B Y hks R sep a
        (Or.inr (Or.inr (Or.inr (Or.inr hl)))) len blk call don fp buf)
    · exact deletion (syscall.decode_invocation.irqHandler_kt I D P B Y R sep a (Or.inl hl)
        (hIq irq rfl (Or.inl hl)) hSC len blk call don fp buf)
    · exact deletion (syscall.decode_invocation.irqHandler_kt I D P B Y R sep a (Or.inr hl)
        (hIq irq rfl (Or.inr hl)) hSC len blk call don fp buf)
    · exact deletion (syscall.decode_invocation.cnodeRvDel_kt I hPl W D P B Y hcap hf hks R sep a hl
        len blk call don fp buf)
  · by_cases copy : capFam cap = .cnode ∧ (lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨
      lbl = fl4_abi.label.CNodeMove ∨ lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    · exact both (syscall.decode_invocation.cnodeExactR2 R I D P B Y hcap copy.1 copy.2 a len blk call don fp buf)
        (syscall.decode_invocation.cnode_s1aKtUt D P B sep a len blk call don fp buf copy.2 copy.1 hcap)
        fun _ h => h.ex
    have arm : DecArmKK3 cap lbl := hc.imp (fun h => ⟨h, copy⟩) id
    refine both (syscall.decode_invocation.keepingExactR2 hA R place I D P B Y hcap hks Hy.mcp Hy.cs arm a len
      blk call don fp buf) ?_ fun _ h => h.ex
    rcases arm with kk | ⟨t, rfl, hl⟩
    · exact WP.spec_mono (syscall.decode_invocation.armKKAt hA I D P B Y hcap hks a kk len blk call don fp buf)
        fun r d => by
          obtain ⟨_, _, _⟩ := r
          exact sep.keep d.2.2.1
    · exact WP.spec_mono (syscall.decode_invocation.prio_armQIKAt (Vc := Vc) hA D P B Y I.del.vr hks I.del.sca hcap Hy.mcp
        Hy.cs a hl len blk call don fp buf) fun r d => by
          obtain ⟨_, _, _⟩ := r
          exact sep.keep d.2.2.1
  · exact deletion (syscall.decode_invocation.ssp_kt hA I hPl W hPI D P B Y hks hcap Hy.toArmDecHyps R sep a hl
      len blk call don fp buf)
  · exact both (syscall.decode_invocation.irqCtlExactR2 hA hM R I D P B Y hcap a lbl len blk call don fp buf)
      (syscall.decode_invocation.irqCtl_ktUt hA hM sep I D P B Y hcap a lbl len blk call don fp buf) fun _ h => h.ex
  · exact kept (Or.inl ⟨nt, b, sd, rv, rfl⟩)
  · exact both (syscall.decode_invocation.endpointExactR2 hA R I D P B Y hks hcap a lbl len blk call don fp buf)
      (syscall.decode_invocation.endpoint_ktUt hA sep I D P B Y hks hcap a lbl len blk call don fp buf)
      fun _ h => h.ex
  · exact kept (Or.inr (Or.inl ⟨t, rfl, Or.inl hl⟩))
  · exact kept (Or.inr (Or.inl ⟨t, rfl, Or.inr hl⟩))
  · exact kept (Or.inr (Or.inr (Or.inl ⟨v, rfl, Or.inl hl⟩)))
  · exact kept (Or.inr (Or.inr (Or.inl ⟨v, rfl, Or.inr (Or.inl hl)⟩)))
  · exact kept (Or.inr (Or.inr (Or.inl ⟨v, rfl, hl.elim (fun h => Or.inr (Or.inr (Or.inl h)))
      (fun h => Or.inr (Or.inr (Or.inr (Or.inl h))))⟩)))
  · exact kept (Or.inr (Or.inr (Or.inl ⟨v, rfl, hl.elim (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))⟩)))
  · exact kept (Or.inr (Or.inr (Or.inl ⟨v, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hl)))))⟩)))
  · exact cache (Or.inl ⟨p, m, x, rfl⟩)
  · exact cache (Or.inr (Or.inr (Or.inr (Or.inr ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩))))
  · exact cache (hc.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact kept (Or.inr (Or.inr (Or.inr ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩)))
  · subst lbl
    exact both (syscall.decode_invocation.frameUnmapExactR2 hA hPl R place I P B hcap D ptKs a len blk call don fp
        buf)
      (syscall.decode_invocation.frameUnmap_ktUt hA hPl sep R place I P hcap D ptKs a len blk call don fp buf)
      fun _ h => h.ex
  · subst lbl
    let f : vspace.FrameCap := ⟨fp', fsz, fr, fd, fm, fe, fa, fv⟩
    exact both (syscall.decode_invocation.accessExactR2 hA f R I P B Y D ptKs a len blk call don fp buf)
      (syscall.decode_invocation.access_ktUt hA f sep R I P B Y D ptKs a len blk call don fp buf) fun _ h => h.ex
  · subst lbl
    exact both (syscall.decode_invocation.frameMapExactR2 hA hPl R vr P B Df hcap D ptKs a len blk call don fp buf)
      (syscall.decode_invocation.frameMap_ktUt hA hPl sep R vr P B Df hcap D a len blk call don fp buf)
      fun _ h => h.ex
  · subst lbl
    exact both (syscall.decode_invocation.pageTableMapExactR2 hPl R vr P B D hcap ptKs a len blk call don fp buf)
      (syscall.decode_invocation.pageTableMap_ktUt hPl sep R vr P D hcap a len blk call don fp buf)
      fun _ ⟨_, _, _, _, _, h⟩ => h.ex
  · subst lbl
    refine both (X := S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa) ?_
      (syscall.decode_invocation.pageTableUnmap_ktUt hA hPl sep R place I D P B hcap ptKs a len blk call don fp buf)
      fun _ h => h.ex
    cases m
    · exact syscall.decode_invocation.unmapUnmappedExactR2 R place I D P B hcap a len blk call don fp buf
    · exact syscall.decode_invocation.unmapMappedExactR2 hA hPl R place I D P B hcap ptKs a len blk call don fp buf
  · exact cache (Or.inr (Or.inl ⟨p, l, m, x, v, rfl⟩))

/-- **The common S1a step post with R2**: `S1aStep`'s clauses, then R2 and the separation at the same heap, slots and
footprint. -/
def S1aStepR2 (st : machine.Store S) [L : LawfulStore st] (Cs Ub Kt : Set U64) (ia ie : Nat) (n : U64)
    (s' : S) : Prop :=
  ∃ (H' : Heap) (OS' Vc' Ub' Pt' : Set U64), (SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ∧ Ub' ⊆ Ub ∧
    VcCap st Vc' OS' s' ∧ S1aArmCol st H' Cs OS' Vc' Ub' s' ∧ S1aCapCol st H' OS' Ub' s' ∧
    PtCap st Pt' OS' s' ∧ HvPt st Pt' OS' s' ∧ PtHG H' Pt' ∧ DevFrAl st OS' s' ∧ HiCap511 st OS' s' ∧
    EptPlaced st H' OS' Pt' s' ∧ PtObjects st H' OS' s' ∧ HvObjects st H' OS' s') ∧
    S1aKtUt st OS' Kt s' ∧ S1aR2Ex st H' OS' Pt' Kt n s'

theorem S1aStepR2.toStep {s : S} (h : S1aStepR2 st Cs Ub Kt ia ie n s) : S1aStep st Cs Ub ia ie s :=
  let ⟨H', OS', Vc', Ub', Pt', step, _⟩ := h
  ⟨H', OS', Vc', Ub', Pt', step⟩

/-- A post at an end whose footprint columns are R2's own. -/
theorem S1aStepR2.ofR2 {H' : Heap} {OS' Vc' Ub' Pt' Pp' Tb' Hr' Te' : Set U64} {Lv' Re' bits' : U64 → Nat} {s : S}
    (B : SysL st H' Cs OS' ia ie s) (Y : SymL st H' Cs s) (sub : Ub' ⊆ Ub) (vc : VcCap st Vc' OS' s)
    (C : S1aArmCol st H' Cs OS' Vc' Ub' s) (Kc : S1aCapCol st H' OS' Ub' s) (Df : DevFrAl st OS' s)
    (sep : S1aKtUt st OS' Kt s) (R : S1aR2 st H' OS' Pt' Pp' Tb' Hr' Te' Kt Lv' Re' bits' n s) :
    S1aStepR2 st Cs Ub Kt ia ie n s :=
  ⟨H', OS', Vc', Ub', Pt', ⟨B, Y, sub, vc, C, Kc, R.pageTables, R.hvPt, R.footprint, Df, R.highHeaders, R.eptRoots,
    R.pageObjects, R.highObjects⟩, sep, R.ex⟩

set_option maxHeartbeats 4000000 in
/-- **The S1a step with R2** on every arm of `DecArmS1aH`. -/
theorem syscall.decode_invocation.s1aStepR2 (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (KT : KTab ar Kt KLv) {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (hfm : A64FrameMasks st s) (hPN : PoolNamed st OS s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (hal : ∀ b ∈ Ub, Aligned b) (a : A)
    {lbl : U64} (hc : DecArmS1aH cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (mcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (cs : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (fh : ∀ t, cap = .Thread t → NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (sep : S1aKtUt st OS Kt s)
    (Df : DevFrAl st OS s) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aStepR2 st Cs Ub Kt ia ie hPl.ipa s' ⦄ := by
  have Cp : PtCap st Pt OS s ∧ PtHG H Pt := ⟨R.pageTables, R.footprint⟩
  obtain ⟨pools, tables, level, _, stage2, depth, width, hp, ht, he, ty, no3, hi, ty2, place2, heap2⟩ :=
    R.core.hvs W.pools W.tables W.granules W.stage2
  have dec := S1aDecHyps.of mcp cs fh
    ⟨pools, tables, level, Gran stage2 width, s2gRe stage2 depth, hp, ht, he, ty, no3, hi,
      S2DecTy.ofTeH P.heap ty2 place2 heap2⟩ ⟨R.pageTables, R.footprint, R.highHeaders⟩ P B hks hcap Df
  have ptKs := hks.ptAsWG R.footprint B.ly.ksw (R.footprint.fit I.del.heap)
  have sameEnd (hq : DecArmQH cap lbl) :
      syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
        S1aStepR2 st Cs Ub Kt ia ie hPl.ipa s' ⦄ := by
    refine WP.spec_mono (WP.spec_and (WP.spec_and
      (syscall.decode_invocation.armQH_s1a (Vc := Vc) (Ub := Ub) hA hM hPl I hKZ hPI D P B Y hcap hks
        a hq hIq hSC dec len blk call don fp buf)
      (syscall.decode_invocation.armQH_hi hA hM hPl I W R.hvPt Cp.2 hPI D P B Y hcap hks dec.toArmDecHyps a hq hIq
        hSC len blk call don fp buf))
      (syscall.decode_invocation.armQH_r2 hA hM hPl I W hPI D P B Y hcap hks R sep Df dec a hq hIq hSC len blk call
        don fp buf)) fun r ⟨⟨d, high⟩, kt⟩ => ?_
    obtain ⟨_, _, _⟩ := r
    obtain ⟨Ub', hsub, hC, hK⟩ := (d.2.2.1 C).2
    exact ⟨H, OS, Vc, Ub', Pt, ⟨d.1.1, d.1.2.1, hsub, d.1.2.2.2.1 I.vcc, hC, hK, ArmQIAt.ptCap d.1 Cp.1,
      d.1.hvPt R.hvPt, Cp.2, d.1.devFr Df, high R.highHeaders, d.1.eptPlaced R.eptRoots, d.1.ptCap R.pageObjects,
      d.1.hvObjects R.highObjects⟩, kt.1, kt.2⟩
  rcases hc with hq | hc | ⟨p, sb, fi, dev, rfl⟩ | ⟨pp, ab, rfl, hl⟩ | ⟨rfl, hl⟩
  · exact sameEnd hq
  · exact sameEnd (Or.inl (hc.imp id Or.inl))
  · refine WP.spec_mono (syscall.decode_invocation.untypedExactR2 hA KT D P B Y hcap hfm I.del.vr hPN C Kc hal I.vcc
      Df R.highHeaders hks R sep a lbl len blk call don fp buf) fun r d => ?_
    obtain ⟨_, _, _⟩ := r
    obtain ⟨H', OS', Vn, Vc'', Pt', Tb', Te', Lv', hQ, -, -, hV, hC, hK, hDf, -, R', sep'⟩ := d
    exact S1aStepR2.ofR2 hQ.1 hQ.2.1 (Set.Subset.refl _) hV hC hK hDf sep' R'
  · subst lbl
    refine WP.spec_mono (WP.spec_and
      (syscall.decode_invocation.assignHi W I D P B Y C.case.po a rfl len blk call don fp buf)
      (syscall.decode_invocation.assignExactR2 R W I.del.vr D P B hcap hPN ptKs a len blk call don fp buf))
      fun r ⟨d, ⟨_, _, _, _, _, R'⟩⟩ => ?_
    obtain ⟨_, s', _⟩ := r
    have tk : TabKeep st s s' := ⟨d.2.1.ksb, fun j => by rw [d.2.1.ksb]; exact d.2.1.tab I.del.vr j⟩
    obtain ⟨Ub', hsub, hC, hK⟩ := S1aColU.of d.1.1 (S1aArmCol.ofTab tk C)
    exact S1aStepR2.ofR2 d.1.1 d.1.2 hsub (d.2.1.vcCap I.vcc) hC hK (d.2.1.devFr Df) (d.2.1.ktUt sep) R'
  · refine WP.spec_mono (syscall.decode_invocation.makePoolEndR2 D P B Y I.del.vr hSC hks R sep a hl len blk call
      don fp buf) fun r d => ?_
    obtain ⟨_, s', _⟩ := r
    rcases d with ⟨rfl, R', sep'⟩ | ⟨x, v, p, sb, fi, i, base, Pt', Pp', Tb', Te', hx, source, size, childless, post,
      others, E, R', sep'⟩
    · exact S1aStepR2.ofR2 B Y (Set.Subset.refl _) I.vcc C Kc Df sep' R'
    · have column := S1aArmCol.poolEnd P B I.del.vr C Kc hal hx source size childless post E
      obtain ⟨Ub', hsub, hC, hK⟩ := S1aColU.of E.1 column
      exact S1aStepR2.ofR2 E.1 E.2.1 hsub (E.2.2.2.1 I.vcc) hC hK (DevFrAl.poolEnd post others Df) sep' R'

end Fl4ProofsA64.P1.W7.R.ST
