/-
P1 (aarch64, A64-S1A gen 41): **the S1a step with R2 and the kernel-table column, chained** (Architect rulings D1–D3,
2026-12-03).

`syscall.decode_invocation.s1aStepR2K` is `s1aStepR2` without the case witness `HiDelTy`: its inputs are R2 and the
column `S1aHiK` at the entry (with the existing `S1aKtUt` and case facts), and its post `S1aStepR2K` is
`S1aStepR2`'s with the column at the end slots. The Assign root's descriptor facts come from the relabelled R2
(`S1aR2.relabel`, `S1aR2.assignDescK`), the deletion typing from R2 (`HiDelTyR.ofR2`), and the column from every
arm's word-keeping fact (`armQH_edge`, `assign_kt`, MakePool's pool post, `untypedExactR2K`).
`S1aStepR2K.toR2` projects to `s1aStepR2`'s post.

Named premises: [P] `P0.ArchTotal`, [P] `MaxSpi`, [P] `ArchPlat`, [P] `KTab`, [P] `A64FrameMasks`, as in
`s1aStepR2`; unlike `s1aStepR2` it takes no `HiDelTy` and no `FinKZ`.
-/
import Fl4ProofsA64.P1.S1aKtRetype

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt Pp Tb Hr Te Kt Uq : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The column's words through every `DecArmQH` arm.** -/
theorem syscall.decode_invocation.armQH_edge (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar) {s : S}
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K)
    (W : HiDelTyR st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s) (hPI : PoolIdx st OS s)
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
      EdgeKeepOn st (KtHdrW st OS Kt s) s s' ⦄ := by
  have place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s) :=
    ⟨W.pools, W.tables, W.granules, W.high, W.stage2⟩
  have ptKs := hks.ptAsWG R.footprint B.ly.ksw (R.footprint.fit I.del.heap)
  have vr := I.del.vr
  have zEdge {α β : Type _} {m : Result (α × S × β)} {X : S → Prop}
      (d : m ⦃ _ s' _ => X s' ∧ VsZ st (L.ksb s) Pt s s' ⦄) :
      m ⦃ _ s' _ => EdgeKeepOn st (KtHdrW st OS Kt s) s s' ⦄ :=
    WP.spec_mono d fun r h => by
      obtain ⟨_, _, _⟩ := r
      exact EdgeKeepOn.ofVsZ R h.2
  have kept (arm : DecArmR2Keep cap lbl) :
      syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
        EdgeKeepOn st (KtHdrW st OS Kt s) s s' ⦄ :=
    syscall.decode_invocation.keepSlots_kt R I hA D P B Y hks hcap arm a len blk call don fp buf
  have cache (arm : DecArmR2Cache cap lbl) :
      syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
        EdgeKeepOn st (KtHdrW st OS Kt s) s s' ⦄ :=
    syscall.decode_invocation.cache_kt R I hA D a arm len blk call don fp buf
  rcases hc with (hc | hc) | ⟨t, rfl, hl⟩ | rfl | ⟨nt, b, sd, rv, rfl⟩ | ⟨e, b, sd, rv, g, gr, rfl⟩ | ⟨t, rfl, hl⟩ |
    ⟨t, rfl, hl⟩ | ⟨v, rfl, hl⟩ | ⟨v, rfl, hl⟩ | ⟨v, rfl, hl⟩ | ⟨v, rfl, hl⟩ | ⟨v, rfl, hl⟩ |
    ⟨p, m, x, rfl⟩ | ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ | hc | ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ |
    ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ | ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ |
    ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ | ⟨p, m, x, v, rfl, hl⟩ | ⟨p, m, x, v, rfl, hl⟩ |
    ⟨p, l, m, x, v, rfl⟩
  · rcases hc with ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ |
      ⟨t, rfl, hl⟩ | ⟨irq, rfl, hl⟩ | ⟨irq, rfl, hl⟩ | ⟨hf, hl⟩
    · exact zEdge (syscall.decode_invocation.tcbInstall_ktZ hA I hPl W hPI D P B Y hks R sep a (Or.inl hl)
        len blk call don fp buf)
    · exact zEdge (syscall.decode_invocation.tcbInstall_ktZ hA I hPl W hPI D P B Y hks R sep a
        (Or.inr (Or.inl hl)) len blk call don fp buf)
    · exact zEdge (syscall.decode_invocation.tcbInstall_ktZ hA I hPl W hPI D P B Y hks R sep a
        (Or.inr (Or.inr (Or.inl hl))) len blk call don fp buf)
    · exact zEdge (syscall.decode_invocation.tcbInstall_ktZ hA I hPl W hPI D P B Y hks R sep a
        (Or.inr (Or.inr (Or.inr (Or.inl hl)))) len blk call don fp buf)
    · subst lbl
      exact zEdge (syscall.decode_invocation.setEpt_ktZ hA I hPl W D P B Y hks R sep a
        (fun x hx h0 => (SlotCov.offs P.heap B (hSC x hx h0)).2.1) len blk call don fp buf)
    · exact zEdge (syscall.decode_invocation.tcbInstall_ktZ hA I hPl W hPI D P B Y hks R sep a
        (Or.inr (Or.inr (Or.inr (Or.inr hl)))) len blk call don fp buf)
    · exact zEdge (syscall.decode_invocation.irqHandler_ktZ I hKZ D P B Y R sep a (Or.inl hl)
        (hIq irq rfl (Or.inl hl)) hSC len blk call don fp buf)
    · exact zEdge (syscall.decode_invocation.irqHandler_ktZ I hKZ D P B Y R sep a (Or.inr hl)
        (hIq irq rfl (Or.inr hl)) hSC len blk call don fp buf)
    · exact zEdge (syscall.decode_invocation.cnodeRvDel_ktZ I hPl W D P B Y hcap hf hks R sep a hl
        len blk call don fp buf)
  · by_cases copy : capFam cap = .cnode ∧ (lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨
      lbl = fl4_abi.label.CNodeMove ∨ lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    · exact syscall.decode_invocation.cnodeCopy_kt R I D P B Y hcap copy.1 copy.2 a len blk call don fp buf
    have arm : DecArmKK3 cap lbl := hc.imp (fun h => ⟨h, copy⟩) id
    exact syscall.decode_invocation.keeping_kt R I hA D P B Y hcap hks Hy.mcp Hy.cs arm a len blk call don fp buf
  · exact zEdge (syscall.decode_invocation.ssp_ktZ hA I hPl W hPI D P B Y hks hcap Hy.toArmDecHyps R sep a hl
      len blk call don fp buf)
  · exact syscall.decode_invocation.irqCtl_kt R I hA hM D P B Y hcap a lbl len blk call don fp buf
  · exact kept (Or.inl ⟨nt, b, sd, rv, rfl⟩)
  · exact syscall.decode_invocation.endpoint_kt R I hA D P B Y hks hcap a lbl len blk call don fp buf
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
    exact syscall.decode_invocation.frameUnmap_kt hA hPl R place I P hcap D ptKs a len blk call don fp buf
  · subst lbl
    let f : vspace.FrameCap := ⟨fp', fsz, fr, fd, fm, fe, fa, fv⟩
    exact syscall.decode_invocation.access_kt hA f R I P B Y D ptKs a len blk call don fp buf
  · subst lbl
    exact syscall.decode_invocation.frameMap_kt hA hPl R vr P B Df hcap D a len blk call don fp buf
  · subst lbl
    exact syscall.decode_invocation.pageTableMap_kt hPl R vr P B D hcap a len blk call don fp buf
  · subst lbl
    cases m
    · exact syscall.decode_invocation.unmapUnmapped_kt R I D P hcap a len blk call don fp buf
    · exact syscall.decode_invocation.unmapMapped_kt hA hPl R place I D P B hcap ptKs a len blk call don fp buf
  · exact cache (Or.inr (Or.inl ⟨p, l, m, x, v, rfl⟩))

/-- **The S1a step post with the kernel-table column**: `S1aStepR2`'s, with `S1aHiK` at the end slots. -/
def S1aStepR2K (st : machine.Store S) [L : LawfulStore st] (Cs Ub Kt : Set U64) (KLv : U64 → Nat) (ia ie : Nat)
    (n : U64) (s' : S) : Prop :=
  ∃ (H' : Heap) (OS' Vc' Ub' Pt' : Set U64), (SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ∧ Ub' ⊆ Ub ∧
    VcCap st Vc' OS' s' ∧ S1aArmCol st H' Cs OS' Vc' Ub' s' ∧ S1aCapCol st H' OS' Ub' s' ∧
    PtCap st Pt' OS' s' ∧ HvPt st Pt' OS' s' ∧ PtHG H' Pt' ∧ DevFrAl st OS' s' ∧ HiCap511 st OS' s' ∧
    EptPlaced st H' OS' Pt' s' ∧ PtObjects st H' OS' s' ∧ HvObjects st H' OS' s') ∧
    S1aKtUt st OS' Kt s' ∧ S1aR2Ex st H' OS' Pt' Kt n s' ∧ S1aHiK st OS' Kt KLv s'

/-- `S1aStepR2K` projects to `S1aStepR2`. -/
theorem S1aStepR2K.toR2 {s : S} (h : S1aStepR2K st Cs Ub Kt KLv ia ie n s) : S1aStepR2 st Cs Ub Kt ia ie n s :=
  let ⟨H', OS', Vc', Ub', Pt', step, sep, r2, _⟩ := h
  ⟨H', OS', Vc', Ub', Pt', step, sep, r2⟩

/-- The column of `S1aStepR2K`. -/
theorem S1aStepR2K.column {s : S} (h : S1aStepR2K st Cs Ub Kt KLv ia ie n s) :
    ∃ (H' : Heap) (OS' Pt' : Set U64), S1aR2Ex st H' OS' Pt' Kt n s ∧ S1aKtUt st OS' Kt s ∧
      S1aHiK st OS' Kt KLv s :=
  let ⟨H', OS', _, _, Pt', _, sep, r2, col⟩ := h
  ⟨H', OS', Pt', r2, sep, col⟩

/-- A post at an end whose footprint columns are R2's own, with the column. -/
theorem S1aStepR2K.ofR2 {H' : Heap} {OS' Vc' Ub' Pt' Pp' Tb' Hr' Te' : Set U64} {Lv' Re' bits' : U64 → Nat} {s : S}
    (B : SysL st H' Cs OS' ia ie s) (Y : SymL st H' Cs s) (sub : Ub' ⊆ Ub) (vc : VcCap st Vc' OS' s)
    (C : S1aArmCol st H' Cs OS' Vc' Ub' s) (Kc : S1aCapCol st H' OS' Ub' s) (Df : DevFrAl st OS' s)
    (sep : S1aKtUt st OS' Kt s) (R : S1aR2 st H' OS' Pt' Pp' Tb' Hr' Te' Kt Lv' Re' bits' n s)
    (col : S1aHiK st OS' Kt KLv s) :
    S1aStepR2K st Cs Ub Kt KLv ia ie n s :=
  ⟨H', OS', Vc', Ub', Pt', ⟨B, Y, sub, vc, C, Kc, R.pageTables, R.hvPt, R.footprint, Df, R.highHeaders, R.eptRoots,
    R.pageObjects, R.highObjects⟩, sep, R.ex, col⟩

/-- MakePool's pool post keeps the column. -/
theorem S1aHiKeep.ofPool {s q : S} (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    {x v p sb i base : U64} (post : PoolPost st H OS s q x v p sb i base)
    (others : ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ v →
      capA st q y = capA st s y ∨ ∃ p' b' i' d', capA st q y = .Untyped p' b' i' d') :
    S1aHiKeep st OS (OffR p.val (p.val + 2 ^ sb.val) OS) Kt s q := by
  refine ⟨EdgeKeepOn.ofKept fun b hb e => ?_, fun y hy R m a c => ?_⟩
  · have loc := h.ktHdrW hb
    rcases post.vs Vc Ub Pt vr b (Or.inl loc) with kept | ⟨lo, hi⟩ | table
    · exact kept
    · rw [post.zr b (vr.al b (Or.inl loc)) lo hi] at e
      exact absurd e (by decide)
    · exact (ptKs b loc (by rw [table]; exact asW_at (L.ksb s) i)).elim
  · have ne : y ≠ v := by
      rintro rfl
      rw [post.capV] at c
      cases c
    rcases others y hy ne with old | ⟨_, _, _, _, ut⟩
    · rw [old] at c
      exact ⟨y, hy.1, m, a, c⟩
    · rw [ut] at c
      cases c

set_option maxHeartbeats 4000000 in
/-- **The S1a step, chained**: on every arm of `DecArmS1aH`, R2, the separation and the kernel-table column `KC` at
entry give `S1aStepR2K` at the end. The Assign root's descriptor facts are derived from `KC` (`S1aR2.assignDescK` on
the relabelled R2), and the deletion typing from R2 (`HiDelTyR.ofR2`, `DelIn.forHiDelR`, `HiDelTyR.finKZ`). -/
theorem syscall.decode_invocation.s1aStepR2K (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (KT : KTab ar Kt KLv) {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (hPI : PoolIdx st OS s)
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
    (Df : DevFrAl st OS s) (KC : S1aHiK st OS Kt KLv s) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aStepR2K st Cs Ub Kt KLv ia ie hPl.ipa s' ⦄ := by
  have dsc := R.assignDescK I.del.heap KC
  replace R := R.relabel I.del.heap KC
  have W := HiDelTyR.ofR2 R
  replace R := R.activePools
  have J := I.forHiDelR hPl W
  have z := W.finKZ (hPl := hPl) I
  have Cp : PtCap st Pt OS s ∧ PtHG H Pt := ⟨R.pageTables, R.footprint⟩
  obtain ⟨pools, tables, level, _, stage2, depth, width, hp, ht, he, ty, no3, hi, ty2, place2, heap2⟩ :=
    R.core.hvs W.pools W.tables W.granules W.stage2
  have dec := S1aDecHyps.of mcp cs fh
    ⟨pools, tables, level, Gran stage2 width, s2gRe stage2 depth, hp, ht, he, ty, no3, hi,
      S2DecTy.ofTeH P.heap ty2 place2 heap2⟩ ⟨R.pageTables, R.footprint, R.highHeaders⟩ P B hks hcap Df
  have ptKs := hks.ptAsWG R.footprint B.ly.ksw (R.footprint.fit I.del.heap)
  have sameEnd (hq : DecArmQH cap lbl) :
      syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
        S1aStepR2K st Cs Ub Kt KLv ia ie hPl.ipa s' ⦄ := by
    refine WP.spec_mono (WP.spec_and (WP.spec_and
      (syscall.decode_invocation.armQH_s1a (Vc := Vc) (Ub := Ub) hA hM hPl J z hPI D P B Y hcap hks
        a hq hIq hSC dec len blk call don fp buf)
      (syscall.decode_invocation.armQH_r2R hA hM hPl I W hPI D P B Y hcap hks R sep Df dec a hq hIq hSC len blk call
        don fp buf))
      (syscall.decode_invocation.armQH_edge hA hM hPl J z W hPI D P B Y hcap hks R sep Df dec a hq hIq hSC len blk
        call don fp buf)) fun r ⟨⟨d, kt⟩, ed⟩ => ?_
    obtain ⟨_, _, _⟩ := r
    obtain ⟨_, _, _, _, _, _, _, R'⟩ := kt.2
    obtain ⟨Ub', hsub, hC, hK⟩ := (d.2.2.1 C).2
    exact ⟨H, OS, Vc, Ub', Pt, ⟨d.1.1, d.1.2.1, hsub, d.1.2.2.2.1 I.vcc, hC, hK, ArmQIAt.ptCap d.1 Cp.1,
      d.1.hvPt R.hvPt, Cp.2, d.1.devFr Df, R'.highHeaders, d.1.eptPlaced R.eptRoots, d.1.ptCap R.pageObjects,
      d.1.hvObjects R.highObjects⟩, kt.1, kt.2, KC.keep ⟨ed, d.1.hiRoots R.highHeaders⟩⟩
  rcases hc with hq | hc | ⟨p, sb, fi, dev, rfl⟩ | ⟨pp, ab, rfl, hl⟩ | ⟨rfl, hl⟩
  · exact sameEnd hq
  · exact sameEnd (Or.inl (hc.imp id Or.inl))
  · refine WP.spec_mono (syscall.decode_invocation.untypedExactR2K hA KT D P B Y hcap hfm I.del.vr hPN C Kc hal I.vcc
      Df R.highHeaders hks R sep KC a lbl len blk call don fp buf) fun r d => ?_
    obtain ⟨_, _, _⟩ := r
    obtain ⟨H', OS', Vn, Vc'', Pt', Tb', Te', Lv', hQ, -, -, hV, hC, hK, hDf, -, R', sep', col⟩ := d
    exact S1aStepR2K.ofR2 hQ.1 hQ.2.1 (Set.Subset.refl _) hV hC hK hDf sep' R' col
  · subst lbl
    refine WP.spec_mono (WP.spec_and (WP.spec_and
      (syscall.decode_invocation.assignLW D P B Y C.case.po a rfl len blk call don fp buf)
      (syscall.decode_invocation.assignExactR2D R dsc I.del.vr D P B hcap hPN ptKs a len blk call don fp buf))
      (syscall.decode_invocation.assign_kt R I.del.vr D P hcap a len blk call don fp buf))
      fun r ⟨⟨d, ⟨_, _, _, _, _, R'⟩⟩, col⟩ => ?_
    obtain ⟨_, s', _⟩ := r
    have tk : TabKeep st s s' := ⟨d.2.2.ksb, fun j => by rw [d.2.2.ksb]; exact d.2.2.tab I.del.vr j⟩
    obtain ⟨Ub', hsub, hC, hK⟩ := S1aColU.of d.1.1 (S1aArmCol.ofTab tk C)
    exact S1aStepR2K.ofR2 d.1.1 d.1.2 hsub (d.2.2.vcCap I.vcc) hC hK (d.2.2.devFr Df) (d.2.2.ktUt sep) R'
      (KC.keep col)
  · refine WP.spec_mono (syscall.decode_invocation.makePoolEndR2 D P B Y I.del.vr hSC hks R sep a hl len blk call
      don fp buf) fun r d => ?_
    obtain ⟨_, s', _⟩ := r
    rcases d with ⟨rfl, R', sep'⟩ | ⟨x, v, p, sb, fi, i, base, Pt', Pp', Tb', Te', hx, source, size, childless, post,
      others, E, R', sep'⟩
    · exact S1aStepR2K.ofR2 B Y (Set.Subset.refl _) I.vcc C Kc Df sep' R' KC
    · have column := S1aArmCol.poolEnd P B I.del.vr C Kc hal hx source size childless post E
      obtain ⟨Ub', hsub, hC, hK⟩ := S1aColU.of E.1 column
      exact S1aStepR2K.ofR2 E.1 E.2.1 hsub (E.2.2.2.1 I.vcc) hC hK (DevFrAl.poolEnd post others Df) sep' R'
        (KC.keep (S1aHiKeep.ofPool R I.del.vr ptKs post others))

end Fl4ProofsA64.P1.W7.R.ST
