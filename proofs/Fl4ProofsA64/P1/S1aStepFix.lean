/-
P1 (aarch64, A64-P3 Stage 3, T3 G1, P1 half): **the S1a step over the heap-keeping arms at fixed witnesses, with `FrUb`**.

`s1aStepR2All`'s post `S1aStepR2K` is existential in `H' OS' Vc' Ub' Pt'`. On `DecArmS1aEnt` (the arms that keep the
heap) the witnesses are the decode's own, so:

* **`S1aStepFix st H Cs OS Vc Ub Pt Kt KLv ia ie n s'`**: `S1aStepR2K` at `H' = H`, `OS' = OS`, `Vc' = Vc`, `Pt' = Pt`
  and `Ub' = Ub ∩ FrameWords OS s'` (the `S1aColU.of` witness; `Ub' ⊆ Ub`), **plus `FrUb st Ub' OS s'`** (F2).
  `S1aStepFix.toK` projects to `S1aStepR2K`.
* **`FrUbP.closed`**: `FrUbP Ub` is a `CapSrcClosed` instance (uses the bounded `CapSrcClosed.sub`, commit
  `03f497fe1`), so `ArmQIAt`'s cap-source clause carries `FrUb` through every arm (`ArmQIAt.frUb`); Assign keeps it
  by `AsgPost.frUb`.
* **`syscall.decode_invocation.s1aStepFix`**: `s1aStepR2All`'s statement on `DecArmS1aEnt` with the deletion facts' frame
  set `Uq := Ub` (J7's `Ub`).

Named premises: those of `s1aStepR2All` minus `KTab`, `A64FrameMasks` and `hal` (used by the Untyped arms only):
[P] `P0.ArchTotal`, `MaxSpi`, `ArchPlat`; case fact [J] `hScC`. No new premise.
-/
import Fl4ProofsA64.P1.S1aCEnt

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt Pp Tb Hr Te Kt Uq : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **`FrUbP Ub` is a `CapSrcClosed` instance** (the subframe case by the bounded `sub`). -/
theorem FrUbP.closed (Ub : Set U64) : CapSrcClosed (FrUbP Ub) where
  null := FrUbP.null Ub
  zombie := FrUbP.zombie Ub
  ut := by
    intro p b i e ptr sz r x1 x2 x3 x4 h
    cases h
  irq := by
    intro i ptr sz r x1 x2 x3 x4 h
    cases h
  der := fun ha hf h => FrUbP.al ha hf h
  sub := by
    intro p p' sz r r' dv m e a v k h hp hk ptr size rights x1 x2 x3 x4 hd bits hb b al lo hi
    cases hd
    obtain ⟨bp, hbp⟩ : ∃ bp, capability.FrameSize.bits sz = ok bp := by cases sz <;> exact ⟨_, rfl⟩
    have eq : bits = 12#u64 := (okinj hb).symm
    have hk' := hk bp hbp
    subst eq
    have h12 : (12#u64).val = 12 := rfl
    rw [h12] at hi
    exact h p sz r m e a v rfl bp hbp b al (by omega) (by omega)
  remap := by
    intro d c hm h p sz r x1 x2 x3 x4 hd bits hb
    subst hd
    rcases hm with ⟨_, _, _, _, m0, e0, a0, v0, _, _, _, _, hc, h1⟩ | ⟨_, _, _, _, _, _, _, -, h1⟩ |
      ⟨_, _, _, _, _, -, h1⟩ | ⟨_, _, _, _, _, -, h1⟩ | ⟨_, _, _, _, _, _, _, _, -, h1⟩ <;> cases h1
    exact h _ _ _ m0 e0 a0 v0 hc bits hb

/-- **`ArmQIAt` carries `FrUb`** (its cap-source clause at `FrUbP`). -/
theorem ArmQIAt.frUb {Vq : Set U64} {s0 s : S} (h : ArmQIAt st H Cs OS Vq ia ie s0 s) (h0 : FrUb st Ub OS s0) :
    FrUb st Ub OS s :=
  h.capInv (FrUbP.closed Ub) h0

/-- **ASIDPool Assign keeps `FrUb`** (its caps are kept or VSpace root caps). -/
theorem AsgPost.frUb {s s' : S} (A : AsgPost st H OS s s') (h : FrUb st Ub OS s) : FrUb st Ub OS s' := by
  intro y hy
  rcases A.cap y hy with e | ⟨-, hk⟩
  · rw [e]; exact h y hy
  · intro p sz r x1 x2 x3 x4 he
    rw [he] at hk
    rcases hk with ⟨_, _, _, h1⟩ | ⟨_, _, _, _, _, h1⟩ | ⟨_, _, _, h1⟩ <;> cases h1

/-- `FrUb` at the frame words inside a smaller set. -/
theorem FrUb.inter_fw {s : S} (h : FrUb st Ub OS s) : FrUb st (Ub ∩ FrameWords st OS s) OS s :=
  fun y hy ptr size rights x1 x2 x3 x4 hc bits hb b al lo hi =>
    ⟨h y hy ptr size rights x1 x2 x3 x4 hc bits hb b al lo hi, al,
      ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, hb, lo, hi⟩⟩

variable (st) in
/-- **The S1a step post at fixed witnesses, with `FrUb`** (module docstring). -/
def S1aStepFix (H : Heap) (Cs OS Vc Ub Pt Kt : Set U64) (KLv : U64 → Nat) (ia ie : Nat) (n : U64) (s' : S) : Prop :=
  ∃ Ub', (SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ Ub' ⊆ Ub ∧
    VcCap st Vc OS s' ∧ S1aArmCol st H Cs OS Vc Ub' s' ∧ S1aCapCol st H OS Ub' s' ∧
    PtCap st Pt OS s' ∧ HvPt st Pt OS s' ∧ PtHG H Pt ∧ DevFrAl st OS s' ∧ HiCap511 st OS s' ∧
    EptPlaced st H OS Pt s' ∧ PtObjects st H OS s' ∧ HvObjects st H OS s') ∧ FrUb st Ub' OS s' ∧
    S1aKtUt st OS Kt s' ∧ S1aR2Ex st H OS Pt Kt n s' ∧ S1aHiK st OS Kt KLv s'

/-- `S1aStepFix` projects to `S1aStepR2K` (witnesses `H`, `OS`, `Vc`, `Ub'`, `Pt`). -/
theorem S1aStepFix.toK {s : S} (h : S1aStepFix st H Cs OS Vc Ub Pt Kt KLv ia ie n s) :
    S1aStepR2K st Cs Ub Kt KLv ia ie n s :=
  let ⟨Ub', i, _, kt, r2, col⟩ := h
  ⟨H, OS, Vc, Ub', Pt, i, kt, r2, col⟩

/-- `FrUb` of `S1aStepFix`. -/
theorem S1aStepFix.frUb {s : S} (h : S1aStepFix st H Cs OS Vc Ub Pt Kt KLv ia ie n s) :
    ∃ Ub', Ub' ⊆ Ub ∧ FrUb st Ub' OS s :=
  let ⟨Ub', i, f, _⟩ := h
  ⟨Ub', i.2.2.1, f⟩

/-- **The post from its parts** (the witness `Ub ∩ FrameWords OS s'`, as `S1aColU.of`). -/
theorem S1aStepFix.mk {s : S} (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (fu : FrUb st Ub OS s) (vc : VcCap st Vc OS s) (pc : PtCap st Pt OS s)
    (hv : HvPt st Pt OS s) (hg : PtHG H Pt) (df : DevFrAl st OS s) (hi : HiCap511 st OS s)
    (ep : EptPlaced st H OS Pt s) (po : PtObjects st H OS s) (ho : HvObjects st H OS s)
    (kt : S1aKtUt st OS Kt s) (r2 : S1aR2Ex st H OS Pt Kt n s) (col : S1aHiK st OS Kt KLv s) :
    S1aStepFix st H Cs OS Vc Ub Pt Kt KLv ia ie n s :=
  ⟨Ub ∩ FrameWords st OS s, ⟨B, Y, Set.inter_subset_left, vc, C.sub Set.inter_subset_left,
    ⟨fun b hb => FrameWords.ubFr s b hb.2, B.userOffFr, B.sys.fr⟩, pc, hv, hg, df, hi, ep, po, ho⟩,
    fu.inter_fw, kt, r2, col⟩

/-- **A cap-keeping arm or step**: `S1aStepR2K.ofKeep'` at fixed witnesses, with `FrUb`. -/
theorem S1aStepFix.ofKeep {s q : S}
    (d : ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeepOrZero st s q ∧ ArmVsK st H OS Vc s q ∧ OSKeep st OS s q)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (fu : FrUb st Ub OS s)
    (vcc : VcCap st Vc OS s) (C : S1aArmCol st H Cs OS Vc Ub s)
    (Df : DevFrAl st OS s) (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s)
    (KC : S1aHiK st OS Kt KLv s) :
    S1aStepFix st H Cs OS Vc Ub Pt Kt KLv ia ie n q := by
  obtain ⟨arm, tab, mem, slots⟩ := d
  have vs : VsKeep st (L.ksb s) Pt s q := mem.2 Ub Pt vr fu
  have R' : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q :=
    R.ofImage mem.1 vs (.ofSame R.capRefs.refs fun _ hy => Or.inl (slots.capA hy))
  have col : S1aHiK st OS Kt KLv q := KC.keep ⟨EdgeKeepOn.ofVsKeep R vs, arm.hiRoots R.highHeaders⟩
  exact S1aStepFix.mk arm.1 arm.2.1 (S1aArmCol.ofTZ tab C) (arm.frUb fu) (arm.2.2.2.1 vcc) (arm.ptCap R.pageTables)
    (arm.hvPt R.hvPt) R.footprint (arm.devFr Df) R'.highHeaders (arm.eptPlaced R.eptRoots)
    (arm.ptCap R.pageObjects) (arm.hvObjects R.highObjects) (sep.keep slots) R'.ex col

/-- **The Reply arm** (two transfers): `S1aStepR2K.ofXfer2` at fixed witnesses, with `FrUb`. -/
theorem S1aStepFix.ofXfer2 {s q : S}
    (d : ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeepOrZero st s q ∧ ArmVsK st H OS Vc s q ∧ XferSlots2 st H OS Vc s q)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (fu : FrUb st Ub OS s)
    (vcc : VcCap st Vc OS s) (C : S1aArmCol st H Cs OS Vc Ub s)
    (Df : DevFrAl st OS s) (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s)
    (KC : S1aHiK st OS Kt KLv s) :
    S1aStepFix st H Cs OS Vc Ub Pt Kt KLv ia ie n q := by
  obtain ⟨arm, tab, mem, m, x1, v1, x2, v2⟩ := d
  have vs : VsKeep st (L.ksb s) Pt s q := mem.2 Ub Pt vr fu
  have Rm : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n m :=
    R.ofImage v1.1.1 (v1.1.2 Ub Pt vr fu) (x1.s1aImage R.capRefs.refs)
  have vr' : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb m) Pt := by rw [v1.1.1]; exact vr
  have R' : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q :=
    Rm.ofImage v2.1.1 (v2.1.2 Ub Pt vr' (v1.2 Ub fu)) (x2.s1aImage Rm.capRefs.refs)
  have col : S1aHiK st OS Kt KLv q := KC.keep ⟨EdgeKeepOn.ofVsKeep R vs, arm.hiRoots R.highHeaders⟩
  exact S1aStepFix.mk arm.1 arm.2.1 (S1aArmCol.ofTZ tab C) (arm.frUb fu) (arm.2.2.2.1 vcc) (arm.ptCap R.pageTables)
    (arm.hvPt R.hvPt) R.footprint (arm.devFr Df) R'.highHeaders (arm.eptPlaced R.eptRoots)
    (arm.ptCap R.pageObjects) (arm.hvObjects R.highObjects) (x2.ktUt (x1.ktUt sep)) R'.ex col

set_option maxHeartbeats 4000000 in
/-- **The S1a step at fixed witnesses over `DecArmS1aEnt`** (module docstring). -/
theorem syscall.decode_invocation.s1aStepFix (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (hPN : PoolNamed st OS s) (C : S1aArmCol st H Cs OS Vc Ub s) (a : A)
    {lbl : U64} (hc : DecArmS1aEnt cap lbl)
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
      S1aStepFix st H Cs OS Vc Ub Pt Kt KLv ia ie hPl.ipa s' ⦄ := by
  have keep : ∀ {m : Result ((core.result.Result Unit error.Exc) × S × A)},
      m ⦃ _ s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧
        OSKeep st OS s s' ⦄ → m ⦃ _ s' _ => S1aStepFix st H Cs OS Vc Ub Pt Kt KLv ia ie hPl.ipa s' ⦄ := fun t =>
    WP.spec_mono t fun r d => by
      obtain ⟨_, _, _⟩ := r
      exact S1aStepFix.ofKeep d I.del.vr I.fu I.vcc C Df R sep KC
  have hSA : ScApart H.scs H.scBits OS := I.del.sca
  have QH : DecArmQH cap lbl → syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aStepFix st H Cs OS Vc Ub Pt Kt KLv ia ie hPl.ipa s' ⦄ := fun hq => by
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
    refine WP.spec_mono (WP.spec_and (WP.spec_and
      (syscall.decode_invocation.armQH_s1a (Vc := Vc) (Ub := Ub) hA hM hPl J z hPI D P B Y hcap hks
        a hq hIq hSC dec len blk call don fp buf)
      (syscall.decode_invocation.armQH_r2R hA hM hPl I W hPI D P B Y hcap hks R sep Df dec a hq hIq hSC len blk call
        don fp buf))
      (syscall.decode_invocation.armQH_edge hA hM hPl J z W hPI D P B Y hcap hks R sep Df dec a hq hIq hSC len blk
        call don fp buf)) fun r ⟨⟨d, kt⟩, ed⟩ => ?_
    obtain ⟨_, _, _⟩ := r
    obtain ⟨_, _, _, _, _, _, _, R'⟩ := kt.2
    exact S1aStepFix.mk d.1.1 d.1.2.1 (d.2.2.1 C).1 (d.1.frUb I.fu) (d.1.2.2.2.1 I.vcc) (ArmQIAt.ptCap d.1 Cp.1)
      (d.1.hvPt R.hvPt) Cp.2 (d.1.devFr Df) R'.highHeaders (d.1.eptPlaced R.eptRoots) (d.1.ptCap R.pageObjects)
      (d.1.hvObjects R.highObjects) kt.1 kt.2 (KC.keep ⟨ed, d.1.hiRoots R.highHeaders⟩)
  rcases hc with hq | hq | ⟨pp, ab, rfl, hl⟩ | hc
  · exact QH hq
  · exact QH (Or.inl (hq.imp id Or.inl))
  · subst lbl
    have dsc := R.assignDescK I.del.heap KC
    replace R := R.relabel I.del.heap KC
    have ptKs := hks.ptAsWG R.footprint B.ly.ksw (R.footprint.fit I.del.heap)
    refine WP.spec_mono (WP.spec_and (WP.spec_and
      (syscall.decode_invocation.assignLW D P B Y C.case.po a rfl len blk call don fp buf)
      (syscall.decode_invocation.assignExactR2D R dsc I.del.vr D P B hcap hPN ptKs a len blk call don fp buf))
      (syscall.decode_invocation.assign_kt R I.del.vr D P hcap a len blk call don fp buf))
      fun r ⟨⟨d, ⟨_, _, _, _, _, R'⟩⟩, col⟩ => ?_
    obtain ⟨_, s', _⟩ := r
    have tk : TabKeep st s s' := ⟨d.2.2.ksb, fun j => by rw [d.2.2.ksb]; exact d.2.2.tab I.del.vr j⟩
    exact S1aStepFix.mk d.1.1 d.1.2 (S1aArmCol.ofTab tk C) (d.2.2.frUb I.fu) (d.2.2.vcCap I.vcc) R'.pageTables
      R'.hvPt R'.footprint (d.2.2.devFr Df) R'.highHeaders R'.eptRoots R'.pageObjects R'.highObjects
      (d.2.2.ktUt sep) R'.ex (KC.keep col)
  · rcases hc with hr | ⟨t, rfl, hl⟩ | ⟨p, b, rfl, hl⟩ | ⟨t, rfl, hl | hl | hl | hl | hl | hl⟩ | ⟨hf, hl⟩ |
      ⟨p, b, rfl, hl | hl⟩ | ⟨cpu, rfl⟩ | ⟨p, g, rfl⟩
    · refine WP.spec_mono (syscall.decode_invocation.rejected_eq hA hcap P.src B a hr len blk call don fp buf)
        fun r e => ?_
      obtain ⟨_, s', _⟩ := r
      have e' : s' = s := e
      subst e'
      exact S1aStepFix.ofKeep ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeepOrZero.refl s', ArmVsK.refl s', OSKeep.rfl' s'⟩
        I.del.vr I.fu I.vcc C Df R sep KC
    · exact keep (syscall.decode_invocation.unknownTcb_armS hA I D P B Y a hl len blk call don fp buf)
    · exact keep (syscall.decode_invocation.unknownSc_armS hA I D P B Y a hl len blk call don fp buf)
    · exact keep (syscall.decode_invocation.writeFpu_armS hA I D P B Y a hl len blk call don fp buf)
    · exact keep (syscall.decode_invocation.setTimer_armS hA I D P B Y hks hSA hcap a hl len blk call don fp buf)
    · exact keep (syscall.decode_invocation.bindN_armS hA I D P B Y hks hSA hcap a hl len blk call don fp buf)
    · exact keep (syscall.decode_invocation.resume_armS hA I D P B Y hks hSA hcap a hl len blk call don fp buf)
    · exact keep (syscall.decode_invocation.writeRegs_armS hA I D P B Y hks hSA hcap a hl len blk call don fp buf)
    · exact keep (syscall.decode_invocation.copyRegs_armS hA I D P B Y hks hcap a hl len blk call don fp buf)
    · exact keep (syscall.decode_invocation.cbs_armS I D P B Y hks hSA hcap hf a hl len blk call don fp buf)
    · exact keep (syscall.decode_invocation.scBind_armS hA I D P B Y hks hSA hcap a hl len blk call don fp buf)
    · exact keep (syscall.decode_invocation.scYieldTo_armS hA I D P B Y hks hSA hcap a hl len blk call don fp buf)
    · obtain ⟨hcpu, hsz⟩ := hScC cpu rfl
      exact keep (syscall.decode_invocation.schedControl_armS hA I D P B Y hks hcpu hsz a lbl len blk call don fp buf)
    · exact WP.spec_mono (syscall.decode_invocation.reply_armS hA I D P B Y hks a lbl len blk call don fp buf)
        fun r d => by
          obtain ⟨_, _, _⟩ := r
          exact S1aStepFix.ofXfer2 d I.del.vr I.fu I.vcc C Df R sep KC

end Fl4ProofsA64.P1.W7.R.ST
