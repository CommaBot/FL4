/-
P1 (aarch64, A64-S1A gen 41): the S1a step with R2 without the external deletion typing (Architect ruling D1/D2,
2026-12-03).

The deletion arms read the guarded witness `HiDelTyR` (S1aHiDelR), which R2 gives at its active pool set
(`HiDelTyR.ofR2`, `S1aR2.activePools`); the post's `HiCap511` column is the R2 post's `highHeaders`. Siblings:
`tcbInstall_ktR`, `setEpt_ktR`, `ssp_ktR`, `cnodeRvDel_ktR`, `armQH_r2R` (same proofs at `HiDelTyR`);
**`syscall.decode_invocation.s1aStepR2A`**: `s1aStepR2` with no `HiDelTy`, from R2 and the Assign root's descriptor
facts `S1aAssignDesc` (S1aR2AssignD).

Named premises: [P] `P0.ArchTotal`, [P] `MaxSpi`, [P] `ArchPlat`, [P] `KTab`, [P] `A64FrameMasks`, as in
`s1aStepR2`.
-/
import Fl4ProofsA64.P1.S1aHiDelR
import Fl4ProofsA64.P1.S1aR2AssignD

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt Pp Tb Hr Te Kt Uq : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- SetHighVSpace, SetSpace, SetIPCBuffer, Configure and SetTimeoutEndpoint keep R2 and the separation (guarded witness). -/
theorem syscall.decode_invocation.tcbInstall_ktR (hA : P0.ArchTotal ar) {s : S} {t : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hPl : ArchPlat ar) (W : HiDelTyR st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s))
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (sep : S1aKtUt st OS Kt s) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetHighVSpace ∨ lbl = fl4_abi.label.TCBSetSpace ∨
      lbl = fl4_abi.label.TCBSetIPCBuffer ∨ lbl = fl4_abi.label.TCBConfigure ∨
      lbl = fl4_abi.label.TCBSetTimeoutEndpoint)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s' ⦄ := by
  have J := I.forHiDelR hPl W
  have z := W.finKZ (hPl := hPl) I
  have place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s) :=
    ⟨W.pools, W.tables, W.granules, W.high, W.stage2⟩
  have ptKs := hks.ptAsWG R.footprint B.ly.ksw (R.footprint.fit I.del.heap)
  have ht := D.cap.2.1 t rfl
  exact WP.spec_mono (syscall.decode_invocation.tcbInstall_phi hA J z hPI D P B Y
    (Φ := fun q => S1aTcbKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s q ∧ S1aKtUt st OS Kt q)
    ⟨⟨R.toDelKeep, .refl s⟩, sep⟩
    (fun s1 ds1 => (S1aTcbSteps.r2 (Re := Re) (Kt := Kt) (Ac := Ac) (ia := ia) (ie := ie) (s1 := s1) (t := t)
      (slot := slot) J (fun _ h => h.vsCap) hPl place ptKs z hPI ht P.src P.core0 R.capRefs.refs ds1.1).and
      (S1aTcbSteps.ktUt J z hPI ht P.src P.core0))
    a hl len blk call don fp buf) fun r h => by
      obtain ⟨_, _, _⟩ := r
      exact ⟨h.1.1, h.2⟩

/-- SetEPTRoot keeps R2 and the separation (guarded witness). -/
theorem syscall.decode_invocation.setEpt_ktR (hA : P0.ArchTotal ar) {s : S} {t : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hPl : ArchPlat ar) (W : HiDelTyR st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s))
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (sep : S1aKtUt st OS Kt s) (a : A)
    (hXE : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∉ EptS H.tcbs) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.TCBSetEPTRoot len slot (.Thread t) blk call don fp buf extra
      ⦃ r s' _ => S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s' ⦄ := by
  have J := I.forHiDelR hPl W
  have place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s) :=
    ⟨W.pools, W.tables, W.granules, W.high, W.stage2⟩
  have ptKs := hks.ptAsWG R.footprint B.ly.ksw (R.footprint.fit I.del.heap)
  have entry : S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s := ⟨R.toDelKeep, sep⟩
  refine syscall.decode_invocation.tcbG (Φ := S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa) entry
    a len blk call don fp buf fun _ _ eq => ?_
  subst eq
  refine WP.spec_mono (tcb.decode.setEpt_s1aPhi hA J D P B Y hXE
    (Φ := S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa) entry
    (fun q r h hq hr mem same => h.osKeep hq hr mem same)
    (fun q a x h Rq hx => WP.spec_and (cdt.delete.r2R J (fun _ h => h.vsCap) hPl place ptKs Rq hx h.1)
      (cdt.delete.ktUtR J Rq hx h.2))
    (fun q src dest nc h Rq hs hd ne can source wf empty ept => by
      obtain ⟨p, l, m, v, rfl⟩ := ept
      have hm := Rq.sys.sys.stz.1.1.mdbS
      exact WP.spec_and (cdt.insert_with_cap.r2C I.del.os I.del.vr Rq.jv.ksb hm hs hd ne can source
        (fun e => by cases e) wf (fun _ => rfl) (fun _ _ none => by cases none) empty h.1)
        (cdt.insert_with_cap.ktUt I.del.os hm hs hd ne can source (fun e => by cases e) wf
          (fun _ _ _ _ e => by cases e) h.2))) fun _ h => h.2

/-- SetSchedParams keeps R2 and the separation (guarded witness). -/
theorem syscall.decode_invocation.ssp_ktR (hA : P0.ArchTotal ar) {s : S} {t : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hPl : ArchPlat ar) (W : HiDelTyR st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    {m : U64} (Hy : ArmDecHyps st H Pt m s (.Thread t))
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (sep : S1aKtUt st OS Kt s) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetSchedParams) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s' ⦄ := by
  have J := I.forHiDelR hPl W
  have z := W.finKZ (hPl := hPl) I
  have place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s) :=
    ⟨W.pools, W.tables, W.granules, W.high, W.stage2⟩
  have ptKs := hks.ptAsWG R.footprint B.ly.ksw (R.footprint.fit I.del.heap)
  have ht := D.cap.2.1 t rfl
  exact syscall.decode_invocation.ssp_phi hA J z hPI D P B Y hks hcap Hy
    (Φ := S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa) ⟨R.toDelKeep, sep⟩
    (fun q r h hq hr mem keep => h.osKeep hq hr mem keep)
    (fun q a nc src h Rq Qq _ blk hfh hnc valid hsrc source => WP.spec_and
      (tcb.install_tcb_cap.r2F J (fun _ h => h.vsCap) hPl place ptKs z hPI Rq Qq blk ht P.src hsrc hnc
        hfh (faults.valid_fault_handler.unread valid) source h.1)
      (tcb.install_tcb_cap.ktUt J z hPI Rq Qq ht (by simp [layout.tcb.SLOT_FAULT_HANDLER]) (fun _ => hsrc) hnc h.2))
    a hl len blk call don fp buf

/-- CNode Delete and Revoke keep R2 and the separation (guarded witness). -/
theorem syscall.decode_invocation.cnodeRvDel_ktR {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hPl : ArchPlat ar)
    (W : HiDelTyR st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hf : capFam cap = .cnode)
    (hks : HeapKsOff H (L.ksb s)) (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (sep : S1aKtUt st OS Kt s) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.CNodeRevoke ∨ lbl = fl4_abi.label.CNodeDelete) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s' ⦄ := by
  have J := I.forHiDelR hPl W
  have place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s) :=
    ⟨W.pools, W.tables, W.granules, W.high, W.stage2⟩
  have ptKs := hks.ptAsWG R.footprint B.ly.ksw (R.footprint.fit I.del.heap)
  have entry : S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s := ⟨R.toDelKeep, sep⟩
  have vsK : ∀ c, S2Q c → S1aVsCap c := fun _ h => h.vsCap
  refine syscall.decode_invocation.cnodeG (P := S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa) entry a len
    slot cap blk call don fp buf extra hf
    (WP.spec_mono (cnode.decode.rvDelPhi J D P B hcap
      (Φ := S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa) entry
      (WP.spec_mono (WP.spec_and (tcb.restart_caller.r2Keep J D P B Y entry.1)
        (sched.set_thread_state.restartOs P D)) fun _ ⟨⟨Rq, h⟩, keep⟩ => ⟨Rq, h, sep.keep keep⟩)
      (fun _ _ Rq hx h => WP.spec_and (cdt.delete.r2R J vsK hPl place ptKs Rq hx h.1) (cdt.delete.ktUtR J Rq hx h.2))
      (fun _ _ Rq hx h => WP.spec_and (cdt.revoke.r2R J vsK hPl place ptKs Rq hx h.1) (cdt.revoke.ktUtR J Rq hx h.2))
      hl) fun r h => by
        obtain ⟨_, _, _⟩ := r
        exact h)

/-- The separation and R2, proved separately, of one invocation. -/
private theorem bothR {α β : Type _} {m : Result (α × S × β)} {X : S → Prop}
    (r2 : m ⦃ _ s' _ => X s' ⦄) (kt : m ⦃ _ s' _ => S1aKtUt st OS Kt s' ⦄)
    (ex : ∀ s', X s' → S1aR2Ex st H OS Pt Kt n s') :
    m ⦃ _ s' _ => S1aKtUt st OS Kt s' ∧ S1aR2Ex st H OS Pt Kt n s' ⦄ :=
  WP.spec_mono (WP.spec_and r2 kt) fun r h => by
    obtain ⟨_, _, _⟩ := r
    exact ⟨h.2, ex _ h.1⟩

private theorem deletionR {α β : Type _} {m : Result (α × S × β)}
    (d : m ⦃ _ s' _ => S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s' ⦄) :
    m ⦃ _ s' _ => S1aKtUt st OS Kt s' ∧ S1aR2Ex st H OS Pt Kt n s' ⦄ :=
  WP.spec_mono d fun r h => by
    obtain ⟨_, _, _⟩ := r
    exact h.ex

/-- **`armQH_r2` at the guarded witness.** -/
theorem syscall.decode_invocation.armQH_r2R (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar) {s : S}
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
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
      S1aKtUt st OS Kt s' ∧ S1aR2Ex st H OS Pt Kt hPl.ipa s' ⦄ := by
  have place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s) :=
    ⟨W.pools, W.tables, W.granules, W.high, W.stage2⟩
  have ptKs := hks.ptAsWG R.footprint B.ly.ksw (R.footprint.fit I.del.heap)
  have vr := I.del.vr
  have kept (arm : DecArmR2Keep cap lbl) :
      syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
        S1aKtUt st OS Kt s' ∧ S1aR2Ex st H OS Pt Kt hPl.ipa s' ⦄ :=
    bothR (syscall.decode_invocation.keepSlotsExactR2 hA R I D P B Y hks hcap arm a len blk call don fp buf)
      (syscall.decode_invocation.keepSlots_ktUt hA sep I D P B Y hks hcap arm a len blk call don fp buf)
      fun _ h => h.ex
  have cache (arm : DecArmR2Cache cap lbl) :
      syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
        S1aKtUt st OS Kt s' ∧ S1aR2Ex st H OS Pt Kt hPl.ipa s' ⦄ :=
    bothR (syscall.decode_invocation.cacheExactR2 R place I D hA a arm len blk call don fp buf)
      (syscall.decode_invocation.cache_ktUt sep I D hA a arm len slot blk call don fp buf) fun _ h => h.ex
  rcases hc with (hc | hc) | ⟨t, rfl, hl⟩ | rfl | ⟨nt, b, sd, rv, rfl⟩ | ⟨e, b, sd, rv, g, gr, rfl⟩ | ⟨t, rfl, hl⟩ |
    ⟨t, rfl, hl⟩ | ⟨v, rfl, hl⟩ | ⟨v, rfl, hl⟩ | ⟨v, rfl, hl⟩ | ⟨v, rfl, hl⟩ | ⟨v, rfl, hl⟩ |
    ⟨p, m, x, rfl⟩ | ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ | hc | ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ |
    ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ | ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ |
    ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ | ⟨p, m, x, v, rfl, hl⟩ | ⟨p, m, x, v, rfl, hl⟩ |
    ⟨p, l, m, x, v, rfl⟩
  · rcases hc with ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ |
      ⟨t, rfl, hl⟩ | ⟨irq, rfl, hl⟩ | ⟨irq, rfl, hl⟩ | ⟨hf, hl⟩
    · exact deletionR (syscall.decode_invocation.tcbInstall_ktR hA I hPl W hPI D P B Y hks R sep a (Or.inl hl)
        len blk call don fp buf)
    · exact deletionR (syscall.decode_invocation.tcbInstall_ktR hA I hPl W hPI D P B Y hks R sep a
        (Or.inr (Or.inl hl)) len blk call don fp buf)
    · exact deletionR (syscall.decode_invocation.tcbInstall_ktR hA I hPl W hPI D P B Y hks R sep a
        (Or.inr (Or.inr (Or.inl hl))) len blk call don fp buf)
    · exact deletionR (syscall.decode_invocation.tcbInstall_ktR hA I hPl W hPI D P B Y hks R sep a
        (Or.inr (Or.inr (Or.inr (Or.inl hl)))) len blk call don fp buf)
    · subst lbl
      exact deletionR (syscall.decode_invocation.setEpt_ktR hA I hPl W D P B Y hks R sep a
        (fun x hx h0 => (SlotCov.offs P.heap B (hSC x hx h0)).2.1) len blk call don fp buf)
    · exact deletionR (syscall.decode_invocation.tcbInstall_ktR hA I hPl W hPI D P B Y hks R sep a
        (Or.inr (Or.inr (Or.inr (Or.inr hl)))) len blk call don fp buf)
    · exact deletionR (syscall.decode_invocation.irqHandler_kt I D P B Y R sep a (Or.inl hl)
        (hIq irq rfl (Or.inl hl)) hSC len blk call don fp buf)
    · exact deletionR (syscall.decode_invocation.irqHandler_kt I D P B Y R sep a (Or.inr hl)
        (hIq irq rfl (Or.inr hl)) hSC len blk call don fp buf)
    · exact deletionR (syscall.decode_invocation.cnodeRvDel_ktR I hPl W D P B Y hcap hf hks R sep a hl
        len blk call don fp buf)
  · by_cases copy : capFam cap = .cnode ∧ (lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨
      lbl = fl4_abi.label.CNodeMove ∨ lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    · exact bothR (syscall.decode_invocation.cnodeExactR2 R I D P B Y hcap copy.1 copy.2 a len blk call don fp buf)
        (syscall.decode_invocation.cnode_s1aKtUt D P B sep a len blk call don fp buf copy.2 copy.1 hcap)
        fun _ h => h.ex
    have arm : DecArmKK3 cap lbl := hc.imp (fun h => ⟨h, copy⟩) id
    refine bothR (syscall.decode_invocation.keepingExactR2 hA R place I D P B Y hcap hks Hy.mcp Hy.cs arm a len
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
  · exact deletionR (syscall.decode_invocation.ssp_ktR hA I hPl W hPI D P B Y hks hcap Hy.toArmDecHyps R sep a hl
      len blk call don fp buf)
  · exact bothR (syscall.decode_invocation.irqCtlExactR2 hA hM R I D P B Y hcap a lbl len blk call don fp buf)
      (syscall.decode_invocation.irqCtl_ktUt hA hM sep I D P B Y hcap a lbl len blk call don fp buf) fun _ h => h.ex
  · exact kept (Or.inl ⟨nt, b, sd, rv, rfl⟩)
  · exact bothR (syscall.decode_invocation.endpointExactR2 hA R I D P B Y hks hcap a lbl len blk call don fp buf)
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
    exact bothR (syscall.decode_invocation.frameUnmapExactR2 hA hPl R place I P B hcap D ptKs a len blk call don fp
        buf)
      (syscall.decode_invocation.frameUnmap_ktUt hA hPl sep R place I P hcap D ptKs a len blk call don fp buf)
      fun _ h => h.ex
  · subst lbl
    let f : vspace.FrameCap := ⟨fp', fsz, fr, fd, fm, fe, fa, fv⟩
    exact bothR (syscall.decode_invocation.accessExactR2 hA f R I P B Y D ptKs a len blk call don fp buf)
      (syscall.decode_invocation.access_ktUt hA f sep R I P B Y D ptKs a len blk call don fp buf) fun _ h => h.ex
  · subst lbl
    exact bothR (syscall.decode_invocation.frameMapExactR2 hA hPl R vr P B Df hcap D ptKs a len blk call don fp buf)
      (syscall.decode_invocation.frameMap_ktUt hA hPl sep R vr P B Df hcap D a len blk call don fp buf)
      fun _ h => h.ex
  · subst lbl
    exact bothR (syscall.decode_invocation.pageTableMapExactR2 hPl R vr P B D hcap ptKs a len blk call don fp buf)
      (syscall.decode_invocation.pageTableMap_ktUt hPl sep R vr P D hcap a len blk call don fp buf)
      fun _ ⟨_, _, _, _, _, h⟩ => h.ex
  · subst lbl
    refine bothR (X := S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa) ?_
      (syscall.decode_invocation.pageTableUnmap_ktUt hA hPl sep R place I D P B hcap ptKs a len blk call don fp buf)
      fun _ h => h.ex
    cases m
    · exact syscall.decode_invocation.unmapUnmappedExactR2 R place I D P B hcap a len blk call don fp buf
    · exact syscall.decode_invocation.unmapMappedExactR2 hA hPl R place I D P B hcap ptKs a len blk call don fp buf
  · exact cache (Or.inr (Or.inl ⟨p, l, m, x, v, rfl⟩))

/-- **The S1a step with R2 from R2 alone** but the Assign root's descriptor facts (`dsc`). -/
theorem syscall.decode_invocation.s1aStepR2A (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (KT : KTab ar Kt KLv) {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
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
    (Df : DevFrAl st OS s)
    (dsc : ∀ y ∈ OS, ∀ r a, capA st s y = .HighVSpace r false a → S1aAssignDesc st Tb Kt Lv s r) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aStepR2 st Cs Ub Kt ia ie hPl.ipa s' ⦄ := by
  have W := HiDelTyR.ofR2 R
  replace R := R.activePools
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
    refine WP.spec_mono (WP.spec_and
      (syscall.decode_invocation.armQH_s1a (Vc := Vc) (Ub := Ub) hA hM hPl I hKZ hPI D P B Y hcap hks
        a hq hIq hSC dec len blk call don fp buf)
      (syscall.decode_invocation.armQH_r2R hA hM hPl I W hPI D P B Y hcap hks R sep Df dec a hq hIq hSC len blk call
        don fp buf)) fun r ⟨d, kt⟩ => ?_
    obtain ⟨_, _, _⟩ := r
    obtain ⟨_, _, _, _, _, _, _, R'⟩ := kt.2
    obtain ⟨Ub', hsub, hC, hK⟩ := (d.2.2.1 C).2
    exact ⟨H, OS, Vc, Ub', Pt, ⟨d.1.1, d.1.2.1, hsub, d.1.2.2.2.1 I.vcc, hC, hK, ArmQIAt.ptCap d.1 Cp.1,
      d.1.hvPt R.hvPt, Cp.2, d.1.devFr Df, R'.highHeaders, d.1.eptPlaced R.eptRoots, d.1.ptCap R.pageObjects,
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
      (syscall.decode_invocation.assignLW D P B Y C.case.po a rfl len blk call don fp buf)
      (syscall.decode_invocation.assignExactR2D R dsc I.del.vr D P B hcap hPN ptKs a len blk call don fp buf))
      fun r ⟨d, ⟨_, _, _, _, _, R'⟩⟩ => ?_
    obtain ⟨_, s', _⟩ := r
    have tk : TabKeep st s s' := ⟨d.2.2.ksb, fun j => by rw [d.2.2.ksb]; exact d.2.2.tab I.del.vr j⟩
    obtain ⟨Ub', hsub, hC, hK⟩ := S1aColU.of d.1.1 (S1aArmCol.ofTab tk C)
    exact S1aStepR2.ofR2 d.1.1 d.1.2 hsub (d.2.2.vcCap I.vcc) hC hK (d.2.2.devFr Df) (d.2.2.ktUt sep) R'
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
