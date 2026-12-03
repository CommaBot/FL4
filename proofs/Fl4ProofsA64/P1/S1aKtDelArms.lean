/-
P1 (aarch64, A64-S1A gen 41): R2, the separation and `VsZ` from the entry through the deleting arms (Gate-2 table,
D3 C).

The arms run at the guarded deletion typing extended by `VsZ` (`DelIn.withVsZ`): every step's `DelR` then carries
`VsZ (ksb s) Pt s`, and the carried predicate is `S1aDelKt ∧ VsZ`. Steps: restart (`DelR`), `cdt.delete.vsZ` /
`cdt.revoke.vsZ`, `cdt.delete_one.s1aTy`, `tcb.install_tcb_cap.delRP`, `tcb.install_buffer.s1aTy`, and an insert's
slot-only writes (`vsk_cw0`). Siblings of the `*_ktR` arms with the extra conjunct.

Named premises: none. New theorems only.
-/
import Fl4ProofsA64.P1.S1aKtArms

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {ia ie : Nat} {A : Type _}
  {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- The TCB install steps carry `VsZ` from the entry. -/
theorem S1aTcbSteps.vsZ {s s1 : S} {t slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s) (ht : t ∈ H.tcbs) (hslot : slot ∈ OS)
    (h0 : 0#u64 ∈ Cs) :
    S1aTcbSteps st ar H Cs OS Vc Ub Pt Ac (fun q => Ty q ∧ VsZ st (L.ksb s) Pt s q) ia ie s s1 t slot
      (fun q => VsZ st (L.ksb s) Pt s q) (fun _ => True) (fun _ => True) where
  keep _ _ h _ _ mem _ := h.trans mem.vsz
  install _ _ _ _ _ _ R Q Z hi hi2 hi5 hsrc hnc _ :=
    WP.spec_mono (tcb.install_tcb_cap.delRP (I.withVsZ hKZ) hKZ.withVsZ hPI R Q Z ht hi hi2 hslot hsrc hnc hi5)
      fun _ d => d.1.ty.2
  buffer _ _ _ _ _ R hal hbuf _ :=
    WP.spec_mono (tcb.install_buffer.s1aTy (I.withVsZ hKZ) h0 R ht hslot hal hbuf) fun _ d => d.2
  unread _ _ := True.intro
  roots cd vd cs vs _ _ :=
    WP.spec_mono (tcb.derive_roots.tk s1 t cd vd cs vs) fun _ _ _ _ _ => ⟨True.intro, True.intro⟩
  high _ _ _ _ _ := True.intro
  derived baddr bslot _ := WP.spec_mono (tcb.derive_for_buffer.buf s1 baddr bslot) fun _ _ _ _ _ => True.intro

/-- SetHighVSpace, SetSpace, SetIPCBuffer, Configure and SetTimeoutEndpoint keep R2, the separation and `VsZ`. -/
theorem syscall.decode_invocation.tcbInstall_ktZ (hA : P0.ArchTotal ar) {s : S} {t : U64}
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
      S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s' ∧ VsZ st (L.ksb s) Pt s s' ⦄ := by
  have J0 := I.forHiDelR hPl W
  have z0 := W.finKZ (hPl := hPl) I
  have J := J0.withVsZ z0
  have z := z0.withVsZ
  have place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s) :=
    ⟨W.pools, W.tables, W.granules, W.high, W.stage2⟩
  have ptKs := hks.ptAsWG R.footprint B.ly.ksw (R.footprint.fit I.del.heap)
  have ht := D.cap.2.1 t rfl
  exact WP.spec_mono (syscall.decode_invocation.tcbInstall_phi hA J z hPI D P B Y
    (Φ := fun q => (S1aTcbKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s q ∧ S1aKtUt st OS Kt q) ∧
      VsZ st (L.ksb s) Pt s q)
    ⟨⟨⟨R.toDelKeep, .refl s⟩, sep⟩, VsZ.refl s⟩
    (fun s1 ds1 => ((S1aTcbSteps.r2 (Re := Re) (Kt := Kt) (Ac := Ac) (ia := ia) (ie := ie) (s1 := s1) (t := t)
      (slot := slot) J (fun _ h => h.vsCap) hPl place ptKs z hPI ht P.src P.core0 R.capRefs.refs ds1.1).and
      (S1aTcbSteps.ktUt J z hPI ht P.src P.core0)).and (S1aTcbSteps.vsZ J0 z0 hPI ht P.src P.core0))
    a hl len blk call don fp buf) fun r h => by
      obtain ⟨_, _, _⟩ := r
      exact ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩

/-- SetEPTRoot keeps R2, the separation and `VsZ`. -/
theorem syscall.decode_invocation.setEpt_ktZ (hA : P0.ArchTotal ar) {s : S} {t : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hPl : ArchPlat ar) (W : HiDelTyR st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s))
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (sep : S1aKtUt st OS Kt s) (a : A)
    (hXE : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∉ EptS H.tcbs) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.TCBSetEPTRoot len slot (.Thread t) blk call don fp buf extra
      ⦃ r s' _ => S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s' ∧ VsZ st (L.ksb s) Pt s s' ⦄ := by
  have J0 := I.forHiDelR hPl W
  have z0 := W.finKZ (hPl := hPl) I
  have J := J0.withVsZ z0
  have place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s) :=
    ⟨W.pools, W.tables, W.granules, W.high, W.stage2⟩
  have ptKs := hks.ptAsWG R.footprint B.ly.ksw (R.footprint.fit I.del.heap)
  have entry : S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s ∧ VsZ st (L.ksb s) Pt s s :=
    ⟨⟨R.toDelKeep, sep⟩, VsZ.refl s⟩
  refine syscall.decode_invocation.tcbG
    (Φ := fun q => S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa q ∧ VsZ st (L.ksb s) Pt s q) entry
    a len blk call don fp buf fun _ _ eq => ?_
  subst eq
  refine WP.spec_mono (tcb.decode.setEpt_s1aPhi hA J D P B Y hXE
    (Φ := fun q => S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa q ∧ VsZ st (L.ksb s) Pt s q) entry
    (fun q r h hq hr mem same => ⟨h.1.osKeep hq hr mem same, h.2.trans mem.vsz⟩)
    (fun q a x h Rq hx => WP.spec_mono (WP.spec_and (WP.spec_and
      (cdt.delete.r2R J (fun _ h => h.vsCap) hPl place ptKs Rq hx h.1.1) (cdt.delete.ktUtR J Rq hx h.1.2))
      (cdt.delete.vsZ J z0.withVsZ Rq h.2 hx)) fun _ ⟨a, b⟩ => ⟨a, b⟩)
    (fun q src dest nc h Rq hs hd ne can source wf empty ept => by
      obtain ⟨p, l, m, v, rfl⟩ := ept
      have hm := Rq.sys.sys.stz.1.1.mdbS
      exact WP.spec_mono (WP.spec_and (WP.spec_and
        (cdt.insert_with_cap.r2C I.del.os I.del.vr Rq.jv.ksb hm hs hd ne can source
          (fun e => by cases e) wf (fun _ => rfl) (fun _ _ none => by cases none) empty h.1.1)
        (cdt.insert_with_cap.ktUt I.del.os hm hs hd ne can source (fun e => by cases e) wf
          (fun _ _ _ _ e => by cases e) h.1.2))
        (cdt.insert_with_cap.lrF I.del.os.inOS (LR.self q) hs hd ne can source (fun e => by cases e) wf
          (hm.lnk I.del.os hs).2)) fun _ ⟨a, w⟩ => ⟨a, h.2.trans (vsk_cw0 I.del.vr w.1).vsz⟩))
    fun _ h => h.2

/-- SetSchedParams keeps R2, the separation and `VsZ`. -/
theorem syscall.decode_invocation.ssp_ktZ (hA : P0.ArchTotal ar) {s : S} {t : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hPl : ArchPlat ar) (W : HiDelTyR st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    {m : U64} (Hy : ArmDecHyps st H Pt m s (.Thread t))
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (sep : S1aKtUt st OS Kt s) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetSchedParams) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s' ∧ VsZ st (L.ksb s) Pt s s' ⦄ := by
  have J0 := I.forHiDelR hPl W
  have z0 := W.finKZ (hPl := hPl) I
  have J := J0.withVsZ z0
  have z := z0.withVsZ
  have place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s) :=
    ⟨W.pools, W.tables, W.granules, W.high, W.stage2⟩
  have ptKs := hks.ptAsWG R.footprint B.ly.ksw (R.footprint.fit I.del.heap)
  have ht := D.cap.2.1 t rfl
  have hi : layout.tcb.SLOT_FAULT_HANDLER.val < 7 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  have hi2 : layout.tcb.SLOT_FAULT_HANDLER.val ≠ 2 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  have hi5 : layout.tcb.SLOT_FAULT_HANDLER.val ≠ 5 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  exact syscall.decode_invocation.ssp_phi hA J z hPI D P B Y hks hcap Hy
    (Φ := fun q => S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa q ∧ VsZ st (L.ksb s) Pt s q)
    ⟨⟨R.toDelKeep, sep⟩, VsZ.refl s⟩
    (fun q r h hq hr mem keep => ⟨h.1.osKeep hq hr mem keep, h.2.trans mem.vsz⟩)
    (fun q a nc src h Rq Qq Zq blk hfh hnc valid hsrc source => WP.spec_mono (WP.spec_and (WP.spec_and
      (tcb.install_tcb_cap.r2F J (fun _ h => h.vsCap) hPl place ptKs z hPI Rq Qq blk ht P.src hsrc hnc
        hfh (faults.valid_fault_handler.unread valid) source h.1.1)
      (tcb.install_tcb_cap.ktUt J z hPI Rq Qq ht hi (fun _ => hsrc) hnc h.1.2))
      (tcb.install_tcb_cap.delRP J z hPI Rq Qq Zq ht hi hi2 P.src (fun _ => hsrc) hnc hi5))
      fun _ ⟨a, d⟩ => ⟨a, d.1.ty.2⟩)
    a hl len blk call don fp buf

/-- CNode Delete and Revoke keep R2, the separation and `VsZ`. -/
theorem syscall.decode_invocation.cnodeRvDel_ktZ {s : S} {cap : capability.Cap}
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
      S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s' ∧ VsZ st (L.ksb s) Pt s s' ⦄ := by
  have J0 := I.forHiDelR hPl W
  have z0 := W.finKZ (hPl := hPl) I
  have J := J0.withVsZ z0
  have z := z0.withVsZ
  have place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s) :=
    ⟨W.pools, W.tables, W.granules, W.high, W.stage2⟩
  have ptKs := hks.ptAsWG R.footprint B.ly.ksw (R.footprint.fit I.del.heap)
  have entry : S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s ∧ VsZ st (L.ksb s) Pt s s :=
    ⟨⟨R.toDelKeep, sep⟩, VsZ.refl s⟩
  have vsK : ∀ c, S2Q c → S1aVsCap c := fun _ h => h.vsCap
  refine syscall.decode_invocation.cnodeG
    (P := fun q => S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa q ∧ VsZ st (L.ksb s) Pt s q) entry a len
    slot cap blk call don fp buf extra hf
    (WP.spec_mono (cnode.decode.rvDelPhi J D P B hcap
      (Φ := fun q => S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa q ∧ VsZ st (L.ksb s) Pt s q) entry
      (WP.spec_mono (WP.spec_and (tcb.restart_caller.r2Keep J D P B Y entry.1.1)
        (sched.set_thread_state.restartOs P D)) fun _ ⟨⟨Rq, h⟩, keep⟩ => ⟨Rq, ⟨h, sep.keep keep⟩, Rq.ty.2⟩)
      (fun _ _ Rq hx h => WP.spec_mono (WP.spec_and (WP.spec_and
        (cdt.delete.r2R J vsK hPl place ptKs Rq hx h.1.1) (cdt.delete.ktUtR J Rq hx h.1.2))
        (cdt.delete.vsZ J z Rq h.2 hx)) fun _ ⟨a, b⟩ => ⟨a, b⟩)
      (fun _ _ Rq hx h => WP.spec_mono (WP.spec_and (WP.spec_and
        (cdt.revoke.r2R J vsK hPl place ptKs Rq hx h.1.1) (cdt.revoke.ktUtR J Rq hx h.1.2))
        (cdt.revoke.vsZ J z Rq h.2 hx)) fun _ ⟨a, b⟩ => ⟨a, b⟩)
      hl) fun r h => by
        obtain ⟨_, _, _⟩ := r
        exact h)

/-- IRQ ClearIRQHandler and SetIRQHandler keep R2, the separation and `VsZ`. -/
theorem syscall.decode_invocation.irqHandler_ktZ {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot irq : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.IrqHandler irq) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler)
    (hi : irq.val < 5376) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.IrqHandler irq) blk call don fp buf extra ⦃ r s' _ =>
      S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s' ∧ VsZ st (L.ksb s) Pt s s' ⦄ := by
  have J := I.withVsZ hKZ
  have entry : S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s ∧ VsZ st (L.ksb s) Pt s s :=
    ⟨⟨R.toDelKeep, sep⟩, VsZ.refl s⟩
  have restart := WP.spec_and (tcb.restart_caller.r2Keep J D P B Y entry.1.1) (sched.set_thread_state.restartOs P D)
  have one (q : S) (Rq : DelR st H Cs OS Vc Ub Ac (fun q => Ty q ∧ VsZ st (L.ksb s) Pt s q) ia ie s q)
      (h : S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q ∧ VsZ st (L.ksb s) Pt s q) :
      cdt.delete_one st ar q a (irqSlotA (L.ksb s) irq) ⦃ r =>
        S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits n r.1 ∧ VsZ st (L.ksb s) Pt s r.1 ⦄ :=
    WP.spec_mono (WP.spec_and (WP.spec_and (cdt.delete_one.r2 J Rq a hi h.1.1) (cdt.delete_one.ktUt J Rq a hi h.1.2))
      (cdt.delete_one.s1aTy J Rq a hi)) fun _ ⟨a, b⟩ => ⟨a, b.2⟩
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  dsimp only
  have done : interrupt.decode_irq_handler st ar s a lbl irq extra ⦃ r =>
      S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits n r.2.1 ∧ VsZ st (L.ksb s) Pt s r.2.1 ⦄ := by
    rcases hl with hl | hl
    · exact interrupt.decode_irq_handler.clearPhi hl
        (Φ := fun q => S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q ∧ VsZ st (L.ksb s) Pt s q)
        (WP.spec_mono restart fun _ ⟨⟨Rq, h⟩, keep⟩ => ⟨Rq, ⟨h, sep.keep keep⟩, Rq.ty.2⟩) one
    · refine interrupt.decode_irq_handler.setPhi (cap := .IrqHandler irq) J P B hl hi hSC
        (Φ := fun q => S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q ∧ VsZ st (L.ksb s) Pt s q) entry
        (WP.spec_mono restart fun _ ⟨⟨Rq, h⟩, keep⟩ => ⟨Rq, ⟨⟨h, sep.keep keep⟩, Rq.ty.2⟩, keep⟩) one ?_
      intro q x m b send recv h base hm hx hd apart canon stays hw null
      exact WP.spec_mono (WP.spec_and (WP.spec_and (cdt.insert_with_cap.r2 I.del.os I.del.vr base hm hx hd apart
          canon stays (fun e => by cases e) hw (fun h => h) (fun h => h) null h.1.1)
        (cdt.insert_with_cap.ktUt I.del.os hm hx hd apart canon stays (fun e => by cases e) hw
          (fun _ _ _ _ e => by cases e) h.1.2))
        (cdt.insert_with_cap.lrF I.del.os.inOS (LR.self q) hx hd apart canon stays (fun e => by cases e) hw
          (hm.lnk I.del.os hx).2)) fun _ ⟨a, w⟩ => ⟨a, h.2.trans (vsk_cw0 I.del.vr w.1).vsz⟩
  exact WP.spec_mono done fun r h => by
    obtain ⟨_, _, _⟩ := r
    exact h

end Fl4ProofsA64.P1.W7.R.ST
