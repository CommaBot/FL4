/-
P1 (aarch64): R2 together with the kernel-table / Untyped separation through the arms that delete: CNode Delete and
Revoke, the IRQ handler, the TCB installs, SetEPTRoot and SetSchedParams (A64-S1A gen 41).

Each arm's walk is stated for any state assertion carried across its steps; here the assertion is `S1aDelKt`, R2's
deletion form with `S1aKtUt`. Named premises: none.
-/
import Fl4ProofsA64.P1.S1aKtUtDel
import Fl4ProofsA64.P1.S1aR2TcbArm

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Pt U Ac Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {ia ie : Nat} {A : Type _}
  {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop} {n : U64}

/-- The deletion form of R2 with the kernel-table / Untyped separation. -/
def S1aDelKt (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS Pt Pp Tb Hr Te Kt : Set U64)
    (Lv Re bits : U64 → Nat) (n : U64) (s : S) : Prop :=
  S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s ∧ S1aKtUt st OS Kt s

theorem S1aDelKt.osKeep {q r : S} {kb : U64} (h : S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q)
    (hq : L.ksb q = kb) (hr : L.ksb r = kb) (mem : VsKeep st kb Pt q r) (keep : OSKeep st OS q r) :
    S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits n r :=
  ⟨h.1.osKeep hq hr mem keep, h.2.keep keep⟩

theorem TcbK.notUntyped {c : capability.Cap} (h : TcbK c) : ∀ p b i d, c ≠ .Untyped p b i d := by
  intro p b i d e
  subst e
  rcases h with ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, e⟩ <;>
    cases e

/-! ## The TCB slot installs -/

theorem tcb.install_tcb_cap.ktUt {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) (hPI : PoolIdx st OS s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (Q : PoolR st OS s0 s) {a : A} {target slot index src : U64}
    {nc : capability.Cap} (ht : target ∈ H.tcbs) (hi : index.val < 7) (hsrc : src ≠ 0#u64 → src ∈ OS)
    (hnc : nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) (sep : S1aKtUt st OS Kt s) :
    tcb.install_tcb_cap st ar s a target slot index nc src ⦃ r => S1aKtUt st OS Kt r.2.1 ⦄ :=
  have hx := R.slot I ht hi
  tcb.install_tcb_cap.phi I hKZ hPI R Q ht hi hsrc hnc (Φ := S1aKtUt st OS Kt) (cdt.delete.ktUtR I R hx sep)
    fun _ h R1 hsO hxy _ _ hK hw nn => cdt.insert_with_cap.ktUt I.del.os R1.sys.sys.stz.1.1.mdbS hsO hx.1 hxy
      (I.del.dcan _ hx) rfl nn hw hK.notUntyped h

theorem tcb.install_buffer.ktUt {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (h0 : 0#u64 ∈ Cs)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) {a : A} {t slot baddr : U64}
    {buffer : capability.Cap × obj.Slot} (ht : t ∈ H.tcbs) (hslot : slot ∈ OS) (hal : baddr.val % 1024 = 0)
    (hbuf : buffer.2 ≠ 0#u64 → buffer.2 ∈ OS ∧ (∃ p sz rights m e aid va,
      buffer.1 = .Frame p sz rights false m e aid va) ∧ CapRt.EncWf buffer.1) (sep : S1aKtUt st OS Kt s) :
    tcb.install_buffer st ar s a t slot baddr buffer ⦃ r => S1aKtUt st OS Kt r.2.1 ⦄ :=
  have hx := R.slot I ht (show layout.tcb.SLOT_BUFFER.val < 7 by simp [layout.tcb.SLOT_BUFFER])
  tcb.install_buffer.phi I h0 R ht hslot hal hbuf (Φ := S1aKtUt st OS Kt) (cdt.delete.ktUtR I R hx sep)
    (fun _ _ h _ _ _ same => S1aKtUt.keep h same)
    fun _ h R2 _ hs apart _ shape nn hw => cdt.insert_with_cap.ktUt I.del.os R2.sys.sys.stz.1.1.mdbS hs hx.1 apart
      (I.del.dcan _ hx) rfl nn hw (fun _ _ _ _ bad => by
        obtain ⟨_, _, _, _, _, _, _, frame⟩ := shape
        rw [frame] at bad
        cases bad) h

/-- The install steps of the TCB walks keep the separation. -/
theorem S1aTcbSteps.ktUt {s s1 : S} {t slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s) (ht : t ∈ H.tcbs) (hslot : slot ∈ OS)
    (h0 : 0#u64 ∈ Cs) :
    S1aTcbSteps st ar H Cs OS Vc Ub Pt Ac Ty ia ie s s1 t slot (S1aKtUt st OS Kt) (fun _ => True)
      (fun _ => True) where
  keep _ _ h _ _ _ same := S1aKtUt.keep h same
  install _ _ _ _ _ h R Q _ hi _ _ hsrc hnc _ := tcb.install_tcb_cap.ktUt I hKZ hPI R Q ht hi hsrc hnc h
  buffer _ _ _ _ h R hal hbuf _ := tcb.install_buffer.ktUt I h0 R ht hslot hal hbuf h
  unread _ _ := True.intro
  roots cd vd cs vs _ _ :=
    WP.spec_mono (tcb.derive_roots.tk s1 t cd vd cs vs) fun _ _ _ _ _ => ⟨True.intro, True.intro⟩
  high _ _ _ _ _ := True.intro
  derived baddr bslot _ := WP.spec_mono (tcb.derive_for_buffer.buf s1 baddr bslot) fun _ _ _ _ _ => True.intro

/-- Two sets of install steps carry both assertions. -/
theorem S1aTcbSteps.and {s s1 : S} {t slot : U64} {Φ Ψ : S → Prop} {G G' : capability.Cap → Prop}
    {B B' : capability.Cap × obj.Slot → Prop}
    (x : S1aTcbSteps st ar H Cs OS Vc Ub Pt Ac Ty ia ie s s1 t slot Φ G B)
    (y : S1aTcbSteps st ar H Cs OS Vc Ub Pt Ac Ty ia ie s s1 t slot Ψ G' B') :
    S1aTcbSteps st ar H Cs OS Vc Ub Pt Ac Ty ia ie s s1 t slot (fun q => Φ q ∧ Ψ q) (fun c => G c ∧ G' c)
      (fun b => B b ∧ B' b) where
  keep q r h hq hr mem same := ⟨x.keep q r h.1 hq hr mem same, y.keep q r h.2 hq hr mem same⟩
  install q a index nc src h R Q Z hi hi2 hi5 hsrc hnc good :=
    WP.spec_and (x.install q a index nc src h.1 R Q Z hi hi2 hi5 hsrc hnc good.1)
      (y.install q a index nc src h.2 R Q Z hi hi2 hi5 hsrc hnc good.2)
  buffer q a baddr buffer h R hal hbuf good :=
    WP.spec_and (x.buffer q a baddr buffer h.1 R hal hbuf good.1) (y.buffer q a baddr buffer h.2 R hal hbuf good.2)
  unread nc h := ⟨x.unread nc h, y.unread nc h⟩
  roots cd vd cs vs hcs hvs :=
    WP.spec_mono (WP.spec_and (x.roots cd vd cs vs hcs hvs) (y.roots cd vd cs vs hcs hvs))
      fun _ h cc vc e => ⟨⟨(h.1 cc vc e).1, (h.2 cc vc e).1⟩, ⟨(h.1 cc vc e).2, (h.2 cc vc e).2⟩⟩
  high z hz p a cap := ⟨x.high z hz p a cap, y.high z hz p a cap⟩
  derived baddr bslot hs :=
    WP.spec_mono (WP.spec_and (x.derived baddr bslot hs) (y.derived baddr bslot hs))
      fun _ h c src e => ⟨h.1 c src e, h.2 c src e⟩

/-- The caller's restart keeps every capability slot. -/
theorem sched.set_thread_state.restartOs {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 => OSKeep st OS s s1 ⦄ := by
  have q := (Stalled.refl0 D).bxi.1.choose_spec.choose_spec
  have words := tcb.restart_caller.sts (q.nodes _ q.cur) (q.tcbs _ q.curT)
  simp only [tcb.restart_caller, cur_thread_ok, bind_ok] at words
  exact WP.spec_mono words fun _ w => stt_osk P.os q q.curT w

/-! ## The dispatcher arms -/

/-- SetHighVSpace, SetSpace, SetIPCBuffer, Configure and SetTimeoutEndpoint keep R2 and the separation. -/
theorem syscall.decode_invocation.tcbInstall_kt (hA : P0.ArchTotal ar) {s : S} {t : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hPl : ArchPlat ar) (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s) (hPI : PoolIdx st OS s)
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
  have J := I.forHiDel hPl W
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

/-- SetEPTRoot keeps R2 and the separation. -/
theorem syscall.decode_invocation.setEpt_kt (hA : P0.ArchTotal ar) {s : S} {t : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hPl : ArchPlat ar) (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s))
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (sep : S1aKtUt st OS Kt s) (a : A)
    (hXE : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∉ EptS H.tcbs) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.TCBSetEPTRoot len slot (.Thread t) blk call don fp buf extra
      ⦃ r s' _ => S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s' ⦄ := by
  have J := I.forHiDel hPl W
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

/-- SetSchedParams keeps R2 and the separation. -/
theorem syscall.decode_invocation.ssp_kt (hA : P0.ArchTotal ar) {s : S} {t : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hPl : ArchPlat ar) (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    {m : U64} (Hy : ArmDecHyps st H Pt m s (.Thread t))
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (sep : S1aKtUt st OS Kt s) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetSchedParams) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s' ⦄ := by
  have J := I.forHiDel hPl W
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

/-- CNode Delete and Revoke keep R2 and the separation. -/
theorem syscall.decode_invocation.cnodeRvDel_kt {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hPl : ArchPlat ar)
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hf : capFam cap = .cnode)
    (hks : HeapKsOff H (L.ksb s)) (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (sep : S1aKtUt st OS Kt s) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.CNodeRevoke ∨ lbl = fl4_abi.label.CNodeDelete) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s' ⦄ := by
  have J := I.forHiDel hPl W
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

/-- IRQ ClearIRQHandler and SetIRQHandler keep R2 and the separation. -/
theorem syscall.decode_invocation.irqHandler_kt {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot irq : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.IrqHandler irq) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler)
    (hi : irq.val < 5376) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.IrqHandler irq) blk call don fp buf extra ⦃ r s' _ =>
      S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s' ⦄ := by
  have entry : S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s := ⟨R.toDelKeep, sep⟩
  have restart := WP.spec_and (tcb.restart_caller.r2Keep I D P B Y entry.1) (sched.set_thread_state.restartOs P D)
  have one (q : S) (Rq : DelR st H Cs OS Vc Ub Ac Ty ia ie s q)
      (h : S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q) :
      cdt.delete_one st ar q a (irqSlotA (L.ksb s) irq) ⦃ r => S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits n r.1 ⦄ :=
    WP.spec_and (cdt.delete_one.r2 I Rq a hi h.1) (cdt.delete_one.ktUt I Rq a hi h.2)
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  dsimp only
  have done : interrupt.decode_irq_handler st ar s a lbl irq extra ⦃ r =>
      S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits n r.2.1 ⦄ := by
    rcases hl with hl | hl
    · exact interrupt.decode_irq_handler.clearPhi hl (Φ := S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits n)
        (WP.spec_mono restart fun _ ⟨⟨Rq, h⟩, keep⟩ => ⟨Rq, h, sep.keep keep⟩) one
    · refine interrupt.decode_irq_handler.setPhi (cap := .IrqHandler irq) I P B hl hi hSC
        (Φ := S1aDelKt st H OS Pt Pp Tb Hr Te Kt Lv Re bits n) entry
        (WP.spec_mono restart fun _ ⟨⟨Rq, h⟩, keep⟩ => ⟨Rq, ⟨h, sep.keep keep⟩, keep⟩) one ?_
      intro q x m b send recv h base hm hx hd apart canon stays hw null
      exact WP.spec_and (cdt.insert_with_cap.r2 I.del.os I.del.vr base hm hx hd apart canon stays
          (fun e => by cases e) hw (fun h => h) (fun h => h) null h.1)
        (cdt.insert_with_cap.ktUt I.del.os hm hx hd apart canon stays (fun e => by cases e) hw
          (fun _ _ _ _ e => by cases e) h.2)
  exact WP.spec_mono done fun r h => by
    obtain ⟨_, _, _⟩ := r
    exact h

end Fl4ProofsA64.P1.W7.R.ST
