/-
P1 (aarch64, A64-P1 Wave-15 slot 5, T5b): **the error and success replies of a `Call` with `VKeep` and `IrqN`, and `handle_invocation` of the `Call` shape**
(prefix `ccv_`).

* **`CJ`**: S1aCReplyErr's walk invariant (`XKoQ ∧ XV`, `∅` queue exclusion) with the sidecar `XSd` (`VKeep`, `IrqN` carried) of S1aEntryRpWVA; `CJ.reg` / `CJ.buf`
  (a register / an IPC-buffer word: `XJX.regT` / `.buf` with `XJX.regVK` / `msg.buf_set.vk`), `CJ.post` (to `RpPI`).
* **`syscall.reply_error.cj`** (W29: the walk to `CJ`), **`syscall.reply_error.rpwv`** (its `CJ.post`), **`msg.reply_success_empty.rpwv`**: `reply_error.rpw` / `reply_success_empty.s1a`'s walks over `CJ`, posting `RpPI`;
  **`msg.reply_success_empty.stA`**: the caller's state word is kept (`set_reg.blk`).
* **`syscall.handle_invocation.call.chainD`**: `handle_invocation st ar s a true true true false cptr` (`SysCall`) maps a chain state with `DelIn` to one:
  S1aCSendVC's walk with `reply_error` on `Err (Sys _)` and `reply_success_empty` before the restart's `running.chainD`.

Named premises: [P] `P0.ArchTotal`; [S] `SnDec`, [J] `SnFlt` (S1aCSendVC; Notification + `DecNop` + `DecArmRej` arms only). New file only.
-/
import Fl4ProofsA64.P1.S1aCSendVC
import Fl4ProofsA64.P1.S1aCReplyErr
import Fl4ProofsA64.P1.S1aEntryRpWVA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

variable (st) in
/-- **The walk invariant of a reply** (module docstring). -/
abbrev CJ (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (Ac : Set U64) (s s2 : S) : Prop :=
  (XKoQ st H Cs OS ia ie Ac ∅ s s2 ∧ XV st H OS Vc s s2) ∧ XSd st H OS Vc s s2

theorem CJ.start {s : S} (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s) :
    CJ st H Cs OS Vc ia ie Ac s s :=
  ⟨⟨⟨⟨XJX.start B Y h, OSKeep.rfl' _⟩, TabKeep.refl s⟩, XV.refl s⟩, XSd.refl s⟩

theorem CJ.reg {s s2 : S} {t r v : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (hc0 : 0#u64 ∈ Cs) (ht : t ∈ H.tcbs)
    (hr : r.val < 384) (h : CJ st H Cs OS Vc ia ie Ac s s2) :
    obj.Tcb.set_reg st t s2 r v ⦃ s3 => CJ st H Cs OS Vc ia ie Ac s s3 ⦄ := by
  obtain ⟨⟨h2, x2⟩, sd⟩ := h
  have hvr2 : VrOK H.omega H.frame H.scs H.scBits OS Vc Uq (L.ksb s2) Pt := by rw [h2.2.1]; exact I.del.vr
  exact WP.spec_mono (WP.spec_and (XJX.regT (Vc := Vc) I.del.heap I.del.os hc0 h2.1.1 hvr2 ht hr)
    (XJX.regVK I sd.1 h2.1.1 ht hr)) fun _ ⟨⟨h3, k3, t3, a3⟩, vk⟩ =>
      ⟨⟨⟨⟨h3, OSKeep.trans' h2.1.2 k3⟩, h2.2.trans t3⟩, x2.trans (XV.keep a3 k3)⟩, sd.trans (XSd.ofK I sd.1 vk k3)⟩

theorem CJ.buf {s s2 : S} {buf j v : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (hks : HeapKsOff H (L.ksb s))
    (hTp : TcbPlaced H.tcbs) (hb : buf ≠ 0#u64 → BufIn H OS buf ∧ BufK H buf ∧ BufCw st OS s buf)
    (h0 : buf ≠ 0#u64) (hj : j.val < 128) (h : CJ st H Cs OS Vc ia ie Ac s s2) :
    msg.buf_set st s2 buf j v ⦃ s3 => CJ st H Cs OS Vc ia ie Ac s s3 ⦄ := by
  obtain ⟨⟨h2, x2⟩, sd⟩ := h
  have hvr2 : VrOK H.omega H.frame H.scs H.scBits OS Vc Uq (L.ksb s2) Pt := by rw [h2.2.1]; exact I.del.vr
  have hks2 : HeapKsOff H (L.ksb s2) := by rw [h2.2.1]; exact hks
  have hOK : BufOK Uq buf := fun h0 => BufCw.bufOK I.del.heap (hb h0).1 (hb h0).2.1 (hb h0).2.2 I.fu h0
  exact WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and (XJX.buf I.del.heap I.del.os h2.1.1 (hb h0).1 h0 hj)
    (msg.buf_set.tabK I.del.heap hks2 h2.1.1.sys.ly.ksw hvr2 (hb h0).1 (hb h0).2.1 hj))
    (msg.buf_set.xv I.del.heap (hb h0).1 (hb h0).2.1 (hb h0).2.2 x2 hj)) (msg.buf_set.vk I sd.1 hTp hOK h0 hj))
    fun _ ⟨⟨⟨⟨h3, k3⟩, t3⟩, x3⟩, vk⟩ =>
      ⟨⟨⟨⟨h3, OSKeep.trans' h2.1.2 k3⟩, h2.2.trans t3⟩, x3 k3⟩, sd.trans (XSd.ofK I sd.1 vk k3)⟩

theorem CJ.post {s s' : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (hf : CJ st H Cs OS Vc ia ie Ac s s') :
    RpPI st H Cs OS Vc ia ie Ac s s' := by
  obtain ⟨⟨⟨⟨J, k⟩, tk⟩, x⟩, sd⟩ := hf
  exact ⟨RpW.post ⟨J.sys, J.sym, J.blk, XC.keep k tk, x, (XferSlots.refl s).keep fun z hz => k.capA hz⟩, sd.1, sd.2.2 I.irq⟩

set_option maxHeartbeats 16000000 in
/-- **`reply_error` keeps the walk invariant `CJ`** (S1aCReplyErr's `reply_error.rpw` over `CJ`; W29: split out of `rpwv` so
that the leaves read the frame facts of `XKoQ` / `XSd`). -/
theorem syscall.reply_error.cj {s : S} (t : U64) (e : error.SysError)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s)) (ht : t ∈ H.tcbs) :
    syscall.reply_error st s t e ⦃ s' => CJ st H Cs OS Vc ia ie Ac s s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hH := I.del.heap
  have hTp : TcbPlaced H.tcbs := h.1.choose_spec.choose_spec.tcbs
  have hR : ∀ s2 r v, CJ st H Cs OS Vc ia ie Ac s s2 → r.val < 384 →
      obj.Tcb.set_reg st t s2 r v ⦃ s3 => CJ st H Cs OS Vc ia ie Ac s s3 ⦄ := fun s2 _ _ h2 hr' => CJ.reg I hc0 ht hr' h2
  unfold syscall.reply_error
  refine WP.spec_bind (lookup_bufKC B hH (by rw [sbA_slotIdx]; exact I.ts t ht 2#u64 (by simp)) (B.ipc t ht))
    fun buf hb => ?_
  have hB : buf ≠ 0#u64 → ∀ s2 j v, CJ st H Cs OS Vc ia ie Ac s s2 → j.val < 128 →
      msg.buf_set st s2 buf j v ⦃ s3 => CJ st H Cs OS Vc ia ie Ac s s3 ⦄ :=
    fun h0 s2 _ _ h2 hj => CJ.buf I hks hTp hb h0 hj h2
  refine WP.spec_bind (hR s _ 0#u64 (CJ.start B Y h) (by simp [layout.reg.BADGE, layout.reg.X0])) fun s1 h1 => ?_
  refine WP.spec_bind (Pₘ := fun r : U64 × S => CJ st H Cs OS Vc ia ie Ac s r.2) ?_ ?_
  · unfold syscall.error_mrs
    split
    · exact WP.spec_mono (msg.set_mr.gx h1 hR hB (by simp)) fun r hr => hr.1
    · exact WP.spec_mono (msg.set_mr.gx h1 hR hB (by simp)) fun r hr => hr.1
    · exact (WP.spec_ok _).2 h1
    · refine WP.spec_bind (msg.set_mr.gx h1 hR hB (by simp)) ?_
      rintro ⟨_, s2⟩ ⟨h2, -⟩
      try simp only [WP.uncurry'_pair]
      exact WP.spec_mono (msg.set_mr.gx h2 hR hB (by simp)) fun r hr => hr.1
    · exact (WP.spec_ok _).2 h1
    · split
      all_goals
        refine WP.spec_bind (msg.set_mr.gx h1 hR hB (by simp)) ?_
        rintro ⟨_, s2⟩ ⟨h2, -⟩
        try simp only [WP.uncurry'_pair]
        unfold faults.set_mrs_lookup_failure_at
        exact faults.set_mrs_lookup_failure.gx (I := CJ st H Cs OS Vc ia ie Ac s) h2 hR hB (by simp)
    · exact (WP.spec_ok _).2 h1
    · exact (WP.spec_ok _).2 h1
    · exact (WP.spec_ok _).2 h1
    · exact WP.spec_mono (msg.set_mr.gx h1 hR hB (by simp)) fun r hr => hr.1
  rintro ⟨len, s2⟩ h2
  simp only at h2
  try simp only [WP.uncurry'_pair]
  refine WP.spec_bind (Pₘ := fun r : S × U64 => CJ st H Cs OS Vc ia ie Ac s r.1) ?_ ?_
  · simp only [fl4_abi.config.KERNEL_INVOCATION_REPORT_ERROR_IPC, ↓reduceIte]
    split
    · rename_i hne
      have h0 : buf ≠ 0#u64 := by simpa using hne
      simp only [syscall.DEBUG_MESSAGE_START]
      step as ⟨i, hi⟩
      refine WP.spec_bind (P0.msg.buf_get.p0 st s2 buf i hS) fun w _ => ?_
      try simp only [lift, bind_ok]
      refine WP.spec_bind (hB h0 s2 i (w &&& ~~~255#u64) h2 (by omega)) fun s4 h4 => ?_
      exact (WP.spec_ok _).2 (by simpa only [and_assoc] using h4)
    · exact (WP.spec_ok _).2 (by simpa only [and_assoc] using h2)
  rintro ⟨s3, len1⟩ h3
  simp only at h3
  try simp only [WP.uncurry'_pair]
  refine WP.spec_bind (P0.error.SysError.code.p0 e) fun i _ => ?_
  refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun mi _ => ?_
  unfold msg.set_msg_info
  refine WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 _) fun w _ => ?_
  exact hR s3 _ w h3 (by simp [layout.reg.MSG_INFO, layout.reg.X1])

/-- **`reply_error` to `RpPI`** (`reply_error.cj`, then `CJ.post`). -/
theorem syscall.reply_error.rpwv {s : S} (t : U64) (e : error.SysError)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s)) (ht : t ∈ H.tcbs) :
    syscall.reply_error st s t e ⦃ s' => RpPI st H Cs OS Vc ia ie Ac s s' ⦄ :=
  WP.spec_mono (syscall.reply_error.cj t e I B Y h hc0 hks ht) fun _ hf => CJ.post I hf

set_option maxHeartbeats 4000000 in
/-- **`reply_success_empty` to `RpPI`** (module docstring). -/
theorem msg.reply_success_empty.rpwv {s : S} (t : U64)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hc0 : 0#u64 ∈ Cs) (ht : t ∈ H.tcbs) :
    msg.reply_success_empty st s t ⦃ s' => RpPI st H Cs OS Vc ia ie Ac s s' ∧ L.mem s' (stA t) = L.mem s (stA t) ⦄ := by
  unfold msg.reply_success_empty
  refine WP.spec_bind (WP.spec_and (CJ.reg (r := layout.reg.BADGE) (v := 0#u64) I hc0 ht (by simp [layout.reg.BADGE, layout.reg.X0])
    (CJ.start B Y h)) (obj.Tcb.set_reg.blk s (t := t) (r := layout.reg.BADGE) (v := 0#u64) (by simp [layout.reg.BADGE, layout.reg.X0]) h ht)) ?_
  rintro s1 ⟨h1, b1, e1⟩
  refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun mi _ => ?_
  unfold msg.set_msg_info
  refine WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 _) fun w _ => ?_
  exact WP.spec_mono (WP.spec_and (CJ.reg (r := layout.reg.MSG_INFO) (v := w) I hc0 ht (by simp [layout.reg.MSG_INFO, layout.reg.X1]) h1)
    (obj.Tcb.set_reg.blk s1 (t := t) (v := w) (by simp [layout.reg.MSG_INFO, layout.reg.X1]) b1 ht)) fun s' ⟨hf, _, e2⟩ =>
      ⟨CJ.post I hf, e2.trans e1⟩

end Fl4ProofsA64.P1.W7.R.ST
