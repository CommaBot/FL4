/-
P1 (aarch64, A64-P1 completion, stage 2 (c), c7): **`reply_error`** (the error reply of an invocation) to the S1a
step post.

* **`syscall.reply_error.s1a`**: QueueInvAll's `reply_error.xs` walk over MdbXferQ's normal-transfer carry
  (`XKoQ ∧ XV` from the start: `XJX`, every `OS` word and the tables kept): the thread's registers (`XJX.regT`), the
  IPC buffer's words (`XJX.buf`, `msg.buf_set.tabK` / `.xv`; the buffer typed by `lookup_bufKC`, as S1aCBufAt), the
  message words through MdbXferL's `msg.set_mr.gx` / `faults.set_mrs_lookup_failure.gx`; closed by
  `S1aStepR2K.ofRpPost` (no slot changes, `XferSlots.refl`).

* **`msg.reply_success_empty.s1a`**: the success reply's two registers, over the same carry.

Named premises: none. Per-state facts: the replied-to thread is a TCB.
-/
import Fl4ProofsA64.P1.S1aCIrq

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

section top
variable {K : capability.Cap → Prop} {Ty : S → Prop} {Uq Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat}
  {n : U64}

set_option maxHeartbeats 16000000 in
/-- **The walk of `reply_error`**: the step post `RpPost` (no slot changes). -/
theorem syscall.reply_error.rpw {s : S} (t : U64) (e : error.SysError)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s)) (ht : t ∈ H.tcbs) :
    syscall.reply_error st s t e ⦃ s' => RpPost st H Cs OS Vc ia ie Ac s s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hH := I.del.heap
  have hO := I.del.os
  have hvr := I.del.vr
  have i0 : XKoQ st H Cs OS ia ie Ac ∅ s s ∧ XV st H OS Vc s s :=
    ⟨⟨⟨XJX.start B Y h, OSKeep.rfl' _⟩, TabKeep.refl s⟩, XV.refl s⟩
  have hR : ∀ s2 r v, (XKoQ st H Cs OS ia ie Ac ∅ s s2 ∧ XV st H OS Vc s s2) → r.val < 384 →
      obj.Tcb.set_reg st t s2 r v ⦃ s3 => XKoQ st H Cs OS ia ie Ac ∅ s s3 ∧ XV st H OS Vc s s3 ⦄ :=
    fun s2 _ _ ⟨h2, x2⟩ hr' => by
      have hvr2 : VrOK H.omega H.frame H.scs H.scBits OS Vc Uq (L.ksb s2) Pt := by rw [h2.2.1]; exact hvr
      exact WP.spec_mono (XJX.regT (Vc := Vc) hH hO hc0 h2.1.1 hvr2 ht hr')
        fun _ ⟨h3, k3, t3, a3⟩ => ⟨⟨⟨h3, OSKeep.trans' h2.1.2 k3⟩, h2.2.trans t3⟩, x2.trans (XV.keep a3 k3)⟩
  unfold syscall.reply_error
  refine WP.spec_bind (lookup_bufKC B hH (by rw [sbA_slotIdx]; exact I.ts t ht 2#u64 (by simp)) (B.ipc t ht))
    fun buf hb => ?_
  have hB : buf ≠ 0#u64 → ∀ s2 j v, (XKoQ st H Cs OS ia ie Ac ∅ s s2 ∧ XV st H OS Vc s s2) → j.val < 128 →
      msg.buf_set st s2 buf j v ⦃ s3 => XKoQ st H Cs OS ia ie Ac ∅ s s3 ∧ XV st H OS Vc s s3 ⦄ :=
    fun h0 s2 _ _ ⟨h2, x2⟩ hj => by
      have hvr2 : VrOK H.omega H.frame H.scs H.scBits OS Vc Uq (L.ksb s2) Pt := by rw [h2.2.1]; exact hvr
      have hks2 : HeapKsOff H (L.ksb s2) := by rw [h2.2.1]; exact hks
      exact WP.spec_mono (WP.spec_and (WP.spec_and (XJX.buf hH hO h2.1.1 (hb h0).1 h0 hj)
        (msg.buf_set.tabK hH hks2 h2.1.1.sys.ly.ksw hvr2 (hb h0).1 (hb h0).2.1 hj))
        (msg.buf_set.xv hH (hb h0).1 (hb h0).2.1 (hb h0).2.2 x2 hj))
        fun _ ⟨⟨⟨h3, k3⟩, t3⟩, x3⟩ => ⟨⟨⟨h3, OSKeep.trans' h2.1.2 k3⟩, h2.2.trans t3⟩, x3 k3⟩
  refine WP.spec_bind (hR s _ 0#u64 i0 (by simp [layout.reg.BADGE, layout.reg.X0])) fun s1 h1 => ?_
  refine WP.spec_bind (Pₘ := fun r : U64 × S => XKoQ st H Cs OS ia ie Ac ∅ s r.2 ∧ XV st H OS Vc s r.2) ?_ ?_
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
        exact faults.set_mrs_lookup_failure.gx
          (I := fun x => XKoQ st H Cs OS ia ie Ac ∅ s x ∧ XV st H OS Vc s x) h2 hR hB (by simp)
    · exact (WP.spec_ok _).2 h1
    · exact (WP.spec_ok _).2 h1
    · exact (WP.spec_ok _).2 h1
    · exact WP.spec_mono (msg.set_mr.gx h1 hR hB (by simp)) fun r hr => hr.1
  rintro ⟨len, s2⟩ h2
  simp only at h2
  try simp only [WP.uncurry'_pair]
  refine WP.spec_bind (Pₘ := fun r : S × U64 => XKoQ st H Cs OS ia ie Ac ∅ s r.1 ∧ XV st H OS Vc s r.1) ?_ ?_
  · simp only [fl4_abi.config.KERNEL_INVOCATION_REPORT_ERROR_IPC, ↓reduceIte]
    split
    · rename_i hne
      have h0 : buf ≠ 0#u64 := by simpa using hne
      simp only [syscall.DEBUG_MESSAGE_START]
      step as ⟨i, hi⟩
      refine WP.spec_bind (P0.msg.buf_get.p0 st s2 buf i hS) fun w _ => ?_
      try simp only [lift, bind_ok]
      refine WP.spec_bind (hB h0 s2 i (w &&& ~~~255#u64) h2 (by omega)) fun s4 h4 => ?_
      exact (WP.spec_ok _).2 h4
    · exact (WP.spec_ok _).2 h2
  rintro ⟨s3, len1⟩ h3
  simp only at h3
  try simp only [WP.uncurry'_pair]
  refine WP.spec_bind (P0.error.SysError.code.p0 e) fun i _ => ?_
  refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun mi _ => ?_
  unfold msg.set_msg_info
  refine WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 _) fun w _ => ?_
  refine WP.spec_mono (hR s3 _ w h3 (by simp [layout.reg.MSG_INFO, layout.reg.X1])) fun s' hf => ?_
  obtain ⟨⟨⟨J, k⟩, tk⟩, x⟩ := hf
  exact RpW.post ⟨J.sys, J.sym, J.blk, XC.keep k tk, x,
    (XferSlots.refl s).keep fun z hz => k.capA hz⟩

set_option maxHeartbeats 16000000 in
/-- **`reply_error` keeps the S1a step post** (module docstring). -/
theorem syscall.reply_error.s1a {s : S} (t : U64) (e : error.SysError)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s)) (ht : t ∈ H.tcbs)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    syscall.reply_error st s t e ⦃ s' => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ :=
  WP.spec_mono (syscall.reply_error.rpw t e I B Y h hc0 hks ht) fun _ P =>
    S1aStepR2K.ofRpPost I P C Df R sep KC

set_option maxHeartbeats 4000000 in
/-- **`reply_success_empty` keeps the S1a step post**: the `BADGE` and `MSG_INFO` registers (`XJX.regT` over the
same carry as `reply_error.s1a`). -/
theorem msg.reply_success_empty.s1a {s : S} (t : U64)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hc0 : 0#u64 ∈ Cs) (ht : t ∈ H.tcbs)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    msg.reply_success_empty st s t ⦃ s' => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ := by
  have hH := I.del.heap
  have hO := I.del.os
  have hvr := I.del.vr
  have i0 : XKoQ st H Cs OS ia ie Ac ∅ s s ∧ XV st H OS Vc s s :=
    ⟨⟨⟨XJX.start B Y h, OSKeep.rfl' _⟩, TabKeep.refl s⟩, XV.refl s⟩
  have hR : ∀ s2 r v, (XKoQ st H Cs OS ia ie Ac ∅ s s2 ∧ XV st H OS Vc s s2) → r.val < 384 →
      obj.Tcb.set_reg st t s2 r v ⦃ s3 => XKoQ st H Cs OS ia ie Ac ∅ s s3 ∧ XV st H OS Vc s s3 ⦄ :=
    fun s2 _ _ ⟨h2, x2⟩ hr' => by
      have hvr2 : VrOK H.omega H.frame H.scs H.scBits OS Vc Uq (L.ksb s2) Pt := by rw [h2.2.1]; exact hvr
      exact WP.spec_mono (XJX.regT (Vc := Vc) hH hO hc0 h2.1.1 hvr2 ht hr')
        fun _ ⟨h3, k3, t3, a3⟩ => ⟨⟨⟨h3, OSKeep.trans' h2.1.2 k3⟩, h2.2.trans t3⟩, x2.trans (XV.keep a3 k3)⟩
  unfold msg.reply_success_empty
  refine WP.spec_bind (hR s _ 0#u64 i0 (by simp [layout.reg.BADGE, layout.reg.X0])) fun s1 h1 => ?_
  refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun mi _ => ?_
  unfold msg.set_msg_info
  refine WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 _) fun w _ => ?_
  refine WP.spec_mono (hR s1 _ w h1 (by simp [layout.reg.MSG_INFO, layout.reg.X1])) fun s' hf => ?_
  obtain ⟨⟨⟨J, k⟩, tk⟩, x⟩ := hf
  exact S1aStepR2K.ofRpPost I (RpW.post ⟨J.sys, J.sym, J.blk, XC.keep k tk, x,
    (XferSlots.refl s).keep fun z hz => k.capA hz⟩) C Df R sep KC

end top

end Fl4ProofsA64.P1.W7.R.ST
