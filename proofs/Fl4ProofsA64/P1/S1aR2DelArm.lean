/-
P1 (aarch64): R2 across the arms that delete a capability: CNode Delete and Revoke, the IRQ handler's Clear and
Set, and TCB SetSchedParams (A64-S1A gen 41).

Each arm keeps `S1aDelKeep` (R2, with the live HighVSpace roots inside the entry's `Hr`) on every return. The
witnesses are those of the arm's deletion typing `HiDelTy`, which supplies the start's placement.
Case fact: `HiDelTy`. Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Delete
import Fl4ProofsA64.P1.S1aHiDelDec

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Pt U Ac Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {ia ie : Nat} {A : Type _}
  {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop} {n : U64}

theorem S2Q.vsCap {c : capability.Cap} (h : S2Q c) : S1aVsCap c := by
  cases c <;> first | trivial | simp [S2Q, PtQ, VsQ, VsCap] at h

theorem S1aR2.toDelKeep {s : S} (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) :
    S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s :=
  ⟨h.toDelM, h.highRoots.symm.subset⟩

/-- A post keeping the VSpace words and every capability R2 reads keeps `S1aDelKeep`. -/
theorem S1aDelKeep.same {s r : S} (h : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (base : L.ksb r = L.ksb s) (mem : VsKeep st (L.ksb s) Pt s r) (caps : ∀ y ∈ OS, S1aCapSame st s r y) :
    S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n r := by
  refine ⟨S1aDelM.keep h.1 base mem caps, ?_⟩
  rintro p ⟨y, hy, m, a, eq⟩
  rcases caps y hy with same | ⟨-, unread⟩
  · exact h.2 ⟨y, hy, m, a, same.symm.trans eq⟩
  · rw [eq] at unread
    exact absurd trivial unread

/-- The slot-keeping form: a step from a state of the arm, with the entry's base. -/
theorem S1aDelKeep.osKeep {q r : S} {kb : U64} (h : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q)
    (hq : L.ksb q = kb) (hr : L.ksb r = kb) (mem : VsKeep st kb Pt q r) (keep : OSKeep st OS q r) :
    S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n r :=
  h.same (hr.trans hq.symm) (hq.symm ▸ mem) fun _ hy => Or.inl (keep.capA hy)

/-- **One exposed deletion of a slot off the IRQ node, at the arm's `DelR`.** -/
theorem cdt.delete.r2R {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (vsK : ∀ c, K c → S1aVsCap c)
    (hPl : ArchPlat ar) (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s0))
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s0) b) {a : A} {x : U64}
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (hx : x ∈ OSN OS (L.ksb s0))
    (K2 : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) :
    cdt.delete st ar s a x true ⦃ r => S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa r.2.1 ⦄ := by
  have hD := DomQ.of_sysL (K := K) I.del.heap R.jv R.sys R.vc I.ts I.s2
  rw [R.jv.ksb] at hD
  exact cdt.delete.r2G I.del I.fin I.tyk I.kl vsK hPl place ptKs R.jv hx.1 hx.2 hD (fun c hc => hD x hx c hc)
    rfl rfl R.irq R.ty R.sys R.sym K2

/-- **Revoke at the arm's `DelR`.** -/
theorem cdt.revoke.r2R {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (vsK : ∀ c, K c → S1aVsCap c)
    (hPl : ArchPlat ar) (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s0))
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s0) b) {a : A} {x : U64}
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (hx : x ∈ OS)
    (K2 : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) :
    cdt.revoke st ar s a x ⦃ r => S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa r.2.1 ⦄ := by
  have hD := DomQ.of_sysL (K := K) I.del.heap R.jv R.sys R.vc I.ts I.s2
  rw [R.jv.ksb] at hD
  exact cdt.revoke.r2 I.del I.fin I.tyk I.kl vsK hPl place ptKs (fun y hy hib => ⟨hy, hib⟩)
    ⟨R.jv, R.ty, R.sys, R.sym, hD, rfl, rfl, R.irq⟩ K2 hx

/-- The caller's restart from the entry keeps the typing context and R2. -/
theorem tcb.restart_caller.r2Keep {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (K2 : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      DelR st H Cs OS Vc Ub Ac Ty ia ie s s1 ∧ S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s1 ⦄ := by
  have restart := WP.spec_and
    (tcb.restart_caller.delR I D P B Y (Stalled.refl0 D) (DF.refl s) (DS.refl s) (VsKeep.refl s))
    (tcb.restart_caller.armVsK I D P B (Stalled.refl0 D) (DF.refl s) (DS.refl s))
  have eq : tcb.restart_caller st s = sched.set_thread_state st s (L.curW s) sched.TS_RESTART := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok]
  rw [eq] at restart
  refine WP.spec_mono restart fun s1 ⟨⟨_, R⟩, keep, os⟩ => ⟨R, ?_⟩
  exact K2.osKeep rfl keep.1 (keep.2 Ub Pt I.del.vr I.fu) os

/-! ## CNode Delete and Revoke -/

set_option maxHeartbeats 2000000 in
/-- **CNode Delete and Revoke keep any state assertion** carried across the caller's restart and the walk. -/
theorem cnode.decode.rvDelPhi {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hcap : obj.Slot.cap st slot s = ok cap) {a : A} {Φ : S → Prop} (entry : Φ s)
    (restart : sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      DelR st H Cs OS Vc Ub Ac Ty ia ie s s1 ∧ Φ s1 ⦄)
    (delete : ∀ q x, DelR st H Cs OS Vc Ub Ac Ty ia ie s q → x ∈ OSN OS (L.ksb s) → Φ q →
      cdt.delete st ar q a x true ⦃ r => Φ r.2.1 ⦄)
    (revoke : ∀ q x, DelR st H Cs OS Vc Ub Ac Ty ia ie s q → x ∈ OS → Φ q →
      cdt.revoke st ar q a x ⦃ r => Φ r.2.1 ⦄)
    {lbl len buf : U64} (hl : lbl = fl4_abi.label.CNodeRevoke ∨ lbl = fl4_abi.label.CNodeDelete) :
    cnode.decode st ar s a lbl len cap buf extra ⦃ r => Φ r.2.1 ⦄ := by
  have root := RootOK.of_slot P.ty P.src hcap
  have held : Held st OS s cap := ⟨slot, P.src, okinj ((capA_eq s slot).symm.trans hcap)⟩
  have hnc : ¬ (lbl ≥ fl4_abi.label.CNodeCopy) := hl.elim (fun h => h ▸ lbl_rv_c) (fun h => h ▸ lbl_c1)
  unfold cnode.decode
  simp only [error.illegal, error.truncated, bind_ok]
  iterate 3
    split
    · exact (WP.spec_ok _).2 entry
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ L.total) fun idx _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ L.total) fun depth _ => ?_
  refine WP.spec_bind (lookup_tgt_irq P.heap P.ty B.cn cap root held idx depth) fun result found => ?_
  rcases result with v | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok]
    exact (WP.spec_ok _).2 entry
  obtain ⟨hv, cov, -, -⟩ := found v rfl
  have off := (SlotCov.offs P.heap B cov).1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rcases hl with rfl | rfl <;>
    repeat (first
      | exact WP.spec_bind restart fun _ d => revoke _ _ d.1 hv d.2
      | exact WP.spec_bind restart fun _ d => delete _ _ d.1 ⟨hv, off⟩ d.2
      | (refine spec_ite (fun hc => ?_) fun hc => ?_ <;>
          try (exfalso; revert hc; decide)))
  all_goals contradiction

set_option maxHeartbeats 2000000 in
/-- **CNode Delete and Revoke keep R2**, including error and preemption exits. -/
theorem cnode.decode.rvDelR2 {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (vsK : ∀ c, K c → S1aVsCap c) (hPl : ArchPlat ar)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s)) (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap)
    (K2 : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeRevoke ∨ lbl = fl4_abi.label.CNodeDelete) :
    cnode.decode st ar s a lbl len cap buf extra ⦃ r =>
      S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa r.2.1 ⦄ := by
  exact cnode.decode.rvDelPhi I D P B hcap (Φ := S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa) K2
    (tcb.restart_caller.r2Keep I D P B Y K2)
    (fun _ _ R hx h => cdt.delete.r2R I vsK hPl place ptKs R hx h)
    (fun _ _ R hx h => cdt.revoke.r2R I vsK hPl place ptKs R hx h) hl

/-- The syscall dispatch to CNode Delete and Revoke keeps R2. -/
theorem syscall.decode_invocation.cnodeRvDel_r2 {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hPl : ArchPlat ar)
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hf : capFam cap = .cnode)
    (hks : HeapKsOff H (L.ksb s)) (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.CNodeRevoke ∨ lbl = fl4_abi.label.CNodeDelete) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s' ⦄ :=
  have J := I.forHiDel hPl W
  syscall.decode_invocation.cnodeG (P := S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa) R.toDelKeep a len
    slot cap blk call don fp buf extra hf
    (WP.spec_mono (cnode.decode.rvDelR2 J (fun _ h => h.vsCap) hPl
      ⟨W.pools, W.tables, W.granules, W.high, W.stage2⟩
      (hks.ptAsWG R.footprint B.ly.ksw (R.footprint.fit I.del.heap)) D P B Y hcap R.toDelKeep a hl) fun r h => by
      obtain ⟨_, _, _⟩ := r
      exact h)

/-! ## The IRQ handler -/

set_option maxHeartbeats 2000000 in
/-- A single IRQ-node deletion keeps R2. -/
theorem cdt.delete_one.r2 {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (a : A) {i : U64} (hi : i.val < 5376)
    (K2 : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) :
    cdt.delete_one st ar s a (irqSlotA (L.ksb s0) i) ⦃ r =>
      S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n r.1 ⦄ := by
  let x := irqSlotA (L.ksb s0) i
  have hx : x ∈ OS := I.del.irq.1 i hi
  unfold cdt.delete_one
  rw [← show x = irqSlotA (L.ksb s0) i from rfl, capA_eq, bind_ok]
  have hc := R.irq i hi (capA st s x) (capA_eq s x)
  have unread : ¬ S1aR2Reads (capA st s x) := by
    rcases hc with ⟨n, b0, b1, b2, h⟩ | h <;> rw [h] <;> exact fun h => h
  refine WP.spec_bind (P0.capability.Cap.is_null.p0 _) fun _ _ => ?_
  split
  · exact (WP.spec_ok _).2 K2
  refine WP.spec_bind (P0.cdt.is_final_capability_with_cap.p0 st s x _ L.total) fun fin _ => ?_
  have hn : ∀ j, capA st s x ≠ .IrqHandler j := by
    rcases hc with ⟨n, b0, b1, b2, h⟩ | h <;> rw [h] <;> intro j e <;> cases e
  rw [← fc_eq_fco ar s a fin hn]
  refine WP.spec_bind (WP.spec_and
    (finVK I.del.arch I.del.os I.del.sca I.del.vc I.del.vr R.jv I.del.irq R.irq hx (capA_eq s x)
      (Or.inl (Or.inl (Or.inl (zl_irqNt hc)))) a fin)
    (finL I.del.arch I.del.os I.del.sca I.del.vc R.jv hx (capA_eq s x) (zl_irqNt hc) a fin)) ?_
  rintro ⟨⟨rem, cl⟩, s2, a2⟩ ⟨mem, both, j2, os⟩
  simp only [Prod.mk.injEq] at both
  obtain ⟨rfl, rfl⟩ := both
  have base : L.ksb s2 = L.ksb s := j2.ksb.trans R.jv.ksb.symm
  have K3 : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s2 :=
    K2.osKeep R.jv.ksb j2.ksb mem os
  refine WP.spec_mono (WP.spec_and (cdt.empty_slot.vk I.del.arch I.del.os I.del.vr j2 hx (Or.inl rfl) j2.ksb)
    (cdt.empty_slot.zs I.del.arch I.del.os I.del.vc j2 hx (Or.inl rfl) I.del.irqSt))
    fun r ⟨mem3, j3, ck, null, _, _⟩ => ?_
  refine K3.same (j3.ksb.trans j2.ksb.symm) (j2.ksb.symm ▸ mem3) fun y hy => ?_
  by_cases same : y = x
  · rw [same]
    have emptied : capA st r.1 x = .Null := capA_okZ null
    refine Or.inr ⟨?_, by rw [emptied]; exact fun h => h⟩
    rw [os.capA hx]
    exact unread
  · exact Or.inl (capA_okZ ((ck.cap hy same).trans (capA_eq s2 y)))

/-- The insert of an unread capability into an empty slot keeps R2. -/
theorem cdt.insert_with_cap.r2 {s : S} {kb : U64} (hO : OSOK H.tcbs H.omega H.frame OS)
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub kb Pt) (base : L.ksb s = kb) (hm : MdbS st OS s)
    {src dest : U64} {nc sc : capability.Cap} (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest)
    (hdc : obj.sext48 dest = ok dest) (hsc : capA st s src = sc) (hsc0 : sc ≠ .Null) (hw : CapRt.EncWf nc)
    (newUnread : ¬ S1aR2Reads nc) (srcUnread : ¬ S1aR2Reads sc) (empty : capA st s dest = .Null)
    (K2 : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) :
    cdt.insert_with_cap st s nc sc src dest ⦃ s' => S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s' ⦄ := by
  refine WP.spec_mono (cdt.insert_with_cap.lrF hO.inOS (LR.self s) hsrc hd hsd hdc hsc hsc0 hw (hm.lnk hO hsrc).2)
    fun s' ⟨writes, _, new, _, _, other, source⟩ => ?_
  refine K2.same writes.1 (base.symm ▸ vsk_cw0 hR writes) fun y hy => ?_
  by_cases atDest : y = dest
  · exact Or.inr ⟨by rw [atDest, empty]; exact fun h => h, by rw [atDest, new]; exact newUnread⟩
  by_cases atSrc : y = src
  · rcases source with same | ⟨p, b, i, d, untyped⟩
    · exact Or.inl (atSrc ▸ same)
    · exact Or.inr ⟨by rw [atSrc, hsc]; exact srcUnread, by rw [atSrc, untyped]; exact fun h => h⟩
  exact Or.inl (other y hy atSrc atDest)

set_option maxHeartbeats 2000000 in
/-- Clearing an IRQ handler keeps any state assertion carried across the restart and the IRQ node's deletion. -/
theorem interrupt.decode_irq_handler.clearPhi {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {a : A}
    {lbl irq : U64} (hl : lbl = fl4_abi.label.IRQClearIRQHandler) {Φ : S → Prop}
    (restart : sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      DelR st H Cs OS Vc Ub Ac Ty ia ie s s1 ∧ Φ s1 ⦄)
    (one : ∀ q, DelR st H Cs OS Vc Ub Ac Ty ia ie s q → Φ q →
      cdt.delete_one st ar q a (irqSlotA (L.ksb s) irq) ⦃ r => Φ r.1 ⦄) :
    interrupt.decode_irq_handler st ar s a lbl irq extra ⦃ r => Φ r.2.1 ⦄ := by
  subst lbl
  unfold interrupt.decode_irq_handler
  rw [cur_thread_ok, bind_ok, if_neg (by simp [fl4_abi.label.IRQClearIRQHandler, fl4_abi.label.IRQAckIRQ]),
    if_neg (by simp [fl4_abi.label.IRQClearIRQHandler, fl4_abi.label.IRQSetIRQHandler]), if_pos rfl]
  refine WP.spec_bind restart fun s1 post => ?_
  refine WP.spec_bind (interrupt.irq_slot.val s1 irq) fun _ eq => ?_
  rw [eq, post.1.jv.ksb]
  refine WP.spec_bind (one _ post.1 post.2) ?_
  rintro ⟨s2, _⟩ h
  exact (WP.spec_ok _).2 h

set_option maxHeartbeats 2000000 in
/-- Clearing an IRQ handler keeps R2. -/
theorem interrupt.decode_irq_handler.clear_r2 {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (K2 : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (a : A) {lbl irq : U64}
    (hl : lbl = fl4_abi.label.IRQClearIRQHandler) (hi : irq.val < 5376) :
    interrupt.decode_irq_handler st ar s a lbl irq extra ⦃ r =>
      S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n r.2.1 ⦄ := by
  exact interrupt.decode_irq_handler.clearPhi hl (Φ := S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n)
    (tcb.restart_caller.r2Keep I D P B Y K2) (fun _ R h => cdt.delete_one.r2 I R a hi h)

set_option hygiene false in
/-- An IRQ decode exit that leaves the initial state intact. -/
local macro "irqR2Leaf" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 entry
  | (simp only [error.invalid_cap, error.truncated, error.illegal, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
     exact (WP.spec_ok _).2 entry))

set_option maxHeartbeats 3000000 in
/-- Setting an IRQ handler keeps any state assertion carried across the restart, the IRQ node's deletion and the
notification insert. -/
theorem interrupt.decode_irq_handler.setPhi {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {cap : capability.Cap} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    {a : A} {lbl irq : U64} (hl : lbl = fl4_abi.label.IRQSetIRQHandler) (hi : irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) {Φ : S → Prop} (entry : Φ s)
    (restart : sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      DelR st H Cs OS Vc Ub Ac Ty ia ie s s1 ∧ Φ s1 ∧ OSKeep st OS s s1 ⦄)
    (one : ∀ q, DelR st H Cs OS Vc Ub Ac Ty ia ie s q → Φ q →
      cdt.delete_one st ar q a (irqSlotA (L.ksb s) irq) ⦃ r => Φ r.1 ⦄)
    (insert : ∀ q x m b send recv, Φ q → L.ksb q = L.ksb s → MdbS st OS q → x ∈ OS → irqSlotA (L.ksb s) irq ∈ OS →
      x ≠ irqSlotA (L.ksb s) irq → obj.sext48 (irqSlotA (L.ksb s) irq) = ok (irqSlotA (L.ksb s) irq) →
      capA st q x = .Notification m b send recv → CapRt.EncWf (.Notification m b send recv) →
      capA st q (irqSlotA (L.ksb s) irq) = .Null →
      cdt.insert_with_cap st q (.Notification m b send recv) (.Notification m b send recv) x (irqSlotA (L.ksb s) irq)
        ⦃ q' => Φ q' ⦄) :
    interrupt.decode_irq_handler st ar s a lbl irq extra ⦃ r => Φ r.2.1 ⦄ := by
  subst lbl
  unfold interrupt.decode_irq_handler
  rw [cur_thread_ok, bind_ok, if_neg (by simp [fl4_abi.label.IRQSetIRQHandler, fl4_abi.label.IRQAckIRQ]), if_pos rfl]
  have valid : (0#usize).val < extra.val.length := by simp [extra.property]
  refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra 0#usize valid) fun x e => ?_
  have hmem : x ∈ extra.val := e ▸ List.getElem_mem valid
  simp only [obj.Slot.is_null, bind_ok]
  split
  · irqR2Leaf
  rename_i hn
  have hx0 : x ≠ 0#u64 := by simpa using hn
  have hx := P.ext x hmem hx0
  have off := (SlotCov.offs P.heap B (hSC x hmem hx0)).1
  rw [capA_eq, bind_ok]
  have hw : CapRt.EncWf (capA st s x) := CapRt.decodeF_encWf _ _
  generalize hc : capA st s x = c at hw
  cases c <;> try irqR2Leaf
  rename_i m b send recv
  dsimp only
  split
  swap
  · irqR2Leaf
  refine WP.spec_bind restart fun s1 ⟨post, kept1, keep⟩ => ?_
  refine WP.spec_bind (interrupt.irq_slot.val s1 irq) fun _ eq => ?_
  rw [eq, post.jv.ksb]
  refine WP.spec_bind (WP.spec_and (cdt.delete_one.irqLK I post a hi) (one _ post kept1)) ?_
  rintro ⟨s2, _⟩ ⟨⟨B2, j2, _, null, kept⟩, K3⟩
  have stays : capA st s2 x = .Notification m b send recv := (kept x hx off).trans ((keep.capA hx).trans hc)
  have hd := I.del.irq.1 irq hi
  have apart : x ≠ irqSlotA (L.ksb s) irq := fun he => off ⟨irq, hi, he⟩
  unfold cdt.insert
  simp only [uncurry_apply_pair]
  rw [capA_eq, bind_ok, stays]
  refine WP.spec_bind (insert s2 x m b send recv K3 j2.ksb B2.1.sys.stz.1.1.mdbS hx hd apart
    (P.os.canon P.win hd) stays hw null) fun _ K4 => ?_
  exact (WP.spec_ok _).2 K4

set_option maxHeartbeats 3000000 in
/-- Setting an IRQ handler keeps R2 through the clear and the notification insert. -/
theorem interrupt.decode_irq_handler.set_r2 {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (K2 : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (a : A) {lbl irq : U64}
    (hl : lbl = fl4_abi.label.IRQSetIRQHandler) (hi : irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) :
    interrupt.decode_irq_handler st ar s a lbl irq extra ⦃ r =>
      S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n r.2.1 ⦄ := by
  have q := (Stalled.refl0 D).bxi.1.choose_spec.choose_spec
  refine interrupt.decode_irq_handler.setPhi (Ac := Ac) (cap := cap) I P B hl hi hSC
    (Φ := S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n) K2 ?_
    (fun _ R h => cdt.delete_one.r2 I R a hi h)
    (fun _ _ _ _ _ _ h base hm hx hd apart canon stays hw null => cdt.insert_with_cap.r2 I.del.os I.del.vr base hm hx
      hd apart canon stays (fun e => by cases e) hw (fun h => h) (fun h => h) null h)
  refine WP.spec_mono (WP.spec_and (tcb.restart_caller.r2Keep I D P B Y K2)
    (show sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 => OSKeep st OS s s1 ⦄ by
      have words := tcb.restart_caller.sts (q.nodes _ q.cur) (q.tcbs _ q.curT)
      simp only [tcb.restart_caller, cur_thread_ok, bind_ok] at words
      exact WP.spec_mono words fun _ w => stt_osk P.os q q.curT w))
    fun _ ⟨⟨R, h⟩, keep⟩ => ⟨R, h, keep⟩

/-! ## SetSchedParams' fault-handler install -/

theorem faults.valid_fault_handler.unread {c : capability.Cap} (h : faults.valid_fault_handler c = ok true) :
    ¬ S1aR2Reads c := by
  cases c <;> simp only [faults.valid_fault_handler] at h <;>
    first
    | exact fun reads => reads
    | exact absurd (okinj h) (by decide)

set_option maxHeartbeats 2000000 in
/-- The fault-handler install (the deletion of the old slot-3 cap, then an unread insert) keeps R2. -/
theorem tcb.install_tcb_cap.r2F {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (vsK : ∀ c, K c → S1aVsCap c)
    (hPl : ArchPlat ar) (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s0))
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s0) b) (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) (hPI : PoolIdx st OS s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (Q : PoolR st OS s0 s) {a : A} {target slot src : U64}
    {nc : capability.Cap} (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (ht : target ∈ H.tcbs) (hslot : slot ∈ OS) (hsrc : src ∈ OS)
    (hnc : nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc)
    (hfh : NullOrEp H (capA st s (slotIdx target layout.tcb.SLOT_FAULT_HANDLER)))
    (unread : ¬ S1aR2Reads nc) (source : capA st s src = nc)
    (K2 : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) :
    tcb.install_tcb_cap st ar s a target slot layout.tcb.SLOT_FAULT_HANDLER nc src ⦃ r =>
      S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa r.2.1 ⦄ := by
  have hi : layout.tcb.SLOT_FAULT_HANDLER.val < 7 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  have hx := R.slot I ht hi
  have hO := I.del.os
  unfold tcb.install_tcb_cap
  rw [tcb_slot_val]
  simp only [bind_ok]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (cdt.delete.delRP I hKZ hPI R Q hx)
    (cdt.delete.r2R I vsK hPl place ptKs R hx K2)) (cdt.delete.nullR I R hx))
    (cdt.delete.ep8 hO I.del.sca s a hx.1 hb R.jv.1.2 R.sys.sys.stz.1.1.mdbS hfh)) ?_
  rintro ⟨r, s1, a1⟩ ⟨⟨⟨⟨R1, -⟩, K3⟩, n1⟩, -, -, -, c1⟩
  try simp only [uncurry_apply_pair] at R1 K3 n1 c1 ⊢
  rcases r with v | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 K3
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have empty : capA st s1 (slotIdx target layout.tcb.SLOT_FAULT_HANDLER) = .Null :=
    okinj ((capA_eq s1 _).symm.trans (n1 v rfl))
  refine WP.spec_bind (spec_eqv (P0.capability.Cap.is_null.p0 nc)) fun bn hbn => ?_
  split
  · exact (WP.spec_ok _).2 K3
  rename_i hbf
  have hnc0 : nc ≠ .Null := by
    rintro rfl
    apply hbf
    simpa [capability.Cap.is_null] using hbn.symm
  refine WP.spec_bind (tcb.still_valid.soa s1 target slot nc src) fun b hb' => ?_
  split
  swap
  · exact (WP.spec_ok _).2 K3
  rename_i hbt
  obtain ⟨-, hso, -⟩ := hb' hbt
  obtain ⟨hK, hw⟩ := hnc hnc0
  have C := InsC.of_soa hK hso
  have hxy : src ≠ slotIdx target layout.tcb.SLOT_FAULT_HANDLER := fun e => C.nn (by rw [e]; exact empty)
  have stays : capA st s1 src = nc := (c1 src hsrc hxy).trans source
  unfold cdt.insert
  rw [capA_eq, bind_ok, stays]
  refine WP.spec_bind (cdt.insert_with_cap.r2 hO I.del.vr R1.jv.ksb R1.sys.sys.stz.1.1.mdbS hsrc hx.1 hxy
    (I.del.dcan _ hx) stays hnc0 hw unread unread empty K3) fun _ K4 => ?_
  exact (WP.spec_ok _).2 K4

/-! ## SetSchedParams -/

set_option maxHeartbeats 3000000 in
/-- **SetSchedParams keeps any state assertion** carried across its slot-keeping steps and the fault-handler
install. -/
theorem syscall.decode_invocation.ssp_phi (hA : P0.ArchTotal ar) {s : S} {t : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (J : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (z : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    {m : U64} (Hy : ArmDecHyps st H Pt m s (.Thread t)) {Φ : S → Prop} (entry : Φ s)
    (keep : ∀ q r : S, Φ q → L.ksb q = L.ksb s → L.ksb r = L.ksb s → VsKeep st (L.ksb s) Pt q r →
      OSKeep st OS q r → Φ r)
    (install : ∀ (q : S) (a : A) (nc : capability.Cap) (src : U64), Φ q → DelR st H Cs OS Vc Ub Ac Ty ia ie s q →
      PoolR st OS s q → (ArmVsZ st H OS Vc s q ∧ FrC st OS s q) →
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q →
      NullOrEp H (capA st q (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) →
      (nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) → faults.valid_fault_handler nc = ok true →
      src ∈ OS → capA st q src = nc →
      tcb.install_tcb_cap st ar q a t slot layout.tcb.SLOT_FAULT_HANDLER nc src ⦃ r => Φ r.2.1 ⦄)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetSchedParams) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ => Φ s' ⦄ := by
  subst lbl
  refine syscall.decode_invocation.tcbG (Φ := Φ) entry a len
    blk call don fp buf fun _ _ eq => ?_
  subst eq
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D J a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  iterate 11
    refine spec_ite (fun hc => ?_) fun _ => ?_
    · exfalso
      first | exact hc | (apply hc; contradiction) | exact absurd hc (lbl_ne_of_val (by
        simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
          fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
          fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
          fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume,
          fl4_abi.label.TCBBindNotification, fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase,
          fl4_abi.label.TCBSetPACKeys, fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint,
          fl4_abi.label.TCBGetBreakpoint, fl4_abi.label.TCBUnsetBreakpoint,
          fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot, fl4_abi.label.TCBSetFlags,
          fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))
  refine spec_ite (fun _ => ?_) (fun hc => absurd (by first | rfl | trivial) hc)
  exact WP.spec_mono (tcb.decode_set_sched_params.armQIPAt J z hPI D P B Y hks hcap Hy h1 d1 ds1 vk1 (Φ := Φ)
    entry keep install) fun _ d => d.2.2.2

set_option maxHeartbeats 3000000 in
/-- **SetSchedParams keeps R2** on every return. -/
theorem syscall.decode_invocation.ssp_r2 (hA : P0.ArchTotal ar) {s : S} {t : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hPl : ArchPlat ar) (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    {m : U64} (Hy : ArmDecHyps st H Pt m s (.Thread t))
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetSchedParams) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s' ⦄ := by
  have J := I.forHiDel hPl W
  have z := W.finKZ (hPl := hPl) I
  have place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s) :=
    ⟨W.pools, W.tables, W.granules, W.high, W.stage2⟩
  have ptKs := hks.ptAsWG R.footprint B.ly.ksw (R.footprint.fit I.del.heap)
  exact syscall.decode_invocation.ssp_phi hA J z hPI D P B Y hks hcap Hy
    (Φ := S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa) R.toDelKeep
    (fun q r Kq hq hr mem keep => Kq.osKeep hq hr mem keep)
    (fun q a nc src Kq Rq Qq _ blk hfh hnc valid hsrc source =>
      tcb.install_tcb_cap.r2F J (fun _ h => h.vsCap) hPl place ptKs z hPI Rq Qq blk (D.cap.2.1 t rfl) P.src hsrc hnc
        hfh (faults.valid_fault_handler.unread valid) source Kq)
    a hl len blk call don fp buf

end Fl4ProofsA64.P1.W7.R.ST
