/-
P1 (aarch64, A64-S1A gen 41): IRQ handler deletion preserves the typing used in `S1aHiDel`.
The IRQ node's `IrqN` cap fact drives `finXQG`; emptying and inserting frame the VSpace words.
No new named premises or case facts.
-/
import Fl4ProofsA64.P1.S1aHiDel
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs OS Vc Ub Pt U Ac : Set U64}
  {ia ie : Nat} {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 2000000 in
/-- A single IRQ-node deletion keeps the typing through finalisation and the slot clear. -/
theorem cdt.delete_one.s1aTy {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (a : A) {i : U64} (hi : i.val < 5376) :
    cdt.delete_one st ar s a (irqSlotA (L.ksb s0) i) ⦃ r => Ty r.1 ⦄ := by
  let x := irqSlotA (L.ksb s0) i
  have hx : x ∈ OS := I.del.irq.1 i hi
  unfold cdt.delete_one
  rw [← show x = irqSlotA (L.ksb s0) i from rfl, capA_eq, bind_ok]
  have hc := R.irq i hi (capA st s x) (capA_eq s x)
  refine WP.spec_bind (P0.capability.Cap.is_null.p0 _) fun _ _ => ?_
  split
  · exact (WP.spec_ok _).2 R.ty
  refine WP.spec_bind (P0.cdt.is_final_capability_with_cap.p0 st s x _ L.total) fun fin _ => ?_
  have hn : ∀ j, capA st s x ≠ .IrqHandler j := by
    rcases hc with ⟨n, b0, b1, b2, h⟩ | h <;> rw [h] <;> intro j e <;> cases e
  rw [← fc_eq_fco ar s a fin hn]
  refine WP.spec_bind (WP.spec_and
    (finXQG I.del.arch I.del.os I.del.sca I.del.vc I.del.vr I.fin I.tyk R.jv I.del.irq R.irq R.ty R.jv.ksb
      hx (capA_eq s x) (zq_irqNt hc) a fin)
    (finL I.del.arch I.del.os I.del.sca I.del.vc R.jv hx (capA_eq s x) (zl_irqNt hc) a fin)) ?_
  rintro ⟨⟨rem, cl⟩, s2, a2⟩ ⟨⟨_, j2, _, _, _, _, ty2⟩, both, _⟩
  simp only [Prod.mk.injEq] at both
  obtain ⟨rfl, rfl⟩ := both
  exact WP.spec_mono (cdt.empty_slot.vk I.del.arch I.del.os I.del.vr j2 hx (Or.inl rfl) j2.ksb)
    fun _ keep => I.tyk s2 _ ty2 keep

set_option maxHeartbeats 2000000 in
/-- Clearing an IRQ handler preserves the deletion typing. -/
theorem interrupt.decode_irq_handler.clear_s1aTy {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl irq : U64} (hl : lbl = fl4_abi.label.IRQClearIRQHandler)
    (hi : irq.val < 5376) :
    interrupt.decode_irq_handler st ar s a lbl irq extra ⦃ r => Ty r.2.1 ⦄ := by
  subst lbl
  have restart := tcb.restart_caller.delR I D P B Y (Stalled.refl0 D) (DF.refl s) (DS.refl s) (VsKeep.refl s)
  simp only [tcb.restart_caller, cur_thread_ok, bind_ok] at restart
  unfold interrupt.decode_irq_handler
  rw [cur_thread_ok, bind_ok, if_neg (by simp [fl4_abi.label.IRQClearIRQHandler, fl4_abi.label.IRQAckIRQ]),
    if_neg (by simp [fl4_abi.label.IRQClearIRQHandler, fl4_abi.label.IRQSetIRQHandler]), if_pos rfl]
  refine WP.spec_bind restart fun s1 post => ?_
  refine WP.spec_bind (interrupt.irq_slot.val s1 irq) fun _ eq => ?_
  rw [eq, post.2.jv.ksb]
  refine WP.spec_bind (cdt.delete_one.s1aTy I post.2 a hi) ?_
  rintro ⟨s2, _⟩ h
  exact (WP.spec_ok _).2 h

set_option hygiene false in
/-- An IRQ decode exit that leaves the initial state intact. -/
local macro "irqTyLeaf" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 I.ty
  | (simp only [error.invalid_cap, error.truncated, error.illegal, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
     exact (WP.spec_ok _).2 I.ty))

set_option maxHeartbeats 3000000 in
/-- Setting an IRQ handler preserves the deletion typing through the clear and notification insert. -/
theorem interrupt.decode_irq_handler.set_s1aTy {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl irq : U64} (hl : lbl = fl4_abi.label.IRQSetIRQHandler)
    (hi : irq.val < 5376) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) :
    interrupt.decode_irq_handler st ar s a lbl irq extra ⦃ r => Ty r.2.1 ⦄ := by
  subst lbl
  have base := Stalled.refl0 D
  have q := base.bxi.1.choose_spec.choose_spec
  have restart := WP.spec_and (tcb.restart_caller.delR I D P B Y base (DF.refl s) (DS.refl s) (VsKeep.refl s))
    (tcb.restart_caller.sts (q.nodes _ q.cur) (q.tcbs _ q.curT))
  simp only [tcb.restart_caller, cur_thread_ok, bind_ok] at restart
  unfold interrupt.decode_irq_handler
  rw [cur_thread_ok, bind_ok, if_neg (by simp [fl4_abi.label.IRQSetIRQHandler, fl4_abi.label.IRQAckIRQ]), if_pos rfl]
  have valid : (0#usize).val < extra.val.length := by simp [extra.property]
  refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra 0#usize valid) fun x e => ?_
  have hmem : x ∈ extra.val := e ▸ List.getElem_mem valid
  simp only [obj.Slot.is_null, bind_ok]
  split
  · irqTyLeaf
  rename_i hn
  have hx0 : x ≠ 0#u64 := by simpa using hn
  have hx := P.ext x hmem hx0
  have off := (SlotCov.offs P.heap B (hSC x hmem hx0)).1
  rw [capA_eq, bind_ok]
  have hw : CapRt.EncWf (capA st s x) := CapRt.decodeF_encWf _ _
  generalize hc : capA st s x = c at hw
  cases c <;> try irqTyLeaf
  rename_i n b send recv
  dsimp only
  split
  swap
  · irqTyLeaf
  refine WP.spec_bind restart fun s1 ⟨post, wr⟩ => ?_
  have keep := stt_osk P.os q q.curT wr
  refine WP.spec_bind (interrupt.irq_slot.val s1 irq) fun _ eq => ?_
  rw [eq, post.2.jv.ksb]
  refine WP.spec_bind (WP.spec_and (cdt.delete_one.irqLK I post.2 a hi)
    (cdt.delete_one.s1aTy I post.2 a hi)) ?_
  rintro ⟨s2, _⟩ ⟨⟨B2, _, _, _, kept⟩, ty2⟩
  have stays : capA st s2 x = .Notification n b send recv := (kept x hx off).trans ((keep.capA hx).trans hc)
  have hd := I.del.irq.1 irq hi
  have apart : x ≠ irqSlotA (L.ksb s) irq := fun he => off ⟨irq, hi, he⟩
  unfold cdt.insert
  simp only [uncurry_apply_pair]
  rw [capA_eq, bind_ok, stays]
  refine WP.spec_bind (cdt.insert_with_cap.s1aTy I ty2 B2.1.sys.stz.1.1.mdbS hx hd apart
    (P.os.canon P.win hd) stays (fun e => by cases e) hw) fun _ ty3 => ?_
  exact (WP.spec_ok _).2 ty3

end Fl4ProofsA64.P1.W7.R.ST
