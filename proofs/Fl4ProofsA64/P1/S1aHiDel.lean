/-
P1 (aarch64, A64-S1A gen 41): preserve the entry-511 descriptors of live HighVSpace roots through deletion.

Case fact: `HiDelTy` ties every initial `HvRt` root, including unassigned roots, to the `Hr` of the same
`HrOK` / `S2OK` typing witness. No new named premise. The existing `finKT_s2`, `tyk_s2` and `finKZ_s2`
give the deletion class for `VsTy ∧ S2Ty`. At the end, the cap-source carry and `S2Ty.hi` give `HiCap511`.
-/
import Fl4ProofsA64.P1.S1aHiCap
import Fl4ProofsA64.P1.MdbCnDelArm
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs OS Vc Ub Pt : Set U64}
  {Pp Tb Hr Te : Set U64} {Lv Re bits : U64 → Nat} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

/-- One deletion typing witness covering every live HighVSpace root. -/
structure HiDelTy (st : machine.Store S) [L : LawfulStore st] (Pt OS Pp Tb Hr Te : Set U64)
    (Lv Re bits : U64 → Nat) (n : U64) (s : S) : Prop where
  pools : Pp ⊆ Pt
  tables : Tb ⊆ Pt
  granules : Gran Te bits ⊆ Pt
  high : HrOK (L.ksb s) Pp Tb Lv Hr
  stage2 : S2OK Te bits Hr
  roots : HvRt st OS s ⊆ Hr
  ty : VsTy st (L.ksb s) Pp Tb Lv s ∧ S2Ty st n Pp Hr Te Re bits s

/-- Reuse the deletion inputs at the concrete VSpace finaliser class and its typing. -/
theorem DelIn.forHiDel {s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hPl : ArchPlat ar)
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s) :
    DelIn st ar H Cs OS Vc Ub Pt S2Q (fun q => VsTy st (L.ksb s) Pp Tb Lv q ∧
      S2Ty st hPl.ipa Pp Hr Te Re bits q) s where
  del := I.del
  fin := finKT_s2 I.del.arch hPl I.del.vr W.pools W.tables W.granules W.high W.stage2
  tyk := tyk_s2 W.pools W.tables W.granules W.high W.stage2
  kl := fun c hc => I.kl c (I.s2 c hc)
  kv := fun c hc => I.kv c (I.s2 c hc)
  s2 := fun _ h => h
  ts := I.ts
  vty := I.vty
  ty := W.ty
  irq := I.irq
  vcc := I.vcc
  fu := I.fu

/-- The zero-write portion of the same concrete finaliser instance. -/
theorem HiDelTy.finKZ {s : S} {hPl : ArchPlat ar}
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) :
    FinKZ st ar (L.ksb s) Pt (fun q => VsTy st (L.ksb s) Pp Tb Lv q ∧
      S2Ty st hPl.ipa Pp Hr Te Re bits q) S2Q :=
  finKZ_s2 I.del.arch hPl I.del.vr W.pools W.tables W.granules W.high W.stage2

/-- An end-state cap names an initial root, whose descriptor is covered by the retained typing. -/
theorem HiCap511.ofDelTy {n : U64} {s s' : S} (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s)
    (h : ArmQIAt st H Cs OS Vc ia ie s s') (ht : S2Ty st n Pp Hr Te Re bits s')
    (Hi : HiCap511 st OS s) : HiCap511 st OS s' :=
  fun y hy p m a e => ht.hi p (W.roots ((h.hiCapP Hi y hy p m a e).1))

variable {Ac : Set U64}

/-- The existing single-delete post retains the concrete typing through its `DelR` component. -/
theorem cdt.delete.s1aTy {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) {a : A} {x : U64}
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (hx : x ∈ OSN OS (L.ksb s0)) :
    cdt.delete st ar s a x true ⦃ r => Ty r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.delR I R hx) fun _ d => d.ty

/-- The existing revoke loop retains the concrete typing through its `DelQ` component. -/
theorem cdt.revoke.s1aTy {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) (hPI : PoolIdx st OS s0)
    {a : A} {x : U64} (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s)
    (Q : PoolR st OS s0 s) (hx : x ∈ OS) :
    cdt.revoke st ar s a x ⦃ r => Ty r.2.1 ⦄ := by
  have hD := DomQ.of_sysL (K := K) I.del.heap R.jv R.sys R.vc I.ts I.s2
  rw [R.jv.ksb] at hD
  exact WP.spec_mono (cdt.revoke.poolR I.del I.fin I.tyk I.kl hKZ hPI
    (fun y hy hib => show y ∈ OSN OS (L.ksb s0) from ⟨hy, hib⟩)
    ⟨R.jv, R.ty, R.sys, R.sym, hD, rfl, rfl, R.irq⟩ Q hx) fun _ d => d.1.1.ty

/-- An insert changes only slot words, so it preserves the deletion typing. -/
theorem cdt.insert_with_cap.s1aTy {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hy : Ty s) (hm : MdbS st OS s) {src dest : U64} {nc sc : capability.Cap}
    (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest) (hdc : obj.sext48 dest = ok dest)
    (hsc : capA st s src = sc) (hsc0 : sc ≠ .Null) (hw : CapRt.EncWf nc) :
    cdt.insert_with_cap st s nc sc src dest ⦃ s' => Ty s' ⦄ :=
  WP.spec_mono (cdt.insert_with_cap.lrF I.del.os.inOS (LR.self s) hsrc hd hsd hdc hsc hsc0 hw
    (hm.lnk I.del.os hsrc).2) fun s' h => I.tyk s s' hy (vsk_cw0 I.del.vr h.1)

variable {U : Set U64}

set_option maxHeartbeats 2000000 in
/-- CNode Delete and Revoke preserve the deletion typing, including error and preemption exits. -/
theorem cnode.decode.rvDelTy {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K)
    (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeRevoke ∨ lbl = fl4_abi.label.CNodeDelete) :
    cnode.decode st ar s a lbl len cap buf extra ⦃ r => Ty r.2.1 ⦄ := by
  have root := RootOK.of_slot P.ty P.src hcap
  have held : Held st OS s cap := ⟨slot, P.src, okinj ((capA_eq s slot).symm.trans hcap)⟩
  have restart := tcb.restart_caller.delRP I D P B Y (Stalled.refl0 D) (DF.refl s) (DS.refl s) (VsKeep.refl s)
  have restart_eq : tcb.restart_caller st s = sched.set_thread_state st s (L.curW s) sched.TS_RESTART := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok]
  rw [restart_eq] at restart
  have hnc : ¬ (lbl ≥ fl4_abi.label.CNodeCopy) := hl.elim (fun h => h ▸ lbl_rv_c) (fun h => h ▸ lbl_c1)
  unfold cnode.decode
  simp only [error.illegal, error.truncated, bind_ok]
  iterate 3
    split
    · exact (WP.spec_ok _).2 I.ty
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ L.total) fun idx _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ L.total) fun depth _ => ?_
  refine WP.spec_bind (lookup_tgt_irq P.heap P.ty B.cn cap root held idx depth) fun result found => ?_
  rcases result with v | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok]
    exact (WP.spec_ok _).2 I.ty
  obtain ⟨hv, cov, -, -⟩ := found v rfl
  have off := (SlotCov.offs P.heap B cov).1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rcases hl with rfl | rfl <;>
    repeat (first
      | exact WP.spec_bind restart fun _ d => cdt.revoke.s1aTy I hKZ hPI d.1.2 d.2.1 hv
      | exact WP.spec_bind restart fun _ d => cdt.delete.s1aTy I d.1.2 ⟨hv, off⟩
      | (refine spec_ite (fun hc => ?_) fun hc => ?_ <;>
          try (exfalso; revert hc; decide)))
  all_goals contradiction

/-- The syscall dispatch to CNode Delete and Revoke retains the deletion typing. -/
theorem syscall.decode_invocation.cnodeRvDel_s1aTy {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hf : capFam cap = .cnode) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.CNodeRevoke ∨ lbl = fl4_abi.label.CNodeDelete) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ => Ty s' ⦄ :=
  syscall.decode_invocation.cnodeG (P := Ty) I.ty a len slot cap blk call don fp buf extra hf
    (WP.spec_mono (cnode.decode.rvDelTy I hKZ hPI D P B Y hcap a hl) fun r h => by
      obtain ⟨_, _, _⟩ := r
      exact h)

end Fl4ProofsA64.P1.W7.R.ST
