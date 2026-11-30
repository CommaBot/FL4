/-
P3 (line mmuAD, gen 42b63, the Architect's ruling 08:57Z items 3 and 4): **CNode CancelBadgedSends at `VmEptState`, and
every CNode label (25–32) through FL4's dispatcher at the record** against `fl4DecodeInvocationV` / `invokeCnodeVF`,
with P3/VmCnodeCp's `CnAllPostVE` (no `PPR0`: `cancel_badged_sends` may leave a switch pending).

* **`cnCbsPost`**: P3/CnodeCancel's `CancelDec` at the record — the caller's restart (P3/RetVmDec's
  `VmEptState.restartK`), alone for badge 0, else `cancel_badged_sends` by P3/XTopJointCbs's `JAtZB.cancelBadgedJ`
  (gen 42b63: over `JAtZB`, with its footprint `NatFoot`) and P3/EptReport's `VmEptState.ofNat`; `MRV` kept (the
  restart and `cancelBadgedSends` keep `msFT`). The endpoint is one of `Z.E` (the slot's typed heap, `JPlaced.typed`);
  its queue's `EpQPre` at the decode's state is the start fact `hQ`, as the native `decode_invocation_cnode_cancelJ`.
* **`VmEptState.cnodeDecodeCbs`**: label 27 (P3/CnodeCancel's `cnode_cancel_dec`, never preempted).
* **`VmEptState.cnodeDecodeAll`**: labels 25–32 (MCS seL4 has no `SaveCaller`): Revoke / Delete by P3/VmCnodeRD's
  `VmEptState.cnodeDecodeRD` and `CnInvPostVE.toAll`, CancelBadgedSends here, the copy family by P3/VmCnodeCp's
  `VmEptState.cnodeDecodeCp`.

Premises: those of `VmEptState.cnodeDecodeRD` ([P] `ArchRefines`, `StoreTotal ∧ ArchTotal ∧ MRKeepD arI AR`,
`ARKeep`, `ZvVirtAgree`, `ticks_to_us`, `numDomains = 1`, `MachPlatC`, `MRKeepD arI MR`, `PPPlatA`, `ARMask`), the
record's start facts `Entered`, `SpecGlob`, `PPR0`, `MRV` [J], the extra caps' relation and the endpoint queues'
`EpQPre` as the native CNode tops. No named premise added. No route through `JAtZV3`. New file.
-/
import Fl4Proofs.P3.VmCnodeCp
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P1

set_option maxHeartbeats 4000000 in
/-- **A CancelBadgedSends's outcome at the record** (module docstring). -/
theorem cnCbsPost (hM : MachPlatC arI MR) {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ) (hmv : MRV MR a σ)
    (hQ : ∀ e, EpQPre σ e) {ct : U64} (hct : sched.cur_thread st s = ok ct)
    {m : Fl4Spec.SEMonad Unit Fl4Spec.CnodeInvocation} {res : core.result.Result Unit error.Exc × S × A}
    (hq : CancelDec (L := L) Z.th ct σ m s (res.1, res.2.1) ∧ res.2.2 = a) :
    CnAllPostVE (L := L) arI AR MR Z H Cs σ
      (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeCNode m))
      s a res := by
  obtain ⟨r, s', a'⟩ := res
  obtain ⟨hq, rfl⟩ := hq
  cases r with
  | Err e =>
    obtain ⟨rfl, e', h1, h2⟩ := hq
    exact Or.inl ⟨e, e', rfl, Or.inl h2, run_liftME_err (run_liftME_err h1)⟩
  | Ok u =>
    obtain ⟨inv, hrun, σ1, hst, p, b, rfl, ⟨sl, hsl, hcV⟩, s2, hs2, h0, h1⟩ := hq
    have B := J.1.1
    obtain rfl : ct = L.curW s := (eq_of_ok_eq ((cur_thread_eq (L := L) s).symm.trans hct)).symm
    obtain ⟨s2', σ2, Lst1, x, -, hk, hs2', hst2, J1, hσ2, -, -, -⟩ := J.restartK hni
    obtain rfl : s2 = s2' := eq_of_ok_eq (hs2.symm.trans hs2')
    obtain rfl : σ1 = σ2 := by
      have h := hst2.symm.trans hst
      simp only [Prod.mk.injEq, Set.singleton_eq_singleton_iff, true_and, and_true] at h
      exact h.symm
    have hmv1 := mrv_keepC hM hmv (MachT.mtk_setThreadState' _ _ σ ((), σ1) (mem_of_single hst))
    by_cases hb : b = 0#u64
    · subst hb
      have e := h0 rfl
      subst e
      have hrun0 : (Fl4Spec.invokeCnode (Z := Unit)
          (.cancelBadgedSendsCall (absCap (.Endpoint p 0#u64 true true true true)))).run σ1 =
          ({(.ok (), σ1)}, False) := by
        show (Fl4Spec.invokeCnode (Z := Unit) (.cancelBadgedSendsCall
          (.endpointCap p.bv (0#u64 : U64).bv (rightsOf true true true true)))).run σ1 = _
        unfold Fl4Spec.invokeCnode Fl4Spec.withoutPreemption
        simp only [Fl4Spec.NonDet.when]
        have : ¬ ((0#u64 : U64).bv ≠ 0) := by simp
        simp only [this, ↓reduceIte]
        exact run_liftE rfl
      have hx : ((.ok (), σ1) : Except Unit Unit × Fl4Spec.State Unit) ∈
          ((Fl4Spec.invokeCnodeVF (Z := Unit) (.cancelBadgedSendsCall
            (absCap (.Endpoint p 0#u64 true true true true)))).run σ1).1 := by
        show _ ∈ ((Fl4Spec.invokeCnode (Z := Unit) _).run σ1).1
        rw [hrun0]; rfl
      refine Or.inr ⟨_, σ1, DecOut.of_eq (run_liftME_ok (run_liftME_ok hrun)), hst, σ1, Z.G, Or.inl ⟨rfl, hx⟩,
        J1.1.1.xtop.rel.2.1, ?_⟩
      rw [WPost_ok]
      exact ⟨⟨V, X, XL, Z.vs, Ac, Lst1, D, J1⟩, hmv1⟩
    · have hcb := h1 hb
      have he : p ∈ Z.E := by
        obtain ⟨Tr, Cq, hJl⟩ := B.jpl
        exact B.hset.1 p ((hJl.typed _ hsl.isSlot).1 p b _ _ _ _ hcV)
      have hpre : EpQPre σ1 p.bv := by
        rw [hσ2]; exact epQPre_restart hk (hQ _) (fun u hu => by rw [hni.2] at hu; cases hu)
      have h := J1.1.1.cancelBadgedJ b he hpre
      rw [hcb, WP.spec_ok] at h
      obtain ⟨σ3, V3, hm3, B3, -, -, F⟩ := h
      have hbv : b.bv ≠ 0 := by
        intro h; apply hb; apply UScalar.eq_of_val_eq
        have := congrArg BitVec.toNat h; simpa using this
      have hx : ((.ok (), σ3) : Except Unit Unit × Fl4Spec.State Unit) ∈
          ((Fl4Spec.invokeCnodeVF (Z := Unit) (.cancelBadgedSendsCall
            (absCap (.Endpoint p b true true true true)))).run σ1).1 := by
        show _ ∈ ((Fl4Spec.invokeCnode (Z := Unit) (.cancelBadgedSendsCall
          (.endpointCap p.bv b.bv (rightsOf true true true true)))).run σ1).1
        unfold Fl4Spec.invokeCnode Fl4Spec.withoutPreemption
        simp only [Fl4Spec.NonDet.when, hbv, ne_eq, not_false_eq_true, ↓reduceIte]
        exact mem_liftE (x := ((), σ3)) hm3
      refine Or.inr ⟨_, σ1, DecOut.of_eq (run_liftME_ok (run_liftME_ok hrun)), hst, σ3, Z.G, Or.inl ⟨rfl, hx⟩,
        B3.xtop.rel.2.1, ?_⟩
      rw [WPost_ok]
      exact ⟨⟨V, X, XL, V3, _, _, _, J1.ofNat B3 F⟩,
        mrv_keepC hM hmv1 (MachT.mtk_cancelBadgedSends' p.bv b.bv σ1 ((), σ3) hm3)⟩

set_option maxHeartbeats 4000000 in
/-- **CancelBadgedSends through FL4's dispatcher at `VmEptState`** (module docstring): label 27 on an invoked `CNode`
cap of a slot of the typed heap. -/
theorem VmEptState.cnodeDecodeCbs (hM : MachPlatC arI MR) {V X : Set U64} {XL : U64 → Nat} {Z : XSets}
    {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ) (hmv : MRV MR a σ)
    (hQ : ∀ e, EpQPre σ e) (slbl : Fl4Spec.Data)
    (hlbl : Fl4Spec.genInvocationType slbl = .cnodeCancelBadgedSends)
    (length buf ct : U64) (hct : sched.cur_thread st s = ok ct) (args : List U64)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    (sl : Fl4Spec.CslotPtr) (hAs : AbsSlot Z.th sl) (p r gs g : U64)
    (hsc : capV (L.mem s) (cslotAddr sl) = .CNode p r gs g)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr))
    (blk call don fp : Bool) (ci : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef) :
    syscall.decode_invocation st arI s a fl4_abi.label.CNodeCancelBadgedSends length (cslotAddr sl) (.CNode p r gs g)
      blk call don fp buf extra ⦃ res => CnAllPostVE (L := L) arI AR MR Z H Cs σ
        (Fl4Spec.fl4DecodeInvocationV fp slbl (args.map UScalar.bv) ci sl (absCap (.CNode p r gs g)) excaps buffer)
        s a res ⦄ := by
  have hX := J.1.1.xtop
  obtain ⟨hwf, hcv⟩ := slot_cap_wf hX hAs hsc
  obtain ⟨⟨hR, hV, hMl, hCd, hI⟩, hFI⟩ := And.intro hX.rel.2.1 hX.rel.2.2.1
  obtain ⟨hcur, -⟩ := J.1.1.curEq hct
  have htcb := (hX.curTcb hcur).1
  unfold syscall.decode_invocation
  rw [hct]; simp only [bind_ok]
  cases fp
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact WP.spec_mono (cnode_cancel_dec arI Z.th s a σ Z.G hR hV hX.rel.1 hMl hCd slbl hlbl length buf ct hct
      args hlen hargs _ _ ⟨hwf, rfl⟩ hcv extra _ hI hFI J.1.1.kern.act hcur htcb)
      fun res h => cnCbsPost arI hM J hni hmv hQ hct h
  · simp only [↓reduceIte]
    rw [WP.spec_ok]
    exact Or.inl ⟨_, _, rfl, Or.inr ⟨0#u64, rfl, rfl⟩, run_liftME_err rfl⟩

set_option maxHeartbeats 4000000 in
/-- **Every CNode label through FL4's dispatcher at `VmEptState`** (module docstring): labels 25–32 on an invoked
`CNode` cap of a slot of the typed heap, `CnAllPostVE` after. -/
theorem VmEptState.cnodeDecodeAll [Fl4Proofs.P1.PlainStore st] (hA : ArchRefines arI AR)
    (hD : P0.StoreTotal st ∧ P0.ArchTotal arI ∧ MRKeepD arI AR) (hK : ARKeep arI AR) (hVA : ZvVirtAgree arI)
    (hticks : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ (a : A) (v : U64), arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlatC arI MR) (hKD : MRKeepD arI MR) (hPA : PPPlatA arI AR)
    (hAM : ARMask arI AR) {V X : Set U64} {XL : U64 → Nat} {Z : XSets} [VxE Z] {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ) (hsg : SpecGlob σ)
    (hp0 : PPR0 σ) (hmv : MRV MR a σ) (hQ : ∀ e, EpQPre σ e)
    (lbl : U64) (hrd : 25 ≤ lbl.val ∧ lbl.val ≤ 32) (slbl : Fl4Spec.Data)
    (hlbl : Fl4Spec.genInvocationType slbl = cnodeLabelOf lbl)
    (length buf ct : U64) (hct : sched.cur_thread st s = ok ct) (args : List U64)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    (sl : Fl4Spec.CslotPtr) (hAs : AbsSlot Z.th sl) (p r gs g : U64)
    (hsc : capV (L.mem s) (cslotAddr sl) = .CNode p r gs g)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (x0 x1 : U64)
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (hx1 : Aeneas.Std.Array.index_usize extra 1#usize = ok x1)
    (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (hex : ExtraRel2 Z.th (L.mem s) x0 x1 (excaps.map Prod.fst))
    (blk call don fp : Bool) (ci : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef) :
    syscall.decode_invocation st arI s a lbl length (cslotAddr sl) (.CNode p r gs g) blk call don fp buf extra
      ⦃ res => CnAllPostVE (L := L) arI AR MR Z H Cs σ
        (Fl4Spec.fl4DecodeInvocationV fp slbl (args.map UScalar.bv) ci sl (absCap (.CNode p r gs g)) excaps buffer)
        s a res ⦄ := by
  by_cases h1 : lbl.val ≤ 26
  · exact WP.spec_mono (J.cnodeDecodeRD arI hA hD hK hVA hticks hnd hM hKD hPA hAM hni hsg hp0 hmv lbl
      ⟨hrd.1, h1⟩ slbl hlbl length buf ct hct args hlen hargs sl hAs p r gs g hsc extra excaps blk call don fp ci
      buffer) fun _ h => h.toAll arI
  by_cases h2 : lbl.val = 27
  · have e : lbl = fl4_abi.label.CNodeCancelBadgedSends := UScalar.eq_of_val_eq (by rw [h2, lbl_cancel_val])
    subst e
    exact J.cnodeDecodeCbs arI hM hni hmv hQ slbl (by rw [hlbl]; simp [cnodeLabelOf]) length buf ct hct args hlen
      hargs sl hAs p r gs g hsc extra excaps blk call don fp ci buffer
  · exact J.cnodeDecodeCp arI hM hni hsg hmv lbl (by omega) slbl hlbl length buf ct hct args hlen hargs sl hAs p r
      gs g hsc extra x0 x1 hx0 hx1 excaps hex blk call don fp ci buffer

end

end

end Fl4Proofs.P3
