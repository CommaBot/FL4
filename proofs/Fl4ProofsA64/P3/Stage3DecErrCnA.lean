/-
P3 (aarch64, A64-P3 Lift 1b, batch a): **`DecErrSpecPA` for CNode caps**.

* **`cnode.decode.errSpecDRCA`**: labels 21..23 (Revoke / Delete / CancelBadgedSends). A decode `Err` other than
  `Preempted` comes only from the prefix (length, target lookup, `full_endpoint`): the deletion loop errs only by
  preemption (`cdt.revoke.preA` / `cdt.delete.preA`) and CancelBadgedSends returns `Ok` after `full_endpoint`. So it
  needs neither the deletion hooks nor any scheduler relation, only `StateRelA` / `SlotsValidA`.
* **`DecErrSpecPA.cnode`**: the group; the other labels are S3's `cnode_decode_refinesA`, whose premises are the
  record's (as in `JSyscallA.cnCopy_notPreemptedA`).

No named premise beyond P0's `ArchTotal`. New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrBaseA
import Fl4ProofsA64.P3.CnodeFrontA
import Fl4ProofsA64.P3.CnodeTopA
import Fl4ProofsA64.P3.Stage3ErrPreA
import Fl4ProofsA64.P3.Stage3CnArmFactsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P0 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 4000000 in
/-- **Revoke / Delete / CancelBadgedSends: a decode `Err` other than `Preempted` is the spec decoder's error**
(module docstring). -/
theorem cnode.decode.errSpecDRCA (arI : machine.Arch A) (hA : P0.ArchTotal arI) {th : TypedHeapA} (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s))
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : 21 ≤ lbl.val ∧ lbl.val ≤ 23) (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA th cap)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (excaps : List Fl4SpecA64.Cap) :
    cnode.decode st arI s a lbl length cap buf extra ⦃ res =>
      ∀ x, res.1 = .Err x → x ≠ error.Exc.Preempted → ∃ e',
        (Fl4SpecA64.decodeCnodeInvocation (Z := Unit) slbl (args.map UScalar.bv) ac excaps).run σ =
          ({(.error e', σ)}, False) ∧ SysErrRelA x e' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hg : Fl4SpecA64.genInvocationType slbl ∈
      Fl4SpecA64.GenInvocationLabels.uptoEnum .cnodeRevoke .cnodeRotate := by
    rw [hlbl]
    have : lbl.val = 21 ∨ lbl.val = 22 ∨ lbl.val = 23 := by omega
    rcases this with h | h | h <;> simp [cnodeLabelOfA, h] <;> decide
  unfold cnode.decode
  have n1 : ¬ lbl < fl4_abi.label.CNodeRevoke := by have := lblA_revoke; scalar_tac
  have n2 : ¬ lbl > fl4_abi.label.CNodeRotate := by have := lblA_rotate; scalar_tac
  rw [if_neg n1, if_neg n2]
  by_cases h2 : length < 2#u64
  · rw [if_pos h2]
    simp only [error.truncated, bind_ok]
    rw [WP.spec_ok]
    intro x hx _
    cases hx
    exact ⟨.truncatedMessage, decode_shortA _ _ _ σ hg _ (by simp; scalar_tac), trivial⟩
  rw [if_neg h2]
  obtain ⟨y0, y1, rest, rfl⟩ : ∃ y0 y1 rest, args = y0 :: y1 :: rest := by
    match args with
    | [] => exfalso; simp at hlen; scalar_tac
    | [_] => exfalso; simp at hlen; scalar_tac
    | y0 :: y1 :: rest => exact ⟨y0, y1, rest, rfl⟩
  simp only [cur_thread_ok, hargs 0#u64 y0 (by simp), hargs 1#u64 y1 (by simp), bind_ok]
  simp only [List.map_cons]
  unfold cspace.lookup_target_slot
  obtain ⟨r1, hr1, e1, he1, hrel1⟩ := spec_existsA
    (lookup_slot_for_cnode_op_refinesA th s σ hR hV false cap ac hca hcv y0 y1)
  have hlt : (Fl4SpecA64.lookupTargetSlot (Z := Unit) ac (Fl4SpecA64.dataToCptr y0.bv)
      (Fl4SpecA64.dataToNat y1.bv)).run σ = ({(e1, σ)}, False) := he1
  rw [hr1]; simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  have hc : lbl = fl4_abi.label.CNodeRevoke ∨ lbl = fl4_abi.label.CNodeDelete ∨
      lbl = fl4_abi.label.CNodeCancelBadgedSends := by
    simp only [u64_eq_iffA, lblA_revoke, lblA_delete, lblA_cancel]; omega
  cases r1 with
  | Err e =>
    cases e1 with
    | ok _ => exact hrel1.elim
    | error e' =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok, bind_tc_ok]
      rw [WP.spec_ok]
      intro x hx _
      cases hx
      refine ⟨e', ?_, hrel1⟩
      rcases hc with h | h | h
      · exact dec_revoke_errA (by rw [hlbl, h]; simp [cnodeLabelOfA]) hlt
      · exact dec_delete_errA (by rw [hlbl, h]; simp [cnodeLabelOfA, fl4_abi.label.CNodeDelete]) hlt
      · exact dec_cancel_errA (by rw [hlbl, h]; simp [cnodeLabelOfA, fl4_abi.label.CNodeCancelBadgedSends]) hlt
  | Ok dest =>
    cases e1 with
    | error _ => exact hrel1.elim
    | ok dsl =>
      obtain ⟨rfl, pd, hpd1, hpd, hcrd⟩ := hrel1
      have g1 : ¬ lbl ≥ fl4_abi.label.CNodeCopy := by have := lblA_copy; scalar_tac
      simp only [g1, ↓reduceIte, bind_ok]
      rcases hc with h | h | h
      · rw [if_pos h]
        step
        refine WP.spec_mono (cdt.revoke.preA hA _ _ _) ?_
        intro r hr x hx hne
        exact absurd (hr x hx) hne
      · have k1 : ¬ lbl = fl4_abi.label.CNodeRevoke := by
          rw [h, u64_eq_iffA]; simp [fl4_abi.label.CNodeDelete]
        rw [if_neg k1, if_pos h]
        step
        refine WP.spec_mono (cdt.delete.preA hA _ _ _ _) ?_
        intro r hr x hx hne
        exact absurd (hr x hx) hne
      · have k1 : ¬ lbl = fl4_abi.label.CNodeRevoke := by
          rw [h, u64_eq_iffA]; simp [fl4_abi.label.CNodeCancelBadgedSends]
        have k2 : ¬ lbl = fl4_abi.label.CNodeDelete := by
          rw [h, u64_eq_iffA]; simp [fl4_abi.label.CNodeCancelBadgedSends, fl4_abi.label.CNodeDelete]
        rw [if_neg k1, if_neg k2, if_pos h]
        have hAd : AbsSlotA th dsl := ⟨pd, hpd1, Or.inl hpd⟩
        obtain ⟨ad, hcad, hgd⟩ := hR.slot_capA hpd1 hpd
        replace hcad : CapRelA (capA st s (cslotAddrA dsl)) ad := hcad
        unfold cnode.decode_cancel_badged_sends
        obtain ⟨o, ho, hoe, hos⟩ := full_endpoint_relA (capA st s (cslotAddrA dsl))
        simp only [cur_thread_ok, capA_eq, bind_ok, ho]
        have hsp := (dec_cancel_okA (excaps := excaps) (rest := rest.map UScalar.bv)
          (by rw [hlbl, h]; simp [cnodeLabelOfA, fl4_abi.label.CNodeCancelBadgedSends]) hlt).trans
          (cancelArm_runA (σ := σ) dsl hgd)
        cases o with
        | none =>
          have hn : ¬ Fl4SpecA64.hasCancelSendRights ad := by
            rcases hcad.2.eq_or_pt with e | ⟨_, _, _, e⟩
            · rw [e]; intro h; have := hos.1 h; simp at this
            · rw [e]; intro h; simp [Fl4SpecA64.hasCancelSendRights] at h
          simp only [hn, ↓reduceIte] at hsp
          simp only [error.illegal, bind_ok, uncurry_apply_pair]
          rw [WP.spec_ok]
          intro x hx _
          cases hx
          exact ⟨.illegalOperation, hsp, trivial⟩
        | some pb =>
          obtain ⟨p, b⟩ := pb
          dsimp only
          step
          split
          · step
            intro x hx
            cases hx
          · simp only [bind_ok, uncurry_apply_pair]
            rw [WP.spec_ok]
            intro x hx
            cases hx

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Rj : Set U64 → JSlotA S} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

set_option maxHeartbeats 4000000 in
/-- **`DecErrSpecPA` for CNode caps** (module docstring). -/
theorem DecErrSpecPA.cnode (hA : P0.ArchTotal ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st Rj) s a σ m)
    {calling blocking donate : Bool} {cptr : U64} :
    DecErrSpecPA st ar Z.th s a σ calling blocking donate cptr CnCapA := by
  intro info buf r1 e x s' a' mi sl c excaps buffer args einfo ebuf elr eex hd hne hP hlab hsl hcr hok hab hbv
    gmi ggc glb gex gmrs
  obtain ⟨p, r, gs, g, hc⟩ : ∃ p r gs g, capA st s r1.slot = .CNode p r gs g := by
    revert hP
    generalize capA st s r1.slot = c0
    intro h
    cases c0 <;> first | exact ⟨_, _, _, _, rfl⟩ | exact h.elim
  obtain ⟨-, argsU, hargsE, hlen, hargsU⟩ := J.argsLabA einfo hbv gmi gmrs
  subst hargsE
  obtain ⟨_, _, _, _, _, _, Q⟩ := J.siteA einfo ebuf elr eex
  have hPl := J.j.1.place
  have hV : SlotsValidA Z.th (L.mem s) := J.j.1.cv
  have hR := J.j.1.st
  have hcr' : CapRelA (.CNode p r gs g) c := hc ▸ hcr
  have hcv : CapValidA Z.th (.CNode p r gs g) := by
    have h := hV _ (hab.isSlot hPl)
    rw [capAtA_eq (st := st), ← hsl, hc] at h
    exact h
  have hd0 : cnode.decode st ar s a info.label (msgLenA info buf) (.CNode p r gs g) buf e = ok (.Err x, s', a') := by
    have hd2 := hd
    rw [hc, decodeCnode_programA, if_neg Bool.false_ne_true] at hd2
    exact hd2
  obtain ⟨slbl, hsl', hcan⟩ := cnode_canonA info.label
  have key : ∃ e', (Fl4SpecA64.decodeCnodeInvocation (Z := Unit) slbl (argsU.map UScalar.bv) c
      (excaps.map Prod.fst)).run σ = ({(.error e', σ)}, False) ∧ SysErrRelA x e' := by
    by_cases h : 21 ≤ info.label.val ∧ info.label.val ≤ 23
    · have K := cnode.decode.errSpecDRCA ar hA s a σ hR hV info.label slbl hsl' h (msgLenA info buf) buf argsU hlen
        hargsU _ c hcr' hcv e (excaps.map Prod.fst)
      rw [hd0, WP.spec_ok] at K
      exact K x rfl hne
    · have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA Q.hext Q.hOS Q.cov J.actW J.running J.cur
      have hex := ExtraOKA.rel2 hPl hok
      have hl' : info.label.val < 21 ∨ 28 < info.label.val ∨ (24 ≤ info.label.val ∧ info.label.val ≤ 27) ∨
          info.label.val = 28 := by omega
      have w := cnode_decode_refinesA ar J.toJStage3A.toJEntA (J.toJStage3A.sysPlace Q.hext Q.hOS Q.cov)
        RS.sym RS.run RS.cur RS.vs RS.vc (J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)) J.j5.2.1
        J.j5.2.2 info.label slbl hsl' hl' (msgLenA info buf) buf argsU hlen hargsU _ c hcr' hcv (exAtA e 0)
        (exAtA e 1) (exAtA_idx0 e) (exAtA_idx1 e) _ hex
      rw [hd0, WP.spec_ok] at w
      exact w.1.2
  obtain ⟨e', hrun, hrel⟩ := key
  have hrel' : VsErrRelA x e' := Or.inl hrel
  obtain ⟨e2, hxe⟩ := sys_of_vsErrRelA hrel'
  refine ⟨e2, e', hxe, hrel', ?_⟩
  have hc2 : c = absCapA (.CNode p r gs g) := hcr'.2.symm
  have hrun' : (Fl4SpecA64.decodeCnodeInvocation (Z := Unit) (Fl4SpecA64.fl4SpecLabel mi.miLabel)
      (argsU.map UScalar.bv) c (excaps.map Prod.fst)).run σ = ({(.error e', σ)}, False) := by
    rw [hlab, hcan]; exact hrun
  have hd' : fl4DecodeInvocation (Z := Unit) calling false mi.miLabel (argsU.map UScalar.bv)
      (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer =
      Fl4Spec.NonDetE.liftME Fl4Invocation.invokeCNode
        (Fl4SpecA64.decodeCnodeInvocation (Z := Unit) (Fl4SpecA64.fl4SpecLabel mi.miLabel)
          (argsU.map UScalar.bv) c (excaps.map Prod.fst)) := by
    rw [hc2]; rfl
  rw [hd', run_liftME_errA hrun']
  exact Set.mem_singleton _

end

end

end Fl4ProofsA64.P3.ReplyErr
