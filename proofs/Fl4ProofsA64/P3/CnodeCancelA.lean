/-
P3 (AArch64, A64-P3 CNode wave 5): **CNode CancelBadgedSends at the decode** — FL4's `cnode::decode` at label 23
(`decode_cancel_badged_sends`) against l4v's `decode_cnode_invocation` (the `cancelArmA` arm), then
`set_thread_state Restart` and `invoke_cnode` (`when (b ≠ 0) (cancel_badged_sends ep b)`), wiring the IPC step
`restart_cancel_badged_rel` (`P3/EpCancelBadgedTopA`) (x86 `P3/CnodeCancel`, `cnode_cancel_refines`).

* **`full_endpoint_relA`** (x86 `full_endpoint_rel`): FL4's `full_endpoint` is `some (p, b)` exactly for an endpoint
  cap with all four rights, and then (only then) the spec's `has_cancel_send_rights` holds of the abstract cap.
* **`InvPostCA`**: the outcome: the spec's syscall error with the state unchanged, or an `Ok` whose spec invocation is
  `cancelBadgedSendsCall (endpointCap ep b allRights)`, after the spec's restart and `invoke_cnode`, with the IPC
  relation `EpStateRel` and the scheduler relation `SR` at the two new states (CancelBadgedSends touches no cap slot).
* **`cnode_cancel_refinesCA`**.

Hypotheses (Stage-3, ledger): the scheduler operations `SchedOpsEA` (JOIN `ipcSchedOpsA`) and `EPlaced`; the relation
`EpStateRel ∧ SR` at the decode state; the caller a running TCB of `T`; the endpoint of a full-rights endpoint cap
among `E`; the endpoint's queued threads on the current core (`hon`, [S] local scope). No named premise. New module.
-/
import Fl4ProofsA64.P3.CnodeDecDelA
import Fl4ProofsA64.P3.EpCancelBadgedTopA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

/-! ## `full_endpoint` -/

theorem rightsOfA_all (a b c d : Bool) :
    rightsOfA a b c d = Fl4SpecA64.allRights ↔ (a = true ∧ b = true ∧ c = true ∧ d = true) := by
  constructor
  · intro h
    have h1 : Fl4SpecA64.Rights.allowWrite ∈ rightsOfA a b c d := by rw [h]; trivial
    have h2 : Fl4SpecA64.Rights.allowRead ∈ rightsOfA a b c d := by rw [h]; trivial
    have h3 : Fl4SpecA64.Rights.allowGrant ∈ rightsOfA a b c d := by rw [h]; trivial
    have h4 : Fl4SpecA64.Rights.allowGrantReply ∈ rightsOfA a b c d := by rw [h]; trivial
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    ext x; cases x <;> simp [rightsOfA, Fl4SpecA64.allRights]

/-- FL4's `full_endpoint` against the spec's `has_cancel_send_rights` (module docstring). -/
theorem full_endpoint_relA (c : capability.Cap) :
    ∃ o, cnode.full_endpoint c = ok o ∧
      (∀ p b, o = some (p, b) ↔ c = .Endpoint p b true true true true) ∧
      (Fl4SpecA64.hasCancelSendRights (absCapA c) ↔ o.isSome) := by
  cases c
  case Endpoint p b w r g gr =>
    cases w <;> cases r <;> cases g <;> cases gr <;>
      simp [cnode.full_endpoint, absCapA, Fl4SpecA64.hasCancelSendRights, rightsOfA_all]
  all_goals exact ⟨none, rfl, by simp, by simp [absCapA, Fl4SpecA64.hasCancelSendRights]⟩

theorem dec_cancel_errA {slbl : Fl4SpecA64.Data} {ac : Fl4SpecA64.Cap} {excaps : List Fl4SpecA64.Cap}
    {y0 y1 : Fl4SpecA64.Data} {rest : List Fl4SpecA64.Data} {σ : Fl4SpecA64.State Unit}
    {e' : Fl4SpecA64.SyscallError} (hg : Fl4SpecA64.genInvocationType slbl = .cnodeCancelBadgedSends)
    (hl : (Fl4SpecA64.lookupTargetSlot (Z := Unit) ac (Fl4SpecA64.dataToCptr y0) (Fl4SpecA64.dataToNat y1)).run σ =
      ({(.error e', σ)}, False)) :
    (Fl4SpecA64.decodeCnodeInvocation (Z := Unit) slbl (y0 :: y1 :: rest) ac excaps).run σ =
      ({(.error e', σ)}, False) := by
  rw [decode_cancelA slbl ac excaps y0 y1 rest hg]
  exact run_bind_errorA hl _

theorem dec_cancel_okA {slbl : Fl4SpecA64.Data} {ac : Fl4SpecA64.Cap} {excaps : List Fl4SpecA64.Cap}
    {y0 y1 : Fl4SpecA64.Data} {rest : List Fl4SpecA64.Data} {σ : Fl4SpecA64.State Unit}
    {d : Fl4SpecA64.CslotPtr} (hg : Fl4SpecA64.genInvocationType slbl = .cnodeCancelBadgedSends)
    (hl : (Fl4SpecA64.lookupTargetSlot (Z := Unit) ac (Fl4SpecA64.dataToCptr y0) (Fl4SpecA64.dataToNat y1)).run σ =
      ({(.ok d, σ)}, False)) :
    (Fl4SpecA64.decodeCnodeInvocation (Z := Unit) slbl (y0 :: y1 :: rest) ac excaps).run σ =
      (cancelArmA d).run σ := by
  rw [decode_cancelA slbl ac excaps y0 y1 rest hg, run_bind_okA hl]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}

variable (st T E R Bf SR) in
/-- **The outcome of a CancelBadgedSends** against a spec decode `msp` (module docstring). -/
def InvPostCA (σ : Fl4SpecA64.State Unit) (msp : Fl4SpecA64.SEMonad Unit Fl4SpecA64.CnodeInvocation) (s : S) :
    core.result.Result Unit error.Exc × S → Prop
  | (r, s') =>
    (∃ e, r = .Err e ∧ s' = s ∧ ∃ e', msp.run σ = ({(.error e', σ)}, False) ∧ SysErrRelA e e') ∨
    ∃ ep b : U64, r = .Ok () ∧
      msp.run σ = ({(.ok (.cancelBadgedSendsCall (.endpointCap (specPtr ep) b.bv Fl4SpecA64.allRights)), σ)}, False) ∧
      ∃ σ1, Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ ∃ σ',
        (.ok (), σ') ∈ ((Fl4SpecA64.invokeCnode (Z := Unit)
          (.cancelBadgedSendsCall (.endpointCap (specPtr ep) b.bv Fl4SpecA64.allRights))).run σ1).1 ∧
        EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ'

set_option maxHeartbeats 4000000 in
/-- **CNode CancelBadgedSends**, decode and invoke (x86 `cnode_cancel_refines`; module docstring). -/
theorem cnode_cancel_refinesCA (arI : machine.Arch A) {th : TypedHeapA} (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s))
    (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (hRE : EpStateRel T E R Bf (L.mem s) σ)
    (hSR : SR s σ) (hct : L.curW s ∈ T) {xt : Fl4SpecA64.Tcb}
    (hkt : σ.kheap (specPtr (L.curW s)) = some (.tcb xt)) (hrun : xt.tcbState = .running)
    (hcur : σ.curThread = specPtr (L.curW s))
    (hE : ∀ d p b, AbsSlotA th d → capA st s (cslotAddrA d) = .Endpoint p b true true true true → p ∈ E)
    (hon : ∀ p ∈ E, ∀ z, σ.kheap (specPtr p) = some (.endpoint z) → ∀ t ∈ T, specPtr t ∈ z.epQueue →
      L.mem s (affA t) = L.cpu s)
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : lbl.val = 23) (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA th cap)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (excaps : List Fl4SpecA64.Cap) :
    cnode.decode st arI s a lbl length cap buf extra ⦃ res =>
      InvPostCA st T E R Bf SR σ (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) s
        (res.1, res.2.1) ∧ res.2.2 = a ⦄ := by
  have hg : Fl4SpecA64.genInvocationType slbl = .cnodeCancelBadgedSends := by
    rw [hlbl]; simp [cnodeLabelOfA, hl]
  have hin : Fl4SpecA64.genInvocationType slbl ∈
      Fl4SpecA64.GenInvocationLabels.uptoEnum .cnodeRevoke .cnodeRotate := by rw [hg]; decide
  obtain rfl : lbl = fl4_abi.label.CNodeCancelBadgedSends := by rw [u64_eq_iffA]; simp [hl]
  unfold cnode.decode
  have n1 : ¬ fl4_abi.label.CNodeCancelBadgedSends < fl4_abi.label.CNodeRevoke := by
    have := lblA_revoke; have := lblA_cancel; scalar_tac
  have n2 : ¬ fl4_abi.label.CNodeCancelBadgedSends > fl4_abi.label.CNodeRotate := by
    have := lblA_cancel; have := lblA_rotate; scalar_tac
  rw [if_neg n1, if_neg n2]
  by_cases h2 : length < 2#u64
  · rw [if_pos h2]
    simp only [error.truncated, bind_ok]
    rw [WP.spec_ok]
    exact ⟨Or.inl ⟨_, rfl, rfl, .truncatedMessage, decode_shortA _ _ _ σ hin _ (by simp; scalar_tac), trivial⟩, rfl⟩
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
  cases r1 with
  | Err e =>
    cases e1 with
    | ok _ => exact hrel1.elim
    | error e' =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok, bind_tc_ok]
      rw [WP.spec_ok]
      exact ⟨Or.inl ⟨_, rfl, rfl, e', dec_cancel_errA hg hlt,
        hrel1⟩, rfl⟩
  | Ok dest =>
    cases e1 with
    | error _ => exact hrel1.elim
    | ok dsl =>
      obtain ⟨rfl, pd, hpd1, hpd, hcrd⟩ := hrel1
      have g1 : ¬ fl4_abi.label.CNodeCancelBadgedSends ≥ fl4_abi.label.CNodeCopy := by
        have := lblA_copy; have := lblA_cancel; scalar_tac
      have k1 : ¬ fl4_abi.label.CNodeCancelBadgedSends = fl4_abi.label.CNodeRevoke := by
        rw [u64_eq_iffA]; simp
      have k2 : ¬ fl4_abi.label.CNodeCancelBadgedSends = fl4_abi.label.CNodeDelete := by
        rw [u64_eq_iffA]; simp
      simp only [g1, k1, k2, ↓reduceIte, bind_ok]
      have hAd : AbsSlotA th dsl := ⟨pd, hpd1, Or.inl hpd⟩
      obtain ⟨ad, hcad, hgd⟩ := hR.slot_capA hpd1 hpd
      replace hcad : CapRelA (capA st s (cslotAddrA dsl)) ad := hcad
      unfold cnode.decode_cancel_badged_sends
      obtain ⟨o, ho, hoe, hos⟩ := full_endpoint_relA (capA st s (cslotAddrA dsl))
      simp only [cur_thread_ok, capA_eq, bind_ok, ho]
      have hsp := (dec_cancel_okA (excaps := excaps) (rest := rest.map UScalar.bv) hg hlt).trans (cancelArm_runA (σ := σ) dsl hgd)
      cases o with
      | none =>
        have hn : ¬ Fl4SpecA64.hasCancelSendRights ad := by
          rcases hcad.2.eq_or_pt with e | ⟨_, _, _, e⟩
          · rw [e]; intro h; have := hos.1 h; simp at this
          · rw [e]; intro h; simp [Fl4SpecA64.hasCancelSendRights] at h
        simp only [hn, ↓reduceIte] at hsp
        simp only [error.illegal, bind_ok, uncurry_apply_pair]
        rw [WP.spec_ok]
        exact ⟨Or.inl ⟨_, rfl, rfl, .illegalOperation, hsp, trivial⟩, rfl⟩
      | some pb =>
        obtain ⟨p, b⟩ := pb
        have hce := (hoe p b).1 rfl
        have hpE : p ∈ E := hE dsl p b hAd hce
        have hrA : rightsOfA true true true true = Fl4SpecA64.allRights :=
          (rightsOfA_all _ _ _ _).2 ⟨rfl, rfl, rfl, rfl⟩
        have hcad2 : absCapA (capA st s (cslotAddrA dsl)) = ad :=
          hcad.2.eq_abs fun p' asid va e => by rw [hce] at e; cases e
        have hadE : ad = .endpointCap (specPtr p) b.bv Fl4SpecA64.allRights := by
          rw [← hcad2, hce]
          show Fl4SpecA64.Cap.endpointCap _ _ _ = _
          rw [hrA]
        have hy : Fl4SpecA64.hasCancelSendRights ad := by
          rw [hadE]; rfl
        rw [if_pos hy, hadE] at hsp
        have hcode : sched.TS_RESTART.val = tsCode .restart := by unfold sched.TS_RESTART; rfl
        have hsetC : Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
            ({((), stsAct (updK σ (specPtr (L.curW s)) (.tcb { xt with tcbState := .restart }))
              (specPtr (L.curW s)))}, False) := by
          rw [hcur]; exact setThreadState_eq .restart hkt
        have hq := not_ep_queued hRE hct hkt (by rw [hrun]; decide)
        obtain ⟨s1, hs1, hR1, hS1⟩ := spec_existsA (set_thread_state_rel hO hP s σ hRE hSR hct hkt hq .restart
          (by decide) sched.TS_RESTART hcode (NoBlockE.updT hkt _ (Or.inr (Or.inl ⟨rfl,
            (by rw [hrun]; exact fun h => by cases h), Or.inl (Or.inl (by rw [hrun]; rfl))⟩))))
        simp only [hs1, bind_ok, uncurry_apply_pair]
        by_cases hb : b = 0#u64
        · subst hb
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
          rw [WP.spec_ok]
          refine ⟨Or.inr ⟨p, 0#u64, rfl, hsp, _, hsetC, _, ?_, hR1, hS1⟩, rfl⟩
          show _ ∈ ((Fl4SpecA64.invokeCnode (Z := Unit) (.cancelBadgedSendsCall
            (.endpointCap (specPtr p) 0 Fl4SpecA64.allRights))).run _).1
          rw [invokeCnode_cancel_zeroA]; rfl
        · have hbn : (b != 0#u64) = true := by simpa using hb
          have hbv : b.bv ≠ 0 := by
            intro h; apply hb; apply UScalar.eq_of_val_eq
            have := congrArg BitVec.toNat h; simpa using this
          simp only [hbn, ↓reduceIte, bind_ok, Std.bind_assoc, uncurry_apply_pair]
          have hon1 : ∀ z, (stsAct (updK σ (specPtr (L.curW s)) (.tcb { xt with tcbState := .restart }))
              (specPtr (L.curW s))).kheap (specPtr p) = some (.endpoint z) → ∀ t ∈ T, specPtr t ∈ z.epQueue →
              L.mem s1 (affA t) = L.cpu s1 := fun z hz t ht hm =>
            (hO.coreKeep _ _ _ _ hSR hS1).onCore ht (hon p hpE z (by
              rw [stsAct_kheap, updK_kheap] at hz
              by_cases hpc : specPtr p = specPtr (L.curW s)
              · rw [hpc, Function.update_self] at hz; cases hz
              · rwa [Function.update_of_ne hpc] at hz) t ht hm)
          refine WP.spec_bind (cancel_badged_rel hO hP s1 _ hR1 hS1 hpE b hon1) ?_
          rintro s2 ⟨-, σ', hm, hR2, hS2⟩
          rw [WP.spec_ok]
          refine ⟨Or.inr ⟨p, b, rfl, hsp, _, hsetC, σ', ?_, hR2, hS2⟩, rfl⟩
          rw [invokeCnode_cancel_nzA _ _ hbv]
          exact liftE_memA hm

end

end

end Fl4ProofsA64.P3
