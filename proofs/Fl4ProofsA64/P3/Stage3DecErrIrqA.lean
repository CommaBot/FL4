/-
P3 (aarch64, A64-P3 Lift 1b, rest part A): **`DecErrSpecPA` for the IRQControl cap** (the three SPI / banked issue
labels, MSI and foreign labels).

* `irqTailA`: the target part FL4's four issue paths share (`is_irq_active`, `lookup_target_slot`,
  `ensure_empty_slot`, then the continuation); **`irqTail_errA`**: an `Err` of it is either the spec's
  `fl4IrqTarget` error or the spec target succeeds and the error is the continuation's.
* **`DecErrSpecPA.irqControl`**.

Named premises: [P] `MaxSpi`, [P] `IrqPlatA`. New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrBaseA
import Fl4ProofsA64.P3.Stage3DecErrMiscA
import Fl4ProofsA64.P3.Stage3InvSpecL1CtlA
import Fl4ProofsA64.P3.VsTopPtA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- The IRQControl caps. -/
def IrqCtlCapA : capability.Cap → Prop
  | .IrqControl => True
  | _ => False

set_option maxRecDepth 8000 in
theorem labNA_irqCtlA :
    (∀ n, n < 74 → (labNA n = .spec (.genInvocationLabel .irqIssueIRQHandler) → n = 29)) ∧
    (∀ n, n < 74 → (labNA n = .spec (.archInvocationLabel .armIRQIssueIRQHandlerTrigger) → n = 65)) ∧
    (∀ n, n < 74 → (labNA n = .ext .armIRQIssueIRQHandlerTriggerCore → n = 66)) ∧
    (∀ n, n < 74 → (labNA n = .ext .armIRQIssueIRQHandlerMSI → n = 71)) := by
  decide

theorem labNA_irqCtlAtA :
    labNA 29 = .spec (.genInvocationLabel .irqIssueIRQHandler) ∧
    labNA 65 = .spec (.archInvocationLabel .armIRQIssueIRQHandlerTrigger) ∧
    labNA 66 = .ext .armIRQIssueIRQHandlerTriggerCore ∧
    labNA 71 = .ext .armIRQIssueIRQHandlerMSI := by
  decide

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

variable (st) in
/-- The target part of FL4's IRQ issue paths. -/
def irqTailA (s : S) (a : A) (irq : U64) (root : capability.Cap) (index depth : U64)
    (K : obj.Slot → Result (core.result.Result Unit error.Exc × S × A)) :
    Result (core.result.Result Unit error.Exc × S × A) := do
  let b ← interrupt.is_irq_active st s irq
  if b then ok (core.result.Result.Err (error.Exc.Sys error.SysError.RevokeFirst), s, a)
  else
    let r ← cspace.lookup_target_slot st s root index depth
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ← cdt.ensure_empty_slot st s val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ => K val
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame error.Exc) residual
        ok (r2, s, a)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame error.Exc) residual
      ok (r1, s, a)

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a a' : A} {s' : S} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 4000000 in
/-- **An `Err` of the shared target part** (module docstring). -/
theorem irqTail_errA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {excaps : List (Cap × CslotPtr)}
    (hx : ExtraOKA Z.th (L.mem s) extra excaps) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    {root : capability.Cap} (he : interrupt.extra0 st s extra = ok (some root))
    {irq index depth : U64} (hirq : irq.val < 5376)
    {K : obj.Slot → Result (core.result.Result Unit error.Exc × S × A)} {x : error.Exc}
    (hd : irqTailA st s a irq root index depth K = ok (.Err x, s', a')) :
    ∃ cp sl0 erest, excaps = (cp, sl0) :: erest ∧
      ((∃ e', (fl4IrqTarget (Z := Unit) (BitVec.ofNat 13 irq.val) cp index.bv depth.bv).run σ =
            ({(.error e', σ)}, False) ∧ SysErrRelA x e') ∨
        (∃ sd dest, (fl4IrqTarget (Z := Unit) (BitVec.ofNat 13 irq.val) cp index.bv depth.bv).run σ =
            ({(.ok sd, σ)}, False) ∧ K dest = ok (.Err x, s', a'))) := by
  obtain ⟨hn0, hroot⟩ := extra0_exA he
  obtain ⟨cp, sl0, erest, hexc, hsl0, hab0, hrel0⟩ := exCap0A hx (exAtA_idx0 extra) hn0
  refine ⟨cp, sl0, erest, hexc, ?_⟩
  have hrelR : CapRelA root cp := by rw [hroot]; rw [capAtA_eq] at hrel0; exact hrel0
  have hv : CapValidA Z.th root := by
    have h := J.j.1.cv (exAtA extra 0) (by rw [← hsl0]; exact hab0.isSlot J.j.1.place)
    rw [capAtA_eq] at h
    rw [hroot]; exact h
  have errOf : ∀ {y : error.Exc},
      (ok (core.result.Result.Err y, s, a) : Result (core.result.Result Unit error.Exc × S × A)) =
        ok (.Err x, s', a') → x = y := by
    intro y h
    have := (Prod.mk.inj (okinj h)).1
    injection this with h'
    exact h'.symm
  unfold irqTailA at hd
  obtain ⟨b, hb, hd⟩ := bind_eq_ok hd
  have hact : isIrqActive (Z := Unit) (BitVec.ofNat 13 irq.val) σ = ({(b, σ)}, False) :=
    (post_of_okA (irqActive_refinesA (st := st) (s := s) (irq := irq) J.j.1.irq hirq) hb :)
  cases b
  case true =>
    simp only [↓reduceIte] at hd
    refine Or.inl ⟨.revokeFirst, ?_, by rw [errOf hd]; trivial⟩
    unfold fl4IrqTarget
    rw [run_bind_okD (run_liftEA hact)]
    simp only [Fl4Spec.NonDetE.whenE, ↓reduceIte, Fl4Spec.NonDetE.throwError, ndE_throw_bindD]
    rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at hd
  obtain ⟨r, hr, hd⟩ := bind_eq_ok hd
  have hr' := hr
  unfold cspace.lookup_target_slot at hr'
  have hl := lookup_slot_for_cnode_op_refinesA (L := L) Z.th s σ J.j.1.st J.j.1.cv false root cp hrelR hv index depth
  obtain ⟨e1, he1, hrel⟩ := post_of_okA hl hr'
  have hlt : (lookupTargetSlot (Z := Unit) cp (dataToCptr index.bv) (unat depth.bv)).run σ = ({(e1, σ)}, False) := he1
  have pre : ∀ {β : Type} (f : CslotPtr → SEMonad Unit β),
      (do
        let irqActive ← Fl4Spec.NonDetE.liftE <| isIrqActive (Z := Unit) (BitVec.ofNat 13 irq.val)
        Fl4Spec.NonDetE.whenE irqActive <| Fl4Spec.NonDetE.throwError SyscallError.revokeFirst
        let destSlot ← lookupTargetSlot cp (dataToCptr index.bv) (unat depth.bv)
        f destSlot).run σ = ((lookupTargetSlot (Z := Unit) cp (dataToCptr index.bv) (unat depth.bv)) >>= f).run σ := by
    intro β f
    rw [run_bind_okD (run_liftEA hact)]
    simp only [Fl4Spec.NonDetE.whenE, Bool.false_eq_true, ↓reduceIte, ndE_pure_bindD]
  cases r with
  | Err y =>
    cases e1 with
    | ok _ => exact hrel.elim
    | error e' =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        bind_ok, Aeneas.Std.bind_tc_ok] at hd
      try simp only [bind_ok] at hd
      refine Or.inl ⟨e', ?_, by rw [errOf hd]; exact hrel⟩
      unfold fl4IrqTarget
      rw [pre]
      exact run_bind_errorD hlt _
  | Ok dest =>
    cases e1 with
    | error _ => exact hrel.elim
    | ok dsl =>
      obtain ⟨hdst, pd, hpd1, hpd, -⟩ := hrel
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hd
      obtain ⟨r1, hr1, hd⟩ := bind_eq_ok hd
      obtain ⟨ad, hcad, hgd⟩ := J.j.1.st.slot_capA hpd1 hpd
      replace hcad : CapRelA (capA st s (cslotAddrA dsl)) ad := hcad
      have hee := ensureEmpty_runA dsl σ hgd
      have hr1' := hr1
      unfold cdt.ensure_empty_slot at hr1'
      rw [capA_eq, bind_ok] at hr1'
      rw [← hdst] at hcad
      obtain ⟨b, hbn, h⟩ := bind_eq_ok hr1'
      have hnull : ad = .nullCap ↔ b = true := by
        obtain ⟨wf, hc⟩ := hcad
        generalize capA st s dest = c at hbn wf hc
        unfold capability.Cap.is_null at hbn
        cases c
        case Null =>
          have : ad = .nullCap := hc.symm
          have e : true = b := okinj (show ok true = ok b from hbn)
          exact ⟨fun _ => e.symm, fun _ => this⟩
        all_goals
          have e : false = b := okinj (show ok false = ok b from hbn)
          rw [← e]
          refine ⟨fun hn => ?_, fun hf => (Bool.false_ne_true hf).elim⟩
          subst hn
          first | exact wf.elim | (simp [CapEqA, absCapA] at hc)
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        have er1 := (okinj h).symm
        subst er1
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok, Aeneas.Std.bind_tc_ok] at hd
        try simp only [bind_ok] at hd
        rw [if_neg (fun hn => Bool.false_ne_true (hnull.1 hn))] at hee
        refine Or.inl ⟨.deleteFirst, ?_, by rw [errOf hd]; trivial⟩
        unfold fl4IrqTarget
        rw [pre, run_bind_okD hlt]
        exact run_bind_errorD hee _
      · simp only [↓reduceIte] at h
        have er1 := (okinj h).symm
        subst er1
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hd
        rw [if_pos (hnull.2 rfl)] at hee
        refine Or.inr ⟨dsl, dest, ?_, hd⟩
        unfold fl4IrqTarget
        rw [pre, run_bind_okD hlt, run_bind_okD hee]
        rfl

/-- The spec issue decode's `Err` cases (the argument values named). -/
theorem issueSpec_errA {σ : State Unit} (kind : Nat) (args : List Data) (src : CslotPtr) (cps : List Cap)
    {cnode : Cap} {irqW index depth cpu : Data} {e' : SyscallError}
    (hlen : args.length ≥ (if kind = 0 then 3 else if kind = 2 then 5 else 4) ∧ cps.length ≥ 1)
    (hcn : cps[0]? = some cnode) (hw : args[0]? = some irqW)
    (hindex : (if kind = 0 then args[1]? else args[2]?) = some index)
    (hdepth : the (if kind = 0 then args[2]? else if kind = 2 then some (Fl4SpecA64.the args[3]? &&& 0xff) else args[3]?) = depth)
    (hcpu : (if kind = 2 then Fl4SpecA64.the args[4]? else 0) = cpu)
    (h : (irqW > fl4A64Platform.maxSpi ∧ e' = .rangeError 0 fl4A64Platform.maxSpi) ∨
      (¬ irqW > fl4A64Platform.maxSpi ∧
        ((kind = 2 ∧ cpu.toNat ≥ fl4A64Platform.numNodes ∧ e' = .invalidArgument 4) ∨
          (¬ (kind = 2 ∧ cpu.toNat ≥ fl4A64Platform.numNodes) ∧
            ((kind = 1 ∧ irqW < 32 ∧ e' = .illegalOperation) ∨
              (¬ (kind = 1 ∧ irqW < 32) ∧
                (fl4IrqTarget (Z := Unit) (ucast irqLen (fl4IrqOf irqW cpu)) cnode index depth).run σ =
                  ({(.error e', σ)}, False))))))) :
    (decodeFl4IrqIssue (Z := Unit) kind args src cps).run σ = ({(.error e', σ)}, False) := by
  have hdepth' : (if kind = 0 then Fl4SpecA64.the args[2]? else if kind = 2 then Fl4SpecA64.the args[3]? &&& 0xff else Fl4SpecA64.the args[3]?) =
      depth := by
    rw [← hdepth]
    split
    · rfl
    split <;> rfl
  have hindex' : (if kind = 0 then Fl4SpecA64.the args[1]? else Fl4SpecA64.the args[2]?) = index := by
    split at hindex <;> rename_i hk <;> simp [hk, hindex, the]
  have e0 : Fl4SpecA64.the args[0]? = irqW := by rw [hw]; rfl
  have ec : Fl4SpecA64.the cps[0]? = cnode := by rw [hcn]; rfl
  unfold decodeFl4IrqIssue
  dsimp only
  rw [if_pos hlen]
  simp only [Fl4Spec.NonDetE.whenE]
  simp only [e0, ec, hdepth', hindex', hcpu]
  rcases h with ⟨h1, rfl⟩ | ⟨h1, ⟨h2, h3, rfl⟩ | ⟨h2, ⟨h3, h4, rfl⟩ | ⟨h3, h4⟩⟩⟩
  · simp only [if_pos h1, Fl4Spec.NonDetE.throwError, ndE_throw_bindD]; rfl
  · simp only [if_neg h1, if_pos (And.intro h2 h3), ndE_pure_bindD,
      Fl4Spec.NonDetE.throwError, ndE_throw_bindD]; rfl
  · simp only [if_neg h1, if_neg h2, if_pos (And.intro h3 h4), ndE_pure_bindD,
      Fl4Spec.NonDetE.throwError, ndE_throw_bindD]; rfl
  · simp only [if_neg h1, if_neg h2, if_neg h3, ndE_pure_bindD]
    exact run_bind_errorD h4 _

set_option maxHeartbeats 8000000 in
/-- **`DecErrSpecPA` for the IRQControl cap** (module docstring). -/
theorem DecErrSpecPA.irqControl {ar : machine.Arch A} (hM : MaxSpi ar) (hP : IrqPlatA st ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {calling blocking donate : Bool} {cptr : U64} :
    DecErrSpecPA st ar Z.th s a σ calling blocking donate cptr IrqCtlCapA := by
  intro info buf r1 e x s' a' mi sl c excaps buffer args einfo ebuf elr eex hd hne hPc hlab hsl hcr hok hab hbv
    gmi ggc glb gex gmrs
  obtain ⟨-, argsU, hargsE, hlen, hargs⟩ := J.argsLabA einfo hbv gmi gmrs
  subst hargsE
  obtain ⟨_, _, _, _, _, _, Q⟩ := J.siteA einfo ebuf elr eex
  have hext : ∀ x ∈ e.val, x ≠ 0#u64 → x ∈ OS := Q.hext
  have hcap : capA st s r1.slot = .IrqControl := by
    revert hPc
    cases capA st s r1.slot <;> intro hPc <;> first | rfl | exact hPc.elim
  rw [hcap] at hd hcr
  have hc2 : c = .irqControlCap := hcr.2.symm
  have run_dec : fl4DecodeInvocation (Z := Unit) calling false mi.miLabel (argsU.map UScalar.bv)
      (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer =
      Fl4Spec.NonDetE.liftME Fl4Invocation.invokeIRQControl
        (decodeFl4IrqControl (fl4LabelOf info.label.bv) (argsU.map UScalar.bv) sl (excaps.map Prod.fst)) := by
    rw [hc2, hlab]; rfl
  have wrap : ∀ (e' : SyscallError), SysErrRelA x e' →
      (decodeFl4IrqControl (Z := Unit) (fl4LabelOf info.label.bv) (argsU.map UScalar.bv) sl
        (excaps.map Prod.fst)).run σ = ({(.error e', σ)}, False) →
      ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧
        (.error e'', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel (argsU.map UScalar.bv)
          (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := by
    intro e' hrel hm
    rw [run_dec]
    exact decErr_ofA (Or.inl hrel) (run_liftME_errA hm)
  have errOf : ∀ {y : error.Exc} {s1 : S} {a1 : A},
      (ok (core.result.Result.Err y, s1, a1) : Result (core.result.Result Unit error.Exc × S × A)) =
        ok (.Err x, s', a') → x = y := by
    intro y s1 a1 h
    have := (Prod.mk.inj (okinj h)).1
    injection this with h'
    exact h'.symm
  have noOk : ∀ {s1 : S} {a1 : A},
      (ok (core.result.Result.Ok (), s1, a1) : Result (core.result.Result Unit error.Exc × S × A)) ≠
        ok (.Err x, s', a') := by
    intro s1 a1 h
    cases (Prod.mk.inj (okinj h)).1
  have lenN : (argsU.map UScalar.bv).length = (msgLenA info buf).val := by simp [hlen]
  have argAt : ∀ (i : U64) (v : U64), i.val < argsU.length → msg.syscall_arg st s (L.curW s) buf i = ok v →
      (argsU.map UScalar.bv)[i.val]? = some v.bv := by
    intro i v hi h
    have hg : argsU[i.val]? = some argsU[i.val] := List.getElem?_eq_getElem hi
    have := okinj ((hargs i _ hg).symm.trans h)
    rw [List.getElem?_map, hg, this]; rfl
  have noEx : interrupt.extra0 st s e = ok none → excaps.map Prod.fst = [] := by
    intro h
    obtain ⟨-, hs, hz⟩ := hok
    cases excaps with
    | nil => rfl
    | cons y rest =>
      obtain ⟨hne0, -⟩ := srcOK_factsA J.j.1.place (hs 0 (by simp))
      unfold interrupt.extra0 at h
      rw [exAtA_idx0, bind_ok] at h
      simp only [obj.Slot.is_null, hne0, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, capA_eq] at h
      cases okinj h
  unfold syscall.decode_invocation at hd
  simp only [cur_thread_ok, bind_ok] at hd
  unfold interrupt.decode_irq_control at hd
  by_cases hMsi : info.label = fl4_abi.label.ARMIRQIssueIRQHandlerMSI
  · rw [if_pos hMsi] at hd
    have hl : fl4LabelOf info.label.bv = .ext .armIRQIssueIRQHandlerMSI := by
      rw [fl4LabelOf_bvA, hMsi, Fl4ProofsA64.P0.Consts.fl4_abi.label.ARMIRQIssueIRQHandlerMSI.val_eq]; exact labNA_irqCtlAtA.2.2.2
    have dm : decodeFl4IrqControl (Z := Unit) (fl4LabelOf info.label.bv) (argsU.map UScalar.bv) sl
        (excaps.map Prod.fst) = decodeFl4IrqMsi (argsU.map UScalar.bv) sl (excaps.map Prod.fst) := by
      rw [hl]; rfl
    rw [dm] at wrap
    unfold interrupt.decode_irq_control_msi at hd
    simp only [cur_thread_ok, bind_ok] at hd
    obtain ⟨o, ho, hd⟩ := bind_eq_ok hd
    have trunc : x = .Sys .TruncatedMessage →
        ¬ ((argsU.map UScalar.bv).length ≥ 6 ∧ (excaps.map Prod.fst).length ≥ 1) →
        ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧
          (.error e'', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel (argsU.map UScalar.bv)
            (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := by
      intro hx hn
      refine wrap .truncatedMessage (by rw [hx]; trivial) ?_
      unfold decodeFl4IrqMsi
      rw [if_neg hn]; rfl
    cases o with
    | none =>
      simp only [error.truncated, bind_ok] at hd
      exact trunc (errOf hd) (by rw [noEx ho]; simp)
    | some root =>
      dsimp only at hd
      by_cases hlen6 : msgLenA info buf ≥ 6#u64
      swap
      · rw [if_neg hlen6] at hd
        simp only [error.truncated, bind_ok] at hd
        refine trunc (errOf hd) (fun h => hlen6 ?_)
        have := h.1
        rw [lenN] at this
        show (6#u64 : U64) ≤ _
        rw [UScalar.le_equiv]; simpa using this
      rw [if_pos hlen6] at hd
      have h6 : 6 ≤ argsU.length := by
        have : (6#u64 : U64).val ≤ (msgLenA info buf).val := by scalar_tac
        rw [← hlen]; simpa using this
      obtain ⟨y0, y1, y2, y3, y4, y5, rest, rfl⟩ : ∃ y0 y1 y2 y3 y4 y5 rest,
          argsU = y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: rest := by
        match argsU, h6 with
        | y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: rest, _ => exact ⟨y0, y1, y2, y3, y4, y5, rest, rfl⟩
      rw [show msg.syscall_arg st s (L.curW s) buf 0#u64 = ok y0 from hargs 0#u64 y0 rfl,
        show msg.syscall_arg st s (L.curW s) buf 1#u64 = ok y1 from hargs 1#u64 y1 rfl,
        show msg.syscall_arg st s (L.curW s) buf 2#u64 = ok y2 from hargs 2#u64 y2 rfl,
        show msg.syscall_arg st s (L.curW s) buf 3#u64 = ok y3 from hargs 3#u64 y3 rfl,
        show msg.syscall_arg st s (L.curW s) buf 4#u64 = ok y4 from hargs 4#u64 y4 rfl,
        show msg.syscall_arg st s (L.curW s) buf 5#u64 = ok y5 from hargs 5#u64 y5 rfl] at hd
      simp only [bind_ok, lift] at hd
      obtain ⟨cp0, sl0, erest, hexc, -⟩ := exCap0A hok (exAtA_idx0 e) (extra0_exA ho).1
      have hcond : ((y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: rest).map UScalar.bv).length ≥ 6 ∧
          (excaps.map Prod.fst).length ≥ 1 := ⟨by simp, by rw [hexc]; simp⟩
      have body : ∀ (e' : SyscallError), SysErrRelA x e' →
          (do
            Fl4Spec.NonDetE.whenE (y0.bv ≥ fl4NumLpis) <|
              Fl4Spec.NonDetE.throwError (.rangeError 0 (fl4NumLpis - 1))
            Fl4Spec.NonDetE.whenE (y5.bv.toNat ≥ fl4A64Platform.numNodes) <|
              Fl4Spec.NonDetE.throwError (.invalidArgument 5)
            let dest ← fl4IrqTarget (Z := Unit) (ucast irqLen (fl4LpiBase + y0.bv)) cp0 y3.bv (y4.bv &&& 0xff)
            let answer ← Fl4Spec.NonDetE.liftE <| Fl4Spec.NonDet.select (Set.univ : Set Fl4MsiAnswer)
            match answer with
            | .ok => Fl4Spec.NonDetE.returnOk (Fl4IrqControlInvocation.msi (ucast irqLen (fl4LpiBase + y0.bv)) dest sl
                y1.bv y2.bv y5.bv)
            | .badDevice => Fl4Spec.NonDetE.throwError (.invalidArgument 1)
            | .badEvent => Fl4Spec.NonDetE.throwError (.invalidArgument 2)
            | .refused => Fl4Spec.NonDetE.throwError .illegalOperation : SEMonad Unit _).run σ =
              ({(.error e', σ)}, False) →
          ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧
            (.error e'', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel
              ((y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: rest).map UScalar.bv)
              (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := by
        intro e' hrel hm
        refine wrap e' hrel ?_
        unfold decodeFl4IrqMsi
        rw [if_pos hcond]
        simp only [hexc, List.map_cons, the, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        exact hm
      by_cases hn : y0 ≥ layout.irq.NUM_LPIS
      · rw [if_pos hn] at hd
        obtain ⟨i1, hi1, hd⟩ := bind_eq_ok hd
        simp only [error.range, bind_ok] at hd
        have e1 : fl4NumLpis - 1 = i1.bv := by
          have : layout.irq.NUM_LPIS - 1#u64 = ok 255#u64 := by
            simp only [layout.irq.NUM_LPIS]; rfl
          rw [okinj (hi1.symm.trans this)]; decide
        have hn' : y0.bv ≥ fl4NumLpis := by
          have : (256#u64 : U64).val ≤ y0.val := by
            simp only [layout.irq.NUM_LPIS] at hn; scalar_tac
          show fl4NumLpis ≤ y0.bv
          exact BitVec.le_def.2 this
        refine body (.rangeError 0 (fl4NumLpis - 1)) (by rw [errOf hd]; exact ⟨rfl, e1⟩) ?_
        simp only [Fl4Spec.NonDetE.whenE, if_pos hn', Fl4Spec.NonDetE.throwError, ndE_throw_bindD]
        rfl
      rw [if_neg hn] at hd
      have hn' : ¬ y0.bv ≥ fl4NumLpis := by
        intro h
        apply hn
        have := BitVec.le_def.1 h
        show layout.irq.NUM_LPIS ≤ y0
        rw [UScalar.le_equiv]; simp only [layout.irq.NUM_LPIS]; exact this
      obtain ⟨nodes, hks, hd⟩ := bind_eq_ok hd
      have hnodes := hP.nodes s nodes hks
      by_cases hcpu : y5 ≥ nodes
      · rw [if_pos hcpu] at hd
        have hc' : y5.bv.toNat ≥ fl4A64Platform.numNodes := by
          rw [← hnodes]; show nodes.val ≤ y5.val; scalar_tac
        refine body (.invalidArgument 5) (by rw [errOf hd]; rfl) ?_
        simp only [Fl4Spec.NonDetE.whenE, if_neg hn', if_pos hc', ndE_pure_bindD, Fl4Spec.NonDetE.throwError,
          ndE_throw_bindD]
        rfl
      rw [if_neg hcpu] at hd
      have hc' : ¬ y5.bv.toNat ≥ fl4A64Platform.numNodes := by
        rw [← hnodes]; intro h; apply hcpu; show nodes ≤ y5
        rw [UScalar.le_equiv]; exact h
      obtain ⟨base, hbase, hd⟩ := bind_eq_ok hd
      obtain ⟨irq, hirq, hd⟩ := bind_eq_ok hd
      have hlt := irqOfLpi_ltA hn hbase hirq
      have hbv : irq.bv = fl4LpiBase + y0.bv := by
        have eb : base = 5120#u64 :=
          post_of_okA (P := fun v : U64 => v = 5120#u64) Fl4ProofsA64.P0.Consts.layout.irq.LPI_BASE.spec hbase
        have hn256 : y0.val < 256 := by
          simp only [layout.irq.NUM_LPIS, ge_iff_le, not_le] at hn; scalar_tac
        subst eb
        have hv := post_of_okA (P := fun v : U64 => v.val = (5120#u64 : U64).val + y0.val)
          (U64.add_spec (x := 5120#u64) (y := y0) (by scalar_tac)) hirq
        apply BitVec.eq_of_toNat_eq
        have h5 : fl4LpiBase.toNat = 5120 := by decide
        rw [BitVec.toNat_add, h5]
        change irq.val = (5120 + y0.val) % 2 ^ 64
        rw [hv, Nat.mod_eq_of_lt (by omega)]
        rfl
      have hu := ucast_irqA hbv
      have hdep : y4.bv &&& 0xff = (y4 &&& 255#u64).bv := rfl
      rcases irqTail_errA (K := fun val => do
          let (i3, a1) ← ar.msi_map a irq y1 y2 y5
          match i3 with
          | 0#uscalar =>
            let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
            let (s2, a2) ← interrupt.invoke_irq_control st ar s1 a1 irq val _
            ok (core.result.Result.Ok (), s2, a2)
          | 2#uscalar =>
            ok (core.result.Result.Err (error.Exc.Sys (error.SysError.InvalidArgument 1#u64)), s, a1)
          | 3#uscalar =>
            ok (core.result.Result.Err (error.Exc.Sys (error.SysError.InvalidArgument 2#u64)), s, a1)
          | _ =>
            let r2 ← error.illegal Unit
            ok (r2, s, a1)) J hok hext ho hlt hd with ⟨cp, sl1, er1, hexc', h⟩
      have ecp : cp = cp0 := by
        rw [hexc] at hexc'; injection hexc' with h1 _; injection h1 with h1 _; exact h1.symm
      subst ecp
      rcases h with ⟨e', hrun, hrel⟩ | ⟨sd, dest, hrun, hK⟩
      · refine body e' hrel ?_
        simp only [Fl4Spec.NonDetE.whenE, if_neg hn', if_neg hc', ndE_pure_bindD]
        rw [hu, hdep]
        exact run_bind_errorD hrun _
      obtain ⟨⟨code, a1⟩, -, hK⟩ := bind_eq_ok hK
      simp only [uncurry_apply_pair] at hK
      have pick : ∀ (ans : Fl4MsiAnswer) (e' : SyscallError), SysErrRelA x e' →
          (match ans with
            | .ok => False
            | .badDevice => e' = .invalidArgument 1
            | .badEvent => e' = .invalidArgument 2
            | .refused => e' = .illegalOperation) →
          ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧
            (.error e'', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel
              ((y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: rest).map UScalar.bv)
              (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := by
        intro ans e' hrel hans
        obtain ⟨e2, hx2⟩ := sys_of_vsErrRelA (Or.inl hrel)
        refine ⟨e2, e', hx2, Or.inl hrel, ?_⟩
        rw [run_dec, dm]
        unfold Fl4Spec.NonDetE.liftME
        rw [ExceptT.run_bind]
        refine mem_bindA.2 ⟨(.error e', σ), ?_, rfl⟩
        unfold decodeFl4IrqMsi
        rw [if_pos hcond]
        simp only [hexc, List.map_cons, the, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          Fl4Spec.NonDetE.whenE, if_neg hn', if_neg hc', ndE_pure_bindD]
        rw [hu, hdep, run_bind_okD hrun, ExceptT.run_bind]
        refine mem_bindA.2 ⟨(.ok ans, σ), (by
          unfold Fl4Spec.NonDetE.liftE
          rw [ExceptT.run_lift]
          exact ⟨(ans, σ), ⟨Set.mem_univ _, rfl⟩, rfl⟩), ?_⟩
        cases ans <;> first | exact hans.elim | (subst hans; exact Set.mem_singleton _)
      split at hK
      · obtain ⟨s1, -, hK⟩ := bind_eq_ok hK
        obtain ⟨⟨s2, a2⟩, -, hK⟩ := bind_eq_ok hK
        exact absurd hK noOk
      · exact pick .badDevice (.invalidArgument 1) (by rw [errOf hK]; rfl) rfl
      · exact pick .badEvent (.invalidArgument 2) (by rw [errOf hK]; rfl) rfl
      · simp only [error.illegal, bind_ok] at hK
        exact pick .refused .illegalOperation (by rw [errOf hK]; trivial) rfl
  rw [if_neg hMsi] at hd
  simp only [cur_thread_ok, bind_ok] at hd
  -- the three SPI / banked labels, uniformly in `kind`
  have kinds : ∀ (kind : Nat), kind < 3 →
      fl4LabelOf info.label.bv = labNA (if kind = 0 then 29 else if kind = 1 then 65 else 66) →
      decodeFl4IrqControl (Z := Unit) (fl4LabelOf info.label.bv) (argsU.map UScalar.bv) sl (excaps.map Prod.fst) =
        decodeFl4IrqIssue kind (argsU.map UScalar.bv) sl (excaps.map Prod.fst) := by
    intro kind hk h
    rw [h]
    match kind, hk with
    | 0, _ => simp only [↓reduceIte]; rw [labNA_irqCtlAtA.1]; rfl
    | 1, _ => simp only [Nat.one_ne_zero, ↓reduceIte]; rw [labNA_irqCtlAtA.2.1]; rfl
    | 2, _ => simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [labNA_irqCtlAtA.2.2.1]; rfl
  have n1 : fl4_abi.label.IRQIssueIRQHandler ≠ fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore := by
    intro h; have := congrArg UScalar.val h; simp at this
  have n2 : fl4_abi.label.ARMIRQIssueIRQHandlerTrigger ≠ fl4_abi.label.IRQIssueIRQHandler := by
    intro h; have := congrArg UScalar.val h; simp at this
  have n3 : fl4_abi.label.ARMIRQIssueIRQHandlerTrigger ≠ fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore := by
    intro h; have := congrArg UScalar.val h; simp at this
  have n4 : fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore ≠ fl4_abi.label.IRQIssueIRQHandler := n1.symm
  by_cases hP0 : info.label = fl4_abi.label.IRQIssueIRQHandler
  · simp only [hP0, n1, ↓reduceIte] at hd
    have hl : fl4LabelOf info.label.bv = labNA 29 := by
      rw [fl4LabelOf_bvA, hP0, Fl4ProofsA64.P0.Consts.fl4_abi.label.IRQIssueIRQHandler.val_eq]
    have dm := kinds 0 (by omega) (by simpa using hl)
    rw [dm] at wrap
    simp only [bind_ok] at hd
    obtain ⟨o, ho, hd⟩ := bind_eq_ok hd
    have trunc : x = .Sys .TruncatedMessage →
        ¬ ((argsU.map UScalar.bv).length ≥ 3 ∧ (excaps.map Prod.fst).length ≥ 1) →
        ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧
          (.error e'', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel (argsU.map UScalar.bv)
            (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := by
      intro hx hn
      refine wrap .truncatedMessage (by rw [hx]; trivial) ?_
      unfold decodeFl4IrqIssue
      dsimp only
      rw [if_neg (by simpa using hn)]; rfl
    cases o with
    | none =>
      simp only [error.truncated, bind_ok] at hd
      exact trunc (errOf hd) (by rw [noEx ho]; simp)
    | some root =>
      dsimp only at hd
      by_cases hlenN : msgLenA info buf ≥ 3#u64
      swap
      · rw [if_neg hlenN] at hd
        simp only [error.truncated, bind_ok] at hd
        refine trunc (errOf hd) (fun h => hlenN ?_)
        have := h.1
        rw [lenN] at this
        show (3#u64 : U64) ≤ _
        rw [UScalar.le_equiv]; simpa using this
      rw [if_pos hlenN] at hd
      have hk : 3 ≤ argsU.length := by
        have : (3#u64 : U64).val ≤ (msgLenA info buf).val := by scalar_tac
        rw [← hlen]; simpa using this
      obtain ⟨y0, y1, y2, rest, rfl⟩ : ∃ y0 y1 y2 rest, argsU = y0 :: y1 :: y2 :: rest := by
        match argsU, hk with
        | y0 :: y1 :: y2 :: rest, _ => exact ⟨y0, y1, y2, rest, rfl⟩
      simp only [show msg.syscall_arg st s (L.curW s) buf 0#u64 = ok y0 from hargs 0#u64 y0 rfl,
        show msg.syscall_arg st s (L.curW s) buf 1#u64 = ok y1 from hargs 1#u64 y1 rfl,
        show msg.syscall_arg st s (L.curW s) buf 2#u64 = ok y2 from hargs 2#u64 y2 rfl,
        bind_ok] at hd
      obtain ⟨cp, sl0, erest, hexc, -⟩ := exCap0A hok (exAtA_idx0 e) (extra0_exA ho).1
      have go : ∀ (e' : SyscallError), SysErrRelA x e' →
          ((y0.bv > fl4A64Platform.maxSpi ∧ e' = .rangeError 0 fl4A64Platform.maxSpi) ∨
            (¬ y0.bv > fl4A64Platform.maxSpi ∧
              ((0 = 2 ∧ (0#u64).bv.toNat ≥ fl4A64Platform.numNodes ∧ e' = .invalidArgument 4) ∨
                (¬ (0 = 2 ∧ (0#u64).bv.toNat ≥ fl4A64Platform.numNodes) ∧
                  ((0 = 1 ∧ y0.bv < 32 ∧ e' = .illegalOperation) ∨
                    (¬ (0 = 1 ∧ y0.bv < 32) ∧
                      (fl4IrqTarget (Z := Unit) (ucast irqLen (fl4IrqOf y0.bv (0#u64).bv)) cp (y1).bv
                        (y2).bv).run σ = ({(.error e', σ)}, False))))))) →
          ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧
            (.error e'', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel
              ((y0 :: y1 :: y2 :: rest).map UScalar.bv)
              (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := by
        intro e' hrel h
        refine wrap e' hrel (issueSpec_errA 0 _ _ _ (cnode := cp) (irqW := y0.bv) (index := (y1).bv)
          (depth := (y2).bv) (cpu := (0#u64).bv) ⟨by simp, by rw [hexc]; simp⟩ (by rw [hexc]; rfl) rfl rfl rfl rfl h)
      obtain ⟨max, hm, hd⟩ := bind_eq_ok hd
      have hmx : max.bv = fl4A64Platform.maxSpi :=
        post_of_okA (P := fun m : U64 => m.bv = fl4A64Platform.maxSpi) (hP.maxSpi a) hm
      by_cases hi : y0 > max
      · rw [if_pos hi] at hd
        simp only [error.range, bind_ok] at hd
        have hgt : y0.bv > fl4A64Platform.maxSpi := by
          rw [← hmx]
          show max.bv < y0.bv
          have : max.val < y0.val := by scalar_tac
          exact BitVec.lt_def.2 this
        exact go (.rangeError 0 fl4A64Platform.maxSpi) (by rw [errOf hd]; exact ⟨rfl, hmx.symm⟩) (Or.inl ⟨hgt, rfl⟩)
      rw [if_neg hi] at hd
      have hmax : ¬ y0.bv > fl4A64Platform.maxSpi := not_gt_bvA hmx hi
      have hle : y0.val ≤ 1019 := le1019_of hi (post_of_okA (P := fun m : U64 => m.val ≤ 1019) (hM a) hm)
      have hnc : ¬ (0 = 2 ∧ (0#u64 : U64).bv.toNat ≥ fl4A64Platform.numNodes) := fun h => by omega
      have hns : ¬ (0 = 1 ∧ y0.bv < 32) := fun h => by omega
      obtain ⟨irq, hnum, hd⟩ := bind_eq_ok hd
      have hu := ucast_irqA (post_of_okA (P := fun i : U64 => i.bv = fl4IrqOf y0.bv (0#u64).bv)
        (layout.irq.of.bvA (0#u64) hle) hnum)
      obtain ⟨cp', sl1, er1, hexc', h⟩ := irqTail_errA J hok hext ho (irqOf_ltA hM hm hi hnum) hd
      have ecp : cp' = cp := by
        rw [hexc] at hexc'; injection hexc' with h1 _; injection h1 with h1 _; exact h1.symm
      subst ecp
      rcases h with ⟨e', hrun, hrel⟩ | ⟨sd, dest, -, hK⟩
      · exact go e' hrel (Or.inr ⟨hmax, Or.inr ⟨hnc, Or.inr ⟨hns, by rw [hu]; exact hrun⟩⟩⟩)
      first
        | exact absurd hK noOk
        | (obtain ⟨p1, -, hK⟩ := bind_eq_ok hK
           try cases p1
           first
             | exact absurd hK noOk
             | (obtain ⟨p2, -, hK⟩ := bind_eq_ok hK
                try cases p2
                first
                  | exact absurd hK noOk
                  | (obtain ⟨p3, -, hK⟩ := bind_eq_ok hK
                     try cases p3
                     exact absurd hK noOk)))
  rw [if_neg hP0] at hd
  by_cases hC : info.label = fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore
  · simp only [hC, n4, ↓reduceIte] at hd
    have hl : fl4LabelOf info.label.bv = labNA 66 := by
      rw [fl4LabelOf_bvA, hC, Fl4ProofsA64.P0.Consts.fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore.val_eq]
    have dm := kinds 2 (by omega) (by simpa using hl)
    rw [dm] at wrap
    simp only [bind_ok] at hd
    obtain ⟨o, ho, hd⟩ := bind_eq_ok hd
    have trunc : x = .Sys .TruncatedMessage →
        ¬ ((argsU.map UScalar.bv).length ≥ 5 ∧ (excaps.map Prod.fst).length ≥ 1) →
        ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧
          (.error e'', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel (argsU.map UScalar.bv)
            (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := by
      intro hx hn
      refine wrap .truncatedMessage (by rw [hx]; trivial) ?_
      unfold decodeFl4IrqIssue
      dsimp only
      rw [if_neg (by simpa using hn)]; rfl
    cases o with
    | none =>
      simp only [error.truncated, bind_ok] at hd
      exact trunc (errOf hd) (by rw [noEx ho]; simp)
    | some root =>
      dsimp only at hd
      by_cases hlenN : msgLenA info buf ≥ 5#u64
      swap
      · rw [if_neg hlenN] at hd
        simp only [error.truncated, bind_ok] at hd
        refine trunc (errOf hd) (fun h => hlenN ?_)
        have := h.1
        rw [lenN] at this
        show (5#u64 : U64) ≤ _
        rw [UScalar.le_equiv]; simpa using this
      rw [if_pos hlenN] at hd
      have hk : 5 ≤ argsU.length := by
        have : (5#u64 : U64).val ≤ (msgLenA info buf).val := by scalar_tac
        rw [← hlen]; simpa using this
      obtain ⟨y0, y1, y2, y3, y4, rest, rfl⟩ : ∃ y0 y1 y2 y3 y4 rest, argsU = y0 :: y1 :: y2 :: y3 :: y4 :: rest := by
        match argsU, hk with
        | y0 :: y1 :: y2 :: y3 :: y4 :: rest, _ => exact ⟨y0, y1, y2, y3, y4, rest, rfl⟩
      simp only [show msg.syscall_arg st s (L.curW s) buf 0#u64 = ok y0 from hargs 0#u64 y0 rfl,
        show msg.syscall_arg st s (L.curW s) buf 1#u64 = ok y1 from hargs 1#u64 y1 rfl,
        show msg.syscall_arg st s (L.curW s) buf 2#u64 = ok y2 from hargs 2#u64 y2 rfl,
        show msg.syscall_arg st s (L.curW s) buf 3#u64 = ok y3 from hargs 3#u64 y3 rfl,
        show msg.syscall_arg st s (L.curW s) buf 4#u64 = ok y4 from hargs 4#u64 y4 rfl,
        bind_ok] at hd
      obtain ⟨cp, sl0, erest, hexc, -⟩ := exCap0A hok (exAtA_idx0 e) (extra0_exA ho).1
      have go : ∀ (e' : SyscallError), SysErrRelA x e' →
          ((y0.bv > fl4A64Platform.maxSpi ∧ e' = .rangeError 0 fl4A64Platform.maxSpi) ∨
            (¬ y0.bv > fl4A64Platform.maxSpi ∧
              ((2 = 2 ∧ (y4).bv.toNat ≥ fl4A64Platform.numNodes ∧ e' = .invalidArgument 4) ∨
                (¬ (2 = 2 ∧ (y4).bv.toNat ≥ fl4A64Platform.numNodes) ∧
                  ((2 = 1 ∧ y0.bv < 32 ∧ e' = .illegalOperation) ∨
                    (¬ (2 = 1 ∧ y0.bv < 32) ∧
                      (fl4IrqTarget (Z := Unit) (ucast irqLen (fl4IrqOf y0.bv (y4).bv)) cp (y2).bv
                        ((y3 &&& 255#u64)).bv).run σ = ({(.error e', σ)}, False))))))) →
          ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧
            (.error e'', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel
              ((y0 :: y1 :: y2 :: y3 :: y4 :: rest).map UScalar.bv)
              (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := by
        intro e' hrel h
        refine wrap e' hrel (issueSpec_errA 2 _ _ _ (cnode := cp) (irqW := y0.bv) (index := (y2).bv)
          (depth := ((y3 &&& 255#u64)).bv) (cpu := (y4).bv) ⟨by simp, by rw [hexc]; simp⟩ (by rw [hexc]; rfl) rfl rfl rfl rfl h)
      obtain ⟨max, hm, hd⟩ := bind_eq_ok hd
      have hmx : max.bv = fl4A64Platform.maxSpi :=
        post_of_okA (P := fun m : U64 => m.bv = fl4A64Platform.maxSpi) (hP.maxSpi a) hm
      by_cases hi : y0 > max
      · rw [if_pos hi] at hd
        simp only [error.range, bind_ok] at hd
        have hgt : y0.bv > fl4A64Platform.maxSpi := by
          rw [← hmx]
          show max.bv < y0.bv
          have : max.val < y0.val := by scalar_tac
          exact BitVec.lt_def.2 this
        exact go (.rangeError 0 fl4A64Platform.maxSpi) (by rw [errOf hd]; exact ⟨rfl, hmx.symm⟩) (Or.inl ⟨hgt, rfl⟩)
      rw [if_neg hi] at hd
      have hmax : ¬ y0.bv > fl4A64Platform.maxSpi := not_gt_bvA hmx hi
      have hle : y0.val ≤ 1019 := le1019_of hi (post_of_okA (P := fun m : U64 => m.val ≤ 1019) (hM a) hm)
      obtain ⟨nodes, hks, hd⟩ := bind_eq_ok hd
      have hnodes := hP.nodes s nodes hks
      by_cases hcpu : y4 ≥ nodes
      · rw [if_pos hcpu] at hd
        have hc' : y4.bv.toNat ≥ fl4A64Platform.numNodes := by
          rw [← hnodes]; show nodes.val ≤ y4.val; scalar_tac
        exact go (.invalidArgument 4) (by rw [errOf hd]; rfl) (Or.inr ⟨hmax, Or.inl ⟨rfl, hc', rfl⟩⟩)
      rw [if_neg hcpu] at hd
      have hnc : ¬ (2 = 2 ∧ y4.bv.toNat ≥ fl4A64Platform.numNodes) := by
        intro h; apply hcpu; show nodes ≤ y4
        rw [UScalar.le_equiv, hnodes]; exact h.2
      have hns : ¬ (2 = 1 ∧ y0.bv < 32) := fun h => by omega
      obtain ⟨irq, hnum, hd⟩ := bind_eq_ok hd
      have hu := ucast_irqA (post_of_okA (P := fun i : U64 => i.bv = fl4IrqOf y0.bv (y4).bv)
        (layout.irq.of.bvA (y4) hle) hnum)
      obtain ⟨cp', sl1, er1, hexc', h⟩ := irqTail_errA J hok hext ho (irqOf_ltA hM hm hi hnum) hd
      have ecp : cp' = cp := by
        rw [hexc] at hexc'; injection hexc' with h1 _; injection h1 with h1 _; exact h1.symm
      subst ecp
      rcases h with ⟨e', hrun, hrel⟩ | ⟨sd, dest, -, hK⟩
      · exact go e' hrel (Or.inr ⟨hmax, Or.inr ⟨hnc, Or.inr ⟨hns, by rw [hu]; exact hrun⟩⟩⟩)
      first
        | exact absurd hK noOk
        | (obtain ⟨p1, -, hK⟩ := bind_eq_ok hK
           try cases p1
           first
             | exact absurd hK noOk
             | (obtain ⟨p2, -, hK⟩ := bind_eq_ok hK
                try cases p2
                first
                  | exact absurd hK noOk
                  | (obtain ⟨p3, -, hK⟩ := bind_eq_ok hK
                     try cases p3
                     exact absurd hK noOk)))
  rw [if_neg hC] at hd
  by_cases hT : info.label = fl4_abi.label.ARMIRQIssueIRQHandlerTrigger
  · simp only [hT, n2, n3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hd
    have hl : fl4LabelOf info.label.bv = labNA 65 := by
      rw [fl4LabelOf_bvA, hT, Fl4ProofsA64.P0.Consts.fl4_abi.label.ARMIRQIssueIRQHandlerTrigger.val_eq]
    have dm := kinds 1 (by omega) (by simpa using hl)
    rw [dm] at wrap
    simp only [bind_ok] at hd
    obtain ⟨o, ho, hd⟩ := bind_eq_ok hd
    have trunc : x = .Sys .TruncatedMessage →
        ¬ ((argsU.map UScalar.bv).length ≥ 4 ∧ (excaps.map Prod.fst).length ≥ 1) →
        ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧
          (.error e'', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel (argsU.map UScalar.bv)
            (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := by
      intro hx hn
      refine wrap .truncatedMessage (by rw [hx]; trivial) ?_
      unfold decodeFl4IrqIssue
      dsimp only
      rw [if_neg (by simpa using hn)]; rfl
    cases o with
    | none =>
      simp only [error.truncated, bind_ok] at hd
      exact trunc (errOf hd) (by rw [noEx ho]; simp)
    | some root =>
      dsimp only at hd
      by_cases hlenN : msgLenA info buf ≥ 4#u64
      swap
      · rw [if_neg hlenN] at hd
        simp only [error.truncated, bind_ok] at hd
        refine trunc (errOf hd) (fun h => hlenN ?_)
        have := h.1
        rw [lenN] at this
        show (4#u64 : U64) ≤ _
        rw [UScalar.le_equiv]; simpa using this
      rw [if_pos hlenN] at hd
      have hk : 4 ≤ argsU.length := by
        have : (4#u64 : U64).val ≤ (msgLenA info buf).val := by scalar_tac
        rw [← hlen]; simpa using this
      obtain ⟨y0, y1, y2, y3, rest, rfl⟩ : ∃ y0 y1 y2 y3 rest, argsU = y0 :: y1 :: y2 :: y3 :: rest := by
        match argsU, hk with
        | y0 :: y1 :: y2 :: y3 :: rest, _ => exact ⟨y0, y1, y2, y3, rest, rfl⟩
      simp only [show msg.syscall_arg st s (L.curW s) buf 0#u64 = ok y0 from hargs 0#u64 y0 rfl,
        show msg.syscall_arg st s (L.curW s) buf 1#u64 = ok y1 from hargs 1#u64 y1 rfl,
        show msg.syscall_arg st s (L.curW s) buf 2#u64 = ok y2 from hargs 2#u64 y2 rfl,
        show msg.syscall_arg st s (L.curW s) buf 3#u64 = ok y3 from hargs 3#u64 y3 rfl,
        bind_ok] at hd
      obtain ⟨cp, sl0, erest, hexc, -⟩ := exCap0A hok (exAtA_idx0 e) (extra0_exA ho).1
      have go : ∀ (e' : SyscallError), SysErrRelA x e' →
          ((y0.bv > fl4A64Platform.maxSpi ∧ e' = .rangeError 0 fl4A64Platform.maxSpi) ∨
            (¬ y0.bv > fl4A64Platform.maxSpi ∧
              ((1 = 2 ∧ (0#u64).bv.toNat ≥ fl4A64Platform.numNodes ∧ e' = .invalidArgument 4) ∨
                (¬ (1 = 2 ∧ (0#u64).bv.toNat ≥ fl4A64Platform.numNodes) ∧
                  ((1 = 1 ∧ y0.bv < 32 ∧ e' = .illegalOperation) ∨
                    (¬ (1 = 1 ∧ y0.bv < 32) ∧
                      (fl4IrqTarget (Z := Unit) (ucast irqLen (fl4IrqOf y0.bv (0#u64).bv)) cp (y2).bv
                        (y3).bv).run σ = ({(.error e', σ)}, False))))))) →
          ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧
            (.error e'', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel
              ((y0 :: y1 :: y2 :: y3 :: rest).map UScalar.bv)
              (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := by
        intro e' hrel h
        refine wrap e' hrel (issueSpec_errA 1 _ _ _ (cnode := cp) (irqW := y0.bv) (index := (y2).bv)
          (depth := (y3).bv) (cpu := (0#u64).bv) ⟨by simp, by rw [hexc]; simp⟩ (by rw [hexc]; rfl) rfl rfl rfl rfl h)
      obtain ⟨max, hm, hd⟩ := bind_eq_ok hd
      have hmx : max.bv = fl4A64Platform.maxSpi :=
        post_of_okA (P := fun m : U64 => m.bv = fl4A64Platform.maxSpi) (hP.maxSpi a) hm
      by_cases hi : y0 > max
      · rw [if_pos hi] at hd
        simp only [error.range, bind_ok] at hd
        have hgt : y0.bv > fl4A64Platform.maxSpi := by
          rw [← hmx]
          show max.bv < y0.bv
          have : max.val < y0.val := by scalar_tac
          exact BitVec.lt_def.2 this
        exact go (.rangeError 0 fl4A64Platform.maxSpi) (by rw [errOf hd]; exact ⟨rfl, hmx.symm⟩) (Or.inl ⟨hgt, rfl⟩)
      rw [if_neg hi] at hd
      have hmax : ¬ y0.bv > fl4A64Platform.maxSpi := not_gt_bvA hmx hi
      have hle : y0.val ≤ 1019 := le1019_of hi (post_of_okA (P := fun m : U64 => m.val ≤ 1019) (hM a) hm)
      have hnc : ¬ (1 = 2 ∧ (0#u64 : U64).bv.toNat ≥ fl4A64Platform.numNodes) := fun h => by omega
      by_cases hspi : y0 < layout.irq.SPI_MIN
      · rw [if_pos hspi] at hd
        simp only [fl4_abi.config.ENABLE_SMP_SUPPORT, ↓reduceIte, error.illegal, bind_ok] at hd
        have h32 : y0.bv < 32 := by
          have : y0.val < 32 := by simp only [layout.irq.SPI_MIN] at hspi; scalar_tac
          exact BitVec.lt_def.2 this
        exact go .illegalOperation (by rw [errOf hd]; trivial) (Or.inr ⟨hmax, Or.inr ⟨hnc, Or.inl ⟨rfl, h32, rfl⟩⟩⟩)
      rw [if_neg hspi] at hd
      have hns : ¬ (1 = 1 ∧ y0.bv < 32) := by
        intro h; apply hspi; show y0 < layout.irq.SPI_MIN
        rw [UScalar.lt_equiv]; simp only [layout.irq.SPI_MIN]; exact BitVec.lt_def.1 h.2
      obtain ⟨irq, hnum, hd⟩ := bind_eq_ok hd
      have hu := ucast_irqA (post_of_okA (P := fun i : U64 => i.bv = fl4IrqOf y0.bv (0#u64).bv)
        (layout.irq.of.bvA (0#u64) hle) hnum)
      obtain ⟨cp', sl1, er1, hexc', h⟩ := irqTail_errA J hok hext ho (irqOf_ltA hM hm hi hnum) hd
      have ecp : cp' = cp := by
        rw [hexc] at hexc'; injection hexc' with h1 _; injection h1 with h1 _; exact h1.symm
      subst ecp
      rcases h with ⟨e', hrun, hrel⟩ | ⟨sd, dest, -, hK⟩
      · exact go e' hrel (Or.inr ⟨hmax, Or.inr ⟨hnc, Or.inr ⟨hns, by rw [hu]; exact hrun⟩⟩⟩)
      first
        | exact absurd hK noOk
        | (obtain ⟨p1, -, hK⟩ := bind_eq_ok hK
           try cases p1
           first
             | exact absurd hK noOk
             | (obtain ⟨p2, -, hK⟩ := bind_eq_ok hK
                try cases p2
                first
                  | exact absurd hK noOk
                  | (obtain ⟨p3, -, hK⟩ := bind_eq_ok hK
                     try cases p3
                     exact absurd hK noOk)))
  rw [if_pos (bne_iff_ne.2 hT)] at hd
  simp only [error.illegal, bind_ok] at hd
  refine wrap .illegalOperation (by rw [errOf hd]; trivial) ?_
  have m1 : fl4LabelOf info.label.bv ≠ .spec (.genInvocationLabel .irqIssueIRQHandler) := by
    rw [fl4LabelOf_bvA]
    exact labNA_neA labNA_irqCtlA.1 (by decide) (fun h => hP0 (UScalar.eq_of_val_eq (by simpa using h)))
  have m2 : fl4LabelOf info.label.bv ≠ .spec (.archInvocationLabel .armIRQIssueIRQHandlerTrigger) := by
    rw [fl4LabelOf_bvA]
    exact labNA_neA labNA_irqCtlA.2.1 (by decide) (fun h => hT (UScalar.eq_of_val_eq (by simpa using h)))
  have m3 : fl4LabelOf info.label.bv ≠ .ext .armIRQIssueIRQHandlerTriggerCore := by
    rw [fl4LabelOf_bvA]
    exact labNA_neA labNA_irqCtlA.2.2.1 (by decide) (fun h => hC (UScalar.eq_of_val_eq (by simpa using h)))
  have m4 : fl4LabelOf info.label.bv ≠ .ext .armIRQIssueIRQHandlerMSI := by
    rw [fl4LabelOf_bvA]
    exact labNA_neA labNA_irqCtlA.2.2.2 (by decide) (fun h => hMsi (UScalar.eq_of_val_eq (by simpa using h)))
  unfold decodeFl4IrqControl
  split
  · exact absurd ‹_› m1
  · exact absurd ‹_› m2
  · exact absurd ‹_› m3
  · exact absurd ‹_› m4
  · rfl

end

end

end Fl4ProofsA64.P3.ReplyErr
