/-
P3 (aarch64, A64-P3 non-vacuity witness 2, Tier B): **`kernelEntrySend_recGA` at the Untyped Retype witness.**

The Send witness world with `(WitMsg.retypeN mn mu)` as the message (`A64WitUtMsgA`): `UntypedRetype` of the RAM Untyped in slot 53
into one Endpoint in the root CNode, `fi = 0` (so `UtScopeA.retypeRst`).

* `wit_invoke_okVmU`, `wit_bodyNoVmU`, the entry body never leaves a thread running a VM (`NoVmA`; the top no longer asks for it);
* `wit_JU`, `wit_decodeOkU`, `wit_notPreemptedU`, `wit_noDecodeErrU`: the decode returns `Ok` (from the arm `A64WitUtScopeA` and
  `UtScopeA.soundOk`), so no `Err` arm is reachable;
* `wit_scopeU`: `SendScopeA` at the witness (`hArm` is `UtScopeA.retypeRst`);
* `wit_top_ut`: an inhabitant of `SendEntryHyps` and the theorem's conclusion there; `wit_ut_nonvacuous`: every witness-side
  parameter is existential.

Named premises: [P] `OpaqueWA` and the IRQ-oracle fact `hI` (as `wit_send_nonvacuous`), [W] `OpaqueUtWA`. New module.
-/
import Fl4ProofsA64.P3.A64WitUtScopeA
import Fl4ProofsA64.P3.UtRtFrontA
import Fl4ProofsA64.P3.UtApSpecObjA
import Fl4ProofsA64.P3.A64Wit2bBodyA
import Fl4ProofsA64.P3.A64Wit2TierA
import Fl4ProofsA64.P3.A64Wit2TopA
import Fl4ProofsA64.P3.A64WitTopA
import Fl4ProofsA64.P3.Stage3WrapA
import Fl4ProofsA64.P3.ReplyRunExA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

/-- `get_cap` of a root-CNode slot with a known cap. -/
theorem getCap_rootU {τ : State Unit} (hk : τ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)))
    {idx : List Bool} {c : Cap} (hc : rootCsA 1 idx = some c) :
    getCap (Z := Unit) (specPtr (bwv RRb), idx) τ = ({(c, τ)}, False) := by
  unfold getCap
  show (getObject _ >>= _) τ = _
  rw [nd_bind_singleA (getObject_oneA hk)]
  dsimp only
  have h2 : (NonDet.assert (wellFormedCnodeN 13 (rootCsA 1)) : NonDet (State Unit) Unit) τ = ({((), τ)}, False) := by
    simp [NonDet.assert, rootCsA_wf]
  simp only [nd_bind_singleA h2, nd_pure_bindA]
  exact assertOpt_oneA hc τ

theorem rootCs_53 : rootCsA 1 (bitsOfA 53 13) = some (.untypedCap false (specPtr (bwv UTb)) 20 0) := by
  unfold rootCsA
  rw [if_pos (by simp [length_bitsOfA]), blvA_bitsOfA]
  rfl

/-- The reset of the witness's untyped (free index `0`) is the identity. -/
theorem reset_noopU {τ : State Unit} (hk : τ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)))
    {y : Except Unit Unit × State Unit}
    (hy : y ∈ ((resetUntypedCap (Z := Unit) (w1RrSlotA 53)).run τ).1) : y = (.ok (), τ) := by
  have hg : getCap (Z := Unit) (w1RrSlotA 53) τ = ({(.untypedCap false (specPtr (bwv UTb)) 20 0, τ)}, False) :=
    getCap_rootU hk rootCs_53
  unfold resetUntypedCap at hy
  rw [run_bind_okA (run_liftEA hg)] at hy
  simp only [NonDetE.returnOk, ndE_pure_bindA] at hy
  rw [if_pos (by simp [freeIndexOf])] at hy
  exact Set.mem_singleton_iff.1 hy

/-- The A64 invocation of a non-VCPU retype has the outcomes of `fl4InvokeUntyped`. -/
theorem invA64_memU {srcSlot : CslotPtr} {reset : Bool} {base rb : Word} {t : ApiObjectType} {sz : Nat}
    {slots : List CslotPtr} {dev : Bool} (ht : t ≠ .archObject .vcpuObj) {σ : State Unit}
    {y : Except Unit Unit × State Unit}
    (h : y ∈ ((fl4InvokeUntypedA64 (Z := Unit) (.retype srcSlot reset base rb t sz slots dev)).run σ).1) :
    y ∈ ((fl4InvokeUntyped (Z := Unit) (.retype srcSlot reset base rb t sz slots dev)).run σ).1 := by
  unfold fl4InvokeUntypedA64 at h
  rw [ExceptT.run_bind] at h
  obtain ⟨⟨e, σx⟩, hx, hy⟩ := mem_bindA.1 h
  cases e with
  | error u => rw [(mem_pureA hy)]; exact hx
  | ok u =>
    have hyA : y ∈ ((NonDetE.liftE (ε := Unit) (NonDet.when (t = .archObject .vcpuObj) (NonDet.mapMx
        (fun v => do let vcpu ← getVcpu v; setVcpu v (fl4VcpuInit vcpu))
        (fl4RetypeAddrs fl4ObjBitsApi rb slots.length sz t)))).run σx).1 := hy
    rw [liftE_runD] at hyA
    obtain ⟨⟨a, σz⟩, hz, hyB⟩ := mem_bindA.1 hyA
    rw [NonDet.when, if_neg ht] at hz
    have e1 := (Prod.mk.inj (mem_pureA hz)).2
    have e2 := mem_pureA hyB
    have e3 : y = (.ok (), σx) := by rw [e2, e1]
    cases u
    rw [e3]
    exact hx

theorem addrs_UT : fl4RetypeAddrs fl4ObjBitsApi (specPtr (bwv UTb)) 1 0 .endpointObject = [specPtr (bwv UTb)] := by
  simp [fl4RetypeAddrs, ptrAdd]

/-- **Every outcome of the witness's Retype succeeds and creates no `runningVM` thread.** -/
theorem invokeUt_all {σ : State Unit}
    (hS : σ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)))
    (hfree : σ.kheap (specPtr (bwv UTb)) = none)
    (hne : specPtr (bwv RRb) ≠ specPtr (bwv UTb))
    {y : Except Unit Unit × State Unit}
    (h : y ∈ ((fl4InvokeUntypedA64 (Z := Unit) (.retype (w1RrSlotA 53) true (specPtr (bwv UTb))
      (specPtr (bwv UTb)) .endpointObject 0 [(specPtr (bwv RRb), natToCref 13 1000)] false)).run σ).1) :
    y.1 = .ok () ∧ VmKA σ y.2 := by
  have h1 := invA64_memU (by decide) h
  rw [utInvoke_eqA] at h1
  rw [ExceptT.run_bind] at h1
  obtain ⟨⟨e, σr⟩, hr, h2⟩ := mem_bindA.1 h1
  have hr' : (e, σr) ∈ ((resetUntypedCap (Z := Unit) (w1RrSlotA 53)).run σ).1 := by
    simpa [NonDetE.whenE] using hr
  obtain ⟨he, hσ⟩ := Prod.mk.inj (reset_noopU hS hr')
  subst he
  subst hσ
  have h2' : y ∈ ((NonDetE.liftE (ε := Unit) (utRtBodyA (w1RrSlotA 53) (specPtr (bwv UTb))
      (specPtr (bwv UTb)) .endpointObject 0 [(specPtr (bwv RRb), natToCref 13 1000)] false)).run σr).1 := h2
  rw [liftE_runD] at h2'
  obtain ⟨⟨a, σz⟩, hz, hyB⟩ := mem_bindA.1 h2'
  have e2 := mem_pureA hyB
  subst e2
  cases a
  refine ⟨rfl, ?_⟩
  have N := utRtBody_newObjA hz hS (capS := .untypedCap false (specPtr (bwv UTb)) 20 0)
    (by simpa [w1RrSlotA] using rootCs_53)
    (by rw [List.length_singleton, addrs_UT]; simpa [w1RrSlotA] using hne)
    (fun d hd => by
      simp at hd
      subst hd
      exact ⟨⟨13, rootCsA 1, hS⟩, by simp [List.length_singleton, addrs_UT]; exact hne⟩)
    (fun q hq _ => by
      rw [List.length_singleton, addrs_UT] at hq
      simp at hq
      subst hq
      exact hfree)
  intro p y hy v
  rcases N.back p (.tcb y) hy (fun _ _ e => by cases e) with g | ⟨-, g⟩
  · exact ⟨y, g, v⟩
  · cases g

/-- **The type-specific spec facts the Retype witness's run needs, for the object type `mn` and size `mu`** (Wave 36, [W] named premise of the generic witness leaves; `ut_pinBase_ep` proves it for the Endpoint).
`dec`: the spec's decode of the message (`UtDecPin`); `all`: every outcome of the invocation `retype … ot sz` into root slot `1000` succeeds and creates no `runningVM` thread. -/
structure UtPinBase (mn mu : U64) (ot : ApiObjectType) (sz : Nat) : Prop extends UtDecPin mn mu ot sz where
  all : ∀ {σ : State Unit}, σ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)) →
    σ.kheap (specPtr (bwv UTb)) = none → specPtr (bwv RRb) ≠ specPtr (bwv UTb) →
    ∀ {y : Except Unit Unit × State Unit},
      y ∈ ((fl4InvokeUntypedA64 (Z := Unit) (.retype (w1RrSlotA 53) true (specPtr (bwv UTb))
        (specPtr (bwv UTb)) ot sz [(specPtr (bwv RRb), natToCref 13 1000)] false)).run σ).1 →
      y.1 = .ok () ∧ VmKA σ y.2

/-- **The Endpoint's `UtPinBase`.** -/
theorem ut_pinBase_ep : UtPinBase 2#u64 0#u64 .endpointObject 0 :=
  { ut_decPin_ep with all := fun hS hfree hne _ h => invokeUt_all hS hfree hne h }

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock ar1_total ar1_plat) in
set_option maxHeartbeats 4000000 in
/-- **Every outcome of the witness's Retype invocation succeeds and creates no `runningVM` thread.** -/
theorem wit_invoke_okVmU {mn mu : U64} {ot : ApiObjectType} {sz : Nat} (hpb : UtPinBase mn mu ot sz) {r mt sl : U64} {uw : U64 → U64} (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    {Z : XSetsA} {ab : WA} {τ : Fl4SpecA64.State Unit}
    (hZ : Z.th = w1ThA KB IB 1) (hcdt : τ.cdt = w1CdtA) (hkh : τ.kheap = (witSAuN mn mu wNow mt sl uw).kheap)
    (Jr : WitJ Z (WitMsg.retypeN mn mu) r wNow mt sl uw (witSuN mn mu r wNow mt sl uw) ab τ)
    (rep calling blocking donate : Bool) {x : Tcb}
    (hk : τ.kheap (specPtr (bL.curW (witSuN mn mu r wNow mt sl uw))) = some (.tcb x)) :
    ∀ y, y ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
        (toBl (bL.mem (witSuN mn mu r wNow mt sl uw) (regWA (bL.curW (witSuN mn mu r wNow mt sl uw)) layout.reg.CAP)).bv)).run τ).1 →
      y.1 = .ok () ∧ VmKA τ y.2 := by
  intro y hy
  have cp : bL.mem (witSuN mn mu r wNow mt sl uw) (regWA (bL.curW (witSuN mn mu r wNow mt sl uw)) layout.reg.CAP) = 53#u64 := by
    rw [curW2]; exact wit_capWordU
  have einfo : msg.msg_info bst (witSuN mn mu r wNow mt sl uw) (bL.curW (witSuN mn mu r wNow mt sl uw)) =
      ok { label := 1#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 6#u64 } := by
    rw [curW2]; exact wit_msgInfoU
  have ebuf : msg.lookup_ipc_buffer bst (witSuN mn mu r wNow mt sl uw) false (bL.curW (witSuN mn mu r wNow mt sl uw)) =
      ok (bwv IPb) := by rw [curW2]; exact wit_ipcBuffer (c0 := WitMsg.retypeN mn mu)
  have elr : cspace.lookup_slot bst (witSuN mn mu r wNow mt sl uw) (bL.curW (witSuN mn mu r wNow mt sl uw)) 53#u64 =
      ok (.Ok { slot := bwv (RRb + 32 * 53), bits_left := 0#u64 }) := by
    rw [curW2]; exact wit_slotU
  have eex : ipc.lookup_extra_caps bst (witSuN mn mu r wNow mt sl uw) (bL.curW (witSuN mn mu r wNow mt sl uw)) (bwv IPb)
      { label := 1#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 6#u64 } = ok (.Ok witExtra) := by
    rw [curW2]; exact wit_extraCapsU U
  obtain ⟨mi, sl', c, excaps, buffer, argsU, Q⟩ := Jr.siteA einfo ebuf elr eex
  have F := Q.F
  have ct : τ.curThread = specPtr (bL.curW (witSuN mn mu r wNow mt sl uw)) := Jr.j.1.sch.curThread
  have hP := Q.place
  have hsl' : sl' = w1RrSlotA 53 :=
    (cslotAddrA_inj hP (by rw [hZ]; exact w1RrSlotA_abs 53) F.pin.habs
      ((cslotAddr_rrA layA layK lay1 (j := 53) (by norm_num)).trans F.pin.hslot)).symm
  subst hsl'
  have hargs := wit_argsUeq U F.len F.args
  have hc : c = .untypedCap false (specPtr (bwv UTb)) 20 0 := by
    have h := F.cap.2
    rw [wit_capU] at h
    exact h.symm
  obtain ⟨y0, hy0, hya, hy1⟩ := wit_excapsU hP F.extra
  subst hargs hy0 hc
  have hrr : specPtr (bwv RRb) ≠ specPtr (bwv RTb) := fun h => by
    have := congrArg UScalar.val (specPtr_inj h)
    rw [vRR, vRT] at this
    revert this
    norm_num
  have hk' : τ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)) := by
    rw [hkh]
    exact (Function.update_of_ne hrr _ _).trans w1KA_rr
  have hlbl : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .untypedRetype ↔
      witInfoU.label = fl4_abi.label.UntypedRetype := by
    rw [F.lab]; exact ut_labelA _
  have hlbl' := hlbl.2 (by simp [witInfoU, fl4_abi.label.UntypedRetype])
  obtain ⟨inv, hd, hinv⟩ := hpb.dec OU hlbl' hk' hcdt (rc := y0.1) hy1
  -- the spec's front lookups and decode, one outcome each
  have htZ : bL.curW (witSuN mn mu r wNow mt sl uw) ∈ Z.T := Jr.sr.curT
  have hth : Z.th (bL.curW (witSuN mn mu r wNow mt sl uw)) = some .tcb := (Jr.j.1.thT _).2 htZ
  obtain ⟨lr, elr', se, hse, hrel⟩ := spec_existsA
    (lookup_slot_refinesA Z.th (witSuN mn mu r wNow mt sl uw) τ Jr.j.1.st Jr.j.1.cv _ hth 53#u64)
  obtain rfl := ok_inj_ff (elr'.symm.trans elr)
  cases se with
  | error _ => exact hrel.1.elim
  | ok v =>
  obtain ⟨sl2, rest⟩ := v
  obtain ⟨⟨hsl, -⟩, q, hq1, hq, -⟩ := hrel
  have esl : sl2 = w1RrSlotA 53 := cslotAddrA_inj Q.place ⟨q, hq1, Or.inl hq⟩ F.pin.habs (hsl.symm.trans F.pin.hslot)
  subst esl
  have lcs := lcs_okA (ofBl (toBl (53#u64 : U64).bv)) hse F.pin.hcap
  have front : (frontSpecA τ.curThread (toBl (53#u64 : U64).bv) mi).run τ =
      ({(.ok (w1RrSlotA 53, .untypedCap false (specPtr (bwv UTb)) 20 0, [y0], buffer), τ)}, False) := by
    rw [ct]
    have eb := F.pin.hbuf
    have ex := F.pin.hex
    rw [ct] at eb ex
    unfold frontSpecA
    rw [run_bind_okA lcs]
    dsimp only
    rw [run_bind_okA (run_liftEA eb), run_bind_okA ex]
    rfl
  have dec : (decSpecA calling τ.curThread (toBl (53#u64 : U64).bv) mi
      (w1RrSlotA 53, .untypedCap false (specPtr (bwv UTb)) 20 0, [y0], buffer)).run τ =
      ({(.ok (.invokeUntyped inv), τ)}, False) := by
    unfold decSpecA
    dsimp only
    rw [run_bind_okA (run_liftEA F.pin.hargs)]
    exact run_liftME_okA hd
  have gc : (NonDet.gets fun s : Fl4SpecA64.State Unit => s.curThread) τ = ({(τ.curThread, τ)}, False) := rfl
  rw [cp] at hy
  rw [fl4HandleInvocationR_piecesA, run_bind_okA (run_liftEA gc)] at hy
  unfold withoutPreemption at hy
  rw [run_bind_okA (run_liftEA F.pin.hmi), syscall_okA front dec] at hy
  have hk0 : τ.kheap τ.curThread = some (.tcb x) := by rw [ct]; exact hk
  unfold finSpecA withoutPreemption at hy
  rw [run_lift_bindA (setThreadState_stsActExA hk0 .restart)] at hy
  have hmem : ((), stsActA (updKSc τ τ.curThread (.tcb { x with tcbState := .restart })) τ.curThread) ∈
      (setThreadState (Z := Unit) τ.curThread .restart τ).1 := by
    rw [setThreadState_stsActExA hk0 .restart]; exact Set.mem_singleton _
  have kσ1 := (VPresInst.pres (m := setThreadState (Z := Unit) τ.curThread .restart)) τ _ hmem
  have khs : ∀ q, q ≠ τ.curThread →
      (stsActA (updKSc τ τ.curThread (.tcb { x with tcbState := .restart })) τ.curThread).kheap q = τ.kheap q := by
    intro q hq
    have e1 : ∀ σ' : State Unit, (stsActA σ' τ.curThread).kheap = σ'.kheap := fun σ' => by
      unfold stsActA; split <;> rfl
    rw [e1]
    unfold updKSc
    exact Function.update_of_ne hq _ _
  have hct : τ.curThread = specPtr (bwv RTb) := by rw [ct]; rw [curW2]
  have hrr' : specPtr (bwv RRb) ≠ τ.curThread := by rw [hct]; exact hrr
  have hut' : specPtr (bwv UTb) ≠ τ.curThread := fun h => by
    rw [hct] at h
    have := congrArg UScalar.val (specPtr_inj h)
    rw [bwv_val (n := UTb) (by norm_num), vRT] at this
    revert this
    norm_num
  have hfree0 : τ.kheap (specPtr (bwv UTb)) = none :=
    Jr.toJStage3A.specFree.heap (bwv UTb) ⟨_, Q.hOS, bwv UTb, 20#u64, 0#u64, false, wit_capU, trivial,
      by simp, by simp⟩
  have hS1 := (khs _ hrr').trans hk'
  have hfree1 := (khs _ hut').trans hfree0
  have hne : specPtr (bwv RRb) ≠ specPtr (bwv UTb) := fun h => by
    have := congrArg UScalar.val (specPtr_inj h)
    rw [vRR, bwv_val (n := UTb) (by norm_num)] at this
    revert this
    norm_num
  subst hinv
  rw [ExceptT.run_bind] at hy
  obtain ⟨⟨e1, σ2⟩, h1, hy2⟩ := mem_bindA.1 hy
  have h1' : (e1, σ2) ∈ (ExceptT.run (fl4InvokeUntypedA64 (Z := Unit) (.retype (w1RrSlotA 53) true
      (specPtr (bwv UTb)) (specPtr (bwv UTb)) ot sz [(specPtr (bwv RRb), natToCref 13 1000)] false) >>=
      fun _ => NonDetE.returnOk ([] : List Data)) _).1 := h1
  rw [ExceptT.run_bind] at h1'
  obtain ⟨⟨e0, σ3⟩, h0, h1b⟩ := mem_bindA.1 h1'
  obtain ⟨he0, k3⟩ := hpb.all hS1 hfree1 hne h0
  have he0' : e0 = .ok () := he0
  subst he0'
  have e12 := mem_pureA h1b
  obtain ⟨he1, hσ2⟩ := Prod.mk.inj e12
  subst he1 hσ2
  have hy3 : y ∈ ((NonDetE.liftE (ε := Unit) (epiSpecA calling τ.curThread [])).run σ2).1 := hy2
  obtain ⟨⟨a, e, -⟩, k4⟩ := (OkVmA.lift (ε := Unit) (VPresInst.pres (m := epiSpecA calling τ.curThread []))) σ2 y hy3
  cases a
  exact ⟨e, PreO.trans kσ1 (PreO.trans k3 k4)⟩

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock ar1_total ar1_plat) in
set_option maxHeartbeats 4000000 in
/-- **No thread runs a guest after any outcome of the witness's `Send` / `NBSend` / `Call`.** -/
theorem wit_bodyNoVmU {mn mu : U64} {ot : ApiObjectType} {sz : Nat} (hpb : UtPinBase mn mu ot sz) (O : OpaqueWA) {r mt sl : U64} {uw : U64 → U64} (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : WClock a (witSAuN mn mu wNow mt sl uw).machineState) (number : I64) (rep : Bool) (call : Syscall)
    (hc : call = .sysSend ∨ call = .sysNBSend ∨ call = .sysCall) {τf : Fl4SpecA64.State Unit}
    (h : ((), τf) ∈ (kOpA (.syscall number rep call) (witSAuN mn mu wNow mt sl uw)).1) : NoVmA τf := by
  -- the post-budget record
  have I := wit_entryIn O (c0 := WitMsg.retypeN mn mu) (r := r) (mt := mt) (uw := uw) hsl hr a ha
  obtain ⟨a1, hb, -⟩ := wit_budget_id O (c0 := WitMsg.retypeN mn mu) hsl hr a ha (uw := uw) (mt := mt) (r := r)
  have budget := JSyscallA.budgetOkSysA (AR' := fun _ _ => True) I.J I.hvp I.P I.hClock I.hnd I.C I.hC I.hNow I.hAr I.hmb
    (fun s1 a1 σ1 _ e _ _ _ _ _ _ _ suf => by
      rw [wit_hsuf O hsl e] at suf
      exact absurd (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst suf))).1 (by decide))
  obtain ⟨⟨b, sb, ab⟩, eb, τ, e1, -, tr⟩ := spec_existsA budget
  have ee := ok_inj_ff (eb.symm.trans hb)
  have hsb : sb = witSuN mn mu r wNow mt sl uw := congrArg (fun p => p.2.1) ee
  have hb1 : b = true := congrArg Prod.fst ee
  obtain ⟨Jr, -⟩ := tr hb1
  rw [hsb] at Jr
  have e1' : fl4BudgetOk (Z := Unit) (witSAuN mn mu wNow mt sl uw) = ({(true, τ)}, False) := by
    rw [hb1] at e1; exact e1
  -- the spec prefix
  have hcdt : τ.cdt = w1CdtA := (wit_tauU O hsl wit_pc e1').1
  have hkh : τ.kheap = (witSAuN mn mu wNow mt sl uw).kheap := (wit_tauU O hsl wit_pc e1').2
  have nvτ : NoVmA τ := wit_noVmC.of_vm (budgetOk_vm (by rw [e1']; exact Set.mem_singleton _))
  have htZ : bL.curW (witSuN mn mu r wNow mt sl uw) ∈ witZA.T := Jr.sr.curT
  obtain ⟨x, hk, -⟩ := Jr.ep.tcb _ htZ
  have ct : τ.curThread = specPtr (bL.curW (witSuN mn mu r wNow mt sl uw)) := Jr.j.1.sch.curThread
  have reg : x.tcbArch.tcbContext.userRegs cap_register =
      (bL.mem (witSuN mn mu r wNow mt sl uw) (regWA (bL.curW (witSuN mn mu r wNow mt sl uw)) layout.reg.CAP)).bv := by
    have e : Endp.regA (bL.curW (witSuN mn mu r wNow mt sl uw)) (regIdxA cap_register) =
        regWA (bL.curW (witSuN mn mu r wNow mt sl uw)) layout.reg.CAP := by
      unfold Endp.regA regWA
      rw [UScalar.eq_of_val_eq (show (regIdxA cap_register).val = layout.reg.CAP.val by
        simp [cap_register, capRegister, regIdxA, layout.reg.CAP, layout.reg.X0])]
    rw [← e]
    exact ((Jr.ep.at_tcb htZ hk).regs cap_register).symm
  have capRead : getCapReg (Z := Unit) cap_register τ = ({(toBl
      (bL.mem (witSuN mn mu r wNow mt sl uw) (regWA (bL.curW (witSuN mn mu r wNow mt sl uw)) layout.reg.CAP)).bv, τ)}, False) := by
    unfold getCapReg NonDet.liftM
    rw [nd_gets_bindSc, ct, nd_bind_singleA' (asUser_getRegister_eqA hk _), reg]
    rfl
  have inv : ∀ calling blocking donate y,
      y ∈ ((NonDetE.liftE (getCapReg (Z := Unit) cap_register) >>= fun cptr =>
        fl4HandleInvocationR (Z := Unit) rep calling blocking donate false cptr).run τ).1 →
      y.1 = .ok () ∧ VmKA τ y.2 := fun calling blocking donate y hy => by
    rw [run_bind_okA (run_liftEA capRead)] at hy
    exact wit_invoke_okVmU hpb O OU U rfl hcdt hkh Jr rep calling blocking donate hk y hy
  have body : ∀ y, y ∈ ((fl4HandleEvent (Z := Unit) rep (.syscallEvent call)).run (witSAuN mn mu wNow mt sl uw)).1 →
      y.1 = .ok () ∧ VmKA τ y.2 := fun y hy => by
    unfold fl4HandleEvent at hy
    dsimp only at hy
    rw [run_lift_bindA e1'] at hy
    simp only [Fl4Spec.NonDetE.whenE, ↓reduceIte, fl4HandleSyscall] at hy
    rcases hc with rfl | rfl | rfl <;> simp only [fl4HandleSyscallWith] at hy <;> exact inv _ _ _ y hy
  unfold kOpA at h
  dsimp only at h
  rw [nd_gets_bindSc, nd_bind_oneSc wit_pc] at h
  obtain ⟨⟨v, σ1⟩, hv, h⟩ := mem_bindA.1 h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (mem_pureA h)
  unfold Fl4Spec.NonDetE.handleE at hv
  rw [ExceptT.run_mk] at hv
  obtain ⟨y, hy, hv⟩ := mem_bindA.1 hv
  obtain ⟨ey, ky⟩ := body y hy
  rw [ey] at hv
  obtain ⟨-, es⟩ := Prod.mk.inj (mem_pureA hv)
  subst es
  exact nvτ.of_vm ky



section
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock ar1_total ar1_plat)

theorem wit_frameMasksU {mn mu : U64} {r now mt sl : U64} {uw : U64 → U64} : A64FrameMasks bst (witSuN mn mu r now mt sl uw) := rfl

/-- The record at the Untyped witness's entry state (any arch state). -/
theorem wit_JU {mn mu : U64} (O : OpaqueWA) {r mt sl : U64} {uw : U64 → U64} (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) :
    WitJ witZA (WitMsg.retypeN mn mu) r wNow mt sl uw (witSuN mn mu r wNow mt sl uw) a (witSAuN mn mu wNow mt sl uw) := by
  rw [WitJ, O.nodes]
  exact wit_syscallA (fun _ _ => True) Wit2.witArA (a := a) r wNow mt sl uw Wit2.ar1_plat.ipa trivial O.nodes hsl hr

/-- **The Untyped Retype decode returns `Ok`** at the witness (from the arm, at the entry record). -/
theorem wit_decodeOkU {mn mu : U64} {ot : ApiObjectType} {sz : Nat} (hpb : UtPinBase mn mu ot sz) (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (blk call don : Bool) :
    ∃ s' a', syscall.decode_invocation bst AR1 (witSuN mn mu r wNow mt sl uw) a 1#u64 6#u64 (bwv (RRb + 32 * 53))
      (.Untyped (bwv UTb) 20#u64 0#u64 false) blk call don false (bwv IPb) witExtra = ok (.Ok (), s', a') := by
  have J0 := wit_JU (mn := mn) (mu := mu) (mt := mt) (uw := uw) O hsl hr a
  have einfo : msg.msg_info bst (witSuN mn mu r wNow mt sl uw) (bL.curW (witSuN mn mu r wNow mt sl uw)) = ok witInfoU := by
    rw [curW2]; exact wit_msgInfoU
  have ebuf : msg.lookup_ipc_buffer bst (witSuN mn mu r wNow mt sl uw) false (bL.curW (witSuN mn mu r wNow mt sl uw)) =
      ok (bwv IPb) := by rw [curW2]; exact wit_ipcBuffer (c0 := WitMsg.retypeN mn mu)
  have elr : cspace.lookup_slot bst (witSuN mn mu r wNow mt sl uw) (bL.curW (witSuN mn mu r wNow mt sl uw))
      (bL.mem (witSuN mn mu r wNow mt sl uw) (regWA (bL.curW (witSuN mn mu r wNow mt sl uw)) layout.reg.CAP)) =
      ok (.Ok { slot := bwv (RRb + 32 * 53), bits_left := 0#u64 }) := by
    rw [curW2, wit_capWordU]; exact wit_slotU
  have eex : ipc.lookup_extra_caps bst (witSuN mn mu r wNow mt sl uw) (bL.curW (witSuN mn mu r wNow mt sl uw)) (bwv IPb)
      witInfoU = ok (.Ok witExtra) := by
    rw [curW2]; exact wit_extraCapsU U
  obtain ⟨mi, sl', c, excaps, buffer, argsU, Q⟩ := J0.siteA einfo ebuf elr eex
  obtain ⟨Out, S⟩ := wit_utScopeU hpb.toUtDecPin (Z := witZA) O OU U rfl rfl rfl rfl einfo ebuf elr eex Q a blk call don
  obtain ⟨s', a', σ', hdec, -⟩ := UtScopeA.soundOk Wit2.ar1_total Wit2.ar1_plat J0 wit_frameMasksU S
  refine ⟨s', a', ?_⟩
  have hl : msgLenA witInfoU (bwv IPb) = 6#u64 := wit_msgLenU
  rw [hl, wit_capU] at hdec
  exact hdec

theorem wit_notPreemptedU {mn mu : U64} {ot : ApiObjectType} {sz : Nat} (hpb : UtPinBase mn mu ot sz) (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    {a : WA} {call blk don : Bool} {x : error.Exc} {s' : BS} {a' : WA}
    (h : syscall.handle_invocation bst AR1 (witSuN mn mu r wNow mt sl uw) a call blk don false
      (bL.mem (witSuN mn mu r wNow mt sl uw) (regWA (bL.curW (witSuN mn mu r wNow mt sl uw)) layout.reg.CAP)) =
      ok (.Err x, s', a')) : False := by
  obtain ⟨s3, a3, d⟩ := wit_decodeOkU hpb O OU U hsl hr a blk call don
  have ct : sched.cur_thread bst (witSuN mn mu r wNow mt sl uw) = ok (bwv RTb) := by rw [cur_thread_ok, curW2]
  have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
  have ne : (bwv IPb) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vIP] at this
    simp at this
  have c : obj.Slot.cap bst (bwv (RRb + 32 * 53)) (witSuN mn mu r wNow mt sl uw) = ok (.Untyped (bwv UTb) 20#u64 0#u64 false) := by
    rw [capA_eq, wit_capU]
  rw [curW2, wit_capWordU] at h
  unfold syscall.handle_invocation at h
  rw [ct, bind_ok, wit_msgInfoU, bind_ok, wit_slotU, bind_ok] at h
  try simp only at h
  rw [c, bind_ok, wit_ipcBuffer (c0 := WitMsg.retypeN mn mu), bind_ok, wit_extraCapsU U, bind_ok] at h
  try simp only at h
  rw [n, if_pos (by scalar_tac), if_neg ne, bind_ok, d, bind_ok] at h
  try simp only at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨s2, -, h⟩ := bind_eq_ok h
    obtain ⟨s4, -, h⟩ := bind_eq_ok h
    have := ok_inj_ff h
    cases this
  · have := ok_inj_ff h
    cases this


theorem wit_noDecodeErrU {mn mu : U64} {ot : ApiObjectType} {sz : Nat} (hpb : UtPinBase mn mu ot sz) (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    {blk call don : Bool} {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
    {e : Aeneas.Std.Array obj.Slot 3#usize} {x : error.Exc} {s' : BS} {a' : WA}
    (h1 : msg.msg_info bst (witSuN mn mu r wNow mt sl uw) (bL.curW (witSuN mn mu r wNow mt sl uw)) = ok info)
    (h2 : msg.lookup_ipc_buffer bst (witSuN mn mu r wNow mt sl uw) false (bL.curW (witSuN mn mu r wNow mt sl uw)) = ok buf)
    (h3 : cspace.lookup_slot bst (witSuN mn mu r wNow mt sl uw) (bL.curW (witSuN mn mu r wNow mt sl uw))
      (bL.mem (witSuN mn mu r wNow mt sl uw) (regWA (bL.curW (witSuN mn mu r wNow mt sl uw)) layout.reg.CAP)) = ok (.Ok r1))
    (h4 : ipc.lookup_extra_caps bst (witSuN mn mu r wNow mt sl uw) (bL.curW (witSuN mn mu r wNow mt sl uw)) buf info = ok (.Ok e))
    (h : syscall.decode_invocation bst AR1 (witSuN mn mu r wNow mt sl uw) a info.label (msgLenA info buf) r1.slot
      (capA bst (witSuN mn mu r wNow mt sl uw) r1.slot) blk call don false buf e = ok (.Err x, s', a')) : False := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := wit_prefixU U h1 h2 h3 h4
  obtain ⟨s3, a3, d⟩ := wit_decodeOkU hpb O OU U hsl hr a blk call don
  rw [wit_msgLenU, wit_capU] at h
  have := ok_inj_ff (d.symm.trans h)
  cases this

set_option maxHeartbeats 4000000 in
/-- **`SendScopeA` at the Untyped witness.** -/
theorem wit_scopeU {mn mu : U64} {ot : ApiObjectType} {sz : Nat} (hpb : UtPinBase mn mu ot sz) (O : OpaqueWA) (OU : OpaqueUtWA) (hI : ∀ n, Fl4SpecA64.irqOracle n = Fl4SpecA64.irqVGICMaintenance)
    {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (rep : Bool)
    (call : Fl4SpecA64.Syscall) {Q : U64 → U64 → List U64} {Rl : U64 → List U64} {ab : WA}
    {τ : Fl4SpecA64.State Unit}
    (hτc : τ.cdt = w1CdtA) (hτk : τ.kheap = (witSAuN mn mu wNow mt sl uw).kheap)
    (Jr : WitJ { witZA with Q := Q, R := Rl } (WitMsg.retypeN mn mu) r wNow mt sl uw (witSuN mn mu r wNow mt sl uw) ab τ) :
    SendScopeA bst AR1 (fun _ _ => True) { witZA with Q := Q, R := Rl } (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1)
      w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv (IB : U64).val
      ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) Fl4SpecA64.fl4A64Platform.numNodes
      (witSuN mn mu r wNow mt sl uw) ab τ (w1MA IB 1) WClock Wit2.ar1_plat rep (Fl4SpecA64.maybeHandleInterrupt true) call := by
  refine { hFault := ?_, hArm := ?_, hErr := ?_, HEnv := ?_ }
  · intro calling blocking donate _ _ f f' _
    obtain ⟨σ2, s2, hm, hf, B, Q2, R2, J2⟩ := Jr.faultNullA Wit2.ar1_total Wit2.ar1_plat (wit_hCs O) O.nodes f f'
      wit_faultCap (wit_faultHandler_null Jr)
    rw [hf]
    exact (WP.spec_ok _).2 ⟨σ2, hm, A64RelS3.ofJ J2 B.1⟩
  · intro calling blocking donate _ info buf r1 e mi sl' c excaps buffer argsU einfo ebuf elr eex Q' r0 s0 a0 _ _
    obtain ⟨Out, S⟩ := wit_utScopeU hpb.toUtDecPin (Z := { witZA with Q := Q, R := Rl }) O OU U rfl rfl hτc hτk einfo ebuf elr eex Q' ab
      calling blocking donate
    exact DispScopeA.of4 ⟨Out, Or.inr (Or.inr (Or.inl (Or.inl S)))⟩
  · intro calling blocking donate _ info buf r1 e x s' a' h1 h2 h3 h4 hdec _
    exact (wit_noDecodeErrU hpb O OU U hsl hr _ h1 h2 h3 h4 hdec).elim
  · refine
      { irq := ⟨Wit2.ar1_irqArch O, O.maxIRQ⟩
        hn := rfl
        hLimit := fun a' => Wit2.ar1_limit O a'
        hSend := fun calling blocking donate s' a' τ' _ hh => (wit_notPreemptedU hpb O OU U hsl hr hh).elim
        poll := ⟨witPoll, wit_pollAgree hI, witPoll_pending, ?_⟩ }
    intro s' a' r' τ' irq a'' τ'' _ _ ht hne _
    have hv : AR1.take_pending_irq r'.2 = ok (syscall.NO_IRQ, r'.2) := rfl
    rw [hv] at ht
    exact absurd (congrArg Prod.fst (ok_inj_ff ht)).symm hne

set_option maxHeartbeats 4000000 in
/-- **`kernelEntrySend_recGA` at the Untyped witness**: the premises and the conclusion at one state. -/
theorem wit_top_ut {mn mu : U64} {ot : ApiObjectType} {sz : Nat} (hpb : UtPinBase mn mu ot sz) (O : OpaqueWA) (OU : OpaqueUtWA) (hI : ∀ n, Fl4SpecA64.irqOracle n = Fl4SpecA64.irqVGICMaintenance)
    {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : WClock a (witSAuN mn mu wNow mt sl uw).machineState) (number : I64) (rep : Bool) (call : Fl4SpecA64.Syscall)
    (hnum : number = syscallNumberA call) (hc : call = .sysSend ∨ call = .sysNBSend ∨ call = .sysCall) :
    ∃ Hy : SendEntryHyps bst AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1) WClock
        (witSuN mn mu r wNow mt sl uw) a (witSAuN mn mu wNow mt sl uw) Wit2.witTm
        (gapViewA bst AR1 (kBodyA bst AR1 (witSuN mn mu r wNow mt sl uw) a (.syscall number rep call))) number rep call,
      kCodeA bst AR1 (witSuN mn mu r wNow mt sl uw) a (.syscall number rep call) ⦃ out =>
        StepPostA (KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1))
          (kOpA (.syscall number rep call) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witSuN mn mu r wNow mt sl uw) a (.syscall number rep call))))
          (witSAuN mn mu wNow mt sl uw) out ⦄ := by
  let Hy : SendEntryHyps bst AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1) WClock
        (witSuN mn mu r wNow mt sl uw) a (witSAuN mn mu wNow mt sl uw) Wit2.witTm
        (gapViewA bst AR1 (kBodyA bst AR1 (witSuN mn mu r wNow mt sl uw) a (.syscall number rep call))) number rep call :=
    { plain := ⟨fun _ => rfl⟩
      hA := Wit2.ar1_total
      hM := Wit2.ar1_spi
      hPl := Wit2.ar1_plat
      hIP := ⟨fun _ => (WP.spec_ok _).2 rfl⟩
      Env := Wit2.ar1_faultEnv O witZA (wit_hCs O)
      hlimit := O.hlimit
      hag := O.hag
      hconv := O.hconv
      v2 := O.v2
      arch := Wit2.witArchSwOf
      P := Wit2.ar1_finPlat O
      hnum := hnum
      hc := hc
      run := wit_kRuns number rep call hnum hc
      I := wit_entryIn O hsl hr a ha
      hCharge := wit_hCharge O hsl a
      hScope := fun Q Rl sb ab τ τPC pc eb b Jr _ => by
        obtain ⟨a1, hb, -⟩ := wit_budget_id O hsl hr a ha
        rw [wit_faultIP_id, hb] at eb
        have e := ok_inj_ff eb
        have hsb : sb = witSuN mn mu r wNow mt sl uw := (congrArg (fun p => p.2.1) e).symm
        subst hsb
        have hτ := wit_tauU O hsl pc b
        exact wit_scopeU hpb O OU hI U hsl hr rep call hτ.1 hτ.2 Jr
      hGap := Wit2.wit2b_hGapA O Wit2.witArchSwOf (wit_hCs O) _ a _ (.syscall number rep call) }
  exact ⟨Hy, Hy.concl⟩

/-- **Non-vacuity of `kernelEntrySend_recGA` on an Untyped Retype**: with `OpaqueWA` and `OpaqueUtWA` the only hypotheses,
every witness-side parameter is existential and instantiated by a concrete value (the entry's message is `UntypedRetype`
of an Endpoint into the root CNode). -/
theorem wit_ut_nonvacuous (O : OpaqueWA) (OU : OpaqueUtWA)
    (hI : ∀ n, Fl4SpecA64.irqOracle n = Fl4SpecA64.irqVGICMaintenance) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA) (number : I64) (rep : Bool) (call : Syscall),
      Nonempty (SendEntryHyps bst AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1)
        WClock (witSu r wNow mt sl uw) a (witSAu wNow mt sl uw) Wit2.witTm
        (gapViewA bst AR1 (kBodyA bst AR1 (witSu r wNow mt sl uw) a (.syscall number rep call)))
        number rep call) := by
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨uw, U⟩ := utUw_ex
  obtain ⟨Hy, -⟩ := wit_top_ut ut_pinBase_ep O OU hI (r := r) (mt := 0#u64) (sl := ⟨Fl4SpecA64.MIN_BUDGET⟩) (uw := uw) U
    (BitVec.le_refl _) hr (witA0 (witSAu wNow 0#u64 ⟨Fl4SpecA64.MIN_BUDGET⟩ uw).machineState) rfl
    (syscallNumberA .sysSend) true .sysSend rfl (Or.inl rfl)
  exact ⟨r, 0#u64, ⟨Fl4SpecA64.MIN_BUDGET⟩, uw, _, syscallNumberA .sysSend, true, .sysSend, ⟨Hy⟩⟩

end

end

end Fl4ProofsA64.P3.Wit
