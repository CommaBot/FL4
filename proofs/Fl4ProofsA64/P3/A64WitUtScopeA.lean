/-
P3 (aarch64, A64-P5 line wit, S2b): **the spec side of the Untyped Retype arm at the witness: `UtScopeA.retypeRst`.**

At the Retype message of `P3/A64WitUtMsgA` (an Endpoint into the root CNode, slot `1000`, from the RAM Untyped of slot `53`,
free index `0`, no CDT child):

* `OpaqueUtWA` [W]: the two facts about `opaque` constants the arm asks beyond `OpaqueWA`: `fl4A64Virt = false` (the model
  arch has no virtualization: `hvirt`) and `retypeFanOutLimit = 256` (`hfan`);
* `wit_tauU`: the budget prefix leaves the spec's `cdt` and heap as the witness state's;
* `wit_decS`: `fl4DecodeUntypedInvocationVirt` of the message succeeds with one outcome, the state unchanged (`hdecS`);
* `wit_excapsU`, `wit_argsUeq`: the extra caps and the message arguments the front end reads are the witness's;
* `wit_utScopeU`: `UtScopeA.retypeRst` at the invocation site `SiteA`: every premise from the record, the facts above
  and the model arch ([P] `hVP`, `hKt` / `hK0` of `w1Ar`, `hIpa`, `hchunk`, `numNodes = 1`).

Named premises: [P] `OpaqueWA` (as the other witnesses), [W] `OpaqueUtWA`. New module.
-/
import Fl4ProofsA64.P3.A64WitUtMsgA
import Fl4ProofsA64.P3.A64WitUtA
import Fl4ProofsA64.P3.A64Wit2TierA
import Fl4ProofsA64.P3.CnodeDelZombieA
import Fl4ProofsA64.P3.CnodeDelDefA
import Fl4ProofsA64.P3.UtSpecA
import Fl4ProofsA64.P3.UtDecodeA
import Fl4ProofsA64.P3.A64Wit3ClockA
import Fl4ProofsA64.P3.Stage3SiteA
import Fl4ProofsA64.P3.Stage3DispUtA
import Fl4ProofsA64.P3.Stage3PinCnA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

/-- The time-stamp state's `cdt` and heap are the witness's. -/
theorem wit_tauU (O : OpaqueWA) {c0 : WitMsg} {mt sl : U64} {uw : U64 → U64}
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {τPC τ : State Unit}
    (pc : fl4SyscallFaultIP (Z := Unit) (witSAc c0 wNow mt sl uw).curThread (witSAc c0 wNow mt sl uw) =
      ({((), τPC)}, False))
    (b : fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False)) :
    τ.cdt = (witSAc c0 wNow mt sl uw).cdt ∧ τ.kheap = (witSAc c0 wNow mt sl uw).kheap := by
  have hτ : τPC = witSAc c0 wNow mt sl uw :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (pc.symm.trans wit_pc)))).2
  subst hτ
  obtain ⟨σ1, e, hc, hk, hct⟩ : ∃ σ1 : State Unit, fl4UpdateTimestamp (Z := Unit) (witSAc c0 wNow mt sl uw) =
      ({((), σ1)}, False) ∧ σ1.cdt = (witSAc c0 wNow mt sl uw).cdt ∧ σ1.kheap = (witSAc c0 wNow mt sl uw).kheap ∧
      σ1.curThread = (witSAc c0 wNow mt sl uw).curThread := ⟨_, Sched.fl4UpdateTimestamp_eqA _, rfl, rfl, rfl⟩
  have hs := wit_hsuf O hsl e
  have hcb : fl4CheckBudget (Z := Unit) σ1 = ({(true, σ1)}, False) := by
    unfold fl4CheckBudget
    rw [nd_gets_bindSc, nd_gets_bindSc, nd_bind_oneSc hs, if_pos rfl, nd_gets_bindSc]
    simp only [Fl4SpecA64.isCurDomainExpired, O.nd]
    rfl
  have htcb : σ1.kheap σ1.curThread = some (.tcb (witTcbA c0)) := by
    rw [hk, hct]; exact Function.update_self _ _ _
  unfold fl4BudgetOk at b
  rw [nd_bind_oneSc e] at b
  unfold fl4CheckBudgetRestart at b
  rw [nd_bind_oneSc hcb, nd_gets_bindSc, nd_bind_oneSc (getThreadState_eq htcb)] at b
  have b' : ((NonDet.when (¬(true = true) ∧ runnable (witTcbA c0).tcbState = true)
      (setThreadState σ1.curThread ThreadState.restart) >>= fun _ => pure true) σ1) = ({(true, τ)}, False) := b
  rw [NonDet.when, if_neg (fun h => h.1 rfl)] at b'
  have b'' : (({(true, σ1)}, False) : Set (Bool × State Unit) × Prop) = ({(true, τ)}, False) := by
    rw [← b']
    change _ = ((pure () : NonDet (State Unit) Unit) >>= fun _ => pure true) σ1
    rw [nd_pure_bindSc]; rfl
  have hτ1 : σ1 = τ := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst b''))).2
  subst hτ1
  exact ⟨hc, hk⟩


/-- Witness-world [W] facts about `opaque` constants of the Untyped Retype arm. -/
structure OpaqueUtWA : Prop where
  virt : Fl4SpecA64.fl4A64Virt = false
  fan : Fl4SpecA64.retypeFanOutLimit = 256#64

/-- The Retype message's arguments, as the spec reads them, for the object type `mn` and size `mu` (Wave 36). -/
abbrev witArgsUN (mn mu : U64) : List Data := [mn.bv, mu.bv, 0, 0, 1000, 1]

/-- The Retype message's arguments, as the spec reads them. -/
abbrev witArgsU : List Data := witArgsUN 2#u64 0#u64

theorem witArgsU_eq : witArgsU = [2#u64, 0#u64, 0#u64, 0#u64, 1000#u64, 1#u64].map UScalar.bv := rfl

macro "wW" : tactic => `(tactic| rw [run_bind_okA (run_whenE_falseA ?_ _ _)])
macro "wU" : tactic => `(tactic| rw [run_bind_okA (run_unlessE_trueA ?_ _ _)])

/-- `get_cap` of an empty root-CNode slot. -/
theorem getCap_rootNullU {τ : State Unit} (hk : τ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)))
    {idx : List Bool} (hc : rootCsA 1 idx = some .nullCap) :
    getCap (Z := Unit) (specPtr (bwv RRb), idx) τ = ({(.nullCap, τ)}, False) := by
  unfold getCap
  show (getObject _ >>= _) τ = _
  rw [nd_bind_singleA (getObject_oneA hk)]
  dsimp only
  have h2 : (NonDet.assert (wellFormedCnodeN 13 (rootCsA 1)) : NonDet (State Unit) Unit) τ = ({((), τ)}, False) := by
    simp [NonDet.assert, rootCsA_wf]
  simp only [nd_bind_singleA h2, nd_pure_bindA]
  exact assertOpt_oneA hc τ

theorem rootCs_null1000 : rootCsA 1 (natToCref 13 1000) = some .nullCap := by
  unfold rootCsA
  rw [if_pos (natToCref_length_utA 13 1000 (by norm_num)), natToCref_utA 13 1000 (by norm_num), blvA_bitsOfA]
  have : BootWit.capOf 1 (1000 % 2 ^ 64 % 2 ^ 13) = .Null := by
    show BootWit.capOf 1 1000 = .Null
    unfold BootWit.capOf
    rw [slotC_hi (by omega), tailC_big (by omega)]
  rw [this]; rfl


/-- **The spec's decode of the Retype message of type `mn`, size `mu`** (Wave 36, [W] named premise of the generic witness leaves; `ut_decPin_ep` proves it for the Endpoint): at any state with the root CNode and an empty CDT, the decode succeeds without touching the
state and yields the `retype` of `ot` / `sz` from the Untyped (root slot `53`) into root slot `1000`. -/
structure UtDecPin (mn mu : U64) (ot : ApiObjectType) (sz : Nat) : Prop where
  dec : OpaqueUtWA → ∀ {τ : State Unit} {slbl : Data}, genInvocationType slbl = .untypedRetype →
    τ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)) → τ.cdt = w1CdtA →
    ∀ {rc : Cap}, rc = .cnodeCap (specPtr (bwv RRb)) 13 (bitsOfA 0 51) →
    ∃ inv, (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (witArgsUN mn mu)
      (w1RrSlotA 53) (.untypedCap false (specPtr (bwv UTb)) 20 0) [rc]).run τ = ({(.ok inv, τ)}, False) ∧
      inv = .retype (w1RrSlotA 53) true (specPtr (bwv UTb)) (specPtr (bwv UTb)) ot sz
        [(specPtr (bwv RRb), natToCref 13 1000)] false

theorem wit_decS (OU : OpaqueUtWA) {τ : State Unit} {slbl : Data}
    (hlbl : genInvocationType slbl = .untypedRetype)
    (hk : τ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)))
    (hcdt : τ.cdt = w1CdtA) {cap rc : Cap} (hcap : cap = .untypedCap false (specPtr (bwv UTb)) 20 0)
    (hrc : rc = .cnodeCap (specPtr (bwv RRb)) 13 (bitsOfA 0 51)) :
    ∃ inv, (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl witArgsU
      (w1RrSlotA 53) cap [rc]).run τ = ({(.ok inv, τ)}, False) ∧
      inv = .retype (w1RrSlotA 53) true (specPtr (bwv UTb)) (specPtr (bwv UTb)) .endpointObject 0
        [(specPtr (bwv RRb), natToCref 13 1000)] false := by
  classical
  subst hcap hrc
  rw [fl4DecodeUntypedInvocationVirt_other (by
    simp [fl4UntypedVirtRefused, Fl4SpecA64.the, dataToNat, unat])]
  unfold fl4DecodeUntypedInvocation decodeUntypedInvocationWith
  refine ⟨?w, ?_, ?e⟩
  rotate_left
  simp only [NonDetE.returnOk, ndE_pure_bindA]
  wU
  wW
  wW
  have hT : (fl4DataToObjType (Z := Unit) (the witArgsU[0]?)).run τ = ({(.ok .endpointObject, τ)}, False) := by
    rw [fl4DataToObjType_runA]
    simp [witArgsU, Fl4SpecA64.the, objTypeOfA]
  rw [run_bind_okA hT]
  wU
  wW
  wW
  wW
  rw [ite_eq_left (show dataToNat (the witArgsU[3]?) = 0 by simp [witArgsU, Fl4SpecA64.the, dataToNat, unat])]
  simp only [ndE_pure_bindA]
  rw [ite_eq_left (show isCnodeCap (the [Cap.cnodeCap (specPtr (bwv RRb)) 13 (bitsOfA 0 51)][0]?) = true by
    simp [isCnodeCap, Fl4SpecA64.the])]
  wW
  wW
  wW
  have hME : ∀ slots : List CslotPtr, (∀ sl ∈ slots, getCap (Z := Unit) sl τ = ({(.nullCap, τ)}, False)) →
      (NonDetE.mapMEx (ensureEmpty (Z := Unit)) slots).run τ = ({(.ok (), τ)}, False) := fun slots h => by
    rw [mapMEx_ensureEmpty_runA τ (fun _ => .nullCap) slots h]
    simp
  rw [run_bind_okA (hME _ ?_)]
  have hnc : decide (¬ ∃ x, τ.cdt x = some (w1RrSlotA 53)) = true :=
    decide_eq_true (by rw [hcdt]; exact wit_ut_nochild)
  have hcr := run_liftEA (ε := SyscallError) (constOnFailure_runA τ (w1RrSlotA 53))
  rw [hnc] at hcr
  erw [run_bind_okA hcr]
  simp only [ndE_pure_bindA, if_true]
  wW
  wW
  rfl
  all_goals first
    | exact hlbl
    | (congr 1 <;> first | rfl | decide +kernel)
    | (simp [witArgsU, Fl4SpecA64.the, dataToNat, unat, isFrameType, objSize, fl4ObjBitsApi, bitsOf, natToCref, wordBits, untypedMaxBits, objBitsApi, endpointBits]; done)
    | (simp [witArgsU, Fl4SpecA64.the, dataToNat, unat, OU.fan]; done)
    | (intro sl hsl
       simp [witArgsU, Fl4SpecA64.the, dataToNat, unat, objRefOf, bitsOf] at hsl
       subst hsl
       exact getCap_rootNullU hk rootCs_null1000)


/-- **The Endpoint (`2`, size `0`) decodes as in `wit_decS`.** -/
theorem ut_decPin_ep : UtDecPin 2#u64 0#u64 .endpointObject 0 :=
  ⟨fun OU {_} {_} hl hk hcdt {_} hrc => wit_decS OU hl hk hcdt rfl hrc⟩

variable {mn mu r now mt sl : U64} {uw : U64 → U64}
local notation "SU" => witSuN mn mu r wNow mt sl uw

theorem exAt_witExtra0 : exAtA witExtra 0 = bwv (RRb + 64) := by simp [exAtA, witExtra, Aeneas.Std.Array.make]
theorem exAt_witExtra1 : exAtA witExtra 1 = 0#u64 := by simp [exAtA, witExtra, Aeneas.Std.Array.make]
theorem exAt_witExtra2 : exAtA witExtra 2 = 0#u64 := by simp [exAtA, witExtra, Aeneas.Std.Array.make]

/-- The extra caps: exactly the root CNode cap of slot 2. -/
theorem wit_excapsU {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb)
    {excaps : List (Fl4SpecA64.Cap × CslotPtr)}
    (hx : ExtraOKA th (bL.mem SU) witExtra excaps) :
    ∃ y, excaps = [y] ∧ cslotAddrA y.2 = bwv (RRb + 64) ∧ y.1 = absCapA (.CNode (bwv RRb) 13#u64 51#u64 0#u64) := by
  obtain ⟨-, H⟩ := ExtraOKA.xc hP hx
  rw [exAt_witExtra0, exAt_witExtra1, exAt_witExtra2] at H
  have ne : bwv (RRb + 64) ≠ 0#u64 := by
    intro h
    have := congrArg UScalar.val h
    rw [bwv_val (by omega)] at this
    simp at this
  obtain ⟨h0a, h0b⟩ := H 0 (bwv (RRb + 64)) rfl
  obtain ⟨h1a, -⟩ := H 1 0#u64 rfl
  have l1 : excaps.length ≤ 1 := h1a.1 rfl
  have l0 : ¬ excaps.length ≤ 0 := fun h => ne (h0a.2 h)
  rcases excaps with _ | ⟨y, _ | ⟨y', t⟩⟩
  · exact absurd (le_refl _) l0
  · obtain ⟨hx0, hcap, -⟩ := h0b y rfl
    refine ⟨y, rfl, hx0.symm, ?_⟩
    rw [capAtA_eq (st := bst), sl2_cap (c0 := WitMsg.retypeN mn mu)] at hcap
    exact (show absCapA (.CNode (bwv RRb) 13#u64 51#u64 0#u64) = y.1 from hcap).symm
  · simp at l1

theorem wit_msgLenU : msgLenA witInfoU (bwv IPb) = 6#u64 := by
  have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
  have ne : (bwv IPb) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vIP] at this
    simp at this
  unfold msgLenA witInfoU
  rw [n, if_pos (by scalar_tac), if_neg ne]

theorem wit_argsUeq (U : UtUw uw) {argsU : List U64}
    (hlen : (msgLenA witInfoU (bwv IPb)).val = argsU.length)
    (hargs : ∀ (i : U64) x, argsU[i.val]? = some x → msg.syscall_arg bst SU (bL.curW SU) (bwv IPb) i = ok x) :
    argsU = [mn, mu, 0#u64, 0#u64, 1000#u64, 1#u64] := by
  rw [wit_msgLenU] at hlen
  have hc : bL.curW SU = bwv RTb := curW2
  rw [hc] at hargs
  have arg : ∀ (i k : U64), i.val < 4 → msg.msg_register i = ok k → k.val < 6 →
      msg.syscall_arg bst SU (bwv RTb) (bwv IPb) i = ok (witRtW (WitMsg.retypeN mn mu) (256 + 8 * k.val)) := fun i k hi e hk => by
    unfold msg.syscall_arg
    have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
    rw [n, if_pos (by scalar_tac), e, bind_ok, regW2 (c0 := WitMsg.retypeN mn mu) k hk]
  have buf : ∀ (i : U64) (k : U64) (hk : k.val < 512), i.val = 4 ∨ i.val = 5 →
      msg.syscall_arg bst SU (bwv RTb) (bwv IPb) i = ok (uw (bwv (IPb + 8 * k.val))) → True := fun _ _ _ _ _ => trivial
  have a0 : msg.syscall_arg bst SU (bwv RTb) (bwv IPb) 0#u64 = ok mn := by
    rw [arg 0#u64 2#u64 (by simp) (by simp [msg.msg_register, layout.reg.X2]) (by simp)]
    simp [witRtW, WitMsg.retypeN]
  have a1 : msg.syscall_arg bst SU (bwv RTb) (bwv IPb) 1#u64 = ok mu := by
    rw [arg 1#u64 3#u64 (by simp) (by simp [msg.msg_register, layout.reg.X3]) (by simp)]
    simp [witRtW, WitMsg.retypeN]
  have a2 : msg.syscall_arg bst SU (bwv RTb) (bwv IPb) 2#u64 = ok 0#u64 := by
    rw [arg 2#u64 4#u64 (by simp) (by simp [msg.msg_register, layout.reg.X4]) (by simp)]
    simp [witRtW, WitMsg.retypeN]
  have a3 : msg.syscall_arg bst SU (bwv RTb) (bwv IPb) 3#u64 = ok 0#u64 := by
    rw [arg 3#u64 5#u64 (by simp) (by simp [msg.msg_register, layout.reg.X5]) (by simp)]
    simp [witRtW, WitMsg.retypeN]
  have ne : (bwv IPb) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vIP] at this
    simp at this
  have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
  have a4 : msg.syscall_arg bst SU (bwv RTb) (bwv IPb) 4#u64 = ok 1000#u64 := by
    have v : (bwv (IPb + 40)).val = IPb + 40 := bwv_val (by omega)
    unfold msg.syscall_arg
    rw [n, if_neg (by scalar_tac), if_pos (by simpa using ne)]
    simp only [lift, bind_ok]
    rw [show core.num.U64.wrapping_add 4#u64 1#u64 = 5#u64 from rfl,
      bufGet (c0 := WitMsg.retypeN mn mu) (k := 5#u64) (b := bwv (IPb + 40)) (by simp) (by rw [v]; simp), U.off _ v]
  have a5 : msg.syscall_arg bst SU (bwv RTb) (bwv IPb) 5#u64 = ok 1#u64 := by
    have v : (bwv (IPb + 48)).val = IPb + 48 := bwv_val (by omega)
    unfold msg.syscall_arg
    rw [n, if_neg (by scalar_tac), if_pos (by simpa using ne)]
    simp only [lift, bind_ok]
    rw [show core.num.U64.wrapping_add 5#u64 1#u64 = 6#u64 from rfl,
      bufGet (c0 := WitMsg.retypeN mn mu) (k := 6#u64) (b := bwv (IPb + 48)) (by simp) (by rw [v]; simp), U.win _ v]
  rcases argsU with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, t⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  have e0 := ok_inj_ff ((hargs 0#u64 x0 rfl).symm.trans a0)
  have e1 := ok_inj_ff ((hargs 1#u64 x1 rfl).symm.trans a1)
  have e2 := ok_inj_ff ((hargs 2#u64 x2 rfl).symm.trans a2)
  have e3 := ok_inj_ff ((hargs 3#u64 x3 rfl).symm.trans a3)
  have e4 := ok_inj_ff ((hargs 4#u64 x4 rfl).symm.trans a4)
  have e5 := ok_inj_ff ((hargs 5#u64 x5 rfl).symm.trans a5)
  rw [e0, e1, e2, e3, e4, e5]

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock ar1_total ar1_plat) in
theorem wit_utScopeU {ot : ApiObjectType} {sz : Nat} (hdp : UtDecPin mn mu ot sz) (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw) {Z : XSetsA} {τ : State Unit}
    (hZ : Z.th = w1ThA KB IB 1) (hZc : Z.Cs = witZA.Cs) (hcdt : τ.cdt = w1CdtA) (hkh : τ.kheap = (witSAuN mn mu wNow mt sl uw).kheap)
    {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved} {e : Aeneas.Std.Array obj.Slot 3#usize}
    {mi : MessageInfo} {sl' : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef}
    {argsU : List U64}
    (h1 : msg.msg_info bst SU (bL.curW SU) = ok info) (h2 : msg.lookup_ipc_buffer bst SU false (bL.curW SU) = ok buf)
    (h3 : cspace.lookup_slot bst SU (bL.curW SU) (bL.mem SU (regWA (bL.curW SU) layout.reg.CAP)) = ok (.Ok r1))
    (h4 : ipc.lookup_extra_caps bst SU (bL.curW SU) buf info = ok (.Ok e))
    (S : SiteA bst Z (w1OS KB IB 1) SU τ info buf r1.slot e mi sl' c excaps buffer argsU)
    (a : WA) (calling blocking donate : Bool) :
    ∃ Out, UtScopeA bst (fun _ _ => True) Fl4SpecA64.fl4A64Platform.numNodes Z (w1OS KB IB 1) AR1 SU a τ
      info.label (msgLenA info buf) r1.slot blocking calling donate false buf e Out := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := wit_prefixU U h1 h2 h3 h4
  have hP := S.place
  have hsl' : sl' = w1RrSlotA 53 :=
    (cslotAddrA_inj hP (by rw [hZ]; exact w1RrSlotA_abs 53) S.F.pin.habs
      ((cslotAddr_rrA layA layK lay1 (j := 53) (by norm_num)).trans S.F.pin.hslot)).symm
  subst hsl'
  have hargs := wit_argsUeq U S.F.len S.F.args
  have hc : c = .untypedCap false (specPtr (bwv UTb)) 20 0 := by
    have h := S.F.cap.2
    rw [wit_capU] at h
    exact h.symm
  obtain ⟨y, hy, hya, hy1⟩ := wit_excapsU hP S.F.extra
  subst hargs hy hc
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
    rw [S.F.lab]; exact ut_labelA _
  have hlbl' := hlbl.2 (by simp [witInfoU, fl4_abi.label.UntypedRetype])
  obtain ⟨inv, hd, -⟩ := hdp.dec OU hlbl' hk' hcdt (rc := y.1) hy1
  exact ⟨_, UtScopeA.retypeRst (blk := blocking) (call := calling) (don := donate) (hslot := S.hOS) (hcov := S.cov) (hext := S.hext) (hslc := wit_capU)
    (sl := w1RrSlotA 53) (hsl := S.F.pin.hslot) (hsrc := S.F.cnode) (vi := 0#u64) (hvi := rfl)
    (hvirt := ⟨fun _ => OU.virt, fun _ => rfl⟩) (hfan := OU.fan) (slbl := specLabelWord (fl4LabelOf mi.miLabel))
    (hlbl := hlbl) (hlen := S.F.len) (hargs := S.F.args) (hex := S.F.extra)
    (hnochild := by rw [hcdt]; exact wit_ut_nochild) (inv := inv) (hdecS := hd)
    (hVP := fun a1 => ⟨(Fl4ProofsA64.P3.Wit3.ar1_vcpuPlat O).midr a1, (Fl4ProofsA64.P3.Wit3.ar1_vcpuPlat O).vtr a1,
      (Fl4ProofsA64.P3.Wit3.ar1_vcpuPlat O).gic a1⟩)
    (k := fun i => if i = 256#u64 then bwv KTe else 0#u64)
    (hKt := fun a1 i _ => by
      show (if (0#u64 : U64) = 0#u64 ∧ i = 256#u64 then ok (bwv KTe) else ok 0#u64) =
        ok (if i = 256#u64 then bwv KTe else 0#u64)
      by_cases h : i = 256#u64 <;> simp [h])
    (hK0 := fun i hi => by
      have : i ≠ 256#u64 := by rintro rfl; simp at hi
      simp [this]) (hnN := le_refl _) (h1 := O.nodes)
    (hCs := fun c hc => wit_hCs O c (hZc ▸ hc)) (hS := Or.inr rfl) (hIpa := (⟨40#u64, rfl, by rw [O.ipaBits]; rfl⟩ : S2IpaE AR1 a)) (hchunk := O.chunk)
    (hPost := fun h => absurd rfl h)
    (hpin := DecPinA.of_frontA S.F.pin (fun cptr => run_liftME_okA hd))⟩

end

end Fl4ProofsA64.P3.Wit
