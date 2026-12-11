/-
P4 (DESIGN.md §9), confidentiality **W12-S1, AArch64: the closed Send entry at the pair** (`ConfEntrySendTopA`, over `ConfEntrySendB`, `ConfEntrySendDecA`).

The fourth closed AArch64 Rust-level two-run non-interference theorem, on `kernelEntrySend_recGA` at the witness (a `Send` / `NBSend` of the root task's CNode Copy of
its own root CNode, `CesQF` frame calculus of `ConfEntrySendA` / `B`), at the pair `witS … mt` / `witS … mt'` (the stores differ in the idle SC's budget).

* `IsCnW`, `cest_F`: the witness's CNode objects, and `CesF running` at the post-budget state `tsS (witSA …)`; `cest_outs_budgetOk`: `fl4BudgetOk` has the one outcome `tsS`.
* `CestPre`, `cest_facts`, `cest_pre`: P3's `wit_postBudget` / `wit_invoke_okVm` prefix (copied, P3 unchanged): at the post-budget state the message info, the front end,
  the message words and the CNode Copy decode have explicit one-outcome equalities, with the facts `cesd_fl4Decode` needs (Copy label, five words, an extra cap, a CNode cap).
* `cest_pair`: the two runs' front-end values and decode outcomes agree (`CesAgE` of the pieces) and the decoded `insertCall` is `CesRC` / `IsCn`.
* `cest_core`: every outcome pair of `kOpA e >>= fl4Finish` from the pair is `ReadsEquiv` and `AffectsEquiv` (`cesb_handle`, `outs_fl4Finish`, the finish's `MrVar` form).
* `witPair_send_closed`: P3's `SendEntryHyps.concl` at both stores and `cest_core`.

Named premises: [P] `OpaqueWA`, the witness's `WitUw` / clock / shape facts, and P3's `hI` (`irqOracle` is the VGIC maintenance interrupt: the `poll` field of the P3 scope; the
invocation never reaches it). No [J], no [W]. New module.
-/
import Fl4ProofsA64.P4.ConfEntrySendB
import Fl4ProofsA64.P4.ConfEntrySendDecA
import Fl4ProofsA64.P4.ConfEntryRunExitA
import Fl4ProofsA64.P3.A64Wit2TopA

set_option maxHeartbeats 4000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

noncomputable section

/-! ### The CNode objects of the witness, and `CesF` at the post-budget state -/

section
variable {sl : U64} {uw : U64 → U64}

/-- The CNode objects of the witness world (off the idle SC the heap does not depend on the budget). -/
def IsCnW (sl : U64) (uw : U64 → U64) (p : ObjRef) : Prop :=
  ∃ sz cn, (witISA 0#u64 sl uw).kheap p = some (.cnode sz cn)

theorem cest_rr_ne_rt : specPtr (bwv RRb) ≠ specPtr (bwv RTb) := fun h => by
  have := congrArg UScalar.val (specPtr_inj h)
  rw [vRR, vRT] at this
  revert this
  norm_num

theorem cest_rr (m : U64) : (witISA m sl uw).kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)) := by
  show Function.update (w1KA KB IB 1 wNow m sl) (specPtr (bwv RTb)) (some (.tcb (witTcbA WitMsg.copy))) (specPtr (bwv RRb)) = _
  rw [Function.update_of_ne cest_rr_ne_rt]
  exact w1KA_rr

theorem cest_isCn (m : U64) {p : ObjRef} (h : IsCnW sl uw p) : ∃ sz cn, (witISA m sl uw).kheap p = some (.cnode sz cn) := by
  obtain ⟨sz, cn, hk⟩ := h
  have hp : p ≠ idleScPtr := fun e => by rw [e, witISA_idleSc] at hk; cases hk
  exact ⟨sz, cn, (witISA_kheap_ne (mt := 0#u64) (mt' := m) hp).trans hk⟩

/-- Every `CNode` cap of the root CNode's slots names the root CNode. -/
def isRrCN : capability.Cap → Bool
  | .CNode p _ _ _ => decide (p = bwv RRb)
  | _ => true

theorem cest_isRrCN (nc i : Nat) : isRrCN (BootWit.capOf nc i) = true := by
  unfold BootWit.capOf slotC
  by_cases h1 : i < 16
  · rw [if_pos h1]
    have : ∀ j < 16, isRrCN (fixC j).1 = true := by decide
    exact this i h1
  · rw [if_neg h1]
    by_cases h2 : i < 16 + nc
    · rw [if_pos h2]; rfl
    · rw [if_neg h2]
      by_cases h3 : 37 ≤ i - (16 + nc)
      · rw [tailC_big h3]; rfl
      · have : ∀ j < 37, isRrCN (tailC j).1 = true := by decide
        exact this _ (by omega)

theorem cest_capOf (nc i : Nat) {o : ObjRef} {b : Nat} {g : List Bool} (h : absCapA (BootWit.capOf nc i) = Cap.cnodeCap o b g) :
    o = specPtr (bwv RRb) := by
  have hr := cest_isRrCN nc i
  generalize BootWit.capOf nc i = cp at h hr
  cases cp with
  | CNode p r gs gd =>
    have hp : p = bwv RRb := of_decide_eq_true hr
    simp only [absCapA, Cap.cnodeCap.injEq] at h
    rw [← h.1, hp]
  | _ => simp [absCapA] at h

theorem cest_empty {n : Nat} {c : CnodeIndex} {y : Cap} (h : Fl4SpecA64.emptyCnode n c = some y) : y = .nullCap := by
  unfold Fl4SpecA64.emptyCnode at h
  split_ifs at h
  exact (Option.some.inj h).symm

theorem cest_tcbCaps {t : Tcb} (ht : t = rootTcbA ∨ t = witTcbA WitMsg.copy) {c : CnodeIndex} {x : Cap} (h : tcbCnodeMap t c = some x) :
    x = absCapA (rtCapA 0) ∨ x = absCapA (rtCapA 1) ∨ x = absCapA (rtCapA 2) ∨ x = .nullCap := by
  have key : t.tcbCtable = absCapA (rtCapA 0) ∧ t.tcbVtable = absCapA (rtCapA 1) ∧ t.tcbIpcframe = absCapA (rtCapA 2) ∧
      t.tcbFaultHandler = .nullCap ∧ t.tcbTimeoutHandler = .nullCap ∧ t.tcbExt.tcbStage2 = .nullCap ∧
      t.tcbExt.tcbHighVSpace = .nullCap := by
    rcases ht with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨k0, k1, k2, k3, k4, k5, k6⟩ := key
  rcases tcbCnodeMap_mem h with e | e | e | e | e | e | e
  · exact Or.inl (e.trans k0)
  · exact Or.inr (Or.inl (e.trans k1))
  · exact Or.inr (Or.inr (Or.inl (e.trans k2)))
  · exact Or.inr (Or.inr (Or.inr (e.trans k3)))
  · exact Or.inr (Or.inr (Or.inr (e.trans k4)))
  · exact Or.inr (Or.inr (Or.inr (e.trans k5)))
  · exact Or.inr (Or.inr (Or.inr (e.trans k6)))

/-- **Every CNode cap stored in a CNode or TCB of the witness names a CNode of the witness.** -/
theorem cest_valid (m : U64) {p : ObjRef} {c : CnodeIndex} {x : Cap} (h : capIn ((witISA m sl uw).kheap p) c = some x)
    {o : ObjRef} {b : Nat} {g : List Bool} (e : x = Cap.cnodeCap o b g) : IsCnW sl uw o := by
  cases hk : (witISA m sl uw).kheap p with
  | none => rw [hk] at h; simp [capIn] at h
  | some ko =>
    rw [hk] at h
    rcases witI_kind hk with ⟨-, -, t, ht, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, hko⟩
    · have h' : tcbCnodeMap t c = some x := h
      rcases cest_tcbCaps ht h' with hx | hx | hx | hx
      · rw [hx] at e
        have e0 : absCapA (rtCapA 0) = Cap.cnodeCap (specPtr (bwv RRb)) 13 (bitsOfA 0 51) := by simp [rtCapA, absCapA]
        rw [e0] at e
        obtain ⟨rfl, -, -⟩ := Cap.cnodeCap.inj e
        exact ⟨13, rootCsA 1, cest_rr 0#u64⟩
      · rw [hx] at e; simp [rtCapA, absCapA] at e
      · rw [hx] at e; simp [rtCapA, absCapA] at e
      · rw [hx] at e; cases e
    · simp [capIn] at h
    · have h' : tcbCnodeMap (idleTcbA idleScPtr) c = some x := h
      have hx : x = .nullCap := by
        rcases tcbCnodeMap_mem h' with e' | e' | e' | e' | e' | e' | e' <;> exact e'.trans rfl
      rw [hx] at e; cases e
    · have h' : (if wellFormedCnodeN 0 (Fl4SpecA64.emptyCnode 0) then Fl4SpecA64.emptyCnode 0 c else none) = some x := h
      by_cases hw : wellFormedCnodeN 0 (Fl4SpecA64.emptyCnode 0)
      · rw [if_pos hw] at h'
        have hx := cest_empty h'
        rw [hx] at e; cases e
      · rw [if_neg hw] at h'; cases h'
    · rcases hko with rfl | rfl | rfl | ⟨-, rfl⟩ | rfl
      · have h' : (if wellFormedCnodeN 13 (rootCsA 1) then rootCsA 1 c else none) = some x := h
        rw [if_pos (rootCsA_wf 1)] at h'
        unfold rootCsA at h'
        split_ifs at h'
        have hx := (Option.some.inj h').symm
        rw [hx] at e
        rw [cest_capOf _ _ e]
        exact ⟨13, rootCsA 1, cest_rr 0#u64⟩
      all_goals simp [capIn] at h

theorem cest_I {m : U64} {s : State Unit} (hk : s.kheap = (witISA m sl uw).kheap) (hct : s.curThread = specPtr (bwv RTb)) :
    CesI (IsCnW sl uw) s where
  idle := ⟨_, _, by rw [hk]; exact witISA_idleSc m⟩
  ct := hct
  isCn := fun p hp => by rw [hk]; exact cest_isCn m hp
  valid := fun p c x h o b g e => by rw [hk] at h; exact cest_valid m h e

/-- **`CesF running` at the state after the timestamp.** -/
theorem cest_F (m : U64) : CesF (IsCnW sl uw) sl .running (tsS (witSA wNow m sl uw)) := by
  have hP := cere_finPre (sl := sl) (uw := uw) (m := m) (s := witSA wNow m sl uw) rfl
  obtain ⟨-, hkh, -⟩ := cere_tsFacts (sl := sl) (uw := uw) (m := m) (s := witSA wNow m sl uw) rfl
  exact { base := cest_I hkh hP.ct, cs := hP.cs, rq := hP.rq, act := hP.act, rt := hP.rt, cons := hP.cons, tcb := hP.tcb,
          sc := hP.sc, nb := hP.nb }

theorem cest_Sm (mt mt' : U64) : CesSm (witSA wNow mt sl uw) (witSA wNow mt' sl uw) := by
  have hk : (witSA wNow mt' sl uw).kheap = Function.update (witSA wNow mt sl uw).kheap idleScPtr ((witSA wNow mt' sl uw).kheap idleScPtr) := by
    funext p
    by_cases hp : p = idleScPtr
    · subst hp; rw [Function.update_self]
    · rw [Function.update_of_ne hp]; exact witISA_kheap_ne (uw := uw) hp
  refine ⟨(witSA wNow mt' sl uw).kheap idleScPtr, ?_⟩
  show witSA wNow mt' sl uw = {witSA wNow mt sl uw with kheap := Function.update (witSA wNow mt sl uw).kheap idleScPtr ((witSA wNow mt' sl uw).kheap idleScPtr)}
  rw [← hk]
  rfl

theorem cest_Sm_ts (mt mt' : U64) : CesSm (tsS (witSA wNow mt sl uw)) (tsS (witSA wNow mt' sl uw)) := by
  obtain ⟨o, h⟩ := cest_Sm (sl := sl) (uw := uw) mt mt'
  refine ⟨o, ?_⟩
  rw [h]
  rfl

theorem cest_Q {mt mt' : U64} : CesQF (IsCnW sl uw) sl .running (tsS (witSA wNow mt sl uw)) (tsS (witSA wNow mt' sl uw)) :=
  ⟨cest_Sm_ts mt mt', cest_F mt⟩


/-! ### The budget step, and the P3 prefix at the post-budget state -/

theorem cest_outs_budgetOk (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (m : U64) :
    Outs (fl4BudgetOk : SMonad Unit Bool) (witSA wNow m sl uw) {(true, tsS (witSA wNow m sl uw))} := by
  have hP := cere_finPre (sl := sl) (uw := uw) (m := m) (s := witSA wNow m sl uw) rfl
  have hsuf : fl4RefillSufficient 0 (refillHd (rootScA wNow sl)) = true := by
    simp [fl4RefillSufficient, refillCapacity, refillHd, rootScA, O.hag, hsl, Fl4SpecA64.the]
  unfold fl4BudgetOk
  refine Outs.bind1 (outs_fl4UpdateTimestamp (witSA wNow m sl uw)) ?_
  unfold fl4CheckBudgetRestart
  refine Outs.bind1 (outs_fl4CheckBudget (s := tsS (witSA wNow m sl uw)) hP.cs hP.sc hP.cons hsuf O.nd) ?_
  refine Outs.bind1 (Outs.gets' (fun s : State Unit => s.curThread) _) ?_
  have hg : getTcb (Z := Unit) (tsS (witSA wNow m sl uw)).curThread (tsS (witSA wNow m sl uw)) = some (witTcbA WitMsg.copy) := by
    simp [getTcb, readObject, hP.ct, hP.tcb]
  have hg2 : Outs (getThreadState (tsS (witSA wNow m sl uw)).curThread : SMonad Unit ThreadState) (tsS (witSA wNow m sl uw))
      {((witTcbA WitMsg.copy).tcbState, tsS (witSA wNow m sl uw))} := by
    unfold getThreadState threadGet
    exact Outs.bind1 (Outs.getsThe' _ hg) (Outs.pure' _ _)
  refine Outs.bind1 hg2 ?_
  refine Outs.bind1 (Outs.when_false (by simp) _) ?_
  exact Outs.pure' _ _

end

/-! ### The P3 prefix (copied from `A64Wit2bBodyA`, which stays unchanged) -/

section
local instance witPlainB' : PlainStore bst := ⟨fun _ => rfl⟩

local notation "SL2" => (bwv (RRb + 64))
local notation "RC" => capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64

/-- The values of the witness's `Send` invocation at the post-budget state `τ`: one-outcome message info, front end, message words and CNode Copy decode (`dec`:
the decode alone, on the front-end values), and the facts `cesd_fl4Decode` takes. -/
structure CestPre (τ : State Unit) (cptr : CapRef) (mi : MessageInfo) (sl2 : CslotPtr) (c : Cap) (excaps : List (Cap × CslotPtr))
    (buffer : Option ObjRef) (args : List Data) (anc : Cap) (ss sd : CslotPtr) : Prop where
  hmi : getMessageInfo (Z := Unit) (specPtr (bwv RTb)) τ = ({(mi, τ)}, False)
  front : (frontSpecA (specPtr (bwv RTb)) cptr mi).run τ = ({(.ok (sl2, c, excaps, buffer), τ)}, False)
  hargs : getMrs (Z := Unit) (specPtr (bwv RTb)) buffer mi τ = ({(args, τ)}, False)
  dec : (fl4DecodeInvocation (Z := Unit) false false mi.miLabel args cptr sl2 c excaps buffer).run τ =
    ({(.ok (.invokeCNode (.insertCall anc ss sd)), τ)}, False)
  shape : ∃ p n g, c = Cap.cnodeCap p n g
  lab : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = GenInvocationLabels.cnodeCopy
  hL : 5 ≤ args.length
  hexl : 0 < excaps.length

theorem CestPre.decSpec {τ : State Unit} {cptr : CapRef} {mi : MessageInfo} {sl2 : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)}
    {buffer : Option ObjRef} {args : List Data} {anc : Cap} {ss sd : CslotPtr} (P : CestPre τ cptr mi sl2 c excaps buffer args anc ss sd) :
    (decSpecA false (specPtr (bwv RTb)) cptr mi (sl2, c, excaps, buffer)).run τ =
      ({(.ok (.invokeCNode (.insertCall anc ss sd)), τ)}, False) := by
  unfold decSpecA
  dsimp only
  rw [run_bind_okA (run_liftEA P.hargs)]
  exact P.dec

theorem cest_lab : genInvocationType (specLabelWord (fl4LabelOf (24#u64 : U64).bv)) = GenInvocationLabels.cnodeCopy := by
  rw [fl4LabelOf_bvA]
  show genInvocationType (specLabelWord (labNA 24)) = _
  have e : labNA 24 = Fl4Label.spec (.genInvocationLabel .cnodeCopy) := rfl
  rw [e]
  show genInvocationType (BitVec.ofNat 64 (InvocationLabel.genInvocationLabel GenInvocationLabels.cnodeCopy).fromEnum) = _
  unfold genInvocationType
  rw [invocationType_fromEnumA]

theorem cest_cp {r mt sl : U64} {uw : U64 → U64} :
    bL.mem (witS r wNow mt sl uw) (regWA (bL.curW (witS r wNow mt sl uw)) layout.reg.CAP) = 2#u64 := by
  rw [curW2]
  have e : layout.reg.CAP = 0#u64 := by simp [layout.reg.CAP, layout.reg.X0]
  rw [e, wit_regWord 0#u64 (by simp)]
  simp [witRtW, WitMsg.copy]

set_option maxHeartbeats 4000000 in
/-- **The witness's `Send` invocation at the post-budget state** (`wit_invoke_okVm`'s prefix): the values `CestPre` names. -/
theorem cest_facts {Z : XSetsA} {r mt sl : U64} {uw : U64 → U64} (U : WitUw uw) {ab : WA}
    {τ : Fl4SpecA64.State Unit} (Jr : WitJ Z WitMsg.copy r wNow mt sl uw (witS r wNow mt sl uw) ab τ) :
    ∃ mi sl2 c excaps buffer args anc ss sd, CestPre τ (toBl (2#u64 : U64).bv) mi sl2 c excaps buffer args anc ss sd := by
  have cp := cest_cp (r := r) (mt := mt) (sl := sl) (uw := uw)
  have einfo : msg.msg_info bst (witS r wNow mt sl uw) (bL.curW (witS r wNow mt sl uw)) =
      ok { label := 24#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 } := by
    rw [curW2]; exact wit_msgInfo
  have ebuf : msg.lookup_ipc_buffer bst (witS r wNow mt sl uw) false (bL.curW (witS r wNow mt sl uw)) =
      ok (bwv IPb) := by rw [curW2]; exact wit_ipcBuffer
  have elr : cspace.lookup_slot bst (witS r wNow mt sl uw) (bL.curW (witS r wNow mt sl uw)) 2#u64 =
      ok (.Ok { slot := SL2, bits_left := 0#u64 }) := by
    rw [curW2]; exact wit_lookupSlot (by simp) (by rw [sl2v]; simp)
  have eex : ipc.lookup_extra_caps bst (witS r wNow mt sl uw) (bL.curW (witS r wNow mt sl uw)) (bwv IPb)
      { label := 24#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 } = ok (.Ok witExtra) := by
    rw [curW2]; exact wit_extraCaps U
  obtain ⟨mi, sl', c, excaps, buffer, argsU, Q⟩ := Jr.siteA einfo ebuf elr eex
  have F := Q.F
  have ct : τ.curThread = specPtr (bL.curW (witS r wNow mt sl uw)) := Jr.j.1.sch.curThread
  have ct' : τ.curThread = specPtr (bwv RTb) := ct.trans (by rw [curW2])
  obtain ⟨p, rx, gs, g, hslc⟩ : ∃ p rx gs g, capA bst (witS r wNow mt sl uw) SL2 = .CNode p rx gs g :=
    ⟨_, _, _, _, sl2_cap⟩
  obtain ⟨s', hdec⟩ := wit_decodeOk (r := r) (now := wNow) (mt := mt) (sl := sl) U AR1 ab false false false
  have hlen : msgLenA { label := 24#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 }
      (bwv IPb) = 5#u64 := by
    unfold msgLenA
    have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
    have ne : (bwv IPb) ≠ 0#u64 := fun e => by
      have := congrArg UScalar.val e
      rw [vIP] at this
      simp at this
    simp [n, ne]
  obtain ⟨X⟩ := Jr.cnCopy_armA Q hslc (Or.inl (by rw [Fl4ProofsA64.P3.u64_eq_iffA]; have := lblA_copy; simpa using this.symm))
    (bB := false) (bC := false) (bD := false) (s' := s') (a' := ab)
    (by rw [hlen, show capA bst (witS r wNow mt sl uw) SL2 = RC from sl2_cap]; exact hdec)
  have htZ : bL.curW (witS r wNow mt sl uw) ∈ Z.T := Jr.sr.curT
  have hth : Z.th (bL.curW (witS r wNow mt sl uw)) = some .tcb := (Jr.j.1.thT _).2 htZ
  obtain ⟨lr, elr', se, hse, hrel⟩ := spec_existsA
    (lookup_slot_refinesA Z.th (witS r wNow mt sl uw) τ Jr.j.1.st Jr.j.1.cv _ hth 2#u64)
  obtain rfl := ok_inj_ff (elr'.symm.trans elr)
  cases se with
  | error _ => exact hrel.1.elim
  | ok v =>
  obtain ⟨sl2, rest⟩ := v
  obtain ⟨⟨hsl, -⟩, q, hq1, hq, -⟩ := hrel
  have esl : sl2 = sl' := cslotAddrA_inj Q.place ⟨q, hq1, Or.inl hq⟩ F.pin.habs (hsl.symm.trans F.pin.hslot)
  subst esl
  have lcs := lcs_okA (ofBl (toBl (2#u64 : U64).bv)) hse F.pin.hcap
  have front : (frontSpecA τ.curThread (toBl (2#u64 : U64).bv) mi).run τ =
      ({(.ok (sl2, c, excaps, buffer), τ)}, False) := by
    rw [ct]
    have eb := F.pin.hbuf
    have ex := F.pin.hex
    rw [ct] at eb ex
    unfold frontSpecA
    rw [run_bind_okA lcs]
    dsimp only
    rw [run_bind_okA (run_liftEA eb), run_bind_okA ex]
    rfl
  obtain ⟨anc, -, -, hD⟩ := cnCopy_decodeEqA (mv := false) (call := false) (lbl := 24#u64) Jr F rfl
    (by simp) ⟨_, X.hCs.1, Or.inl X.hCs.2⟩ ⟨_, X.hCd.1, Or.inl X.hCd.2⟩ X.hsn X.hdn X.hn X.hslc X.hl4 X.hi X.hd0
    X.hres X.hx0 X.h0 X.h2 X.h3 X.hroot X.hsrc X.hcop
  have hlab : mi.miLabel = (24#u64 : U64).bv := F.lab
  have hex0 : 0 < excaps.length := by
    have ex0 : X.x0 = exAtA witExtra 0 := okinj (X.hx0.symm.trans (exAtA_idx0 witExtra))
    cases hcs : excaps with
    | nil => exact absurd (ex0.trans (F.extra.2.2 0 (by simp [hcs]) (by omega))) X.h0
    | cons y rest' => simp
  have hc' : CapRelA (capA bst (witS r wNow mt sl uw) SL2) c := F.cap
  rw [hslc] at hc'
  refine ⟨mi, sl2, c, excaps, buffer, argsU.map UScalar.bv, anc, X.ss, X.sd, ?_⟩
  refine
    { hmi := ?_, front := ?_, hargs := ?_, dec := hD _, shape := ?_, lab := ?_, hL := ?_, hexl := hex0 }
  · have := F.pin.hmi
    rw [ct'] at this
    exact this
  · rw [← ct']; exact front
  · have := F.pin.hargs
    rw [ct'] at this
    exact this
  · exact ⟨_, _, _, hc'.2.symm⟩
  · rw [hlab]; exact cest_lab
  · have := F.len
    rw [hlen] at this
    simp only [List.length_map]
    have h5 : (5#u64 : U64).val = 5 := rfl
    omega

set_option maxHeartbeats 4000000 in
/-- **The witness's `Send` at the post-budget state**, for any `rep` / `blocking` / `donate`: the capability register reads `2`, no outcome of
`fl4HandleInvocationR` throws, and the values of `CestPre`. -/
theorem cest_pre (O : OpaqueWA) {r mt sl : U64} {uw : U64 → U64} (U : WitUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : WClock a (witSA wNow mt sl uw).machineState) :
    ∃ mi sl2 c excaps buffer args anc ss sd,
      fl4BudgetOk (Z := Unit) (witSA wNow mt sl uw) = ({(true, tsS (witSA wNow mt sl uw))}, False) ∧
      getCapReg (Z := Unit) cap_register (tsS (witSA wNow mt sl uw)) =
        ({(toBl (2#u64 : U64).bv, tsS (witSA wNow mt sl uw))}, False) ∧
      (∀ rep calling blocking donate y, y ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
          (toBl (2#u64 : U64).bv)).run (tsS (witSA wNow mt sl uw))).1 → y.1 = .ok ()) ∧
      CestPre (tsS (witSA wNow mt sl uw)) (toBl (2#u64 : U64).bv) mi sl2 c excaps buffer args anc ss sd := by
  have cp := cest_cp (r := r) (mt := mt) (sl := sl) (uw := uw)
  have I := wit_entryIn O (r := r) (mt := mt) (uw := uw) hsl hr a ha
  obtain ⟨a1, hb, -⟩ := wit_budget_id O hsl hr a ha (uw := uw) (mt := mt) (r := r)
  have budget := JSyscallA.budgetOkSysA (AR' := fun _ _ => True) I.J I.hvp I.P I.hClock I.hnd I.C I.hC I.hNow I.hAr I.hmb
    (fun s1 a1 σ1 _ e _ _ _ _ _ _ _ suf => by
      rw [wit_hsuf O hsl e] at suf
      exact absurd (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst suf))).1 (by decide))
  obtain ⟨⟨b, sb, ab⟩, eb, τ, e1, -, tr⟩ := spec_existsA budget
  have ee := ok_inj_ff (eb.symm.trans hb)
  have hsb : sb = witS r wNow mt sl uw := congrArg (fun p => p.2.1) ee
  have hb1 : b = true := congrArg Prod.fst ee
  obtain ⟨Jr, -⟩ := tr hb1
  rw [hsb] at Jr
  have e1' : fl4BudgetOk (Z := Unit) (witSA wNow mt sl uw) = ({(true, τ)}, False) := by
    rw [hb1] at e1; exact e1
  have hτ : τ = tsS (witSA wNow mt sl uw) := by
    have := (cest_outs_budgetOk O hsl mt (uw := uw) (true, τ)).1 (by rw [e1']; exact Set.mem_singleton _)
    exact (Prod.mk.inj (Set.mem_singleton_iff.1 this)).2
  have htZ : bL.curW (witS r wNow mt sl uw) ∈ witZA.T := Jr.sr.curT
  obtain ⟨x, hk, -⟩ := Jr.ep.tcb _ htZ
  have ct : τ.curThread = specPtr (bL.curW (witS r wNow mt sl uw)) := Jr.j.1.sch.curThread
  have reg : x.tcbArch.tcbContext.userRegs cap_register =
      (bL.mem (witS r wNow mt sl uw) (regWA (bL.curW (witS r wNow mt sl uw)) layout.reg.CAP)).bv := by
    have e : Endp.regA (bL.curW (witS r wNow mt sl uw)) (regIdxA cap_register) =
        regWA (bL.curW (witS r wNow mt sl uw)) layout.reg.CAP := by
      unfold Endp.regA regWA
      rw [UScalar.eq_of_val_eq (show (regIdxA cap_register).val = layout.reg.CAP.val by
        simp [cap_register, capRegister, regIdxA, layout.reg.CAP, layout.reg.X0])]
    rw [← e]
    exact ((Jr.ep.at_tcb htZ hk).regs cap_register).symm
  have capRead : getCapReg (Z := Unit) cap_register τ = ({(toBl (2#u64 : U64).bv, τ)}, False) := by
    unfold getCapReg NonDet.liftM
    rw [nd_gets_bindSc, ct, nd_bind_singleA' (asUser_getRegister_eqA hk _), reg, cp]
    rfl
  obtain ⟨mi, sl2, c, excaps, buffer, args, anc, ss, sd, P⟩ := cest_facts U Jr
  have inv : ∀ rep calling blocking donate y, y ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
      (toBl (2#u64 : U64).bv)).run τ).1 → y.1 = .ok () := fun rep calling blocking donate y hy => by
    have := (wit_invoke_okVm U Jr rep calling blocking donate hk y (by rw [cp]; exact hy)).1
    exact this
  subst hτ
  exact ⟨mi, sl2, c, excaps, buffer, args, anc, ss, sd, e1', capRead, inv, P⟩


/-! ### The two runs' values agree (`CesAgE` of the pieces) -/

section
variable {IsCn : ObjRef → Prop}

theorem cest_lookupExtraCaps {th : ObjRef} (hp : ∀ s, CesI IsCn s → th ≠ idleScPtr) (buf : Option Data) (mi : MessageInfo) :
    CesAgE (CesQ IsCn) (CesQ IsCn) (fun l : List (Cap × CslotPtr) => ∀ e ∈ l, CesRC IsCn e.1)
      (lookupExtraCaps th buf mi : NonDetE (State Unit) Fault (List (Cap × CslotPtr))) := by
  unfold lookupExtraCaps
  refine CesAgE.bind (R := fun _ => True) (CesAgE.lift (ces_getExtraCptrs _ _)) (fun _ _ h => h) fun cptrs _ => ?_
  exact CesAgE.mono (CesAgE.mapME (fun cptr => CesAgE.handleE_throw _ (ces_lookupCapAndSlot hp cptr)) cptrs)
    (fun bs hbs e he => (hbs e he).1)

theorem cest_front {th : ObjRef} (hp : ∀ s, CesI IsCn s → th ≠ idleScPtr) (cptr : CapRef) (mi : MessageInfo) :
    CesAgE (CesQ IsCn) (CesQ IsCn)
      (fun t : CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef => CesRC IsCn t.2.1 ∧ ∀ e ∈ t.2.2.1, CesRC IsCn e.1)
      (frontSpecA th cptr mi) := by
  unfold frontSpecA
  refine CesAgE.bind (R := fun r : Cap × CslotPtr => CesRC IsCn r.1 ∧ IsCn r.2.1)
    (by unfold capFaultOnFailure; exact CesAgE.handleE_throw _ (ces_lookupCapAndSlot hp cptr)) (fun _ _ h => h) fun r hr => ?_
  obtain ⟨cap, slot⟩ := r
  refine CesAgE.bind (R := fun _ => True) (CesAgE.lift (ces_lookupIpcBuffer hp false)) (fun _ _ h => h) fun buffer _ => ?_
  refine CesAgE.bind (R := fun l : List (Cap × CslotPtr) => ∀ e ∈ l, CesRC IsCn e.1) (cest_lookupExtraCaps hp buffer mi)
    (fun _ _ h => h) fun excaps hex => ?_
  exact CesAgE.pure _ (fun _ _ h => h) ⟨hr.1, hex⟩

/-- **The two runs' front-end values and decode outcomes are the same**, and the decoded `insertCall` is `CesRC` / `IsCn`. -/
theorem cest_pair {sl : U64} {τ₁ τ₂ : State Unit} (h : CesQF IsCn sl .running τ₁ τ₂) {cptr : CapRef}
    {mi₁ mi₂ : MessageInfo} {sl₁ sl₂ : CslotPtr} {c₁ c₂ : Cap} {ex₁ ex₂ : List (Cap × CslotPtr)} {b₁ b₂ : Option ObjRef}
    {args₁ args₂ : List Data} {anc₁ anc₂ : Cap} {ss₁ ss₂ sd₁ sd₂ : CslotPtr}
    (P₁ : CestPre τ₁ cptr mi₁ sl₁ c₁ ex₁ b₁ args₁ anc₁ ss₁ sd₁) (P₂ : CestPre τ₂ cptr mi₂ sl₂ c₂ ex₂ b₂ args₂ anc₂ ss₂ sd₂) :
    mi₁ = mi₂ ∧ sl₁ = sl₂ ∧ c₁ = c₂ ∧ ex₁ = ex₂ ∧ b₁ = b₂ ∧ args₁ = args₂ ∧ anc₁ = anc₂ ∧ ss₁ = ss₂ ∧ sd₁ = sd₂ ∧
      CesRC IsCn anc₁ ∧ IsCn ss₁.1 ∧ IsCn sd₁.1 := by
  have hQ : CesQ IsCn τ₁ τ₂ := ⟨h.1, h.2.base⟩
  have hp : ∀ s : State Unit, CesI IsCn s → specPtr (bwv RTb) ≠ idleScPtr := fun _ _ => idleSc_ne_rt.symm
  have emi : mi₁ = mi₂ := by
    obtain ⟨e, -, -⟩ := ces_getMessageInfo (IsCn := IsCn) hp τ₁ τ₂ hQ (mi₁, τ₁)
      (by rw [P₁.hmi]; exact Set.mem_singleton _) (mi₂, τ₂) (by rw [P₂.hmi]; exact Set.mem_singleton _)
    exact e
  subst emi
  obtain ⟨ef, -, hR⟩ := cest_front (IsCn := IsCn) hp cptr mi₁ τ₁ τ₂ hQ (Except.ok (sl₁, c₁, ex₁, b₁), τ₁)
    (by rw [P₁.front]; exact Set.mem_singleton _) (Except.ok (sl₂, c₂, ex₂, b₂), τ₂)
    (by rw [P₂.front]; exact Set.mem_singleton _)
  have ef' := Except.ok.inj ef
  simp only [Prod.mk.injEq] at ef'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ef'
  have hRf := hR _ rfl
  have eargs : args₁ = args₂ := by
    obtain ⟨e, -, -⟩ := ces_getMrs (IsCn := IsCn) hp b₁ mi₁ τ₁ τ₂ hQ (args₁, τ₁)
      (by rw [P₁.hargs]; exact Set.mem_singleton _) (args₂, τ₂) (by rw [P₂.hargs]; exact Set.mem_singleton _)
    exact e
  subst eargs
  obtain ⟨p, n, g, rfl⟩ := P₁.shape
  obtain ⟨ed, -, hRd⟩ := cesd_fl4Decode (IsCn := IsCn) false mi₁.miLabel args₁ cptr sl₁ p n g ex₁ b₁ hRf.1 hRf.2
    P₁.lab P₁.hL P₁.hexl τ₁ τ₂ hQ (Except.ok (.invokeCNode (.insertCall anc₁ ss₁ sd₁)), τ₁)
    (by rw [P₁.dec]; exact Set.mem_singleton _) (Except.ok (.invokeCNode (.insertCall anc₂ ss₂ sd₂)), τ₂)
    (by rw [P₂.dec]; exact Set.mem_singleton _)
  have ed' := Except.ok.inj ed
  have ed'' := Fl4Invocation.invokeCNode.inj ed'
  simp only [CnodeInvocation.insertCall.injEq] at ed''
  obtain ⟨rfl, rfl, rfl⟩ := ed''
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hRd _ rfl _ _ _ rfl⟩

end

/-! ### Reads/affects equivalence of states that differ at the idle SC only, and the finish -/

theorem cest_khRel {s t : State Unit} (h : CesSm s t) (hs : ∃ sc n, s.kheap idleScPtr = some (.schedContext sc n))
    (ht : ∃ sc n, t.kheap idleScPtr = some (.schedContext sc n)) : KhRel s t := fun p => by
  by_cases hp : p = idleScPtr
  · subst hp; right; exact ⟨hs, ht⟩
  · left; exact (h.kh hp).symm

theorem cest_reads {s t : State Unit} (h : CesSm s t) (hs : ∃ sc n, s.kheap idleScPtr = some (.schedContext sc n))
    (ht : ∃ sc n, t.kheap idleScPtr = some (.schedContext sc n)) : ReadsEquiv aagW s t := by
  have hk := cest_khRel h hs ht
  have hkh : ∀ x, aagW.objAbs x ≠ Lb3.hi → s.kheap x = t.kheap x := fun x hx => by
    have hne : x ≠ idleScPtr := fun e => hx (by rw [e]; exact aagW_idleSc)
    exact (h.kh hne).symm
  obtain ⟨o, rfl⟩ := h
  exact
    { states := fun d hd => by
        have hne := wReadsA hd
        exact statesEq_of_kh (fun x hx => hkh x (by rw [hx]; exact hne)) hk rfl rfl rfl rfl rfl rfl rfl rfl
      curThread := rfl
      curDomain := rfl
      schedulerAction := rfl
      irqState := rfl
      curTime := rfl
      consumedTime := rfl
      domainTime := rfl
      domSched := rfl
      curSc := fun _ => rfl
      workUnits := rfl
      timeState := rfl
      lastMachineTime := rfl
      irqMasks := rfl
      releaseQueue := rfl }

theorem cest_affects {s t : State Unit} (h : CesSm s t) (hs : ∃ sc n, s.kheap idleScPtr = some (.schedContext sc n))
    (ht : ∃ sc n, t.kheap idleScPtr = some (.schedContext sc n)) : AffectsEquiv aagW Lb3.mid s t := by
  have hk := cest_khRel h hs ht
  have hkh : ∀ x, aagW.objAbs x ≠ Lb3.hi → s.kheap x = t.kheap x := fun x hx => by
    have hne : x ≠ idleScPtr := fun e => hx (by rw [e]; exact aagW_idleSc)
    exact (h.kh hne).symm
  obtain ⟨o, rfl⟩ := h
  exact fun _ => statesEq_of_kh (fun x hx => hkh x (fun e => mReads hx (by rw [e]))) hk rfl rfl rfl rfl rfl rfl rfl rfl

theorem cest_finPre {IsCn : ObjRef → Prop} {sl : U64} {s : State Unit} (h : CesF IsCn sl .running s) : FinPreI sl s :=
  ⟨h.base.ct, h.cs, h.rq, h.act, h.rt, h.cons, h.tcb, h.sc, h.nb⟩

/-- **The finish's outcomes differ from the body state only in `machineStateRest` and `reprogramTimer`** (`finOut_mr` at `Unit`). -/
theorem cest_finOut_mr {sl : U64} {timer : State Unit → Fl4TimerView} {b : State Unit} {y : Unit × State Unit}
    (hy : y ∈ FinOut timer sl b) :
    ∃ r, y.2 = {b with machineState := {b.machineState with machineStateRest := r}, reprogramTimer := false} := by
  obtain ⟨x, hx, rfl⟩ := hy
  rcases hx with ⟨-, rfl⟩ | ⟨-, ms', hms, rfl⟩
  · exact ⟨b.machineState.machineStateRest, rfl⟩
  · obtain ⟨r, hr⟩ := mrl_out (f := ignoreFailure (setDeadlineImpl (finDl timer sl b))) (x := ((), ms')) hms
    exact ⟨r, by rw [show ms' = _ from hr]⟩


/-! ### One run, the two runs, and the closed theorem -/

section
variable {sl : U64} {uw : U64 → U64}

/-- The spec's Send entry followed by the finish. -/
abbrev cestOp (number : I64) (rep : Bool) (call : Syscall) (view : State Unit → Fl4TimerView) : NonDet (State Unit) Unit :=
  kOpA (.syscall number rep call) >>= fun _ => fl4Finish kLimitA view

/-- The timer view of the Send entry from `witS … m`. -/
abbrev cestView (r m sl : U64) (uw : U64 → U64) (a : WA) (number : I64) (rep : Bool) (call : Syscall) : State Unit → Fl4TimerView :=
  gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow m sl uw) a (.syscall number rep call))

set_option maxHeartbeats 4000000 in
/-- **One run of the Send entry**: every outcome is the finish after an outcome of `fl4HandleInvocationR` from the post-budget state. -/
theorem cest_run (O : OpaqueWA) {r mt : U64} (U : WitUw uw) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) (ha : WClock a (witSA wNow mt sl uw).machineState)
    (number : I64) (rep : Bool) (call : Syscall) (blocking : Bool)
    (hcb : (call = .sysSend ∧ blocking = true) ∨ (call = .sysNBSend ∧ blocking = false)) (view : State Unit → Fl4TimerView)
    {τf : State Unit} (h : ((), τf) ∈ ((cestOp number rep call view) (witSA wNow mt sl uw)).1) :
    ∃ y ∈ ((fl4HandleInvocationR (Z := Unit) rep false blocking false false (toBl (2#u64 : U64).bv)).run
        (tsS (witSA wNow mt sl uw))).1,
      ((), τf) ∈ ((fl4Finish kLimitA view : SMonad Unit Unit) y.2).1 := by
  obtain ⟨mi, sl2, c, excaps, buffer, args, anc, ss, sd, hb, hcap, invOk, P⟩ := cest_pre O U hsl hr a ha
  have hev : ∀ y ∈ ((fl4HandleEvent (Z := Unit) rep (.syscallEvent call)).run (witSA wNow mt sl uw)).1,
      y ∈ ((fl4HandleInvocationR (Z := Unit) rep false blocking false false (toBl (2#u64 : U64).bv)).run
        (tsS (witSA wNow mt sl uw))).1 := by
    intro y hy
    unfold fl4HandleEvent at hy
    dsimp only at hy
    rw [run_lift_bindA hb] at hy
    simp only [Fl4Spec.NonDetE.whenE, ↓reduceIte, fl4HandleSyscall] at hy
    rcases hcb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [fl4HandleSyscallWith] at hy <;>
      rwa [run_bind_okA (run_liftEA hcap)] at hy
  obtain ⟨⟨u, σ'⟩, hx, hfin⟩ := mem_bindA.1 h
  have hy' : ∃ y ∈ ((fl4HandleEvent (Z := Unit) rep (.syscallEvent call)).run (witSA wNow mt sl uw)).1, σ' = y.2 := by
    unfold kOpA at hx
    dsimp only at hx
    rw [nd_gets_bindSc, nd_bind_oneSc wit_pc] at hx
    obtain ⟨⟨v, σ1⟩, hv, hx⟩ := mem_bindA.1 hx
    obtain ⟨-, e1⟩ := Prod.mk.inj (mem_pureA hx)
    unfold Fl4Spec.NonDetE.handleE at hv
    rw [ExceptT.run_mk] at hv
    obtain ⟨y, hy, hv⟩ := mem_bindA.1 hv
    have ey : y.1 = .ok () := invOk rep false blocking false y (hev y hy)
    rw [ey] at hv
    obtain ⟨-, e2⟩ := Prod.mk.inj (mem_pureA hv)
    exact ⟨y, hy, e1.trans e2⟩
  obtain ⟨y, hy, eσ⟩ := hy'
  refine ⟨y, hev y hy, ?_⟩
  rw [eσ] at hfin
  exact hfin

set_option maxHeartbeats 4000000 in
/-- **The two runs of the Send entry are `ReadsEquiv` and `AffectsEquiv`.** -/
theorem cest_core (O : OpaqueWA) {r mt mt' : U64} (U : WitUw uw) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a a' : WA) (ha : WClock a (witSA wNow mt sl uw).machineState)
    (ha' : WClock a' (witSA wNow mt' sl uw).machineState) (number : I64) (rep : Bool) (call : Syscall) (blocking : Bool)
    (hcb : (call = .sysSend ∧ blocking = true) ∨ (call = .sysNBSend ∧ blocking = false))
    (view₁ view₂ : State Unit → Fl4TimerView) {τ₁ τ₂ : State Unit}
    (h₁ : ((), τ₁) ∈ ((cestOp number rep call view₁) (witSA wNow mt sl uw)).1)
    (h₂ : ((), τ₂) ∈ ((cestOp number rep call view₂) (witSA wNow mt' sl uw)).1) :
    ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ := by
  obtain ⟨y₁, hy₁, hf₁⟩ := cest_run O U hsl hr a ha number rep call blocking hcb view₁ h₁
  obtain ⟨y₂, hy₂, hf₂⟩ := cest_run O U hsl hr a' ha' number rep call blocking hcb view₂ h₂
  obtain ⟨mi₁, sl₁, c₁, ex₁, bf₁, args₁, anc₁, ss₁, sd₁, -, -, -, P₁⟩ := cest_pre O U hsl hr a ha
  obtain ⟨mi₂, sl₂, c₂, ex₂, bf₂, args₂, anc₂, ss₂, sd₂, -, -, -, P₂⟩ := cest_pre O U hsl hr a' ha'
  have hQ12 : CesQF (IsCnW sl uw) sl .running (tsS (witSA wNow mt sl uw)) (tsS (witSA wNow mt' sl uw)) := cest_Q
  have hQ21 : CesQF (IsCnW sl uw) sl .running (tsS (witSA wNow mt' sl uw)) (tsS (witSA wNow mt sl uw)) := cest_Q
  obtain ⟨emi, esl, ec, eex, ebf, eargs, eanc, ess, esd, hcR, hsR, hdR⟩ := cest_pair hQ12 P₁ P₂
  subst emi esl ec eex ebf eargs eanc ess esd
  obtain ⟨-, hq12⟩ := cesb_handle (IsCn := IsCnW sl uw) (sl := sl) rep blocking false (toBl (2#u64 : U64).bv) hcR hsR hdR hQ12
    P₁.hmi P₂.hmi P₁.front P₂.front P₁.decSpec P₂.decSpec y₁ hy₁ y₂ hy₂
  obtain ⟨-, hq21⟩ := cesb_handle (IsCn := IsCnW sl uw) (sl := sl) rep blocking false (toBl (2#u64 : U64).bv) hcR hsR hdR hQ21
    P₂.hmi P₁.hmi P₂.front P₁.front P₂.decSpec P₁.decSpec y₂ hy₂ y₁ hy₁
  have hF₁ := cest_finPre hq12.2
  have hF₂ := cest_finPre hq21.2
  have hRb : ReadsEquiv aagW y₁.2 y₂.2 := cest_reads hq12.1 hq12.2.base.idle hq21.2.base.idle
  have hAb : AffectsEquiv aagW Lb3.mid y₁.2 y₂.2 := cest_affects hq12.1 hq12.2.base.idle hq21.2.base.idle
  obtain ⟨r₁, e₁⟩ := cest_finOut_mr ((outs_fl4Finish hF₁ O.nd kLimitA view₁ ((), τ₁)).1 hf₁)
  obtain ⟨r₂, e₂⟩ := cest_finOut_mr ((outs_fl4Finish hF₂ O.nd kLimitA view₂ ((), τ₂)).1 hf₂)
  have e₁' : τ₁ = {y₁.2 with machineState := {y₁.2.machineState with machineStateRest := r₁}, reprogramTimer := false} := e₁
  have e₂' : τ₂ = {y₂.2 with machineState := {y₂.2.machineState with machineStateRest := r₂}, reprogramTimer := false} := e₂
  refine ⟨?_, ?_⟩
  · rw [e₁', e₂']
    exact ((ReadsEquiv.of_mr aagW (emb y₁.2) r₁ false).symm.trans
      (hRb.emb.trans (ReadsEquiv.of_mr aagW (emb y₂.2) r₂ false))).trunc
  · rw [e₁', e₂']
    exact ((AffectsEquiv.of_mr aagW Lb3.mid (emb y₁.2) r₁ false).symm.trans
      (hAb.emb.trans (AffectsEquiv.of_mr aagW Lb3.mid (emb y₂.2) r₂ false))).trunc

/-- **The fourth closed AArch64 Rust-level two-run non-interference theorem** (the `Send` / `NBSend` of the root task's CNode Copy): P3's
`kernelEntrySend_recGA` (`wit_top_send`) at both Rust stores `witS … mt` / `witS … mt'`, with the spec outcomes `ReadsEquiv` / `AffectsEquiv` at the
three-label policy `aagW` and label `mid` (`cest_core`). Named premises: [P] `OpaqueWA`, the witness's `WitUw` / clock / shape facts `hsl`, `hr`, `ha`, `ha'`,
and P3's `hI` (the `poll` field of the P3 scope). No [J], no [W]. -/
theorem witPair_send_closed (O : OpaqueWA) (hI : ∀ n, Fl4SpecA64.irqOracle n = Fl4SpecA64.irqVGICMaintenance)
    {r mt mt' : U64} (U : WitUw uw) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (h : mt ≠ mt') (a a' : WA) (ha : WClock a (witSA wNow mt sl uw).machineState)
    (ha' : WClock a' (witSA wNow mt' sl uw).machineState) (number : I64) (rep : Bool) (call : Syscall)
    (hnum : number = syscallNumberA call) (hc : call = .sysSend ∨ call = .sysNBSend) :
    witS r wNow mt sl uw ≠ witS r wNow mt' sl uw ∧ PasRefined aagW (witSA wNow mt sl uw) ∧ PasRefined aagW (witSA wNow mt' sl uw) ∧
      ReadsEquiv aagW (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧ AffectsEquiv aagW Lb3.mid (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witS r wNow mt sl uw) a (.syscall number rep call)) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witS r wNow mt' sl uw) a' (.syscall number rep call)) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ ((cestOp number rep call (cestView r mt sl uw a number rep call)) (witSA wNow mt sl uw)).1 ∧
          ((), τ₂) ∈ ((cestOp number rep call (cestView r mt' sl uw a' number rep call)) (witSA wNow mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ := by
  obtain ⟨hne', hR₁, hR₂, hRE, hAE⟩ := cews_policy (sl := sl) (uw := uw) h
  refine ⟨witPair_rust_ne h, hR₁, hR₂, hRE, hAE, ?_⟩
  have hc3 : call = .sysSend ∨ call = .sysNBSend ∨ call = .sysCall := hc.elim Or.inl fun e => Or.inr (Or.inl e)
  obtain ⟨-, H₁⟩ := wit_top_send O hI U hsl hr a ha number rep call hnum hc3
  obtain ⟨-, H₂⟩ := wit_top_send O hI U hsl hr a' ha' number rep call hnum hc3
  refine WP.spec_mono H₁ fun o₁ k₁ => WP.spec_mono H₂ fun o₂ k₂ => ?_
  obtain ⟨τ₁, m₁, k₁⟩ := k₁
  obtain ⟨τ₂, m₂, k₂⟩ := k₂
  have core : ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ := by
    rcases hc with rfl | rfl
    · exact cest_core O U hsl hr a a' ha ha' number rep .sysSend true (Or.inl ⟨rfl, rfl⟩) _ _ m₁ m₂
    · exact cest_core O U hsl hr a a' ha ha' number rep .sysNBSend false (Or.inr ⟨rfl, rfl⟩) _ _ m₁ m₂
  exact ⟨τ₁, τ₂, m₁, m₂, k₁, k₂, core.1, core.2⟩

end

end

end

end Fl4ProofsA64.P4
