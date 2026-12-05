/-
P3 (aarch64, A64-P3 non-vacuity witness, line witrc, part 2): **the combined witness (`ReplyRecv`).**

The receive witness state `witSc cFail` (`P3/A64WitRcA`) with its REPLY register also `cFail` (`v6`): the CSpace walk of the
REPLY cptr fails as well. So

* the first half of `ReplyRecv` is a no-op on both sides (`FirstScopeA.lookupFail`, `JSyscallA.lookupFailA`; the spec's
  outcome is unique, `lookupFail_uniqueW`), and
* the receive half is the cap-fault arm (`RecvScopeA.capFaultNull`) at the state the first half reached (`= sb`, `τ`).

**Arm exercised**: first half `lookupFail`, second half `capFaultNull`; no endpoint or notification exists in `w1`, so no
send/receive arm is instantiated (see `P3/A64WitRcA`). `R1` of the Step-0 note (the first half's reached state) is the
no-op, so the cheap variant applies.

Named premises: `OpaqueWA` [P], the witness parameters. New module.
-/
import Fl4ProofsA64.P3.A64WitRcA
import Fl4ProofsA64.P3.Stage3SysCombA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

local notation "wa" => core.num.U64.wrapping_add

/-- **The REPLY register word of the receive witness is `cFail`.** -/
theorem wit_replyWord {r now mt sl : U64} {uw : U64 → U64} :
    bL.mem (witSc cFail r now mt sl uw) (regWA (bL.curW (witSc cFail r now mt sl uw)) layout.reg.REPLY) = cFail := by
  rw [curW2]
  have e : layout.reg.REPLY = 6#u64 := by simp [layout.reg.REPLY, layout.reg.X6]
  rw [e, wit_regWord (c0 := cFail) 6#u64 (by simp)]
  simp [witRtW, WitMsg.fail]

/-- **The REPLY cptr fails to look up.** -/
theorem wit_replyLookup_fail {r now mt sl : U64} {uw : U64 → U64} :
    cspace.lookup_slot bst (witSc cFail r now mt sl uw) (bL.curW (witSc cFail r now mt sl uw))
      (bL.mem (witSc cFail r now mt sl uw) (regWA (bL.curW (witSc cFail r now mt sl uw)) layout.reg.REPLY)) =
      ok (.Err (error.LookupFault.GuardMismatch 0#u64 64#u64 51#u64)) := by
  rw [wit_replyWord, curW2]
  exact wit_lookupSlot_fail

section generic
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **A failing slot lookup of a non-blocking invocation has one spec outcome**: `(.ok (), σ)`. -/
theorem lookupFail_uniqueW
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (rep : Bool) {cptr : U64} {lf : error.LookupFault}
    (hl : cspace.lookup_slot st s (L.curW s) cptr = ok (.Err lf)) :
    ∀ y, y ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true (Fl4SpecA64.toBl cptr.bv)).run σ).1 →
      y = (.ok (), σ) := by
  intro y hy
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have hth : Z.th (L.curW s) = some .tcb := (J.j.1.thT _).2 htZ
  obtain ⟨x, hk, -⟩ := J.ep.tcb (L.curW s) htZ
  have gmi : getMessageInfo (Z := Unit) σ.curThread σ =
      ({(Fl4SpecA64.dataToMessageInfo (x.tcbArch.tcbContext.userRegs Fl4SpecA64.msg_info_register), σ)}, False) := by
    rw [ct]; exact getMessageInfo_eqA hk
  have gc : (NonDet.gets fun s : Fl4SpecA64.State Unit => s.curThread) σ = ({(σ.curThread, σ)}, False) := rfl
  rw [fl4HandleInvocationR_firstA, run_bind_okA (run_liftEA gc)] at hy
  unfold withoutPreemption at hy
  rw [run_bind_okA (run_liftEA gmi)] at hy
  obtain ⟨lr, elr', se, hse, hrel⟩ := spec_existsA (lookup_slot_refinesA Z.th s σ J.j.1.st J.j.1.cv _ hth cptr)
  have el : lr = .Err lf := okinj (elr'.symm.trans hl)
  subst el
  cases se with
  | ok _ => exact hrel.1.elim
  | error lf' =>
    rw [← ct] at hse
    have front : (frontSpecA σ.curThread (Fl4SpecA64.toBl cptr.bv)
        (Fl4SpecA64.dataToMessageInfo (x.tcbArch.tcbContext.userRegs Fl4SpecA64.msg_info_register))).run σ =
        ({(.error (.capFault (ofBl (Fl4SpecA64.toBl cptr.bv)) false lf'), σ)}, False) := by
      unfold frontSpecA
      rw [run_bind_errorA (lcs_errA (ofBl (Fl4SpecA64.toBl cptr.bv)) hse)]
    unfold syscall withoutPreemption at hy
    rw [run_bind_okA (run_liftEA (show (ExceptT.run (frontSpecA σ.curThread (Fl4SpecA64.toBl cptr.bv)
      (Fl4SpecA64.dataToMessageInfo (x.tcbArch.tcbContext.userRegs Fl4SpecA64.msg_info_register))) :
        SMonad Unit _) σ = _ from front))] at hy
    unfold NonDetE.liftE at hy
    rw [ExceptT.run_lift] at hy
    obtain ⟨y', hy', hx⟩ := mem_bindA.1 hy
    obtain rfl := mem_pureA hx
    simp only [Fl4Spec.NonDet.when, Bool.false_eq_true, ↓reduceIte] at hy'
    rw [mem_pureA hy']

end generic


/-! ## The combined scope at the witness -/

/-- **`CombScopeA` at the post-budget state of the combined witness** (`ReplyRecv`): the first half's slot lookup
fails (a no-op), the receive half is the cap-fault arm at the same state. -/
theorem wit_combScope {Z : XSetsA} {r mt sl : U64} {uw : U64 → U64} {ab : WA} {τ : Fl4SpecA64.State Unit}
    (Jr : RcJ Z cFail r wNow mt sl uw ab τ) (rep : Bool) :
    CombScopeA bst Wit2.AR1 (w1OS KB IB 1) ∅ ∅ ∅ Z.T rep .sysReplyRecv (witSc cFail r wNow mt sl uw) ab τ := by
  have hl : cspace.lookup_slot bst (witSc cFail r wNow mt sl uw) (bL.curW (witSc cFail r wNow mt sl uw))
      (CombCptrA bst (witSc cFail r wNow mt sl uw) .sysReplyRecv) =
      ok (.Err (error.LookupFault.GuardMismatch 0#u64 64#u64 51#u64)) := by
    unfold CombCptrA
    rw [if_neg (by decide)]
    exact wit_replyLookup_fail
  refine ⟨.lookupFail hl, fun receiveReply _ s3 σ3 e1 e2 => ?_⟩
  obtain ⟨e1', -⟩ := Jr.lookupFailA rep hl
  obtain ⟨-, h2⟩ := Prod.mk.inj (ok_inj_ff (e1.symm.trans e1'))
  obtain ⟨hs, -⟩ := Prod.mk.inj h2
  obtain ⟨-, hs3⟩ := Prod.mk.inj (lookupFail_uniqueW Jr rep hl _ e2)
  subst hs
  subst hs3
  exact .capFaultNull (wit_lookupCap_fail (c0 := cFail) rfl) wit_faultCap (wit_faultHandler_null Jr)

/-! ## `hNat`: every outcome of the combined call creates no `runningVM` thread -/

set_option maxHeartbeats 4000000 in
theorem wit_combNoVm (O : OpaqueWA) {r mt sl : U64} {uw : U64 → U64}
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : WClock a (witSAc cFail wNow mt sl uw).machineState) (number : I64) (rep : Bool) {τf : Fl4SpecA64.State Unit}
    (h : ((), τf) ∈ (kOpA (.syscall number rep .sysReplyRecv) (witSAc cFail wNow mt sl uw)).1) : NoVmA τf := by
  have I := wit_entryIn O (c0 := cFail) (r := r) (mt := mt) (uw := uw) hsl hr a ha
  obtain ⟨a1, hb, -⟩ := wit_budget_id O (c0 := cFail) hsl hr a ha (uw := uw) (mt := mt) (r := r)
  have budget := JSyscallA.budgetOkSysA (AR' := fun _ _ => True) I.J I.hvp I.P I.hClock I.hnd I.C I.hC I.hNow I.hAr I.hmb
    (fun s1 a1 σ1 _ e _ _ _ _ _ _ _ suf => by
      rw [wit_hsuf O hsl e] at suf
      exact absurd (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst suf))).1 (by decide))
  obtain ⟨⟨b, sb, ab⟩, eb, τ, e1, -, tr⟩ := spec_existsA budget
  have ee := ok_inj_ff (eb.symm.trans hb)
  have hsb : sb = witSc cFail r wNow mt sl uw := congrArg (fun p => p.2.1) ee
  have hb1 : b = true := congrArg Prod.fst ee
  obtain ⟨Jr, -⟩ := tr hb1
  rw [hsb] at Jr
  have e1' : fl4BudgetOk (Z := Unit) (witSAc cFail wNow mt sl uw) = ({(true, τ)}, False) := by
    rw [hb1] at e1; exact e1
  have nvτ : NoVmA τ := wit_noVmC.of_vm (budgetOk_vm (by rw [e1']; exact Set.mem_singleton _))
  have hcap := wit_lookupCap_fail (c0 := cFail) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) rfl
  have hl := wit_replyLookup_fail (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have rv : ∀ b c τ', ((), τ') ∈ (handleRecv (Z := Unit) b c τ).1 → VmKA τ τ' := fun b c =>
    JSyscallA.recvCapFault_vmA Wit2.ar1_plat Jr (blocking := b) (canReply := c) hcap (wit_faultHandler_null Jr)
  have htZ : bL.curW (witSc cFail r wNow mt sl uw) ∈ witZA.T := Jr.sr.curT
  obtain ⟨x, hk, -⟩ := Jr.ep.tcb _ htZ
  have ct : τ.curThread = specPtr (bL.curW (witSc cFail r wNow mt sl uw)) := Jr.j.1.sch.curThread
  have reg : x.tcbArch.tcbContext.userRegs replyRegister =
      (bL.mem (witSc cFail r wNow mt sl uw) (regWA (bL.curW (witSc cFail r wNow mt sl uw)) layout.reg.REPLY)).bv := by
    have e : Endp.regA (bL.curW (witSc cFail r wNow mt sl uw)) (regIdxA replyRegister) =
        regWA (bL.curW (witSc cFail r wNow mt sl uw)) layout.reg.REPLY := by
      unfold Endp.regA regWA
      rw [regIdxA_replyA]
    rw [← e]
    exact ((Jr.ep.at_tcb htZ hk).regs replyRegister).symm
  have capRead : withoutPreemption (getCapReg (Z := Unit) replyRegister) = NonDetE.liftE (getCapReg replyRegister) := rfl
  have capRead' : getCapReg (Z := Unit) replyRegister τ = ({(toBl
      (bL.mem (witSc cFail r wNow mt sl uw) (regWA (bL.curW (witSc cFail r wNow mt sl uw)) layout.reg.REPLY)).bv, τ)},
      False) := by
    unfold getCapReg NonDet.liftM
    rw [nd_gets_bindSc, ct, nd_bind_singleA' (asUser_getRegister_eqA hk _), reg]
    rfl
  have body : ∀ y, y ∈ ((fl4HandleEvent (Z := Unit) rep (.syscallEvent .sysReplyRecv)).run
      (witSAc cFail wNow mt sl uw)).1 → y.1 = .ok () ∧ VmKA τ y.2 := fun y hy => by
    unfold fl4HandleEvent at hy
    dsimp only at hy
    rw [run_lift_bindA e1'] at hy
    simp only [Fl4Spec.NonDetE.whenE, ↓reduceIte, fl4HandleSyscall, fl4HandleSyscallWith, withoutPreemption] at hy
    rw [ExceptT.run_bind] at hy
    obtain ⟨y0, hy0, hy⟩ := mem_bindA.1 hy
    rw [run_liftEA capRead'] at hy0
    obtain rfl := Set.mem_singleton_iff.1 hy0
    dsimp only at hy
    rw [ExceptT.run_bind] at hy
    obtain ⟨y1, hy1, hy⟩ := mem_bindA.1 hy
    obtain rfl := lookupFail_uniqueW Jr rep hl y1 hy1
    dsimp only at hy
    unfold NonDetE.liftE at hy
    rw [ExceptT.run_lift] at hy
    obtain ⟨y', hy', hx⟩ := mem_bindA.1 hy
    obtain rfl := mem_pureA hx
    exact ⟨rfl, rv _ _ y'.2 hy'⟩
  unfold kOpA at h
  dsimp only at h
  rw [nd_gets_bindSc, nd_bind_oneSc (wit_pc (c0 := cFail))] at h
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


/-- **`kRuns` of the combined witness.** -/
theorem wit_kRunsC {r mt sl : U64} {uw : U64 → U64} (number : I64) (rep : Bool) (call : Fl4SpecA64.Syscall)
    (hnum : number = syscallNumberA call)
    (hc : call = .sysReplyRecv ∨ call = .sysNBSendRecv ∨ call = .sysNBSendWait) :
    kRuns bst (witSc cFail r wNow mt sl uw) (.syscall number rep call) := by
  have rng : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
    subst hnum
    rcases hc with rfl | rfl | rfl <;> simp only [syscallNumberA] <;>
      first | decide | scalar_tac | (constructor <;> simp [fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX,
        fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait] <;> decide)
  have ct : sched.cur_thread bst (witSc cFail r wNow mt sl uw) = ok (bwv RTb) := by rw [cur_thread_ok, curW2]
  have hset : obj.Tcb.set_reg bst (bwv RTb) (witSc cFail r wNow mt sl uw) layout.reg.FAULT_IP
      (core.num.U64.wrapping_sub (bL.mem (witSc cFail r wNow mt sl uw) (regWA (bwv RTb) layout.reg.NEXT_IP)) 4#u64) =
      ok (bL.wr (witSc cFail r wNow mt sl uw) (Endp.regA (bwv RTb) layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (bL.mem (witSc cFail r wNow mt sl uw) (regWA (bwv RTb) layout.reg.NEXT_IP)) 4#u64)) := by
    obtain ⟨q, hq, e⟩ := spec_existsA (obj.Tcb.set_reg.spec (st := bst) (witSc cFail r wNow mt sl uw) (bwv RTb)
      layout.reg.FAULT_IP (core.num.U64.wrapping_sub (bL.mem (witSc cFail r wNow mt sl uw)
        (regWA (bwv RTb) layout.reg.NEXT_IP)) 4#u64))
    rw [hq, e]
  have fid : bL.wr (witSc cFail r wNow mt sl uw) (Endp.regA (bwv RTb) layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem (witSc cFail r wNow mt sl uw) (regWA (bwv RTb) layout.reg.NEXT_IP)) 4#u64) =
      witSc cFail r wNow mt sl uw := by
    have := wit_faultIP_id (c0 := cFail) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    rwa [curW2] at this
  have hf : bL.mem (witSc cFail r wNow mt sl uw) (core.num.U64.wrapping_add (bwv RTb) 3456#u64) = 0#u64 := by
    have v : (core.num.U64.wrapping_add (bwv RTb) 3456#u64).val = (bwv RTb).val + 3456 := by
      rw [wa_valm, vRT]; exact Nat.mod_eq_of_lt (by simp)
    have := wit_rtWords (c0 := cFail) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) _ 3456 (by norm_num)
      (by norm_num) v
    rw [this]; simp [witRtW, rtW]
  refine ⟨rng.1, rng.2, bwv RTb, _, witSc cFail r wNow mt sl uw, 0#u64, ct, tcb_reg_eqA _ _ _,
    hset.trans (by rw [fid]), ?_, ?_⟩
  · rw [flags_ok, hf]
  · simp

end

end Fl4ProofsA64.P3.Wit

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **The premises of `kernelEntryComb_recGA`** (exact binder list; module docstring). -/
structure CombEntryHyps (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A)
    (AR AR' : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (m : McState)
    (Clock : A → MachineState → Prop) (s : S) (a : A) (σ : State Unit) (tm : A → Nat → DeadlineViewA)
    (view : State Unit → Fl4TimerView) (number : I64) (rep : Bool) (call : Syscall) : Type where
  plain : PlainStore st
  hM : MaxSpi ar
  hPl : ArchPlat ar
  Env : FaultEnvA st ar Z
  hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME
  hag : fl4MinBudget = MIN_BUDGET
  hconv : Fl4TicksToUsLegacyAgree
  v2 : config_ARM_GIC_V3 = false
  arch : ArchSwFA st ar
  P : FinPlatA ar AR'
  hnum : number = syscallNumberA call
  hc : call = .sysReplyRecv ∨ call = .sysNBSendRecv ∨ call = .sysNBSendWait
  run : kRuns st s (.syscall number rep call)
  I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
  hCharge : SysChargeA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
  hScope : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ (τPC : State Unit),
      fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
      syscall.budget_ok st ar (L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (L.mem s (regWA (L.curW s) layout.reg.NEXT_IP)) 4#u64)) a = ok (true, sb, ab) →
      fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) →
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m → CounterStepA τ →
      CombScopeA st ar OS N E Rp Z.T rep call sb ab τ
  hGap : ∀ s' a' τ, kBodyA st ar s a (.syscall number rep call) = ok (s', a') →
      ((), τ) ∈ (kOpA (.syscall number rep call) σ).1 →
      ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view
  hNat : ∀ s' a' τ, kBodyA st ar s a (.syscall number rep call) = ok (s', a') →
      ((), τ) ∈ (kOpA (.syscall number rep call) σ).1 →
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m → ∀ τ1 τ2,
      ((), τ1) ∈ (fl4Schedule kLimitA view τ).1 → ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM

variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {m : McState} {Clock : A → MachineState → Prop} {s : S} {a : A} {σ : State Unit}
  {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView} {number : I64} {rep : Bool} {call : Syscall}

/-- The premises give `kernelEntryComb_recGA`'s conclusion. -/
theorem CombEntryHyps.concl (h : CombEntryHyps st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ m Clock s a σ
    tm view number rep call) :
    kCodeA st ar s a (.syscall number rep call) ⦃ out =>
      StepPostA (KExitA st ar AR' h.hPl.ipa m)
        (kOpA (.syscall number rep call) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ := by
  haveI := h.plain
  exact kernelEntryComb_recGA h.hM h.hPl h.Env h.hlimit h.hag h.hconv h.v2 h.arch h.P number rep call h.hnum h.hc h.run
    h.I h.hCharge h.hScope h.hGap h.hNat

end

end

end Fl4ProofsA64.P3

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **`kernelEntryComb_recGA` at the combined witness** (`ReplyRecv`): the premises and the conclusion at one state. -/
theorem wit_comb_top (O : Wit2.OpaqueWA) {r mt sl : U64} {uw : U64 → U64}
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : Wit2.WA)
    (ha : Wit2.WClock a (witSAc cFail wNow mt sl uw).machineState) (number : I64) (rep : Bool)
    (hnum : number = syscallNumberA .sysReplyRecv) :
    ∃ Hy : CombEntryHyps bst Wit2.AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1)
        Wit2.WClock (witSc cFail r wNow mt sl uw) a (witSAc cFail wNow mt sl uw) Wit2.witTm
        (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witSc cFail r wNow mt sl uw) a
          (.syscall number rep .sysReplyRecv))) number rep .sysReplyRecv,
      kCodeA bst Wit2.AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep .sysReplyRecv) ⦃ out =>
        StepPostA (KExitA bst Wit2.AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1))
          (kOpA (.syscall number rep .sysReplyRecv) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witSc cFail r wNow mt sl uw) a
              (.syscall number rep .sysReplyRecv))))
          (witSAc cFail wNow mt sl uw) out ⦄ := by
  let Hy : CombEntryHyps bst Wit2.AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1)
        Wit2.WClock (witSc cFail r wNow mt sl uw) a (witSAc cFail wNow mt sl uw) Wit2.witTm
        (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witSc cFail r wNow mt sl uw) a
          (.syscall number rep .sysReplyRecv))) number rep .sysReplyRecv :=
    { plain := ⟨fun _ => rfl⟩
      hM := Wit2.ar1_spi
      hPl := Wit2.ar1_plat
      Env := Wit2.ar1_faultEnv O witZA (wit_hCs O)
      hlimit := O.hlimit
      hag := O.hag
      hconv := O.hconv
      v2 := O.v2
      arch := Wit2.witArchSwOf
      P := Wit2.ar1_finPlat O
      hnum := hnum
      hc := Or.inl rfl
      run := wit_kRunsC number rep _ hnum (Or.inl rfl)
      I := wit_entryIn O hsl hr a ha
      hCharge := wit_hCharge O hsl a
      hScope := fun Q Rl sb ab τ τPC _ eb _ Jr _ => by
        obtain ⟨a1, hb, -⟩ := wit_budget_id O (c0 := cFail) hsl hr a ha
        rw [wit_faultIP_id, hb] at eb
        have e := ok_inj_ff eb
        have hsb : sb = witSc cFail r wNow mt sl uw := (congrArg (fun p => p.2.1) e).symm
        subst hsb
        exact wit_combScope Jr rep
      hGap := Wit2.wit2b_hGapA O Wit2.witArchSwOf (wit_hCs O) _ a _ (.syscall number rep .sysReplyRecv)
      hNat := hNat_of_noVmA fun _ _ _ _ op _ => wit_combNoVm O hsl hr a ha number rep op }
  exact ⟨Hy, Hy.concl⟩

/-- **Non-vacuity of `kernelEntryComb_recGA`**: with `OpaqueWA` the only hypothesis, every witness-side parameter is
existential (`call = ReplyRecv`). -/
theorem wit_comb_nonvacuous (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : Wit2.WA) (number : I64) (rep : Bool) (call : Syscall),
      Nonempty (CombEntryHyps bst Wit2.AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1)
        Wit2.WClock (witSc cFail r wNow mt sl uw) a (witSAc cFail wNow mt sl uw) Wit2.witTm
        (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep call)))
        number rep call) := by
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨Hy, -⟩ := wit_comb_top O (r := r) (mt := 0#u64) (sl := ⟨Fl4SpecA64.MIN_BUDGET⟩) (uw := fun _ => 0#u64)
    (BitVec.le_refl _) hr (witA0 (witSAc cFail wNow 0#u64 ⟨Fl4SpecA64.MIN_BUDGET⟩ (fun _ => 0#u64)).machineState) rfl
    (syscallNumberA .sysReplyRecv) true rfl
  exact ⟨r, 0#u64, ⟨Fl4SpecA64.MIN_BUDGET⟩, fun _ => 0#u64, _, syscallNumberA .sysReplyRecv, true, .sysReplyRecv, ⟨Hy⟩⟩

end

end Fl4ProofsA64.P3.Wit
