/-
P3 (aarch64, A64-P3 non-vacuity witness 2, W4 / Tier A): **`syscallSend_refinesA` at the witness.**

At `witS` (with `now = wNow`, the first raw-counter sample; `P3/A64Wit2EntryA`):

* `wit_entryIn`: the fault-entry record `KEntryFaultInA` (the syscall-entry record at the witness, the clock, the budget
  premises);
* `wit_hCharge`: `SysChargeA` is vacuous: the head refill is sufficient, so the exhausted-budget branch is not reached;
* `wit_scope`: `SendScopeA` at the post-budget state, which is `witS` again (`wit_faultIP_id`, `wit_budget_id`): `hFault`
  (the root TCB's fault handler is `Null`: `JSyscallA.faultNullA`), `hArm` (the CNode Copy arm: Plan B's
  `cnodeCopyArm_scopeA`), `hErr` (the decode never fails: `wit_noDecodeErr`), `HEnv` (`wit_notPreempted`; the poll
  `witPoll` is `getActiveIRQ true`, which never reports a line: the IRQ oracle yields the VGIC maintenance interrupt);
* `wit_tierA`: `syscallSend_refinesA` for `Send`, `NBSend` and `Call` at the witness.

Named premises: `OpaqueWA` [P] (`P3/A64Wit2ArchA`: facts about `opaque` constants; `irq` and `hNow` are witness-world), the
witness parameters (`WitUw uw`, `sl >= MIN_BUDGET`). New module.
-/
import Fl4ProofsA64.P3.A64Wit2EntryA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

local instance witPlain : PlainStore bst := ⟨fun _ => rfl⟩

/-! ## The poll -/

/-- The spec's poll of the model: `getActiveIRQ true`, as a word option. -/
def witPoll : Fl4SpecA64.SMonad Unit (Option Fl4SpecA64.Word) := do
  let r ← Fl4SpecA64.doMachineOp (Z := Unit) (Fl4SpecA64.getActiveIRQ true)
  pure (r.map fun i => BitVec.ofNat 64 i.toNat)

/-- The oracle yields a non-kernel line, so `getActiveIRQ true` reports none and counts the read. -/
theorem getActiveIRQ_none (hI : ∀ n, Fl4SpecA64.irqOracle n = Fl4SpecA64.irqVGICMaintenance) (ms : Fl4SpecA64.MachineState) :
    Fl4SpecA64.getActiveIRQ true ms = ({(none, { ms with irqState := ms.irqState + 1 })}, False) := by
  unfold Fl4SpecA64.getActiveIRQ
  simp only [nd_gets_bindSc, nd_modify_bindA]
  have hm : Fl4SpecA64.irqOracle (ms.irqState + 1) ∈ Fl4SpecA64.nonKernelIRQs := by
    rw [hI]
    simp [Fl4SpecA64.nonKernelIRQs]
  simp [Function.comp, hm]

theorem witPoll_eq (hI : ∀ n, Fl4SpecA64.irqOracle n = Fl4SpecA64.irqVGICMaintenance) (τ : Fl4SpecA64.State Unit) :
    witPoll τ = ({(none, { τ with machineState := { τ.machineState with irqState := τ.machineState.irqState + 1 } })},
      False) := by
  unfold witPoll
  have e : Fl4SpecA64.doMachineOp (Z := Unit) (Fl4SpecA64.getActiveIRQ true) τ =
      ({(none, { τ with machineState := { τ.machineState with irqState := τ.machineState.irqState + 1 } })}, False) := by
    unfold Fl4SpecA64.doMachineOp
    rw [nd_gets_bindSc]
    have sel : Fl4Spec.NonDet.selectF (Fl4SpecA64.getActiveIRQ true τ.machineState) τ =
        ({((none, { τ.machineState with irqState := τ.machineState.irqState + 1 }), τ)}, False) := by
      rw [getActiveIRQ_none hI]; exact selectF_oneA _ _
    rw [nd_bind_oneSc sel]
    dsimp only
    rw [nd_modify_bindA]
    rfl
  rw [nd_bind_oneSc e]
  rfl

theorem nd_bind_congrW {σ α β : Type} (m : Fl4Spec.NonDet σ α) (F G : α → Fl4Spec.NonDet σ β)
    (h : ∀ a s, F a s = G a s) (s : σ) : (m >>= F) s = (m >>= G) s := by
  have : F = G := funext fun a => funext (h a)
  rw [this]

theorem witPoll_pending : pendingIrqA witPoll preemptServiceA =
    Fl4SpecA64.maybeHandleInterrupt (Z := Unit) true := by
  funext σ
  unfold pendingIrqA witPoll Fl4SpecA64.maybeHandleInterrupt
  refine (nd_bind_assocSc _ _ _ σ).trans ?_
  refine nd_bind_congrW _ _ _ (fun r σ' => ?_) σ
  rw [nd_pure_bindSc]
  cases r with
  | none => rfl
  | some i =>
    simp only [Option.map_some, preemptServiceA]
    have : BitVec.ofNat 13 (BitVec.ofNat 64 i.toNat).toNat = i := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      have hl : Fl4SpecA64.irqLen = 13 := rfl
      have h13 : i.toNat < 2 ^ Fl4SpecA64.irqLen := i.isLt
      have h2 : (2 : ℕ) ^ Fl4SpecA64.irqLen = 2 ^ 13 := by rw [hl]
      rw [h2] at h13
      have h64 : i.toNat < 2 ^ 64 := lt_trans h13 (by norm_num)
      first
        | omega
        | (rw [Nat.mod_eq_of_lt h64]; exact Nat.mod_eq_of_lt h13)
        | simp [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h13]
    rw [this]

theorem wit_pollAgree (hI : ∀ n, Fl4SpecA64.irqOracle n = Fl4SpecA64.irqVGICMaintenance) : PollAgreeA AR1 (fun _ _ => True) witPoll := by
  intro a c τ _
  have hv : AR1.take_pending_irq a = ok (syscall.NO_IRQ, a) := rfl
  rw [hv]
  refine (WP.spec_ok _).2 ⟨{ τ with machineState := { τ.machineState with irqState := τ.machineState.irqState + 1 } },
    ?_, ⟨_, rfl, rfl, rfl⟩, trivial, fun h => absurd rfl h⟩
  simp only [if_pos rfl]
  rw [witPoll_eq hI τ]
  exact Set.mem_singleton _

/-! ## The fault handler of the root thread is `Null` -/

theorem wit_faultCap {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64} :
    capA bst (witSc c0 r now mt sl uw) (slotIdx (bL.curW (witSc c0 r now mt sl uw)) layout.tcb.SLOT_FAULT_HANDLER) = .Null := by
  rw [curW2]
  have h3 : layout.tcb.SLOT_FAULT_HANDLER.val = 3 := by unfold layout.tcb.SLOT_FAULT_HANDLER; rfl
  have v0 : (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER).val = RTb + 96 := by
    rw [slotIdx_valG (by rw [vRT, h3]; omega), vRT, h3]
  have v1 : (core.num.U64.wrapping_add (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER) 8#u64).val = RTb + 104 := by
    rw [wa_valm, v0]
    exact Nat.mod_eq_of_lt (by simp)
  have w0 : bL.mem (witSc c0 r now mt sl uw) (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER) = 0#u64 := by
    have := wit_rtWords (c0 := c0) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) _ 96 (by norm_num) (by norm_num)
      (by rw [v0, vRT])
    rw [this]; simp [witRtW, rtW]
  have w1 : bL.mem (witSc c0 r now mt sl uw)
      (core.num.U64.wrapping_add (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER) 8#u64) = 0#u64 := by
    have := wit_rtWords (c0 := c0) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) _ 104 (by norm_num) (by norm_num)
      (by rw [v1, vRT])
    rw [this]; simp [witRtW, rtW]
  show CapRt.decodeF (bL.mem (witSc c0 r now mt sl uw) _).bv (bL.mem (witSc c0 r now mt sl uw) _).bv = _
  rw [w0, w1]
  first | rfl | decide | simp [CapRt.decodeF]

/-! ## The entry record and the charge -/

/-- The record at the entry of the witness. -/
abbrev WitJ (Z : XSetsA) (c0 : WitMsg) (r now mt sl : U64) (uw : U64 → U64) (s : BS) (a : WA) (σ : Fl4SpecA64.State Unit) : Prop :=
  JSyscallA bst (fun _ _ => True) Z (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U (w1H KB IB 1).scs
    (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r now mt sl uw) w1Tb w1Lv (IB : U64).val ((IB : U64).val + 1 * 8192)
    ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) Fl4SpecA64.fl4A64Platform.numNodes (J5A bst)
    (J7A bst (J7R2A bst AR1 Wit2.ar1_plat.ipa)) s a σ (w1MA IB 1)

theorem wit_entryIn (O : OpaqueWA) {c0 : WitMsg} {r mt sl : U64} {uw : U64 → U64} (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : WClock a (witSAc c0 wNow mt sl uw).machineState) :
    KEntryFaultInA bst AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U
      (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv (IB : U64).val
      ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) Wit2.ar1_plat.ipa (w1MA IB 1) WClock
      (witSc c0 r wNow mt sl uw) a (witSAc c0 wNow mt sl uw) where
  J := by
    rw [O.nodes]
    exact wit_syscallA (fun _ _ => True) Wit2.witArA (a := a) r wNow mt sl uw Wit2.ar1_plat.ipa trivial O.nodes hsl hr
  hvp := wit_hvp
  P := Wit2.ar1_now
  hClock := ha
  hnd := O.nd
  C := wit_counterStep
  hC := O.hC
  hNow := wit_hNow O
  hAr := WP.spec_mono (Fl4ProofsA64.P0.sched.update_timestamp.p0 bst AR1 _ a bstTotal Wit2.ar1_total) fun _ _ => trivial
  hmb := Wit2.ar1_fl4MinBudget O

/-- The `FAULT_IP` write leaves the spec state alone: the witness's `FAULT_IP` register is `NEXT_IP - 4`. -/
theorem wit_pc {c0 : WitMsg} {mt sl : U64} {uw : U64 → U64} :
    Fl4SpecA64.fl4SyscallFaultIP (Z := Unit) (witSAc c0 wNow mt sl uw).curThread (witSAc c0 wNow mt sl uw) =
      ({((), witSAc c0 wNow mt sl uw)}, False) := by
  have hk : (witSAc c0 wNow mt sl uw).kheap (witSAc c0 wNow mt sl uw).curThread = some (.tcb (witTcbA c0)) :=
    Function.update_self _ _ _
  rw [faultIP_eqA hk]
  have e : setReg (witTcbA c0) Fl4SpecA64.faultRegister
      ((witTcbA c0).tcbArch.tcbContext.userRegs Fl4SpecA64.nextInstructionRegister - 4) = (witTcbA c0) := by
    have h : (witTcbA c0).tcbArch.tcbContext.userRegs Fl4SpecA64.nextInstructionRegister - 4 =
        (witTcbA c0).tcbArch.tcbContext.userRegs Fl4SpecA64.faultRegister := by
      have hn : (witTcbA c0).tcbArch.tcbContext.userRegs Fl4SpecA64.nextInstructionRegister = 4194304#64 := rfl
      have hf : (witTcbA c0).tcbArch.tcbContext.userRegs Fl4SpecA64.faultRegister = 4194300#64 := rfl
      rw [hn, hf]; decide
    rw [h]
    unfold setReg
    have hr : Function.update (Fl4SpecA64.archTcbContextGet (witTcbA c0).tcbArch).userRegs Fl4SpecA64.faultRegister
        ((witTcbA c0).tcbArch.tcbContext.userRegs Fl4SpecA64.faultRegister) =
        (Fl4SpecA64.archTcbContextGet (witTcbA c0).tcbArch).userRegs := Function.update_eq_self _ _
    simp only [setRegUc, hr]
    rfl
  rw [e]
  unfold updK
  rw [Function.update_eq_self_iff.2 hk.symm]

/-- **`SysChargeA` at the witness**: the head refill is sufficient, so the exhausted-budget branch is vacuous. -/
theorem wit_hCharge (O : OpaqueWA) {c0 : WitMsg} {r mt sl : U64} {uw : U64 → U64} (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (a : WA) :
    SysChargeA bst AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U
      (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv (IB : U64).val
      ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) Wit2.ar1_plat.ipa (w1MA IB 1) WClock
      (witSc c0 r wNow mt sl uw) a (witSAc c0 wNow mt sl uw) := by
  unfold SysChargeA
  intro Q Rl τPC hpc J
  have hτ : τPC = witSAc c0 wNow mt sl uw := by
    have := hpc.symm.trans wit_pc
    exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst this))).2
  subst hτ
  unfold KEntryChargeA
  intro s1 a1 σ1 _ e _ _ _ _ _ _ _ suf
  have h := wit_hsuf O hsl e
  rw [h] at suf
  exact absurd (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst suf))).1 (by decide)


/-! ## The scope -/

theorem wit_hCs (O : OpaqueWA) : ∀ c ∈ witZA.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes := fun c hc => by
  rw [O.nodes]; exact hc

/-- The root thread's fault handler is `Null` at the spec's state too (`getCap` of the handler slot). -/
theorem wit_faultHandler_null {Z : XSetsA} {c0 : WitMsg} {r mt sl : U64} {uw : U64 → U64} {ab : WA} {τ : Fl4SpecA64.State Unit}
    (Jr : WitJ Z c0 r wNow mt sl uw (witSc c0 r wNow mt sl uw) ab τ) :
    Fl4SpecA64.getCap (Z := Unit) (Fl4SpecA64.getTcbFaultHandlerPtr τ.curThread) τ =
      ({(Fl4SpecA64.Cap.nullCap, τ)}, False) := by
  have ct : τ.curThread = specPtr (bL.curW (witSc c0 r wNow mt sl uw)) := Jr.j.1.sch.curThread
  have htZ : bL.curW (witSc c0 r wNow mt sl uw) ∈ Z.T := Jr.sr.curT
  obtain ⟨x, hk, hs⟩ := Jr.j.1.st.tcb _ ((Jr.j.1.thT _).2 htZ)
  obtain ⟨ac, e, hrel⟩ := hs 3 (by unfold tcbSlotsA; omega)
  have h3 : layout.tcb.SLOT_FAULT_HANDLER.val = 3 := by unfold layout.tcb.SLOT_FAULT_HANDLER; rfl
  have ev : slotIdx (bL.curW (witSc c0 r wNow mt sl uw)) layout.tcb.SLOT_FAULT_HANDLER =
      slotAddrA (specPtr (bL.curW (witSc c0 r wNow mt sl uw))) (BitVec.ofNat 64 3) := by
    rw [slotIdx_addrA, h3]
  have hc := wit_faultCap (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  rw [ev] at hc
  have hrel' : CapRelA (capA bst (witSc c0 r wNow mt sl uw) (slotAddrA (specPtr (bL.curW (witSc c0 r wNow mt sl uw))) (BitVec.ofNat 64 3))) ac := hrel
  rw [hc] at hrel'
  have hrel := hrel'
  have hac : ac = Fl4SpecA64.Cap.nullCap := hrel.2.symm
  subst hac
  rw [ct]
  exact getCap_tcb_eqA hk e

/-- **`SendScopeA` at the witness** (module docstring). -/
theorem wit_scope (O : OpaqueWA) (hI : ∀ n, Fl4SpecA64.irqOracle n = Fl4SpecA64.irqVGICMaintenance) {r mt sl : U64} {uw : U64 → U64} (U : WitUw uw) (rep : Bool)
    (call : Fl4SpecA64.Syscall) {Q : U64 → U64 → List U64} {Rl : U64 → List U64} {ab : WA}
    {τ : Fl4SpecA64.State Unit}
    (Jr : WitJ { witZA with Q := Q, R := Rl } WitMsg.copy r wNow mt sl uw (witS r wNow mt sl uw) ab τ) :
    SendScopeA bst AR1 (fun _ _ => True) { witZA with Q := Q, R := Rl } (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1)
      w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv (IB : U64).val
      ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) Fl4SpecA64.fl4A64Platform.numNodes
      (witS r wNow mt sl uw) ab τ (w1MA IB 1) WClock Wit2.ar1_plat rep (Fl4SpecA64.maybeHandleInterrupt true) call := by
  have hfm : A64FrameMasks bst (witS r wNow mt sl uw) := wit_frameMasks
  refine { hFault := ?_, hArm := ?_, hErr := ?_, HEnv := ?_ }
  · intro calling blocking donate _ _ f f' _
    obtain ⟨σ2, s2, hm, hf, B, Q2, R2, J2⟩ := Jr.faultNullA Wit2.ar1_total Wit2.ar1_plat (wit_hCs O) O.nodes f f'
      wit_faultCap (wit_faultHandler_null Jr)
    rw [hf]
    exact (WP.spec_ok _).2 ⟨σ2, hm, A64RelS3.ofJ J2 B.1⟩
  · intro calling blocking donate _ info buf r1 e mi sl' c excaps buffer argsU einfo ebuf elr _ Q' r0 s0 a0 hdec0 hgood
    obtain ⟨hlb, p, rx, gs, g, hslc⟩ := wit_hSel info buf r1 einfo ebuf elr
    have hr0 : r0 = .Ok () := by
      cases r0 with
      | Ok u => cases u; rfl
      | Err x => exact absurd (hgood x rfl) (Jr.cnCopy_notPreemptedA Q' hslc hlb hdec0)
    subst hr0
    have h21 := lblA_copy
    have h25 := lblA_mint
    have h26 := lblA_move
    have h27 := lblA_mutate
    have h28 := lblA_rotate
    by_cases hrt : info.label = fl4_abi.label.CNodeRotate
    · exact DispScopeA.of4 (Jr.cnodeRotate_runA Wit2.ar1_total Wit2.ar1_spi Wit2.ar1_plat hfm Q' hslc hrt hdec0)
    by_cases hcm : info.label = fl4_abi.label.CNodeCopy ∨ info.label = fl4_abi.label.CNodeMint
    · obtain ⟨X⟩ := Jr.cnCopy_armA Q' hslc hcm hdec0
      exact DispScopeA.of4 (Jr.cnodeCopyArm_scopeA Wit2.ar1_total Wit2.ar1_spi Wit2.ar1_plat hfm Q' X blocking calling
        donate)
    · have hmm : info.label = fl4_abi.label.CNodeMove ∨ info.label = fl4_abi.label.CNodeMutate := by
        rw [u64_eq_iffA] at hrt
        rw [u64_eq_iffA, u64_eq_iffA] at hcm ⊢
        omega
      exact DispScopeA.of4 (Jr.cnodeMove_runA Wit2.ar1_total Wit2.ar1_spi Wit2.ar1_plat hfm Q' hslc hmm hdec0)
  · intro calling blocking donate _ info buf r1 e x s' a' h1 h2 h3 h4 hdec _
    exact (wit_noDecodeErr U h1 h2 h3 h4 hdec).elim
  · refine
      { irq := ⟨Wit2.ar1_irqArch O, O.maxIRQ⟩
        hn := rfl
        hLimit := fun a' => Wit2.ar1_limit O a'
        hSend := fun calling blocking donate s' a' τ' _ hh => (wit_notPreempted U hh).elim
        poll := ⟨witPoll, wit_pollAgree hI, witPoll_pending, ?_⟩ }
    intro s' a' r' τ' irq a'' τ'' _ _ ht hne _
    have hv : AR1.take_pending_irq r'.2 = ok (syscall.NO_IRQ, r'.2) := rfl
    rw [hv] at ht
    exact absurd (congrArg Prod.fst (ok_inj_ff ht)).symm hne

/-! ## The entry runs -/

/-- **`kRuns` at the witness**: the syscall number is in range and the entry's `FAULT_IP` write finds the thread's
`TRAP_SYSCALLS` flag clear (its flags word is zero). -/
theorem wit_kRunsG {c0 : WitMsg} {r mt sl : U64} {uw : U64 → U64} (number : I64) (rep : Bool)
    (call : Fl4SpecA64.Syscall)
    (rng : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX) :
    kRuns bst (witSc c0 r wNow mt sl uw) (.syscall number rep call) := by
  have ct : sched.cur_thread bst (witSc c0 r wNow mt sl uw) = ok (bwv RTb) := by rw [cur_thread_ok, curW2]
  have hset : obj.Tcb.set_reg bst (bwv RTb) (witSc c0 r wNow mt sl uw) layout.reg.FAULT_IP
      (core.num.U64.wrapping_sub (bL.mem (witSc c0 r wNow mt sl uw) (regWA (bwv RTb) layout.reg.NEXT_IP)) 4#u64) =
      ok (bL.wr (witSc c0 r wNow mt sl uw) (Endp.regA (bwv RTb) layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (bL.mem (witSc c0 r wNow mt sl uw) (regWA (bwv RTb) layout.reg.NEXT_IP)) 4#u64)) := by
    obtain ⟨q, hq, e⟩ := spec_existsA (obj.Tcb.set_reg.spec (st := bst) (witSc c0 r wNow mt sl uw) (bwv RTb)
      layout.reg.FAULT_IP (core.num.U64.wrapping_sub (bL.mem (witSc c0 r wNow mt sl uw)
        (regWA (bwv RTb) layout.reg.NEXT_IP)) 4#u64))
    rw [hq, e]
  have fid : bL.wr (witSc c0 r wNow mt sl uw) (Endp.regA (bwv RTb) layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem (witSc c0 r wNow mt sl uw) (regWA (bwv RTb) layout.reg.NEXT_IP)) 4#u64) =
      witSc c0 r wNow mt sl uw := by
    have := wit_faultIP_id (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    rwa [curW2] at this
  have hf : bL.mem (witSc c0 r wNow mt sl uw) (core.num.U64.wrapping_add (bwv RTb) 3456#u64) = 0#u64 := by
    have v : (core.num.U64.wrapping_add (bwv RTb) 3456#u64).val = (bwv RTb).val + 3456 := by
      rw [wa_valm, vRT]; exact Nat.mod_eq_of_lt (by simp)
    have := wit_rtWords (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) _ 3456 (by norm_num) (by norm_num) v
    rw [this]; simp [witRtW, rtW]
  refine ⟨rng.1, rng.2, bwv RTb, _, witSc c0 r wNow mt sl uw, 0#u64, ct, tcb_reg_eqA _ _ _, hset.trans (by rw [fid]), ?_, ?_⟩
  · rw [flags_ok, hf]
  · first | simp | (apply UScalar.eq_of_val_eq; simp)

theorem wit_kRuns {c0 : WitMsg} {r mt sl : U64} {uw : U64 → U64} (number : I64) (rep : Bool) (call : Fl4SpecA64.Syscall)
    (hnum : number = syscallNumberA call) (hc : call = .sysSend ∨ call = .sysNBSend ∨ call = .sysCall) :
    kRuns bst (witSc c0 r wNow mt sl uw) (.syscall number rep call) := by
  have rng : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
    subst hnum
    rcases hc with rfl | rfl | rfl <;> simp only [syscallNumberA] <;>
      first | decide | scalar_tac | (constructor <;> simp [fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX,
        fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall] <;> decide)
  exact wit_kRunsG number rep call rng

/-- The witness's `r` exists: FL4's pointer of the spec's global page-table pointer. -/
theorem wit_r_ex : ∃ r : U64, specPtr r = Fl4SpecA64.armGlobalPtPtr :=
  ⟨fl4Ptr Fl4SpecA64.armGlobalPtPtr, by
    unfold specPtr fl4Ptr
    exact BitVec.sub_add_cancel _ _⟩

/-! ## Tier A -/

set_option maxHeartbeats 4000000 in
/-- **`syscallSend_refinesA` at the witness**, for `Send`, `NBSend` and `Call`. -/
theorem wit_tierA (O : OpaqueWA) (hI : ∀ n, Fl4SpecA64.irqOracle n = Fl4SpecA64.irqVGICMaintenance) {r mt sl : U64} {uw : U64 → U64} (U : WitUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) (ha : WClock a (witSA wNow mt sl uw).machineState)
    (number : I64) (rep : Bool) (call : Fl4SpecA64.Syscall) (hnum : number = syscallNumberA call)
    (hc : call = .sysSend ∨ call = .sysNBSend ∨ call = .sysCall) :
    kBodyA bst AR1 (witS r wNow mt sl uw) a (.syscall number rep call) ⦃ res =>
      StepPostA (fun s' a' τ => A64RelS3 bst (fun _ _ => True) AR1 Wit2.ar1_plat.ipa
        Fl4SpecA64.fl4A64Platform.numNodes witZA.Cs s' a' τ (w1MA IB 1))
        (kOpA (.syscall number rep call)) (witSA wNow mt sl uw) res ⦄ :=
  syscallSend_refinesA Wit2.ar1_total Wit2.ar1_spi Wit2.ar1_plat ⟨fun _ => (WP.spec_ok _).2 rfl⟩
    (Wit2.ar1_faultEnv O witZA (wit_hCs O)) O.hlimit O.hag O.hconv O.v2 number rep call hnum hc
    (wit_entryIn O hsl hr a ha) (wit_hCharge O hsl a)
    (fun Q Rl sb ab τ τPC _ eb _ Jr _ => by
      obtain ⟨a1, hb, -⟩ := wit_budget_id O hsl hr a ha
      rw [wit_faultIP_id, hb] at eb
      have e := ok_inj_ff eb
      have hsb : sb = witS r wNow mt sl uw := (congrArg (fun p => p.2.1) e).symm
      subst hsb
      exact wit_scope O hI U rep call Jr)

end

end Fl4ProofsA64.P3.Wit
