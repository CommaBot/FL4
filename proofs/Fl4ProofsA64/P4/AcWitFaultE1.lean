/-
P4 (DESIGN.md §9), E1, AArch64: **the three fault-entry tops are not vacuous** (`wit_userException_integrityA`,
`wit_vmFault_integrityA`, `wit_vcpuFault_integrityA`): every binder holds at `w1`, the boot state with the root thread
running (`wit_entryIn`), for the two-label policy `wsAag` (the subject owns the root thread's class and does not control the
bystander).

**Coverage.** The root thread's fault handler at `w1` is `Null` (valid, `validFaultHandler`), so each witness exercises
**only the no-handler path** (the thread becomes `inactive`). The delivery branch to an endpoint handler is covered by
`handleFault_cur` but has **no Rust-level witness**: that needs a new P3 world with an endpoint and a handler.
The tops themselves do not exclude it. At spec level, `σ_ipc` (`AcWitIpcA`, `call_exercise`) exercises the endpoint
Call-with-donation transition a fault send takes; it is not a `handleFault` run (no thread there has a fault handler).

Named premises: [P] `OpaqueWA`; the witness parameters (`sl`, `r`, the clock). No [W], no hooks.
-/
import Fl4ProofsA64.P4.AcEntryFaultE1
import Fl4ProofsA64.P4.AcWitSyscallS3b
import Fl4ProofsA64.P3.A64WitRichE10bA

set_option maxHeartbeats 4000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock witTm)

noncomputable section

variable {r mt sl : U64} {uw : U64 → U64}
local notation "S1" => witS r wNow mt sl uw
local notation "σ1" => witSA wNow mt sl uw
set_option quotPrecheck false in
local notation "pol" => wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread

/-- A `Null` handler word in the store is a `nullCap` handler in the related spec state. -/
theorem faultNull_spec {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
    {ar : machine.Arch A} {AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {nA : U64} {m : McState} {s : S} {a : A} {τ : State Unit}
    (J : JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a τ m)
    {t : U64} (ht : L.curW s = t)
    (hcap : capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) = .Null) :
    getCap (Z := Unit) (getTcbFaultHandlerPtr τ.curThread) τ = ({(Cap.nullCap, τ)}, False) := by
  have ct : τ.curThread = specPtr t := by rw [← ht]; exact J.j.1.sch.curThread
  have htZ : t ∈ Z.T := ht ▸ J.sr.curT
  obtain ⟨x, hk, hs⟩ := J.j.1.st.tcb _ ((J.j.1.thT _).2 htZ)
  obtain ⟨ac, e, hrel⟩ := hs 3 (by unfold tcbSlotsA; omega)
  have h3 : layout.tcb.SLOT_FAULT_HANDLER.val = 3 := by unfold layout.tcb.SLOT_FAULT_HANDLER; rfl
  have ev : slotIdx t layout.tcb.SLOT_FAULT_HANDLER = slotAddrA (specPtr t) (BitVec.ofNat 64 3) := by
    rw [slotIdx_addrA, h3]
  rw [ev] at hcap
  have hrel' : CapRelA (capA st s (slotAddrA (specPtr t) (BitVec.ofNat 64 3))) ac := hrel
  rw [hcap] at hrel'
  have hac : ac = Cap.nullCap := hrel'.2.symm
  subst hac
  rw [ct]
  exact getCap_tcb_eqA hk e

/-- With a `Null` handler, `handle_fault` makes no thread run a guest. -/
theorem handleFault_null_noVm {τ : State Unit} {t : ObjRef} {f : Fl4SpecA64.Fault}
    (hc : getCap (Z := Unit) (getTcbFaultHandlerPtr t) τ = ({(Cap.nullCap, τ)}, False)) (hv : NoVmA τ)
    {x : Unit × State Unit} (hx : x ∈ ((handleFault t f : SMonad Unit Unit) τ).1) : NoVmA x.2 := by
  unfold handleFault at hx
  rw [nd_pure_bindA] at hx
  obtain ⟨⟨c, s1⟩, h1, h2⟩ := bind_mem hx
  rw [hc] at h1
  obtain ⟨e1, e2⟩ := Prod.mk.inj (show (c, s1) = (Cap.nullCap, τ) from h1)
  rw [e1, e2] at h2
  obtain ⟨⟨sc, s2⟩, h3, h4⟩ := bind_mem h2
  have k1 : VmKA τ s2 := (VPresInst.pres (m := threadGet (Z := Unit) Tcb.tcbSchedContext t)) _ _ h3
  obtain ⟨⟨has, s3⟩, h5, h6⟩ := bind_mem h4
  obtain ⟨e3, e4⟩ := Prod.mk.inj (show (has, s3) = (false, s2) from h5)
  rw [e3, e4] at h6
  obtain ⟨⟨u, s4⟩, h7, h8⟩ := bind_mem h6
  have k2 : VmKA s2 s4 := setThreadState_vm t .inactive (by intro h; cases h) s2 _
    (by simpa [NonDet.unless, NonDet.when, handleNoFault] using h7)
  have e : x = ((), s4) := h8
  rw [e]
  exact (hv.of_vm k1).of_vm k2

/-- The premises of the fault entries at `w1`, and the post-gate state: the store is unchanged, the handler is `Null` and
no thread runs a guest. -/
theorem wit_faultSide (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ1).machineState) :
    KEntryChargeA bst AR1 (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U (w1H KB IB 1).scs
      (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv (IB : U64).val ((IB : U64).val + 1 * 8192)
      ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) Wit2.ar1_plat.ipa (w1MA IB 1) WClock S1 a σ1
      (sched.check_budget_restart bst AR1) fl4CheckBudgetRestart ∧
    (∀ s' a' τ, syscall.budget_ok bst AR1 S1 a = ok (true, s', a') → fl4BudgetOk (Z := Unit) σ1 = ({(true, τ)}, False) →
      s' = S1 ∧ NoVmA τ) ∧
    ∃ a1 τ, syscall.budget_ok bst AR1 S1 a = ok (true, S1, a1) ∧ fl4BudgetOk (Z := Unit) σ1 = ({(true, τ)}, False) := by
  have I := wit_entryIn (c0 := .copy) (uw := uw) (mt := mt) O hsl hr a ha
  have hC : KEntryChargeA bst AR1 (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U
      (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv (IB : U64).val
      ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) Wit2.ar1_plat.ipa (w1MA IB 1) WClock
      S1 a σ1 (sched.check_budget_restart bst AR1) fl4CheckBudgetRestart := by
    unfold KEntryChargeA
    intro s1 a1 σ2 _ e _ _ _ _ _ _ _ suf
    rw [wit_hsuf O hsl e] at suf
    exact absurd (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst suf))).1 (by decide)
  obtain ⟨a1, eb, -⟩ := wit_budget_id (c0 := .copy) (uw := uw) (mt := mt) (r := r) O hsl hr a ha
  refine ⟨hC, fun s' a' τ e bs => ⟨?_, ?_⟩, ?_⟩
  · rw [eb] at e
    exact (Prod.mk.inj (Prod.mk.inj (ok_inj_ff e)).2).1.symm
  · exact (wit_noVm (mt := mt) (sl := sl) (uw := uw)).of_vm (budgetOk_vm (by rw [bs]; exact Set.mem_singleton _))
  · have h := faultGate Wit2.ar1_plat I hC
    rw [eb, WP.spec_ok] at h
    obtain ⟨τ, e, -⟩ := h
    exact ⟨a1, τ, eb, e⟩

/-- A `budget; handle_fault` body at `w1` ends with no thread running a guest. -/
theorem wit_faultBody_noVm (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ1).machineState) {f : Fl4SpecA64.Fault} {τp : State Unit}
    (h : ((), τp) ∈ (fl4BudgetFault (Z := Unit) f σ1).1) : FinFacts τp := by
  have I := wit_entryIn (c0 := .copy) (uw := uw) (mt := mt) O hsl hr a ha
  obtain ⟨hC, hP, a1, τ, eb, bs⟩ := wit_faultSide (r := r) (mt := mt) (uw := uw) O hsl hr a ha
  have J := (I.J.budgetOkTrueA I.hvp I.P I.hClock I.hnd I.C I.hC I.hNow I.hAr I.hmb
    (fun s1 a1 σ2 hu e J1 En V CI R Act Cl suf => hC s1 a1 σ2 hu e J1 En V CI R Act Cl suf) eb bs).1
  unfold fl4BudgetFault at h
  obtain ⟨⟨p, s1⟩, h1, h2⟩ := bind_mem h
  rw [bs] at h1
  obtain ⟨e1, e2⟩ := Prod.mk.inj (show (p, s1) = (true, τ) from h1)
  rw [e1, e2] at h2
  have h3 : ((), τp) ∈ ((NonDet.gets (fun k : State Unit => k.curThread) >>= fun ct => handleFault ct f :
      SMonad Unit Unit) τ).1 := h2
  rw [nd_gets_bindSc] at h3
  exact handleFault_null_noVm (faultNull_spec J rfl
    (wit_faultCap (c0 := .copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw))) (hP _ _ _ eb bs).2 h3

/-- **`kernelEntryUserException_integrityA` at `w1`** (module docstring: the no-handler path only). -/
theorem wit_userException_integrityA (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) (ha : WClock a (σ1).machineState) (number code : U64) :
    (pol).PolicyWf ∧ PasRefined pol σ1 ∧ ((pol).subject, Auth.control, true) ∉ (pol).policy ∧
    kCodeA bst AR1 S1 a (.userException number code) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ ∧
          Integrity pol σ1 τ ∧ PasRefined pol τ)
        (kOpA (.userException number code) >>= fun _ => fl4Finish kLimitA
          (gapViewA bst AR1 (kBodyA bst AR1 S1 a (.userException number code)))) σ1 out ⦄ := by
  obtain ⟨hC, hP, -⟩ := wit_faultSide (r := r) (mt := mt) (uw := uw) O hsl hr a ha
  refine ⟨wsAag_wf _ _, wsAag_refined _ _, wsAag_nontrivial _ _, ?_⟩
  refine kernelEntryUserException_integrityA Wit2.ar1_plat (Wit2.ar1_faultEnv O witZA (wit_hCs O)) number code
    (wit_entryIn (c0 := .copy) (uw := uw) (mt := mt) O hsl hr a ha) hC (fun s' a' τ e bs J => ?_)
    Wit2.witArchSwOf (Wit2.ar1_finPlat O) (tm := witTm)
    (fun _ _ _ hb _ B => Wit.RE.finishAt_ofBody O Wit2.witArchSwOf (wit_hCs O) hb B)
    trivial trivial trivial O.maxIRQ (wsAag_refined _ _) (wsAag_own _ _)
    (fun _ _ _ _ h => wit_faultBody_noVm O hsl hr a ha h)
  obtain ⟨rfl, -⟩ := hP _ _ _ e bs
  have hcap := wit_faultCap (c0 := .copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  exact Or.inl ⟨hcap, faultNull_spec J rfl hcap⟩

/-- **`kernelEntryVmFault_integrityA` at `w1`** (module docstring: the no-handler path only). -/
theorem wit_vmFault_integrityA (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) (ha : WClock a (σ1).machineState) (addr esr : U64) :
    (pol).PolicyWf ∧ PasRefined pol σ1 ∧ ((pol).subject, Auth.control, true) ∉ (pol).policy ∧
    kCodeA bst AR1 S1 a (.vmFault addr esr) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ ∧
          Integrity pol σ1 τ ∧ PasRefined pol τ)
        (kOpA (.vmFault addr esr) >>= fun _ => fl4Finish kLimitA
          (gapViewA bst AR1 (kBodyA bst AR1 S1 a (.vmFault addr esr)))) σ1 out ⦄ := by
  obtain ⟨hC, hP, -⟩ := wit_faultSide (r := r) (mt := mt) (uw := uw) O hsl hr a ha
  refine ⟨wsAag_wf _ _, wsAag_refined _ _, wsAag_nontrivial _ _, ?_⟩
  refine kernelEntryVmFault_integrityA Wit2.ar1_plat (Wit2.ar1_faultEnv O witZA (wit_hCs O)) addr esr
    (wit_entryIn (c0 := .copy) (uw := uw) (mt := mt) O hsl hr a ha) hC (fun s' a' τ e bs J => ?_)
    Wit2.witArchSwOf (Wit2.ar1_finPlat O) (tm := witTm)
    (fun _ _ _ hb _ B => Wit.RE.finishAt_ofBody O Wit2.witArchSwOf (wit_hCs O) hb B)
    trivial trivial trivial O.maxIRQ (wsAag_refined _ _) (wsAag_own _ _)
    (fun _ _ _ _ h => wit_faultBody_noVm O hsl hr a ha h)
  obtain ⟨rfl, -⟩ := hP _ _ _ e bs
  have hcap := wit_faultCap (c0 := .copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  exact Or.inl ⟨hcap, faultNull_spec J rfl hcap⟩

/-- The `FAULT_IP` write at `w1` leaves the handler words alone. -/
theorem wit_faultCap_wr {v : U64} :
    capA bst (bL.wr S1 (Endp.regA (bwv RTb) layout.reg.FAULT_IP) v) (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER)
      = .Null := by
  have h := wit_faultCap (c0 := .copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  rw [curW2] at h
  have h3 : layout.tcb.SLOT_FAULT_HANDLER.val = 3 := by unfold layout.tcb.SLOT_FAULT_HANDLER; rfl
  have v0 : (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER).val = RTb + 96 := by
    rw [slotIdx_valG (by rw [vRT, h3]; omega), vRT, h3]
  have v1 : (core.num.U64.wrapping_add (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER) 8#u64).val = RTb + 104 := by
    rw [wa_valm, v0]
    exact Nat.mod_eq_of_lt (by simp)
  have n0 : slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER ≠ Endp.regA (bwv RTb) layout.reg.FAULT_IP := fun e => by
    have := congrArg UScalar.val e
    rw [v0, Wit.RE.rich_ip_val] at this; norm_num at this
  have n1 : core.num.U64.wrapping_add (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER) 8#u64 ≠
      Endp.regA (bwv RTb) layout.reg.FAULT_IP := fun e => by
    have := congrArg UScalar.val e
    rw [v1, Wit.RE.rich_ip_val] at this; norm_num at this
  show CapRt.decodeF (bL.mem _ _).bv (bL.mem _ _).bv = _
  rw [show ∀ x, x ≠ Endp.regA (bwv RTb) layout.reg.FAULT_IP →
      bL.mem (bL.wr S1 (Endp.regA (bwv RTb) layout.reg.FAULT_IP) v) x = bL.mem S1 x from
        fun x hx => Function.update_of_ne hx _ _] <;> try assumption
  rw [show bL.mem (bL.wr S1 (Endp.regA (bwv RTb) layout.reg.FAULT_IP) v)
      (core.num.U64.wrapping_add (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER) 8#u64) =
      bL.mem S1 (core.num.U64.wrapping_add (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER) 8#u64) from
        Function.update_of_ne n1 _ _]
  exact h

/-- The `FAULT_IP := NEXT_IP` write after the gate at `w1`: the spec state, its record, and no thread in a guest. -/
theorem wit_vcpuWr (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ1).machineState) {a1 : WA} {τ : State Unit}
    (eb : syscall.budget_ok bst AR1 S1 a = ok (true, S1, a1)) (bs : fl4BudgetOk (Z := Unit) σ1 = ({(true, τ)}, False)) :
    ∃ τPC, fl4VcpuFaultIP (Z := Unit) τ.curThread τ = ({((), τPC)}, False) ∧ τPC.curThread = specPtr (bwv RTb) ∧
      NoVmA τPC ∧ ∃ Q Rl, JSyscallA bst (fun _ _ => True) { witZA with Q := Q, R := Rl } (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB)
        fl4A64Platform.numNodes (J5A bst) (J7A bst (J7R2A bst AR1 Wit2.ar1_plat.ipa))
        (bL.wr S1 (Endp.regA (bL.curW S1) layout.reg.FAULT_IP) (bL.mem S1 (regWA (bL.curW S1) layout.reg.NEXT_IP)))
        a1 τPC (w1MA IB 1) := by
  have I := wit_entryIn (c0 := .copy) (uw := uw) (mt := mt) O hsl hr a ha
  obtain ⟨hC, hP, -⟩ := wit_faultSide (r := r) (mt := mt) (uw := uw) O hsl hr a ha
  have Env : FaultEnvA bst AR1 witZA := Wit2.ar1_faultEnv O witZA (wit_hCs O)
  have J := (I.J.budgetOkTrueA I.hvp I.P I.hClock I.hnd I.C I.hC I.hNow I.hAr I.hmb
    (fun s1 a1 σ2 hu e J1 En V CI R Act Cl suf => hC s1 a1 σ2 hu e J1 En V CI R Act Cl suf) eb bs).1
  have cur : bL.curW S1 = bwv RTb := curW2 (c0 := .copy)
  have ct : τ.curThread = specPtr (bL.curW S1) := J.sr.sch.curThread
  obtain ⟨xt, hkt, -⟩ := J.ep.tcb _ J.sr.curT
  have hk' : τ.kheap τ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
  have hc : (w1MA IB 1).curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact Env.hCs _ J.j.1.sch.cpuCs
  have nreg : (bL.mem S1 (regWA (bL.curW S1) layout.reg.NEXT_IP)).bv =
      xt.tcbArch.tcbContext.userRegs nextInstructionRegister := by
    rw [← (J.ep.at_tcb J.sr.curT hkt).regs nextInstructionRegister,
      show regIdxA nextInstructionRegister = layout.reg.NEXT_IP from regIdxA_nextIP]
    rfl
  obtain ⟨Q, Rl, J2⟩ := J.faultIpA Env.hA Wit2.ar1_plat rfl hc Env.hmb Env.hmax Env.htu hkt
    (bL.mem S1 (regWA (bL.curW S1) layout.reg.NEXT_IP))
  refine ⟨updK τ (specPtr (bL.curW S1)) (.tcb (setReg xt faultRegister
      (bL.mem S1 (regWA (bL.curW S1) layout.reg.NEXT_IP)).bv)),
    by rw [faultIPnext_eqA hk', ct, ← nreg], ct.trans (by rw [cur]), ?_, Q, Rl, J2⟩
  intro p y hy
  change Function.update τ.kheap (specPtr (bL.curW S1)) _ p = some (.tcb y) at hy
  by_cases c : p = specPtr (bL.curW S1)
  · rw [c, Function.update_self] at hy
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
    exact (hP _ _ _ eb bs).2 _ xt hkt
  · rw [Function.update_of_ne c] at hy
    exact (hP _ _ _ eb bs).2 p y hy

/-- **`kernelEntryVcpuFault_integrityA` at `w1`**, `hsr = 0` (module docstring: the no-handler path only). -/
theorem wit_vcpuFault_integrityA (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) (ha : WClock a (σ1).machineState) :
    (pol).PolicyWf ∧ PasRefined pol σ1 ∧ ((pol).subject, Auth.control, true) ∉ (pol).policy ∧
    kCodeA bst AR1 S1 a (.guest (.vcpuFault 0#u64) (fl4VcpuFaultBody (0#u64).bv)) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ ∧
          Integrity pol σ1 τ ∧ PasRefined pol τ)
        (kOpA (.guest (.vcpuFault 0#u64) (fl4VcpuFaultBody (0#u64).bv)) >>= fun _ => fl4Finish kLimitA
          (gapViewA bst AR1 (kGuestBodyA bst AR1 S1 a (.vcpuFault 0#u64)))) σ1 out ⦄ := by
  obtain ⟨hC, hP, a1, τ1, eb1, bs1⟩ := wit_faultSide (r := r) (mt := mt) (uw := uw) O hsl hr a ha
  have I := wit_entryIn (c0 := .copy) (uw := uw) (mt := mt) O hsl hr a ha
  have cur : bL.curW S1 = bwv RTb := curW2 (c0 := .copy)
  have hcap : capA bst (bL.wr S1 (Endp.regA (bL.curW S1) layout.reg.FAULT_IP)
      (bL.mem S1 (regWA (bL.curW S1) layout.reg.NEXT_IP))) (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER) = .Null := by
    rw [cur]; exact wit_faultCap_wr
  refine ⟨wsAag_wf _ _, wsAag_refined _ _, wsAag_nontrivial _ _, ?_⟩
  refine kernelEntryVcpuFault_integrityA Wit2.ar1_plat (Wit2.ar1_faultEnv O witZA (wit_hCs O)) 0#u64 hsr0_ok.1 hsr0_ok.2
    I hC (fun Q Rl sb ab τ τPC e bs pc J => ?_) Wit2.witArchSwOf (Wit2.ar1_finPlat O) (tm := witTm)
    (fun _ _ _ hb _ B => Wit.RE.finishAt_ofBody O Wit2.witArchSwOf (wit_hCs O) hb B)
    trivial trivial trivial O.maxIRQ (wsAag_refined _ _) (wsAag_own _ _) (fun _ _ τp _ h => ?_)
  · -- the handler scope after the `FAULT_IP` write
    obtain ⟨rfl, -⟩ := hP _ _ _ e bs
    have eab : ab = a1 := by
      rw [eb1] at e
      exact (Prod.mk.inj (Prod.mk.inj (ok_inj_ff e)).2).2.symm
    rw [eab] at e J
    obtain ⟨τW, pw, ctW, -, -⟩ := wit_vcpuWr (r := r) (mt := mt) (uw := uw) O hsl hr a ha e bs
    have eW : τPC = τW := by
      rw [pw] at pc
      exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst pc))).2.symm
    have hcur := specPtr_inj (J.sr.sch.curThread.symm.trans (eW ▸ ctW))
    exact Or.inl ⟨by rw [hcur]; exact hcap, faultNull_spec J hcur hcap⟩
  · -- `FinFacts` at the body's end
    unfold fl4BudgetVcpuFault at h
    obtain ⟨⟨p, s1⟩, h1, h2⟩ := bind_mem h
    rw [bs1] at h1
    obtain ⟨e1, e2⟩ := Prod.mk.inj (show (p, s1) = (true, τ1) from h1)
    rw [e1, e2] at h2
    have h3 : ((), τp) ∈ ((NonDet.gets (fun k : State Unit => k.curThread) >>= fun ct =>
        fl4VcpuFaultIP ct >>= fun _ => handleFault ct (.archFault (.vcpuFault (0#u64).bv)) : SMonad Unit Unit) τ1).1 := h2
    rw [nd_gets_bindSc] at h3
    obtain ⟨τW, pw, ctW, nvW, Q, Rl, J2⟩ := wit_vcpuWr (r := r) (mt := mt) (uw := uw) O hsl hr a ha eb1 bs1
    obtain ⟨⟨u, s2⟩, h4, h5⟩ := bind_mem h3
    rw [pw] at h4
    rw [(Prod.mk.inj (show (u, s2) = ((), τW) from h4)).2] at h5
    have hcur := specPtr_inj (J2.sr.sch.curThread.symm.trans ctW)
    have hc := faultNull_spec J2 hcur hcap
    have ec : τ1.curThread = τW.curThread := by
      have J := (I.J.budgetOkTrueA I.hvp I.P I.hClock I.hnd I.C I.hC I.hNow I.hAr I.hmb
        (fun s1 a1 σ2 hu e J1 En V CI R Act Cl suf => hC s1 a1 σ2 hu e J1 En V CI R Act Cl suf) eb1 bs1).1
      rw [ctW, ← cur]; exact J.sr.sch.curThread
    rw [ec] at h5
    exact handleFault_null_noVm hc nvW h5

end

end Fl4ProofsA64.P4
