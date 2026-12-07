/-
P4 (DESIGN.md §9), E1, AArch64: **integrity of the three fault entries at the Rust level**: user exception, VM fault and the
bound-VCPU fault.

The three share one body shape, the budget gate `fl4BudgetOk` followed (on `true`) by a delivery to the current thread's
fault handler (`budgetThen_integrity`: `budgetOk_kept`, then `handleFault_cur` at the record P3 has after the gate). The
`finish` half is `fl4Finish_sig` at P3's body-end record (`finishFault`).

Premises: those of the P3 fault entries (`KEntryFaultInA`; [J] `hCharge`, `hcase`, `hFin`; the platform; for the VCPU
fault [S] `hg`, `hw32`), here with `hcase` asked only at the post-gate state of the run; the policy flags; [P] `hMax`;
`PasRefined`; [S] the current thread is the subject's (`hown`); [P] `hV` (`numListRegs ≤ 64` at the body's outcomes). No [W].

**Coverage.** The tops cover all of `handleFault`, endpoint delivery included: no statement excludes a handler cap, and
integrity is `handleFault_cur` for any handler. `hcase` is P3's refinement scope: its five arms (`Null`, receiver waiting,
donation, no donation, block) or, outside them, the delivery refinement itself (`FaultDeliverA`). Only the `w1` witnesses
(`AcWitFaultE1`) go down the `Null` path.
-/
import Fl4ProofsA64.P4.AcVmSched
import Fl4ProofsA64.P4.AcEntryTopS3b
import Fl4ProofsA64.P3.Stage3KEntryVcpuFaultA

set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4ProofsA64.P3 Fl4AcBase Fl4Spec Fl4SpecA64 Classical

noncomputable section

variable {S : Type} {st : machine.Store S} [LS : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {Lb : Type}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState} {Clock : A → MachineState → Prop}
  {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView} {aag : PASA Lb}

/-- **The body shared by the fault entries**: the budget gate, then `g` when it answers `true`. -/
theorem budgetThen_integrity {g : SMonad Unit Unit} {b : Bool} {τ τp : State Unit}
    (bspec : fl4BudgetOk (Z := Unit) σ = ({(b, τ)}, False)) (K : Integrity aag σ τ ∧ PasRefined aag τ)
    (hg : b = true → ∀ x ∈ (g τ).1, Integrity aag τ x.2 ∧ PasRefined aag x.2)
    (h : ((), τp) ∈ ((fl4BudgetOk >>= fun p => NonDet.when p g : SMonad Unit Unit) σ).1) :
    Integrity aag σ τp ∧ PasRefined aag τp := by
  obtain ⟨⟨p, s1⟩, h1, h2⟩ := bind_mem h
  rw [bspec] at h1
  obtain ⟨e1, e2⟩ := Prod.mk.inj (show (p, s1) = (b, τ) from h1)
  rw [e1, e2] at h2
  cases hb : b
  · rw [hb] at h2
    have : ((), τp) = ((), τ) := h2
    rw [(Prod.mk.inj this).2]
    exact K
  · have h3 : ((), τp) ∈ (g τ).1 := by rw [hb] at h2; exact h2
    have R := hg hb _ h3
    exact ⟨Integrity.trans K.1 R.1, R.2⟩

/-- The budget gate at a fault entry, with P3's record at the end (`FaultEndA`). -/
theorem faultGate (hPl : ArchPlat ar)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
      (sched.check_budget_restart st ar) fl4CheckBudgetRestart) :
    syscall.budget_ok st ar s a ⦃ r => ∃ τ, fl4BudgetOk (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      FaultEndA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m r.2.1 r.2.2 τ ⦄ :=
  WP.spec_mono (I.J.budgetOkSysA I.hvp I.P I.hClock I.hnd I.C I.hC I.hNow I.hAr I.hmb
    (fun s1 a1 σ1 hu e J1 En V CI R Act Cl suf => hCharge s1 a1 σ1 hu e J1 En V CI R Act Cl suf)) fun r h => by
    obtain ⟨τ, e, Q, hs⟩ := h
    refine ⟨τ, e, ⟨stack, Q⟩, ?_⟩
    obtain ⟨b, s1, a1⟩ := r
    cases b
    · exact I.J.bodyOKA_budgetFalse I.hvp I.P I.hClock I.hnd I.C I.hNow I.hAr I.hmb e
    · exact (hs rfl).1.bodyOKA

/-- **Integrity across the gate**, and P3's record at the state a `true` gate reaches. -/
theorem faultGate_kept (hPl : ArchPlat ar)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    {b : Bool} {τ : State Unit} (bspec : fl4BudgetOk (Z := Unit) σ = ({(b, τ)}, False)) :
    (Integrity aag σ τ ∧ PasRefined aag τ) ∧ aag.objAbs τ.curThread = aag.subject := by
  have htc : ∃ x, σ.kheap σ.curThread = some (.tcb x) := by
    obtain ⟨x, hk, -⟩ := I.J.ep.tcb _ I.J.sr.curT
    exact ⟨x, by rw [show σ.curThread = specPtr (LS.curW s) from I.J.sr.sch.curThread]; exact hk⟩
  have mb : (b, τ) ∈ ((fl4BudgetOk : SMonad Unit Bool) σ).1 := by rw [bspec]; exact Set.mem_singleton _
  have K := budgetOk_kept hm hp hown htc (IpcInvA.ofEntry I.J.toJStage3EntryA) (vfhSpec_of_entry I.J.toJStage3A) mb
  have ctb : IsCT (fl4BudgetOk : SMonad Unit Bool) := by
    unfold fl4BudgetOk fl4CheckBudgetRestart
    infer_instance
  exact ⟨K, by rw [ctb.ct σ _ mb]; exact hown⟩

/-- **`finish` after a fault delivery**, with integrity from the entry state to the exit state. -/
theorem finishFault (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (P : FinPlatA ar AR')
    {s' : S} {a' : A} {τ : State Unit}
    (R : FaultRelA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s' a' τ) (B : BodyOKA τ m)
    (F : FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ)
    (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hMax : kernelConfig.maxIRQ = 5375) (hb : Integrity aag σ τ ∧ PasRefined aag τ) (hV : τ.archState.armGicvcpuNumlistregs ≤ 64) :
    syscall.finish st ar s' a' ⦃ r => StepPostA (fun s'' a'' τ' =>
      KExitA st ar AR' hPl.ipa m s'' a'' τ' ∧ Integrity aag σ τ' ∧ PasRefined aag τ')
      (fl4Finish kLimitA view) τ r ⦄ := by
  refine WP.spec_mono (FaultRelA.finishA hA hPl arch hCs P R B F) ?_
  rintro r ⟨τ', hmem, k⟩
  obtain ⟨stack', Q, Rl, curOf, curScOf, J⟩ := R
  have hI : SigInv aag (sigSet τ) τ :=
    { pas := hb.2, qb := sigSet_queueBlocked hMax J, bs := sigSet_boundShape hMax J, bnd := sigSet_bound τ }
  have hf := fl4Finish_sig hm hact hfire kLimitA view τ ⟨hI, postSchedVm_of_rec hm hact hfire kLimitA view J hV hI⟩ ((), τ') hmem
  exact ⟨τ', hmem, k, Integrity.trans hb.1 hf.1, hf.2⟩

/-- **The entries whose body is the gate followed by `handle_fault` of the current thread.** -/
theorem faultEntry_integrity (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (e : KEventA) (run : kRuns st s e)
    (fe : error.Fault) (f : Fl4SpecA64.Fault) (hop : kOpA e = fl4BudgetFault f)
    (hcode : kBodyA st ar s a e = (do
      let (b, s1, a1) ← syscall.budget_ok st ar s a
      if b then (do let t ← sched.cur_thread st s1; faults.handle_fault st ar s1 a1 t fe) else ok (s1, a1)))
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
      (sched.check_budget_restart st ar) fl4CheckBudgetRestart)
    (deliver : ∀ s' a' τ, syscall.budget_ok st ar s a = ok (true, s', a') →
      fl4BudgetOk (Z := Unit) σ = ({(true, τ)}, False) →
      JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s' a' τ m →
      FaultDeliverA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m fe f s' a' τ)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    (hFin : ∀ s' a' τ, kBodyA st ar s a e = ok (s', a') → ((), τ) ∈ (kOpA e σ).1 → BodyOKA τ m →
      FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ)
    (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hMax : kernelConfig.maxIRQ = 5375) (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (hV : ∀ s' a' τ, kBodyA st ar s a e = ok (s', a') → ((), τ) ∈ (kOpA e σ).1 → τ.archState.armGicvcpuNumlistregs ≤ 64) :
    kCodeA st ar s a e ⦃ out =>
      StepPostA (fun s' a' τ => KExitA st ar AR' hPl.ipa m s' a' τ ∧ Integrity aag σ τ ∧ PasRefined aag τ)
        (kOpA e >>= fun _ => fl4Finish kLimitA view) σ out ⦄ := by
  have JS : ∀ s' a' τ, syscall.budget_ok st ar s a = ok (true, s', a') →
      fl4BudgetOk (Z := Unit) σ = ({(true, τ)}, False) →
      JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s' a' τ m := fun s' a' τ eq bspec =>
    (I.J.budgetOkTrueA I.hvp I.P I.hClock I.hnd I.C I.hC I.hNow I.hAr I.hmb
      (fun s1 a1 σ1 hu e J1 En V CI R Act Cl suf => hCharge s1 a1 σ1 hu e J1 En V CI R Act Cl suf) eq bspec).1
  have body : kBodyA st ar s a e ⦃ r => StepPostA
      (FaultEndA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m) (kOpA e) σ r ⦄ := by
    obtain ⟨⟨b, s1, a1⟩, eb, τ, bspec, Hr⟩ := spec_existsA (faultGate hPl I hCharge)
    rw [hcode, eb, bind_ok, hop]
    simp only [uncurry_apply_pair]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine (WP.spec_ok _).2 ⟨τ, ?_, Hr⟩
      rw [fl4BudgetFault, nd_bind_oneSc bspec]; rfl
    · simp only [↓reduceIte]
      refine WP.spec_mono (deliver s1 a1 τ eb bspec (JS s1 a1 τ eb bspec)) ?_
      rintro r ⟨υ, mem, h, B⟩
      refine ⟨υ, ?_, h, B.1⟩
      rw [fl4BudgetFault, nd_bind_oneSc bspec]; exact mem
  have hB : ∀ τp, ((), τp) ∈ (kOpA e σ).1 → Integrity aag σ τp ∧ PasRefined aag τp := by
    intro τp h
    obtain ⟨⟨b, s1, a1⟩, eb, τ, bspec, -⟩ := spec_existsA (faultGate hPl I hCharge)
    obtain ⟨K, ownτ⟩ := faultGate_kept hPl I hm hp hown bspec
    rw [hop] at h
    refine budgetThen_integrity bspec K (fun hb x hx => ?_) h
    simp only at hb
    subst hb
    have J := JS s1 a1 τ eb bspec
    rw [nd_gets_bindSc] at hx
    exact handleFault_cur hm K.2 (IpcInvA.ofEntry J.toJStage3EntryA) (vfhSpec_of_entry J.toJStage3A) ownτ hx
  rw [kCodeA_body s a e run]
  refine WP.spec_bind (reachedResultA body) ?_
  rintro ⟨s1, a1⟩ ⟨eb, τp, op, R, B⟩
  simp only [uncurry_apply_pair]
  refine WP.spec_mono (finishFault Env.hA hPl arch Env.hCs P R B (hFin s1 a1 τp eb op B) hm hact hfire hMax
    (hB τp op) (hV s1 a1 τp eb op)) ?_
  rintro out ⟨τ, hmem, k⟩
  exact ⟨τ, mem_bindA.2 ⟨((), τp), op, hmem⟩, k⟩

/-- **User exception: integrity at the Rust entry** (module docstring). -/
theorem kernelEntryUserException_integrityA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (number code : U64)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
      (sched.check_budget_restart st ar) fl4CheckBudgetRestart)
    (hcase : ∀ s' a' τ, syscall.budget_ok st ar s a = ok (true, s', a') →
      fl4BudgetOk (Z := Unit) σ = ({(true, τ)}, False) →
      JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s' a' τ m →
      FaultNullCaseA st s' τ ∨ FaultRecvCaseA st E s' τ ∨ FaultDonateCaseA st E s' τ ∨ FaultNoDonCaseA st E s' τ ∨
        FaultBlockCaseA st E s' τ ∨ FaultDeliverA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m
          (.UserException number code) (.userException number.bv code.bv) s' a' τ)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    (hFin : ∀ s' a' τ, kBodyA st ar s a (.userException number code) = ok (s', a') →
      ((), τ) ∈ (kOpA (.userException number code) σ).1 → BodyOKA τ m →
      FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ)
    (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hMax : kernelConfig.maxIRQ = 5375) (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (hV : ∀ s' a' τ, kBodyA st ar s a (.userException number code) = ok (s', a') →
      ((), τ) ∈ (kOpA (.userException number code) σ).1 → τ.archState.armGicvcpuNumlistregs ≤ 64) :
    kCodeA st ar s a (.userException number code) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA st ar AR' hPl.ipa m s' a' τ ∧ Integrity aag σ τ ∧ PasRefined aag τ)
        (kOpA (.userException number code) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  faultEntry_integrity hPl Env _ trivial (.UserException number code) (.userException number.bv code.bv) rfl rfl I
    hCharge (fun s' a' τ eq bspec J => J.deliverFaultA hPl Env (usrFault_userA (LS.curW s') number code)
      (fun _ _ => trivial) (hcase s' a' τ eq bspec J)) arch P hFin hm hact hfire hMax hp hown hV

/-- FL4's `handle_vm_fault` body builds the `VmFault` before delivering it. -/
theorem vmFaultBody_code (addr esr : U64) :
    kBodyA st ar s a (.vmFault addr esr) = (do
      let (b, s1, a1) ← syscall.budget_ok st ar s a
      if b then (do
        let t ← sched.cur_thread st s1
        faults.handle_fault st ar s1 a1 t (.VmFault addr esr (decide (((esr.bv >>> 26) &&& 63) = 32))))
      else ok (s1, a1)) := by
  have words : (do
      let i ← esr >>> 26#i32
      let i1 ← lift (i &&& 63#u64)
      vspace.vm_fault addr esr (i1 = 32#u64)) = ok (.VmFault addr esr (decide (((esr.bv >>> 26) &&& 63) = 32))) := by
    rw [shr_eqA esr 26#i32 (by decide) (by decide), bind_ok]
    simp only [lift, bind_ok, vspace.vm_fault]
    congr 2
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    exact ⟨fun h => congrArg UScalar.bv h, P1.eq_of_bv⟩
  have step : ∀ (s1 : S) (a1 : A) (t : U64), (do
      let i ← esr >>> 26#i32
      let i1 ← lift (i &&& 63#u64)
      let f ← vspace.vm_fault addr esr (i1 = 32#u64)
      faults.handle_fault st ar s1 a1 t f) =
      faults.handle_fault st ar s1 a1 t (.VmFault addr esr (decide (((esr.bv >>> 26) &&& 63) = 32))) := by
    intro s1 a1 t
    have := congrArg (fun r => Std.bind r (fun f => faults.handle_fault st ar s1 a1 t f)) words
    simpa only [Std.bind_assoc, bind_ok] using this
  simp only [kBodyA, step]

/-- **VM fault: integrity at the Rust entry** (module docstring). -/
theorem kernelEntryVmFault_integrityA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (addr esr : U64)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
      (sched.check_budget_restart st ar) fl4CheckBudgetRestart)
    (hcase : ∀ s' a' τ, syscall.budget_ok st ar s a = ok (true, s', a') →
      fl4BudgetOk (Z := Unit) σ = ({(true, τ)}, False) →
      JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s' a' τ m →
      FaultNullCaseA st s' τ ∨ FaultRecvCaseA st E s' τ ∨ FaultDonateCaseA st E s' τ ∨ FaultNoDonCaseA st E s' τ ∨
        FaultBlockCaseA st E s' τ ∨ FaultDeliverA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m
          (.VmFault addr esr (decide (((esr.bv >>> 26) &&& 63) = 32))) (fl4VmFault addr.bv esr.bv) s' a' τ)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    (hFin : ∀ s' a' τ, kBodyA st ar s a (.vmFault addr esr) = ok (s', a') →
      ((), τ) ∈ (kOpA (.vmFault addr esr) σ).1 → BodyOKA τ m →
      FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ)
    (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hMax : kernelConfig.maxIRQ = 5375) (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (hV : ∀ s' a' τ, kBodyA st ar s a (.vmFault addr esr) = ok (s', a') →
      ((), τ) ∈ (kOpA (.vmFault addr esr) σ).1 → τ.archState.armGicvcpuNumlistregs ≤ 64) :
    kCodeA st ar s a (.vmFault addr esr) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA st ar AR' hPl.ipa m s' a' τ ∧ Integrity aag σ τ ∧ PasRefined aag τ)
        (kOpA (.vmFault addr esr) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  faultEntry_integrity hPl Env _ trivial _ (fl4VmFault addr.bv esr.bv) rfl (vmFaultBody_code addr esr) I
    hCharge (fun s' a' τ eq bspec J => J.deliverFaultA hPl Env (usrFault_vmA (LS.curW s') addr esr)
      (fun _ _ => trivial) (hcase s' a' τ eq bspec J)) arch P hFin hm hact hfire hMax hp hown hV

/-- **Bound-VCPU fault: integrity at the Rust entry** (module docstring). -/
theorem kernelEntryVcpuFault_integrityA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (hsr : U64)
    (hg : (ucast 32 hsr.bv : Word32) ≠ 0x2000000)
    (hw32 : ucast 64 (ucast 32 hsr.bv : Word32) = hsr.bv)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
      (sched.check_budget_restart st ar) fl4CheckBudgetRestart)
    (hcase : VcpuFaultScopeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ hsr)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    (hFin : ∀ s' a' τ, kGuestBodyA st ar s a (.vcpuFault hsr) = ok (s', a') →
      ((), τ) ∈ (fl4BudgetVcpuFault (Z := Unit) (.archFault (.vcpuFault hsr.bv)) σ).1 → BodyOKA τ m →
      FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ)
    (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hMax : kernelConfig.maxIRQ = 5375) (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (hV : ∀ s' a' τ, kGuestBodyA st ar s a (.vcpuFault hsr) = ok (s', a') →
      ((), τ) ∈ (fl4BudgetVcpuFault (Z := Unit) (.archFault (.vcpuFault hsr.bv)) σ).1 → τ.archState.armGicvcpuNumlistregs ≤ 64) :
    kCodeA st ar s a (.guest (.vcpuFault hsr) (fl4VcpuFaultBody hsr.bv)) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA st ar AR' hPl.ipa m s' a' τ ∧ Integrity aag σ τ ∧ PasRefined aag τ)
        (kOpA (.guest (.vcpuFault hsr) (fl4VcpuFaultBody hsr.bv)) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ := by
  have hb := fl4VcpuFaultBody_eq (Z := Unit) hsr.bv hg
  rw [hw32] at hb
  show syscall.handle_vcpu_fault st ar s a hsr ⦃ out => StepPostA _
    (fl4VcpuFaultBody hsr.bv >>= fun _ => fl4Finish kLimitA view) σ out ⦄
  rw [hb]
  have hB : ∀ τp, ((), τp) ∈ (fl4BudgetVcpuFault (Z := Unit) (.archFault (.vcpuFault hsr.bv)) σ).1 →
      Integrity aag σ τp ∧ PasRefined aag τp := by
    intro τp h
    obtain ⟨⟨b, s1, a1⟩, eb, τ, bspec, -⟩ := spec_existsA (faultGate hPl I hCharge)
    obtain ⟨K, ownτ⟩ := faultGate_kept hPl I hm hp hown bspec
    refine budgetThen_integrity bspec K (fun hbt x hx => ?_) h
    simp only at hbt
    subst hbt
    have J := (I.J.budgetOkTrueA I.hvp I.P I.hClock I.hnd I.C I.hC I.hNow I.hAr I.hmb
      (fun s1 a1 σ1 hu e J1 En V CI R Act Cl suf => hCharge s1 a1 σ1 hu e J1 En V CI R Act Cl suf) eb bspec).1
    rw [nd_gets_bindSc] at hx
    -- the `FAULT_IP := NEXT_IP` write, and P3's record after it
    have ct : τ.curThread = specPtr (LS.curW s1) := J.sr.sch.curThread
    obtain ⟨xt, hkt, -⟩ := J.ep.tcb _ J.sr.curT
    have hk' : τ.kheap τ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
    have hc : m.curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact Env.hCs _ J.j.1.sch.cpuCs
    have nreg : (LS.mem s1 (regWA (LS.curW s1) layout.reg.NEXT_IP)).bv =
        xt.tcbArch.tcbContext.userRegs nextInstructionRegister := by
      rw [← (J.ep.at_tcb J.sr.curT hkt).regs nextInstructionRegister,
        show regIdxA nextInstructionRegister = layout.reg.NEXT_IP from regIdxA_nextIP]
      rfl
    obtain ⟨Q, Rl, J2⟩ := J.faultIpA Env.hA hPl rfl hc Env.hmb Env.hmax Env.htu hkt
      (LS.mem s1 (regWA (LS.curW s1) layout.reg.NEXT_IP))
    have pc := faultIPnext_eqA hk'
    obtain ⟨⟨u, τPC⟩, h1, h2⟩ := bind_mem hx
    have W := asUser_owned (aag := aag) K.2 ownτ (show ((u, τPC) : Unit × State Unit) ∈
      ((asUser τ.curThread (NonDet.bind (getRegister nextInstructionRegister) (fun n => setRegister faultRegister n)) :
        SMonad Unit Unit) τ).1 from h1)
    have e : τPC = updK τ (specPtr (LS.curW s1)) (.tcb (setReg xt faultRegister
        (LS.mem s1 (regWA (LS.curW s1) layout.reg.NEXT_IP)).bv)) := by
      rw [pc] at h1
      rw [(Prod.mk.inj (show (u, τPC) = ((), _) from h1)).2, ct, nreg]
    have cPC : τPC.curThread = τ.curThread := by rw [e]; rfl
    rw [← e] at J2
    rw [← cPC] at h2
    have R := handleFault_cur hm W.2 (IpcInvA.ofEntry J2.toJStage3EntryA) (vfhSpec_of_entry J2.toJStage3A)
      (by rw [cPC]; exact ownτ) h2
    exact ⟨Integrity.trans W.1 R.1, R.2⟩
  exact vcpuFault_recFA hPl Env hsr kLimitA view hw32 I hCharge hcase fun s' a' τ hr mem R B =>
    finishFault Env.hA hPl arch Env.hCs P R B (hFin s' a' τ hr mem B) hm hact hfire hMax (hB τ mem) (hV s' a' τ hr mem)

end

end Fl4ProofsA64.P4
