/-
P4 (DESIGN.md §9), x86_64 confidentiality **W10 W2: the Rust-level two-run theorem for the user-exception entry, and its witness worlds**
(`ConfEntryWitX`; scope **Option 1**: the conditional end-to-end theorem and the concrete initial relation; W3 = the concrete Conf-side premises).

* `userRust_conf`: for two Rust worlds of the witness platform at `JReachU40` (P3's `kernel_entry_reachU45nv` user-exception clause, `w1`/`w1h`
  of `ConfEntryWitPX` being two of them) whose two runs of `handle_user_exception` return, each run ends at a `Unit` outcome `σ_i'`
  (`EvOut ∧ RJ`) whose `DetExt` lifts are `KernOutX`-related. It composes P3 (`user_run_of`), the lift/embedding of `ConfEntryBaseX`
  (`DetEmb`, `fl4Conf_pair`) and the frozen kernel-exit relation on all pairs of `DetExt` outcomes (`hC`).
* The initial pair: `σ1D = liftX σ1 x`, `σ1hD = liftX σ1h x` are `ReadsEquivX` and `AffectsEquivX` for the two-label policy `wAagSX` (`lo` = the
  root thread's label, `hi` = the idle thread and its SC); they are different; the idle thread is neither readable nor affectable.
Named premises: [J-det] `hE` (`DetEmb`, pointwise on the Rust-chosen outcome), [S] `hC` (all `DetExt` outcome pairs are `KernOutX`-related:
`fl4Conf_all` from `xc4w_callKernel_rr2` along a common firing sequence, `hSame` [S]), [P] `X86HwP`, `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`,
`KCfgFL4`. **Open (W3): `hE`, `hC` at `σ1`/`σ1h` (the concrete event stage, `schedule`, `activateThread` there).** No [W].
-/
import Fl4Proofs.P4.ConfEntryWitPX
import Fl4Proofs.P4.ConfWitPolX
import Fl4Proofs.P4.ConfEquivRelX

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

/-- The ghost extension of both worlds (`workUnits := ks[WORK_UNITS]` is `0` at the boot, an empty child list). -/
def xExt : DetExt := ⟨0, fun _ => []⟩

def σ1D : State DetExt := liftX JBootQ.σ1 xExt
def σ1hD : State DetExt := liftX σ1h xExt

theorem idT_hi : idT.bv ∈ xwp_hiObjs := by
  rw [idT_bv]; simp [xwp_hiObjs]

theorem σ1D_kheap {p : ObjRef} (h : p ≠ idT.bv) : σ1D.kheap p = σ1hD.kheap p := by
  show JBootQ.σ1.kheap p = σ1h.kheap p
  rw [σ1h_kheap, Function.update_of_ne h]

theorem σ1D_idle : σ1D.kheap idT.bv = some (.tcb idleTcbV) := σ1_idleTcb

theorem σ1hD_idle : σ1hD.kheap idT.bv = some (.tcb (setReg idleTcbV .faultIP
    (idleTcbV.tcbArch.tcbContext.userRegs .nextIP - 2))) := by
  show σ1h.kheap idT.bv = _
  rw [σ1h_kheap, Function.update_self]

/-- The idle TCB is no ASID pool in either world, so the pool lookups agree. -/
theorem σ1D_pool (p : ObjRef) : asidPoolOfX σ1D p = asidPoolOfX σ1hD p := by
  by_cases e : p = idT.bv
  · subst e; simp [asidPoolOfX, σ1D_idle, σ1hD_idle]
  · simp [asidPoolOfX, σ1D_kheap e]

theorem σ1D_states (P : ExL → Prop) (hP : ∀ l, P l → l = ExL.lo) : StatesEquivForLabelsX wAagSX P σ1D σ1hD := by
  have ne : ∀ p, P (wAagSX.objAbs p) → p ≠ idT.bv := fun p hp e => by
    subst e
    have := hP _ hp
    rw [xwp_hi idT_hi] at this
    cases this
  exact
    { kheap := fun p hp => σ1D_kheap (ne p hp), machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩, cdt := fun _ _ => rfl,
      cdtList := fun _ _ => rfl, isOriginal := fun _ _ => rfl, irqStates := fun _ _ => rfl, irqNode := fun _ _ => rfl,
      x64Irq := fun _ _ => rfl, irqMasks := rfl, ioPorts := fun _ _ => rfl, readyQueues := fun _ _ => rfl,
      asids := fun a _ _ => ⟨rfl, fun p _ => ⟨by rw [σ1D_pool p], fun q q' h h' => by
        rw [σ1D_pool p, h'] at h; exact (congrArg (fun q => q (asidLowBitsOf a)) (Option.some.inj h)).symm⟩⟩, releaseQueue := rfl, fpu := fun _ _ => rfl }

theorem σ1D_reads : ReadsEquivX wAagSX σ1D σ1hD :=
  { states := fun d hd => σ1D_states _ (fun l e => by subst e; exact xwp_reads_lo hd), curThread := rfl, curDomain := rfl,
    schedulerAction := rfl, irqState := rfl, curTime := rfl, consumedTime := rfl, domainTime := rfl, domSched := rfl,
    curSc := fun _ => rfl, workUnits := rfl, timeState := rfl, lastMachineTime := rfl, releaseQueue := rfl,
    idleSc := rfl, x64Plat := rfl, x64NumIoapics := rfl, x64IoapicNirqs := rfl }

theorem σ1D_affects : AffectsEquivX wAagSX ExL.lo σ1D σ1hD :=
  fun _ => σ1D_states _ (fun _ x => xwp_reads_lo x)

/-- The two worlds are different (the hidden idle thread's `FaultIP`). -/
theorem σ1D_ne : σ1D ≠ σ1hD := fun h => σ1h_ne (by
  have e := congrArg (fun σ : State DetExt => truncX σ) h
  simpa [σ1D, σ1hD, truncX_liftX] using e.symm)

/-- The idle thread is neither readable nor affectable by the subject (`lo`). -/
theorem idle_silent : ¬ wAagSX.canRead idT.bv ∧ ¬ wAagSX.canAffect ExL.lo idT.bv := xwp_silent idT_hi

/-- The policy is well formed. -/
theorem σ1_policy : PolicyWfNI wAagSX := xwp_wfNI

/-! ## The all-hidden policy (the policy that refines the witness worlds) -/

/-- **Why `wAagSX` does not refine these worlds**: the root and idle TCB are both in domain `0`, and `PasRefined.domMap` puts a thread's label in its
domain's label set, so both threads (hence their objects) carry one label; the idle thread cannot be `hi` while the root thread is `lo`.
The policy that does refine them: every object, ASID and IRQ is `hi`, the subject `lo` owns nothing (it observes the whole world as hidden). -/
def aagH : PASX ExL where
  objAbs := fun _ => ExL.hi
  asidAbs := fun _ => ExL.hi
  irqAbs := fun _ => ExL.hi
  policy := xwp_gD
  subject := ExL.lo
  mayActivate := False
  mayEditReadyQueues := False
  maySendIrqs := False
  mayFireTimers := False
  mayChangeDomains := False
  domainAbs := fun _ => {ExL.hi}
  replyGrantLabels := Set.univ

theorem aagH_wf : aagH.PolicyWf := by
  unfold PAS.PolicyWf
  repeat' apply And.intro
  all_goals intros
  all_goals simp_all [aagH, xwp_gD]

theorem aagH_refl (a : Auth) : (ExL.hi, a, ExL.hi) ∈ aagH.policy := by simp [aagH, xwp_gD]

/-- `PasRefined` for every state without I/O-port caps (all objects carry the one label; `HasIoAbs ExL` puts ports on `lo`). -/
theorem aagH_refined {Z : Type} (σ : State Z)
    (hio : ∀ sl f l o, capsOfState σ sl ≠ some (.archObjectCap (.ioPortCap f l o)))
    (hctl : ∀ sl, capsOfState σ sl ≠ some (.archObjectCap .ioPortControlCap)) : PasRefined aagH σ where
  wf := aagH_wf
  irqMap := fun _ => rfl
  domMap := fun _ _ _ => rfl
  objs := fun _ _ _ _ => aagH_refl _
  asids := fun l a l' q => by
    cases q <;> exact aagH_refl _
  irqs := fun l a l' q => by
    cases q; exact aagH_refl _
  replyCapLabel := fun _ _ _ _ => rfl
  recvReplyLabel := fun _ _ _ _ _ _ _ => rfl
  replyGrantLabel := fun _ _ _ _ _ => Set.mem_univ _
  io := fun l a l' q => by
    cases q with
    | port ptr f l o p h1 _ _ => exact absurd h1 (hio ptr f l o)
    | ctl ptr p h1 => exact absurd h1 (hctl ptr)

/-- The caps of the witness world (`capsOfState`, the `capOf` view): null, the root CNode cap, the thread cap or the SC cap. -/
theorem σ1_capsOfState {sl : CslotPtr} {c : Cap} (h : capsOfState σ1D sl = some c) :
    c = .nullCap ∨ c = rootCnCap ∨ c = .threadCap rT.bv ∨ c = .schedContextCap rS.bv 0 := by
  obtain ⟨p, i⟩ := sl
  unfold capsOfState at h
  have hk : σ1D.kheap p = kh1 p := rfl
  rw [hk] at h
  cases hp : kh1 p with
  | none => rw [hp] at h; cases h
  | some ko =>
    rw [hp] at h
    have h' : Fl4Spec.capOf ko i = some c := h
    rcases kh1_objs hp with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | e | e | e | e | e | e <;> subst e
    · exact capAt1_cases' (sl := (p, i)) (by unfold SInvU.capAt; rw [σ1_kheap, hp]; exact h')
    · simp [Fl4Spec.capOf] at h'
    · exact capAt1_cases' (sl := (p, i)) (by
        unfold SInvU.capAt; rw [σ1_kheap, hp]; simp only [SInvU.capView, if_pos rootCs_wf]; exact h')
    · exact capAt1_cases' (sl := (p, i)) (by unfold SInvU.capAt; rw [σ1_kheap, hp]; exact h')
    · simp [Fl4Spec.capOf] at h'
    · left; simp [Fl4Spec.capOf, emptyCnode] at h'; exact h'.2.symm
    · simp [Fl4Spec.capOf] at h'
    · simp [Fl4Spec.capOf] at h'
    · simp [Fl4Spec.capOf] at h'

/-- The witness worlds hold no I/O-port cap. -/
theorem σ1D_noIo : (∀ sl f l o, capsOfState σ1D sl ≠ some (.archObjectCap (.ioPortCap f l o))) ∧
    (∀ sl, capsOfState σ1D sl ≠ some (.archObjectCap .ioPortControlCap)) :=
  ⟨fun sl f l o h => (by rcases σ1_capsOfState h with e | e | e | e <;> cases e),
   fun sl h => (by rcases σ1_capsOfState h with e | e | e | e <;> cases e)⟩

/-! ## The initial relation under the all-hidden policy -/

theorem aagH_distinct : aagH.DomainsDistinct := fun _ => ⟨ExL.hi, rfl⟩

theorem aagH_wfNI : PolicyWfNI aagH := by
  refine ⟨fun l _ => ?_, aagH_distinct, fun a b hab hne => absurd (show a = b from hab) hne⟩
  unfold PAS.PolicyWf
  repeat' apply And.intro
  all_goals intros
  all_goals simp_all [aagH, xwp_gD]

theorem σ1D_statesH (P : ExL → Prop) (hP : ∀ l, P l → l = ExL.lo) : StatesEquivForLabelsX aagH P σ1D σ1hD :=
  { kheap := fun p hp => by have := hP _ hp; simp [aagH] at this, machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    cdt := fun _ _ => rfl, cdtList := fun _ _ => rfl, isOriginal := fun _ _ => rfl, irqStates := fun _ _ => rfl,
    irqNode := fun _ _ => rfl, x64Irq := fun _ _ => rfl, irqMasks := rfl, ioPorts := fun _ _ => rfl, readyQueues := fun _ _ => rfl,
    asids := fun a _ _ => ⟨rfl, fun p _ => ⟨by rw [σ1D_pool p], fun q q' h h' => by
      rw [σ1D_pool p, h'] at h; exact (congrArg (fun q => q (asidLowBitsOf a)) (Option.some.inj h)).symm⟩⟩,
    releaseQueue := rfl, fpu := fun _ _ => rfl }

theorem σ1D_readsH : ReadsEquivX aagH σ1D σ1hD :=
  { states := fun d hd => σ1D_statesH _ (fun l e => by subst e; exact xwp_reads_lo hd), curThread := rfl, curDomain := rfl,
    schedulerAction := rfl, irqState := rfl, curTime := rfl, consumedTime := rfl, domainTime := rfl, domSched := rfl,
    curSc := fun _ => rfl, workUnits := rfl, timeState := rfl, lastMachineTime := rfl, releaseQueue := rfl,
    idleSc := rfl, x64Plat := rfl, x64NumIoapics := rfl, x64IoapicNirqs := rfl }

theorem σ1D_affectsH : AffectsEquivX aagH ExL.lo σ1D σ1hD :=
  fun _ => σ1D_statesH _ (fun _ x => xwp_reads_lo x)

theorem σ1D_refinedH : PasRefined aagH σ1D := aagH_refined σ1D σ1D_noIo.1 σ1D_noIo.2

/-- The write keeps every cap slot (`setReg` leaves the capability fields). -/
theorem σ1hD_caps (sl : CslotPtr) : capsOfState σ1hD sl = capsOfState σ1D sl := by
  obtain ⟨p, i⟩ := sl
  unfold capsOfState
  by_cases e : p = idT.bv
  · subst e; rw [σ1hD_idle, σ1D_idle]; rfl
  · rw [← σ1D_kheap e]

theorem σ1hD_refinedH : PasRefined aagH σ1hD :=
  aagH_refined σ1hD (fun sl f l o h => σ1D_noIo.1 sl f l o (by rw [← σ1hD_caps]; exact h))
    (fun sl h => σ1D_noIo.2 sl (by rw [← σ1hD_caps]; exact h))

/-! ## The conditional end-to-end theorem -/

variable {L : Type} [HasIoAbs L]

/-- **Rust-level two-run confidentiality of the user-exception entry** (module docstring). -/
theorem userRust_conf [X86HwP] (aag : PASX L) (l : L) (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet)
    (hCfg : KCfgFL4) {s₁ s₂ : WSt} {σ₁ σ₂ : State Unit}
    (hJ₁ : JReachU40 (L := wL) JBoot.warI1 wAR ipiMR s₁ σ₁.machineState σ₁)
    (hJ₂ : JReachU40 (L := wL) JBoot.warI1 wAR ipiMR s₂ σ₂.machineState σ₂)
    (hc₁ : σ₁.curThread ≠ σ₁.idleThread) (hc₂ : σ₂.curThread ≠ σ₂.idleThread) (n c : U64) (hu : UserHw n c) (x₁ x₂ : DetExt)
    (hE₁ : ∀ σ', EvOut false (.userLevelFault n.bv c.bv) σ₁ σ' →
      DetEmb (fl4CallKernel (Z := Unit) true (.userLevelFault n.bv c.bv)) (fl4CallKernel (Z := DetExt) true (.userLevelFault n.bv c.bv))
        σ₁ x₁ ((), σ'))
    (hE₂ : ∀ σ', EvOut false (.userLevelFault n.bv c.bv) σ₂ σ' →
      DetEmb (fl4CallKernel (Z := Unit) true (.userLevelFault n.bv c.bv)) (fl4CallKernel (Z := DetExt) true (.userLevelFault n.bv c.bv))
        σ₂ x₂ ((), σ'))
    (hC : ∀ δ₁ ∈ ((fl4CallKernel (Z := DetExt) true (.userLevelFault n.bv c.bv) : SMonad DetExt Unit) (liftX σ₁ x₁)).1,
      ∀ δ₂ ∈ ((fl4CallKernel (Z := DetExt) true (.userLevelFault n.bv c.bv) : SMonad DetExt Unit) (liftX σ₂ x₂)).1,
        KernOutX aag l δ₁.2 δ₂.2) :
    ∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit) (y₁ y₂ : DetExt),
      syscall.handle_user_exception wst JBoot.warI1 s₁ σ₁.machineState n c = ok r₁ ∧
      syscall.handle_user_exception wst JBoot.warI1 s₂ σ₂.machineState n c = ok r₂ ∧
      EvOut false (.userLevelFault n.bv c.bv) σ₁ σ₁' ∧ EvOut false (.userLevelFault n.bv c.bv) σ₂ σ₂' ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂' ∧
      KernOutX aag l (liftX σ₁' y₁) (liftX σ₂' y₂) := by
  obtain ⟨r₁, σ₁', hr₁, ho₁, hj₁⟩ := user_run_of O hFpu hFW hCfg hJ₁ hc₁ n c hu
  obtain ⟨r₂, σ₂', hr₂, ho₂, hj₂⟩ := user_run_of O hFpu hFW hCfg hJ₂ hc₂ n c hu
  obtain ⟨y₁, y₂, -, -, hK⟩ := fl4Conf_pair (KernOutX aag l) (τ₁ := ((), σ₁')) (τ₂ := ((), σ₂')) ho₁ ho₂ (hE₁ σ₁' ho₁) (hE₂ σ₂' ho₂) hC
  exact ⟨r₁, r₂, σ₁', σ₂', y₁, y₂, hr₁, hr₂, ho₁, ho₂, hj₁, hj₂, hK⟩

/-- **The witness instance**: the two distinct Rust worlds `w1`, `w1h` of `ConfEntryWitPX`, the all-hidden policy `aagH`, the ghost extension
`xExt`. The Conf-side premises `hE₁`, `hE₂` ([J-det]) and `hC` ([S]) at `σ1`/`σ1h` are **open (W3)**; the initial relation
(`ReadsEquivX`, `AffectsEquivX`, `PasRefined` for both, distinct worlds) is closed (`σ1D_readsH` …). -/
theorem w1_userRust_conf [X86HwP] (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hE₁ : ∀ σ', EvOut false (.userLevelFault (0#u64).bv (0#u64).bv) JBootQ.σ1 σ' →
      DetEmb (fl4CallKernel (Z := Unit) true (.userLevelFault (0#u64).bv (0#u64).bv))
        (fl4CallKernel (Z := DetExt) true (.userLevelFault (0#u64).bv (0#u64).bv)) JBootQ.σ1 xExt ((), σ'))
    (hE₂ : ∀ σ', EvOut false (.userLevelFault (0#u64).bv (0#u64).bv) σ1h σ' →
      DetEmb (fl4CallKernel (Z := Unit) true (.userLevelFault (0#u64).bv (0#u64).bv))
        (fl4CallKernel (Z := DetExt) true (.userLevelFault (0#u64).bv (0#u64).bv)) σ1h xExt ((), σ'))
    (hC : ∀ δ₁ ∈ ((fl4CallKernel (Z := DetExt) true (.userLevelFault (0#u64).bv (0#u64).bv) : SMonad DetExt Unit) σ1D).1,
      ∀ δ₂ ∈ ((fl4CallKernel (Z := DetExt) true (.userLevelFault (0#u64).bv (0#u64).bv) : SMonad DetExt Unit) σ1hD).1,
        KernOutX aagH ExL.lo δ₁.2 δ₂.2) :
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit) (y₁ y₂ : DetExt),
      syscall.handle_user_exception wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState 0#u64 0#u64 = ok r₁ ∧
      syscall.handle_user_exception wst JBoot.warI1 w1h σ1h.machineState 0#u64 0#u64 = ok r₂ ∧
      KernOutX aagH ExL.lo (liftX σ₁' y₁) (liftX σ₂' y₂)) ∧
    ReadsEquivX aagH σ1D σ1hD ∧ AffectsEquivX aagH ExL.lo σ1D σ1hD ∧ PasRefined aagH σ1D ∧ PasRefined aagH σ1hD ∧
      σ1D ≠ σ1hD ∧ w1h ≠ JBootQ.w1 := by
  refine ⟨?_, σ1D_readsH, σ1D_affectsH, σ1D_refinedH, σ1hD_refinedH, σ1D_ne, w1h_ne⟩
  obtain ⟨r₁, r₂, σ₁', σ₂', y₁, y₂, h₁, h₂, -, -, -, -, hK⟩ :=
    userRust_conf aagH ExL.lo O hFpu hFW hCfg jReachU40_w1I1 σ1h_jReachU40 σ1_nonIdle σ1_nonIdle 0#u64 0#u64
      ⟨by decide, by decide⟩ xExt xExt hE₁ hE₂ hC
  exact ⟨r₁, r₂, σ₁', σ₂', y₁, y₂, h₁, h₂, hK⟩

end

end Fl4Proofs.P4
