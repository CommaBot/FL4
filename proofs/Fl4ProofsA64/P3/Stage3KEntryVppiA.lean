/-
P3 (aarch64, A64 P6 guest-B, G4): **the bound-VCPU virtual-PPI entry** (`syscall.handle_vppi_event_entry` →
`vcpu.handle_vppi_event`, the `vppi` guest entry of `kGuestBodyA`).

* `setVppiFault_exactA`, `usrFault_vppiA`: `set_fault` of a `VppiEvent` is the four fault words (type 9, `w0` = the
  IRQ); a `UsrFaultA` for the spec's `vppiEvent`.
* `JSyscallA.ofSpecA`: the syscall-entry record from a `JStage3A` and the spec-side entry facts (the words `running`,
  `curSc`, `cur` are derived from the spec through the record's relations).
* `vppi_specKeepA`: a step that changes only a VCPU object and the interrupt masks keeps those spec facts.

Named premises: [J] `InqBitsA` (the `inq` word < 4, not derivable from `SchedQueuesInvX` (it constrains only bits 0 and 1), needs a lead ruling; as `P3/Stage3KEntryVgicA`), [P] `irq.val < 2^13` (the IRQ number
of the vPPI line fits the spec's `irqLen`), [J] `hcase` (the handler cap's scope), the exhausted-charge guard
(`ChargeGuardPremA`). New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryVgicA
import Fl4ProofsA64.P3.Stage3VcpuExitA
import Fl4ProofsA64.P3.VcpuTimestampA
import Fl4ProofsA64.P3.VcpuPremisesA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-! ## The fault words -/

section faultWords
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem setVppiFault_exactA (s : S) (t irq : U64) :
    faults.set_fault st s t (.VppiEvent irq) =
      ok (faultWordsA st s t fl4_abi.consts.fault.VPPIEvent irq 0#u64 0#u64) := by
  unfold faults.set_fault faultWordsA
  simp only [bind_ok, uncurry_apply_pair]
  rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_type.spec (st := st) s t _), bind_ok]
  rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_w0.wr (st := st) _ t irq), bind_ok]
  rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_w1.wr (st := st) _ t 0#u64), bind_ok]
  exact eq_of_spec_fd (P1.obj.Tcb.set_fault_w2.wr _ t 0#u64)

/-- A `VppiEvent` is a `UsrFaultA` (type 9, word 0 = the IRQ), for an IRQ number that fits the spec's `irqLen`. -/
theorem usrFault_vppiA (t irq : U64) (h : irq.val < 2 ^ irqLen) :
    UsrFaultA st t (.VppiEvent irq) fl4_abi.consts.fault.VPPIEvent irq 0#u64 0#u64
      (.archFault (.vppiEvent (ucast irqLen irq.bv))) := by
  have e : (fl4_abi.consts.fault.VPPIEvent : U64) = 9#u64 := by
    unfold fl4_abi.consts.fault.VPPIEvent; rfl
  refine ⟨fun s => setVppiFault_exactA s t irq, ?_, ?_, fun _ h => by (cases h), fun _ _ _ => ?_⟩
  · rw [e]; decide
  · rw [e]; decide
  · refine ⟨e, ?_⟩
    show irq.val = (BitVec.setWidth irqLen irq.bv).toNat
    rw [BitVec.toNat_setWidth]
    exact (Nat.mod_eq_of_lt h).symm

end faultWords

/-! ## The syscall-entry record from the spec facts -/

section recordA
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **The syscall-entry record from a `JStage3A` and the spec-side entry facts**: the words `running`, `curSc` and `cur`
follow from the relations (`SchedRelA.tcb`, `relOn`, the SC renaming's injectivity). -/
theorem JSyscallA.ofSpecA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (CI : CurInvA σ) (off : OffOKA σ) (offR : OffReadyA σ) (ai : ActIdleA σ)
    (cn : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc) (vt : ValidMachineTimeA σ) (sa : SActA σ)
    (act : σ.schedulerAction = .resumeCurThread)
    (run : ∀ x, σ.kheap σ.curThread = some (.tcb x) → runnable x.tcbState = true) :
    JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  obtain ⟨t, hkt, hsc, -⟩ := CI.tcb
  obtain ⟨x, hkx, -, hscx⟩ := J.j.1.sch.tcb _ htZ
  have hk : σ.kheap σ.curThread = some (.tcb x) := by rw [ct]; exact hkx
  rw [hk] at hkt
  cases hkt
  have hrunx := run _ hk
  have hr : Runnable (L.mem s (stA (L.curW s))) :=
    (runnable_iffA ((J.ep.at_tcb htZ hkx).st)).2 hrunx
  have hw0 : L.mem s (scA (L.curW s)) ≠ 0#u64 := fun h0 => by
    rw [hsc] at hscx
    unfold optScA at hscx
    rw [if_pos h0] at hscx
    cases hscx
  have hcs : L.cscW s = L.mem s (scA (L.curW s)) := by
    rw [hsc] at hscx
    unfold optScA at hscx
    rw [if_neg hw0] at hscx
    have e1 : σ.curSc = scRenA m (L.mem s (scA (L.curW s))) := Option.some.inj hscx
    have e2 : σ.curSc = scRenA m (L.cscW s) := J.j.1.sch.curScW
    have hwC : L.mem s (scA (L.curW s)) ∈ Z.C := J.j.1.rest.scMem _ htZ hw0
    exact scRenA_inj m (J.sr.sch.scOff _ (J.sr.cscC)) (J.sr.sch.scOff _ hwC) (e2.symm.trans e1)
  refine
    { toJStage3A := J
      curInv := CI
      offOK := off
      offReady := offR
      actIdle := ai
      curScNotIdle := cn
      validTime := vt
      sact := sa
      act := act
      running := hr
      curSc := fun _ => hcs
      cur := ⟨(J.sr.relOn htZ J.sr.curOn).2 (by rw [← ct]; exact CI.notRel), hw0⟩ }

end recordA

section stepA
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {τ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **The syscall-entry record across a step that changes one VCPU object** (and the machine's masks): the spec
entry facts are kept (every other heap object, the scheduler fields are kept) and the record follows from
`JSyscallA.ofSpecA`. -/
theorem JSyscallA.ofVcpuObjA
    (JS : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a τ m)
    {s2 : S} {a2 : A} {σ2 : State Unit}
    (J2 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s2 a2 σ2 m)
    {p : ObjRef} {v0 : Vcpu} (hkv : τ.kheap p = some (.archObj (.vcpu v0)))
    (hkh : ∀ q, q ≠ p → σ2.kheap q = τ.kheap q)
    (hct : σ2.curThread = τ.curThread) (hid : σ2.idleThread = τ.idleThread) (hcs : σ2.curSc = τ.curSc)
    (hrl : σ2.releaseQueue = τ.releaseQueue) (htm : σ2.curTime = τ.curTime)
    (hcn : σ2.consumedTime = τ.consumedTime) (hac : σ2.schedulerAction = τ.schedulerAction)
    (hlm : σ2.machineState.lastMachineTime = τ.machineState.lastMachineTime) :
    JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s2 a2 σ2 m := by
  have ne : ∀ q ob, τ.kheap q = some ob → (∀ y, ob ≠ .archObj (.vcpu y)) → q ≠ p := fun q ob h hn e => by
    rw [e, hkv] at h; cases h; exact hn v0 rfl
  have keep : ∀ q ob, τ.kheap q = some ob → (∀ y, ob ≠ .archObj (.vcpu y)) → σ2.kheap q = some ob :=
    fun q ob h hn => by rw [hkh q (ne q ob h hn)]; exact h
  have back : ∀ q ob, σ2.kheap q = some ob → q ≠ p → τ.kheap q = some ob := fun q ob h e => by
    rw [← hkh q e]; exact h
  obtain ⟨⟨t, hkt, hsc0, hnq⟩, ⟨y, n, hky⟩, hact, hnr⟩ := JS.curInv
  have hkt2 : σ2.kheap σ2.curThread = some (.tcb t) := by rw [hct]; exact keep _ _ hkt (fun _ h => by cases h)
  have hky2 : σ2.kheap σ2.curSc = some (.schedContext y n) := by
    rw [hcs]; exact keep _ _ hky (fun _ h => by cases h)
  have CI : CurInvA σ2 := by
    refine ⟨⟨t, hkt2, by rw [hcs]; exact hsc0, hnq⟩, ⟨y, n, hky2⟩, fun hne z k hz => ?_, by rw [hct, hrl]; exact hnr⟩
    rw [hky2] at hz; cases hz
    exact hact (by rw [← hcs]; exact hne) y n hky
  have ctne : τ.curThread ≠ p := ne _ _ hkt (fun _ h => by cases h)
  have cscne : τ.curSc ≠ p := ne _ _ hky (fun _ h => by cases h)
  have off : OffOKA σ2 := JS.offOK.congr hcs htm hcn (hkh _ cscne)
  have offR : OffReadyA σ2 := by
    have h0 := JS.offReady
    unfold OffReadyA at *
    intro z k hz
    rw [hcs] at hz; rw [htm, hcn]
    exact h0 z k (back _ _ hz cscne)
  have ai : ActIdleA σ2 := by
    obtain ⟨-, ti, hti, hsci, hsti, hnri⟩ := JS.actIdle
    have hne : τ.idleThread ≠ p := ne _ _ hti (fun _ h => by cases h)
    refine ⟨(fun u h => by rw [hac, JS.act] at h; cases h), ti, ?_, hsci, hsti, ?_⟩
    · rw [hid]; exact keep _ _ hti (fun _ h => by cases h)
    · rw [hid, hrl]; exact hnri
  have cn : σ2.curSc ≠ idleScPtr → NotIdleScA m σ2.curSc := by rw [hcs]; exact JS.curScNotIdle
  have vt : ValidMachineTimeA σ2 := by
    have h0 := JS.validTime
    unfold ValidMachineTimeA at *
    rw [htm, hlm]; exact h0
  have sa : SActA σ2 := by
    obtain ⟨f1, x, hx, hst⟩ := JS.sact
    refine ⟨fun u h => ?_, ⟨x, ?_, hst⟩⟩
    · rw [hac] at h; rw [hct, hid]; exact f1 u h
    · rw [hct]; exact keep _ _ hx (fun _ h => by cases h)
  have hrun : ∀ x, σ2.kheap σ2.curThread = some (.tcb x) → runnable x.tcbState = true := fun x hx => by
    obtain ⟨x0, hkx, -⟩ := JS.ep.tcb _ JS.sr.curT
    have hr0 : runnable x0.tcbState = true := (runnable_iffA ((JS.ep.at_tcb JS.sr.curT hkx).st)).1 JS.running
    have ctw : τ.curThread = specPtr (L.curW s) := JS.j.1.sch.curThread
    have hk0 : τ.kheap τ.curThread = some (.tcb x0) := by rw [ctw]; exact hkx
    rw [hct] at hx
    have := back _ _ hx ctne
    rw [hk0] at this; cases this; exact hr0
  exact JSyscallA.ofSpecA J2 CI off offR ai cn vt sa (by rw [hac]; exact JS.act) hrun

end stepA

/-! ## The spec side -/

/-- The VCPU with the virtual timer's masked bit set. -/
def vppiMaskUpd (v0 : Vcpu) : Vcpu :=
  { v0 with vcpuVppiMasked := Function.update v0.vcpuVppiMasked .vppiEventIRQ_VTimer true }

theorem lift_okV {α : Type} (x : α) : lift x = ok x := rfl

theorem u64_eq_of_bv_eqV {a b : U64} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

theorem nd_when_TrueV {X : SMonad Unit Unit} : NonDet.when True X = X := by
  unfold NonDet.when; exact if_pos trivial

theorem nd_when_trueV {b : Bool} {X : SMonad Unit Unit} (h : b = true) : NonDet.when b X = X := by
  subst h; rfl

theorem fl4VppiEvent_noop {τ : State Unit} {x : Tcb} (irq : Word)
    (hk : τ.kheap τ.curThread = some (.tcb x))
    (hg : ¬ (x.tcbArch.tcbVcpu ≠ none ∧ τ.curThread ∉ τ.readyQueues x.tcbDomain x.tcbPriority ∧
      schedulable τ.curThread τ = true)) :
    fl4VppiEvent (Z := Unit) irq τ = ({((), τ)}, False) := by
  unfold fl4VppiEvent
  rw [nd_gets_bindSc, nd_bind_oneSc (fl4BoundSchedGuard_eqA hk)]
  have : (decide (x.tcbArch.tcbVcpu ≠ none ∧ τ.curThread ∉ τ.readyQueues x.tcbDomain x.tcbPriority) &&
      schedulable τ.curThread τ) = false := by
    by_cases h1 : x.tcbArch.tcbVcpu ≠ none ∧ τ.curThread ∉ τ.readyQueues x.tcbDomain x.tcbPriority
    · have h2 : schedulable τ.curThread τ = false := by
        by_contra h2
        exact hg ⟨h1.1, h1.2, by simpa using h2⟩
      simp [h2]
    · simp [h1]
  simp only [this]
  unfold NonDet.when
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact nd_pure_applySc _ _

/-- **The spec's entry at the timer line, guard passing**: the masked bit of the bound VCPU, the interrupt mask, the fault. -/
theorem fl4VppiEvent_timer {τ : State Unit} {x : Tcb} {p : ObjRef} {v0 : Vcpu} (irq : Word) (h27 : irq = 27)
    (hk : τ.kheap τ.curThread = some (.tcb x)) (hv : x.tcbArch.tcbVcpu = some p)
    (hg : τ.curThread ∉ τ.readyQueues x.tcbDomain x.tcbPriority ∧ schedulable τ.curThread τ = true)
    (hkv : τ.kheap p = some (.archObj (.vcpu v0))) :
    fl4VppiEvent (Z := Unit) irq τ =
      (doMachineOp (Z := Unit) (maskInterrupt true (ucast irqLen irq)) >>= fun _ =>
        handleFault (Z := Unit) τ.curThread (.archFault (.vppiEvent (ucast irqLen irq))))
        (updKSc τ p (.archObj (.vcpu (vppiMaskUpd v0)))) := by
  unfold fl4VppiEvent
  rw [nd_gets_bindSc, nd_bind_oneSc (fl4BoundSchedGuard_eqA hk)]
  have hb : (decide (x.tcbArch.tcbVcpu ≠ none ∧ τ.curThread ∉ τ.readyQueues x.tcbDomain x.tcbPriority) &&
      schedulable τ.curThread τ) = true := by simp [hv, hg.1, hg.2]
  simp only [hb]
  rw [nd_when_TrueV]
  generalize x.tcbArch.tcbVcpu = vv at hv ⊢
  subst hv
  have hA : (NonDet.when (irq = 27) (do
      let v ← getVcpu (Z := Unit) p
      setVcpu p { v with vcpuVppiMasked := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true })) τ =
      ({((), updKSc τ p (.archObj (.vcpu (vppiMaskUpd v0))))}, False) := by
    unfold NonDet.when
    rw [if_pos h27, nd_bind_oneSc (Fl4ProofsA64.P3.Vcpu.getVcpu_eqA hkv), Fl4ProofsA64.P3.Vcpu.setVcpu_eqA hkv]
    rfl
  exact nd_bind_oneSc hA _

/-- **The spec's entry off the timer line, guard passing**. -/
theorem fl4VppiEvent_other {τ : State Unit} {x : Tcb} {p : ObjRef} (irq : Word) (h27 : ¬ irq = 27)
    (hk : τ.kheap τ.curThread = some (.tcb x)) (hv : x.tcbArch.tcbVcpu = some p)
    (hg : τ.curThread ∉ τ.readyQueues x.tcbDomain x.tcbPriority ∧ schedulable τ.curThread τ = true) :
    fl4VppiEvent (Z := Unit) irq τ =
      (doMachineOp (Z := Unit) (maskInterrupt true (ucast irqLen irq)) >>= fun _ =>
        handleFault (Z := Unit) τ.curThread (.archFault (.vppiEvent (ucast irqLen irq)))) τ := by
  unfold fl4VppiEvent
  rw [nd_gets_bindSc, nd_bind_oneSc (fl4BoundSchedGuard_eqA hk)]
  have hb : (decide (x.tcbArch.tcbVcpu ≠ none ∧ τ.curThread ∉ τ.readyQueues x.tcbDomain x.tcbPriority) &&
      schedulable τ.curThread τ) = true := by simp [hv, hg.1, hg.2]
  simp only [hb]
  rw [nd_when_TrueV]
  generalize x.tcbArch.tcbVcpu = vv at hv ⊢
  subst hv
  have hA : (NonDet.when (irq = 27) (do
      let v ← getVcpu (Z := Unit) p
      setVcpu p { v with vcpuVppiMasked := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true })) τ =
      ({((), τ)}, False) := by
    unfold NonDet.when
    rw [if_neg h27]
    exact nd_pure_applySc _ _
  exact nd_bind_oneSc hA _

/-- The state after the interrupt mask. -/
def vppiMaskedA (τ : State Unit) (irq : U64) : State Unit :=
  { τ with machineState := { τ.machineState with
    irqMasks := Function.update τ.machineState.irqMasks (ucast irqLen irq.bv) true } }

section tailA
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {τ : State Unit} {m : McState}

set_option maxHeartbeats 8000000 in
/-- **The vPPI entry's tail**: the interrupt mask (`mask_irq`, the spec's `maskInterrupt`) and the fault delivery
(`JSyscallA.deliverFaultA`), at a syscall-entry record whose current thread is bound to the VCPU object `p`. -/
theorem vppiTail_refinesA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (hAK : Fl4ProofsA64.P3.Vcpu.VcpuArchKeepsA ar AR')
    (irq : U64) (hirq : irq.val < 2 ^ irqLen)
    (JS : JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a τ m)
    {p : ObjRef} {v0 : Vcpu} (hkv : τ.kheap p = some (.archObj (.vcpu v0)))
    (hcase : ∀ (i3 : U64) (a2 : A), layout.irq.of irq (L.cpu s) = ok i3 → ar.mask_irq a i3 true = ok a2 →
      FaultNullCaseA st s (vppiMaskedA τ irq) ∨ FaultRecvCaseA st E s (vppiMaskedA τ irq) ∨
      FaultDonateCaseA st E s (vppiMaskedA τ irq) ∨ FaultNoDonCaseA st E s (vppiMaskedA τ irq) ∨
      FaultBlockCaseA st E s (vppiMaskedA τ irq) ∨
      FaultDeliverA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m (.VppiEvent irq)
        (.archFault (.vppiEvent (ucast irqLen irq.bv))) s a2 (vppiMaskedA τ irq)) :
    (do let i2 ← st.cur_cpu s
        let i3 ← layout.irq.of irq i2
        let a1 ← ar.mask_irq a i3 true
        faults.handle_fault st ar s a1 (L.curW s) (error.Fault.VppiEvent irq)) ⦃ r =>
      StepPostA (fun s2 a2 τ2 => FaultRelA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s2 a2 τ2 ∧
        Sched.BodyOKA τ2 m)
        (do doMachineOp (maskInterrupt true (ucast irqLen irq.bv))
            handleFault (Z := Unit) τ.curThread (.archFault (.vppiEvent (ucast irqLen irq.bv)))) τ r ⦄ := by
  rw [L.cur_cpu_eq, bind_ok]
  refine WP.spec_bind (reachedResultA (Fl4ProofsA64.P3.Vcpu.layout_irq_of_totalA irq (L.cpu s))) ?_
  intro irq_hw ⟨hirE, _⟩
  refine WP.spec_bind (reachedResultA (hAK.mask_irq a Z.hw irq_hw true JS.j.1.ar)) ?_
  intro a2 ⟨hmE, hAR2⟩
  have J2 := jstage3A_of_maskInterruptA JS.toJStage3A hAR2 true (ucast irqLen irq.bv)
  have JS2 : JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a2 (vppiMaskedA τ irq) m :=
    JSyscallA.ofVcpuObjA JS J2 hkv (fun q _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl
  have D := JS2.deliverFaultA hPl Env (usrFault_vppiA (L.curW s) irq hirq) (fun _ _ => trivial) (hcase irq_hw a2 hirE hmE)
  unfold FaultDeliverA at D
  have hcur : sched.cur_thread st s = ok (L.curW s) := eq_of_spec_fd (sched.cur_thread.spec (L := L) s)
  rw [hcur, bind_ok] at D
  refine WP.spec_mono D ?_
  rintro r ⟨υ, mem, h, Bd⟩
  refine ⟨υ, ?_, h, Bd.1⟩
  rw [nd_gets_bindSc] at mem
  unfold vppiMaskedA at mem
  rw [nd_bind_oneSc (Fl4ProofsA64.P3.Vcpu.maskInterrupt_stateA true (ucast irqLen irq.bv) τ)]
  exact mem

end tailA

/-! ## The handler -/

section handlerV
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {m : McState}

/-- Rust returns at once when the guard fails. -/
theorem vppiRust_noop {s : S} {a : A} {τ : State Unit} {x : Tcb} (irq : U64) (G : BoundGuardA st s τ x)
    (hg : ¬ (x.tcbArch.tcbVcpu ≠ none ∧ τ.curThread ∉ τ.readyQueues x.tcbDomain x.tcbPriority ∧
      schedulable τ.curThread τ = true)) :
    vcpu.handle_vppi_event st ar s a irq = ok (s, a) := by
  unfold vcpu.handle_vppi_event
  rw [G.cur, bind_ok, G.bound, bind_ok]
  by_cases hv0 : L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64) = 0#u64
  · simp [hv0]
  · rw [if_neg hv0, G.sched, bind_ok]
    have hv : x.tcbArch.tcbVcpu ≠ none := fun h => hv0 (G.vcpu.2 h)
    by_cases hs : schedulable τ.curThread τ = true
    · rw [hs]
      simp only [↓reduceIte]
      rw [G.inq, bind_ok]
      have hq : τ.curThread ∈ τ.readyQueues x.tcbDomain x.tcbPriority := by
        by_contra hn
        exact hg ⟨hv, hn, hs⟩
      have hi : L.mem s (inqA (L.curW s)) ≠ 0#u64 := fun h0 => (G.queue hs).1 h0 hq
      simp [hi]
    · have : schedulable τ.curThread τ = false := by simpa using hs
      rw [this]
      simp

set_option maxHeartbeats 16000000 in
/-- **`vcpu.handle_vppi_event` at the record**: as `vgicHandler_refinesA`, with the timer line's `VPPI_MASKED` write
(`vcpu_mask_vppi_stage3A`), the interrupt mask and the delivery (`vppiTail_refinesA`). [P] `hirq`; [J] the handler
cap's scope at the post-write state (`hcaseT` at the timer line, `hcaseN` off it). -/
theorem vppiHandler_refinesA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (hAK : Fl4ProofsA64.P3.Vcpu.VcpuArchKeepsA ar AR')
    (irq : U64) (hirq : irq.val < 2 ^ irqLen)
    {s : S} {a : A} {τ : State Unit}
    (JQ : JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes hPl.ipa m s a τ)
    (B : Sched.BodyOKA τ m) (hb : InqBitsA st s (L.curW s))
    (hJ : GuardFailA τ ∨ JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
      (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a τ m)
    (hcaseT : irq = layout.irq.TIMER_ID → ∀ v0 : Vcpu,
      τ.kheap (specPtr (L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64))) = some (.archObj (.vcpu v0)) →
      let vc := L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64)
      let s1 := L.wr s (core.num.U64.wrapping_add vc 16#u64) (L.mem s (core.num.U64.wrapping_add vc 16#u64) ||| 1#u64)
      let σ1 := vppiMaskedA (updKSc τ (specPtr vc) (.archObj (.vcpu (vppiMaskUpd v0)))) irq
      ∀ (i3 : U64) (a2 : A), layout.irq.of irq (L.cpu s1) = ok i3 → ar.mask_irq a i3 true = ok a2 →
      FaultNullCaseA st s1 σ1 ∨ FaultRecvCaseA st E s1 σ1 ∨ FaultDonateCaseA st E s1 σ1 ∨ FaultNoDonCaseA st E s1 σ1 ∨
        FaultBlockCaseA st E s1 σ1 ∨ FaultDeliverA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m
          (.VppiEvent irq) (.archFault (.vppiEvent (ucast irqLen irq.bv))) s1 a2 σ1)
    (hcaseN : irq ≠ layout.irq.TIMER_ID → ∀ (i3 : U64) (a2 : A), layout.irq.of irq (L.cpu s) = ok i3 →
      ar.mask_irq a i3 true = ok a2 →
      FaultNullCaseA st s (vppiMaskedA τ irq) ∨ FaultRecvCaseA st E s (vppiMaskedA τ irq) ∨
        FaultDonateCaseA st E s (vppiMaskedA τ irq) ∨ FaultNoDonCaseA st E s (vppiMaskedA τ irq) ∨
        FaultBlockCaseA st E s (vppiMaskedA τ irq) ∨
        FaultDeliverA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m (.VppiEvent irq)
          (.archFault (.vppiEvent (ucast irqLen irq.bv))) s a2 (vppiMaskedA τ irq)) :
    vcpu.handle_vppi_event st ar s a irq ⦃ r =>
      StepPostA (fun s2 a2 τ2 => FaultRelA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s2 a2 τ2 ∧
        Sched.BodyOKA τ2 m) (fl4VppiEvent (Z := Unit) irq.bv) τ r ⦄ := by
  obtain ⟨Q, Rl, co, cs, J⟩ := JQ
  obtain ⟨x, G⟩ := J.boundGuardA hb
  by_cases hp : (x.tcbArch.tcbVcpu ≠ none ∧ τ.curThread ∉ τ.readyQueues x.tcbDomain x.tcbPriority ∧
      schedulable τ.curThread τ = true)
  · rcases hJ with hF | JS
    · exact absurd ⟨hp.2.2, hp.2.1⟩ (hF x G.tcb)
    have hv : L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64) ≠ 0#u64 := fun h0 => hp.1 (G.vcpu.1 h0)
    have hiq : L.mem s (inqA (L.curW s)) = 0#u64 := (G.queue hp.2.2).2 hp.2.1
    have hvcX := G.vcSome hv
    have hvcV : L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64) ∈ Z.V :=
      (JS.vcRun.tcb _ JS.sr.curT).resolve_left hv
    obtain ⟨v0, hkv, -, -⟩ := JS.j.2.1.obj _ hvcV
    unfold vcpu.handle_vppi_event
    rw [G.cur, bind_ok, G.bound, bind_ok, if_neg hv, G.sched, bind_ok, hp.2.2]
    simp only [↓reduceIte]
    rw [G.inq, bind_ok, hiq]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hVM : vcpu.VPPI_MASKED = 16#u64 := by unfold vcpu.VPPI_MASKED; rfl
    by_cases htm : irq = layout.irq.TIMER_ID
    · have h27 : irq.bv = 27 := by rw [htm]; unfold layout.irq.TIMER_ID; rfl
      rw [if_pos htm]
      simp only [hVM, lift_okV, bind_ok, L.read_eq, L.write_eq]
      obtain ⟨J1, hNoSw1⟩ := vcpu_mask_vppi_stage3A JS.toJStage3A JS.noSwitch hvcV hkv
      have JS1 := JSyscallA.ofVcpuObjA JS J1 hkv (p := specPtr (L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64)))
        (fun q hq => Fl4ProofsA64.P3.Vcpu.updKSc_other _ hq) rfl rfl rfl rfl rfl rfl rfl rfl
      have hcw : L.curW (L.wr s (core.num.U64.wrapping_add (L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64)) 16#u64)
          (L.mem s (core.num.U64.wrapping_add (L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64)) 16#u64) ||| 1#u64)) =
          L.curW s := specPtr_inj (JS1.j.1.sch.curThread.symm.trans JS.j.1.sch.curThread)
      have T := vppiTail_refinesA hPl Env hAK irq hirq JS1 (p := specPtr (L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64)))
        (v0 := vppiMaskUpd v0)
        (updKSc_same _ _ _) (fun i3 a2 h1 h2 => hcaseT htm v0 hkv i3 a2 h1 h2)
      rw [hcw] at T
      refine WP.spec_mono T ?_
      rintro r ⟨υ, mem, h⟩
      refine ⟨υ, ?_, h⟩
      rw [fl4VppiEvent_timer irq.bv h27 G.tcb hvcX ⟨hp.2.1, hp.2.2⟩ hkv]
      exact mem
    · have h27 : ¬ irq.bv = 27 := fun e => htm (u64_eq_of_bv_eqV (by rw [e]; unfold layout.irq.TIMER_ID; rfl))
      rw [if_neg htm, bind_ok]
      have T := vppiTail_refinesA hPl Env hAK irq hirq JS hkv (hcaseN htm)
      refine WP.spec_mono T ?_
      rintro r ⟨υ, mem, h⟩
      refine ⟨υ, ?_, h⟩
      rw [fl4VppiEvent_other irq.bv h27 G.tcb hvcX ⟨hp.2.1, hp.2.2⟩]
      exact mem
  · rw [vppiRust_noop irq G hp, WP.spec_ok]
    exact ⟨τ, by rw [fl4VppiEvent_noop irq.bv G.tcb hp]; exact Set.mem_singleton _,
      ⟨stack, Q, Rl, co, cs, J⟩, B⟩

end handlerV

/-! ## The entry and the top -/

section entryV
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState} {Clock : A → MachineState → Prop}
  {Final : S → A → State Unit → Prop} {tm : A → Nat → DeadlineViewA}

/-- [S]/[J] **The vPPI entry's scope at the post-prefix state**, guarded by the run that reaches it (as `VgicScopeA`):
[J] `InqBitsA` (inq word < 4, backlog); [J] the handler cap's scope for the delivery at the post-write state, at the timer line
(`irq = TIMER_ID`: the bound VCPU's masked bit is set) and off it. The arch state `a2` of the delivery is the one FL4's
`mask_irq` returns (`layout.irq.of` then `ar.mask_irq a' i3 true = ok a2`), not a free `∀ a2`. -/
def VppiScopeA (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A)
    (AR' : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (nA : U64)
    (m : McState) (s : S) (a : A) (σ : State Unit) (irq : U64) : Prop :=
  ∀ (b : Bool) (s' : S) (a' : A) (τ : State Unit),
    (do let (s0, a0) ← sched.update_timestamp st ar s a; sched.check_budget st ar s0 a0) = ok (b, s', a') →
    ((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ = ({(b, τ)}, False) →
    InqBitsA st s' (L.curW s') ∧
    (irq = layout.irq.TIMER_ID → ∀ v0 : Vcpu,
      τ.kheap (specPtr (L.mem s' (core.num.U64.wrapping_add (L.curW s') 3664#u64))) = some (.archObj (.vcpu v0)) →
      let vc := L.mem s' (core.num.U64.wrapping_add (L.curW s') 3664#u64)
      let s1 := L.wr s' (core.num.U64.wrapping_add vc 16#u64) (L.mem s' (core.num.U64.wrapping_add vc 16#u64) ||| 1#u64)
      let σ1 := vppiMaskedA (updKSc τ (specPtr vc) (.archObj (.vcpu (vppiMaskUpd v0)))) irq
      ∀ (i3 : U64) (a2 : A), layout.irq.of irq (L.cpu s1) = ok i3 → ar.mask_irq a' i3 true = ok a2 →
      FaultNullCaseA st s1 σ1 ∨ FaultRecvCaseA st E s1 σ1 ∨ FaultDonateCaseA st E s1 σ1 ∨ FaultNoDonCaseA st E s1 σ1 ∨
        FaultBlockCaseA st E s1 σ1 ∨ FaultDeliverA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m
          (.VppiEvent irq) (.archFault (.vppiEvent (ucast irqLen irq.bv))) s1 a2 σ1) ∧
    (irq ≠ layout.irq.TIMER_ID → ∀ (i3 : U64) (a2 : A), layout.irq.of irq (L.cpu s') = ok i3 →
      ar.mask_irq a' i3 true = ok a2 →
      FaultNullCaseA st s' (vppiMaskedA τ irq) ∨ FaultRecvCaseA st E s' (vppiMaskedA τ irq) ∨
        FaultDonateCaseA st E s' (vppiMaskedA τ irq) ∨ FaultNoDonCaseA st E s' (vppiMaskedA τ irq) ∨
        FaultBlockCaseA st E s' (vppiMaskedA τ irq) ∨
        FaultDeliverA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m (.VppiEvent irq)
          (.archFault (.vppiEvent (ucast irqLen irq.bv))) s' a2 (vppiMaskedA τ irq))

set_option maxHeartbeats 8000000 in
/-- **The vPPI entry at the record, `handle_fault` wired**: the budget prefix, the handler, `finish`. -/
theorem vppi_recFA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (hAK : Fl4ProofsA64.P3.Vcpu.VcpuArchKeepsA ar AR')
    (irq : U64) (hirq : irq.val < 2 ^ irqLen) (limit : Nat) (view : State Unit → Fl4TimerView)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hChargeG : ChargeGuardPremA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hscope : VppiScopeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ irq)
    (finish : ∀ s' a' τ, kGuestBodyA st ar s a (.vppi irq) = ok (s', a') →
      ((), τ) ∈ (fl4VppiEntryBody (Z := Unit) irq.bv σ).1 →
      FaultRelA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s' a' τ → Sched.BodyOKA τ m →
      syscall.finish st ar s' a' ⦃ r => StepPostA Final (fl4Finish limit view) τ r ⦄) :
    syscall.handle_vppi_event_entry st ar s a irq ⦃ r =>
      StepPostA Final (fl4VppiEntryBody irq.bv >>= fun _ => fl4Finish limit view) σ r ⦄ := by
  have pre := I.J.vgicPrefixA I.hvp I.P I.hClock I.hnd I.C I.hNow I.hAr I.hmb hChargeG
  have e : syscall.handle_vppi_event_entry st ar s a irq =
      (do let (_, s', a') ← (do let (s0, a0) ← sched.update_timestamp st ar s a; sched.check_budget st ar s0 a0)
          let (s3, a3) ← vcpu.handle_vppi_event st ar s' a' irq
          syscall.finish st ar s3 a3) := by
    unfold syscall.handle_vppi_event_entry
    simp only [Std.bind_assoc, uncurry_apply_pair]
    first
      | rfl
      | (congr 1; funext x; obtain ⟨_, _⟩ := x; simp only [uncurry_apply_pair, Std.bind_assoc]
         first | rfl | (congr 1; funext y; obtain ⟨_, _, _⟩ := y; rfl))
  have e2 : kGuestBodyA st ar s a (.vppi irq) =
      (do let (_, s', a') ← (do let (s0, a0) ← sched.update_timestamp st ar s a; sched.check_budget st ar s0 a0)
          vcpu.handle_vppi_event st ar s' a' irq) := by
    simp only [kGuestBodyA, Std.bind_assoc, uncurry_apply_pair]
    first
      | rfl
      | (congr 1; funext x; obtain ⟨_, _⟩ := x; simp only [uncurry_apply_pair, Std.bind_assoc]
         first | rfl | (congr 1; funext y; obtain ⟨_, _, _⟩ := y; rfl))
  rw [e]
  refine WP.spec_bind (reachedResultA pre) ?_
  rintro ⟨b, s', a'⟩ ⟨preEq, τ, bspec, JQ, B0, hbr⟩
  simp only [uncurry_apply_pair]
  obtain ⟨hb, hcaseT, hcaseN⟩ := hscope b s' a' τ preEq bspec
  refine WP.spec_bind (reachedResultA (vppiHandler_refinesA hPl Env hAK irq hirq JQ B0 hb ?_ hcaseT hcaseN)) ?_
  · rcases hbr with ⟨-, JS⟩ | ⟨-, G⟩
    · exact Or.inr JS
    · exact Or.inl G
  rintro ⟨s3, a3⟩ ⟨hdl, τ3, mem3, R3, B3⟩
  simp only [uncurry_apply_pair]
  have hr : kGuestBodyA st ar s a (.vppi irq) = ok (s3, a3) := by
    rw [e2, preEq]
    simp only [bind_ok, uncurry_apply_pair]
    exact hdl
  have mem0 : ((), τ3) ∈ (fl4VppiEntryBody (Z := Unit) irq.bv σ).1 := by
    unfold fl4VppiEntryBody fl4AcceptedIrqBody
    rw [← nd_bind_assocSc, nd_bind_oneSc bspec]
    exact mem3
  refine WP.spec_mono (finish s3 a3 τ3 hr mem0 R3 B3) ?_
  rintro r ⟨υ, tail, out⟩
  exact ⟨υ, mem_bindA.2 ⟨((), τ3), mem0, tail⟩, out⟩

/-- **`vppi_recFA` with `finish` discharged**. -/
theorem vppi_recFinA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (hAK : Fl4ProofsA64.P3.Vcpu.VcpuArchKeepsA ar AR')
    (irq : U64) (hirq : irq.val < 2 ^ irqLen) (view : State Unit → Fl4TimerView)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hChargeG : ChargeGuardPremA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hscope : VppiScopeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ irq)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    (hFin : ∀ s' a' τ, kGuestBodyA st ar s a (.vppi irq) = ok (s', a') →
      ((), τ) ∈ (fl4VppiEntryBody (Z := Unit) irq.bv σ).1 → SwA τ →
      FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ) :
    syscall.handle_vppi_event_entry st ar s a irq ⦃ r =>
      StepPostA (KExitA st ar AR' hPl.ipa m) (fl4VppiEntryBody irq.bv >>= fun _ => fl4Finish kLimitA view) σ r ⦄ :=
  vppi_recFA hPl Env hAK irq hirq kLimitA view I hChargeG hscope fun s' a' τ hr mem R B =>
    FaultRelA.finishA Env.hA hPl arch Env.hCs P R B (hFin s' a' τ hr mem B.sw)

/-- **The `vppi` guest entry at the unified top**: FL4's exported `handle_vppi_event_entry` refines the spec entry
`fl4VppiEntryBody irq` followed by `finish`, under the [P] `irq.val < 2^irqLen` and the `VppiScopeA`. No `hNat`. -/
theorem kernelEntry_vppiA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (hAK : Fl4ProofsA64.P3.Vcpu.VcpuArchKeepsA ar AR')
    (irq : U64) (hirq : irq.val < 2 ^ irqLen) (view : State Unit → Fl4TimerView)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hChargeG : ChargeGuardPremA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hscope : VppiScopeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ irq)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    (hFin : ∀ s' a' τ, kGuestBodyA st ar s a (.vppi irq) = ok (s', a') →
      ((), τ) ∈ (fl4VppiEntryBody (Z := Unit) irq.bv σ).1 → SwA τ →
      FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ) :
    kCodeA st ar s a (.guest (.vppi irq) (fl4VppiEntryBody irq.bv)) ⦃ out =>
      StepPostA (KExitA st ar AR' hPl.ipa m)
        (kOpA (.guest (.vppi irq) (fl4VppiEntryBody irq.bv)) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  vppi_recFinA hPl Env hAK irq hirq view I hChargeG hscope arch P hFin

/-- **The premises of `kernelEntry_vppiA`** as one structure (the `*EntryHyps` pattern): the non-vacuity witness's
binder list. -/
structure VppiBoundEntryHyps (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A)
    (AR AR' : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (m : McState)
    (Clock : A → MachineState → Prop) (s : S) (a : A) (σ : State Unit) (tm : A → Nat → DeadlineViewA)
    (view : State Unit → Fl4TimerView) (irq : U64) : Type where
  hPl : ArchPlat ar
  Env : FaultEnvA st ar Z
  hAK : Fl4ProofsA64.P3.Vcpu.VcpuArchKeepsA ar AR'
  hirq : irq.val < 2 ^ irqLen
  I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
  hChargeG : ChargeGuardPremA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
  hscope : VppiScopeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ irq
  arch : ArchSwFA st ar
  P : FinPlatA ar AR'
  hFin : ∀ s' a' τ, kGuestBodyA st ar s a (.vppi irq) = ok (s', a') →
    ((), τ) ∈ (fl4VppiEntryBody (Z := Unit) irq.bv σ).1 → SwA τ →
    FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ

/-- The premises give `kernelEntry_vppiA`'s conclusion. -/
theorem VppiBoundEntryHyps.concl {irq : U64} {view : State Unit → Fl4TimerView}
    (h : VppiBoundEntryHyps st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ m Clock s a σ tm view irq) :
    kCodeA st ar s a (.guest (.vppi irq) (fl4VppiEntryBody irq.bv)) ⦃ out =>
      StepPostA (KExitA st ar AR' h.hPl.ipa m)
        (kOpA (.guest (.vppi irq) (fl4VppiEntryBody irq.bv)) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  kernelEntry_vppiA h.hPl h.Env h.hAK irq h.hirq view h.I h.hChargeG h.hscope h.arch h.P h.hFin

end entryV

end

end Fl4ProofsA64.P3
