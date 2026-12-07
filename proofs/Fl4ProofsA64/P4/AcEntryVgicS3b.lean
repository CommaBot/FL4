/-
P4 (DESIGN.md §9), E3, AArch64: **Rust-level integrity of the virtualisation IRQ entries** `.guest (.vgic eisr)`
(`kernelEntry_vgic_integrityA`) and `.guest (.vppi irq)` (`kernelEntry_vppi_integrityA`).

* `acceptedPrefix`: the timestamp and budget steps keep `Integrity`, `PasRefined` and the current thread;
* `vgicMaint_integrity` / `vppiEvent_integrity`: the handlers, a fault of the current thread; the vPPI one first masks the
  line of its bound VCPU (the subject's, `PasRefined.tcb_vcpu_owned`) and the interrupt;
* `finish_of_fault`: `fl4Finish_sig` at P3's record. `FinVm` ([S]: no thread runs a guest after the body) is the one
  guarded hypothesis `hV`, as in the other entry tops.
Premises: those of P3's `kernelEntry_vgicA` / `kernelEntry_vppiA`, the policy flags, [P] `hMax`, `PasRefined` and the current
thread the subject's at entry, [S] `hV`. No [W], no hook. New module.
-/
import Fl4ProofsA64.P4.AcVmSched
import Fl4ProofsA64.P4.AcEntryRunExitS3b
import Fl4ProofsA64.P4.AcEntryFrontS3b
import Fl4ProofsA64.P4.AcEntryTopS3b
import Fl4ProofsA64.P4.AcVcpuLink
import Fl4ProofsA64.P3.Stage3KEntryVgicA
import Fl4ProofsA64.P3.Stage3KEntryVppiA

set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4ProofsA64.P3 Fl4Spec Fl4SpecA64 Classical Fl4AcBase

noncomputable section

variable {Lb : Type} {aag : PASA Lb}

/-- The timestamp and budget steps of an accepted-IRQ body. -/
theorem acceptedPrefix (hm : aag.mayEditReadyQueues) {σ τb : State Unit} {b : Bool} (hp : PasRefined aag σ)
    (hown : aag.objAbs σ.curThread = aag.subject) (I : IpcInvA σ) (hv : VfhSpecA σ)
    (bspec : ((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ = ({(b, τb)}, False)) :
    Integrity aag σ τb ∧ PasRefined aag τb ∧ τb.curThread = σ.curThread := by
  have mem : (b, τb) ∈ (((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ).1 := by rw [bspec]; rfl
  obtain ⟨⟨u, σ1⟩, h1, h2⟩ := bind_mem mem
  have U := fl4UpdateTimestamp_keep (aag := aag) (fun s => PasRefined aag s ∧ s.kheap = σ.kheap)
    (fun s s' h k c i t => ⟨PasRefined.of_same h.1 k c i (by rw [t]), k.trans h.2⟩) σ ⟨hp, rfl⟩ (u, σ1) h1
  have ct1 : σ1.curThread = σ.curThread := ctUpdateTimestamp.ct σ (u, σ1) h1
  obtain ⟨tc, _, htc, -, -⟩ := I.cur.cur
  have B : BudP aag σ := BudP.ofInv hp hown ⟨tc, htc⟩ I hv
  have B1 : BudP aag σ1 := by
    refine ⟨U.2.1, by rw [ct1]; exact hown, ⟨tc, by rw [U.2.2, ct1]; exact htc⟩, fun x hx => ?_⟩
    rw [U.2.2, ct1] at hx
    obtain ⟨a, w⟩ := B.2.2.2 x hx
    exact ⟨a, fun ref badge rights hh dest q hep => by
      rw [U.2.2] at hep ⊢
      exact w ref badge rights hh dest q hep⟩
  have C := fl4CheckBudget_iv hm σ1 B1 (b, τb) h2
  exact ⟨Integrity.trans U.1 C.1, C.2, (ctCheckBudget.ct σ1 (b, τb) h2).trans ct1⟩

/-- The bound-VCPU guard reads only, and says what it tested. -/
theorem boundGuard_mem {σ : State Unit} {ct : ObjRef} {y : (Option ObjRef × Bool) × State Unit}
    (h : y ∈ ((fl4BoundSchedGuard ct : SMonad Unit (Option ObjRef × Bool)) σ).1) :
    y.2 = σ ∧ ∃ x, σ.kheap ct = some (.tcb x) ∧ y.1.1 = x.tcbArch.tcbVcpu ∧
      (y.1.2 = true → ct ∉ σ.readyQueues x.tcbDomain x.tcbPriority ∧ schedulable ct σ = true) := by
  have : ∃ x, σ.kheap ct = some (.tcb x) := by
    have h' := h
    unfold fl4BoundSchedGuard archThreadGet at h'
    obtain ⟨z, hz, -⟩ := bind_mem h'
    obtain ⟨⟨x, s1⟩, hx, -⟩ := bind_mem hz
    exact ⟨x, getTcb_some (getsThe_mem' hx).1⟩
  obtain ⟨x, hk⟩ := this
  rw [fl4BoundSchedGuard_eqA hk] at h
  have e : y = ((x.tcbArch.tcbVcpu, decide (x.tcbArch.tcbVcpu ≠ none ∧ ct ∉ σ.readyQueues x.tcbDomain x.tcbPriority) &&
      schedulable ct σ), σ) := h
  subst e
  refine ⟨rfl, x, hk, rfl, fun g => ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at g
  exact ⟨g.1.2, g.2⟩

/-- What the handlers need where the guard passes. -/
def GuardFacts (σ : State Unit) : Prop :=
  ∀ x, σ.kheap σ.curThread = some (.tcb x) → schedulable σ.curThread σ = true →
    σ.curThread ∉ σ.readyQueues x.tcbDomain x.tcbPriority → IpcInvA σ ∧ VfhSpecA σ

theorem vgicMaint_integrity (hm : aag.mayEditReadyQueues) {σ : State Unit} (hp : PasRefined aag σ)
    (hown : aag.objAbs σ.curThread = aag.subject) (G : GuardFacts σ) (eisr : Fl4SpecA64.Word) {x : Unit × State Unit}
    (h : x ∈ ((fl4VgicMaint eisr : SMonad Unit Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold fl4VgicMaint at h
  obtain ⟨⟨ct, s0⟩, h0, h1⟩ := bind_mem h
  obtain ⟨rfl, rfl⟩ : ct = σ.curThread ∧ s0 = σ := Prod.mk.inj (show (ct, s0) = (σ.curThread, σ) from h0)
  obtain ⟨⟨g, s1⟩, h2, h3⟩ := bind_mem h1
  obtain ⟨es, t, hk, -, hg⟩ := boundGuard_mem h2
  simp only at es hg
  rw [es] at h3
  unfold NonDet.when at h3
  split at h3
  · rename_i c
    obtain ⟨nq, sch⟩ := hg c
    obtain ⟨I, hv⟩ := G t hk sch nq
    exact handleFault_cur hm hp I hv hown h3
  · have e : x = ((), s0) := h3
    rw [e]; exact ⟨Integrity.refl _ _, hp⟩

/-- `FaultHyp` and `VfhSpecA` read no VCPU object. -/
theorem fault_vcpuOnly {σ σ' : State Unit} {t : ObjRef} {tc : Tcb}
    (o : ∀ q ko, (∀ v, ko ≠ KernelObject.archObj (.vcpu v)) → (σ'.kheap q = some ko ↔ σ.kheap q = some ko))
    (H : FaultHyp t tc σ) (hv : VfhSpecA σ) : FaultHyp t tc σ' ∧ VfhSpecA σ' := by
  have f : ∀ {q ko}, (∀ v, ko ≠ KernelObject.archObj (.vcpu v)) → σ.kheap q = some ko → σ'.kheap q = some ko :=
    fun n h => (o _ _ n).2 h
  refine ⟨⟨f (fun _ e => by cases e) H.thr, H.notRecv, H.bound, fun sc a => ?_, fun ref badge rights hc dest q hep => ?_⟩,
    fun u x hk => hv u x ((o u _ (fun _ e => by cases e)).1 hk)⟩
  · obtain ⟨⟨y, hy, hs⟩, s, n, hsc, hst, hr⟩ := H.don sc a
    refine ⟨⟨y, f (fun _ e => by cases e) hy, hs⟩, s, n, f (fun _ e => by cases e) hsc, hst, fun r0 rs e => ?_⟩
    obtain ⟨ro, h1, h2⟩ := hr r0 rs e
    exact ⟨ro, f (fun _ e => by cases e) h1, h2⟩
  · have hc0 : capsOfState σ (getTcbFaultHandlerPtr t) = some (.endpointCap ref badge rights) := by
      have e : σ'.kheap t = σ.kheap t := by rw [H.thr, f (fun _ e => by cases e) H.thr]
      unfold capsOfState at hc ⊢
      unfold getTcbFaultHandlerPtr at hc ⊢
      simpa only [e] using hc
    obtain ⟨reply, td, pl, hd, rest⟩ := H.waiting ref badge rights hc0 dest q ((o _ _ (fun _ e => by cases e)).1 hep)
    exact ⟨reply, td, pl, f (fun _ e => by cases e) hd, rest⟩

theorem vppiEvent_integrity (hm : aag.mayEditReadyQueues) {σ : State Unit} (hp : PasRefined aag σ)
    (hown : aag.objAbs σ.curThread = aag.subject) (G : GuardFacts σ) (irq : Fl4SpecA64.Word) {x : Unit × State Unit}
    (h : x ∈ ((fl4VppiEvent irq : SMonad Unit Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold fl4VppiEvent at h
  obtain ⟨⟨ct, s0⟩, h0, h1⟩ := bind_mem h
  obtain ⟨rfl, rfl⟩ : ct = σ.curThread ∧ s0 = σ := Prod.mk.inj (show (ct, s0) = (σ.curThread, σ) from h0)
  obtain ⟨⟨g, s1⟩, h2, h3⟩ := bind_mem h1
  obtain ⟨es, t, hk, hvc, hg⟩ := boundGuard_mem h2
  simp only at es hg hvc
  rw [es] at h3
  unfold NonDet.when at h3
  split at h3
  swap
  · have e : x = ((), s0) := h3
    rw [e]; exact ⟨Integrity.refl _ _, hp⟩
  rename_i c
  obtain ⟨nq, sch⟩ := hg c
  obtain ⟨I, hv⟩ := G t hk sch nq
  have H := I.faultHyp hk
  -- the interrupt mask and the fault, from any state that kept what the fault reads
  have tail : ∀ s2 : State Unit, Integrity aag s0 s2 → PasRefined aag s2 → FaultHyp s0.curThread t s2 → VfhSpecA s2 →
      ∀ x ∈ ((doMachineOp (maskInterrupt true (ucast irqLen irq)) >>= fun _ =>
        handleFault s0.curThread (.archFault (.vppiEvent (ucast irqLen irq))) : SMonad Unit Unit) s2).1,
      Integrity aag s0 x.2 ∧ PasRefined aag x.2 := by
    intro s2 i2 p2 H2 hv2 x hx
    obtain ⟨⟨u2, s4⟩, h6, h7⟩ := bind_mem hx
    have K := PIV.doMachineOp (aag := aag) (maskInterrupt_mkp true (ucast irqLen irq)) s2 p2 (u2, s4) h6
    have hh : s4.kheap = s2.kheap := (KH.doMachineOp _ s2 (u2, s4) h6).1
    have F := handleFault_all hm K.2 (fun q y e => hv2 q y (by rw [← hh]; exact e)) hown (H2.congr hh) h7
    exact ⟨Integrity.trans i2 (Integrity.trans K.1 F.1), F.2⟩
  have same : ∀ y ∈ ((NonDet.pure () >>= fun _ => (doMachineOp (maskInterrupt true (ucast irqLen irq)) >>= fun _ =>
      handleFault s0.curThread (.archFault (.vppiEvent (ucast irqLen irq))) : SMonad Unit Unit)) s0).1,
      Integrity aag s0 y.2 ∧ PasRefined aag y.2 := fun y hy => by
    obtain ⟨⟨u, s9⟩, h8, h9⟩ := bind_mem hy
    have e : s9 = s0 := (Prod.mk.inj (show (u, s9) = ((), s0) from h8)).2
    rw [e] at h9
    exact tail s0 (Integrity.refl _ _) hp H hv y h9
  dsimp only at h3
  cases hg1 : g.1 with
  | none =>
    rw [hg1] at h3
    dsimp only at h3
    exact tail s0 (Integrity.refl _ _) hp H hv x h3
  | some vc =>
    rw [hg1] at h3
    dsimp only at h3
    split at h3
    swap
    · exact same x h3
    have own : aag.objAbs vc = aag.subject := hp.tcb_vcpu_owned hown hk (hvc.symm.trans hg1)
    obtain ⟨⟨u, s2⟩, hu, hr⟩ := bind_mem h3
    have P := OK.vppiMask own true s0 hp (u, s2) hu
    obtain ⟨⟨v, s3⟩, hy, hw⟩ := bind_mem hu
    obtain ⟨hkv, es3⟩ := getVcpu_mem hy
    dsimp only at hkv es3 hw
    rw [es3] at hw
    unfold setVcpu at hw
    obtain ⟨old, hold, e⟩ := setObject_memC hw
    have es2 : s2 = updHeap s0 vc (.archObj (.vcpu { v with vcpuVppiMasked :=
        (Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true) })) := (Prod.mk.inj e).2
    have o : ∀ q ko, (∀ v, ko ≠ KernelObject.archObj (.vcpu v)) → (s2.kheap q = some ko ↔ s0.kheap q = some ko) := by
      intro q ko n
      rw [es2]
      by_cases hq : q = vc
      · subst hq
        rw [upd_eq, hkv]
        exact ⟨fun h => absurd (Option.some.inj h).symm (n _), fun h => absurd (Option.some.inj h).symm (n _)⟩
      · rw [upd_ne hq]
    have R := fault_vcpuOnly o H hv
    exact tail s2 P.1 P.2 R.1 R.2 x hr

section
variable {S : Type} {st : machine.Store S} [LS : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : McState} {Clock : A → MachineState → Prop}
  {tm : A → Nat → DeadlineViewA} {view : Fl4SpecA64.State Unit → Fl4TimerView}

/-- The finish half at P3's record of a fault entry. -/
theorem finish_of_fault {nA : U64} {s' : S} {a' : A} {τp τ : State Unit} (hMax : kernelConfig.maxIRQ = 5375)
    (R : FaultRelA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m s' a' τp) (hp : PasRefined aag τp)
    {limit : Nat} (hl : τp.archState.armGicvcpuNumlistregs ≤ 64) (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (h : ((), τ) ∈ (fl4Finish limit view τp).1) : Integrity aag τp τ ∧ PasRefined aag τ := by
  obtain ⟨_, _, _, _, _, J⟩ := R
  have hI : SigInv aag (sigSet τp) τp :=
    { pas := hp, qb := sigSet_queueBlocked hMax J, bs := sigSet_boundShape hMax J, bnd := sigSet_bound τp }
  exact fl4Finish_sig hm hact hfire limit view τp ⟨hI, postSchedVm_of_rec hm hact hfire limit view J hl hI⟩ ((), τ) h

/-- The body half of an accepted-IRQ entry: the prefix, then a handler that keeps integrity where its guard passes. -/
theorem accepted_bodyIntegrity (hm : aag.mayEditReadyQueues) {nA : U64}
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ)
    (hChargeG : ChargeGuardPremA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ)
    (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject) {service : SMonad Unit Unit}
    (hs : ∀ τ : State Unit, PasRefined aag τ → aag.objAbs τ.curThread = aag.subject → GuardFacts τ →
      ∀ x ∈ (service τ).1, Integrity aag τ x.2 ∧ PasRefined aag x.2) {τp : State Unit}
    (h : ((), τp) ∈ ((fl4AcceptedIrqBody service : SMonad Unit Unit) σ).1) : Integrity aag σ τp ∧ PasRefined aag τp := by
  obtain ⟨⟨b, s', a'⟩, -, τb, bspec, -, -, hbr⟩ := spec_existsA
    (I.J.vgicPrefixA I.hvp I.P I.hClock I.hnd I.C I.hNow I.hAr I.hmb hChargeG)
  have P := acceptedPrefix hm hp hown (IpcInvA.ofGuest I.J.toJStage3A I.J.curInv) (vfhSpec_of_entry I.J.toJStage3A) bspec
  have mem : ((), τp) ∈ (service τb).1 := by
    unfold fl4AcceptedIrqBody at h
    rw [← nd_bind_assocSc, nd_bind_oneSc bspec] at h
    exact h
  have G : GuardFacts τb := fun x hx sch nq => by
    rcases hbr with ⟨-, JS⟩ | ⟨-, Gf⟩
    · exact ⟨IpcInvA.ofGuest JS.toJStage3A JS.curInv, vfhSpec_of_entry JS.toJStage3A⟩
    · exact absurd ⟨sch, nq⟩ (Gf x hx)
  have R := hs τb P.2.1 (by rw [P.2.2]; exact hown) G ((), τp) mem
  exact ⟨Integrity.trans P.1 R.1, R.2⟩

/-- **Rust-level integrity of the VGIC maintenance entry.** -/
theorem kernelEntry_vgic_integrityA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (eisr : U64) (heisr : eisr ≠ 0#u64)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hChargeG : ChargeGuardPremA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hscope : VgicScopeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ eisr)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    (hFin : ∀ s' a' τ, kGuestBodyA st ar s a (.vgic eisr) = ok (s', a') →
      ((), τ) ∈ (fl4VgicEntryBody (Z := Unit) eisr.bv σ).1 → Sched.BodyOKA τ m →
      FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ)
    (aag : PASA Lb) (hmq : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hMax : kernelConfig.maxIRQ = 5375) (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (hV : ∀ s' a' τp, kGuestBodyA st ar s a (.vgic eisr) = ok (s', a') →
      ((), τp) ∈ (fl4VgicEntryBody (Z := Unit) eisr.bv σ).1 → τp.archState.armGicvcpuNumlistregs ≤ 64) :
    kCodeA st ar s a (.guest (.vgic eisr) (fl4VgicEntryBody eisr.bv)) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA st ar AR' hPl.ipa m s' a' τ ∧ Integrity aag σ τ ∧ PasRefined aag τ)
        (kOpA (.guest (.vgic eisr) (fl4VgicEntryBody eisr.bv)) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ := by
  refine vgic_recFA hPl Env eisr heisr kLimitA view I hChargeG hscope fun s' a' τp hr mem R B => ?_
  have Bd := accepted_bodyIntegrity (aag := aag) hmq I hChargeG hp hown
    (fun τ p o G x hx => vgicMaint_integrity hmq p o G eisr.bv hx) mem
  refine WP.spec_mono (FaultRelA.finishA Env.hA hPl arch Env.hCs P R B (hFin s' a' τp hr mem B)) ?_
  rintro out ⟨τ, hm, k⟩
  have F := finish_of_fault hMax R Bd.2 (hV s' a' τp hr mem) hmq hact hfire hm
  exact ⟨τ, hm, k, Integrity.trans Bd.1 F.1, F.2⟩

/-- **Rust-level integrity of the vPPI entry.** -/
theorem kernelEntry_vppi_integrityA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z)
    (hAK : Fl4ProofsA64.P3.Vcpu.VcpuArchKeepsA ar AR') (irq : U64) (hirq : irq.val < 2 ^ irqLen)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hChargeG : ChargeGuardPremA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hscope : VppiScopeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ irq)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    (hFin : ∀ s' a' τ, kGuestBodyA st ar s a (.vppi irq) = ok (s', a') →
      ((), τ) ∈ (fl4VppiEntryBody (Z := Unit) irq.bv σ).1 → Sched.BodyOKA τ m →
      FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ)
    (aag : PASA Lb) (hmq : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hMax : kernelConfig.maxIRQ = 5375) (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (hV : ∀ s' a' τp, kGuestBodyA st ar s a (.vppi irq) = ok (s', a') →
      ((), τp) ∈ (fl4VppiEntryBody (Z := Unit) irq.bv σ).1 → τp.archState.armGicvcpuNumlistregs ≤ 64) :
    kCodeA st ar s a (.guest (.vppi irq) (fl4VppiEntryBody irq.bv)) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA st ar AR' hPl.ipa m s' a' τ ∧ Integrity aag σ τ ∧ PasRefined aag τ)
        (kOpA (.guest (.vppi irq) (fl4VppiEntryBody irq.bv)) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ := by
  refine vppi_recFA hPl Env hAK irq hirq kLimitA view I hChargeG hscope fun s' a' τp hr mem R B => ?_
  have Bd := accepted_bodyIntegrity (aag := aag) hmq I hChargeG hp hown
    (fun τ p o G x hx => vppiEvent_integrity hmq p o G irq.bv hx) mem
  refine WP.spec_mono (FaultRelA.finishA Env.hA hPl arch Env.hCs P R B (hFin s' a' τp hr mem B)) ?_
  rintro out ⟨τ, hm, k⟩
  have F := finish_of_fault hMax R Bd.2 (hV s' a' τp hr mem) hmq hact hfire hm
  exact ⟨τ, hm, k, Integrity.trans Bd.1 F.1, F.2⟩

end

end

end Fl4ProofsA64.P4
