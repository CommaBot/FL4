/-
P4 (DESIGN.md §9), x86_64 confidentiality **W10 S3b: the Rust-level top over the S3 entries** (`ConfEntrySysX`; sibling of
`ConfEntryTopX`, twin of `P4/AcBridge`'s `outerS3_integrity`).

`VEAnyX.outerS3` (`P3/VmEntryS3Outer`) relates a Rust run of each concrete kernel entry `e : S3Ev` to a `State Unit` spec outcome
`σ'` (`S3Ev.Out`) in `VEAnyX`. `ConfEntryTopX` turned the `VF` outcomes of two runs into a `KernOutX` relation between `DetExt`
lifts. Here the nine entries are dispatched:

* `S3EvIs e ev`: the spec event the entry hands to `fl4CallKernel` (`.user`, `.vmf`, `.irq`: the entry's own; `.trap` /
  `.unk`: a `KEvSpec` event; `.vmEnter`: the VMEnter unknown syscall; `.sys`: the syscall event).
* `ConfEvPre` / `ConfIpPre` [J-det][S]: the premises of `conf_out_ev` / `conf_out_ip` for one event, as structures.
* `ConfS3Pre aag l e …`: the premises of the entry `e` (`False` for the VM exit `.vcpu`, see below).
* **`conf_s3_entry`**: from the two `S3Ev.Out` outcomes, the `DetExt` lifts of the two outcomes are `KernOutX`-related, for
  the eight entries that run `fl4CallKernel` (user exception, VM fault, interrupt, trap, unknown syscall, VMEnter, system call).
* **`conf_rust`**: the same from the two `outerS3` posts: both Rust runs return, and the final states are `VEAnyX`-related to
  the outcomes, which are `KernOutX`-related.
* **`conf_outerS3`**: `conf_rust` with the posts discharged by `VEAnyX.outerS3` (its premises, verbatim).

Not covered: the **VM-exit entry** (`S3Ev.vcpu`, `fl4VcpuExitSavedVF`): there is no frozen X-C4 theorem for it
(`fl4VcpuExit` has no `Conf*X*` counterpart), so `ConfS3Pre` is `False` there and the theorem says nothing about it.

Named premises: those of `ConfEntryTopX` ([J-det] `DetEmb`, [S] `CommonTrig`, `ConfKernPre`, route scope `ScopeE8` for the
system call, `NR`, `virtKind = .none`, [P] `X86HwP`), plus [S] the two trap / unknown-syscall runs raise the same spec event.
Every premise is guarded by the runs it speaks about; no free `∀ σ` hook. New file only.
-/
import Fl4Proofs.P4.ConfEntryTopX

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open Classical fl4_core Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc
  Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvDom Fl4AcBase Fl4Spec

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop} {Lb : Type} [HasIoAbs Lb]

/-- The spec event an entry hands to `fl4CallKernel` (module docstring). -/
def S3EvIs : S3Ev A → Fl4Spec.Event → Prop
  | .user n c, ev => ev = .userLevelFault n.bv c.bv
  | .vmf _ _ ft, ev => ev = .vmFaultEvent ft
  | .trap v, ev => KEvSpec (.trap v) true ev
  | .unk n, ev => KEvSpec (.sysU n) true ev
  | .vmEnter, ev => ev = .unknownSyscall Fl4Spec.fl4SysVMEnterNum
  | .irq _ _, ev => ev = .interrupt
  | .vcpu _ _ _, _ => False
  | .sys _ c, ev => ev = .syscallEvent c

/-- **[J-det][S] The premises of `conf_out_ev` for one event** (`ConfEntryTopX`). -/
structure ConfEvPre [X86HwP] (aag : PASX Lb) (l : Lb) (ev : Event) (σ₁ σ₂ σ₁' σ₂' : State Unit) (x₁ x₂ : DetExt) : Prop where
  e₁ : DetEmb (fl4CallKernel true ev : SMonad Unit Unit) (fl4CallKernel true ev : SMonad DetExt Unit) σ₁ x₁ ((), σ₁')
  e₂ : DetEmb (fl4CallKernel true ev : SMonad Unit Unit) (fl4CallKernel true ev : SMonad DetExt Unit) σ₂ x₂ ((), σ₂')
  same : CommonTrig true ev (liftX σ₁ x₁) (liftX σ₂ x₂)
  P : ∀ tr, ConfKernPre aag l true ev tr (liftX σ₁ x₁) (liftX σ₂ x₂)

/-- **[J-det][S] The premises of `conf_out_ip` for one event and the current thread's TCB `tc`.** -/
structure ConfIpPreTc [X86HwP] (aag : PASX Lb) (l : Lb) (ev : Event) (σ₁ σ₂ σ₁' σ₂' : State Unit) (x₁ x₂ : DetExt) (tc : Tcb) :
    Prop where
  e₁ : DetEmb (fl4IpEntry true ev : SMonad Unit Unit) (fl4IpEntry true ev : SMonad DetExt Unit) σ₁ x₁ ((), σ₁')
  e₂ : DetEmb (fl4IpEntry true ev : SMonad Unit Unit) (fl4IpEntry true ev : SMonad DetExt Unit) σ₂ x₂ ((), σ₂')
  sc₁ : ∀ c, ev = .syscallEvent c → VirtScope8.ScopeE8 c σ₁
  sc₂ : ∀ c, ev = .syscallEvent c → VirtScope8.ScopeE8 c σ₂
  hc : aag.canRead (liftX σ₁ x₁).curThread
  hI : ReadsEquivX aag (liftX σ₁ x₁) (liftX σ₂ x₂)
  hA : AffectsEquivX aag l (liftX σ₁ x₁) (liftX σ₂ x₂)
  ks : (liftX σ₁ x₁).kheap (liftX σ₁ x₁).curThread = some (.tcb tc)
  same : CommonTrig true ev (xflevIP (liftX σ₁ x₁) tc) (xflevIP (liftX σ₂ x₂) tc)
  P : ∀ tr, ConfKernPre aag l true ev tr (xflevIP (liftX σ₁ x₁) tc) (xflevIP (liftX σ₂ x₂) tc)

/-- The premises of `conf_out_ip` for one event. -/
def ConfIpPre [X86HwP] (aag : PASX Lb) (l : Lb) (ev : Event) (σ₁ σ₂ σ₁' σ₂' : State Unit) (x₁ x₂ : DetExt) : Prop :=
  ∃ tc, ConfIpPreTc aag l ev σ₁ σ₂ σ₁' σ₂' x₁ x₂ tc

/-- **The premises of each entry** (module docstring); `False` for the VM exit. -/
def ConfS3Pre [X86HwP] (aag : PASX Lb) (l : Lb) (e : S3Ev A) (σ₁ σ₂ σ₁' σ₂' : State Unit) (x₁ x₂ : DetExt) : Prop :=
  match e with
  | .user n c => ConfEvPre aag l (.userLevelFault n.bv c.bv) σ₁ σ₂ σ₁' σ₂' x₁ x₂
  | .vmf _ _ ft => ConfEvPre aag l (.vmFaultEvent ft) σ₁ σ₂ σ₁' σ₂' x₁ x₂
  | .irq _ _ => ConfEvPre aag l .interrupt σ₁ σ₂ σ₁' σ₂' x₁ x₂
  | .trap v => ∀ ev, KEvSpec (.trap v) true ev → ConfIpPre aag l ev σ₁ σ₂ σ₁' σ₂' x₁ x₂
  | .unk n => ∀ ev, KEvSpec (.sysU n) true ev → ConfIpPre aag l ev σ₁ σ₂ σ₁' σ₂' x₁ x₂
  | .vmEnter => ConfIpPre aag l (.unknownSyscall Fl4Spec.fl4SysVMEnterNum) σ₁ σ₂ σ₁' σ₂' x₁ x₂
  | .sys _ c => ConfIpPre aag l (.syscallEvent c) σ₁ σ₂ σ₁' σ₂' x₁ x₂
  | .vcpu _ _ _ => False

/-- `KernOutX` between `DetExt` lifts of two outcomes (the conclusion). -/
def ConfConcl (aag : PASX Lb) (l : Lb) (σ₁' σ₂' : State Unit) : Prop :=
  ∃ y₁ y₂ : DetExt, truncX (liftX σ₁' y₁) = σ₁' ∧ truncX (liftX σ₂' y₂) = σ₂' ∧ KernOutX aag l (liftX σ₁' y₁) (liftX σ₂' y₂)

/-- The system-call entry's `VF` outcome is a `FaultIpOutVF` outcome of the syscall event. -/
theorem faultIpOut_of_sysVF {on rc : ObjRef → Bool} {c : Syscall} {σ σ' : State Unit}
    (h : ((), σ') ∈ (fl4KernelEntrySyscallVF (Z := Unit) on rc true c σ).1) :
    FaultIpOutVF on rc (.syscallEvent c) σ σ' := by
  unfold fl4KernelEntrySyscallVF at h
  rw [nd_gets_bind] at h
  obtain ⟨x, hx, hh⟩ := h
  exact ⟨x, hx, hh⟩

/-- **Conf for the eight entries that run `fl4CallKernel`**, from the two `S3Ev.Out` outcomes (module docstring); `hsame` [S]:
the two runs of a trap / unknown-syscall entry raise the same spec event. -/
theorem conf_s3_entry [X86HwP] (hvk : Fl4Spec.virtKind = .none) (aag : PASX Lb) (l : Lb) (e : S3Ev A)
    {s₁ s₂ : S} {σ₁ σ₂ σ₁' σ₂' : State Unit} {x₁ x₂ : DetExt}
    (hs₁ : VirtR7e.NR σ₁) (hs₂ : VirtR7e.NR σ₂) (o₁ : S3Ev.Out st e s₁ σ₁ σ₁') (o₂ : S3Ev.Out st e s₂ σ₂ σ₂')
    (hsame : ∀ ev₁ ev₂, S3EvIs e ev₁ → S3EvIs e ev₂ → ev₁ = ev₂)
    (P : ConfS3Pre aag l e σ₁ σ₂ σ₁' σ₂' x₁ x₂) : ConfConcl aag l σ₁' σ₂' := by
  cases e with
  | user n c =>
    have Q : ConfEvPre aag l (.userLevelFault n.bv c.bv) σ₁ σ₂ σ₁' σ₂' x₁ x₂ := P
    exact conf_out_ev hvk aag l _ (fun c' h => by cases h) _ _ _ _ hs₁ hs₂ o₁ o₂ Q.e₁ Q.e₂ Q.same Q.P
  | vmf ad c ft =>
    have Q : ConfEvPre aag l (.vmFaultEvent ft) σ₁ σ₂ σ₁' σ₂' x₁ x₂ := P
    exact conf_out_ev hvk aag l _ (fun c' h => by cases h) _ _ _ _ hs₁ hs₂ o₁ o₂ Q.e₁ Q.e₂ Q.same Q.P
  | irq a' w =>
    have Q : ConfEvPre aag l .interrupt σ₁ σ₂ σ₁' σ₂' x₁ x₂ := P
    exact conf_out_ev hvk aag l _ (fun c' h => by cases h) _ _ _ _ hs₁ hs₂ o₁ o₂ Q.e₁ Q.e₂ Q.same Q.P
  | trap v =>
    obtain ⟨ev₁, k₁, f₁⟩ := o₁
    obtain ⟨ev₂, k₂, f₂⟩ := o₂
    obtain rfl : ev₁ = ev₂ := hsame ev₁ ev₂ k₁ k₂
    obtain ⟨tc, Q⟩ := P ev₁ k₁
    exact conf_out_ip hvk aag l ev₁ _ _ _ _ hs₁ hs₂ Q.sc₁ Q.sc₂ f₁ f₂ Q.e₁ Q.e₂ Q.hc Q.hI Q.hA Q.ks Q.same Q.P
  | unk n =>
    obtain ⟨ev₁, k₁, f₁⟩ := o₁
    obtain ⟨ev₂, k₂, f₂⟩ := o₂
    obtain rfl : ev₁ = ev₂ := hsame ev₁ ev₂ k₁ k₂
    obtain ⟨tc, Q⟩ := P ev₁ k₁
    exact conf_out_ip hvk aag l ev₁ _ _ _ _ hs₁ hs₂ Q.sc₁ Q.sc₂ f₁ f₂ Q.e₁ Q.e₂ Q.hc Q.hI Q.hA Q.ks Q.same Q.P
  | vmEnter =>
    obtain ⟨tc, Q⟩ := P
    exact conf_out_ip hvk aag l _ _ _ _ _ hs₁ hs₂ Q.sc₁ Q.sc₂ o₁ o₂ Q.e₁ Q.e₂ Q.hc Q.hI Q.hA Q.ks Q.same Q.P
  | sys n c =>
    obtain ⟨tc, Q⟩ := P
    exact conf_out_ip hvk aag l _ _ _ _ _ hs₁ hs₂ Q.sc₁ Q.sc₂ (faultIpOut_of_sysVF o₁) (faultIpOut_of_sysVF o₂)
      Q.e₁ Q.e₂ Q.hc Q.hI Q.hA Q.ks Q.same Q.P
  | vcpu w v b => exact P.elim

/-- **Conf over the two `outerS3` posts**: both Rust runs return, and their final spec states are the lifts' truncations
of `KernOutX`-related `DetExt` states. -/
theorem conf_rust [X86HwP] (hvk : Fl4Spec.virtKind = .none) (aag : PASX Lb) (l : Lb) (e : S3Ev A)
    {s₁ s₂ : S} {a₁ a₂ : A} {σ₁ σ₂ : State Unit} {x₁ x₂ : DetExt}
    (hs₁ : VirtR7e.NR σ₁) (hs₂ : VirtR7e.NR σ₂) (hsame : ∀ ev₁ ev₂, S3EvIs e ev₁ → S3EvIs e ev₂ → ev₁ = ev₂)
    (hr₁ : e.run st arI s₁ a₁ ⦃ r => ∃ σ', S3Ev.Out st e s₁ σ₁ σ' ∧ VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄)
    (hr₂ : e.run st arI s₂ a₂ ⦃ r => ∃ σ', S3Ev.Out st e s₂ σ₂ σ' ∧ VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄)
    (hP : ∀ σ₁' σ₂', S3Ev.Out st e s₁ σ₁ σ₁' → S3Ev.Out st e s₂ σ₂ σ₂' → ConfS3Pre aag l e σ₁ σ₂ σ₁' σ₂' x₁ x₂) :
    ∃ r₁ r₂, e.run st arI s₁ a₁ = ok r₁ ∧ e.run st arI s₂ a₂ = ok r₂ ∧ ∃ σ₁' σ₂',
      VEAnyX (L := L) arI AR r₁.1 r₁.2 σ₁' ∧ VEAnyX (L := L) arI AR r₂.1 r₂.2 σ₂' ∧
      S3Ev.Out st e s₁ σ₁ σ₁' ∧ S3Ev.Out st e s₂ σ₂ σ₂' ∧ ConfConcl aag l σ₁' σ₂' := by
  obtain ⟨r₁, h₁, σ₁', o₁, v₁⟩ := outOf_spec hr₁
  obtain ⟨r₂, h₂, σ₂', o₂, v₂⟩ := outOf_spec hr₂
  exact ⟨r₁, r₂, h₁, h₂, σ₁', σ₂', v₁, v₂, o₁, o₂, conf_s3_entry hvk aag l e hs₁ hs₂ o₁ o₂ hsame (hP σ₁' σ₂' o₁ o₂)⟩

set_option maxHeartbeats 4000000 in
/-- **`conf_rust` with the posts discharged by `VEAnyX.outerS3`** (its premises, verbatim, for both runs). -/
theorem conf_outerS3 [X86HwP] [P1.PlainStore st] (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI)
    (hVA : ZvVirtAgree arI) (hSy : ZvSyncKeep arI AR) (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    (hPI : PortInValMR arI MR) (hKDAR : MRKeepD arI AR) (hKD : MRKeepD arI MR)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlat arI MR) (hMK : MRKeep arI MR)
    (hPA : PPPlatA arI AR) (hIA : IrqPlatA arI AR)
    (hmrt : ∀ a : A, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hag : ∀ a, ∀ r, arI.virtualization a = ok r → r.val = Fl4Spec.virtKind.code)
    (hfan : Fl4Spec.retypeFanOutLimit = 256#64) (hrcb : Fl4Spec.resetChunkBits = 16)
    (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hStore : P1.StoreExt st)
    (hvk : Fl4Spec.virtKind = .none) (aag : PASX Lb) (l : Lb) (e : S3Ev A)
    {s₁ s₂ : S} {a₁ a₂ : A} {σ₁ σ₂ : State Unit} {x₁ x₂ : DetExt}
    (h₁ : VEAnyX (L := L) arI AR s₁ a₁ σ₁) (h₂ : VEAnyX (L := L) arI AR s₂ a₂ σ₂)
    (hs₁ : VirtR7e.NR σ₁) (hs₂ : VirtR7e.NR σ₂)
    (hE₁ : S3Pre (L := L) st arI AR MR e s₁ a₁ σ₁) (hE₂ : S3Pre (L := L) st arI AR MR e s₂ a₂ σ₂)
    (hsame : ∀ ev₁ ev₂, S3EvIs e ev₁ → S3EvIs e ev₂ → ev₁ = ev₂)
    (hP : ∀ σ₁' σ₂', S3Ev.Out st e s₁ σ₁ σ₁' → S3Ev.Out st e s₂ σ₂ σ₂' → ConfS3Pre aag l e σ₁ σ₂ σ₁' σ₂' x₁ x₂) :
    ∃ r₁ r₂, e.run st arI s₁ a₁ = ok r₁ ∧ e.run st arI s₂ a₂ = ok r₂ ∧ ∃ σ₁' σ₂',
      VEAnyX (L := L) arI AR r₁.1 r₁.2 σ₁' ∧ VEAnyX (L := L) arI AR r₂.1 r₂.2 σ₂' ∧
      S3Ev.Out st e s₁ σ₁ σ₁' ∧ S3Ev.Out st e s₂ σ₂ σ₂' ∧ ConfConcl aag l σ₁' σ₂' :=
  conf_rust hvk aag l e hs₁ hs₂ hsame
    (VEAnyX.outerS3 hARI hAT hVA hSy hCap hPI hKDAR hKD hnd hM hMK hPA hIA hmrt hmb hmax htu hag hfan hrcb hT hRef hDL
      hFpu hFW hStore h₁ e hE₁)
    (VEAnyX.outerS3 hARI hAT hVA hSy hCap hPI hKDAR hKD hnd hM hMK hPA hIA hmrt hmb hmax htu hag hfan hrcb hT hRef hDL
      hFpu hFW hStore h₂ e hE₂) hP

end

end Fl4Proofs.P4
