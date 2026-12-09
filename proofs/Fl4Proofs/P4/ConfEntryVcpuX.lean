/-
P4 (DESIGN.md §9), x86_64 confidentiality **W10 S3c: the Rust-level top for the VM-exit entry** (`ConfEntryVcpuX`; twin of `ConfEntryTopX`).

`S3Ev.vcpu` is the one concrete entry that does not run `fl4CallKernel`: its extended-spec outcome is `fl4VcpuExitSavedVF` (the prefix
`updateTimeStamp; vmCheckF; checkBudget` unless the exit is stalled, the saved vector's delivery under the gate, then the exit
`fl4KernelExitVF`). Under `NR` (no VCPU object, no thread running a VM; P3/VirtNrS3Outer) it is a plain computation
`fl4VcpuExitP` (the prefix without `vmCheckF`, `handleSavedIrqP`, then `fl4Awaken; schedule; activateThread`, which is the tail of `fl4CallKernel`).
* `out_plain_vcpu`: an `fl4VcpuExitSavedVF` outcome from an `NR` state with a TCB current thread is an `fl4VcpuExitP` outcome.
* `stage_conf_rr2`: the frozen exit-tail argument of `xc4w_callKernel_rr2` (`xfl_fires_rr`, `scheduleX_rr2`, `activate_stageX`) with the
  event stage an arbitrary monad `B`; `ConfStagePre` is `ConfKernPre`'s record for `B`.
* `fl4VcpuExitP_split`, `conf_vcpuP_all`: every pair of `fl4VcpuExitP` runs is `KernOutX`-related, along a common firing sequence.
* `conf_out_vcpu`: from the `VF` outcome of each of two Rust runs (`S3Ev.Out` of `S3Ev.vcpu`), `DetEmb` [J-det], `CommonTrigS` [S]
  and `ConfStagePre` [S], the `DetExt` lifts are `KernOutX`-related.
Named premises: [J-det] `DetEmb`; [S] `ConfStagePre`, `CommonTrigS`, `NR σ` and a TCB current thread at both entries; [P] `X86HwP`.
No [W], no free `∀ σ` hook. New file only (the frozen `Conf*X*`, P3 and `ConfEntry{Base,Top,Sys}X` are not edited).
-/
import Fl4Proofs.P4.ConfEntryTopX
import Fl4Proofs.P4.ConfEntrySysX
import Fl4Proofs.P3.VirtNrS3Outer

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open Classical Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif

noncomputable section

variable {L : Type} [HasIoAbs L]

/-! ## The plain VM-exit entry -/

/-- A saved vector's delivery without the gate/oracle variants (`handleSavedIrqVF` on `NR` states). -/
def handleSavedIrqP {Z : Type} [StateExt Z] (irq : Irq) : SMonad Z Unit := fun s =>
  if irq ≤ maxIRQ ∧ s.interruptStates irq = .irqInactive then doMachineOp (do maskInterrupt true irq; ackInterrupt irq) s
  else handleInterrupt irq s

/-- The VM exit's prefix without `vmCheckF`. -/
def vcpuPrefixP {Z : Type} [StateExt Z] (stalled : Bool) : SMonad Z Unit :=
  NonDet.unless stalled <| do
    updateTimeStamp
    let _ ← checkBudget
    pure ()

/-- The event stage of the VM exit: the prefix and the saved vector's delivery. -/
def vcpuStageP {Z : Type} [StateExt Z] (irq : Option Irq) (stalled : Bool) : SMonad Z Unit := do
  vcpuPrefixP stalled
  NonDet.maybeM handleSavedIrqP irq

/-- **The plain VM-exit entry**: the stage, then the tail of `fl4CallKernel`. -/
def fl4VcpuExitP {Z : Type} [StateExt Z] (irq : Option Irq) (stalled : Bool) : SMonad Z Unit := do
  vcpuStageP irq stalled
  fl4Awaken
  schedule
  activateThread

/-! ## `NR` makes the extended exit the plain one -/

open Fl4Proofs.P3 Fl4Proofs.P3.VirtNrS3Step Fl4Proofs.P3.VirtR7e Fl4Proofs.P3.VirtR7b Fl4Proofs.P3.VirtR7d
  Fl4Proofs.P3.VirtNvK2 Fl4Proofs.P3.SInvTY Fl4Proofs.P3.SInvV in
/-- The extended prefix's outcomes are the plain prefix's (`vmCheckF` is a no-op on an `NR` state with a TCB current thread). -/
theorem prefix_plain (stalled : Bool) {σ : State Unit} (hs : NR σ) (hc : VirtVcpuExit.CtTcb σ) :
    ∀ z ∈ (vcpuExitPrefixVF (Z := Unit) stalled σ).1, z ∈ (vcpuPrefixP (Z := Unit) stalled σ).1 := by
  cases stalled with
  | true => intro z hz; exact hz
  | false =>
    intro z hz
    unfold vcpuExitPrefixVF at hz
    obtain ⟨z1, hz1, hy⟩ := hz
    have n1 : NR z1.2 := nr_updateTimeStamp σ hs z1 hz1
    have c1 : VirtVcpuExit.CtTcb z1.2 := VirtVcpuExit.ctTcb_updateTimeStamp σ hc z1 hz1
    obtain ⟨x, hk⟩ := c1
    obtain ⟨w, hw, hy⟩ := hy
    obtain rfl := Set.mem_singleton_iff.1 hw
    obtain ⟨u, hu, hy⟩ := hy
    have hu' := VirtReportEq.vmCheckF_not_runningVM hk (n1.2 _ _ hk)
    rw [hu'] at hu
    obtain rfl := Set.mem_singleton_iff.1 hu
    exact ⟨z1, hz1, hy⟩

theorem savedIrq_plain (on rc : ObjRef → Bool) (irq : Irq) {σ : State Unit} (hn : Fl4Proofs.P3.VirtR7d.NoRunVM σ) :
    handleSavedIrqVF (Z := Unit) on rc irq σ = handleSavedIrqP irq σ := by
  unfold handleSavedIrqVF handleSavedIrqP
  by_cases h : irq ≤ maxIRQ ∧ σ.interruptStates irq = .irqInactive
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]; exact Fl4Proofs.P3.VirtF13.handleInterruptVF_eq on rc hn irq

/-- **The extended VM exit is the plain one on an `NR` state with a TCB current thread.** -/
theorem out_plain_vcpu (on rc : ObjRef → Bool) (irq : Option Irq) (stalled : Bool) {σ σ' : State Unit}
    (hs : Fl4Proofs.P3.VirtR7e.NR σ) (hc : Fl4Proofs.P3.VirtVcpuExit.CtTcb σ)
    (h : ((), σ') ∈ (fl4VcpuExitSavedVF (Z := Unit) on rc irq stalled σ).1) :
    ((), σ') ∈ (fl4VcpuExitP (Z := Unit) irq stalled σ).1 := by
  unfold fl4VcpuExitSavedVF at h
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨w, hw, hy⟩ := h
  have n1 : Fl4Proofs.P3.VirtR7e.NR z.2 := Fl4Proofs.P3.vcpuExitPrefixVF_nr stalled hs hc z hz
  have hw' : w ∈ (NonDet.maybeM (handleSavedIrqP (Z := Unit)) irq z.2).1 := by
    cases irq with
    | none => exact hw
    | some i =>
      have hw1 : w ∈ (handleSavedIrqVF (Z := Unit) on rc i z.2).1 := hw
      rw [savedIrq_plain on rc i n1.2] at hw1
      exact hw1
  have n2 : Fl4Proofs.P3.VirtR7e.NR w.2 :=
    Fl4Proofs.P3.SInv.ik_maybeM (P := Fl4Proofs.P3.VirtR7e.NR) (fun i σ' h => Fl4Proofs.P3.handleSavedIrqVF_nr on rc i h) irq z.2 n1 w hw
  have hy' : ((), σ') ∈ (fl4KernelExitVF (Z := Unit) on rc w.2).1 := hy
  rw [Fl4Proofs.P3.VirtF13.fl4KernelExitVF_eq' on rc n2.2] at hy'
  exact ⟨w, ⟨z, prefix_plain stalled hs hc z hz, hw'⟩, hy'⟩

/-! ## The exit tail over an arbitrary event stage -/

/-- **[S] The premises of `xc4w_callKernel_rr2` for one firing sequence, over an arbitrary event stage `B`.** -/
structure ConfStagePre [X86HwP] {β : Type} (aag : PASX L) (l : L) (B : SMonad DetExt β) (tr : List (Option (ObjRef × Badge)))
    (s t : State DetExt) : Prop where
  hE : ∀ x ∈ (B s).1, ∀ y ∈ (B t).1, ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2
  hOk : ∀ x ∈ (B s).1, ∀ y ∈ (B t).1, XflOk aag l tr x.2 y.2
  hAw : ∀ x ∈ (B s).1, ∀ u, XflFires tr x.2 u → AwInvX aag l u
  hAwT : ∀ y ∈ (B t).1, ∀ v, XflFires tr y.2 v → AwInvX aag l v
  hd : aag.DomainsDistinct
  hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d
  hSev : ∀ x ∈ (B s).1, ∀ y ∈ (B t).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
    sev_PreX aag l u v
  hSc : ∀ x ∈ (B s).1, ∀ y ∈ (B t).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
    ∀ a ∈ ((awaken : SMonad DetExt Unit) u).1, ∀ b ∈ ((awaken : SMonad DetExt Unit) v).1,
    ∀ a' ∈ ((checkDomainTime : SMonad DetExt Unit) a.2).1, ∀ b' ∈ ((checkDomainTime : SMonad DetExt Unit) b.2).1,
    ∀ z ∈ (armK (fun _ => pure ()) a'.2.curThread (schedulable a'.2.curThread a'.2) a'.2.schedulerAction a'.2).1,
    ∀ z' ∈ (armK (fun _ => pure ()) b'.2.curThread (schedulable b'.2.curThread b'.2) b'.2.schedulerAction b'.2).1,
    ScPreX aag l z.2 z'.2
  hAct : ∀ x ∈ (B s).1, ∀ u, XflFires tr x.2 u → ∀ z ∈ ((schedule : SMonad DetExt Unit) u).1, ActOneX aag z.2
  hActT : ∀ y ∈ (B t).1, ∀ v, XflFires tr y.2 v → ∀ z ∈ ((schedule : SMonad DetExt Unit) v).1, ActOneX aag z.2


/-- **[S] `hSame`** for the stage `B`: both runs fire the same timer sequence. -/
def CommonTrigS {β : Type} (B : SMonad DetExt β) (s t : State DetExt) : Prop :=
  ∀ x ∈ (B s).1, ∀ y ∈ (B t).1, ∀ tr₁ u, XflFires tr₁ x.2 u → ∀ tr₂ v, XflFires tr₂ y.2 v → tr₁ = tr₂

/-- **The frozen exit-tail argument** (`xc4w_callKernel_rr2`'s body) with an arbitrary event stage. -/
theorem stage_conf_rr2 [X86HwP] (aag : PASX L) (l : L) {β : Type} (B : SMonad DetExt β) (tr : List (Option (ObjRef × Badge)))
    {s t : State DetExt} (P : ConfStagePre aag l B tr s t) :
    ∀ x ∈ (B s).1, ∀ y ∈ (B t).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
      ∀ a ∈ ((xflExit) u).1, ∀ b ∈ ((xflExit) v).1, KernOutX aag l a.2 b.2 := by
  intro x hx y hy u v hu hv a ha b hb
  obtain ⟨hI, hA⟩ := P.hE x hx y hy
  obtain ⟨I, A⟩ := xfl_fires_rr aag l tr hI hA (P.hOk x hx y hy) hu hv
  have hR : AwRelX aag l u v := ⟨I.sched, A, I.curThread, Or.inl I.schedulerAction, P.hAw x hx u hu, P.hAwT y hy v hv⟩
  unfold xflExit at ha hb
  obtain ⟨z, hz, ha1⟩ := bind_mem ha
  obtain ⟨w, hw, hb1⟩ := bind_mem hb
  obtain ⟨hS, hAf, hc1, hc2, hCt⟩ :=
    scheduleX_rr2 aag l hR P.hd P.hcls (P.hSev x hx y hy u v hu hv) (P.hSc x hx y hy u v hu hv) hz hw
  exact activate_stageX aag l hS hAf hCt (hc1.trans hc2.symm) (P.hAct x hx u hu z hz) (P.hActT y hy v hv w hw) ha1 hb1

theorem fl4VcpuExitP_split (irq : Option Irq) (stalled : Bool) {σ : State DetExt} {a : Unit × State DetExt}
    (ha : a ∈ ((fl4VcpuExitP irq stalled : SMonad DetExt Unit) σ).1) :
    ∃ x ∈ ((vcpuStageP irq stalled : SMonad DetExt Unit) σ).1, ∃ tr u, XflFires tr x.2 u ∧ a ∈ ((xflExit) u).1 := by
  obtain ⟨x, hx, h1⟩ := bind_mem ha
  obtain ⟨w, hw, h2⟩ := bind_mem h1
  obtain ⟨tr, ht⟩ := (xfl_awaken_iff x.2 w.2).mp hw
  exact ⟨x, hx, tr, w.2, ht, h2⟩

/-- **Every pair of plain VM-exit runs** from two `DetExt` states is `KernOutX`-related. -/
theorem conf_vcpuP_all [X86HwP] (aag : PASX L) (l : L) (irq : Option Irq) (stalled : Bool) {s t : State DetExt}
    (hSame : CommonTrigS (vcpuStageP irq stalled : SMonad DetExt Unit) s t)
    (P : ∀ tr, ConfStagePre aag l (vcpuStageP irq stalled : SMonad DetExt Unit) tr s t) :
    ∀ a ∈ ((fl4VcpuExitP irq stalled : SMonad DetExt Unit) s).1, ∀ b ∈ ((fl4VcpuExitP irq stalled : SMonad DetExt Unit) t).1,
      KernOutX aag l a.2 b.2 := by
  intro a ha b hb
  obtain ⟨x, hx, tr₁, u, hu, ha'⟩ := fl4VcpuExitP_split irq stalled ha
  obtain ⟨y, hy, tr₂, v, hv, hb'⟩ := fl4VcpuExitP_split irq stalled hb
  obtain rfl := hSame x hx y hy tr₁ u hu tr₂ v hv
  exact stage_conf_rr2 aag l _ tr₁ (P tr₁) x hx y hy u v hu hv a ha' b hb'

/-- **Conf for the VM-exit entry**, from the `VF` outcomes of two Rust runs (module docstring). -/
theorem conf_out_vcpu [X86HwP] (aag : PASX L) (l : L) (irq : Option Irq) (stalled : Bool) (on₁ rc₁ on₂ rc₂ : ObjRef → Bool)
    {σ₁ σ₂ σ₁' σ₂' : State Unit} {x₁ x₂ : DetExt}
    (hs₁ : Fl4Proofs.P3.VirtR7e.NR σ₁) (hs₂ : Fl4Proofs.P3.VirtR7e.NR σ₂)
    (hc₁ : Fl4Proofs.P3.VirtVcpuExit.CtTcb σ₁) (hc₂ : Fl4Proofs.P3.VirtVcpuExit.CtTcb σ₂)
    (o₁ : ((), σ₁') ∈ (fl4VcpuExitSavedVF (Z := Unit) on₁ rc₁ irq stalled σ₁).1)
    (o₂ : ((), σ₂') ∈ (fl4VcpuExitSavedVF (Z := Unit) on₂ rc₂ irq stalled σ₂).1)
    (e₁ : DetEmb (fl4VcpuExitP irq stalled : SMonad Unit Unit) (fl4VcpuExitP irq stalled : SMonad DetExt Unit) σ₁ x₁ ((), σ₁'))
    (e₂ : DetEmb (fl4VcpuExitP irq stalled : SMonad Unit Unit) (fl4VcpuExitP irq stalled : SMonad DetExt Unit) σ₂ x₂ ((), σ₂'))
    (hSame : CommonTrigS (vcpuStageP irq stalled : SMonad DetExt Unit) (liftX σ₁ x₁) (liftX σ₂ x₂))
    (P : ∀ tr, ConfStagePre aag l (vcpuStageP irq stalled : SMonad DetExt Unit) tr (liftX σ₁ x₁) (liftX σ₂ x₂)) :
    ∃ y₁ y₂ : DetExt, truncX (liftX σ₁' y₁) = σ₁' ∧ truncX (liftX σ₂' y₂) = σ₂' ∧
      KernOutX aag l (liftX σ₁' y₁) (liftX σ₂' y₂) :=
  fl4Conf_pair (KernOutX aag l) (out_plain_vcpu on₁ rc₁ irq stalled hs₁ hc₁ o₁) (out_plain_vcpu on₂ rc₂ irq stalled hs₂ hc₂ o₂)
    e₁ e₂ (conf_vcpuP_all aag l irq stalled hSame P)

/-! ## The VM-exit entry in the S3 dispatch -/

section Dispatch

open fl4_core Fl4Proofs.P3 Fl4Proofs.P3.Vs Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvDom

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop} {Lb : Type} [HasIoAbs Lb]

/-- The premises of `conf_out_vcpu` for one exit. -/
structure ConfVcpuPre [X86HwP] (aag : PASX Lb) (l : Lb) (irq : Option Irq) (stalled : Bool) (σ₁ σ₂ σ₁' σ₂' : State Unit)
    (x₁ x₂ : DetExt) : Prop where
  e₁ : DetEmb (fl4VcpuExitP irq stalled : SMonad Unit Unit) (fl4VcpuExitP irq stalled : SMonad DetExt Unit) σ₁ x₁ ((), σ₁')
  e₂ : DetEmb (fl4VcpuExitP irq stalled : SMonad Unit Unit) (fl4VcpuExitP irq stalled : SMonad DetExt Unit) σ₂ x₂ ((), σ₂')
  same : CommonTrigS (vcpuStageP irq stalled : SMonad DetExt Unit) (liftX σ₁ x₁) (liftX σ₂ x₂)
  P : ∀ tr, ConfStagePre aag l (vcpuStageP irq stalled : SMonad DetExt Unit) tr (liftX σ₁ x₁) (liftX σ₂ x₂)

/-- **The premises of every entry, the VM exit included** (`ConfS3Pre` for the other eight). -/
def ConfS3PreAll [X86HwP] (aag : PASX Lb) (l : Lb) (e : S3Ev A) (σ₁ σ₂ σ₁' σ₂' : State Unit) (x₁ x₂ : DetExt) : Prop :=
  match e with
  | .vcpu _ v b => ConfVcpuPre aag l v b σ₁ σ₂ σ₁' σ₂' x₁ x₂
  | e => ConfS3Pre aag l e σ₁ σ₂ σ₁' σ₂' x₁ x₂

/-- **Conf for all nine entries**, from the two `S3Ev.Out` outcomes (`conf_s3_entry` plus the VM exit). -/
theorem conf_s3_entry_all [X86HwP] (hvk : Fl4Spec.virtKind = .none) (aag : PASX Lb) (l : Lb) (e : S3Ev A)
    {s₁ s₂ : S} {σ₁ σ₂ σ₁' σ₂' : State Unit} {x₁ x₂ : DetExt}
    (hs₁ : VirtR7e.NR σ₁) (hs₂ : VirtR7e.NR σ₂) (hc₁ : VirtVcpuExit.CtTcb σ₁) (hc₂ : VirtVcpuExit.CtTcb σ₂)
    (o₁ : S3Ev.Out st e s₁ σ₁ σ₁') (o₂ : S3Ev.Out st e s₂ σ₂ σ₂')
    (hsame : ∀ ev₁ ev₂, S3EvIs e ev₁ → S3EvIs e ev₂ → ev₁ = ev₂)
    (P : ConfS3PreAll aag l e σ₁ σ₂ σ₁' σ₂' x₁ x₂) : ConfConcl aag l σ₁' σ₂' := by
  cases e with
  | vcpu w v b => exact conf_out_vcpu aag l v b _ _ _ _ hs₁ hs₂ hc₁ hc₂ o₁ o₂ P.e₁ P.e₂ P.same P.P
  | user n c => exact conf_s3_entry hvk aag l _ hs₁ hs₂ o₁ o₂ hsame P
  | vmf ad c ft => exact conf_s3_entry hvk aag l _ hs₁ hs₂ o₁ o₂ hsame P
  | trap v => exact conf_s3_entry hvk aag l _ hs₁ hs₂ o₁ o₂ hsame P
  | unk n => exact conf_s3_entry hvk aag l _ hs₁ hs₂ o₁ o₂ hsame P
  | vmEnter => exact conf_s3_entry hvk aag l _ hs₁ hs₂ o₁ o₂ hsame P
  | irq a' w => exact conf_s3_entry hvk aag l _ hs₁ hs₂ o₁ o₂ hsame P
  | sys n c => exact conf_s3_entry hvk aag l _ hs₁ hs₂ o₁ o₂ hsame P

set_option maxHeartbeats 4000000 in
/-- **`conf_rust` with the posts discharged by `VEAnyX.outerS3`** (its premises, verbatim, for both runs). -/
theorem conf_outerS3_all [X86HwP] [P1.PlainStore st] (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI)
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
    (hP : ∀ σ₁' σ₂', S3Ev.Out st e s₁ σ₁ σ₁' → S3Ev.Out st e s₂ σ₂ σ₂' → ConfS3PreAll aag l e σ₁ σ₂ σ₁' σ₂' x₁ x₂) :
    ∃ r₁ r₂, e.run st arI s₁ a₁ = ok r₁ ∧ e.run st arI s₂ a₂ = ok r₂ ∧ ∃ σ₁' σ₂',
      VEAnyX (L := L) arI AR r₁.1 r₁.2 σ₁' ∧ VEAnyX (L := L) arI AR r₂.1 r₂.2 σ₂' ∧
      S3Ev.Out st e s₁ σ₁ σ₁' ∧ S3Ev.Out st e s₂ σ₂ σ₂' ∧ ConfConcl aag l σ₁' σ₂' :=
  by
  obtain ⟨r₁, h₁', σ₁', o₁, v₁⟩ := outOf_spec
    (VEAnyX.outerS3 hARI hAT hVA hSy hCap hPI hKDAR hKD hnd hM hMK hPA hIA hmrt hmb hmax htu hag hfan hrcb hT hRef hDL
      hFpu hFW hStore h₁ e hE₁)
  obtain ⟨r₂, h₂', σ₂', o₂, v₂⟩ := outOf_spec
    (VEAnyX.outerS3 hARI hAT hVA hSy hCap hPI hKDAR hKD hnd hM hMK hPA hIA hmrt hmb hmax htu hag hfan hrcb hT hRef hDL
      hFpu hFW hStore h₂ e hE₂)
  exact ⟨r₁, r₂, h₁', h₂', σ₁', σ₂', v₁, v₂, o₁, o₂,
    conf_s3_entry_all hvk aag l e hs₁ hs₂ h₁.ctTcb h₂.ctTcb o₁ o₂ hsame (hP σ₁' σ₂' o₁ o₂)⟩

end Dispatch

end

end Fl4Proofs.P4
