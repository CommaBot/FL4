/-
P4 (DESIGN.md §9), confidentiality **C7-A2 Stage 3b: `invokeDomainSet`** (l4v `invoke_domain_reads_respects`, with `arch_prepare_set_domain`).

`archPrepareSetDomain t d` releases the FPU when the domain changes and `t` owns it. For a readable `t` the owner test agrees in the two runs (`EquivFpu`: `fpuOwner_agree`); the release is `switchLocalFpuOwner none`
in both (`fpuOff`). Then `setDomain_rr`. Premises: [S] no current VCPU, [S] `NoSwitch`.
-/
import Fl4ProofsA64.P4.ConfInvSetDomain
import Fl4ProofsA64.P4.ConfSchedArch
import Fl4ProofsA64.P4.ConfInvTop
import Fl4ProofsA64.P4.AcVcpuFlush

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- Whether a readable thread owns the FPU is the same in both runs. -/
theorem fpuOwner_agree {aag : PASA L} {s t : State DetExt} (hI : ReadsEquiv aag s t) {p : ObjRef} (hp : aag.canRead p) :
    s.archState.armCurrentFpuOwner = some p ↔ t.archState.armCurrentFpuOwner = some p := by
  have h := hI.states (aag.objAbs p) hp
  unfold StatesEquivForLabels at h
  have e : hwFpuOf s p = hwFpuOf t p := h.fpu p rfl
  unfold hwFpuOf at e
  constructor <;> intro ho
  · rw [if_pos ho] at e
    by_contra hn
    rw [if_neg hn] at e
    cases e
  · rw [if_pos ho] at e
    by_contra hn
    rw [if_neg hn] at e
    cases e

/-- With no current VCPU, `vcpuFlushIfCurrent` changes nothing. -/
theorem vcpuFlushIfCurrent_none {σ : State DetExt} (hc : σ.archState.armCurrentVcpu = none) {p : ObjRef} {x : Unit × State DetExt}
    (h : x ∈ ((vcpuFlushIfCurrent p : SMonad DetExt Unit) σ).1) : x = ((), σ) := by
  unfold vcpuFlushIfCurrent at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (σ.archState.armCurrentVcpu, σ) := hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨tcb, -, e2⟩ := archThreadGet_mem hy2
  subst e2
  rcases when_memS h2 with ⟨-, h3⟩ | ⟨-, e⟩
  · unfold vcpuFlush at h3
    obtain ⟨y, hy, h4⟩ := bind_mem h3
    have e : y = (σ.archState.armCurrentVcpu, σ) := hy
    subst e
    rcases when_memS h4 with ⟨hc', -⟩ | ⟨-, e'⟩
    · exact absurd hc hc'
    · exact e'
  · exact e

/-- One run of `archPrepareSetDomain`: the FPU is released exactly when the domain changes and the thread owns it. -/
theorem prepareSetDomain_eval {σ : State DetExt} (hc : σ.archState.armCurrentVcpu = none) {p : ObjRef} {d : Domain} {x : Unit × State DetExt}
    (h : x ∈ ((archPrepareSetDomain p d : SMonad DetExt Unit) σ).1) :
    ((σ.curDomain ≠ d ∧ σ.archState.armCurrentFpuOwner = some p) ∧ ∃ mr, x = ((), fpuOff σ mr)) ∨
    (¬ (σ.curDomain ≠ d ∧ σ.archState.armCurrentFpuOwner = some p) ∧ x = ((), σ)) := by
  unfold archPrepareSetDomain at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (σ.curDomain, σ) := hy1
  subst e1
  rcases when_memS h1 with ⟨hd, h2⟩ | ⟨hd, e⟩
  swap
  · exact Or.inr ⟨fun hh => hd hh.1, e⟩
  obtain ⟨y2, hy2, h3⟩ := bind_mem h2
  have e2 := vcpuFlushIfCurrent_none hc hy2
  subst e2
  unfold fpuRelease at h3
  obtain ⟨y3, hy3, h4⟩ := bind_mem h3
  have e3 : y3 = (σ.archState.armCurrentFpuOwner, σ) := hy3
  subst e3
  rcases when_memS h4 with ⟨ho, h5⟩ | ⟨ho, e⟩
  · exact Or.inl ⟨⟨hd, ho⟩, switchLocalFpuOwner_none_eval h5⟩
  · exact Or.inr ⟨fun hh => ho hh.2, e⟩

/-- The unary precondition: a readable target with a readable scheduling context; [S] no current VCPU, `NoSwitch`. -/
def DomSetPre (aag : PASA L) (p : ObjRef) (s : State DetExt) : Prop :=
  aag.canRead p ∧ (∃ x, s.kheap p = some (.tcb x) ∧ ∀ sc, x.tcbSchedContext = some sc → aag.canRead sc) ∧ NoSwitch s ∧ s.archState.armCurrentVcpu = none

/-- **`invokeSetDomain` respects the equivalence.** -/
theorem invokeSetDomain_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {p : ObjRef} {d : Domain}
    (hs : DomSetPre aag p s) (ht : DomSetPre aag p t) {x y : Unit × State DetExt} (hx : x ∈ ((invokeSetDomain p d : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((invokeSetDomain p d : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨hp, ⟨x0, hk, hsc⟩, hns, hcs⟩ := hs
  obtain ⟨-, -, hnt, hct⟩ := ht
  unfold invokeSetDomain at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  have agree : (s.curDomain ≠ d ∧ s.archState.armCurrentFpuOwner = some p) ↔ (t.curDomain ≠ d ∧ t.archState.armCurrentFpuOwner = some p) := by
    rw [hI.curDomain, fpuOwner_agree hI hp]
  rcases prepareSetDomain_eval hcs hy1 with ⟨cs, mr, es⟩ | ⟨cs, es⟩ <;> rcases prepareSetDomain_eval hct hz1 with ⟨ct, mr', et⟩ | ⟨ct, et⟩
  · rw [es] at h1
    rw [et] at g1
    have hk' : (fpuOff s mr).kheap p = some (.tcb (fpuTcb s.machineState.fpuState x0)) := by
      show fpuKh s p = _
      simp [fpuKh, cs.2, hk]
    exact setDomain_rr aag l (hI.fpuOff mr mr') (hA.fpuOff mr mr') hp hk' (fun sc h => hsc sc h) hns hnt h1 g1
  · exact absurd (agree.1 cs) ct
  · exact absurd (agree.2 ct) cs
  · rw [es] at h1
    rw [et] at g1
    exact setDomain_rr aag l hI hA hp hk hsc hns hnt h1 g1

/-- **The `invokeDomainSet` arm of `performInvocation`.** -/
theorem perf_domainSet (aag : PASA L) (l : L) (block call canDonate : Bool) (p : ObjRef) (d : Domain) :
    PerfArm aag l (DomSetPre aag p) (performInvocation block call canDonate (.invokeDomain (.invokeDomainSet p d))) := by
  intro s t hI hA hs ht
  exact perfLiftRet_rr aag l (n := invokeDomain (.invokeDomainSet p d)) fun x hx y hy => invokeSetDomain_rr aag l hI hA hs ht hx hy

end

end Fl4ProofsA64.P4
