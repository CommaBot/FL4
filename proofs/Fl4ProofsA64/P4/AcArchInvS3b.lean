/-
P4 (DESIGN.md §9), S3b L1, AArch64: **the arch perform dispatcher, closed over `Fl4ArchInvocation`**
(`fl4ArchPerform_step`: the `Integrity ∧ PasRefined` of every arm of `fl4ArchPerformInvocation`, from one premise record
`Fl4ArchInvOk aag σ inv`).

* (`poolBase_of_entry`, in `AcArchSpecS3b`: a held `asidPoolCap _ base` has `asidLowBitsOf base = 0`, from `CapWfA`.)
* `performSgi_step`, `performSmc_step` (`doMachineOp`s that keep the integrity-visible machine state; `doSMC_mop` changes only
  `machine_state_rest`), `performTestAndClearAccessed_step` (the state is unchanged).
* `ExtInvOk` / `performExtVSpace_step`, `VcpuInvOk` / `fl4PerformVcpuInv_step`: the premises of S4c's / S4d's per-arm steps as one
  predicate per invocation, and the dispatcher over their constructors.
* `archPerformInvocation_step`: S4a's `archPerformInvocation_vs_step` extended with the SGI / SMC arms; the spec-level VCPU
  invocations (`performVcpuInvocation`) stay a parameter (S4d).
`Fl4ArchInvOk` is what the decode facts of L2 (Ext) and L3 (VCPU) have to deliver; until then those arms' `Fl4ArchInvOk` is a
parameter of the caller. New module.
-/
import Fl4ProofsA64.P4.AcArchSpecS3b
import Fl4ProofsA64.P4.AcVsExtAssign
import Fl4ProofsA64.P4.AcVsExtOps
import Fl4ProofsA64.P4.AcVcpuInv
import Fl4ProofsA64.P4.AcVcpuRun
import Fl4ProofsA64.P4.AcVcpuCheck
import Fl4ProofsA64.P4.AcUtMach

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64 Fl4AcBase
open Classical

noncomputable section

/-! ## The arms that change no kernel object -/

variable {L : Type} {aag : PASA L}

theorem performSgi_step {σ : State Unit} (hp : PasRefined aag σ) (iv : SgiSignalInvocation) {x : Unit × State Unit}
    (h : x ∈ ((performSgiInvocation iv : SMonad Unit Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  cases iv with
  | sgiSignalGenerate irq target =>
    unfold performSgiInvocation at h
    have mo := doMachineOp_MOnly (fun ms a ms' hh => (MKp.lift _ ms (a, ms') hh)) h
    obtain ⟨i, p, -⟩ := MOnly.step hp mo
    exact ⟨i, p⟩

theorem performSmc_step {σ : State Unit} (hp : PasRefined aag σ) (iv : SmcInvocation) {x : List Data × State Unit}
    (h : x ∈ ((performSmcInvocation iv : SMonad Unit (List Data)) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  cases iv with
  | smcCall args =>
    unfold performSmcInvocation at h
    obtain ⟨y1, hy1, h1⟩ := bind_mem h
    have mo := doMachineOp_MOnly (fun ms a ms' hh =>
      ((MKp.bind (MKp.lift _) fun _ => MKp.gets _ : MKp (doSMC_mop args)) ms (a, ms') hh)) hy1
    obtain ⟨i, p, -⟩ := MOnly.step hp mo
    rcases y1 with ⟨t, s1⟩
    rcases t with ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
    have e := pure_mem h1
    have hs : x.2 = s1 := congrArg Prod.snd e
    rw [hs]
    exact ⟨i, p⟩

theorem performTestAndClearAccessed_step {σ : State Unit} (hp : PasRefined aag σ) (f : ObjRef) {x : List Data × State Unit}
    (h : x ∈ ((performTestAndClearAccessed f : SMonad Unit (List Data)) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have e : x.2 = σ := h.2
  rw [e]
  exact ⟨Integrity.refl _ _, hp⟩

/-- The perform step of S4a's `archPerformInvocation_vs_step`, with the SGI / SMC arms; the spec VCPU invocations
(`performVcpuInvocation`, S4d) are a parameter. -/
theorem archPerformInvocation_step {σ : State Unit} (hp : PasRefined aag σ) (hroot : RootAlignedA σ)
    {inv : ArchInvocation} (hok : VsArchInvOk aag σ inv)
    (hv : ∀ i, inv = .invokeVCPU i → ∀ y ∈ ((performVcpuInvocation i : SMonad Unit (List Data)) σ).1,
      Integrity aag σ y.2 ∧ PasRefined aag y.2)
    {x : Except Unit (List Data) × State Unit} (h : x ∈ ((archPerformInvocation inv : PMonad Unit (List Data)) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have h0 := h
  unfold archPerformInvocation at h
  obtain ⟨a, s', ha, e⟩ := liftE_mem h
  have ex : x.2 = s' := by rw [e]
  cases inv with
  | invokeVCPU i => rw [ex]; exact hv i rfl (a, s') ha
  | invokeSGISignal i => rw [ex]; exact archNoReturn_step (fun y1 hy1 => performSgi_step hp i hy1) ha
  | invokeSMCCall i => rw [ex]; exact performSmc_step hp i ha
  | invokeVSpace _ => exact archPerformInvocation_vs_step hp hroot (by simp [VsInvocation]) hok h0
  | invokePageTable _ => exact archPerformInvocation_vs_step hp hroot (by simp [VsInvocation]) hok h0
  | invokePage _ => exact archPerformInvocation_vs_step hp hroot (by simp [VsInvocation]) hok h0
  | invokeASIDControl _ => exact archPerformInvocation_vs_step hp hroot (by simp [VsInvocation]) hok h0
  | invokeASIDPool _ => exact archPerformInvocation_vs_step hp hroot (by simp [VsInvocation]) hok h0

/-! ## FL4's Ext VSpace invocations -/

/-- The premises of S4c's per-arm steps, per `ExtVSpaceInvocation` constructor. -/
def ExtInvOk (aag : PASA L) (σ : State Unit) : ExtVSpaceInvocation → Prop
  | .map cap slot pte at_ => aag.objAbs slot.1 = aag.subject ∧ CapPolicyOk aag σ slot.1 (.archObjectCap cap) ∧
      aag.objAbs (extSlotObj at_) = aag.subject ∧ MapPre aag σ (extSlotObj at_) pte
  | .pageUnmap _ cap slot => ((∃ p R sz d m, cap = .frameCap p R sz d m) ∨
        (∃ p R sz d m, cap = .ext (.stage2FrameCap p R sz d m))) ∧
      aag.objAbs slot.1 = aag.subject ∧ capsOfState σ slot = some (.archObjectCap cap)
  | .tableUnmap k cap slot => ∃ p t m, cap = .pageTableCap p t m ∧ k ≠ .stage1 ∧ aag.objAbs slot.1 = aag.subject ∧
      capsOfState σ slot = some (.archObjectCap (.pageTableCap p t m)) ∧ isAligned p (ptBits t)
  | .assign asid pool slot => ∃ c : ExtArchCap, aag.objAbs slot.1 = aag.subject ∧
      capsOfState σ slot = some (.archObjectCap (.ext c)) ∧
      CapPolicyOk aag σ slot.1 (.archObjectCap (.ext (c.withMapData (some asid)))) ∧ PoolPreE aag σ pool asid c.objRef
  | .flush _ => True

theorem performExtVSpace_step {σ : State Unit} (hp : PasRefined aag σ) {i : ExtVSpaceInvocation} (hok : ExtInvOk aag σ i)
    {x : List Data × State Unit} (h : x ∈ ((performExtVSpace i : SMonad Unit (List Data)) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  cases i with
  | map cap slot pte at_ =>
    obtain ⟨ho, hpol, hat, hm⟩ := hok
    exact performExtMap_step hp ho hpol hat hm h
  | pageUnmap k cap slot =>
    obtain ⟨hs, ho, hc⟩ := hok
    exact performExtPageUnmap_step hp hs ho hc h
  | tableUnmap k cap slot =>
    obtain ⟨p, t, m, rfl, hk, ho, hc, hal⟩ := hok
    exact performExtTableUnmap_step hp hk ho hc hal h
  | assign asid pool slot =>
    obtain ⟨c, ho, hs, hpol, hm⟩ := hok
    exact performExtAssign_step hp ho hs hpol hm h
  | flush i => exact performExtFlush_step hp i h

/-! ## FL4's VCPU invocations -/

/-- The premises of S4d's per-arm steps, per `Fl4VcpuInvocation` constructor. -/
def VcpuInvOk (aag : PASA L) (σ : State Unit) : Fl4VcpuInvocation → Prop
  | .stateTransfer vc frame _ toFrame _ => aag.objAbs vc = aag.subject ∧ (toFrame = true → WindowOk aag frame)
  | .run vc ct _ _ _ _ _ => aag.objAbs vc = aag.subject ∧ aag.objAbs ct = aag.subject ∧
      ∃ tc, σ.kheap ct = some (.tcb tc) ∧ FreeSt tc.tcbState
  | .setTcb vc t => aag.objAbs vc = aag.subject ∧ aag.objAbs t = aag.subject
  | .readReg vc _ => aag.objAbs vc = aag.subject
  | .writeReg vc _ _ => aag.objAbs vc = aag.subject
  | .injectIrq vc _ _ => aag.objAbs vc = aag.subject
  | .ackVppi vc => aag.objAbs vc = aag.subject

theorem fl4PerformVcpuInv_step {σ : State Unit} (hp : PasRefined aag σ) (hK : FinK σ) {i : Fl4VcpuInvocation}
    (hok : VcpuInvOk aag σ i) {x : List Data × State Unit}
    (h : x ∈ ((fl4PerformVcpuInv i : SMonad Unit (List Data)) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ FinK x.2 := by
  cases i with
  | stateTransfer vc frame mk toFrame vg => exact perform_vcpu_stateTransfer hok.1 mk toFrame vg hok.2 σ hp hK x h
  | run vc ct frame offset inMask outMask vg =>
    obtain ⟨hv, hc, tc, hk, hf⟩ := hok
    exact perform_vcpu_run offset inMask outMask vg hv hc hk hf hp hK x h
  | setTcb vc t => exact perform_vcpu_setTcb hok.1 hok.2 σ hp hK x h
  | readReg vc field => exact perform_vcpu_readReg hok field σ hp hK x h
  | writeReg vc field val => exact perform_vcpu_writeReg hok field val σ hp hK x h
  | injectIrq vc index lr => exact perform_vcpu_injectIrq hok index lr σ hp hK x h
  | ackVppi vc => exact perform_vcpu_ackVppi hok σ hp hK x h

/-! ## The whole arch dispatcher -/

/-- The premises of the arch perform, per `Fl4ArchInvocation` constructor (what the decode facts have to deliver). -/
def Fl4ArchInvOk (aag : PASA L) (σ : State Unit) : Fl4ArchInvocation → Prop
  | .spec i => VsArchInvOk aag σ i
  | .deriveSubframe iv => ∃ srcCap, aag.objAbs iv.src.1 = aag.subject ∧ capsOfState σ iv.src = some srcCap ∧
      (∀ n < iv.dests.length, AuthDerived (.archObjectCap (.frameCap (iv.base + BitVec.ofNat 64 (n * 4096)) iv.rights
        .armSmallPage false none)) srcCap) ∧ ∀ d ∈ iv.dests, aag.objAbs d.1 = aag.subject
  | .testAndClearAccessed _ => True
  | .extVSpace i => ExtInvOk aag σ i
  | .vcpu i => VcpuInvOk aag σ i

/-- **Every arm of `fl4ArchPerformInvocation` keeps `Integrity` and `PasRefined`** (the spec VCPU invocations `hvspec` and the
`FinK` of the perform state `hK` are parameters). -/
theorem fl4ArchPerform_step {σ : State Unit} (hp : PasRefined aag σ) (hroot : RootAlignedA σ)
    {inv : Fl4ArchInvocation} (hK : ∀ i, inv = .vcpu i → FinK σ) (hok : Fl4ArchInvOk aag σ inv)
    (hvspec : ∀ i, inv = .spec (.invokeVCPU i) → ∀ y ∈ ((performVcpuInvocation i : SMonad Unit (List Data)) σ).1,
      Integrity aag σ y.2 ∧ PasRefined aag y.2)
    {x : Except Unit (List Data) × State Unit} (h : x ∈ ((fl4ArchPerformInvocation inv : PMonad Unit (List Data)) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  cases inv with
  | spec i => exact archPerformInvocation_step hp hroot hok (fun j hj => hvspec j (by rw [hj])) h
  | deriveSubframe iv =>
    obtain ⟨srcCap, hs, hsrc, hder, hd⟩ := hok
    obtain ⟨a, s', ha, e⟩ := liftE_mem h
    obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem ha
    have e2 : (a, s') = ([], s1) := pure_mem h2
    have hx : x.2 = s1 := by rw [e]; exact (Prod.mk.inj e2).2
    rw [hx]
    exact performDeriveSubframe_step hp iv hs hsrc hder hd h1
  | testAndClearAccessed f =>
    obtain ⟨a, s', ha, e⟩ := liftE_mem h
    have hx : x.2 = s' := by rw [e]
    rw [hx]
    exact performTestAndClearAccessed_step hp f ha
  | extVSpace i =>
    obtain ⟨a, s', ha, e⟩ := liftE_mem h
    have hx : x.2 = s' := by rw [e]
    rw [hx]
    exact performExtVSpace_step hp hok ha
  | vcpu i =>
    obtain ⟨a, s', ha, e⟩ := liftE_mem h
    have hx : x.2 = s' := by rw [e]
    rw [hx]
    obtain ⟨i1, p1, -⟩ := fl4PerformVcpuInv_step hp (hK i rfl) hok ha
    exact ⟨i1, p1⟩

end

end Fl4ProofsA64.P4
