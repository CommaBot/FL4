/-
P4 (DESIGN.md §9), X2 W4, x86: **the arch invocation arm** (`perform_arch`): every outcome of `fl4ArchDecodeInvocation` at `σ`, performed at the
restart state `σp` (`Carry`), keeps `Integrity ∧ PasRefined`. The arms are S2f's decode-at-σ / perform-at-σp theorems (`AcVsDecTab`, `AcVsDecAsid`,
`AcExtVs`, `AcExtSubframe`); this module picks the arm by the cap kind (`archDecode_kind` gives the decoded invocation's family), and for the
FL4 extension arms (`pml4Flush`, `testAndClearAccessed`: PIV; `deriveSubframe`: its arm).
Premises (`ArchEnvA`, W8/W9): the VSpace facts of `σ` (`VsCapsA`, `VsAligned`, `RootAlignedA`), `[J-asid-inj]` `AsidTabInj`, `AsidAbsClass`, the subject's domain,
`UtValid` of held untyped caps, and `¬ tdxActive` (the TDX arm is unreachable); the `frameBatch` arm is the premise `FrameBatchArm`, proved by `frameBatchArm` (`AcExtFrameBatch`, downstream).
`[X86HwP]`, `[VsMachP]`.
-/
import Fl4Proofs.P4.AcArchKind
import Fl4Proofs.P4.AcExtSubframe
import Fl4Proofs.P4.AcVsDecTab

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ σp : State Unit} {t0 : ObjRef}

/-- The facts of the decode state the arch arms ask. -/
structure ArchEnvA (aag : PASX L) (σ : State Unit) : Prop where
  hv : VsCapsA σ
  hal : VsAligned σ
  hra : RootAlignedA σ
  hinj : AsidTabInj σ
  hfac : AsidAbsClass aag
  hdom : aag.subject ∈ aag.domainAbs σ.curDomain
  hut : ∀ sl dev p n f, capsOfState σ sl = some (.untypedCap dev p n f) → UtValid p n f
  notdx : ¬ σ.archState.x64Plat.tdxActive

/-- The frame-batch arm (proved: `frameBatchArm`): decode at `σ`, perform at a state `σp` that the restart write reaches (`Carry`). -/
def FrameBatchArm (aag : PASX L) (σ σp : State Unit) : Prop :=
  ∀ (t0 : ObjRef), Carry t0 σ σp → σp.curDomain = σ.curDomain → PasRefined aag σp → ∀ (label : Data) (args : List Data) (xs : CapRef) (cte : CslotPtr) (a : ArchCap) (ex : List (Cap × CslotPtr))
    (i : Fl4FrameBatchInvocation) (s' : State Unit), HeldAt aag σ cte (.archObjectCap a) → (∀ c ∈ ex, HeldAt aag σ c.2 c.1) →
    (Except.ok (Fl4ArchInvocation.frameBatch i), s') ∈
      ((fl4ArchDecodeInvocation label args xs cte a ex : SEMonad Unit Fl4ArchInvocation) σ).1 →
    ∀ y ∈ ((fl4ArchPerformInvocation (.frameBatch i) : PMonad Unit (List Data)) σp).1,
      Integrity aag σp y.2 ∧ PasRefined aag y.2

theorem noRet_mem {m : SMonad Unit Unit} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((NonDetE.liftE (archNoReturn m : SMonad Unit (List Data)) : PMonad Unit (List Data)) σp).1) :
    ∃ z ∈ (m σp).1, y.2 = z.2 := by
  obtain ⟨a, s', ha, e⟩ := liftE_mem h
  unfold archNoReturn at ha
  obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem ha
  have e2 := pure_mem h2
  exact ⟨(u, s1), h1, by rw [e]; exact (Prod.mk.inj e2).2⟩

theorem decodeTdx_noOk (hn : ¬ σ.archState.x64Plat.tdxActive) {label : Data} {args : List Data}
    {ex : List (Cap × CslotPtr)} {i : Fl4TdxInvocation} {s' : State Unit}
    (h : (Except.ok i, s') ∈ ((decodeTdxInvocation label args ex : SEMonad Unit Fl4TdxInvocation) σ).1) : False := by
  unfold decodeTdxInvocation at h
  obtain ⟨plat, s1, h1, h2⟩ := bindE_ok h
  obtain ⟨a, s2, ha, e⟩ := liftE_mem h1
  have ha' : (a, s2) = (σ.archState.x64Plat, σ) := ha
  obtain ⟨ea, es2⟩ := Prod.mk.inj ha'
  obtain ⟨ep, es1⟩ := Prod.mk.inj e
  have ep' : plat = a := by simpa using ep
  subst ep'
  subst ea
  rw [es1, es2] at h2
  exact hn (bindE_unless h2).1

/-- The `spec` arm: l4v's arch decoder, then `archPerformInvocation`. -/
theorem perform_archSpec [X86HwP] [VsMachP] (E : ArchEnvA aag σ) (C : Carry t0 σ σp) (hcd : σp.curDomain = σ.curDomain)
    (hp : PasRefined aag σ) (hpp : PasRefined aag σp) {label : Data} {args : List Data} {xs : CapRef} {cte : CslotPtr}
    {a : ArchCap} (hcte : HeldAt aag σ cte (.archObjectCap a)) {ex : List (Cap × CslotPtr)}
    (hx : ∀ c ∈ ex, HeldAt aag σ c.2 c.1) {inv : ArchInvocation} {s' : State Unit}
    (hdec : (Except.ok inv, s') ∈ ((archDecodeInvocation label args xs cte a ex : SEMonad Unit ArchInvocation) σ).1)
    {y : Except Unit (List Data) × State Unit}
    (hperf : y ∈ ((archPerformInvocation inv : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  have K := archDecode_kind a label args xs cte ex σ (Except.ok inv, s') hdec inv rfl
  cases a
  case pageTableCap p md =>
    obtain ⟨j, rfl⟩ := K
    obtain ⟨z, hz, ey⟩ := noRet_mem (show y ∈ ((NonDetE.liftE (archNoReturn (performPageTableInvocation j)) :
      PMonad Unit (List Data)) σp).1 from hperf)
    rw [ey]
    exact pageTable_decode_perform C hpp hp E.hal E.hra E.hv hcte hx hdec rfl hz
  case pageDirectoryCap p md =>
    obtain ⟨j, rfl⟩ := K
    obtain ⟨z, hz, ey⟩ := noRet_mem (show y ∈ ((NonDetE.liftE (archNoReturn (performPageDirectoryInvocation j)) :
      PMonad Unit (List Data)) σp).1 from hperf)
    rw [ey]
    exact pageDirectory_decode_perform C hpp hp E.hal E.hra E.hv hcte hx hdec rfl hz
  case pdPointerTableCap p md =>
    obtain ⟨j, rfl⟩ := K
    obtain ⟨z, hz, ey⟩ := noRet_mem (show y ∈ ((NonDetE.liftE (archNoReturn (performPdptInvocation j)) :
      PMonad Unit (List Data)) σp).1 from hperf)
    rw [ey]
    exact pdpt_decode_perform C hpp hp E.hal E.hra E.hv hcte hx hdec rfl hz
  case pageCap dev p R mt sz md =>
    obtain ⟨j, rfl⟩ := K
    obtain ⟨a', s2, hz, ey⟩ := liftE_mem (show y ∈ ((NonDetE.liftE (performPageInvocation j) :
      PMonad Unit (List Data)) σp).1 from hperf)
    rw [ey]
    by_cases hm : invocationType label = .archInvocationLabel .x64PageMap
    · exact page_map_decode_perform C hpp hp E.hal E.hra E.hv hcte hx hm hdec rfl hz
    · exact page_nomap_decode_perform C hpp hp E.hal E.hra E.hv hcte hm hdec rfl hz
  case asidControlCap =>
    obtain ⟨j, rfl⟩ := K
    obtain ⟨z, hz, ey⟩ := noRet_mem (show y ∈ ((NonDetE.liftE (archNoReturn (performAsidControlInvocation j)) :
      PMonad Unit (List Data)) σp).1 from hperf)
    rw [ey]
    exact asidControl_decode_perform hp hpp hcd hcte hx
      (fun c hc dev p n f e => E.hut c.2 dev p n f (by rw [(hx c hc).cap, e])) E.hdom hdec rfl hz
  case asidPoolCap p base =>
    obtain ⟨j, rfl⟩ := K
    obtain ⟨z, hz, ey⟩ := noRet_mem (show y ∈ ((NonDetE.liftE (archNoReturn (performAsidPoolInvocation j)) :
      PMonad Unit (List Data)) σp).1 from hperf)
    rw [ey]
    exact asidPool_decode_perform C hpp hp hcte hx E.hv E.hinj E.hfac hdec rfl hz
  case ioPortCap f l o =>
    obtain ⟨j, rfl⟩ := K
    obtain ⟨a', s2, hz, ey⟩ := liftE_mem (show y ∈ ((NonDetE.liftE (performIoPortInvocation j) :
      PMonad Unit (List Data)) σp).1 from hperf)
    rw [ey]
    exact performIoPortInvocation_piv j σp hpp (a', s2) hz
  case ioPortControlCap =>
    obtain ⟨j, rfl⟩ := K
    obtain ⟨z, hz, ey⟩ := noRet_mem (show y ∈ ((NonDetE.liftE (archNoReturn (performIoportControlInvocation j)) :
      PMonad Unit (List Data)) σp).1 from hperf)
    rw [ey]
    exact ioPortControl_decode_perform C hpp hp hcte hx hdec rfl hz
  all_goals exact K.elim

/-- **Arch invocation.** -/
theorem perform_arch [X86HwP] [VsMachP] (E : ArchEnvA aag σ) (C : Carry t0 σ σp) (hcd : σp.curDomain = σ.curDomain)
    (hp : PasRefined aag σ) (hpp : PasRefined aag σp) (FB : FrameBatchArm aag σ σp) {label : Data} {args : List Data}
    {xs : CapRef} {cte : CslotPtr} {a : ArchCap} (hcte : HeldAt aag σ cte (.archObjectCap a))
    {ex : List (Cap × CslotPtr)} (hx : ∀ c ∈ ex, HeldAt aag σ c.2 c.1) {inv : Fl4ArchInvocation} {s' : State Unit}
    (hdec : (Except.ok inv, s') ∈ ((fl4ArchDecodeInvocation label args xs cte a ex : SEMonad Unit Fl4ArchInvocation) σ).1)
    {y : Except Unit (List Data) × State Unit}
    (hperf : y ∈ ((fl4ArchPerformInvocation inv : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  have spec : ∀ i, (Except.ok i, s') ∈ ((archDecodeInvocation label args xs cte a ex : SEMonad Unit ArchInvocation) σ).1 →
      inv = .spec i → Integrity aag σp y.2 ∧ PasRefined aag y.2 := fun i hi e => by
    subst e
    exact perform_archSpec E C hcd hp hpp hcte hx hi hperf
  have hdec0 := hdec
  unfold fl4ArchDecodeInvocation at hdec
  cases a
  case pml4Cap p md =>
    try dsimp only at hdec
    by_cases h1 : dataToNat label = fl4Pml4FlushLabel
    · rw [if_pos h1] at hdec
      obtain ⟨i, hi, -⟩ := liftME_ok hdec
      subst hi
      obtain ⟨z, hz, ey⟩ := noRet_mem (show y ∈ ((NonDetE.liftE (archNoReturn (performPml4Flush i)) :
        PMonad Unit (List Data)) σp).1 from hperf)
      rw [ey]
      exact performPml4Flush_piv i σp hpp z hz
    rw [if_neg h1] at hdec
    by_cases h2 : dataToNat label = fl4FrameBatchLabel
    · rw [if_pos h2] at hdec
      obtain ⟨i, hi, -⟩ := liftME_ok hdec
      subst hi
      exact FB _ C hcd hpp label args xs cte _ ex i s' hcte hx hdec0 y hperf
    rw [if_neg h2] at hdec
    obtain ⟨i, hi, hd⟩ := liftME_ok hdec
    exact spec i hd hi
  case pageCap dev p R mt sz md =>
    try dsimp only at hdec
    by_cases h1 : dataToNat label = fl4DeriveSubframeLabel
    · rw [if_pos h1] at hdec
      obtain ⟨i, hi, hd⟩ := liftME_ok hdec
      subst hi
      obtain ⟨z, hz, ey⟩ := noRet_mem (show y ∈ ((NonDetE.liftE (archNoReturn (performDeriveSubframe i)) :
        PMonad Unit (List Data)) σp).1 from hperf)
      rw [ey]
      exact deriveSubframe_decode_perform C hpp hp hcte hx E.hv hd hz
    rw [if_neg h1] at hdec
    by_cases h2 : dataToNat label = fl4TestAndClearLabel
    · rw [if_pos h2] at hdec
      obtain ⟨i, hi, -⟩ := liftME_ok hdec
      subst hi
      obtain ⟨a', s2, hz, ey⟩ := liftE_mem (show y ∈ ((NonDetE.liftE (performTestAndClearAccessed i) :
        PMonad Unit (List Data)) σp).1 from hperf)
      rw [ey]
      exact performTestAndClearAccessed_piv i σp hpp (a', s2) hz
    rw [if_neg h2] at hdec
    obtain ⟨i, hi, hd⟩ := liftME_ok hdec
    exact spec i hd hi
  case tdxControlCap =>
    obtain ⟨i, -, hd⟩ := liftME_ok hdec
    exact (decodeTdx_noOk E.notdx hd).elim
  all_goals
    obtain ⟨i, hi, hd⟩ := liftME_ok hdec
    exact spec i hd hi

section arch
variable {blocking calling donate first : Bool} {label : Data} {args : List Data} {capIndex : CapRef}
  {slot : CslotPtr} {cap : Cap} {ex : List (Cap × CslotPtr)} {buffer : Option ObjRef}
  {r : Except SyscallError Fl4Invocation} {s' : State Unit}
variable (F : ArmFacts aag σ) (LU : LookedUp aag σ slot cap ex)
  (h : (r, s') ∈ ((fl4DecodeInvocation first label args capIndex slot cap ex buffer :
    SEMonad Unit Fl4Invocation) σ).1)
include F LU h

/-- **`DecPost` of an architecture cap** (`ArmRest`): the decoded `fl4ArchDecodeInvocation` outcome, performed at the restart state. -/
theorem decPost_arch [X86HwP] [VsMachP] (E : ArchEnvA aag σ) (FB : ∀ σp, FrameBatchArm aag σ σp) {a : ArchCap}
    (hc : cap = .archObjectCap a) : DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  obtain ⟨inv, eo, hi⟩ := liftME_ok ho
  subst eo
  unfold fl4PerformInvocation at hy
  exact perform_arch E C hcd F.pas hpp (FB σp) LU.cap LU.extra hi hy

end arch

end

end Fl4Proofs.P4
