/-
P4 (DESIGN.md §9), S4b, AArch64: **the arch-invocation dispatcher over S4a** (l4v `arch_perform_invocation_pas_refined`
for the VSpace-relevant invocations).

`VsArchInvOk aag σ inv` collects, per invocation constructor, exactly the facts the S4a steps take (slot owned and holding the
cap, the cap's policy, the table written owned, `MapPre`/`PoolPre`, the MakePool geometry). The decoders (S4b, `AcVsDec*`)
prove it from the decode outputs and `JStage3EntryA`; `archPerformInvocation_vs_step` then gives `Integrity ∧ PasRefined`
for page, page-table, VSpace-flush, ASID-control and ASID-pool invocations (VCPU: S4d; SGI/SMC change no kernel object).
-/
import Fl4ProofsA64.P4.AcVsMake

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- Premises of a map into a table (page or page-table map). -/
def MapInvOk (aag : PASA L) (σ : State Z) (ctSlot : CslotPtr) (cap : ArchCap) (pte : PTE) (slot : ObjRef)
    (level : VmLevel) : Prop :=
  aag.objAbs ctSlot.1 = aag.subject ∧ CapPolicyOk aag σ ctSlot.1 (.archObjectCap cap) ∧
    aag.objAbs (tableBase (levelType level) slot) = aag.subject ∧ MapPre aag σ (tableBase (levelType level) slot) pte

/-- Premises of an unmap (the slot holds the cap). -/
def UnmapInvOk (aag : PASA L) (σ : State Z) (ctSlot : CslotPtr) (cap : ArchCap) : Prop :=
  aag.objAbs ctSlot.1 = aag.subject ∧ capsOfState σ ctSlot = some (.archObjectCap cap)

def PageInvOk (aag : PASA L) (σ : State Z) : PageInvocation → Prop
  | .pageMap cap ctSlot (pte, slot, level) => MapInvOk aag σ ctSlot cap pte slot level
  | .pageUnmap cap ctSlot => UnmapInvOk aag σ ctSlot cap
  | .pageGetAddr _ => True
  | .pageFlush .. => True

def PtInvOk (aag : PASA L) (σ : State Z) : PageTableInvocation → Prop
  | .pageTableMap cap ctSlot pte slot level => MapInvOk aag σ ctSlot cap pte slot level
  | .pageTableUnmap cap ctSlot => UnmapInvOk aag σ ctSlot cap ∧ (cap.acapMapData ≠ none → isAligned cap.acapObj (ptBits cap.acapPtType))

def AsidCtlInvOk (aag : PASA L) (σ : State Z) : AsidControlInvocation → Prop
  | .makePool frame slot parent base => UtGeom frame pageBits ∧
      (∀ x : Word, frame.toNat ≤ x.toNat → x.toNat < frame.toNat + 2 ^ pageBits → aag.objAbs x = aag.subject) ∧
      aag.objAbs parent.1 = aag.subject ∧ aag.objAbs slot.1 = aag.subject ∧
      aag.subject ∈ aag.domainAbs σ.curDomain ∧
      (∀ s : State Z, CapPolicyOk aag s slot.1 (.archObjectCap (.asidPoolCap frame base))) ∧
      (∀ a, a ≠ 0 → asidHighBitsOf a = asidHighBitsOf base → aag.asidAbs a = aag.subject)

def AsidPoolInvOk (aag : PASA L) (σ : State Z) : AsidPoolInvocation → Prop
  | .assign asid poolPtr ctSlot => ∃ acap, aag.objAbs ctSlot.1 = aag.subject ∧
      capsOfState σ ctSlot = some (.archObjectCap acap) ∧ acap.isPageTableCap = true ∧
      CapPolicyOk aag σ ctSlot.1 (.archObjectCap (updateMapData acap (some (asid, 0)))) ∧
      PoolPre aag σ poolPtr asid acap.acapObj

theorem doFlush_mkp (type : FlushType) (a b c : Word) : MKp (doFlush type a b c) := by
  unfold doFlush
  cases type
  · exact MKp.lift _
  · exact MKp.lift _
  · exact MKp.lift _
  · exact MKp.bind (MKp.lift _) fun _ => MKp.bind (MKp.lift _) fun _ => MKp.bind (MKp.lift _) fun _ =>
      MKp.bind (MKp.lift _) fun _ => MKp.lift _

theorem performFlush_step {σ : State Z} (hp : PasRefined aag σ) (type : FlushType) (vstart vend : VSpaceRef)
    (pstart : Paddr) (space : ObjRef) (asid : Asid) {x : Unit × State Z}
    (h : x ∈ ((performFlush type vstart vend pstart space asid : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold performFlush at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e1 := pure_mem hy1
  have e2 := pure_mem hy2
  have hy1s : y1.2 = σ := congrArg Prod.snd e1
  have hy2s : y2.2 = σ := (congrArg Prod.snd e2).trans hy1s
  rw [hy2s] at h2
  unfold NonDet.when at h2
  by_cases hc : y1.1 < y2.1
  · rw [if_pos hc] at h2
    have m := doMachineOp_MOnly (fun ms a ms' hh => doFlush_mkp _ _ _ _ ms (a, ms') hh) h2
    obtain ⟨i, p, -⟩ := MOnly.step hp m
    exact ⟨i, p⟩
  · rw [if_neg hc] at h2
    have : x = ((), σ) := h2
    subst this
    exact ⟨Integrity.refl _ _, hp⟩

theorem archNoReturn_step {σ : State Z} {oper : SMonad Z Unit} {x : List Data × State Z}
    (hop : ∀ y ∈ (oper σ).1, Integrity aag σ y.2 ∧ PasRefined aag y.2)
    (h : x ∈ ((archNoReturn oper : SMonad Z (List Data)) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold archNoReturn at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have : x = ([], y1.2) := h1
  subst this
  exact hop y1 hy1

theorem performPageInvocation_step {σ : State Z} (hp : PasRefined aag σ) (hroot : RootAlignedA σ)
    {iv : PageInvocation} (hok : PageInvOk aag σ iv) {x : List Data × State Z}
    (h : x ∈ ((performPageInvocation iv : SMonad Z (List Data)) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  cases iv with
  | pageMap cap ctSlot ent =>
    obtain ⟨pte, slot, level⟩ := ent
    obtain ⟨ho, hpol, hq, hm⟩ := hok
    unfold performPageInvocation at h
    obtain ⟨y1, hy1, h1⟩ := bind_mem h
    have : x = ([], y1.2) := h1
    subst this
    exact performPgInvMap_step hp cap ctSlot pte slot level ho hpol hq hm hy1
  | pageUnmap cap ctSlot =>
    obtain ⟨ho, hs⟩ := hok
    unfold performPageInvocation at h
    obtain ⟨y1, hy1, h1⟩ := bind_mem h
    have : x = ([], y1.2) := h1
    subst this
    exact performPgInvUnmap_step hp hroot cap ctSlot ho hs hy1
  | pageGetAddr ptr =>
    unfold performPageInvocation at h
    have : x = ([addrFromPPtr ptr], σ) := h
    subst this
    exact ⟨Integrity.refl _ _, hp⟩
  | pageFlush type start «end» pstart space asid =>
    unfold performPageInvocation at h
    obtain ⟨y1, hy1, h1⟩ := bind_mem h
    have : x = ([], y1.2) := h1
    subst this
    exact performFlush_step hp type start «end» pstart space asid hy1

theorem performPageTableInvocation_step {σ : State Z} (hp : PasRefined aag σ) (hroot : RootAlignedA σ)
    {iv : PageTableInvocation} (hok : PtInvOk aag σ iv) {x : Unit × State Z}
    (h : x ∈ ((performPageTableInvocation iv : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  cases iv with
  | pageTableMap cap ctSlot pte slot level =>
    obtain ⟨ho, hpol, hq, hm⟩ := hok
    exact performPtInvMap_step hp cap ctSlot pte slot level ho hpol hq hm h
  | pageTableUnmap cap ctSlot =>
    obtain ⟨⟨ho, hs⟩, hcal⟩ := hok
    exact performPtInvUnmap_step hp hroot cap ctSlot ho hs hcal h

/-- The invocations the dispatcher covers (VCPU is S4d; SGI and SMC change no kernel object). -/
def VsInvocation : ArchInvocation → Prop
  | .invokeVCPU _ => False
  | .invokeSGISignal _ => False
  | .invokeSMCCall _ => False
  | _ => True

def VsArchInvOk (aag : PASA L) (σ : State Z) : ArchInvocation → Prop
  | .invokePage i => PageInvOk aag σ i
  | .invokePageTable i => PtInvOk aag σ i
  | .invokeASIDControl i => AsidCtlInvOk aag σ i
  | .invokeASIDPool i => AsidPoolInvOk aag σ i
  | _ => True

/-- **`archPerformInvocation` keeps `Integrity` and `PasRefined`** for the VSpace-relevant invocations. -/
theorem archPerformInvocation_vs_step {σ : State Z} (hp : PasRefined aag σ) (hroot : RootAlignedA σ)
    {inv : ArchInvocation} (hvs : VsInvocation inv) (hok : VsArchInvOk aag σ inv)
    {x : Except Unit (List Data) × State Z}
    (h : x ∈ ((archPerformInvocation inv : PMonad Z (List Data)) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold archPerformInvocation at h
  obtain ⟨a, s', ha, e⟩ := liftE_mem h
  have ex : x.2 = s' := by rw [e]
  rw [ex]
  have key : ∀ y ∈ ((match inv with
      | .invokeVSpace oper => archNoReturn <| performVspaceInvocation oper
      | .invokePageTable oper => archNoReturn <| performPageTableInvocation oper
      | .invokePage oper => performPageInvocation oper
      | .invokeASIDControl oper => archNoReturn <| performAsidControlInvocation oper
      | .invokeASIDPool oper => archNoReturn <| performAsidPoolInvocation oper
      | .invokeVCPU oper => performVcpuInvocation oper
      | .invokeSGISignal oper => archNoReturn <| performSgiInvocation oper
      | .invokeSMCCall oper => performSmcInvocation oper : SMonad Z (List Data)) σ).1,
      Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
    intro y hy
    cases inv with
    | invokeVSpace i =>
      cases i with
      | vspaceNothing =>
        refine archNoReturn_step (fun y1 hy1 => ?_) hy
        have : y1 = ((), σ) := hy1
        subst this
        exact ⟨Integrity.refl _ _, hp⟩
      | vspaceFlush type start «end» pstart space asid =>
        exact archNoReturn_step (oper := performVspaceInvocation (.vspaceFlush type start «end» pstart space asid))
          (fun y1 hy1 => performFlush_step hp type start «end» pstart space asid hy1) hy
    | invokePageTable i =>
      exact archNoReturn_step (fun y1 hy1 => performPageTableInvocation_step hp hroot hok hy1) hy
    | invokePage i => exact performPageInvocation_step hp hroot hok hy
    | invokeASIDControl i =>
      cases i with
      | makePool frame slot parent base =>
        obtain ⟨hg, hreg, hpar, hsl, hdom, hpol, hrange⟩ := hok
        exact archNoReturn_step (fun y1 hy1 =>
          performAsidControlInvocation_makePool_step hp frame slot parent base hg hreg hpar hsl hdom hpol hrange hy1) hy
    | invokeASIDPool i =>
      cases i with
      | assign asid poolPtr ctSlot =>
        obtain ⟨acap, ho, hs, hpc, hpol, hm⟩ := hok
        exact archNoReturn_step (fun y1 hy1 =>
          performAsidPoolInvocation_assign_step hp asid poolPtr ctSlot acap ho hs hpc hpol hm hy1) hy
    | invokeVCPU i => exact hvs.elim
    | invokeSGISignal i => exact hvs.elim
    | invokeSMCCall i => exact hvs.elim
  exact key (a, s') ha

end

end Fl4ProofsA64.P4
