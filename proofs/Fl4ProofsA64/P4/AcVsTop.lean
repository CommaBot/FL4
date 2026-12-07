/-
P4 (DESIGN.md §9), S4b, AArch64: **the arch-invocation dispatcher over S4a** (l4v `arch_perform_invocation_pas_refined`
for the VSpace-relevant invocations).

`ArchInvOk aag σ inv` collects, per invocation constructor, exactly the facts the S4a steps take (slot owned and holding the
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
  | .pageTableUnmap cap ctSlot => UnmapInvOk aag σ ctSlot cap ∧ isAligned cap.acapObj (ptBits cap.acapPtType)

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
  unfold NonDet.when at h2
  by_cases hc : ptrFromPAddr pstart < ptrFromPAddr pstart + (vend - vstart)
  · rw [if_pos hc] at h2
    have m := doMachineOp_MOnly (doFlush_mkp _ _ _ _ |> fun hk ms a ms' hh => hk ms (a, ms') hh) h2
    have e1 : y1 = (ptrFromPAddr pstart, σ) := pure_mem hy1
    subst e1
    have e2 : y2 = (_, σ) := pure_mem hy2
    subst e2
    obtain ⟨i, p, -⟩ := MOnly.step hp m
    exact ⟨i, p⟩
  · rw [if_neg hc] at h2
    have e1 : y1 = (ptrFromPAddr pstart, σ) := pure_mem hy1
    subst e1
    have e2 : y2 = (_, σ) := pure_mem hy2
    subst e2
    have : x = ((), σ) := h2
    subst this
    exact ⟨Integrity.refl _ _, hp⟩

end

end Fl4ProofsA64.P4
