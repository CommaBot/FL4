/-
P4 (DESIGN.md §9), confidentiality **C10-D1c, `ConfWitDecBridge`: the decode bridges' premises hold together**.

The state `wdb_S` is P3's rich entry world (`rich_jStage3EntryA`), lifted to `DetExt`. Its root CNode holds an unmapped large frame cap
(slot 58), a VCPU cap (59) and a thread cap (63). Four decodes succeed and each bridge gives its arm's precondition there:
Frame unmap (`c7Pre_of_archDecode`), Frame GetAddress (`c8Pre_of_archDecode`), VCPU ReadRegister and VCPU `setTCB`
(`adv_c9Pre_of_archDecode`). `ArchEntryA (trunc wdb_S)` is instantiated, not assumed.

**Scope.** The policy `wdb_aag` has a single label (every edge allowed). It satisfies `PolicyWfNI`, so this shows only that the bridges'
premises are jointly satisfiable; it shows no isolation between two domains. The frame cap is unmapped, so the mapped-frame half of the
`pageUnmap` precondition is empty here. No decode is run through `callKernel`.
Premises: those of the P3 world (**[P]** `numNodes = 1`, `s2IpaBits = 40`; `MIN_BUDGET ≤ sl`, `r` the global page table, any `Arch Unit`),
and **[P]** `SmcOne` (the `c8Pre` bridge asks it for every arm; not shown satisfiable here). No [J]/[W].
-/
import Fl4ProofsA64.P4.ConfArchDecVcpu
import Fl4ProofsA64.P3.A64WitRichStage3A
import Fl4ProofsA64.P3.CnodeFrontA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3 Fl4ProofsA64.P3.Wit
open Fl4SpecA64 Fl4AcBase
open Classical

noncomputable section

/-- One label, every edge. -/
def wdb_aag : PASA Unit :=
  { objAbs := fun _ => (), asidAbs := fun _ => (), irqAbs := fun _ => (), policy := Set.univ, subject := (), mayActivate := True,
    mayEditReadyQueues := True, maySendIrqs := True, mayFireTimers := True, mayChangeDomains := True, domainAbs := fun _ => {()},
    replyGrantLabels := Set.univ }

theorem wdb_wfNI : PolicyWfNI wdb_aag where
  wfAll := fun _ _ => by simp [PAS.PolicyWf, wdb_aag]
  distinct := fun _ => ⟨(), rfl⟩
  schedMutual := by simp [SchedMutual, wdb_aag]

theorem wdb_refined (σ : State DetExt) : PasRefined wdb_aag σ where
  wf := by simp [PAS.PolicyWf, wdb_aag]
  irqMap := fun _ => rfl
  domMap := fun _ _ _ => rfl
  replyCapLabel := fun _ _ _ _ => rfl
  replyGrantLabel := fun _ _ _ _ _ => Set.mem_univ _
  recvReplyLabel := fun _ _ _ _ _ _ _ => rfl
  objs := fun _ _ _ _ => Set.mem_univ _
  asids := fun _ _ _ _ => Set.mem_univ _
  irqs := fun _ _ _ _ => Set.mem_univ _

variable (now mt sl : U64) (uw : U64 → U64)

/-- The rich entry world at `DetExt`. -/
def wdb_S : State DetExt := State.mk (richSUA KB IB 1 now mt sl uw).toAbstractState default

/-- Slot `i` of the root CNode. -/
def wdb_slot (i : Nat) : CslotPtr := (specPtr (bwv RRb), bitsOfA i 13)

def wdb_frame : ArchCap :=
  .frameCap (specPtr (bwv FRn)) (vmRightsOfA 3#u64) (frameSizeOfA .Large) false none

def wdb_vcpu : ObjRef := specPtr (bwv VBn)
def wdb_tcb : ObjRef := specPtr (bwv TVn)

theorem wdb_held {i : Nat} {c : Cap} (hc : absCapA (rcapOf 1 (i % 2 ^ 13)) = c) :
    HeldAt wdb_aag (trunc (wdb_S now mt sl uw)) (wdb_slot i) c := by
  have hk : (trunc (wdb_S now mt sl uw)).kheap (specPtr (bwv RRb)) = some (.cnode 13 (richCsA 1)) := richK_rr
  refine ⟨Or.inr ⟨13, richCsA 1, hk, ?_⟩, rfl, ?_⟩
  · ext l
    show richCsA 1 l ≠ none ↔ l.length = 13
    unfold richCsA
    split <;> simp [*]
  · unfold capsOfState wdb_slot
    rw [hk]
    show richCsA 1 (bitsOfA i 13) = some c
    unfold richCsA
    rw [if_pos (bitsOfA_length _ _), blvA_bitsOfA, hc]

theorem wdb_heldFrame : HeldAt wdb_aag (trunc (wdb_S now mt sl uw)) (wdb_slot 58) (.archObjectCap wdb_frame) :=
  wdb_held now mt sl uw (by simp [rcapOf, newC, absCapA, absFrameE, mapDataA, wdb_frame])

theorem wdb_heldVcpu : HeldAt wdb_aag (trunc (wdb_S now mt sl uw)) (wdb_slot 59) (.archObjectCap (.vcpuCap wdb_vcpu)) :=
  wdb_held now mt sl uw (by simp [rcapOf, vcC, absCapA, wdb_vcpu])

theorem wdb_heldTcb : HeldAt wdb_aag (trunc (wdb_S now mt sl uw)) (wdb_slot 63) (.threadCap wdb_tcb) :=
  wdb_held now mt sl uw (by simp [rcapOf, tvC, absCapA, wdb_tcb])

theorem wdb_entry (ar : machine.Arch Unit) (r : U64) (h1 : fl4A64Platform.numNodes = 1) (hsl : MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = armGlobalPtPtr) (hI : fl4A64Platform.s2IpaBits = 40) : ArchEntryA (trunc (wdb_S now mt sl uw)) := by
  have X := rich_jStage3EntryA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) ar 40#u64 h1 hsl hr hI rfl
  exact ⟨_, _, inferInstance, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, X⟩

/-- The message label of an architecture invocation. -/
def wdb_label (l : ArchInvocationLabel) : Data := BitVec.ofNat 64 (InvocationLabel.archInvocationLabel l).fromEnum

theorem wdb_type (l : ArchInvocationLabel) : invocationType (wdb_label l) = .archInvocationLabel l :=
  invocationType_fromEnumA _

/-- The decode of `l` through the cap `c` in slot `i` returns `inv` at `wdb_S`. -/
def wdb_Dec (l : ArchInvocationLabel) (args : List Data) (i : Nat) (c : ArchCap) (ex : List (Cap × CslotPtr))
    (inv : ArchInvocation) : Prop :=
  (Except.ok inv, wdb_S now mt sl uw) ∈ ((archDecodeInvocation (wdb_label l) args default (wdb_slot i) c ex :
    SEMonad DetExt ArchInvocation) (wdb_S now mt sl uw)).1

theorem wdb_decUnmap : wdb_Dec now mt sl uw .armPageUnmap [] 58 wdb_frame []
    (.invokePage (.pageUnmap wdb_frame (wdb_slot 58))) := by
  unfold wdb_Dec archDecodeInvocation wdb_frame
  dsimp only
  unfold decodeFrameInvocation
  rw [wdb_type, if_neg (by simp), if_pos rfl]
  exact rfl

theorem wdb_decAddr : wdb_Dec now mt sl uw .armPageGetAddress [] 58 wdb_frame []
    (.invokePage (.pageGetAddr wdb_frame.acapObj)) := by
  unfold wdb_Dec archDecodeInvocation wdb_frame
  dsimp only
  unfold decodeFrameInvocation
  rw [wdb_type, if_neg (by simp), if_neg (by simp), if_pos rfl]
  exact rfl

theorem wdb_decRead : wdb_Dec now mt sl uw .armVCPUReadReg [0] 59 (.vcpuCap wdb_vcpu) []
    (.invokeVCPU (.vcpuReadRegister wdb_vcpu (VCPUReg.toEnum (unat (0 : Word))))) := by
  unfold wdb_Dec archDecodeInvocation
  dsimp only
  unfold decodeVcpuInvocation
  dsimp only
  rw [wdb_type]
  dsimp only
  unfold decodeVcpuReadRegister
  dsimp only
  rw [if_neg (by simp [unat])]
  exact rfl

theorem wdb_decSet : wdb_Dec now mt sl uw .armVCPUSetTCB [] 59 (.vcpuCap wdb_vcpu) [(.threadCap wdb_tcb, wdb_slot 63)]
    (.invokeVCPU (.vcpuSetTCB wdb_vcpu wdb_tcb)) := by
  unfold wdb_Dec archDecodeInvocation
  dsimp only
  unfold decodeVcpuInvocation
  dsimp only
  rw [wdb_type]
  exact rfl

/-- **The decode bridges' premises are jointly satisfiable**: four decodes succeed at one state and each arm's precondition holds. -/
theorem wdb_joint_witness (ar : machine.Arch Unit) (r : U64) (h1 : fl4A64Platform.numNodes = 1) (hsl : MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = armGlobalPtPtr) (hI : fl4A64Platform.s2IpaBits = 40)
    (smcR : EightTuple Word → EightTuple Word) (hsmc : ∀ args, SmcOne smcR args (wdb_S now mt sl uw)) :
    let σ := wdb_S now mt sl uw
    let st := σ.interruptStates irqVTimerEvent
    let n := σ.archState.armGicvcpuNumlistregs
    PolicyWfNI wdb_aag ∧ PasRefined wdb_aag σ ∧ ArchEntryA (trunc σ) ∧
    (wdb_Dec now mt sl uw .armPageUnmap [] 58 wdb_frame [] (.invokePage (.pageUnmap wdb_frame (wdb_slot 58))) ∧
      ∃ P, c7Pre wdb_aag () (.invokeArchObject (.invokePage (.pageUnmap wdb_frame (wdb_slot 58)))) = some P ∧ P σ) ∧
    (wdb_Dec now mt sl uw .armPageGetAddress [] 58 wdb_frame [] (.invokePage (.pageGetAddr wdb_frame.acapObj)) ∧
      ∃ P, c8Pre smcR (.invokeArchObject (.invokePage (.pageGetAddr wdb_frame.acapObj))) = some P ∧ P σ) ∧
    (wdb_Dec now mt sl uw .armVCPUReadReg [0] 59 (.vcpuCap wdb_vcpu) []
        (.invokeVCPU (.vcpuReadRegister wdb_vcpu (VCPUReg.toEnum (unat (0 : Word))))) ∧
      ∃ P, c9Pre wdb_aag st n none (.invokeArchObject (.invokeVCPU (.vcpuReadRegister wdb_vcpu (VCPUReg.toEnum (unat (0 : Word))))))
        = some P ∧ P σ) ∧
    (wdb_Dec now mt sl uw .armVCPUSetTCB [] 59 (.vcpuCap wdb_vcpu) [(.threadCap wdb_tcb, wdb_slot 63)]
        (.invokeVCPU (.vcpuSetTCB wdb_vcpu wdb_tcb)) ∧
      ∃ P, c9Pre wdb_aag st n none (.invokeArchObject (.invokeVCPU (.vcpuSetTCB wdb_vcpu wdb_tcb))) = some P ∧ P σ) := by
  intro σ st n
  have E := wdb_entry now mt sl uw ar r h1 hsl hr hI
  have hp := wdb_refined σ
  have noex : ∀ c ∈ ([] : List (Cap × CslotPtr)), HeldAt wdb_aag (trunc σ) c.2 c.1 := fun _ h => by cases h
  have tex : ∀ c ∈ [((.threadCap wdb_tcb : Cap), wdb_slot 63)], HeldAt wdb_aag (trunc σ) c.2 c.1 := fun c h => by
    obtain rfl := List.mem_singleton.1 h
    exact wdb_heldTcb now mt sl uw
  have du := wdb_decUnmap now mt sl uw
  have da := wdb_decAddr now mt sl uw
  have dr := wdb_decRead now mt sl uw
  have ds := wdb_decSet now mt sl uw
  refine ⟨wdb_wfNI, hp, E, ⟨du, _, rfl, ?_⟩, ⟨da, _, rfl, ?_⟩, ⟨dr, _, rfl, ?_⟩, ⟨ds, _, rfl, ?_⟩⟩
  · exact c7Pre_of_archDecode () E hI wdb_wfNI hp rfl (cap := wdb_frame) trivial (wdb_heldFrame now mt sl uw) noex du rfl
  · exact c8Pre_of_archDecode hsmc (i := .invokePage (.pageGetAddr wdb_frame.acapObj)) rfl
  · exact adv_c9Pre_of_archDecode E hp (wdb_heldVcpu now mt sl uw) noex dr rfl rfl rfl
  · exact adv_c9Pre_of_archDecode E hp (wdb_heldVcpu now mt sl uw) tex ds rfl rfl rfl

end

end Fl4ProofsA64.P4
