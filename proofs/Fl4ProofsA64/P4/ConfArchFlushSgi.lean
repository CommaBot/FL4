/-
P4 (DESIGN.md §9), confidentiality **C8-A3, stage S1a: the flush invocations and the SGI invocation** (l4v `perform_flush_reads_respects`,
`perform_sgi_invocation_reads_respects`).

Every machine operation here (cache maintenance, barriers, `sendSGI`) only changes the opaque `machineStateRest`, which no equivalence
compares. **Model boundary:** the delivery of a software-generated interrupt to another core is not modelled, so nothing here speaks about
what the target core observes. No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfArchPgMap
import Fl4ProofsA64.P4.AcUtMach

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- A machine operation that only changes the opaque rest. -/
def RestOp (m : MachineMonad Unit) : Prop :=
  ∀ (ms : MachineState) (x : Unit × MachineState), x ∈ (m ms).1 → ∃ mr, x.2 = { ms with machineStateRest := mr }

theorem RestOp.lift (f : MachineRestMonad Unit) : RestOp (machineOpLift f) := fun _ _ h => machineOpLift_rest f h

theorem RestOp.bind {m n : MachineMonad Unit} (hm : RestOp m) (hn : RestOp n) : RestOp (m >>= fun _ => n) := fun ms x hx => by
  obtain ⟨y, hy, h2⟩ := nbind_mem hx
  obtain ⟨a, ea⟩ := hm ms y hy
  obtain ⟨b, eb⟩ := hn y.2 x h2
  exact ⟨b, by rw [eb, ea]⟩

theorem doMachineOp_restOp_rr (aag : PASA L) (l : L) {m : MachineMonad Unit} (hm : RestOp m) :
    ReadsRespects aag l (fun _ : State DetExt => True) (doMachineOp m : SMonad DetExt Unit) := by
  intro s t hI hA _ _ x hx y hy
  obtain ⟨ms, hs, hz⟩ := doMachineOp_mem hx
  obtain ⟨ms', hs', hz'⟩ := doMachineOp_mem hy
  obtain ⟨a, ea⟩ := hm _ _ hz
  obtain ⟨b, eb⟩ := hm _ _ hz'
  dsimp only at ea eb
  refine ⟨rfl, ?_⟩
  rw [hs, hs', ea, eb]
  exact ⟨hI.restSet a b, hA.restSet a b⟩

theorem doFlush_restOp (type : FlushType) (a b c : Word) : RestOp (doFlush type a b c) := by
  unfold doFlush
  cases type
  · exact RestOp.lift _
  · exact RestOp.lift _
  · exact RestOp.lift _
  · exact (RestOp.lift _).bind ((RestOp.lift _).bind ((RestOp.lift _).bind ((RestOp.lift _).bind (RestOp.lift _))))

theorem whenFlush_rr (aag : PASA L) (l : L) {m : MachineMonad Unit} (hm : RestOp m) (c : Prop) [Decidable c] :
    ReadsRespects aag l (fun _ : State DetExt => True) (NonDet.when c (doMachineOp m) : SMonad DetExt Unit) := by
  intro s t hI hA _ _ x hx y hy
  unfold NonDet.when at hx hy
  by_cases h : c
  · rw [if_pos h] at hx hy
    exact doMachineOp_restOp_rr aag l hm s t hI hA trivial trivial x hx y hy
  · rw [if_neg h] at hx hy
    rw [pure_mem hx, pure_mem hy]
    exact ⟨rfl, hI, hA⟩

/-- **`performFlush`**: the branch depends on the arguments only. -/
theorem performFlush_rr (aag : PASA L) (l : L) (type : FlushType) (vstart vend : VSpaceRef) (pstart : Paddr) (space : ObjRef)
    (asid : Asid) :
    ReadsRespects aag l (fun _ : State DetExt => True) (performFlush type vstart vend pstart space asid : SMonad DetExt Unit) := by
  intro s t hI hA _ _ x hx y hy
  unfold performFlush at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨z2, hz2, g2⟩ := bind_mem g1
  have e1 := pure_mem hy1
  have f1 := pure_mem hz1
  have e2 := pure_mem hy2
  have f2 := pure_mem hz2
  have a1 : z1.1 = y1.1 := (congrArg Prod.fst f1).trans (congrArg Prod.fst e1).symm
  have a2 : z2.1 = y2.1 := by
    rw [show z2.1 = z1.1 + (vend - vstart) from congrArg Prod.fst f2, a1]
    exact (congrArg Prod.fst e2).symm
  have ys : y2.2 = s := (congrArg Prod.snd e2).trans (congrArg Prod.snd e1)
  have zs : z2.2 = t := (congrArg Prod.snd f2).trans (congrArg Prod.snd f1)
  rw [ys] at h2
  rw [zs, a1, a2] at g2
  exact whenFlush_rr aag l (doFlush_restOp _ _ _ _) _ s t hI hA trivial trivial x h2 y g2

/-- **The VSpace invocation** (`vspaceNothing` and the flush). -/
theorem performVspaceInvocation_rr (aag : PASA L) (l : L) (iv : VSpaceInvocation) :
    ReadsRespects aag l (fun _ : State DetExt => True) (performVspaceInvocation iv : SMonad DetExt Unit) := by
  cases iv with
  | vspaceNothing =>
    intro s t hI hA _ _ x hx y hy
    have e : x = ((), s) := hx
    have f : y = ((), t) := hy
    rw [e, f]; exact ⟨rfl, hI, hA⟩
  | vspaceFlush type a b c d e => exact performFlush_rr aag l type a b c d e

/-- **The page flush** arm of the page invocation. -/
theorem performPageFlush_rr (aag : PASA L) (l : L) (type : FlushType) (vstart vend : VSpaceRef) (pstart : Paddr) (space : ObjRef)
    (asid : Asid) :
    ReadsRespects aag l (fun _ : State DetExt => True)
      (performPageInvocation (.pageFlush type vstart vend pstart space asid) : SMonad DetExt (List Data)) := by
  intro s t hI hA _ _ x hx y hy
  unfold performPageInvocation at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  obtain ⟨-, a, b⟩ := performFlush_rr aag l _ _ _ _ _ _ s t hI hA trivial trivial y1 hy1 z1 hz1
  rw [pure_mem h1, pure_mem g1]
  exact ⟨rfl, a, b⟩

/-- **The SGI invocation.** -/
theorem performSgiInvocation_rr (aag : PASA L) (l : L) (iv : SgiSignalInvocation) :
    ReadsRespects aag l (fun _ : State DetExt => True) (performSgiInvocation iv : SMonad DetExt Unit) := by
  cases iv with
  | sgiSignalGenerate irq target => exact doMachineOp_restOp_rr aag l (RestOp.lift _)

end

end Fl4ProofsA64.P4
