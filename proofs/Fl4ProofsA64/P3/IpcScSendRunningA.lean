/-
P3 (AArch64): Set the receiver running after a reply push.
-/
import Fl4ProofsA64.P3.IpcScEndpointRefillA
import Fl4ProofsA64.P3.IpcScPopA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- The named state produced by setting the receiver running. -/
def sendPushRunningStateA (σ : State Unit) (d : U64) (x : Tcb) : State Unit :=
  stsAct (updK σ (specPtr d) (.tcb { x with tcbState := .running })) (specPtr d)

theorem sendPushRunningSpecA {σ : State Unit} {d : U64} {x : Tcb}
    (hk : σ.kheap (specPtr d) = some (.tcb x)) :
    setThreadState (Z := Unit) (specPtr d) .running σ = ({((), sendPushRunningStateA σ d x)}, False) :=
  setThreadState_eq .running hk

theorem sendPushRunningHeapA (σ : State Unit) (d : U64) (x : Tcb) :
    (sendPushRunningStateA σ d x).kheap (specPtr d) = some (.tcb { x with tcbState := .running }) := by
  rw [sendPushRunningStateA, stsAct_kheap, updK_kheap, Function.update_self]

theorem sendPushRunningNotQueuedA {σ : State Unit} {d : U64} (x : Tcb) (h : NotQueued σ (specPtr d)) :
    NotQueued (sendPushRunningStateA σ d x) (specPtr d) :=
  NotQueued.sts h (specPtr d) (.tcb { x with tcbState := .running }) (specPtr d)

set_option maxHeartbeats 25000 in
private theorem sendPushSetRunningRawA {s : S} {σ : State Unit} {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {d : U64} (hd : d ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr d) = some (.tcb x))
    (hst : runnable x.tcbState = false ∧ x.tcbState ≠ .idleThreadState)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue)
    (hb : RelIfBoundSc σ (specPtr d)) :
    sched.set_thread_state st s d sched.TS_RUNNING ⦃ s' =>
      let post := stsAct (updK σ (specPtr d) (.tcb { x with tcbState := .running })) (specPtr d)
      SchedSRA st Z m κ s' post ∧ EpStateRel Z.T E R Bf (L.mem s') post ∧
        ReplyStackRelA (L.mem s') R Z.C post (scNameA m) stack ⦄ := by
  unfold sched.set_thread_state
  refine WP.spec_bind (obj.Tcb.set_state.spec s d sched.TS_RUNNING) ?_
  rintro s1 rfl
  obtain ⟨E1, W1, K1⟩ := write_state_rel PE s σ HE hd hk hq .running (by decide) sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl)
  have nIdle : x.tcbState ≠ .idleThreadState := hst.2
  have nb := NoBlockE.updT hk { x with tcbState := .running } (Or.inr (Or.inl ⟨rfl, nIdle, Or.inr hb⟩))
  have H1 := H.stable W1 (fun _ b => endpWriteOffRead H.toSchedSRN P b) (endpSchedStep K1) nb
  have S1 := endpointStackFrameA H.toSchedSRN P PE HE HS W1 K1
  refine WP.spec_mono (schedule_tcb_refinesA H1 d (popStateWords E1)) ?_
  rintro s' ⟨w, H'⟩
  have hHeap := stsAct_kheap (updK σ (specPtr d) (.tcb { x with tcbState := .running })) (specPtr d)
  have F : MFrA (st := st) Z m _ s' _ _ :=
    MFrA.ofParts (w.mono (fun _ eq => eq.symm ▸ swAction H1)) (SKeepA.of_kheap hHeap) (SSzA.of_kheap hHeap)
  have hMem := (KView.stsAct' (updK σ (specPtr d) (.tcb { x with tcbState := .running })) (specPtr d)).2.2.2
  obtain ⟨foot, view⟩ := epFrameOfMcsA H1.toSchedSRN P F hMem
  exact ⟨H', E1.frame PE foot view,
    mcsReplyFrameA H1.toSchedSRN P PE E1 S1 F (fun p y n h => ⟨y, (congrFun hHeap p).trans h, rfl⟩)⟩


theorem sendPushSetRunningA {s : S} {σ : State Unit} {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {d : U64} (hd : d ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr d) = some (.tcb x))
    (hst : runnable x.tcbState = false ∧ x.tcbState ≠ .idleThreadState)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue)
    (hb : RelIfBoundSc σ (specPtr d)) :
    sched.set_thread_state st s d sched.TS_RUNNING ⦃ s' =>
      let post := sendPushRunningStateA σ d x
      SchedSRA st Z m κ s' post ∧ EpStateRel Z.T E R Bf (L.mem s') post ∧
        ReplyStackRelA (L.mem s') R Z.C post (scNameA m) stack ⦄ := by
  dsimp only [sendPushRunningStateA]
  exact sendPushSetRunningRawA H P PE HE HS hd hk hst hq hb


end
end Fl4ProofsA64.P3.Endp
