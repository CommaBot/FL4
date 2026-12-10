/-
P4 (DESIGN.md §9), S1/S2f, AArch64: **`fl4CheckBudget` keeps `SigInv` and `NodesIn` with no sufficient-refill premise** (retires S1's [S] scope).
The budget step is a charge frame (`FrameC`) or, when the time slice ends and a timeout handler waits, the fault IPC of the
current thread (`SgKeep`, `P4/AcIrqSgTmo`). `SgEx` is the disjunction; `fl4EndTimeslice_sg`, `fl4ChargeBudget_sg`,
`fl4CheckBudget_sg` follow the text of S4d's `fl4EndTimeslice_iv`, `fl4ChargeBudget_iv`, `fl4CheckBudget_iv` (`BudP`), and
`fl4CheckBudget_sig` pairs it with their `Integrity`. No [J]/[P]/[W]/[S] premises.
-/
import Fl4ProofsA64.P4.AcIrqSgTmo
import Fl4ProofsA64.P4.AcIrqSignal
import Fl4ProofsA64.P4.AcVcpuBudget

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {S : Set ObjRef} {s s1 s2 : State Unit}

/-- A charge frame, or a fault IPC step of the current thread whose two threads are not blocked on a notification. -/
def SgEx (s s' : State Unit) : Prop := FrameC s s' ∨ ∃ a b, SgKeep a b s s' ∧ SgFree a b s

theorem SgFree.of_frameC {a b : ObjRef} (h : SgFree a b s1) (F : FrameC s s1) : SgFree a b s :=
  fun t tc n ht hk => h t tc n ht (F.fwd hk (by rintro ⟨x, y, e⟩; cases e))

theorem SgEx.fcl (F : FrameC s s1) (h : SgEx s1 s2) : SgEx s s2 :=
  h.elim (fun F2 => Or.inl (F.trans F2)) fun ⟨a, b, k, fr⟩ => Or.inr ⟨a, b, (SgKeep.of_frameC F).trans k, fr.of_frameC F⟩

theorem SgEx.arch (h : SgEx s s1) : s1.archState = s.archState :=
  h.elim (fun F => F.arch) fun ⟨_, _, k, _⟩ => k.arch

theorem SgEx.fcr (h : SgEx s s1) (F : FrameC s1 s2) : SgEx s s2 :=
  h.elim (fun F1 => Or.inl (F1.trans F)) fun ⟨a, b, k, fr⟩ => Or.inr ⟨a, b, k.trans (SgKeep.of_frameC F), fr⟩

/-- `BudP`, the current thread is not blocked on a receive, nor on a notification. -/
def Pst (aag : PASA L) (s : State Unit) : Prop :=
  BudP aag s ∧ NotRecvCur s ∧ ∀ tc, s.kheap s.curThread = some (.tcb tc) → ∀ n, tc.tcbState ≠ .blockedOnNotification n

theorem Pst.fck (h : Pst aag s) (F : FrameC s s1) (c : s1.curThread = s.curThread) : Pst aag s1 :=
  ⟨h.1.fck F c, h.2.1.fck F c, fun tc htc => by
    rw [c] at htc
    exact h.2.2 tc (F.back htc (by rintro ⟨x, y, e⟩; cases e))⟩

private theorem fckS {α : Type} {m : SMonad Unit α} [h1 : IsFC m] [h2 : IsCK m] {y : α × State Unit}
    (h : y ∈ (m s).1) : FrameC s y.2 ∧ y.2.curThread = s.curThread := ⟨h1.fc s y h, h2.ck s y h⟩

private theorem fckV {ts : ThreadState} {ct : ObjRef} {y : Bool × State Unit}
    (h : y ∈ ((match ts with | .ext .runningVM => pure false | _ => isValidTimeoutHandler ct : SMonad Unit Bool) s).1) :
    FrameC s y.2 ∧ y.2.curThread = s.curThread := by
  split at h
  · rw [(Prod.mk.inj (pure_mem h)).2]; exact ⟨FrameC.refl _, rfl⟩
  · exact fckS h

private theorem frameMod (f : State Unit → State Unit) (hf : ∀ s, FrameC s (f s)) {x : Unit × State Unit}
    (h : x ∈ ((NonDet.modify f : SMonad Unit Unit) s).1) : FrameC s x.2 := by
  rw [(Prod.mk.inj h).2]; exact hf s

theorem timeoutSg (h : Pst aag s) (scPtr ct : ObjRef) (hct : ct = s.curThread) {x : Unit × State Unit}
    (hx : x ∈ ((do
      let sc ← getSchedContext scPtr
      fl4HandleTimeout ct (Fault.timeout sc.scBadge) : SMonad Unit Unit) s).1) : SgEx s x.2 := by
  obtain ⟨⟨sc, s1⟩, h1, h2⟩ := bind_mem hx
  obtain ⟨F1, c1⟩ := fckS h1
  obtain ⟨⟨hp, ho, ⟨tc, htc0⟩, hT⟩, hnr, hfr⟩ := h.fck F1 c1
  have e : s1.curThread = ct := c1.trans hct.symm
  obtain ⟨hvh, hw⟩ := hT tc htc0
  have htc : s1.kheap ct = some (.tcb tc) := by rw [← e]; exact htc0
  obtain ⟨b, k, fr⟩ := fl4HandleTimeout_sg aag ⟨htc, hnr tc htc0, hw⟩ (hfr tc htc0) h2
  exact SgEx.fcl F1 (Or.inr ⟨ct, b, k, fr⟩)

theorem queueFC (scPtr ct : ObjRef) : FCOp (do
    let ready ← getScRefillReady scPtr
    let sufficient ← fl4GetScRefillSufficient scPtr 0
    if ready = true ∧ sufficient = true then tcbSchedAction tcbSchedAppend ct else postpone scPtr : SMonad Unit Unit) :=
  FCOp.bind (inferInstance : IsFC (getScRefillReady scPtr : SMonad Unit Bool)).fc fun _ =>
    FCOp.bind (inferInstance : IsFC (fl4GetScRefillSufficient scPtr 0 : SMonad Unit Bool)).fc fun _ =>
      FCOp.ite _ (inferInstance : IsFC (tcbSchedAction tcbSchedAppend ct : SMonad Unit Unit)).fc
        (inferInstance : IsFC (postpone scPtr : SMonad Unit Unit)).fc

theorem fl4EndTimeslice_sg (canTimeout : Bool) (h : Pst aag s) {x : Unit × State Unit}
    (hx : x ∈ ((fl4EndTimeslice canTimeout : SMonad Unit Unit) s).1) : SgEx s x.2 := by
  unfold fl4EndTimeslice at hx
  obtain ⟨⟨scPtr, s1⟩, h1, hx⟩ := bind_mem hx
  obtain ⟨F1, c1⟩ := fckS h1
  obtain ⟨⟨rr, s2⟩, h2, hx⟩ := bind_mem hx
  obtain ⟨F2, c2⟩ := fckS h2
  obtain ⟨⟨ct, s3⟩, h3, hx⟩ := bind_mem hx
  have e3 := Prod.mk.inj (h3 : (ct, s3) = (s2.curThread, s2))
  rw [e3.2] at hx
  obtain ⟨⟨ts, s4⟩, h4, hx⟩ := bind_mem hx
  obtain ⟨F4, c4⟩ := fckS h4
  have tail : ∀ (valid : Bool) (s5 : State Unit), FrameC s s5 → s5.curThread = s.curThread → ct = s5.curThread →
      x ∈ ((if canTimeout = true ∧ ¬rr = true ∧ valid = true then (do
          let sc ← getSchedContext scPtr
          fl4HandleTimeout ct (Fault.timeout sc.scBadge))
        else (do
          let ready ← getScRefillReady scPtr
          let sufficient ← fl4GetScRefillSufficient scPtr 0
          if ready = true ∧ sufficient = true then tcbSchedAction tcbSchedAppend ct else postpone scPtr) : SMonad Unit Unit) s5).1 →
      SgEx s x.2 := by
    intro valid s5 F c hct hx
    split at hx
    · exact SgEx.fcl F (timeoutSg (h.fck F c) scPtr ct hct hx)
    · exact Or.inl (F.trans (queueFC scPtr ct s5 x hx))
  have F24 : FrameC s s4 := F1.trans (F2.trans F4)
  have c24 : s4.curThread = s.curThread := by rw [c4, c2, c1]
  dsimp only at hx
  split at hx
  · obtain ⟨⟨valid, s5⟩, h5, hx⟩ := bind_mem hx
    rw [(Prod.mk.inj (pure_mem h5)).2] at hx
    exact tail _ s4 F24 c24 (e3.1.trans (by rw [c4])) hx
  · obtain ⟨⟨valid, s5⟩, h5, hx⟩ := bind_mem hx
    obtain ⟨F5, c5⟩ := fckS h5
    exact tail _ s5 (F24.trans F5) (by rw [c5, c24]) (e3.1.trans (by rw [c5, c4])) hx

theorem fl4ChargeBudget_sg (consumed : Ticks) (canTimeout : Bool) (hB : BudP aag s) {x : Unit × State Unit}
    (hx : x ∈ ((fl4ChargeBudget consumed canTimeout : SMonad Unit Unit) s).1) : SgEx s x.2 := by
  unfold fl4ChargeBudget at hx
  obtain ⟨⟨csc, s1⟩, h1, hx⟩ := bind_mem hx
  rw [(Prod.mk.inj h1).2] at hx
  obtain ⟨⟨u2, s2⟩, h2, hx⟩ := bind_mem hx
  obtain ⟨F2, c2⟩ := fckS h2
  obtain ⟨⟨u3, s3⟩, h3, hx⟩ := bind_mem hx
  have F3 : FrameC s2 s3 :=
    frameMod (fun s : State Unit => { s with consumedTime := 0 })
      (fun _ => ⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩) h3
  have c3 : s3.curThread = s2.curThread := by rw [(Prod.mk.inj h3).2]
  obtain ⟨⟨ct, s4⟩, h4, hx⟩ := bind_mem hx
  rw [(Prod.mk.inj h4).2] at hx
  obtain ⟨⟨sched, s5⟩, h5, hx⟩ := bind_mem hx
  have e5 := Prod.mk.inj (h5 : (sched, s5) = (schedulable ct s3, s3))
  rw [e5.2] at hx
  have F : FrameC s s3 := F2.trans F3
  have c : s3.curThread = s.curThread := by rw [c3, c2]
  have ect : ct = s3.curThread := (Prod.mk.inj h4).1
  rcases when_memS hx with ⟨hc, hx⟩ | ⟨hc, hx⟩
  · obtain ⟨⟨v6, s6⟩, h6, hx⟩ := bind_mem hx
    have hrun : ∀ tc, s3.kheap s3.curThread = some (.tcb tc) → runnable tc.tcbState = true := fun tc htc => by
      apply schedulable_runnable (t := s3.curThread) _ htc
      rw [← ect, ← e5.1]; exact hc
    have P3 : Pst aag s3 := ⟨hB.fck F c, fun tc htc ep r pl e => by
        have := hrun tc htc; rw [e] at this; simp [runnable] at this,
      fun tc htc n e => by have := hrun tc htc; rw [e] at this; simp [runnable] at this⟩
    have E6 := fl4EndTimeslice_sg canTimeout P3 h6
    obtain ⟨⟨v7, s7⟩, h7, h8⟩ := bind_mem hx
    have F7 := (inferInstance : IsFC (rescheduleRequired : SMonad Unit Unit)).fc _ _ h7
    have F8 := frameMod (fun s : State Unit => { s with reprogramTimer := true })
      (fun _ => ⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩) h8
    exact SgEx.fcl F ((E6.fcr F7).fcr F8)
  · rw [(Prod.mk.inj hx).2]; exact Or.inl F

theorem fl4CheckBudget_sg (hB : BudP aag s) {x : Bool × State Unit}
    (hx : x ∈ ((fl4CheckBudget : SMonad Unit Bool) s).1) : SgEx s x.2 := by
  unfold fl4CheckBudget at hx
  obtain ⟨⟨csc, s1⟩, h1, hx⟩ := bind_mem hx
  rw [(Prod.mk.inj h1).2] at hx
  obtain ⟨⟨consumed, s2⟩, h2, hx⟩ := bind_mem hx
  rw [(Prod.mk.inj h2).2] at hx
  obtain ⟨⟨suff, s3⟩, h3, hx⟩ := bind_mem hx
  obtain ⟨F3, c3⟩ := fckS h3
  split at hx
  · obtain ⟨⟨d, s4⟩, h4, hx⟩ := bind_mem hx
    rw [(Prod.mk.inj h4).2] at hx
    rw [(Prod.mk.inj (pure_mem hx)).2]; exact Or.inl F3
  · obtain ⟨⟨c', s4⟩, h4, hx⟩ := bind_mem hx
    rw [(Prod.mk.inj h4).2] at hx
    obtain ⟨⟨u, s5⟩, h5, hx⟩ := bind_mem hx
    rw [(Prod.mk.inj (pure_mem hx)).2]
    exact SgEx.fcl F3 (fl4ChargeBudget_sg _ true (hB.fck F3 c3) h5)

end

end Fl4ProofsA64.P4
