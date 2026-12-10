/-
P4 (DESIGN.md §9), S1b, AArch64: **the receive-blocked bound-thread branch of `sendSignal`** (`wakeBranch`), with the woken
thread `p` deferred (S3a `SendK`): `cancelIpc` (`SendK.cancelBound`), `setThreadState .running`, the badge register write
(`SendK.xfer`), `maybeDonateSc` (`SendK.maybeDonateWake`), then scheduler/refill steps (`IsFC`). The result: every other object
is kept or a scheduling context stays one (`KK`), and `p`'s final TCB is `tc` with state `running`, registers and context
`osc` changed. No premises.
-/
import Fl4ProofsA64.P4.AcSignalBound2

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L} {σ0 σ : State Z} {p : ObjRef}

/-- What `sendSignal` does after the waiter's `maybeDonateSc`. -/
def wakeTail (t : ObjRef) : SMonad Z Unit := do
  let sched ← NonDet.gets (schedulable t)
  NonDet.when sched <| possibleSwitchTo t
  let scopt ← getTcbObjRef Tcb.tcbSchedContext t
  ifSporadicCurScTestRefillUnblockCheck scopt

/-- `sendSignal`'s branch for an idle notification whose bound thread `t` is receive-blocked (l4v `send_signal`). -/
def wakeBranch (t n : ObjRef) (badge : Badge) : SMonad Z Unit := do
  cancelIpc t
  setThreadState t .running
  asUser t <| setRegister badge_register badge
  maybeDonateSc t n
  wakeTail t

instance (t : ObjRef) : IsFC (wakeTail (Z := Z) t) := by unfold wakeTail; infer_instance

/-- **The branch with `p` deferred.** -/
theorem SendK.wakeBound (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p ∅ σ) {e n : ObjRef} {rr : Option ObjRef}
    {pl : ReceiverPayload} {tc : Tcb} (htc : σ.kheap p = some (.tcb tc))
    (hst : tc.tcbState = .blockedOnReceive e rr pl)
    (hnot : (aag.subject, .notify, aag.objAbs n) ∈ aag.policy)
    (hn : (aag.objAbs p, .receive, aag.objAbs n) ∈ aag.policy)
    (he : (aag.objAbs p, .receive, aag.objAbs e) ∈ aag.policy)
    (hrl : ∀ r, rr = some r → aag.objAbs r = aag.objAbs p) (badge : Badge)
    {x : Unit × State Z} (h : x ∈ ((wakeBranch p n badge : SMonad Z Unit) σ).1) :
    e ≠ p ∧ (∃ oe, σ.kheap e = some (.endpoint oe)) ∧ SendK aag σ0 p ∅ x.2 ∧ ∃ a' osc, (a' = tc.tcbArch ∨ ∃ regs, a' = setRegs tc.tcbArch regs) ∧
      (osc = tc.tcbSchedContext ∨ (tc.tcbSchedContext = none ∧ ∃ sc, osc = some sc ∧ (aag.objAbs n, .sigDonate, aag.objAbs sc) ∈ aag.policy)) ∧
      x.2.kheap p = some (.tcb { tc with tcbFault := none, tcbState := .running, tcbArch := a', tcbSchedContext := osc }) ∧
      (∀ q, q ≠ p → q ≠ e → (∀ r, rr = some r → q ≠ r) → KK (σ.kheap q) (x.2.kheap q)) ∧
      (∃ ne, x.2.kheap e = some (.endpoint ne)) ∧
      (∀ r, rr = some r → ∃ ro, σ.kheap r = some (.reply ro) ∧ x.2.kheap r = some (.reply { ro with replyTcb := none })) := by
  unfold wakeBranch at h
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨hep, hoe, k1, ht1, hne1, hee, hrp⟩ := k.cancelBound (hnotS := rfl) hm htc hst hnot hn he hrl h1
  obtain ⟨⟨u2, s2⟩, h2a, h3⟩ := bind_mem h2
  obtain ⟨t2, ht2, k2, f2⟩ := k1.setState hm (q := p) (st := .running) rfl h2a (fun hq => absurd rfl hq)
  rw [ht1] at ht2
  cases Option.some.inj ht2 |> KernelObject.tcb.inj
  have hp2 : s2.kheap p = some (.tcb { { tc with tcbFault := none, tcbState := .inactive } with tcbState := .running }) :=
    f2.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)
  obtain ⟨⟨u3, s3⟩, h3a, h4⟩ := bind_mem h3
  have X := asUser_setRegister_xfer (B := ∅) p h3a
  have k3 := k2.xfer hm X
  have p3 : ∃ a', (a' = tc.tcbArch ∨ ∃ regs, a' = setRegs tc.tcbArch regs) ∧
      s3.kheap p = some (.tcb { tc with tcbFault := none, tcbState := .running, tcbArch := a' }) ∧
      ∀ q, q ≠ p → s3.kheap q = s2.kheap q := by
    rcases X.heap with e3 | ⟨t3, regs, ht3, e3⟩
    · exact ⟨tc.tcbArch, Or.inl rfl, by rw [e3, hp2], fun q _ => by rw [e3]⟩
    · rw [hp2] at ht3
      cases Option.some.inj ht3 |> KernelObject.tcb.inj
      exact ⟨_, Or.inr ⟨regs, rfl⟩, by rw [e3, Function.update_self], fun q hq => by rw [e3, Function.update_of_ne hq]⟩
  obtain ⟨a', ha', hp3, hq3⟩ := p3
  obtain ⟨⟨u4, s4⟩, h4a, h5⟩ := bind_mem h4
  obtain ⟨k4, osc, hp4, hosc, sc0, hq4, hkk⟩ := k3.maybeDonateWake hm hn hnot hp3 h4a
  have f := (inferInstance : IsFC (wakeTail (Z := Z) p)).fc _ _ h5
  have K : ∀ q, q ≠ p → KK (s1.kheap q) (x.2.kheap q) := fun q hq => by
    have n2 : NE (s1.kheap q) (s2.kheap q) := by
      have := f2.kheap q
      rwa [updHeap_ne hq] at this
    have kk12 : KK (s1.kheap q) (s3.kheap q) := by
      rw [hq3 q hq]; exact n2.kk
    by_cases hs : q = sc0
    · subst hs
      exact (kk12.trans hkk).trans (NE.ofFrame f q).kk
    · exact (kk12.trans (hq4 q hq hs).kk).trans (NE.ofFrame f q).kk
  refine ⟨hep, hoe, k4.fc hm f, a', osc, ha', hosc, f.keep_obj hp4 (fun _ _ e => by cases e), fun q hq he' hr => ?_, ?_, ?_⟩
  · exact (hne1 q hq he' hr).kk.trans (K q hq)
  · obtain ⟨ne, hne⟩ := hee
    exact ⟨ne, (KK.keep (K e hep) (fun s m => by rw [hne]; simp)).trans hne⟩
  · intro r hr
    obtain ⟨ro, hro, hro1⟩ := hrp r hr
    have hrp' : r ≠ p := by
      intro e'
      rw [e', ht1] at hro1
      cases hro1
    exact ⟨ro, hro, (KK.keep (K r hrp') (fun s m => by rw [hro1]; simp)).trans hro1⟩

end

end Fl4ProofsA64.P4
