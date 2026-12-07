/-
P4 (DESIGN.md §9), S1b, AArch64: **the receive-blocked bound-thread branch of `sendSignal` is an `Integrity` step** that keeps
the signal invariant with `BoundShape` in place of `NotRecvBound`. `BoundShape` is local: a thread bound to a notification
carries the link back (no IPC invariant). The woken thread's net effect is one S0 `tcbBoundWake` step (`boundWake_chain`; registers, `running`, fault reset, the context `osc`).
No premises.
-/
import Fl4ProofsA64.P4.AcSignalBound3
import Fl4ProofsA64.P4.AcSignal3

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L} {S : Set ObjRef}

/-- Objects that the wake branch only keeps (not a scheduling context, endpoint or Reply). -/
def PlainKo (ko : KernelObject) : Prop :=
  (∀ s m, ko ≠ .schedContext s m) ∧ (∀ z, ko ≠ .endpoint z) ∧ (∀ z, ko ≠ .reply z)

theorem PlainKo.tcb (u : Tcb) : PlainKo (.tcb u) := by
  refine ⟨fun s m e => ?_, fun z e => ?_, fun z e => ?_⟩ <;> cases e

theorem PlainKo.ntfn (u : Notification) : PlainKo (.notification u) := by
  refine ⟨fun s m e => ?_, fun z e => ?_, fun z e => ?_⟩ <;> cases e

/-- The woken bound thread's net effect as an `IntegrityObj` chain (proved by `boundWake_chain`). -/
def BoundWakeChain (aag : PASA L) (n t : ObjRef) : Prop :=
  ∀ (tc : Tcb) e rr pl, tc.tcbState = .blockedOnReceive e rr pl → tc.tcbBoundNotification = some n →
      (aag.subject, .notify, aag.objAbs n) ∈ aag.policy → (aag.objAbs t, .receive, aag.objAbs n) ∈ aag.policy → ∀ a' osc,
      (a' = tc.tcbArch ∨ ∃ regs, a' = setRegs tc.tcbArch regs) →
      (osc = tc.tcbSchedContext ∨ (tc.tcbSchedContext = none ∧ ∃ sc, osc = some sc ∧ (aag.objAbs n, .schedBind, aag.objAbs sc) ∈ aag.policy)) →
      IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs t)) (some (.tcb tc))
        (some (.tcb { tc with tcbFault := none, tcbState := .running, tcbArch := a', tcbSchedContext := osc }))

/-- **The woken bound thread's net effect is one `tcbBoundWake` step** (S0 delta 6): registers, `running`, the fault reset, the
notification's context donated to a thread without one. -/
theorem boundWake_chain (aag : PASA L) (n t : ObjRef) : BoundWakeChain aag n t := by
  intro tc e rr pl hst hb hauth hn a' osc ha' hosc
  have hrb : epRecvBlocked e tc.tcbState := by rw [hst]; rfl
  obtain ⟨regs, rfl⟩ : ∃ regs, a' = setRegs tc.tcbArch regs := by
    rcases ha' with rfl | h
    · exact ⟨tc.tcbArch.tcbContext.userRegs, rfl⟩
    · exact h
  exact Relation.ReflTransGen.single
    (IntegrityAtomic.tcbBoundWake tc regs e n osc none aag.subject hrb hb rfl hauth hn hosc (Or.inr rfl))

theorem wakeBranch_iv (hm : aag.mayEditReadyQueues) (n t : ObjRef) (badge : Badge)
    (hauth : (aag.subject, .notify, aag.objAbs n) ∈ aag.policy) (hnS : n ∈ S)
    {σ : State Z} (hs : SigInv aag S σ) {x : Notification} (hx : σ.kheap n = some (.notification x))
    {tc : Tcb} (hb : x.ntfnBoundTcb = some t) (htc : σ.kheap t = some (.tcb tc)) (hr : receiveBlocked tc.tcbState = true)
    {y : Unit × State Z} (h : y ∈ ((wakeBranch t n badge : SMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ SigInv aag S y.2 := by
  have hlink := hs.bs n hnS x t tc hx hb htc
  obtain ⟨e, rr, pl, hst⟩ : ∃ e rr pl, tc.tcbState = .blockedOnReceive e rr pl := by
    cases hts : tc.tcbState <;> rw [hts] at hr <;> first | exact ⟨_, _, _, rfl⟩ | simp [receiveBlocked] at hr
  have hto : tcbOf σ t = some tc := by unfold tcbOf; rw [htc]
  have hn : (aag.objAbs t, .receive, aag.objAbs n) ∈ aag.policy :=
    hs.pas.objs t .receive n (.bound t n .receive ⟨tc, hto, hlink⟩ (Or.inl rfl))
  have he : (aag.objAbs t, .receive, aag.objAbs e) ∈ aag.policy :=
    hs.pas.objs t .receive e (.threadSt t e tc.tcbState .receive (by unfold tcbStates; rw [hto]; rfl) (by rw [hst]; exact Or.inl rfl))
  have hrl : ∀ r, rr = some r → aag.objAbs r = aag.objAbs t := fun r hr' =>
    (hs.pas.recvReplyLabel t tc e r pl htc (by rw [hst, hr'])).symm
  have k : SendK aag σ t ∅ σ := SendK.start hs.pas htc
  obtain ⟨hep, ⟨oe, hoe⟩, k', a', osc, ha', hosc, hpy, hkk, ⟨ne, hee⟩, hrp⟩ := k.wakeBound hm htc hst hauth hn he hrl badge h
  have back : ∀ q ko, q ≠ t → PlainKo ko → y.2.kheap q = some ko → σ.kheap q = some ko := by
    intro q ko hq hp hk
    by_cases hqe : q = e
    · subst hqe; rw [hee] at hk; cases hk; exact absurd rfl (hp.2.1 _)
    by_cases hqr : ∃ r, rr = some r ∧ q = r
    · obtain ⟨r, hr1, hqr'⟩ := hqr
      obtain ⟨ro, _, hro⟩ := hrp r hr1
      rw [hqr', hro] at hk; cases hk; exact absurd rfl (hp.2.2 _)
    · have hq' : ∀ r, rr = some r → q ≠ r := fun r hr1 hqr' => hqr ⟨r, hr1, hqr'⟩
      rcases hkk q hq hqe hq' with e1 | ⟨s, m, s', m', a1, b1⟩
      · rw [← e1]; exact hk
      · rw [hk] at b1; exact absurd (Option.some.inj b1) (hp.1 s' m')
  have fwd : ∀ q ko, q ≠ t → PlainKo ko → σ.kheap q = some ko → y.2.kheap q = some ko := by
    intro q ko hq hp hk
    by_cases hqe : q = e
    · subst hqe; rw [hoe] at hk; cases hk; exact absurd rfl (hp.2.1 _)
    by_cases hqr : ∃ r, rr = some r ∧ q = r
    · obtain ⟨r, hr1, hqr'⟩ := hqr
      obtain ⟨ro, hro, _⟩ := hrp r hr1
      rw [hqr', hro] at hk; cases hk; exact absurd rfl (hp.2.2 _)
    · have hq' : ∀ r, rr = some r → q ≠ r := fun r hr1 hqr' => hqr ⟨r, hr1, hqr'⟩
      rcases hkk q hq hqe hq' with e1 | ⟨s, m, s', m', a1, b1⟩
      · rw [e1]; exact hk
      · rw [hk] at a1; exact absurd (Option.some.inj a1) (hp.1 s m)
  refine ⟨?_, ⟨k'.pas, ?_, ?_, ?_, ?_⟩⟩
  · refine k'.hold.close hm htc hpy ?_ (boundWake_chain aag n t tc e rr pl hst hlink hauth hn a' osc ha' hosc)
      (fun a => .orefl (k'.mem a (by simp)).symm)
    rcases ha' with rfl | ⟨regs, rfl⟩ <;> intro hw <;> rfl
  · intro n' x' q hn' hk hq t' ht'
    have hnt : n' ≠ t := fun e' => by rw [e', hpy] at hk; cases hk
    obtain ⟨tc', htc', hts⟩ := hs.qb n' x' q hn' (back n' _ hnt (PlainKo.ntfn _) hk) hq t' ht'
    have htt : t' ≠ t := fun e' => by
      subst e'
      rw [htc] at htc'
      cases htc'
      rw [hst] at hts
      cases hts
    exact ⟨tc', fwd t' _ htt (PlainKo.tcb _) htc', hts⟩
  · intro q u hq
    by_cases hqt : q = t
    · subst hqt
      rw [hpy] at hq
      cases hq
      exact ⟨(hs.inv0 q tc htc).1, fun e' => by cases e'⟩
    · exact hs.inv0 q u (back q _ hqt (PlainKo.tcb _) hq)
  · intro n' hn'S x' t' tc' hk hb' ht'
    have hnt : n' ≠ t := fun e' => by rw [e', hpy] at hk; cases hk
    have hk0 := back n' _ hnt (PlainKo.ntfn _) hk
    by_cases htt : t' = t
    · subst htt
      rw [hpy] at ht'
      cases ht'
      exact hs.bs n' hn'S x' t' tc hk0 hb' htc
    · exact hs.bs n' hn'S x' t' tc' hk0 hb' (back t' _ htt (PlainKo.tcb _) ht')
  · intro t' tc' n' ht' hb'
    by_cases htt : t' = t
    · subst htt
      rw [hpy] at ht'
      cases ht'
      exact hs.bnd t' tc n' htc hb'
    · exact hs.bnd t' tc' n' (back t' _ htt (PlainKo.tcb _) ht') hb'

end

end Fl4ProofsA64.P4
