/-
P4 (DESIGN.md §9), S3b, AArch64: **decode-side authority of S2c's perform arms** (l4v `decode_invocation_authorised`).

S2c's perform theorems (`AcTcbRegs`, `AcTcbNtfn`, `AcTcbFl4`, `AcDom`, `AcSc`, `AcScInv`) take per-arm premises (the thread /
scheduling context written belongs to the subject; the notification edges of a bind). Here they are extracted from the **decode**
output: every decoder is read-only, and the objects it names come from the invoked cap and the extra caps, which are held in
slots of the subject's objects (`P4/AcLookupS3b`), so
* `HeldOwned aag σ c`: the cap `c` is held in a slot of the subject's objects; then a thread / scheduling-context cap names the
  subject's object (`cap_ref_owned`, `control`), and a notification cap gives the subject's `reset` edge (always) and `receive` /
  `timerBound` (with the read right) to the notification;
* one lemma per decoder: an ok outcome leaves the state alone and its invocation satisfies the arm's premises.
No premises beyond `HeldOwned` of the caps the decoder is given.
-/
import Fl4ProofsA64.P4.AcLookupS3b

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- The cap is held in a slot of the subject's objects. -/
def HeldOwned (aag : PASA L) (σ : State Z) (c : Cap) : Prop :=
  ∃ slot, aag.objAbs slot.1 = aag.subject ∧ capsOfState σ slot = some c

theorem HeldOwned.threadCap {σ : State Z} (hp : PasRefined aag σ) {t : ObjRef} (h : HeldOwned aag σ (.threadCap t)) :
    aag.objAbs t = aag.subject := by
  obtain ⟨slot, hs, hc⟩ := h
  exact hp.threadCap_target_owned hs hc

theorem HeldOwned.schedContextCap {σ : State Z} (hp : PasRefined aag σ) {sc : ObjRef} {sz : Nat}
    (h : HeldOwned aag σ (.schedContextCap sc sz)) : aag.objAbs sc = aag.subject := by
  obtain ⟨slot, hs, hc⟩ := h
  exact hp.schedContextCap_target_owned hs hc

theorem HeldOwned.ntfn_reset {σ : State Z} (hp : PasRefined aag σ) {n : ObjRef} {b : Badge} {r : CapRights}
    (h : HeldOwned aag σ (.notificationCap n b r)) : (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy := by
  obtain ⟨slot, hs, hc⟩ := h
  have := hp.objs slot.1 .reset n (.caps slot (.notificationCap n b r) n .reset hc (by simp [objRefsAc, objRefs])
    (by simp [capAuthConferred, capRightsToAuth]))
  rwa [hs] at this

theorem HeldOwned.ntfn_receive {σ : State Z} (hp : PasRefined aag σ) {n : ObjRef} {b : Badge} {r : CapRights}
    (h : HeldOwned aag σ (.notificationCap n b r)) (hr : AllowRecv ∈ r) :
    (aag.subject, Auth.receive, aag.objAbs n) ∈ aag.policy := by
  obtain ⟨slot, hs, hc⟩ := h
  have := hp.objs slot.1 .receive n (.caps slot (.notificationCap n b r) n .receive hc (by simp [objRefsAc, objRefs])
    (by simp [capAuthConferred, capRightsToAuth]; exact hr))
  rwa [hs] at this

theorem HeldOwned.ntfn_timerBound {σ : State Z} (hp : PasRefined aag σ) {n : ObjRef} {b : Badge} {r : CapRights}
    (h : HeldOwned aag σ (.notificationCap n b r)) (hr : AllowRecv ∈ r) :
    (aag.subject, Auth.timerBound, aag.objAbs n) ∈ aag.policy := by
  obtain ⟨slot, hs, hc⟩ := h
  have := hp.objs slot.1 .timerBound n (.caps slot (.notificationCap n b r) n .timerBound hc
    (by simp [objRefsAc, objRefs]) (by simp [capAuthConferred, capRightsToAuth]; exact hr))
  rwa [hs] at this

/-! ## TCB invocations -/

theorem decodeSetTlsBase_owned {σ : State Z} {args : List Data} {cap : Cap} {t : ObjRef} (hcap : cap = .threadCap t)
    (ht : aag.objAbs t = aag.subject) {inv : TcbInvocation} {s' : State Z}
    (h : (Except.ok inv, s') ∈ ((decodeSetTlsBase args cap : SEMonad Z TcbInvocation) σ).1) :
    s' = σ ∧ ∀ t' b, inv = .setTLSBase t' b → aag.objAbs t' = aag.subject := by
  subst hcap
  unfold decodeSetTlsBase at h
  obtain ⟨-, h1⟩ := bindE_when h
  have e := returnOkE_mem h1
  simp only [Prod.mk.injEq, Except.ok.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨rfl, fun t' b hb => ?_⟩
  simp only [TcbInvocation.setTLSBase.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  exact ht

end

end Fl4ProofsA64.P4
