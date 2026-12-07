/-
P4 (DESIGN.md §9), S3b, AArch64: **arms of `fl4PerformInvocation`**, from the entry invariants at the decode state `σ`
and the perform state `σp` (`Carry`: time accounting and the `restart` write): the endpoint, notification, Reply and
arch invocations. The invoked cap is the one the decoder read, held in a slot of the subject's objects (`HeldAt`).

Premises: `ArchInvOk` **[W]** (all arch invocations; S4). Hooks left in statements: the notification arm's `SigInv`
(S1, with its scoped [S] facts) and the Reply arm's no-timeout condition (S3a-T). They must not reach the entry top.
-/
import Fl4ProofsA64.P4.AcIpcCarry
import Fl4ProofsA64.P4.AcIpcDisp
import Fl4ProofsA64.P4.AcIpcEntry
import Fl4ProofsA64.P4.AcSignal6

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ σp : State Unit}

/-- The invoked cap `c`, read from the slot `sl` of the subject's objects. -/
structure HeldAt (aag : PASA L) (σ : State Unit) (sl : CslotPtr) (c : Cap) : Prop where
  holder : HolderOkA σ sl.1
  own : aag.objAbs sl.1 = aag.subject
  cap : capsOfState σ sl = some c

/-- **[W] The arch invocations** (S4): a decoded arch invocation, performed after the `restart` write, keeps
`Integrity ∧ PasRefined`. Covers every arm of `fl4ArchPerformInvocation`: `spec` (l4v's `archPerformInvocation`: page
table and frame map / unmap, cache flushes, ASIDControl, ASIDPool, VSpace, VCPU and SGI operations), `deriveSubframe`,
`testAndClearAccessed`, `extVSpace` (Stage-2 and high VSpace) and `vcpu`. -/
structure ArchInvOk (aag : PASA L) : Prop where
  arch : ∀ (σ σp : State Unit) (calling : Bool) (l : Fl4Label) (args : List Data) (xSlot : CapRef) (cte : CslotPtr)
    (cap : ArchCap) (ex : List (Cap × CslotPtr)) (inv : Fl4ArchInvocation) (s' : State Unit),
    PasRefined aag σ → PasRefined aag σp → Carry σ.curThread σ σp → σp.curDomain = σ.curDomain →
    aag.objAbs σ.curThread = aag.subject → HeldAt aag σ cte (.archObjectCap cap) → (∀ c ∈ ex, HeldAt aag σ c.2 c.1) →
    (Except.ok inv, s') ∈ ((fl4ArchDecodeInvocation calling l args xSlot cte cap ex :
      SEMonad Unit Fl4ArchInvocation) σ).1 →
    ∀ y ∈ ((fl4ArchPerformInvocation inv : PMonad Unit (List Data)) σp).1,
      Integrity aag σp y.2 ∧ PasRefined aag y.2

theorem HeldAt.carry {sl : CslotPtr} {c : Cap} (h : HeldAt aag σ sl c) {t : ObjRef} (C : Carry t σ σp) :
    HeldAt aag σp sl c where
  holder := by
    rcases h.holder with ⟨x, hx⟩ | ⟨r, cs, hk, hw⟩
    · obtain ⟨st, hx', _⟩ := C.tcbF _ x hx
      exact Or.inl ⟨_, hx'⟩
    · exact Or.inr ⟨r, cs, (C.other _ _ (fun _ e => by cases e) (fun _ _ e => by cases e)).2 hk, hw⟩
  own := h.own
  cap := by rw [C.caps]; exact h.cap

/-- A `withoutPreemption` arm. -/
theorem arm_lift {α : Type} {m : SMonad Unit α} {y : Except Unit α × State Unit}
    (h : y ∈ ((withoutPreemption m : PMonad Unit α) σ).1) : ∃ a, (a, y.2) ∈ (m σ).1 := by
  obtain ⟨a, s', ha, e⟩ := liftE_mem h
  exact ⟨a, by rw [e]; exact ha⟩

/-- **Endpoint invocation** (a send or call through an endpoint cap with the send right). -/
theorem perform_endpoint (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σp) (I : IpcInvA σ)
    (C : Carry σ.curThread σ σp) (hown : aag.objAbs σ.curThread = aag.subject)
    {sl : CslotPtr} {ep : ObjRef} {badge : Badge} {R : CapRights}
    (H : HeldAt aag σ sl (.endpointCap ep badge R)) (hs : Rights.allowWrite ∈ R) {block call donate : Bool}
    {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeEndpoint ep badge (decide (Rights.allowGrant ∈ R))
      (decide (Rights.allowGrantReply ∈ R))) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  have Ip := C.inv I
  have Hp := H.carry C
  have hown' : aag.objAbs σp.curThread = aag.subject := by rw [C.cur]; exact hown
  unfold fl4PerformInvocation at h
  obtain ⟨a, ha⟩ := arm_lift h
  obtain ⟨⟨t, s1⟩, h1, h2⟩ := bind_mem ha
  have e1 : (t, s1) = (σp.curThread, σp) := h1
  rw [(Prod.mk.inj e1).1, (Prod.mk.inj e1).2] at h2
  obtain ⟨⟨u, s2⟩, h3, h4⟩ := bind_mem h2
  have e4 : y.2 = s2 := (Prod.mk.inj (pure_mem h4)).2
  rw [e4]
  obtain ⟨tc, _, htc, _, _⟩ := Ip.cur.cur
  have edge : ∀ x, x ∈ capRightsToAuth R true → (aag.subject, x, aag.objAbs ep) ∈ aag.policy := fun x hx => by
    rw [← Hp.own]
    exact hp.objs _ _ _ (.caps sl _ ep x Hp.cap (by simp [objRefsAc, objRefs]) hx)
  rw [sendIpc_eqG] at h3
  exact sendG_dispatch faultXfer_l4v hm hp hown' hs edge (Ip.dispFacts Hp.holder Hp.cap htc) h3

/-- **Notification invocation** (a signal through a notification cap with the send right). `SigInv` is S1's. -/
theorem perform_notification (hm : aag.mayEditReadyQueues) {n : ObjRef} {badge : Badge} {R : CapRights}
    {sl : CslotPtr} (H : HeldAt aag σp sl (.notificationCap n badge R)) (hs : Rights.allowWrite ∈ R)
    {S : Set ObjRef} (hn : n ∈ S) (hsig : SigInv aag S σp) {block call donate : Bool}
    {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeNotification n badge) :
      PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  have edge : (aag.subject, .notify, aag.objAbs n) ∈ aag.policy := by
    rw [← H.own]
    refine hsig.pas.objs _ _ _ (.caps sl _ n .notify H.cap (by simp [objRefsAc, objRefs]) ?_)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ⟨hs, by simp⟩, rfl⟩)))
  unfold fl4PerformInvocation at h
  rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · obtain ⟨u, hu⟩ := arm_lift h1
    have R' := sendSignal_iv hm n badge edge hn (fun t' => boundWakeChain_pending aag n t') σp hsig _ hu
    have e2 : y.2 = s1 := by rw [returnOkE_mem h2]
    rw [e2]
    exact ⟨R'.1, R'.2.pas⟩
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h1
    simp at e'

/-- **Reply invocation.** `hnt` is the no-timeout hook (S3a-T). -/
theorem perform_reply (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σp) (I : IpcInvA σ)
    (C : Carry σ.curThread σ σp) (hown : aag.objAbs σ.curThread = aag.subject)
    {sl : CslotPtr} {r : ObjRef} {R : CapRights} (H : HeldAt aag σ sl (.replyCap r R))
    (hnt : ∀ c tc, σp.kheap c = some (.tcb tc) → tc.tcbState = .blockedOnReply r →
      ¬(isEpCap tc.tcbTimeoutHandler = true) ∨ tc.tcbFault.elim false isTimeoutFault = true)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeReply r (decide (Rights.allowGrant ∈ R))) :
      PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  have Ip := C.inv I
  have Hp := H.carry C
  have hown' : aag.objAbs σp.curThread = aag.subject := by rw [C.cur]; exact hown
  unfold fl4PerformInvocation at h
  obtain ⟨a, s', ha, e⟩ := liftE_mem h
  have ey : y.2 = s' := (Prod.mk.inj e).2
  obtain ⟨⟨t, s1⟩, h1, h2⟩ := bind_mem ha
  have e1 : (t, s1) = (σp.curThread, σp) := h1
  rw [(Prod.mk.inj e1).1, (Prod.mk.inj e1).2] at h2
  obtain ⟨⟨u, s2⟩, h3, h4⟩ := bind_mem h2
  have e4 : s' = s2 := (Prod.mk.inj (pure_mem h4)).2
  rw [ey, e4]
  obtain ⟨z, hz, hblk⟩ := Ip.k.replyCap sl r R Hp.holder Hp.cap
  have same : s2 = σp → Integrity aag σp s2 ∧ PasRefined aag s2 := fun e => by
    rw [e]; exact ⟨Integrity.refl _ _, hp⟩
  -- the Reply object's thread
  have h3' := h3
  unfold fl4DoReplyTransfer at h3'
  obtain ⟨⟨recvOpt, s3⟩, g1, g2⟩ := bind_mem h3'
  have g1' : recvOpt = z.replyTcb ∧ s3 = σp := by
    unfold getReplyTcb NonDet.liftM at g1
    obtain ⟨w, hw, h1b⟩ := g1
    obtain ⟨hk, e⟩ := getSimpleKo_val KernelObject.reply hw
    have e1 : (recvOpt, s3) = (Reply.replyTcb w.1, w.2) := h1b
    rw [hz] at hk
    have ew : z = w.1 := by injection hk with h; injection h
    exact ⟨(Prod.mk.inj e1).1.trans (by rw [← ew]), (Prod.mk.inj e1).2.trans e⟩
  rw [g1'.1, g1'.2] at g2
  cases hrt : z.replyTcb with
  | none =>
    rw [hrt] at g2
    exact same (Prod.mk.inj (pure_mem g2)).2
  | some c =>
    obtain ⟨tc, htc, hst⟩ := hblk c hrt
    rcases hst with hst | ⟨ep, d, hst⟩
    · exact fl4DoReplyTransfer_cap hm hp Ip Hp.cap Hp.own hown' hz hrt htc (hnt c tc htc hst) h3
    · rw [hrt] at g2
      dsimp only [NonDet.maybeM] at g2
      obtain ⟨⟨state, s4⟩, k1, k2⟩ := bind_mem g2
      obtain ⟨t4, ht4, e4'⟩ := threadGet_memT k1
      rw [htc] at ht4
      cases ht4
      have est : state = tc.tcbState := (Prod.mk.inj e4').1
      have es4 : s4 = σp := (Prod.mk.inj e4').2
      rw [es4, est, hst] at k2
      dsimp only at k2
      exact same (Prod.mk.inj (pure_mem k2)).2

/-- **Arch invocation**, from `ArchInvOk` [W]. -/
theorem perform_arch (W : ArchInvOk aag) (hp0 : PasRefined aag σ) (hp : PasRefined aag σp)
    (C : Carry σ.curThread σ σp) (hcd : σp.curDomain = σ.curDomain) (hown : aag.objAbs σ.curThread = aag.subject)
    {calling : Bool} {l : Fl4Label}
    {args : List Data} {xSlot : CapRef} {cte : CslotPtr} {cap : ArchCap} {ex : List (Cap × CslotPtr)}
    {inv : Fl4ArchInvocation} {s' : State Unit} (H : HeldAt aag σ cte (.archObjectCap cap))
    (hx : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (hdec : (Except.ok inv, s') ∈ ((fl4ArchDecodeInvocation calling l args xSlot cte cap ex :
      SEMonad Unit Fl4ArchInvocation) σ).1)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeArchObject inv) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 :=
  W.arch σ σp calling l args xSlot cte cap ex inv s' hp0 hp C hcd hown H hx hdec y
    (by unfold fl4PerformInvocation at h; exact h)

end

end Fl4ProofsA64.P4
