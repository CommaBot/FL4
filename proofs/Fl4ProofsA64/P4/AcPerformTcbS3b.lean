/-
P4 (DESIGN.md §9), S3b, AArch64: **the TCB, FL4-TCB and Reply arms of `fl4PerformInvocation`** at the perform state, and
the carry of the signal path's invariants (`SigInv`).

Hooks left in statements (none may reach the entry top): `hSusp`/`hRestart` (S2f), `TmoSide` (S3a-β2).
The `readRegisters` / `setFlags` arms with their reply write are in the syscall-shell module.
-/
import Fl4ProofsA64.P4.AcPerformArmsS3b
import Fl4ProofsA64.P4.AcIpcTmoTop
import Fl4ProofsA64.P4.AcTcbRegs

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ σp : State Unit} {t0 : ObjRef} {S : Set ObjRef}

/-- **Carry of `SigInv`** (S1's signal invariants, with its [S] facts) over time accounting and the `restart` write. -/
theorem SigInv.carry (h : SigInv aag S σ) (hpp : PasRefined aag σp) (C : Carry t0 σ σp) : SigInv aag S σp where
  pas := hpp
  qb n x q hn hk ho t ht := by
    obtain ⟨tc, htc, hs⟩ := h.qb n x q hn ((C.ntfn _ _).1 hk) ho t ht
    obtain ⟨st, htc', hst⟩ := C.tcbF t tc htc
    have es : st = tc.tcbState := not_idle_keep hst (fun i => by
      rcases i with i | i | i <;> (rw [i] at hs; cases hs))
    exact ⟨_, htc', es.trans hs⟩
  inv0 p t' hk := by
    obtain ⟨t, h0, st, rfl, hs⟩ := C.tcbB p t' hk
    refine ⟨(h.inv0 p t h0).1, ?_⟩
    show st ≠ .ext .runningVM
    rcases hs with e | ⟨i, _⟩
    · rw [e]; exact (h.inv0 p t h0).2
    · rcases i with i | i | i <;> (rw [i]; exact fun e => by cases e)
  nrb n x t tc' hk hb ht := by
    obtain ⟨tc, h0, st, rfl, hs⟩ := C.tcbB t tc' ht
    have hr := h.nrb n x t tc ((C.ntfn _ _).1 hk) hb h0
    show receiveBlocked st = false
    rcases hs with e | ⟨i, _⟩
    · rw [e]; exact hr
    · rcases i with i | i | i <;> (rw [i]; rfl)
  bnd t tc' n hk hb := by
    obtain ⟨tc, h0, st, rfl, _⟩ := C.tcbB t tc' hk
    exact h.bnd t tc n h0 hb

/-- **Reply invocation**, with S3a-T's timeout branch. `hT` is β2's side condition (no-grant replies only). -/
theorem perform_reply_t (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σp) (I : IpcInvA σ)
    (C : Carry σ.curThread σ σp) (hown : aag.objAbs σ.curThread = aag.subject) (hv : VfhSpecA σp)
    {sl : CslotPtr} {r : ObjRef} {R : CapRights} (H : HeldAt aag σ sl (.replyCap r R))
    (hT : Rights.allowGrant ∉ R → ∀ c tc, σp.kheap c = some (.tcb tc) → tc.tcbState = .blockedOnReply r →
      ¬(isEpCap tc.tcbTimeoutHandler = true) ∨ tc.tcbFault.elim false isTimeoutFault = true ∨ TmoSide σp tc)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeReply r (decide (Rights.allowGrant ∈ R))) :
      PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  have Ip := C.inv I
  have Hp := H.carry C
  have hown' : aag.objAbs σp.curThread = aag.subject := by rw [C.cur]; exact hown
  obtain ⟨z, hz, hblk⟩ := Ip.k.replyCap sl r R Hp.holder Hp.cap
  by_cases hex : ∃ c tc, z.replyTcb = some c ∧ σp.kheap c = some (.tcb tc) ∧ tc.tcbState = .blockedOnReply r
  · obtain ⟨c, tc, hrt, htc, hst⟩ := hex
    unfold fl4PerformInvocation at h
    obtain ⟨a, s', ha, e⟩ := liftE_mem h
    have ey : y.2 = s' := (Prod.mk.inj e).2
    obtain ⟨⟨t, s1⟩, h1, h2⟩ := bind_mem ha
    have e1 : (t, s1) = (σp.curThread, σp) := h1
    rw [(Prod.mk.inj e1).1, (Prod.mk.inj e1).2] at h2
    obtain ⟨⟨u, s2⟩, h3, h4⟩ := bind_mem h2
    have e4 : s' = s2 := (Prod.mk.inj (pure_mem h4)).2
    rw [ey, e4]
    exact fl4DoReplyTransfer_cap_t hm hp Ip hv Hp.cap Hp.own hown' hz hrt htc (fun hg => hT hg c tc htc hst) h3
  · refine perform_reply hm hp I C hown H (fun c tc htc hst => ?_) h
    obtain ⟨z', hz', hm'⟩ := Ip.q.tcbReply c tc r htc (Or.inl hst)
    rw [hz] at hz'
    have ez : z = z' := by injection hz' with h; injection h
    exact absurd ⟨c, tc, ez ▸ hm', htc, hst⟩ hex

/-- A `PIVE` arm that is a plain call of `m`. -/
theorem arm_pive {α : Type} {m : PMonad Unit α} (h : PIVE aag m) (hp : PasRefined aag σp)
    {y : Except Unit α × State Unit} (hy : y ∈ (m σp).1) : Integrity aag σp y.2 ∧ PasRefined aag y.2 :=
  h σp hp y hy

/-- **FL4 TCB `setTimer`.** -/
theorem perform_fl4Tcb_setTimer (hp : PasRefined aag σp) (t : ObjRef) (d b : Data) {block call donate : Bool}
    {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeFl4TCB (.setTimer t d b)) :
      PMonad Unit (List Data)) σp).1) : Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  unfold fl4PerformInvocation at h
  exact invokeFl4Tcb_setTimer_pive t d b σp hp y h

/-- **FL4 TCB `setPacKeys`.** -/
theorem perform_fl4Tcb_setPacKeys (hp : PasRefined aag σp) (t : ObjRef) (f : Data) (k : List Data)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeFl4TCB (.setPacKeys t f k)) :
      PMonad Unit (List Data)) σp).1) : Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  unfold fl4PerformInvocation at h
  exact invokeFl4Tcb_setPacKeys_pive t f k σp hp y h

/-- **FL4 TCB `fpuTransfer`.** `hnw` is `FrameNoWrapA` of the held extra caps. -/
theorem perform_fl4Tcb_fpu (hp : PasRefined aag σ) (hpp : PasRefined aag σp) {toFrame : Bool} {args : List Data}
    {t : ObjRef} {ex : List (Cap × CslotPtr)} {inv : Fl4TcbInvocation} {s' : State Unit}
    (ht : aag.objAbs t = aag.subject) (hx : ∀ c ∈ ex, HeldOwned aag σ c.1)
    (hnw : ∀ c ∈ ex, ∀ a, c.1 = .archObjectCap a → a.isFrameCap = true →
      a.acapObj.toNat + 2 ^ pageBitsForSize a.acapFsize ≤ 2 ^ 64)
    (hdec : (Except.ok inv, s') ∈ ((decodeFl4FpuTransfer toFrame args t ex : SEMonad Unit Fl4TcbInvocation) σ).1)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeFl4TCB inv) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, fr, hi, hfr⟩ := decodeFl4FpuTransfer_hfr hp hx hnw hdec
  subst hi
  unfold fl4PerformInvocation at h
  exact invokeFl4Tcb_fpuTransfer_pive ht toFrame fr hfr σp hpp y h

/-- **`TCBSetTLSBase`.** -/
theorem perform_tcb_setTLSBase (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σp) {t : ObjRef}
    (ht : aag.objAbs t = aag.subject) (base : Word) {block call donate : Bool}
    {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeTCB (.setTLSBase t base)) :
      PMonad Unit (List Data)) σp).1) : Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  unfold fl4PerformInvocation at h
  exact fl4InvokeTcb_setTLSBase_pive hm ht base σp hp y h

/-- **`TCBWriteRegisters`.** `hRestart` is S2f's hook. -/
theorem perform_tcb_writeRegisters (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σp) {t : ObjRef}
    (ht : aag.objAbs t = aag.subject) (hRestart : PIV aag (fl4TcbRestart t : SMonad Unit Unit)) (rT : Bool)
    (values : List Word) (arch : ArchCopyRegisterSets) {block call donate : Bool}
    {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeTCB (.writeRegisters t rT values arch)) :
      PMonad Unit (List Data)) σp).1) : Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  unfold fl4PerformInvocation at h
  exact fl4InvokeTcb_writeRegisters_pive hm ht hRestart rT values arch σp hp y h

/-- **`TCBCopyRegisters`.** `hSusp`/`hRestart` are S2f's hooks. -/
theorem perform_tcb_copyRegisters (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σp) {dest src : ObjRef}
    (hs : aag.objAbs src = aag.subject) (hd : aag.objAbs dest = aag.subject)
    (hSusp : PIV aag (suspend src : SMonad Unit Unit)) (hRestart : PIV aag (fl4TcbRestart dest : SMonad Unit Unit))
    (sS rT tF tI : Bool) (arch : ArchCopyRegisterSets) {block call donate : Bool}
    {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeTCB (.copyRegisters dest src sS rT tF tI arch)) :
      PMonad Unit (List Data)) σp).1) : Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  unfold fl4PerformInvocation at h
  exact fl4InvokeTcb_copyRegisters_pive hm hs hd hSusp hRestart sS rT tF tI arch σp hp y h

end

end Fl4ProofsA64.P4
