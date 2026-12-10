/-
P4 (DESIGN.md §9), S3b, AArch64: **the kernel's reply to the current thread** (`replyFromKernel`) and the
NotificationControl, SetFlags and ReadRegisters arms.

* A reply of at most four words (`msg_registers`) writes registers only: no IPC-buffer fact is needed.
* A longer reply needs the thread's buffer facts (`BufFactsA`: alignment and frame bounds) at the state it is written.
  For ReadRegisters they are the hypothesis `hbuf` over the invocation's outcome (to be discharged by showing the
  invocation keeps the current thread's buffer fields); `hSusp` is S2f's hook.
No [J]/[P]/[W] premises.
-/
import Fl4Proofs.P4.AcPerformTcbS3b
import Fl4Proofs.P4.AcDecodeS2c
import Fl4Spec.Ext.Invocation
import Fl4Spec.Ext.Entry
import Fl4Proofs.P4.AcIpcBuf
import Fl4Proofs.P4.AcIpcBlock
import Fl4Proofs.P4.AcTcbNtfn

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ σp : State Unit}

/-- The IPC-buffer facts of thread `t`. -/
def BufFactsA (σ : State Unit) (t : ObjRef) : Prop :=
  ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0 ∧
    ∀ dev p R mt sz md, x.tcbIpcframe = .archObjectCap (.pageCap dev p R mt sz md) →
      (vmReadOnly ⊆ R → dev = false) ∧ p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64

/-- `setMrs` of at most four words writes the thread's registers only. -/
theorem setMrs_short {σ : State Unit} {recv : ObjRef} {buf : Option ObjRef} {msgs : List Message} {B : Set ObjRef}
    {x : LengthType × State Unit} (hl : msgs.length ≤ 4)
    (h : x ∈ ((setMrs recv buf msgs : SMonad Unit LengthType) σ).1) : XferA recv B σ x.2 := by
  unfold setMrs at h
  obtain ⟨⟨tcb, s1⟩, h1, h2⟩ := bind_mem h
  have e1 : s1 = σ := (inferInstance : IsRO (NonDet.getsThe (getTcb (Z := Unit) recv))).ro σ _ h1
  have hk : getTcb recv σ = some tcb := by
    unfold NonDet.getsThe at h1
    cases hg : getTcb (Z := Unit) recv σ with
    | none => simp [hg, NonDet.assertOpt, NonDet.fail] at h1
    | some a =>
      simp only [hg, NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at h1
      rw [h1.1]
  subst s1
  obtain ⟨y2, hy2, h3⟩ := bind_mem h2
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, h4⟩ := bind_mem h3
  have e3 := pure_mem hy3
  subst e3
  obtain ⟨⟨u, s4⟩, hy4, h5⟩ := bind_mem h4
  obtain ⟨old, _, e4⟩ := setObject_memC hy4
  have e4' := (Prod.mk.inj e4).2
  have X1 : XferA recv B σ s4 := by
    rw [e4']
    exact
      { heap := Or.inr ⟨tcb, _, getTcb_eq.mp hk, rfl⟩
        cdt := rfl, orig := rfl, irqNode := rfl, irqState := rfl, rq := rfl, relq := rfl, arch := rfl
        mach := MemOnly.refl _, mem := fun _ _ => rfl }
  refine X1.trans ?_
  obtain ⟨y5, hy5, h6⟩ := bind_mem h5
  have e5 := pure_mem hy5
  subst e5
  have hd : msgs.drop msg_registers.length = [] := List.drop_eq_nil_of_le (le_trans hl (by decide))
  cases buf with
  | none => exact XferA.of_eq (by rw [pure_mem h6])
  | some b =>
    obtain ⟨y7, hy7, h8⟩ := bind_mem h6
    have X2 : XferA recv B s4 y7.2 := by
      dsimp only at hy7
      rw [hd] at hy7
      have nil : ∀ (f : Nat → Message → SMonad Unit Unit) (l : List Nat),
          y7 ∈ (NonDet.zipWithMx f l [] s4).1 → y7 = ((), s4) := fun f l hz => by
        cases l <;> (unfold NonDet.zipWithMx at hz; exact hz)
      rw [nil _ _ hy7]
      exact XferA.refl _
    rw [pure_mem h8]
    exact X2

/-- A kernel reply to the subject's own thread: of at most four words, or with the thread's buffer facts. -/
theorem replyFromKernel_own {t : ObjRef} {label : Data} {msg : List Data} (hp : PasRefined aag σ)
    (hown : aag.objAbs t = aag.subject) (hm : msg.length ≤ 4 ∨ BufFactsA σ t) {x : Unit × State Unit}
    (h : x ∈ ((replyFromKernel t (label, msg) : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  let B : Set ObjRef := {a | aag.hasAuthTo {aag.subject} .write a}
  suffices X : XferA t B σ x.2 from ⟨X.integrity_own hown (fun a ha => Or.inr ha), X.pas hp⟩
  unfold replyFromKernel at h
  obtain ⟨y0, hy0, h⟩ := bind_mem h
  rw [pure_mem hy0] at h
  dsimp only at h
  obtain ⟨y1, hy1, h⟩ := bind_mem h
  have e1 := (lookupIpcBuffer_ro (Z := Unit) true t).ro σ y1 hy1
  obtain ⟨y2, hy2, h⟩ := bind_mem h
  rw [e1] at hy2
  have X1 : XferA t B σ y2.2 := asUser_setRegister_xfer t B hy2
  obtain ⟨y3, hy3, h⟩ := bind_mem h
  have X2 : XferA t B y2.2 y3.2 := by
    rcases hm with hl | ⟨tcb, hk, hal, hnw⟩
    · exact setMrs_short hl hy3
    · refine setMrs_xfer (fun b hb => ?_) hy3
      obtain ⟨-, R⟩ := lookupIpcBuffer_recv hp hy1 hk hal (fun p R sz dev md mt => hnw dev p R mt sz md)
      obtain ⟨hn, -, hw⟩ := R b hb
      exact ⟨hn, fun a ha => ⟨aag.subject, rfl, hown ▸ hw a ha⟩⟩
  exact X1.trans (X2.trans (setMessageInfo_xfer t B h))

/-- **The reply tail of `fl4HandleInvocation`** (`Ext/Invocation.lean`): if the invoker is still `restart`, reply to a call and set it
`running`. x86 inlines this in the handler (A64's `fl4FinishTcbReply` is part of the perform step). `thread` is the current thread. -/
def replyTail (thread : ObjRef) (calling : Bool) (reply : List Data) : SMonad Unit Unit := do
  let state ← getThreadState thread
  match state with
  | .restart => do
    NonDet.when calling <| replyFromKernel thread (0, reply)
    setThreadState thread .running
  | _ => return ()

theorem replyTail_own (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {thread : ObjRef}
    (hown : aag.objAbs thread = aag.subject) {calling : Bool} {reply : List Data}
    (hb : calling = true → reply.length ≤ 4 ∨ BufFactsA σ thread) {x : Unit × State Unit}
    (h : x ∈ ((replyTail thread calling reply : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold replyTail at h
  obtain ⟨⟨st, s0⟩, h0, h2⟩ := bind_mem h
  have e0 : s0 = σ := (inferInstance : IsRO (getThreadState thread : SMonad Unit ThreadState)).ro σ _ h0
  subst e0
  by_cases hr : st = ThreadState.restart
  · subst hr
    obtain ⟨⟨u, s1⟩, h1, h3⟩ := bind_mem (show x ∈ ((do
        NonDet.when (calling = true) (replyFromKernel thread (0, reply))
        setThreadState thread ThreadState.running : SMonad Unit Unit) s0).1 from h2)
    have R1 : Integrity aag s0 s1 ∧ PasRefined aag s1 := by
      unfold NonDet.when at h1
      split at h1
      · rename_i hc
        exact replyFromKernel_own hp hown (hb hc) h1
      · have e : (u, s1) = ((), s0) := h1
        rw [(Prod.mk.inj e).2]
        exact ⟨Integrity.refl _ _, hp⟩
    have R2 := setThreadState_own_iv hm thread .running hown (fun x hx => by simp [tcbStToAuth] at hx)
      (fun _ => True) (fun _ _ _ _ _ e => by cases e) s1 ⟨R1.2, trivial⟩ x h3
    exact ⟨Integrity.trans R1.1 R2.1, R2.2.1⟩
  · have e : x = ((), s0) := by
      cases st <;> first | exact absurd rfl hr | exact h2
    rw [e]
    exact ⟨Integrity.refl _ _, hp⟩

/-- **`TCBBindNotification`.** -/
theorem perform_tcb_bindNotification (hp : PasRefined aag σ) (hpp : PasRefined aag σp) {cap : Cap}
    {ex : List (Cap × CslotPtr)} {inv : TcbInvocation} {s' : State Unit} (hcap : HeldOwned aag σ cap)
    (hx : ∀ c ∈ ex, HeldOwned aag σ c.1)
    (hdec : (Except.ok inv, s') ∈ ((decodeBindNotification cap ex : SEMonad Unit TcbInvocation) σ).1)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeTCB inv) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, t, n, hi, hs, hr, hrs, hrt⟩ := decodeBindNotification_owned hp hcap hx hdec
  subst hi
  unfold fl4PerformInvocation at h
  simp only [invokeTcb, invokeTcb] at h
  obtain ⟨a, s1, ha, e⟩ := liftE_mem h
  have ey : y.2 = s1 := (Prod.mk.inj e).2
  obtain ⟨⟨u, s2⟩, h1, h2⟩ := bind_mem ha
  have e2 : s1 = s2 := (Prod.mk.inj (pure_mem h2)).2
  rw [ey, e2]
  exact bindNotification_step hpp hs hr hrs hrt h1

/-- **`TCBUnbindNotification`.** -/
theorem perform_tcb_unbindNotification (hp : PasRefined aag σ) (hpp : PasRefined aag σp) {cap : Cap}
    {inv : TcbInvocation} {s' : State Unit} (hcap : HeldOwned aag σ cap)
    (hdec : (Except.ok inv, s') ∈ ((decodeUnbindNotification cap : SEMonad Unit TcbInvocation) σ).1)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeTCB inv) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, t, hi, hs⟩ := decodeUnbindNotification_owned hcap hp hdec
  subst hi
  unfold fl4PerformInvocation at h
  simp only [invokeTcb, invokeTcb] at h
  obtain ⟨a, s1, ha, e⟩ := liftE_mem h
  have ey : y.2 = s1 := (Prod.mk.inj e).2
  obtain ⟨⟨u, s2⟩, h1, h2⟩ := bind_mem ha
  have e2 : s1 = s2 := (Prod.mk.inj (pure_mem h2)).2
  rw [ey, e2]
  exact unbindNotification_step hpp hs h1

end

end Fl4Proofs.P4
