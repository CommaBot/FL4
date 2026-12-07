/-
P4 (DESIGN.md §9), S3b, AArch64: **the kernel's reply to the current thread** (`replyFromKernel`) and the
NotificationControl, SetFlags and ReadRegisters arms.

* A reply of at most four words (`msg_registers`) writes registers only: no IPC-buffer fact is needed.
* A longer reply needs the thread's buffer facts (`BufFactsA`: alignment and frame bounds) at the state it is written.
  For ReadRegisters they are the hypothesis `hbuf` over the invocation's outcome (to be discharged by showing the
  invocation keeps the current thread's buffer fields); `hSusp` is S2f's hook.
No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcPerformTcbS3b
import Fl4ProofsA64.P4.AcIpcBuf
import Fl4ProofsA64.P4.AcIpcBlock
import Fl4ProofsA64.P4.AcTcbNtfn

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ σp : State Unit}

/-- The IPC-buffer facts of thread `t`. -/
def BufFactsA (σ : State Unit) (t : ObjRef) : Prop :=
  ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0 ∧
    ∀ p R sz dev md, x.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
      p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64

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
      obtain ⟨-, R⟩ := lookupIpcBuffer_recv hp hy1 hk hal hnw
      obtain ⟨hn, -, hw⟩ := R b hb
      exact ⟨hn, fun a ha => ⟨aag.subject, rfl, hown ▸ hw a ha⟩⟩
  exact X1.trans (X2.trans (setMessageInfo_xfer t B h))

/-- **`fl4FinishTcbReply`**: the reply (if the invocation is a call) and the caller back to `running`. -/
theorem fl4FinishTcbReply_own (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ)
    (hown : aag.objAbs σ.curThread = aag.subject) {call : Bool} {words : List Data}
    (hb : call = true → words.length ≤ 4 ∨ BufFactsA σ σ.curThread) {x : Unit × State Unit}
    (h : x ∈ ((fl4FinishTcbReply call words : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold fl4FinishTcbReply at h
  obtain ⟨⟨t, s0⟩, h0, h⟩ := bind_mem h
  have e0 : (t, s0) = (σ.curThread, σ) := h0
  rw [(Prod.mk.inj e0).1, (Prod.mk.inj e0).2] at h
  obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem h
  have R1 : Integrity aag σ s1 ∧ PasRefined aag s1 := by
    unfold NonDet.when at h1
    split at h1
    · rename_i hc
      exact replyFromKernel_own hp hown (hb hc) h1
    · have e : (u, s1) = ((), σ) := h1
      rw [(Prod.mk.inj e).2]
      exact ⟨Integrity.refl _ _, hp⟩
  have R2 := setThreadState_own_iv hm σ.curThread .running hown (fun x hx => by simp [tcbStToAuth] at hx)
    (fun _ => True) (fun _ _ _ _ _ e => by cases e) s1 ⟨R1.2, trivial⟩ x h2
  exact ⟨Integrity.trans R1.1 R2.1, R2.2.1⟩

/-- **FL4 TCB `setFlags`**, with its one-word reply. -/
theorem perform_fl4Tcb_setFlags (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σp) {t : ObjRef}
    (ht : aag.objAbs t = aag.subject) (hown : aag.objAbs σp.curThread = aag.subject) (c s : Data)
    (hcur : ∀ y ∈ ((invokeFl4Tcb (.setFlags t c s) : PMonad Unit (List Data)) σp).1, y.2.curThread = σp.curThread)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeFl4TCB (.setFlags t c s)) :
      PMonad Unit (List Data)) σp).1) : Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  unfold fl4PerformInvocation at h
  rcases bindE_mem h with ⟨words, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  swap
  · have e2 : y.2 = s1 := (Prod.mk.inj h2).2
    rw [e2]
    exact invokeFl4Tcb_setFlags_pive ht c s σp hp _ h1
  have R1 := invokeFl4Tcb_setFlags_pive ht c s σp hp _ h1
  have hlen : words.length ≤ 4 := by
    unfold invokeFl4Tcb at h1
    obtain ⟨a, s', ha, e⟩ := liftE_mem h1
    obtain ⟨_, _, ha⟩ := bind_mem ha
    obtain ⟨_, _, ha⟩ := bind_mem ha
    obtain ⟨_, _, ha⟩ := bind_mem ha
    obtain ⟨_, _, ha⟩ := bind_mem ha
    have ew := (Prod.mk.inj (pure_mem ha)).1
    have : words = a := by injection (Prod.mk.inj e).1
    rw [this, ew]
    exact Nat.le_of_lt (by decide : 1 < 4)
  rcases bindE_mem h2 with ⟨u, s2, h3, h4⟩ | ⟨e, s2, h3, h4⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h3
    simp at e'
  obtain ⟨v, hv⟩ := arm_lift (show (Except.ok u, s2) ∈ ((withoutPreemption (fl4FinishTcbReply call words) :
    PMonad Unit Unit) s1).1 from h3)
  have R2 := fl4FinishTcbReply_own hm R1.2 (by rw [hcur _ h1]; exact hown) (fun _ => Or.inl hlen) hv
  have e2 : y.2 = s2 := by rw [returnOkE_mem h4]
  rw [e2]
  exact ⟨Integrity.trans R1.1 R2.1, R2.2⟩

/-- **`TCBReadRegisters`**, with its reply. `hSusp` is S2f's hook; `hcur`/`hbuf` are about the invocation's outcome. -/
theorem perform_tcb_readRegisters (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σp) {t : ObjRef}
    (ht : aag.objAbs t = aag.subject) (hown : aag.objAbs σp.curThread = aag.subject)
    {G : State Unit → Prop}
    (hC : IV aag (fun s => PasRefined aag s ∧ G s) (fl4CancelRun t : SMonad Unit Unit) (fun _ s => PasRefined aag s ∧ G s))
    (hSusp : IV aag (fun s => PasRefined aag s ∧ G s) (suspend t : SMonad Unit Unit) (fun _ s => PasRefined aag s))
    (hg : G σp) (sS : Bool) (n : Word) (arch : ArchCopyRegisterSets)
    (hcur : ∀ y ∈ ((fl4InvokeTcb (.readRegisters t sS n arch) : PMonad Unit (List Data)) σp).1,
      y.2.curThread = σp.curThread ∧ BufFactsA y.2 σp.curThread)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeTCB (.readRegisters t sS n arch)) :
      PMonad Unit (List Data)) σp).1) : Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  unfold fl4PerformInvocation at h
  rcases bindE_mem h with ⟨words, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  swap
  · have e2 : y.2 = s1 := (Prod.mk.inj h2).2
    rw [e2]
    exact fl4InvokeTcb_readRegisters_pive ht hC hSusp sS n arch σp hp hg _ h1
  have R1 := fl4InvokeTcb_readRegisters_pive ht hC hSusp sS n arch σp hp hg _ h1
  obtain ⟨hc, hb⟩ := hcur _ h1
  rcases bindE_mem h2 with ⟨u, s2, h3, h4⟩ | ⟨e, s2, h3, h4⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h3
    simp at e'
  obtain ⟨v, hv⟩ := arm_lift (show (Except.ok u, s2) ∈ ((withoutPreemption (fl4FinishTcbReply call words) :
    PMonad Unit Unit) s1).1 from h3)
  have R2 := fl4FinishTcbReply_own hm R1.2 (by rw [hc]; exact hown) (fun _ => Or.inr (hc ▸ hb)) hv
  have e2 : y.2 = s2 := by rw [returnOkE_mem h4]
  rw [e2]
  exact ⟨Integrity.trans R1.1 R2.1, R2.2⟩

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
  simp only [fl4InvokeTcb, invokeTcb] at h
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
  simp only [fl4InvokeTcb, invokeTcb] at h
  obtain ⟨a, s1, ha, e⟩ := liftE_mem h
  have ey : y.2 = s1 := (Prod.mk.inj e).2
  obtain ⟨⟨u, s2⟩, h1, h2⟩ := bind_mem ha
  have e2 : s1 = s2 := (Prod.mk.inj (pure_mem h2)).2
  rw [ey, e2]
  exact unbindNotification_step hpp hs h1

end

end Fl4ProofsA64.P4
