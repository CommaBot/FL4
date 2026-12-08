/-
P4 (DESIGN.md §9), S3b, AArch64: **the invocation shell** (`fl4HandleInvocationR`, debug reply off):
`handleInvocation_shell` gives `Integrity ∧ PasRefined` on every outcome (preempted ones included) from the entry facts
at the invocation's start and `DecPost`, what the decoder and the performed invocation must give for the looked-up
caps. It covers the capability fault, the decode-error reply, the `restart` write and the reply epilogue.

No premises. New module.
-/
import Fl4Spec.Ext.Invocation
import Fl4Spec.Ext.Entry
import Fl4Proofs.P4.AcDecodeRoS3b
import Fl4Proofs.P4.AcReplyKernelS3b
import Fl4Proofs.P4.AcPerformS3b
import Fl4Proofs.P4.AcPerformArmsS3b
import Fl4Proofs.P4.AcPerformTcbS3b

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ : State Unit}

section ro
variable {Z : Type} [StateExt Z]

instance roeLookupSlotForThread (t : ObjRef) (c : CapRef) :
    IsROE (lookupSlotForThread t c : LFMonad Z (CslotPtr × CapRef)) := by
  unfold lookupSlotForThread; roe

instance roeLookupCapAndSlot (t : ObjRef) (c : CapRef) :
    IsROE (lookupCapAndSlot t c : LFMonad Z (Cap × CslotPtr)) := by
  unfold lookupCapAndSlot; roe

instance roeCapFault {α : Type} (p : ObjRef) (rp : Bool) (m : LFMonad Z α) [h : IsROE m] :
    IsROE (capFaultOnFailure p rp m : FMonad Z α) := by
  unfold capFaultOnFailure
  exact @roeHandleE _ _ _ _ _ m _ h (fun _ => roeThrow _)

instance roGetExtraCptrs (b : Option Data) (mi : MessageInfo) : IsRO (getExtraCptrs b mi : SMonad Z (List CapRef)) := by
  unfold getExtraCptrs; roe0

instance roeLookupExtraCaps (t : ObjRef) (b : Option Data) (mi : MessageInfo) :
    IsROE (lookupExtraCaps t b mi : FMonad Z (List (Cap × CslotPtr))) := by
  unfold lookupExtraCaps; roe

end ro

/-- The caps and message the decoder is run on, looked up for the current thread. -/
structure LookedUp (aag : PASX L) (σ : State Unit) (slot : CslotPtr) (cap : Cap)
    (extracaps : List (Cap × CslotPtr)) : Prop where
  cap : HeldAt aag σ slot cap
  extra : ∀ c ∈ extracaps, HeldAt aag σ c.2 c.1

/-- What the shell needs of one decoder outcome `(r, s')` from `σ`: the decoder's own step (only the VCPU InjectIRQ
decoder writes), and, for a decoded invocation, the performed step from the `restart` state `σp`. -/
structure DecPost (aag : PASX L) (σ : State Unit) (blocking calling donate : Bool)
    (r : Except SyscallError Fl4Invocation) (s' : State Unit) : Prop where
  int : Integrity aag σ s'
  pas : PasRefined aag s'
  cur : s'.curThread = σ.curThread
  buf : BufFactsA s' σ.curThread
  tcb : ∃ t, s'.kheap σ.curThread = some (.tcb t) ∧ IdleSt t.tcbState
  perf : ∀ oper, r = .ok oper → ∀ σp : State Unit, Carry s'.curThread s' σp → σp.curDomain = s'.curDomain →
    PasRefined aag σp →
    ∀ y ∈ ((fl4PerformInvocation blocking calling donate oper : PMonad Unit (List Data)) σp).1,
      Integrity aag σp y.2 ∧ PasRefined aag y.2 ∧
      (∀ rep, y.1 = .ok rep → rep.length ≤ 4 ∨ BufFactsA y.2 σ.curThread)

/-- A step of the shell: `Integrity` and `PasRefined`. -/
def Kept (aag : PASX L) (σ σ' : State Unit) : Prop := Integrity aag σ σ' ∧ PasRefined aag σ'

/-- The state write of the subject's own thread to a state that names no object. -/
theorem setState_idle_kept (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {t : ObjRef}
    (hown : aag.objAbs t = aag.subject) {st : ThreadState} (hs : IdleSt st) {x : Unit × State Unit}
    (h : x ∈ ((setThreadState t st : SMonad Unit Unit) σ).1) : Kept aag σ x.2 := by
  have hst : ∀ y ∈ tcbStToAuth st, (aag.objAbs t, y.2, aag.objAbs y.1) ∈ aag.policy := fun y hy => by
    rcases hs with e | e | e <;> rw [e] at hy <;> simp [tcbStToAuth] at hy
  have R := setThreadState_own_iv hm t st hown hst (fun _ => True)
    (fun _ _ ep r pl e => by rcases hs with h | h | h <;> rw [h] at e <;> cases e) σ ⟨hp, trivial⟩ x h
  exact ⟨R.1, R.2.1⟩

/-- The heap and current thread after a thread-state write. -/
theorem setThreadState_shape {t : ObjRef} {tc : Tcb} (h : σ.kheap t = some (.tcb tc)) {st : ThreadState}
    {x : Unit × State Unit} (hx : x ∈ ((setThreadState t st : SMonad Unit Unit) σ).1) :
    x.2.kheap = Function.update σ.kheap t (some (.tcb { tc with tcbState := st })) ∧ x.2.curThread = σ.curThread ∧
      x.2.curDomain = σ.curDomain ∧ x.2.archState = σ.archState := by
  unfold setThreadState at hx
  obtain ⟨⟨u, s1⟩, h1, g⟩ := bind_mem hx
  obtain ⟨tc', hk, e⟩ := threadSet_memF h1
  rw [h] at hk
  cases hk
  have es : s1 = updHeap σ t (.tcb { tc with tcbState := st }) := (Prod.mk.inj e).2
  have A : x.2.kheap = s1.kheap ∧ x.2.curThread = s1.curThread ∧ x.2.curDomain = s1.curDomain ∧
      x.2.archState = s1.archState := by
    unfold setThreadStateAct at g
    obtain ⟨z1, hz1, g1⟩ := bind_mem g
    have e1 : z1 = (s1.curThread, s1) := hz1
    rw [e1] at g1
    obtain ⟨z2, hz2, g2⟩ := bind_mem g1
    have e2 : z2 = (s1.schedulerAction, s1) := hz2
    rw [e2] at g2
    obtain ⟨z3, hz3, g3⟩ := bind_mem g2
    have e3 : z3.2 = s1 := by
      have : z3 = (schedulable t s1, s1) := hz3
      rw [this]
    rw [e3] at g3
    unfold NonDet.when at g3
    split at g3
    · unfold setSchedulerAction at g3
      have : x = ((), { s1 with schedulerAction := .chooseNewThread }) := g3
      rw [this]; exact ⟨rfl, rfl, rfl, rfl⟩
    · have : x = ((), s1) := g3
      rw [this]; exact ⟨rfl, rfl, rfl, rfl⟩
  rw [A.1, A.2.1, A.2.2.1, A.2.2.2, es]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The `restart` write** is a `Carry` step of the current thread. -/
theorem restart_carry {t : Tcb} (h : σ.kheap σ.curThread = some (.tcb t)) (ho : IdleSt t.tcbState)
    {x : Unit × State Unit} (hx : x ∈ ((setThreadState σ.curThread .restart : SMonad Unit Unit) σ).1) :
    Carry σ.curThread σ x.2 := by
  obtain ⟨e, hc, -, ha⟩ := setThreadState_shape h hx
  exact Carry.of_setState h (Or.inr (Or.inl rfl)) ho e hc (by rw [ha])

/-- The reply of a syscall error fits the message registers or the thread's buffer facts are there. -/
theorem errReply_kept (hp : PasRefined aag σ) {t : ObjRef} (hown : aag.objAbs t = aag.subject)
    (hb : BufFactsA σ t) (e : SyscallError) {x : Unit × State Unit}
    (h : x ∈ ((fl4ReplyFromKernelError false t (msgFromSyscallError e) : SMonad Unit Unit) σ).1) :
    Kept aag σ x.2 := by
  have h' : x ∈ ((replyFromKernel t ((msgFromSyscallError e).1, (msgFromSyscallError e).2) :
      SMonad Unit Unit) σ).1 := by
    simpa [fl4ReplyFromKernelError] using h
  exact replyFromKernel_own hp hown (Or.inr hb) h'

/-- **The invocation shell.** -/
theorem handleInvocation_shell (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ)
    (hv : VfhSpecA σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (htcb : ∃ t, σ.kheap σ.curThread = some (.tcb t) ∧ IdleSt t.tcbState) (hbuf : BufFactsA σ σ.curThread)
    (calling blocking donate first : Bool) (cptr : CapRef)
    (arm : ∀ (label : Data) (args : List Data) (slot : CslotPtr) (cap : Cap) (extracaps : List (Cap × CslotPtr))
      (buffer : Option ObjRef), LookedUp aag σ slot cap extracaps → ∀ r s',
      (r, s') ∈ ((fl4DecodeInvocation first label args cptr slot cap extracaps buffer :
        SEMonad Unit Fl4Invocation) σ).1 → DecPost aag σ blocking calling donate r s') :
    ∀ y ∈ ((fl4HandleInvocationR false calling blocking donate first cptr : PMonad Unit Unit) σ).1,
      Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  intro y hy
  have same : y.2 = σ → Integrity aag σ y.2 ∧ PasRefined aag y.2 := fun e => by
    rw [e]; exact ⟨Integrity.refl _ _, hp⟩
  unfold fl4HandleInvocationR at hy
  -- thread and message info
  rcases bindE_mem hy with ⟨thread, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h1; simp at e'
  obtain ⟨a1, s1', g1, e1⟩ := liftE_mem h1
  have e1a : a1 = σ.curThread ∧ s1' = σ := by
    have : (a1, s1') = (σ.curThread, σ) := g1
    exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
  have et : thread = σ.curThread := (Except.ok.inj (Prod.mk.inj e1).1).trans e1a.1
  have es1 : s1 = σ := (Prod.mk.inj e1).2.trans e1a.2
  rw [et, es1] at h2
  clear h1 g1 e1 e1a et es1
  rcases bindE_mem h2 with ⟨info, s2, h3, h4⟩ | ⟨e, s2, h3, h4⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h3; simp at e'
  have es2 : s2 = σ := by
    obtain ⟨a, s', g, e⟩ := liftE_mem h3
    exact (Prod.mk.inj e).2.trans ((roGetMessageInfo σ.curThread).ro σ _ g)
  rw [es2] at h4
  clear h2 h3 es2
  unfold syscall at h4
  -- the lookups
  rcases bindE_mem h4 with ⟨rf, s3, h5, h6⟩ | ⟨e, s3, h5, h6⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h5; simp at e'
  obtain ⟨rf', s3', g5, e5⟩ := liftE_mem h5
  have erf : rf = rf' := Except.ok.inj (Prod.mk.inj e5).1
  have es3 : s3 = s3' := (Prod.mk.inj e5).2
  rw [← erf, ← es3] at g5
  clear h4 h5 e5 erf es3
  have L0 : IsROE (do
      let (cap, slot) ← capFaultOnFailure (ofBl cptr) false <| lookupCapAndSlot σ.curThread cptr
      let buffer ← NonDetE.liftE <| lookupIpcBuffer false σ.curThread
      let extracaps ← lookupExtraCaps σ.curThread buffer info
      NonDetE.returnOk (slot, cap, extracaps, buffer) :
      FMonad Unit (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)) := by
    have : IsRO (lookupIpcBuffer false σ.curThread : SMonad Unit (Option ObjRef)) := lookupIpcBuffer_ro _ _
    roe
  have es3 : s3 = σ := L0.ro σ _ g5
  rw [es3] at h6 g5
  clear es3
  cases rf with
  | error f =>
    -- capability fault
    obtain ⟨a, s', g, e⟩ := liftE_mem h6
    have ey : y.2 = s' := (Prod.mk.inj e).2
    rw [ey]
    by_cases hbl : blocking = true
    · have g' : (a, s') ∈ ((handleFault σ.curThread f : SMonad Unit Unit) σ).1 := by
        simpa [NonDet.when, hbl] using g
      exact handleFault_cur hm hp I hv hown g'
    · have g' : (a, s') = ((), σ) := by
        have : (a, s') ∈ ((NonDet.pure () : SMonad Unit Unit) σ).1 := by
          dsimp only [NonDet.when] at g
          rw [if_neg hbl] at g
          exact g
        exact this
      rw [(Prod.mk.inj g').2]
      exact ⟨Integrity.refl _ _, hp⟩
  | ok a =>
    obtain ⟨slot, cap, extracaps, buffer⟩ := a
    have LU : LookedUp aag σ slot cap extracaps := by
      rcases bindE_mem g5 with ⟨⟨c1, sl1⟩, t1, k1, k2⟩ | ⟨e, t1, k1, k2⟩
      swap
      · cases (Prod.mk.inj k2).1
      have et1 : t1 = σ := (roeCapFault (ofBl cptr) false (lookupCapAndSlot σ.curThread cptr)).ro σ _ k1
      rw [et1] at k1 k2
      have kc : (Except.ok (c1, sl1), σ) ∈
          ((lookupCapAndSlot σ.curThread cptr : LFMonad Unit (Cap × CslotPtr)) σ).1 :=
        capFault_ok_mem k1
      obtain ⟨-, o1, o2, o3⟩ := lookupCapAndSlot_owned hp hown kc
      rcases bindE_mem k2 with ⟨buf, t2, k3, k4⟩ | ⟨e, t2, k3, k4⟩
      swap
      · cases (Prod.mk.inj k4).1
      have et2 : t2 = σ := by
        obtain ⟨b, s', g, e⟩ := liftE_mem k3
        exact (Prod.mk.inj e).2.trans ((lookupIpcBuffer_ro false σ.curThread).ro σ _ g)
      rw [et2] at k4
      rcases bindE_mem k4 with ⟨ex, t3, k5, k6⟩ | ⟨e, t3, k5, k6⟩
      swap
      · cases (Prod.mk.inj k6).1
      obtain ⟨-, ox⟩ := lookupExtraCaps_owned hp hown k5
      have er := returnOkE_mem k6
      have er1 := (Prod.mk.inj er).1
      cases er1
      exact ⟨⟨o3, o1, o2⟩, fun c hc => ⟨(ox c hc).2.2, (ox c hc).1, (ox c hc).2.1⟩⟩
    dsimp only at h6
    rcases bindE_mem h6 with ⟨re, s4, h7, h8⟩ | ⟨e, s4, h7, h8⟩
    swap
    · obtain ⟨_, _, _, e'⟩ := liftE_mem h7; simp at e'
    obtain ⟨re', s4', g7, e7⟩ := liftE_mem h7
    have ere : re = re' := Except.ok.inj (Prod.mk.inj e7).1
    have es4 : s4 = s4' := (Prod.mk.inj e7).2
    rw [← ere, ← es4] at g7
    clear h6 h7 e7 ere es4
    -- the decoder
    rcases bindE_mem g7 with ⟨args, t1, k1, k2⟩ | ⟨e, t1, k1, k2⟩
    swap
    · obtain ⟨_, _, _, e'⟩ := liftE_mem k1; simp at e'
    have et1 : t1 = σ := by
      obtain ⟨b, s', g, e⟩ := liftE_mem k1
      exact (Prod.mk.inj e).2.trans ((getMrs_ro σ.curThread buffer info).ro σ _ g)
    rw [et1] at k2
    have D := arm _ _ _ _ _ _ LU _ _ k2
    have K0 : Kept aag σ s4 := ⟨D.int, D.pas⟩
    cases re with
    | error err =>
      obtain ⟨a, s', g, e⟩ := liftE_mem h8
      have ey : y.2 = s' := (Prod.mk.inj e).2
      rw [ey]
      by_cases hc : calling = true
      · have g' : (a, s') ∈ ((fl4ReplyFromKernelError false σ.curThread (msgFromSyscallError err) :
            SMonad Unit Unit) s4).1 := by simpa [NonDet.when, hc] using g
        have K1 := errReply_kept D.pas hown D.buf err g'
        exact ⟨Integrity.trans K0.1 K1.1, K1.2⟩
      · have g' : (a, s') = ((), s4) := by
          have : (a, s') ∈ ((NonDet.pure () : SMonad Unit Unit) s4).1 := by
            dsimp only [NonDet.when] at g
            rw [if_neg hc] at g
            exact g
          exact this
        rw [(Prod.mk.inj g').2]
        exact K0
    | ok oper =>
      -- restart, perform, epilogue
      dsimp only at h8
      obtain ⟨t, ht, hidle⟩ := D.tcb
      rcases bindE_mem h8 with ⟨u, s5, h9, h10⟩ | ⟨e, s5, h9, h10⟩
      swap
      · obtain ⟨_, _, _, e'⟩ := liftE_mem h9; simp at e'
      obtain ⟨u', s5', g9, e9⟩ := liftE_mem h9
      have es5 : s5 = s5' := (Prod.mk.inj e9).2
      rw [← es5] at g9
      have K1 := setState_idle_kept hm D.pas hown (Or.inr (Or.inl rfl)) g9
      have C : Carry s4.curThread s4 s5 := by
        have g9' : (u', s5) ∈ ((setThreadState s4.curThread .restart : SMonad Unit Unit) s4).1 := by
          rw [D.cur]; exact g9
        exact restart_carry (by rw [D.cur]; exact ht) hidle g9'
      have hcd : s5.curDomain = s4.curDomain := (setThreadState_shape (σ := s4) (t := σ.curThread) ht g9).2.2.1
      have P := D.perf oper rfl s5 C hcd K1.2
      have K01 : Integrity aag σ s5 := Integrity.trans K0.1 K1.1
      rcases bindE_mem h10 with ⟨reply, s6, h11, h12⟩ | ⟨e, s6, h11, h12⟩
      swap
      · have R := P _ h11
        have ey : y.2 = s6 := (Prod.mk.inj h12).2
        rw [ey]
        exact ⟨Integrity.trans K01 R.1, R.2.1⟩
      have R := P _ h11
      have K2 : Integrity aag σ s6 := Integrity.trans K01 R.1
      obtain ⟨a, s7, g, e⟩ := liftE_mem h12
      have ey : y.2 = s7 := (Prod.mk.inj e).2
      rw [ey]
      obtain ⟨⟨state, t2⟩, m1, m2⟩ := bind_mem g
      have et2 : t2 = s6 := (roGetThreadState σ.curThread).ro s6 _ m1
      rw [et2] at m2
      cases state with
      | restart =>
        dsimp only at m2
        obtain ⟨⟨u1, t3⟩, n1, n2⟩ := bind_mem m2
        have K3 : Kept aag s6 t3 := by
          by_cases hc : calling = true
          · have n1' : (u1, t3) ∈ ((replyFromKernel σ.curThread (0, reply) : SMonad Unit Unit) s6).1 := by
              simpa [NonDet.when, hc] using n1
            exact replyFromKernel_own R.2.1 hown (R.2.2 reply rfl) n1'
          · have : (u1, t3) = ((), s6) := by
              have : (u1, t3) ∈ ((NonDet.pure () : SMonad Unit Unit) s6).1 := by
                dsimp only [NonDet.when] at n1
                rw [if_neg hc] at n1
                exact n1
              exact this
            rw [(Prod.mk.inj this).2]
            exact ⟨Integrity.refl _ _, R.2.1⟩
        have K4 := setState_idle_kept hm K3.2 hown (Or.inl rfl) n2
        exact ⟨Integrity.trans K2 (Integrity.trans K3.1 K4.1), K4.2⟩
      | _ =>
        have : (a, s7) = ((), s6) := m2
        rw [(Prod.mk.inj this).2]
        exact ⟨K2, R.2.1⟩

end

end Fl4Proofs.P4
