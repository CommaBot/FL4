/-
P4 (DESIGN.md §9), X2 W9 gate closure ①, x86: **the eleven syscall entries' integrity is not vacuous.**
The witness `σwN` is the root-thread state `σw` with the root TCB's CSpace root replaced by `nullCap` (and the root TCB's arch free, `AcWitSys.khA`). Its
post-`FAULT_IP` family `σwA nullCap a` has the same facts as the `σw` family (`AcWitSys`, with `CN nullCap`). On this state **every capability lookup of
the current thread fails** (`resolveAddressBits'` of a non-CNode root throws `invalidRoot`), so the first phase of each syscall faults (`lookupCapAndSlot_fail`,
`lookupPart_fail`) and the body ends in `handleFault` of the root thread (no fault handler: it is set inactive) or, for the non-blocking sends, in the
unchanged state; the `Recv` class faults the same way inside `handleRecv`. Each body therefore keeps `Integrity`, `PasRefined`, `Unb` and does not throw
(`sysN_res`), which gives the syscall event's `hIV` through `sys_iv` and the entry's top through `kernelEntrySys_integrity`.
**`hPost`** (the combined syscalls' body premise) is closed on the same family (`hPost_wit`).
**Scope:** the root CSpace root is `nullCap`. This only shows that the premises can be met together; it exercises no decode or perform arm, because the lookup
never succeeds. `ArmEnv`, `ArmFacts`, `ArmRest` / `RestHooks` of the generic body lemmas are not instantiated.
Named premise: `OpaqueWX` only.
-/
import Fl4Proofs.P4.AcWitSys
import Fl4Proofs.P4.AcEntryComb
import Fl4Proofs.P4.AcEntryRecv

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open Classical Fl4AcBase Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P3.VirtR7e Fl4Proofs.P3.VirtAgree Fl4Proofs.P3.VirtR7eK Fl4Proofs.P3.VirtScope8

noncomputable section

/-- The outcome facts of a syscall body. -/
def Res (σ : State Unit) (y : Except Unit Unit × State Unit) : Prop :=
  Integrity witAagS σ y.2 ∧ PasRefined witAagS y.2 ∧ Unb y.2 ∧ ∀ e, y.1 ≠ Except.error e

def ResS (σ : State Unit) (x : Unit × State Unit) : Prop :=
  Integrity witAagS σ x.2 ∧ PasRefined witAagS x.2 ∧ Unb x.2

/-! ## Every lookup of the root thread fails -/

theorem resolve_null (cptr : CapRef) {σ : State Unit} {y : Except LookupFailure (CslotPtr × CapRef) × State Unit}
    (h : y ∈ ((resolveAddressBits (Z := Unit) (.nullCap, cptr) : LFMonad Unit (CslotPtr × CapRef)) σ).1) :
    ∃ e, y = (Except.error e, σ) := by
  have e : (resolveAddressBits (Z := Unit) (.nullCap, cptr)) = NonDetE.throwError .invalidRoot := by
    unfold resolveAddressBits
    rw [resolveAddressBits']
  rw [e] at h
  exact ⟨_, throwE_mem h⟩

theorem lookupSlot_fail {σ : State Unit} {a : ArchTcb} (hk : σ.kheap = khA .nullCap a) (cptr : CapRef) :
    ∀ y ∈ ((lookupSlotForThread (Z := Unit) rT.bv cptr : LFMonad Unit (CslotPtr × CapRef)) σ).1,
      ∃ e, y = (Except.error e, σ) := by
  intro y hy
  unfold lookupSlotForThread at hy
  rcases bindE_mem hy with ⟨tcb, s2, g1, g2⟩ | ⟨e, s2, g1, g2⟩
  · obtain ⟨tc, s2', g1', e1⟩ := liftE_mem g1
    obtain ⟨hk1, es⟩ := getsTheTcb_mem g1'
    have et : tcb = tc := Except.ok.inj (Prod.mk.inj e1).1
    have es2 : s2 = σ := (Prod.mk.inj e1).2.trans es
    rw [hk, khA_rT] at hk1
    have e3 : ({ rootTcbV with tcbCtable := .nullCap, tcbArch := a } : Tcb) = tc := KernelObject.tcb.inj (Option.some.inj hk1)
    have hct : tcb.tcbCtable = .nullCap := by rw [et, ← e3]
    rw [es2, hct] at g2
    exact resolve_null cptr g2
  · obtain ⟨_, _, _, e'⟩ := liftE_mem g1
    simp at e'

theorem lookupCapAndSlot_fail {σ : State Unit} {a : ArchTcb} (hk : σ.kheap = khA .nullCap a) (cptr : CapRef) :
    ∀ y ∈ ((lookupCapAndSlot (Z := Unit) rT.bv cptr : LFMonad Unit (Cap × CslotPtr)) σ).1, ∃ e, y = (Except.error e, σ) := by
  intro y hy
  unfold lookupCapAndSlot at hy
  rcases bindE_mem hy with ⟨⟨slot, cr⟩, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · obtain ⟨e, he⟩ := lookupSlot_fail hk cptr _ h1
    cases (Prod.mk.inj he).1
  · have es : s1 = σ := (roeLookupSlotForThread rT.bv cptr).ro σ _ h1
    exact ⟨e, by rw [h2, es]⟩

theorem lookupCap_fail {σ : State Unit} {a : ArchTcb} (hk : σ.kheap = khA .nullCap a) (cptr : CapRef) :
    ∀ y ∈ ((lookupCap (Z := Unit) rT.bv cptr : LFMonad Unit Cap) σ).1, ∃ e, y = (Except.error e, σ) := by
  intro y hy
  unfold lookupCap at hy
  rcases bindE_mem hy with ⟨⟨slot, cr⟩, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · obtain ⟨e, he⟩ := lookupSlot_fail hk cptr _ h1
    cases (Prod.mk.inj he).1
  · have es : s1 = σ := (roeLookupSlotForThread rT.bv cptr).ro σ _ h1
    exact ⟨e, by rw [h2, es]⟩

theorem lookupPart_fail {σ : State Unit} {a : ArchTcb} (hk : σ.kheap = khA .nullCap a) (cptr : CapRef) (info : MessageInfo) :
    ∀ y ∈ ((lookupPart rT.bv cptr info : FMonad Unit _) σ).1, (∃ f, y.1 = Except.error f) ∧ y.2 = σ := by
  intro y hy
  unfold lookupPart at hy
  rcases bindE_mem hy with ⟨⟨cap, slot⟩, t1, k1, k2⟩ | ⟨e, t1, k1, k2⟩
  · obtain ⟨e, he⟩ := lookupCapAndSlot_fail hk cptr _ (capFault_ok_mem k1)
    cases (Prod.mk.inj he).1
  · have es : t1 = σ := (roeCapFault (ofBl cptr) false (lookupCapAndSlot rT.bv cptr)).ro σ _ k1
    rw [k2, es]
    exact ⟨⟨e, rfl⟩, rfl⟩

/-! ## The bodies -/

theorem faultRes {σ : State Unit} {a : ArchTcb} (hk : σ.kheap = khA .nullCap a) (hcur : σ.curThread = rT.bv) (ex : Fault)
    {x : Unit × State Unit} (g : x ∈ ((handleFault σ.curThread ex : SMonad Unit Unit) σ).1) : ResS σ x := by
  have hp := witAagS_refined σ
  have I := σwA_ipcInv (Or.inl rfl) hk hcur
  have V := σwA_vfh hk
  have K := handleFault_cur (aag := witAagS) trivial hp I V rfl g
  refine ⟨K.1, K.2, ?_⟩
  rw [hcur] at g
  exact handleFault_unb (unb_khA hk) (fh_cap_null_A hk) ex g

theorem invR_res {σ : State Unit} {a : ArchTcb} (hk : σ.kheap = khA .nullCap a) (hcur : σ.curThread = rT.bv)
    (rep calling blocking donate first : Bool) (cptr : CapRef) :
    ∀ y ∈ ((fl4HandleInvocationR rep calling blocking donate first cptr : PMonad Unit Unit) σ).1,
      Res σ y ∧ (blocking = false → y.2 = σ) := by
  intro y hy
  unfold fl4HandleInvocationR at hy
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
  rcases bindE_mem h4 with ⟨rf, s3, h5, h6⟩ | ⟨e, s3, h5, h6⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h5; simp at e'
  obtain ⟨rf', s3', g5, e5⟩ := liftE_mem h5
  have erf : rf = rf' := Except.ok.inj (Prod.mk.inj e5).1
  have es3 : s3 = s3' := (Prod.mk.inj e5).2
  rw [← erf, ← es3] at g5
  clear h4 h5 e5 erf es3
  have g5' : (rf, s3) ∈ ((lookupPart rT.bv cptr info : FMonad Unit _) σ).1 := by
    rw [← hcur]; exact g5
  obtain ⟨⟨f, hf⟩, hs3⟩ := lookupPart_fail hk cptr info _ g5'
  subst hf
  have hs3' : s3 = σ := hs3
  rw [hs3'] at h6
  obtain ⟨a', s', g, e⟩ := liftE_mem h6
  have ey : y.2 = s' := (Prod.mk.inj e).2
  have ey1 : y.1 = Except.ok a' := (Prod.mk.inj e).1
  by_cases hbl : blocking = true
  · have g' : (a', s') ∈ ((handleFault σ.curThread f : SMonad Unit Unit) σ).1 := by
      simpa [NonDet.when, hbl] using g
    have K := faultRes hk hcur f g'
    exact ⟨⟨by rw [ey]; exact K.1, by rw [ey]; exact K.2.1, by rw [ey]; exact K.2.2, fun e h => by rw [ey1] at h; cases h⟩,
      fun h => by rw [hbl] at h; cases h⟩
  · have g' : (a', s') = ((), σ) := by
      have : (a', s') ∈ ((NonDet.pure () : SMonad Unit Unit) σ).1 := by
        dsimp only [NonDet.when] at g
        rw [if_neg hbl] at g
        exact g
      exact this
    have es : s' = σ := (Prod.mk.inj g').2
    have hy2 : y.2 = σ := ey.trans es
    exact ⟨⟨by rw [hy2]; exact Integrity.refl _ _, by rw [hy2]; exact witAagS_refined σ, by rw [hy2]; exact unb_khA hk,
      fun e h => by rw [ey1] at h; cases h⟩, fun _ => hy2⟩

theorem recv_res {σ : State Unit} {a : ArchTcb} (hk : σ.kheap = khA .nullCap a) (hcur : σ.curThread = rT.bv)
    (blocking canReply : Bool) {x : Unit × State Unit} (hx : x ∈ ((handleRecv blocking canReply : SMonad Unit Unit) σ).1) :
    ResS σ x := by
  unfold handleRecv at hx
  obtain ⟨⟨thread, s1⟩, h1, h2⟩ := bind_mem hx
  have e1 : (thread, s1) = (σ.curThread, σ) := h1
  obtain ⟨et, es1⟩ := Prod.mk.inj e1
  rw [et, es1] at h2
  obtain ⟨⟨cptr, s2⟩, h3, h4⟩ := bind_mem h2
  have es2 : s2 = σ := by
    unfold NonDet.liftM at h3
    obtain ⟨⟨v, s3⟩, k1, k2⟩ := bind_mem h3
    have e2 : s2 = s3 := (Prod.mk.inj (show (cptr, s2) = (dataToCptr v, s3) from k2)).2
    rw [e2]; exact asUser_getRegister_state k1
  rw [es2] at h4
  unfold NonDetE.catch at h4
  obtain ⟨⟨res, s3⟩, g1, g2⟩ := bind_mem h4
  rcases bindE_mem g1 with ⟨epCap, s4, k1, k2⟩ | ⟨f, s4, k1, k2⟩
  · exfalso
    have k1' : (Except.ok epCap, s4) ∈ ((capFaultOnFailure (ofBl cptr) true (lookupCap rT.bv cptr) : FMonad Unit Cap) σ).1 := by
      rw [← hcur]; exact k1
    have := lookupCap_fail (a := a) hk cptr _ (capFault_ok_mem k1')
    obtain ⟨e, he⟩ := this
    cases (Prod.mk.inj he).1
  · have es4 : s4 = σ := (roeCapFault (ofBl cptr) true (lookupCap σ.curThread cptr)).ro σ _ k1
    have e2 : res = Except.error f ∧ s3 = σ := ⟨(Prod.mk.inj k2).1, (Prod.mk.inj k2).2.trans es4⟩
    rw [e2.1, e2.2] at g2
    exact faultRes hk hcur f g2

theorem send_res {σ : State Unit} {a : ArchTcb} (hk : σ.kheap = khA .nullCap a) (hcur : σ.curThread = rT.bv)
    (reg : Register) (rep calling blocking donate : Bool) :
    ∀ y ∈ ((do let cptr ← NonDetE.liftE (getCapReg reg : SMonad Unit CapRef)
               fl4HandleInvocationR rep calling blocking donate false cptr : PMonad Unit Unit) σ).1, Res σ y := by
  intro y hy
  rcases bindE_mem hy with ⟨cptr, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h1; simp at e'
  obtain ⟨c', s', g, e⟩ := liftE_mem h1
  have es : s1 = σ := (Prod.mk.inj e).2.trans ((roGetCapReg reg).ro σ _ g)
  rw [es] at h2
  exact (invR_res hk hcur rep calling blocking donate false cptr y h2).1

theorem recvP_res {σ : State Unit} {a : ArchTcb} (hk : σ.kheap = khA .nullCap a) (hcur : σ.curThread = rT.bv)
    (blocking canReply : Bool) :
    ∀ y ∈ ((withoutPreemption (handleRecv blocking canReply : SMonad Unit Unit) : PMonad Unit Unit) σ).1, Res σ y := by
  intro y hy
  obtain ⟨a', s', h, e⟩ := liftE_mem hy
  rw [e]
  have R := recv_res hk hcur blocking canReply h
  exact ⟨R.1, R.2.1, R.2.2, fun e h => by cases h⟩

theorem comb_res {σ : State Unit} {a : ArchTcb} (hk : σ.kheap = khA .nullCap a) (hcur : σ.curThread = rT.bv)
    (reg : Register) (b2 c2 : Bool) :
    ∀ y ∈ ((do let r ← withoutPreemption (getCapReg reg : SMonad Unit CapRef)
               fl4HandleInvocationR (Z := Unit) true false false true true r
               withoutPreemption (handleRecv b2 c2 : SMonad Unit Unit) : PMonad Unit Unit) σ).1, Res σ y := by
  intro y hy
  rcases bindE_mem hy with ⟨r, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h1; simp at e'
  obtain ⟨c', s', g, e⟩ := liftE_mem h1
  have es : s1 = σ := (Prod.mk.inj e).2.trans ((roGetCapReg reg).ro σ _ g)
  rw [es] at h2
  rcases bindE_mem h2 with ⟨u, s2, k1, k2⟩ | ⟨e, s2, k1, k2⟩
  · have R := invR_res hk hcur true false false true true r _ k1
    have es2 : s2 = σ := R.2 rfl
    rw [es2] at k2
    exact recvP_res hk hcur b2 c2 y k2
  · have R := invR_res hk hcur true false false true true r _ k1
    exact absurd rfl (R.1.2.2.2 e)

/-- **`hPost` of the three combined syscalls' bodies, closed on the witness family**: the first half is a non-blocking invocation whose lookup
fails, so it leaves the state unchanged. -/
theorem hPost_wit {a : ArchTcb} (τ : State Unit) (hk : τ.kheap = khA .nullCap a) (hcur : τ.curThread = rT.bv) (reg : Register) (rep : Bool) :
    ∀ cptr τ2, (cptr, τ) ∈ ((getCapReg reg : SMonad Unit CapRef) τ).1 →
      (Except.ok (), τ2) ∈ ((fl4HandleInvocationR rep false false true true cptr : PMonad Unit Unit) τ).1 →
      IpcInvA τ2 ∧ VfhSpecA τ2 ∧ witAagS.objAbs τ2.curThread = witAagS.subject := by
  intro cptr τ2 _ h
  have e : τ2 = τ := (invR_res hk hcur rep false false true true cptr _ h).2 rfl
  rw [e]
  exact ⟨σwA_ipcInv (Or.inl rfl) hk hcur, σwA_vfh hk, rfl⟩

theorem sysN_res {a : ArchTcb} (τ : State Unit) (hk : τ.kheap = khA .nullCap a) (hcur : τ.curThread = rT.bv) (sc : Syscall) :
    ∀ y ∈ ((fl4HandleSyscall (Z := Unit) true sc : PMonad Unit Unit) τ).1, Res τ y := by
  intro y hy
  cases sc with
  | sysSend => exact send_res hk hcur cap_register true false true false y hy
  | sysNBSend => exact send_res hk hcur cap_register true false false false y hy
  | sysCall => exact send_res hk hcur cap_register true true true true y hy
  | sysRecv => exact recvP_res hk hcur true true y hy
  | sysYield => exact sysYield_res .nullCap a τ hk true y hy
  | sysReplyRecv => exact comb_res hk hcur replyRegister true true y hy
  | sysNBSendRecv => exact comb_res hk hcur nbsendRecvDest true true y hy
  | sysNBSendWait => exact comb_res hk hcur replyRegister true false y hy
  | sysWait => exact recvP_res hk hcur true false y hy
  | sysNBWait => exact recvP_res hk hcur false false y hy
  | sysNBRecv => exact recvP_res hk hcur false true y hy

/-! ## The entry -/

/-- The witness state: `σw` with the root CSpace root `nullCap`. -/
def σwN : State Unit := σwA .nullCap rootTcbV.tcbArch

theorem scopeN (hc : WClockX) (sc : Syscall) : ScopeE8 sc σwN := by
  intro w hw t ht reg hreg cptr t' hm
  unfold OffRoute6
  intro info a args u hdp
  obtain ⟨a0, e0⟩ := faultIP_shapeC hw
  obtain ⟨t1, h1, h2⟩ := ht
  rw [e0] at h1
  obtain ⟨hk1, hcur1⟩ := updateTimeStamp_cur (show ((), t1) ∈ _ from h1)
  have R := checkBudgetRestart_spec (aag := witAagS) trivial (witAagS_refined t1) (σwA_budgetSuff hc .nullCap a0 _ h1) rfl
    (true, t) h2
  have et : t = t1 := R.2.2 rfl
  have hkt : t.kheap = khA .nullCap a0 := by rw [et]; exact hk1
  have hct : t.curThread = rT.bv := by rw [et]; exact hcur1
  have et' : t' = t := (roGetCapReg reg).ro t _ hm
  obtain ⟨s1, t2, hi, hl, -⟩ := hdp
  have es1 : s1 = t' := (roGetMessageInfo t'.curThread).ro t' _ hi
  rw [es1] at hl
  have hk' : t'.kheap = khA .nullCap a0 := by rw [et']; exact hkt
  have hc' : t'.curThread = rT.bv := by rw [et']; exact hct
  have hl' : (Except.ok a, t2) ∈ ((lookupPart rT.bv cptr info : FMonad Unit _) t').1 := by rw [← hc']; exact hl
  obtain ⟨⟨f, hf⟩, -⟩ := lookupPart_fail hk' cptr info _ hl'
  cases hf

open fl4_core Fl4Proofs.P1 in
/-- **`kernelEntrySys_integrity` is not vacuous at any of the eleven syscalls** (module docstring). -/
theorem wit_sysN_integrity (O : OpaqueWX) {S : Type} {st : machine.Store S} [LawfulStore st] {A : Type} (n : I64)
    (sc : Syscall) (s : S) :
    witAagS.PolicyWf ∧ PasRefined witAagS σwN ∧ (witAagS.subject, Auth.control, false) ∉ witAagS.policy ∧
      EntryIntegrityX (st := st) (A := A) witAagS (S3Ev.sys n sc) s σwN := by
  haveI := O.hw
  refine ⟨witAagS_wf, witAagS_refined _, witAagS_nontrivial, ?_⟩
  refine kernelEntrySys_integrity (aag := witAagS) ((Fl4Proofs.P3.VirtWit10.hvk_iff_agree_w).2 O.agree) n sc s σwN
    (witAagS_refined _) rfl ?_ (scopeN O.clk sc) (PostW .nullCap) ?_ (sys_iv O.clk .nullCap sc fun a τ hk hcur => ?_)
  · intro w hw
    obtain ⟨a, e⟩ := faultIP_shapeC hw
    rw [e]; exact nr_σwA (Or.inl rfl) a
  · intro w hw
    exact faultIP_shapeC hw
  · intro y hy
    exact sysN_res τ hk hcur sc y hy

end

end Fl4Proofs.P4
