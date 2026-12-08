/-
P4 (DESIGN.md §9), X2 W4, x86: **`DecPost` per capability kind** for the invocation shell (`AcShellS3b`): the decoder's
inversion joined to the performed arm. Covered here: endpoint, Reply, SchedControl, Domain, IRQHandler (IRQControl: next). S2f's:
CNode, Untyped, arch. Premises: the policy flags, [P] constants.
-/
import Fl4Proofs.P4.AcReplyLenS3b
import Fl4Spec.Ext.Invocation
import Fl4Spec.Ext.Entry
import Fl4Proofs.P4.AcFinKppCarry
import Fl4Proofs.P4.AcShellS3b
import Fl4Proofs.P4.AcPerformArmsS3b
-- (dropped: AcCancelBadgedS3b)
-- (dropped: AcIrqFl4S3b)

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ σp : State Unit} {t0 : ObjRef}

theorem BufFactsA.carry {t : ObjRef} (h : BufFactsA σ t) (C : Carry t0 σ σp) : BufFactsA σp t := by
  obtain ⟨x, hx, al, nw⟩ := h
  obtain ⟨st, hx', -⟩ := C.tcbF t x hx
  exact ⟨_, hx', al, nw⟩

theorem VfhSpecA.carry (h : VfhSpecA σ) (C : Carry t0 σ σp) : VfhSpecA σp := by
  intro t x' hk
  obtain ⟨x, h0, st, rfl, -⟩ := C.tcbB t x' hk
  exact h t x h0

/-- The facts at the invocation's start that every arm shares. -/
structure ArmFacts (aag : PASX L) (σ : State Unit) : Prop where
  pas : PasRefined aag σ
  ipc : IpcInvA σ
  vfh : VfhSpecA σ
  own : aag.objAbs σ.curThread = aag.subject
  tcb : ∃ t, σ.kheap σ.curThread = some (.tcb t) ∧ IdleSt t.tcbState
  buf : BufFactsA σ σ.curThread
  kk : FinK'' σ

section
variable {blocking calling donate first : Bool} {label : Data} {args : List Data} {capIndex : CapRef}
  {slot : CslotPtr} {cap : Cap} {ex : List (Cap × CslotPtr)} {buffer : Option ObjRef}
  {r : Except SyscallError Fl4Invocation} {s' : State Unit}

theorem throw_no {α : Type} {e : SyscallError} {a : α} {s : State Unit} :
    (Except.ok a, s) ∉ ((NonDetE.throwError e : SEMonad Unit α) σ).1 := fun h => by
  have : (Except.ok a, s) = ((Except.error e : Except SyscallError α), σ) := h
  cases (Prod.mk.inj this).1

/-- The normal results of `m` satisfy `P`. -/
def OkP {α : Type} (P : α → Prop) (m : SEMonad Unit α) : Prop :=
  ∀ σ : State Unit, ∀ x ∈ (m σ).1, ∀ a, x.1 = Except.ok a → P a

theorem OkP.bind {α β : Type} {P : β → Prop} {m : SEMonad Unit α} {f : α → SEMonad Unit β}
    (h : ∀ a, OkP P (f a)) : OkP P (m >>= f) := fun σ x hx b hb => by
  rcases bindE_mem hx with ⟨a, s1, -, g⟩ | ⟨e, s1, -, g⟩
  · exact h a s1 x g b hb
  · rw [g] at hb; cases hb

theorem OkP.returnOk {α : Type} {P : α → Prop} (a : α) (h : P a) : OkP P (NonDetE.returnOk a : SEMonad Unit α) :=
  fun σ x hx b hb => by
    have : x = (Except.ok a, σ) := hx
    rw [this] at hb
    cases hb; exact h

theorem OkP.err {α : Type} {P : α → Prop} (e : SyscallError) : OkP P (NonDetE.throwError e : SEMonad Unit α) :=
  fun σ x hx a ha => by
    have : x = (Except.error e, σ) := hx
    rw [this] at ha; cases ha

theorem OkP.ite0 {α : Type} {P : α → Prop} {c : Prop} {inst : Decidable c} {A B : SEMonad Unit α}
    (h1 : OkP P A) (h2 : OkP P B) : OkP P (@ite _ c inst A B) := by
  by_cases h : c
  · rw [if_pos h]; exact h1
  · rw [if_neg h]; exact h2

/-- Not a `readRegisters` invocation. -/
def NotRead (i : TcbInvocation) : Prop := ∀ a b c d, i ≠ .readRegisters a b c d

theorem decodeTcb_notRead (label : Data) (args : List Data) (cap : Cap) (slot : CslotPtr) (ex : List (Cap × CslotPtr))
    (hl : genInvocationType label ≠ .tcbReadRegisters) :
    OkP NotRead (decodeTcbInvocation label args cap slot ex : SEMonad Unit TcbInvocation) := by
  unfold decodeTcbInvocation
  generalize genInvocationType label = g at hl ⊢
  cases g
  case tcbReadRegisters => exact absurd rfl hl
  all_goals
    dsimp only
    (try unfold decodeWriteRegisters)
    (try unfold decodeCopyRegisters)
    (try unfold decodeTcbConfigure)
    (try unfold decodeSetPriority)
    (try unfold decodeSetMcpriority)
    (try unfold decodeSetSchedParams)
    (try unfold decodeSetTimeoutEp)
    (try unfold decodeSetIpcBuffer)
    (try unfold decodeSetSpace)
    (try unfold decodeBindNotification)
    (try unfold decodeUnbindNotification)
    (try unfold decodeSetTlsBase)
    (try unfold decodeSetFlags)
    repeat' (first
      | exact OkP.returnOk _ (fun _ _ _ _ e => by cases e)
      | exact OkP.err _
      | refine OkP.bind (fun _ => ?_)
      | refine OkP.ite0 ?_ ?_
      | split
      | dsimp only)

/-- **A decoded `readRegisters` does not name the current thread** (l4v `decode_read_registers`). -/
theorem decode_read_ne {first : Bool} {label : Data} {args : List Data} {capIndex : CapRef} {slot : CslotPtr} {cap : Cap}
    {ex : List (Cap × CslotPtr)} {buffer : Option ObjRef} {σ s' : State Unit} {src : ObjRef} {sus : Bool}
    {n : Word} {ar : ArchCopyRegisterSets}
    (h : (Except.ok (Fl4Invocation.invokeTCB (.readRegisters src sus n ar)), s') ∈
      ((fl4DecodeInvocation first label args capIndex slot cap ex buffer : SEMonad Unit Fl4Invocation) σ).1) :
    σ.curThread ≠ src := by
  cases cap
  case threadCap t =>
    unfold fl4DecodeInvocation at h
    dsimp only at h
    split at h
    · exact absurd h throw_no
    unfold fl4DecodeTcbInvocation at h
    split at h
    · obtain ⟨_, e, -⟩ := liftME_ok h; cases e
    cases hx : fl4TcbExtLabelOf label with
    | some l =>
      rw [hx] at h
      obtain ⟨_, e, -⟩ := liftME_ok h; cases e
    | none =>
    rw [hx] at h
    obtain ⟨inv, e, hi⟩ := liftME_ok h
    have e' : inv = .readRegisters src sus n ar := (Fl4Invocation.invokeTCB.inj e).symm
    subst e'
    by_cases hl : genInvocationType label = .tcbReadRegisters
    · unfold decodeTcbInvocation at hi
      rw [hl] at hi
      replace hi : (Except.ok (TcbInvocation.readRegisters src sus n ar), s') ∈
          ((decodeReadRegisters args (.threadCap t) : SEMonad Unit TcbInvocation) σ).1 := hi
      unfold decodeReadRegisters at hi
      rcases args with _ | ⟨fl, _ | ⟨m, rest⟩⟩
      · exact absurd hi throw_no
      · exact absurd hi throw_no
      unfold rangeCheck at hi
      dsimp only at hi
      obtain ⟨-, hi⟩ := bindE_unless hi
      replace hi := bindE_ret hi
      rcases bindE_mem hi with ⟨self, s1, g1, g2⟩ | ⟨er, s1, -, g2⟩
      swap
      · cases (Prod.mk.inj g2).1
      obtain ⟨a, s2, ha, e2⟩ := liftE_mem g1
      have ea : (a, s2) = (σ.curThread, σ) := ha
      have es : self = σ.curThread := by
        have := (Except.ok.inj (Prod.mk.inj e2).1)
        rw [this]; exact (Prod.mk.inj ea).1
      obtain ⟨hne, g3⟩ := bindE_when g2
      obtain ⟨hinv, -⟩ := returnOkE_ok g3
      have hsrc : src = t := by
        simp only [TcbInvocation.readRegisters.injEq] at hinv
        exact hinv.1
      rw [hsrc, ← es]
      exact fun c => hne c.symm
    · exact absurd rfl (decodeTcb_notRead label args _ slot ex hl σ _ hi _ rfl src sus n ar)
  all_goals
    unfold fl4DecodeInvocation at h
    dsimp only at h
    (try split at h)
    all_goals first
      | exact absurd h throw_no
      | exact absurd (Prod.mk.inj (returnOkE_mem h)).1 (by simp)
      | (obtain ⟨_, e, -⟩ := liftME_ok h; simp at e)

/-- **`DecPost` for a read-only decoder run**: only `Integrity ∧ PasRefined` of the performed arm is left. -/
theorem decPost_ro (F : ArmFacts aag σ)     (h : (r, s') ∈ ((fl4DecodeInvocation first label args capIndex slot cap ex buffer :
      SEMonad Unit Fl4Invocation) σ).1)
    (perf : ∀ oper, (Except.ok oper, σ) ∈ ((fl4DecodeInvocation first label args capIndex slot cap ex buffer :
        SEMonad Unit Fl4Invocation) σ).1 → ∀ σp : State Unit, Carry σ.curThread σ σp →
        σp.curDomain = σ.curDomain → PasRefined aag σp →
      ∀ y ∈ ((fl4PerformInvocation blocking calling donate oper : PMonad Unit (List Data)) σp).1,
        Integrity aag σp y.2 ∧ PasRefined aag y.2) :
    DecPost aag σ blocking calling donate r s' := by
  have es : s' = σ :=
    (roe_fl4DecodeInvocation first label args capIndex slot cap ex buffer).ro σ _ h
  subst es
  refine ⟨Integrity.refl _ _, F.pas, rfl, F.buf, F.tcb, fun oper er σp C hcd hpp y hy => ?_⟩
  subst er
  have R := perf oper h σp C hcd hpp y hy
  refine ⟨R.1, R.2, fun rep hr => ?_⟩
  exact perform_reply_ok _ _ _ _ (F.buf.carry C) (fun src sus n ar e => decode_read_ne (e ▸ h)) y hy rep hr

/-- A decoder that only fails. -/
theorem decPost_fail (F : ArmFacts aag σ)     (h : (r, s') ∈ ((fl4DecodeInvocation first label args capIndex slot cap ex buffer :
      SEMonad Unit Fl4Invocation) σ).1)
    (no : ∀ oper s, (Except.ok oper, s) ∉ ((fl4DecodeInvocation first label args capIndex slot cap ex buffer :
      SEMonad Unit Fl4Invocation) σ).1) : DecPost aag σ blocking calling donate r s' :=
  decPost_ro F h fun oper ho => absurd ho (no oper σ)

theorem domainConfigure_notSet (args : List Data) :
    OkP (fun i => ∀ p d, i ≠ DomainInvocation.invokeDomainSet p d)
      (decodeDomainScheduleConfigure args : SEMonad Unit DomainInvocation) := by
  unfold decodeDomainScheduleConfigure
  repeat' (first
    | exact OkP.returnOk _ (fun _ _ e => by cases e)
    | refine OkP.bind (fun _ => ?_))

theorem domainStart_notSet (args : List Data) :
    OkP (fun i => ∀ p d, i ≠ DomainInvocation.invokeDomainSet p d)
      (decodeDomainScheduleSetStart args : SEMonad Unit DomainInvocation) := by
  unfold decodeDomainScheduleSetStart
  repeat' (first
    | exact OkP.returnOk _ (fun _ _ e => by cases e)
    | refine OkP.bind (fun _ => ?_))

variable (F : ArmFacts aag σ) (LU : LookedUp aag σ slot cap ex)
    (h : (r, s') ∈ ((fl4DecodeInvocation first label args capIndex slot cap ex buffer :
    SEMonad Unit Fl4Invocation) σ).1)
include F LU h

theorem decPost_endpoint (hm : aag.mayEditReadyQueues) {p : ObjRef} {b : Badge} {R : CapRights}
    (hc : cap = .endpointCap p b R) : DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  split at ho
  · rename_i hs
    have e := returnOkE_mem ho
    have eo := Except.ok.inj (Prod.mk.inj e).1
    subst eo
    exact perform_endpoint hm hpp F.ipc C F.own LU.cap hs hy
  · exact absurd ho throw_no

theorem decPost_reply (hm : aag.mayEditReadyQueues) {p : ObjRef} {R : CapRights}
    (hc : cap = .replyCap p R) : DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  have e := returnOkE_mem ho
  have eo := Except.ok.inj (Prod.mk.inj e).1
  subst eo
  exact perform_reply_t hm hpp F.ipc C F.own (F.vfh.carry C) LU.cap hy


theorem decPost_schedControl (hmq : aag.mayEditReadyQueues) (hc : cap = .schedControlCap) :
    DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  split at ho
  · exact absurd ho throw_no
  obtain ⟨inv, eo, hi⟩ := liftME_ok ho
  subst eo
  refine perform_schedControl hmq F.pas hpp (fun c hcm => ?_) hi hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hcm
  exact HeldOwned.of_slot (LU.extra x hx).own (LU.extra x hx).cap

theorem decPost_domain [X86HwP] (hmq : aag.mayEditReadyQueues) (hmd : aag.mayChangeDomains) (hc : cap = .domainCap) :
    DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  split at ho
  · exact absurd ho throw_no
  obtain ⟨inv, eo, hi⟩ := liftME_ok ho
  subst eo
  have set : ∀ ptr d, inv = .invokeDomainSet ptr d → aag.objAbs ptr = aag.subject := fun ptr d ei => by
    unfold decodeDomainInvocation at hi
    generalize genInvocationType label = g at hi
    cases g with
    | domainSetSet =>
      obtain ⟨-, p', d', ei', own⟩ := decodeDomainSet_owned F.pas
        (fun c hcm => HeldOwned.of_slot (LU.extra c hcm).own (LU.extra c hcm).cap) hi
      rw [ei] at ei'
      simp only [DomainInvocation.invokeDomainSet.injEq] at ei'
      rw [ei'.1]; exact own
    | domainScheduleConfigure => exact absurd ei (domainConfigure_notSet args σ _ hi inv rfl ptr d)
    | domainScheduleSetStart => exact absurd ei (domainStart_notSet args σ _ hi inv rfl ptr d)
    | _ => exact absurd hi throw_no
  unfold fl4PerformInvocation at hy
  obtain ⟨a, s1, ha, e⟩ := liftE_mem hy
  have ey : y.2 = s1 := (Prod.mk.inj e).2
  obtain ⟨⟨u, s2⟩, h1, h2⟩ := bind_mem ha
  have e2 : s1 = s2 := (Prod.mk.inj (pure_mem h2)).2
  rw [ey, e2]
  exact invokeDomain_of_mayChange hmq hpp.wf hmd _ (fun t d' ei => set t d' ei)
    σp hpp _ h1


theorem decPost_irqHandler [X86HwP] {irq : Irq} (hc : cap = .irqHandlerCap irq)
    (hm : aag.mayEditReadyQueues) :
    DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  obtain ⟨inv, eo, hi⟩ := liftME_ok ho
  subst eo
  exact perform_irqHandler F.pas hpp C (HeldOwned.of_slot LU.cap.own LU.cap.cap)
    (fun c hcm => ⟨(LU.extra c hcm).own, (LU.extra c hcm).cap⟩) hm (F.kk.carry C) hi hy


end

end

end Fl4Proofs.P4
