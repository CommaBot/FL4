/-
P4 (DESIGN.md §9), S3b, AArch64: **`DecPost` per capability kind** for the invocation shell (`AcShellS3b`): the
decoder's inversion joined to the performed arm. Covered here: endpoint, Reply, CNode, SchedControl, Domain, FL4
IRQControl, arch (all but VCPU InjectIRQ) and the cap kinds that only fail. Not yet covered: notification,
IRQHandler, TCB, SchedContext, Untyped, VCPU InjectIRQ.

Premises carried: `ArchInvOk` **[W]**, `FinRest` (S2f's hook), `ArchFinOk` **[W]**, the policy flags, [P] constants.
New module.
-/
import Fl4ProofsA64.P4.AcFinKppCarry
import Fl4ProofsA64.P4.AcShellS3b
import Fl4ProofsA64.P4.AcArchWireS3b
import Fl4ProofsA64.P4.AcPerformArmsS3b
import Fl4ProofsA64.P4.AcCancelBadgedS3b
import Fl4ProofsA64.P4.AcIrqFl4S3b

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ σp : State Unit} {t0 : ObjRef}

theorem BufFactsA.carry {t : ObjRef} (h : BufFactsA σ t) (C : Carry t0 σ σp) : BufFactsA σp t := by
  obtain ⟨x, hx, al, nw⟩ := h
  obtain ⟨st, hx', -⟩ := C.tcbF t x hx
  exact ⟨_, hx', al, nw⟩

theorem VfhSpecA.carry (h : VfhSpecA σ) (C : Carry t0 σ σp) : VfhSpecA σp := by
  intro t x' hk
  obtain ⟨x, h0, st, rfl, -⟩ := C.tcbB t x' hk
  exact h t x h0

/-- The facts at the invocation's start that every arm shares. -/
structure ArmFacts (aag : PASA L) (σ : State Unit) : Prop where
  pas : PasRefined aag σ
  ipc : IpcInvA σ
  vfh : VfhSpecA σ
  own : aag.objAbs σ.curThread = aag.subject
  tcb : ∃ t, σ.kheap σ.curThread = some (.tcb t) ∧ IdleSt t.tcbState
  buf : BufFactsA σ σ.curThread
  entry : ArchEntryA σ

theorem ArmFacts.kk {L : Type} {aag : PASA L} {σ : State Unit} (F : ArmFacts aag σ) : FinK'' σ := by
  obtain ⟨S, st, inst, A, ar, nA, AR, Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, n, s, a, m, X⟩ := F.entry
  exact FinK''.ofEntry X

section
variable {blocking calling donate first : Bool} {label : Data} {args : List Data} {capIndex : CapRef}
  {slot : CslotPtr} {cap : Cap} {ex : List (Cap × CslotPtr)} {buffer : Option ObjRef}
  {r : Except SyscallError Fl4Invocation} {s' : State Unit}

/-- **`DecPost` for a read-only decoder run**: only `Integrity ∧ PasRefined` of the performed arm is left. -/
theorem decPost_ro (F : ArmFacts aag σ) (hl : fl4LabelOf label ≠ archL .armVCPUInjectIRQ)
    (h : (r, s') ∈ ((fl4DecodeInvocation calling first label args capIndex slot cap ex buffer :
      SEMonad Unit Fl4Invocation) σ).1)
    (perf : ∀ oper, (Except.ok oper, σ) ∈ ((fl4DecodeInvocation calling first label args capIndex slot cap ex buffer :
        SEMonad Unit Fl4Invocation) σ).1 → ∀ σp : State Unit, Carry σ.curThread σ σp →
        σp.curDomain = σ.curDomain → PasRefined aag σp →
      ∀ y ∈ ((fl4PerformInvocation blocking calling donate oper : PMonad Unit (List Data)) σp).1,
        Integrity aag σp y.2 ∧ PasRefined aag y.2) :
    DecPost aag σ blocking calling donate r s' := by
  have es : s' = σ :=
    (roe_fl4DecodeInvocation calling first label args capIndex slot cap ex buffer hl).ro σ _ h
  subst es
  refine ⟨Integrity.refl _ _, F.pas, rfl, F.buf, F.tcb, fun oper er σp C hcd hpp y hy => ?_⟩
  subst er
  have R := perf oper h σp C hcd hpp y hy
  refine ⟨R.1, R.2, fun rep hr => ?_⟩
  by_cases hs : IsSmc oper
  · obtain ⟨c, rfl⟩ := hs
    obtain ⟨ms, e⟩ := smc_machine _ _ _ c hy
    obtain ⟨x, hx, al, nw⟩ := F.buf.carry C
    exact Or.inr ⟨x, by rw [e]; exact hx, al, nw⟩
  · exact Or.inl (fl4PerformInvocation_short _ _ _ _ hs σp y hy rep hr)

/-- A decoder that only fails. -/
theorem decPost_fail (F : ArmFacts aag σ) (hl : fl4LabelOf label ≠ archL .armVCPUInjectIRQ)
    (h : (r, s') ∈ ((fl4DecodeInvocation calling first label args capIndex slot cap ex buffer :
      SEMonad Unit Fl4Invocation) σ).1)
    (no : ∀ oper s, (Except.ok oper, s) ∉ ((fl4DecodeInvocation calling first label args capIndex slot cap ex buffer :
      SEMonad Unit Fl4Invocation) σ).1) : DecPost aag σ blocking calling donate r s' :=
  decPost_ro F hl h fun oper ho => absurd ho (no oper σ)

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
  (hl : fl4LabelOf label ≠ archL .armVCPUInjectIRQ)
  (h : (r, s') ∈ ((fl4DecodeInvocation calling first label args capIndex slot cap ex buffer :
    SEMonad Unit Fl4Invocation) σ).1)
include F LU hl h

theorem decPost_endpoint (hm : aag.mayEditReadyQueues) {p : ObjRef} {b : Badge} {R : CapRights}
    (hc : cap = .endpointCap p b R) : DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F hl h fun oper ho σp C hcd hpp y hy => ?_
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
  refine decPost_ro F hl h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  have e := returnOkE_mem ho
  have eo := Except.ok.inj (Prod.mk.inj e).1
  subst eo
  exact perform_reply_t hm hpp F.ipc C F.own (F.vfh.carry C) LU.cap hy

theorem decPost_arch (W : ArchInvOk aag) {a : ArchCap} (hc : cap = .archObjectCap a) :
    DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F hl h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  obtain ⟨inv, eo, hi⟩ := liftME_ok ho
  subst eo
  exact perform_arch W F.entry F.pas hpp C hcd F.own LU.cap LU.extra hi hy

theorem decPost_irqControl (hc : cap = .irqControlCap) : DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F hl h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  obtain ⟨inv, eo, hi⟩ := liftME_ok ho
  subst eo
  refine perform_irqControl F.pas hpp C ⟨LU.cap.own, LU.cap.cap⟩ (fun c hcm => ?_) hi hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hcm
  exact HeldOwned.of_slot (LU.extra x hx).own (LU.extra x hx).cap

theorem decPost_schedControl (hmq : aag.mayEditReadyQueues) (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hmin : fl4MinBudget = MIN_BUDGET) (hc : cap = .schedControlCap) :
    DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F hl h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  split at ho
  · exact absurd ho throw_no
  obtain ⟨inv, eo, hi⟩ := liftME_ok ho
  subst eo
  refine perform_schedControl hmq hlimit hmin F.pas hpp (fun c hcm => ?_) hi hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hcm
  exact HeldOwned.of_slot (LU.extra x hx).own (LU.extra x hx).cap

theorem decPost_domain (hmq : aag.mayEditReadyQueues) (hmd : aag.mayChangeDomains) (hc : cap = .domainCap) :
    DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F hl h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  split at ho
  · exact absurd ho throw_no
  obtain ⟨inv, eo, hi⟩ := liftME_ok ho
  subst eo
  have set : ∀ ptr d, inv = .invokeDomainSet ptr d → aag.objAbs ptr = aag.subject := fun ptr d ei => by
    unfold decodeDomainInvocation at hi
    generalize genInvocationType (specLabelWord (fl4LabelOf label)) = g at hi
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
  exact invokeDomain_of_mayChange hmq hpp.wf hmd _ (fun t d' ei => ⟨set t d' ei, vcpuFlushIfCurrent_piv (set t d' ei)⟩)
    σp hpp _ h1

theorem decPost_cnode (hm : aag.mayEditReadyQueues) (hr : FinRest aag FinK'') (ha : ArchFinOk aag FinK'')
    {o : ObjRef} {bits : Nat} {g : List Bool} (hc : cap = .cnodeCap o bits g) :
    DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F hl h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  split at ho
  · exact absurd ho throw_no
  obtain ⟨inv, eo, hi⟩ := liftME_ok ho
  subst eo
  have hroot : ∀ o' r' g', (Cap.cnodeCap o bits g) = .cnodeCap o' r' g' → aag.objAbs o' = aag.subject := by
    intro o' r' g' e
    cases e
    exact F.pas.cnodeCap_owned LU.cap.own LU.cap.cap
  have hex : ∀ c ∈ ex.map Prod.fst, ∃ ptr : CslotPtr, aag.objAbs ptr.1 = aag.subject ∧ capsOfState σ ptr = some c := by
    intro c hcm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hcm
    exact ⟨x.2, (LU.extra x hx).own, (LU.extra x hx).cap⟩
  have A := (decodeCnodeInvocation_auth F.pas hroot hex hi).2
  have D := decodeCnodeDest F.pas hroot hi
  cases inv with
  | insertCall c s d => exact perform_cnode hpp C A hy
  | moveCall c s d => exact perform_cnode hpp C A hy
  | rotateCall c1 c2 s1 s2 s3 => exact perform_cnode hpp C A hy
  | deleteCall s => exact perform_cnode_delete hr ha hpp F.kk C D hy
  | revokeCall s => exact perform_cnode_revoke hr ha hpp F.kk C D hy
  | cancelBadgedSendsCall c => exact perform_cnode_cancelBadged hm hpp F.ipc.k C D hy

theorem decPost_irqHandler {irq : Irq} (hc : cap = .irqHandlerCap irq)
    (hm : aag.mayEditReadyQueues)
    (hDelSrc : ∀ sl src c, aag.objAbs sl.1 = aag.subject → ∀ s : State Unit, PasRefined aag s →
      capsOfState s src = some c → ∀ x ∈ ((capDeleteOne sl : SMonad Unit Unit) s).1, capsOfState x.2 src = some c) :
    DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F hl h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  obtain ⟨inv, eo, hi⟩ := liftME_ok ho
  subst eo
  exact perform_irqHandler F.pas hpp C (HeldOwned.of_slot LU.cap.own LU.cap.cap)
    (fun c hcm => ⟨(LU.extra c hcm).own, (LU.extra c hcm).cap⟩) hm (F.kk.carry C) hDelSrc hi hy

theorem decPost_untyped {dev : Bool} {p : ObjRef} {n f : Nat} (hc : cap = .untypedCap dev p n f)
    (hv : UtValid p n f) (hdom : aag.subject ∈ aag.domainAbs σ.curDomain) (hP : ResetChunkBitsP)
    (hgs : aag.subject ∈ aag.replyGrantLabels) : DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F hl h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  obtain ⟨inv, eo, hi⟩ := liftME_ok ho
  subst eo
  obtain ⟨pp, cref⟩ := slot
  refine perform_untyped F.pas hpp C hcd LU.cap hv (fun o' r' g' e => ?_) hdom hP hgs hi hy
  cases ex with
  | nil =>
    unfold fl4DecodeUntypedInvocationVirt at hi
    split at hi
    · exact absurd hi throw_no
    · unfold fl4DecodeUntypedInvocation decodeUntypedInvocationWith at hi
      rcases bindE_mem hi with ⟨_, s1, -, h2⟩ | ⟨_, _, -, h2⟩
      · obtain ⟨-, h3⟩ := bindE_when h2
        obtain ⟨hne, -⟩ := bindE_when h3
        exact absurd rfl hne
      · cases (Prod.mk.inj h2).1
  | cons c0 rest =>
    have H := LU.extra c0 (List.mem_cons_self ..)
    have ec : c0.1 = .cnodeCap o' r' g' := by simpa [the] using e
    exact F.pas.cnodeCap_owned H.own (ec ▸ H.cap)

end

end

end Fl4ProofsA64.P4
