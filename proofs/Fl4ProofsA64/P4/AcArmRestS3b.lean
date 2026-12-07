/-
P4 (DESIGN.md §9), S3b-A, AArch64: **`ArmRest`, per arm**: `DecPost` for the notification cap, (TCB, SchedContext caps and the VCPU
InjectIRQ label in the following sections), joining the decoder's inversion to the performed arm (`AcShellArmsS3b`'s pattern).

Premises (named): the S1 scoped facts at the invocation's start `Inv0 σ` and `BoundShape` (carried by the entry top as
`FinFacts`; to be retired by S1's author). New module; no S3b-top file is edited.
-/
import Fl4ProofsA64.P4.AcDispatchS3b
import Fl4ProofsA64.P4.AcPerformTcbS3b
import Fl4ProofsA64.P4.AcPerformTcbArmsS3b
import Fl4ProofsA64.P4.AcDecodeTcbSchedS3b
import Fl4ProofsA64.P4.AcIrqBridge
import Fl4ProofsA64.P4.AcCurKeepS3b
import Fl4ProofsA64.P4.AcS3bTops
import Fl4ProofsA64.P4.AcReplyKernelS3b
import Fl4ProofsA64.P4.AcDecodeTcbCapsS3b
import Fl4ProofsA64.P4.AcDecodeS2c
import Fl4ProofsA64.P3.VsTopFrA
import Fl4ProofsA64.P4.AcVcpuInv
import Fl4ProofsA64.P4.AcFinRun

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ : State Unit}

/-! ## Notification caps -/

/-- A notification a held cap names can be added to a signal set that is queue-blocked. -/
theorem ntfnQB_insert {S : Set ObjRef} (hk : FinK σ) {n : ObjRef} {sl : CslotPtr} {b : Badge} {R : CapRights}
    (hh : HolderOkA σ sl.1) (hc : capsOfState σ sl = some (.notificationCap n b R)) (hQ : NtfnQueueBlockedA S σ) :
    NtfnQueueBlockedA (insert n S) σ := by
  intro p x q hp hx hq t ht
  rcases hp with rfl | hp
  · obtain ⟨y, hy, hbl, -⟩ := hk.ofNtfn (⟨b, R, sl, hh, hc⟩ : NamedNtfn σ p)
    rw [hx] at hy
    cases hy
    exact hbl q hq t ht
  · exact hQ p x q hp hx hq t ht

/-- ... and its `BoundShape` (the link back is the held notification's third component). -/
theorem ntfnBS_insert {S : Set ObjRef} (hk : FinK σ) {n : ObjRef} {sl : CslotPtr} {b : Badge} {R : CapRights}
    (hh : HolderOkA σ sl.1) (hc : capsOfState σ sl = some (.notificationCap n b R)) (hB : BoundShape S σ) :
    BoundShape (insert n S) σ := by
  intro p hp x t tc hx hb ht
  rcases hp with rfl | hp
  · obtain ⟨y, hy, -, hlk⟩ := hk.ofNtfn (⟨b, R, sl, hh, hc⟩ : NamedNtfn σ p)
    rw [hx] at hy
    cases hy
    obtain ⟨xt, hkt, hxb⟩ := hlk t hb
    rw [ht] at hkt
    cases hkt
    exact hxb
  · exact hB p hp x t tc hx hb ht

section notif
variable {blocking calling donate first : Bool} {label : Data} {args : List Data} {capIndex : CapRef}
  {slot : CslotPtr} {cap : Cap} {ex : List (Cap × CslotPtr)} {buffer : Option ObjRef}
  {r : Except SyscallError Fl4Invocation} {s' : State Unit}
variable (F : ArmFacts aag σ) (LU : LookedUp aag σ slot cap ex)
  (hl : fl4LabelOf label ≠ archL .armVCPUInjectIRQ)
  (h : (r, s') ∈ ((fl4DecodeInvocation calling first label args capIndex slot cap ex buffer :
    SEMonad Unit Fl4Invocation) σ).1)
include F LU hl h

/-- **A signal through a held notification cap**: `hQ` is the entry's `sigSet_queueBlocked`, `hI0`/`hbs` S1's scoped facts. -/
theorem decPost_notification (hm : aag.mayEditReadyQueues) (hI0 : Inv0 σ) (hbs : BoundShape (sigSet σ) σ)
    (hQ : NtfnQueueBlockedA (sigSet σ) σ) {p : ObjRef} {b : Badge} {R : CapRights}
    (hc : cap = .notificationCap p b R) : DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F hl h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  split at ho
  · rename_i hs
    have e := returnOkE_mem ho
    have eo := Except.ok.inj (Prod.mk.inj e).1
    subst eo
    have hsig : SigInv aag (insert p (sigSet σ)) σ :=
      ⟨F.pas, ntfnQB_insert F.ipc.k LU.cap.holder LU.cap.cap hQ, hI0, ntfnBS_insert F.ipc.k LU.cap.holder LU.cap.cap hbs,
        fun t tc n hk hb => Set.mem_insert_of_mem _ (sigSet_bound σ t tc n hk hb)⟩
    exact perform_notification hm (LU.cap.carry C) hs (Set.mem_insert _ _) (hsig.carry hpp C) hy
  · exact absurd ho throw_no

end notif

/-! ## SchedContext caps -/

/-- `PolicyWf`'s clause: the label that may bind a notification is the context's peer. -/
theorem PolicyWf.ntfnBind_sched {aag : PASA L} (hw : aag.PolicyWf) :
    ∀ s n, (s, Auth.ntfnBind, n) ∈ aag.policy → (n, Auth.schedBind, s) ∈ aag.policy := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hw
  exact h

instance {Z : Type} [StateExt Z] (p : ObjRef) : IsCT (schedContextResume p : SMonad Z Unit) := by
  ctInst schedContextResume

section
variable {blocking calling donate first : Bool} {label : Data} {args : List Data} {capIndex : CapRef}
  {slot : CslotPtr} {cap : Cap} {ex : List (Cap × CslotPtr)} {buffer : Option ObjRef}
  {r : Except SyscallError Fl4Invocation} {s' : State Unit}
variable (F : ArmFacts aag σ) (LU : LookedUp aag σ slot cap ex)
  (hl : fl4LabelOf label ≠ archL .armVCPUInjectIRQ)
  (h : (r, s') ∈ ((fl4DecodeInvocation calling first label args capIndex slot cap ex buffer :
    SEMonad Unit Fl4Invocation) σ).1)
include F LU hl h

/-- **A SchedContext invocation** through a held SchedContext cap. Named hooks: `hNtfn` **[J, design]** (the notification
bound to the context is one the subject may reset: no S0 clause gives it), `hYield` **[J-pending, S3b]** (`YieldPre`: the
completion of a pending yield, vacuous under S1's `Inv0`). -/
theorem decPost_schedContext (hm : aag.mayEditReadyQueues) {sc : ObjRef} {k : Nat} (hc : cap = .schedContextCap sc k)
    (hNtfn : ∀ s k' n, σ.kheap sc = some (.schedContext s k') → s.scNtfn = some n →
      (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy)
    (hYield : ∀ (σp : State Unit) sc', YieldPre aag sc' σp) :
    DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F hl h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  split at ho
  · exact absurd ho throw_no
  obtain ⟨inv, eo, hi⟩ := liftME_ok ho
  subst eo
  have hs : aag.objAbs sc = aag.subject :=
    (HeldOwned.of_slot LU.cap.own LU.cap.cap).schedContextCap F.pas
  have hx : ∀ c ∈ ex.map Prod.fst, HeldOwned aag σ c := fun c hcm => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hcm
    exact HeldOwned.of_slot (LU.extra x hx).own (LU.extra x hx).cap
  have hsb : ∀ n b R, Cap.notificationCap n b R ∈ ex.map Prod.fst →
      (aag.objAbs n, Auth.schedBind, aag.objAbs sc) ∈ aag.policy := fun n b R hm' => by
    obtain ⟨x, hx', ex'⟩ := List.mem_map.1 hm'
    have H := LU.extra x hx'
    rw [ex'] at H
    have edge : (aag.subject, Auth.ntfnBind, aag.objAbs n) ∈ aag.policy := by
      rw [← H.own]
      exact F.pas.objs _ _ _ (.caps x.2 _ n .ntfnBind H.cap (by simp [objRefsAc, objRefs])
        (by simp [capAuthConferred, capRightsToAuth]))
    rw [hs]
    exact PolicyWf.ntfnBind_sched F.pas.wf _ _ edge
  have hAux : ScAux aag sc σ := ScAux.of_inv F.ipc.qr hNtfn
  exact perform_schedContext hm F.pas hpp C F.own hs hx hAux hsb (fun sc' _ => hYield σp sc')
    (fun sc' _ σ' y hy' => (inferInstance : IsCT (schedContextResume sc' : SMonad Unit Unit)).ct σ' y hy') hi hy

end

/-! ## TCB caps -/

theorem gen_spec_gen (g : GenInvocationLabels) :
    genInvocationType (specLabelWord (.spec (.genInvocationLabel g))) = g := by
  unfold genInvocationType
  rw [Fl4ProofsA64.P3.invType_specA]
  rfl

theorem gen_spec_arch (a : ArchInvocationLabel) :
    genInvocationType (specLabelWord (.spec (.archInvocationLabel a))) = .invalidInvocation := by
  unfold genInvocationType
  rw [Fl4ProofsA64.P3.invType_specA]
  rfl

theorem gen_zero : genInvocationType 0 = .invalidInvocation := by
  have : genInvocationType (specLabelWord (.ext .tcbSetTimer)) = .invalidInvocation := by
    unfold genInvocationType
    rw [Fl4ProofsA64.P3.invType_specA]
    rfl
  exact this

/-- The scheduling arm (`perform_tcb_sched` without `hScOwn`, `AcArmRestSched.perform_tcb_schedL`): the link-based form. -/
def SchedHook (aag : PASA L) : Prop :=
  ∀ (σ0 σp0 : State Unit) (t00 t : ObjRef), aag.mayEditReadyQueues → FinRest aag FinK → ArchFinOk aag FinK →
    PasRefined aag σp0 → FinK σ0 → AcInvQA σ0 → Carry t00 σ0 σp0 → aag.objAbs t = aag.subject →
    ∀ inv, SchedOk aag t inv → ∀ (block call donate : Bool) (y : Except Unit (List Data) × State Unit),
      y ∈ ((fl4PerformInvocation block call donate (.invokeTCB inv) : PMonad Unit (List Data)) σp0).1 →
      Integrity aag σp0 y.2 ∧ PasRefined aag y.2

/-- The hooks of the TCB arms. `susp`/`restart` **[J-pending, S2f]** (the c1 triples of `suspend` and `fl4TcbRestart`),
`sched` (`SchedHook`, proved by `AcArmRestSched.schedHook` from `InstKeeps` **[S2f-pending]**: the install of a TCB cap keeps
the link `t.tcbSchedContext = some sc → sc.scTcb = some t`), `rr` **[J-pending, S2f]** (the outcome of the register read keeps
the current thread and its buffer facts), `sf` (proved: `invokeFl4Tcb_setFlags_cur`). -/
structure TcbHooks (aag : PASA L) : Prop where
  susp : ∀ t, aag.objAbs t = aag.subject → PIV aag (suspend t : SMonad Unit Unit)
  restart : ∀ t, aag.objAbs t = aag.subject → PIV aag (fl4TcbRestart t : SMonad Unit Unit)
  sched : SchedHook aag
  rr : ∀ (σp : State Unit) t sS n arch, BufFactsA σp σp.curThread →
    ∀ y ∈ ((fl4InvokeTcb (.readRegisters t sS n arch) : PMonad Unit (List Data)) σp).1,
      y.2.curThread = σp.curThread ∧ BufFactsA y.2 σp.curThread
  sf : ∀ (σp : State Unit) t c s,
    ∀ y ∈ ((invokeFl4Tcb (.setFlags t c s) : PMonad Unit (List Data)) σp).1, y.2.curThread = σp.curThread

theorem decodeSetTlsBase_eq {σ : State Unit} {args : List Data} {cap : Cap} {inv : TcbInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeSetTlsBase args cap : SEMonad Unit TcbInvocation) σ).1) :
    ∃ b, inv = .setTLSBase (objRefOf cap) b := by
  unfold decodeSetTlsBase at h
  obtain ⟨-, h1⟩ := bindE_when h
  exact ⟨_, (returnOkE_ok h1).1⟩

theorem decodeFl4SetFlags_eq {σ : State Unit} {args : List Data} {t : ObjRef} {inv : Fl4TcbInvocation}
    {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeFl4SetFlags args t : SEMonad Unit Fl4TcbInvocation) σ).1) :
    ∃ c s, inv = .setFlags t c s := by
  unfold decodeFl4SetFlags at h
  obtain ⟨-, h1⟩ := bindE_when h
  exact ⟨_, _, (returnOkE_ok h1).1⟩

theorem decodeFl4SetTimer_eq {σ : State Unit} {args : List Data} {t : ObjRef} {inv : Fl4TcbInvocation}
    {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeFl4SetTimer args t : SEMonad Unit Fl4TcbInvocation) σ).1) :
    ∃ d b, inv = .setTimer t d b := by
  unfold decodeFl4SetTimer at h
  obtain ⟨-, h1⟩ := bindE_when h
  exact ⟨_, _, (returnOkE_ok h1).1⟩

theorem decodeFl4SetPacKeys_eq {σ : State Unit} {args : List Data} {buf : Option ObjRef} {t : ObjRef}
    {inv : Fl4TcbInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeFl4SetPacKeys args buf t : SEMonad Unit Fl4TcbInvocation) σ).1) :
    ∃ f k, inv = .setPacKeys t f k := by
  unfold decodeFl4SetPacKeys at h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨flags, _, _, h⟩ := bindE_ok h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨keys, _, _, h⟩ := bindE_ok h
  exact ⟨_, _, (returnOkE_ok h).1⟩

/-- A generic (l4v) TCB label other than the three FL4 routes decodes through `decodeTcbInvocation`. -/
theorem tcbDec_spec {g : GenInvocationLabels} (h1 : g ≠ .tcbConfigure) (h2 : g ≠ .tcbSetSpace)
    (h3 : g ≠ .tcbSetFlags) {σ : State Unit} {args : List Data} {cap : Cap} {slot : CslotPtr}
    {ex : List (Cap × CslotPtr)} {buffer : Option ObjRef} {oper : Fl4Invocation} {s' : State Unit}
    (ho : (Except.ok oper, s') ∈ ((fl4DecodeTcbInvocation (.spec (.genInvocationLabel g)) args cap slot ex buffer :
      SEMonad Unit Fl4Invocation) σ).1) :
    ∃ inv, oper = .invokeTCB inv ∧ (Except.ok inv, s') ∈
      ((decodeTcbInvocation (specLabelWord (.spec (.genInvocationLabel g))) args cap slot ex :
        SEMonad Unit TcbInvocation) σ).1 := by
  unfold fl4DecodeTcbInvocation at ho
  cases g <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact liftME_ok ho

section tcb
variable {blocking calling donate first : Bool} {label : Data} {args : List Data} {capIndex : CapRef}
  {slot : CslotPtr} {cap : Cap} {ex : List (Cap × CslotPtr)} {buffer : Option ObjRef}
  {r : Except SyscallError Fl4Invocation} {s' : State Unit}
variable (F : ArmFacts aag σ) (LU : LookedUp aag σ slot cap ex)
  (hl : fl4LabelOf label ≠ archL .armVCPUInjectIRQ)
  (h : (r, s') ∈ ((fl4DecodeInvocation calling first label args capIndex slot cap ex buffer :
    SEMonad Unit Fl4Invocation) σ).1)
include F LU hl h

/-- **A TCB invocation** through a held thread cap, every label. `hnw` **[J-pending, S3b]**: a held frame cap's range
does not wrap the address space (`FrameNoWrapA`). -/
theorem decPost_thread (hm : aag.mayEditReadyQueues) (hr : FinRest aag FinK) (ha : ArchFinOk aag FinK)
    (HK : TcbHooks aag) {t0 : ObjRef} (hc : cap = .threadCap t0)
    (hnw : ∀ c ∈ ex, ∀ a, c.1 = .archObjectCap a → a.isFrameCap = true →
      a.acapObj.toNat + 2 ^ pageBitsForSize a.acapFsize ≤ 2 ^ 64) :
    DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F hl h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  have hcap : HeldOwned aag σ (.threadCap t0) := HeldOwned.of_slot LU.cap.own LU.cap.cap
  have ht : aag.objAbs t0 = aag.subject := hcap.threadCap F.pas
  have ht' : aag.objAbs (objRefOf (Cap.threadCap t0)) = aag.subject := ht
  have hx : ∀ c ∈ ex, HeldOwned aag σ c.1 := fun c hcm =>
    HeldOwned.of_slot (LU.extra c hcm).own (LU.extra c hcm).cap
  have hEx : ExHeld aag σ ex := by
    intro c hcm
    refine ⟨(LU.extra c hcm).own, (LU.extra c hcm).cap, fun p R sz dev md e => ?_⟩
    rcases e with e | e <;> exact hnw c hcm _ e (by first | rfl | simp)
  have hown : aag.objAbs σp.curThread = aag.subject := by rw [C.cur]; exact F.own
  have hbuf : BufFactsA σp σp.curThread := by rw [C.cur]; exact F.buf.carry C
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  split at ho
  · exact absurd ho throw_no
  generalize fl4LabelOf label = l at ho
  rcases l with l | e
  · rcases l with g | a
    · by_cases hcf : g = .tcbConfigure
      · subst hcf
        simp only [fl4DecodeTcbInvocation] at ho
        obtain ⟨inv, eo, hi⟩ := liftME_ok ho
        subst eo
        exact perform_tcb_caps hm hr ha hpp F.ipc.k C ht (configure_ok F.pas hEx ht' hi) hy
      by_cases hss : g = .tcbSetSpace
      · subst hss
        simp only [fl4DecodeTcbInvocation] at ho
        obtain ⟨inv, eo, hi⟩ := liftME_ok ho
        subst eo
        exact perform_tcb_caps hm hr ha hpp F.ipc.k C ht (setSpace_ok F.pas hEx ht' hi) hy
      by_cases hsf : g = .tcbSetFlags
      · subst hsf
        simp only [fl4DecodeTcbInvocation] at ho
        obtain ⟨inv, eo, hi⟩ := liftME_ok ho
        subst eo
        obtain ⟨c, s, rfl⟩ := decodeFl4SetFlags_eq hi
        exact perform_fl4Tcb_setFlags hm hpp ht hown c s (HK.sf σp t0 c s) hy
      obtain ⟨inv, eo, hi⟩ := tcbDec_spec hcf hss hsf ho
      subst eo
      have hi' := hi
      simp only [decodeTcbInvocation, gen_spec_gen] at hi'
      cases g with
      | tcbReadRegisters =>
        obtain ⟨-, f, n, e, rfl⟩ := decodeReadRegisters_ok hi'
        exact perform_tcb_readRegisters hm hpp ht hown (HK.susp t0 ht) f n e (HK.rr σp t0 f n e hbuf) hy
      | tcbWriteRegisters =>
        obtain ⟨-, f, vs, e, rfl⟩ := decodeWriteRegisters_ok hi'
        exact perform_tcb_writeRegisters hm hpp ht (HK.restart t0 ht) f vs e hy
      | tcbCopyRegisters =>
        obtain ⟨-, src, a1, b1, c1, d1, e1, rfl, hmem⟩ := decodeCopyRegisters_ok hi'
        obtain ⟨x, hxm, ex'⟩ := List.mem_map.1 hmem
        have hs : aag.objAbs src = aag.subject := by
          have := hx x hxm
          rw [ex'] at this
          exact this.threadCap F.pas
        exact perform_tcb_copyRegisters hm hpp hs ht (HK.susp src hs) (HK.restart t0 ht) a1 b1 c1 d1 e1 hy
      | tcbSuspend =>
        have e := decodeSuspend_ok (gen_spec_gen .tcbSuspend) hi
        subst e
        exact perform_tcb_suspend hpp ht (HK.susp t0 ht) hy
      | tcbResume =>
        have e := decodeResume_ok (gen_spec_gen .tcbResume) hi
        subst e
        exact perform_tcb_resume hpp (HK.restart t0 ht) hy
      | tcbSetPriority =>
        exact HK.sched σ σp σ.curThread t0 hm hr ha hpp F.ipc.k F.ipc.q C ht _ (decodeSetPriority_ok hi')
          blocking calling donate _ hy
      | tcbSetMCPriority =>
        exact HK.sched σ σp σ.curThread t0 hm hr ha hpp F.ipc.k F.ipc.q C ht _ (decodeSetMcpriority_ok hi')
          blocking calling donate _ hy
      | tcbSetSchedParams =>
        exact HK.sched σ σp σ.curThread t0 hm hr ha hpp F.ipc.k F.ipc.q C ht _ (decodeSetSchedParams_ok F.pas hEx ht' hi')
          blocking calling donate _ hy
      | tcbSetTimeoutEndpoint =>
        exact perform_tcb_caps hm hr ha hpp F.ipc.k C ht (timeoutEp_ok F.pas hEx ht' hi') hy
      | tcbSetIPCBuffer =>
        exact perform_tcb_caps hm hr ha hpp F.ipc.k C ht (ipcBuffer_ok F.pas hEx ht' hi') hy
      | tcbBindNotification =>
        exact perform_tcb_bindNotification F.pas hpp hcap hx hi' hy
      | tcbUnbindNotification =>
        exact perform_tcb_unbindNotification F.pas hpp hcap hi' hy
      | tcbSetTLSBase =>
        obtain ⟨b, rfl⟩ := decodeSetTlsBase_eq hi'
        exact perform_tcb_setTLSBase hm hpp ht b hy
      | tcbConfigure => exact absurd rfl hcf
      | tcbSetSpace => exact absurd rfl hss
      | tcbSetFlags => exact absurd rfl hsf
      | _ => exact absurd hi' throw_no
    · simp only [fl4DecodeTcbInvocation] at ho
      obtain ⟨inv, eo, hi⟩ := liftME_ok ho
      unfold decodeTcbInvocation at hi
      rw [gen_spec_arch] at hi
      exact absurd hi throw_no
  · cases e
    case tcbSetHighVSpace =>
      simp only [fl4DecodeTcbInvocation] at ho
      obtain ⟨i, eo, hi⟩ := liftME_ok ho
      subst eo
      obtain ⟨hit, hinst⟩ := decodeSetHighVSpace_ok F.pas ht hEx hi
      exact perform_setHighVSpace hr ha hpp F.ipc.k C (i := i) (by rw [hit]; exact ht)
        (by rw [hit]; exact hinst) hy
    case tcbReadFpu =>
      simp only [fl4DecodeTcbInvocation, decodeFl4TcbExt?] at ho
      obtain ⟨inv, eo, hi⟩ := liftME_ok ho
      subst eo
      exact perform_fl4Tcb_fpu F.pas hpp ht hx hnw hi hy
    case tcbWriteFpu =>
      simp only [fl4DecodeTcbInvocation, decodeFl4TcbExt?] at ho
      obtain ⟨inv, eo, hi⟩ := liftME_ok ho
      subst eo
      exact perform_fl4Tcb_fpu F.pas hpp ht hx hnw hi hy
    case tcbSetTimer =>
      simp only [fl4DecodeTcbInvocation, decodeFl4TcbExt?] at ho
      obtain ⟨inv, eo, hi⟩ := liftME_ok ho
      subst eo
      obtain ⟨d, b, rfl⟩ := decodeFl4SetTimer_eq hi
      exact perform_fl4Tcb_setTimer hpp _ d b hy
    case tcbSetPACKeys =>
      simp only [fl4DecodeTcbInvocation, decodeFl4TcbExt?] at ho
      obtain ⟨inv, eo, hi⟩ := liftME_ok ho
      subst eo
      obtain ⟨f, k, rfl⟩ := decodeFl4SetPacKeys_eq hi
      exact perform_fl4Tcb_setPacKeys hpp _ f k hy
    all_goals
      simp only [fl4DecodeTcbInvocation, decodeFl4TcbExt?] at ho
      obtain ⟨inv, eo, hi⟩ := liftME_ok ho
      unfold decodeTcbInvocation at hi
      rw [gen_zero] at hi
      exact absurd hi throw_no

end tcb

/-! ## The InjectIRQ label -/

/-- The whole decoder is read-only for a cap that is not an architecture cap, at every label. -/
theorem roe_nonArch (calling first : Bool) (label : Data) (args : List Data) (capIndex : CapRef) (slot : CslotPtr)
    (cap : Cap) (ex : List (Cap × CslotPtr)) (buffer : Option ObjRef) (hc : ∀ a, cap ≠ .archObjectCap a) :
    IsROE (fl4DecodeInvocation calling first label args capIndex slot cap ex buffer : SEMonad Unit Fl4Invocation) := by
  unfold fl4DecodeInvocation
  cases cap with
  | archObjectCap a => exact absurd rfl (hc a)
  | _ =>
    repeat' (first
      | infer_instance
      | refine @roeBind _ _ _ _ _ _ _ ?_ ?_
      | refine @roeIte _ _ _ _ _ _ _ _ ?_ ?_
      | refine @roeLiftME _ _ _ _ _ _ _ ?_
      | intro _
      | split
      | dsimp only)

/-- A read-only decoder with no normal outcome. -/
theorem decPost_noOk {calling first blocking donate : Bool} {label : Data} {args : List Data} {capIndex : CapRef}
    {slot : CslotPtr} {cap : Cap} {ex : List (Cap × CslotPtr)} {buffer : Option ObjRef}
    {r : Except SyscallError Fl4Invocation} {s' : State Unit} (F : ArmFacts aag σ)
    (hro : IsROE (fl4DecodeInvocation calling first label args capIndex slot cap ex buffer : SEMonad Unit Fl4Invocation))
    (h : (r, s') ∈ ((fl4DecodeInvocation calling first label args capIndex slot cap ex buffer :
      SEMonad Unit Fl4Invocation) σ).1)
    (no : ∀ oper s, (Except.ok oper, s) ∉ ((fl4DecodeInvocation calling first label args capIndex slot cap ex buffer :
      SEMonad Unit Fl4Invocation) σ).1) : DecPost aag σ blocking calling donate r s' := by
  have es : s' = σ := hro.ro σ _ h
  subst es
  refine ⟨Integrity.refl _ _, F.pas, rfl, F.buf, F.tcb, fun oper er σp C hcd hpp y hy => ?_⟩
  subst er
  exact absurd h (no oper _)

theorem whenE_keep' {P : Prop} [Decidable P] {e : SyscallError} {τ : State Unit}
    {y : Except SyscallError Unit × State Unit}
    (h : y ∈ ((NonDetE.whenE P (NonDetE.throwError e) : NonDetE (State Unit) SyscallError Unit) τ).1) : y.2 = τ := by
  unfold NonDetE.whenE at h
  by_cases hP : P
  · rw [if_pos hP] at h; rw [throwE_mem h]
  · rw [if_neg hP] at h; rw [returnOkE_mem h]

/-- **The InjectIRQ decoder's states**: the start state (a check failed first), or a state of the VCPU flush. -/
theorem injDec_shape {vc : ObjRef} {args : List Data} {r : Except SyscallError Fl4VcpuInvocation} {s' : State Unit}
    {τ : State Unit}
    (h : (r, s') ∈ ((decodeFl4VcpuInjectIrq vc args : SEMonad Unit Fl4VcpuInvocation) τ).1) :
    (s' = τ ∧ ∀ inv, r ≠ .ok inv) ∨ ∃ x ∈ ((fl4VcpuFlush vc : SMonad Unit Unit) τ).1, s' = x.2 ∧
      ∀ inv, r = .ok inv → ∃ i lr, inv = .injectIrq vc i lr := by
  unfold decodeFl4VcpuInjectIrq at h
  rcases bindE_mem h with ⟨_, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  swap
  · exact Or.inl ⟨(Prod.mk.inj h2).2.trans (whenE_keep' h1), fun inv hi => by rw [(Prod.mk.inj h2).1] at hi; cases hi⟩
  have eh1 := whenE_keep' h1
  dsimp only at eh1
  subst eh1
  rcases bindE_mem h2 with ⟨_, s2, h3, h4⟩ | ⟨e, s2, h3, h4⟩
  swap
  · exact Or.inl ⟨(Prod.mk.inj h4).2.trans (whenE_keep' h3), fun inv hi => by rw [(Prod.mk.inj h4).1] at hi; cases hi⟩
  have eh3 := whenE_keep' h3
  dsimp only at eh3
  subst eh3
  rcases bindE_mem h4 with ⟨_, s3, h5, h6⟩ | ⟨e, s3, h5, h6⟩
  swap
  · exact Or.inl ⟨(Prod.mk.inj h6).2.trans (whenE_keep' h5), fun inv hi => by rw [(Prod.mk.inj h6).1] at hi; cases hi⟩
  have eh5 := whenE_keep' h5
  dsimp only at eh5
  subst eh5
  rcases bindE_mem h6 with ⟨_, s4, h7, h8⟩ | ⟨e, s4, h7, h8⟩
  swap
  · exact Or.inl ⟨(Prod.mk.inj h8).2.trans (whenE_keep' h7), fun inv hi => by rw [(Prod.mk.inj h8).1] at hi; cases hi⟩
  have eh7 := whenE_keep' h7
  dsimp only at eh7
  subst eh7
  rcases bindE_mem h8 with ⟨_, s5, h9, h10⟩ | ⟨e, s5, h9, h10⟩
  swap
  · obtain ⟨a, s, -, e'⟩ := liftE_mem h9
    cases (Prod.mk.inj e').1
  obtain ⟨a, s5', hfl, e5⟩ := liftE_mem h9
  have e5' : s5 = s5' := (Prod.mk.inj e5).2
  subst e5'
  right
  refine ⟨((), s5), hfl, ?_⟩
  rcases bindE_mem h10 with ⟨cur, s6, h11, h12⟩ | ⟨e, s6, h11, h12⟩
  swap
  · obtain ⟨a, s, -, e'⟩ := liftE_mem h11
    cases (Prod.mk.inj e').1
  obtain ⟨a, s6', hg, e6⟩ := liftE_mem h11
  have e6' : s6 = s6' := (Prod.mk.inj e6).2
  subst e6'
  have hr : s6 = s5 := by
    unfold fl4VcpuGet at hg
    obtain ⟨y, hy, g⟩ := bind_mem hg
    rw [(Prod.mk.inj (pure_mem g)).2]
    exact (getVcpu_mem hy).2
  rw [hr] at h12
  have keepU : ∀ {c : Prop} [Decidable c] {y : Except SyscallError Unit × State Unit},
      y ∈ ((NonDetE.unlessE c (NonDetE.throwError SyscallError.deleteFirst) : NonDetE (State Unit) SyscallError Unit)
        s5).1 → y.2 = s5 := fun {c} _ {y} hy => by
    unfold NonDetE.unlessE at hy
    by_cases hc : c
    · rw [if_pos hc] at hy; rw [returnOkE_mem hy]
    · rw [if_neg hc] at hy; rw [throwE_mem hy]
  rcases bindE_mem h12 with ⟨_, s7, h13, h14⟩ | ⟨e, s7, h13, h14⟩
  · have e7 : s7 = s5 := keepU h13
    rw [e7] at h14
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (returnOkE_mem h14)
    exact ⟨rfl, fun inv hi => ⟨_, _, (Except.ok.inj hi).symm⟩⟩
  · have e7 : s7 = s5 := keepU h13
    rw [e7] at h14
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h14
    exact ⟨rfl, fun inv hi => by cases hi⟩

theorem liftME_shape {α β : Type} {f : α → β} {m : NonDetE (State Unit) SyscallError α} {τ : State Unit}
    {r : Except SyscallError β} {s' : State Unit}
    (h : (r, s') ∈ ((NonDetE.liftME f m : NonDetE (State Unit) SyscallError β) τ).1) :
    ∃ r', (r', s') ∈ (m τ).1 ∧ ∀ b, r = .ok b → ∃ a, r' = .ok a ∧ b = f a := by
  unfold NonDetE.liftME at h
  rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (returnOkE_mem h2)
    exact ⟨.ok a, h1, fun b hb => ⟨a, rfl, (Except.ok.inj hb).symm⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact ⟨.error e, h1, fun b hb => by cases hb⟩

section inj
variable {blocking calling donate first : Bool} {label : Data} {args : List Data} {capIndex : CapRef}
  {slot : CslotPtr} {cap : Cap} {ex : List (Cap × CslotPtr)} {buffer : Option ObjRef}
  {r : Except SyscallError Fl4Invocation} {s' : State Unit}
variable (F : ArmFacts aag σ) (LU : LookedUp aag σ slot cap ex)
  (hL : fl4LabelOf label = archL .armVCPUInjectIRQ)
  (h : (r, s') ∈ ((fl4DecodeInvocation calling first label args capIndex slot cap ex buffer :
    SEMonad Unit Fl4Invocation) σ).1)
include F LU hL h

/-- **A cap that is not an architecture cap, under the InjectIRQ label**: the label-independent caps decode as at label 0;
every other decoder refuses an architecture label. -/
theorem decPost_injNonArch (hm : aag.mayEditReadyQueues) (hna : ∀ a, cap ≠ .archObjectCap a)
    (hI0 : Inv0 σ) (hbs : BoundShape (sigSet σ) σ) (hQ : NtfnQueueBlockedA (sigSet σ) σ) :
    DecPost aag σ blocking calling donate r s' := by
  have hl0 : fl4LabelOf 0 ≠ archL .armVCPUInjectIRQ := by decide
  have sw : ∀ c, c = cap → fl4DecodeInvocation (Z := Unit) calling first label args capIndex slot c ex buffer =
      fl4DecodeInvocation calling first 0 args capIndex slot c ex buffer →
      (r, s') ∈ ((fl4DecodeInvocation calling first 0 args capIndex slot cap ex buffer :
        SEMonad Unit Fl4Invocation) σ).1 := fun c hc e => by
    subst hc; rw [← e]; exact h
  have noOk : (∀ oper s, (Except.ok oper, s) ∉ ((fl4DecodeInvocation calling first label args capIndex slot cap ex buffer :
      SEMonad Unit Fl4Invocation) σ).1) → DecPost aag σ blocking calling donate r s' := fun no =>
    decPost_noOk F (roe_nonArch calling first label args capIndex slot cap ex buffer hna) h no
  cases cap with
  | endpointCap p b R =>
    exact decPost_endpoint F LU hl0 (sw _ rfl (by unfold fl4DecodeInvocation; rfl)) hm rfl
  | replyCap p R =>
    exact decPost_reply F LU hl0 (sw _ rfl (by unfold fl4DecodeInvocation; rfl)) hm rfl
  | notificationCap p b R =>
    exact decPost_notification F LU hl0 (sw _ rfl (by unfold fl4DecodeInvocation; rfl)) hm hI0 hbs hQ rfl
  | archObjectCap a => exact absurd rfl (hna a)
  | irqControlCap =>
    refine noOk (fun oper s hx => ?_)
    unfold fl4DecodeInvocation at hx
    rw [hL] at hx
    obtain ⟨inv, eo, hi⟩ := liftME_ok hx
    exact throw_no hi
  | irqHandlerCap irq =>
    refine noOk (fun oper s hx => ?_)
    unfold fl4DecodeInvocation at hx
    rw [hL] at hx
    obtain ⟨inv, eo, hi⟩ := liftME_ok hx
    unfold decodeIrqHandlerInvocation at hi
    rw [gen_spec_arch] at hi
    simp at hi
    exact throw_no hi
  | threadCap t =>
    refine noOk (fun oper s hx => ?_)
    unfold fl4DecodeInvocation at hx
    rw [hL] at hx
    dsimp only at hx
    split at hx
    · exact throw_no hx
    unfold fl4DecodeTcbInvocation at hx
    obtain ⟨inv, eo, hi⟩ := liftME_ok hx
    unfold decodeTcbInvocation at hi
    rw [gen_spec_arch] at hi
    exact throw_no hi
  | domainCap =>
    refine noOk (fun oper s hx => ?_)
    unfold fl4DecodeInvocation at hx
    rw [hL] at hx
    dsimp only at hx
    split at hx
    · exact throw_no hx
    obtain ⟨inv, eo, hi⟩ := liftME_ok hx
    unfold decodeDomainInvocation at hi
    rw [gen_spec_arch] at hi
    exact throw_no hi
  | schedContextCap sc k =>
    refine noOk (fun oper s hx => ?_)
    unfold fl4DecodeInvocation at hx
    rw [hL] at hx
    dsimp only at hx
    split at hx
    · exact throw_no hx
    obtain ⟨inv, eo, hi⟩ := liftME_ok hx
    unfold decodeSchedContextInvocation at hi
    rw [gen_spec_arch] at hi
    exact throw_no hi
  | schedControlCap =>
    refine noOk (fun oper s hx => ?_)
    unfold fl4DecodeInvocation at hx
    rw [hL] at hx
    dsimp only at hx
    split at hx
    · exact throw_no hx
    obtain ⟨inv, eo, hi⟩ := liftME_ok hx
    unfold decodeFl4SchedControlInvocation at hi
    obtain ⟨hc', -⟩ := bindE_unless hi
    rw [gen_spec_arch] at hc'
    cases hc'
  | cnodeCap o bits g =>
    refine noOk (fun oper s hx => ?_)
    unfold fl4DecodeInvocation at hx
    rw [hL] at hx
    dsimp only at hx
    split at hx
    · exact throw_no hx
    obtain ⟨inv, eo, hi⟩ := liftME_ok hx
    unfold decodeCnodeInvocation at hi
    obtain ⟨hc', -⟩ := bindE_unless hi
    rw [gen_spec_arch] at hc'
    revert hc'
    decide
  | untypedCap dev p sz f =>
    refine noOk (fun oper s hx => ?_)
    unfold fl4DecodeInvocation at hx
    rw [hL] at hx
    obtain ⟨inv, eo, hi⟩ := liftME_ok hx
    unfold fl4DecodeUntypedInvocationVirt at hi
    split at hi
    · exact throw_no hi
    unfold fl4DecodeUntypedInvocation decodeUntypedInvocationWith at hi
    obtain ⟨hc', -⟩ := bindE_unless hi
    rw [gen_spec_arch] at hc'
    cases hc'
  | _ =>
    refine noOk (fun oper s hx => ?_)
    unfold fl4DecodeInvocation at hx
    exact throw_no hx

/-- **A VCPU cap under the InjectIRQ label.** `hFl` **[J-pending, S4]**: the VCPU flush keeps the current thread and
the TCB objects; `hNV` **[J-pending, mechanical]**: any other architecture cap decodes read-only with no normal outcome
at this label. -/
theorem decPost_injArch (hFl : ∀ (vc : ObjRef) (τ : State Unit) (x : Unit × State Unit),
      x ∈ ((fl4VcpuFlush vc : SMonad Unit Unit) τ).1 → x.2.curThread = τ.curThread ∧
        ∀ q tc, τ.kheap q = some (.tcb tc) → x.2.kheap q = some (.tcb tc))
    (hNV : ∀ a, (∀ v, a ≠ ArchCap.vcpuCap v) → cap = .archObjectCap a →
      IsROE (fl4DecodeInvocation calling first label args capIndex slot cap ex buffer : SEMonad Unit Fl4Invocation) ∧
      ∀ oper s, (Except.ok oper, s) ∉ ((fl4DecodeInvocation calling first label args capIndex slot cap ex buffer :
        SEMonad Unit Fl4Invocation) σ).1)
    {a : ArchCap} (hc : cap = .archObjectCap a) : DecPost aag σ blocking calling donate r s' := by
  by_cases hv : ∃ v, a = .vcpuCap v
  swap
  · push_neg at hv
    obtain ⟨hro, no⟩ := hNV a hv hc
    exact decPost_noOk F hro h no
  obtain ⟨v, rfl⟩ := hv
  subst hc
  have hvo : aag.objAbs v = aag.subject := F.pas.cap_ref_owned LU.cap.own LU.cap.cap
    (by simp [capAuthConferred, archCapAuthConferred]) (o := v) (show v ∈ objRefsAc (.archObjectCap (.vcpuCap v)) from rfl)
  unfold fl4DecodeInvocation at h
  rw [hL] at h
  dsimp only at h
  obtain ⟨r1, h1, k1⟩ := liftME_shape (f := Fl4Invocation.invokeArchObject) h
  have e : (fl4ArchDecodeInvocation calling (archL .armVCPUInjectIRQ) args capIndex slot (.vcpuCap v) ex :
      SEMonad Unit Fl4ArchInvocation) =
      (NonDetE.liftME Fl4ArchInvocation.vcpu (decodeFl4VcpuInjectIrq v args) : SEMonad Unit Fl4ArchInvocation) := by
    unfold fl4ArchDecodeInvocation; rfl
  rw [e] at h1
  obtain ⟨r2, h2, k2⟩ := liftME_shape (f := Fl4ArchInvocation.vcpu) h1
  have good : Integrity aag σ s' ∧ PasRefined aag s' ∧ s'.curThread = σ.curThread ∧ BufFactsA s' σ.curThread ∧
      (∃ t, s'.kheap σ.curThread = some (.tcb t) ∧ IdleSt t.tcbState) ∧ FinK s' := by
    rcases injDec_shape h2 with ⟨hs, -⟩ | ⟨x, hx, hs, -⟩
    · subst hs; exact ⟨Integrity.refl _ _, F.pas, rfl, F.buf, F.tcb, F.ipc.k⟩
    · have V := fl4VcpuFlush_fin F.pas hvo hx
      obtain ⟨hcur, htcb⟩ := hFl v σ x hx
      obtain ⟨t, ht, hi⟩ := F.tcb
      obtain ⟨t', ht', a1, a2⟩ := F.buf
      rw [hs]
      exact ⟨V.1, V.2.1, hcur, ⟨t', htcb _ _ ht', a1, a2⟩, ⟨t, htcb _ _ ht, hi⟩,
        (VK.flush hvo σ F.pas F.ipc.k x hx).2.2⟩
  obtain ⟨gi, gp, gc, gb, gt, gk⟩ := good
  refine ⟨gi, gp, gc, gb, gt, fun oper er σp C hcd hpp y hy => ?_⟩
  obtain ⟨a1, ea1, eo⟩ := k1 oper er
  obtain ⟨b, eb, ea⟩ := k2 a1 ea1
  subst eo ea
  obtain ⟨i, lr, rfl⟩ : ∃ i lr, b = .injectIrq v i lr := by
    rcases injDec_shape h2 with ⟨-, hn⟩ | ⟨x, hx, -, hsh⟩
    · exact absurd eb (hn b)
    · exact hsh b eb
  unfold fl4PerformInvocation fl4ArchPerformInvocation at hy
  obtain ⟨a', s2, ha, e2⟩ := liftE_mem hy
  have P := perform_vcpu_injectIrq hvo i lr σp hpp (C.k gk) (a', s2) ha
  have ey : y.2 = s2 := (Prod.mk.inj e2).2
  rw [ey]
  have hns : ¬ IsSmc (Fl4Invocation.invokeArchObject (.vcpu (.injectIrq v i lr))) := by
    rintro ⟨c, e⟩; cases e
  exact ⟨P.1, P.2.1, fun rep hr => Or.inl (fl4PerformInvocation_short blocking calling donate _ hns σp y hy rep hr)⟩

end inj

/-- **`ArmRest`** from the entry's facts: the arms above, by cap kind and label. -/
theorem armRest_of_facts (F : ArmFacts aag σ) {blocking calling donate first : Bool} {cptr : CapRef}
    (hm : aag.mayEditReadyQueues) (hFR : FinRest aag FinK) (ha : ArchFinOk aag FinK) (HK : TcbHooks aag)
    (hnw : ∀ (c : Cap × CslotPtr) (a : ArchCap), c.1 = .archObjectCap a → a.isFrameCap = true →
      a.acapObj.toNat + 2 ^ pageBitsForSize a.acapFsize ≤ 2 ^ 64)
    (hI0 : Inv0 σ) (hbs : BoundShape (sigSet σ) σ) (hQ : NtfnQueueBlockedA (sigSet σ) σ)
    (hNtfn : ∀ sc s k' n, σ.kheap sc = some (.schedContext s k') → s.scNtfn = some n →
      (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy)
    (hYield : ∀ (σp : State Unit) sc', YieldPre aag sc' σp)
    (hFl : ∀ (vc : ObjRef) (τ : State Unit) (x : Unit × State Unit),
      x ∈ ((fl4VcpuFlush vc : SMonad Unit Unit) τ).1 → x.2.curThread = τ.curThread ∧
        ∀ q tc, τ.kheap q = some (.tcb tc) → x.2.kheap q = some (.tcb tc))
    (hNV : ∀ (label : Data) (args : List Data) (slot : CslotPtr) (cap : Cap) (ex : List (Cap × CslotPtr))
      (buffer : Option ObjRef) (a : ArchCap), (∀ v, a ≠ ArchCap.vcpuCap v) → cap = .archObjectCap a →
      fl4LabelOf label = archL .armVCPUInjectIRQ →
      IsROE (fl4DecodeInvocation calling first label args cptr slot cap ex buffer : SEMonad Unit Fl4Invocation) ∧
      ∀ oper s, (Except.ok oper, s) ∉ ((fl4DecodeInvocation calling first label args cptr slot cap ex buffer :
        SEMonad Unit Fl4Invocation) σ).1) :
    ArmRest aag σ blocking calling donate first cptr := by
  intro label args slot cap ex buffer LU hr r s' h
  by_cases hL : fl4LabelOf label = archL .armVCPUInjectIRQ
  · cases cap with
    | archObjectCap a =>
      exact decPost_injArch F LU hL h hFl (fun a' hv hc => hNV label args slot _ ex buffer a' hv hc hL) rfl
    | _ => exact decPost_injNonArch F LU hL h hm (fun a e => by cases e) hI0 hbs hQ
  · rcases hr with ⟨p, b, R, rfl⟩ | ⟨t, rfl⟩ | ⟨sc, k, rfl⟩ | e
    · exact decPost_notification F LU hL h hm hI0 hbs hQ rfl
    · exact decPost_thread F LU hL h hm hFR ha HK rfl (fun c _ => hnw c)
    · exact decPost_schedContext F LU hL h hm rfl (hNtfn sc) hYield
    · exact absurd e hL

end

end Fl4ProofsA64.P4
