/-
P4 (DESIGN.md §9), confidentiality **C5, the decode → perform bridge, part 1** (endpoint, notification, reply, IRQ handler and domain arms).

`decodeInvocation_sim` says two related runs decode to the same invocation; `performInvocation_rr2` wants the **arm precondition** (`TopPre2`) of that invocation in each state. This module derives it, arm by arm, from the cap the invoker holds (`Held`: the slot is the subject's and
holds the cap, from `lookupCapAndSlot_owned`) and the named single-state facts of `DecInv` (the scope preconditions of the C3 IPC heads; each is guarded by the cap the subject holds, so none is a statement about unrelated objects):
* `decode_endpoint`: `invokeEndpoint ep badge (allowGrant ∈ R) (allowGrantReply ∈ R)` and `AllowSend ∈ R`; `epArm_pre`: `EpArmPre` from `EpCapPre` (`EpCapPre.of_lookup`'s fields) and the `SendPreI` / `SendDonPreI` branch fact;
* `decode_notification`, `ntfnArm_pre`: `canRead n` from the held cap (`heldNtfn_read`) and `SigPending ∨ WakePre`;
* `decode_reply`, `replyArm_pre`: `canRead r` from the `reply` edge (`replyRev`) and `ReplyPre`;
* `irqHandlerArm_pre`: `IrqHdlPre`.

Not here: the CNode, IRQ control and TCB arms (`CnodeOk`, the control / handler slots, `TcbOkF`: from the decoders' outputs), the arms under `W`. No [J]/[W]; the scope facts of `DecInv` are [S].
-/
import Fl4ProofsA64.P4.ConfInvTopFull
import Fl4ProofsA64.P4.ConfTopInv
import Fl4ProofsA64.P4.ConfDonTopInv
import Fl4ProofsA64.P4.ConfSysFront
import Fl4ProofsA64.P4.ConfDecodeBase
import Fl4ProofsA64.P4.AcDecodeIrq
import Fl4ProofsA64.P4.ConfTcbBridge

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The slot is the subject's and holds the cap (`lookupCapAndSlot_owned`). -/
structure Held (aag : PASA L) (s : State DetExt) (slot : CslotPtr) (cap : Cap) : Prop where
  own : aag.objAbs slot.1 = aag.subject
  cap : capsOfState s slot = some cap
  holder : HolderOkA s slot.1

theorem held_of_lookup {aag : PASA L} {s s' : State DetExt} (hp : PasRefined aag s) {thread : ObjRef} (hown : aag.objAbs thread = aag.subject)
    {cptr : CapRef} {cap : Cap} {slot : CslotPtr}
    (h : (Except.ok (cap, slot), s') ∈ ((lookupCapAndSlot thread cptr : LFMonad DetExt (Cap × CslotPtr)) s).1) : s' = s ∧ Held aag s slot cap := by
  obtain ⟨e, h1, h2, h3⟩ := lookupCapAndSlot_owned hp hown h
  exact ⟨e, ⟨h1, h2, h3⟩⟩

/-- The single-state facts the arms need besides the cap: the system invariants and the scope preconditions of the C3 heads, each guarded by a cap the subject holds. -/
structure DecInv (aag : PASA L) (K : State DetExt → Prop) (block call canDonate : Bool) (s : State DetExt) : Prop where
  refined : PasRefined aag s
  qcap : AcInvQcapA s
  own : aag.objAbs s.curThread = aag.subject
  thread : ∃ x, s.kheap s.curThread = some (.tcb x)
  send : ∀ (ep : ObjRef) (R : CapRights) (cg cgr : Bool), EpCapPre aag s.curThread ep R s → Rights.allowWrite ∈ R →
    (if canDonate = true then SendDonPreI s.curThread ep block call cg cgr s else SendPreI s.curThread ep block call cg cgr s)
  ntfn : ∀ (sl : CslotPtr) (n : ObjRef) (b : Badge) (R : CapRights), Held aag s sl (.notificationCap n b R) → Rights.allowWrite ∈ R →
    SigPending n s ∨ WakePre n s
  reply : ∀ (sl : CslotPtr) (r : ObjRef) (R : CapRights), Held aag s sl (.replyCap r R) →
    ReplyPre aag s.curThread r (decide (Rights.allowGrant ∈ R)) s
  noSwitch : NoSwitch s

theorem decode_endpoint {s : State DetExt} {fp : Bool} {label : Data} {args : List Data} {ci : CapRef} {slot : CslotPtr} {ep : ObjRef} {b : Badge} {R : CapRights}
    {ex : List (Cap × CslotPtr)} {buf : Option ObjRef} {inv : Invocation}
    (h : (Except.ok inv, s) ∈ ((decodeInvocation fp label args ci slot (.endpointCap ep b R) ex buf : SEMonad DetExt Invocation) s).1) :
    Rights.allowWrite ∈ R ∧ inv = .invokeEndpoint ep b (decide (Rights.allowGrant ∈ R)) (decide (Rights.allowGrantReply ∈ R)) := by
  unfold decodeInvocation at h
  dsimp only at h
  by_cases hw : AllowSend ∈ R
  · rw [if_pos hw] at h
    exact ⟨hw, Except.ok.inj (Prod.mk.inj (returnOkE_mem h)).1⟩
  · rw [if_neg hw] at h
    cases (Prod.mk.inj (throwE_mem h)).1

theorem epArm_pre {aag : PASA L} {K : State DetExt → Prop} {block call canDonate : Bool} {s : State DetExt} (hi : DecInv aag K block call canDonate s)
    {sl : CslotPtr} {ep : ObjRef} {b : Badge} {R : CapRights} (hh : Held aag s sl (.endpointCap ep b R)) (hw : Rights.allowWrite ∈ R) :
    EpArmPre aag ep block call (decide (Rights.allowGrant ∈ R)) (decide (Rights.allowGrantReply ∈ R)) canDonate s := by
  have hc : EpCapPre aag s.curThread ep R s :=
    ⟨hi.refined, hi.qcap, ⟨sl, b, hh.cap, hh.holder, hh.own.trans hi.own.symm⟩, hi.thread⟩
  exact ⟨hi.own, R, hw, hc, hi.send ep R _ _ hc hw⟩

theorem decode_notification {s : State DetExt} {fp : Bool} {label : Data} {args : List Data} {ci : CapRef} {slot : CslotPtr} {n : ObjRef} {b : Badge} {R : CapRights}
    {ex : List (Cap × CslotPtr)} {buf : Option ObjRef} {inv : Invocation}
    (h : (Except.ok inv, s) ∈ ((decodeInvocation fp label args ci slot (.notificationCap n b R) ex buf : SEMonad DetExt Invocation) s).1) :
    Rights.allowWrite ∈ R ∧ inv = .invokeNotification n b := by
  unfold decodeInvocation at h
  dsimp only at h
  by_cases hw : AllowSend ∈ R
  · rw [if_pos hw] at h
    exact ⟨hw, Except.ok.inj (Prod.mk.inj (returnOkE_mem h)).1⟩
  · rw [if_neg hw] at h
    cases (Prod.mk.inj (throwE_mem h)).1

theorem decode_reply {s : State DetExt} {fp : Bool} {label : Data} {args : List Data} {ci : CapRef} {slot : CslotPtr} {r : ObjRef} {R : CapRights}
    {ex : List (Cap × CslotPtr)} {buf : Option ObjRef} {inv : Invocation}
    (h : (Except.ok inv, s) ∈ ((decodeInvocation fp label args ci slot (.replyCap r R) ex buf : SEMonad DetExt Invocation) s).1) :
    inv = .invokeReply r (decide (Rights.allowGrant ∈ R)) := by
  unfold decodeInvocation at h
  dsimp only at h
  exact Except.ok.inj (Prod.mk.inj (returnOkE_mem h)).1

theorem ntfnArm_pre {aag : PASA L} {K : State DetExt → Prop} {block call canDonate : Bool} {s : State DetExt} (hi : DecInv aag K block call canDonate s)
    {sl : CslotPtr} {n : ObjRef} {b : Badge} {R : CapRights} (hh : Held aag s sl (.notificationCap n b R)) (hw : Rights.allowWrite ∈ R) :
    NtfnArmPre aag n s := by
  refine ⟨heldNtfn_read hi.refined hh.own hh.cap, ?_⟩
  rcases hi.ntfn sl n b R hh hw with h | h
  · exact Or.inl h
  · exact Or.inr ⟨heldCap_edge hi.refined hh.own hh.cap (a := .notify) (by simp [objRefsAc, objRefs]) (by simp [capAuthConferred, capRightsToAuth, hw]),
      hi.refined, h⟩

theorem replyArm_pre {aag : PASA L} {K : State DetExt → Prop} {block call canDonate : Bool} {s : State DetExt} (hi : DecInv aag K block call canDonate s)
    {sl : CslotPtr} {r : ObjRef} {R : CapRights} (hh : Held aag s sl (.replyCap r R)) :
    ReplyArmPre aag r (decide (Rights.allowGrant ∈ R)) s :=
  ⟨hi.own, canRead_subject ((hi.refined.replyCapLabel sl r R hh.cap).symm.trans hh.own), hi.reply sl r R hh⟩

theorem irqHandler_label {aag : PASA L} {s : State DetExt} (hp : PasRefined aag s) {irq : Irq} (hh : HeldOwned aag s (.irqHandlerCap irq)) :
    aag.irqAbs irq = aag.subject := by
  obtain ⟨sl, hown, hcs⟩ := hh
  have h := hp.irqs _ _ _ (StateIrqsToPolicy.controlled sl (.irqHandlerCap irq) irq hcs (by simp [capIrqsControlled]))
  rw [hown] at h
  exact (hp.wf.1 _ h).symm

theorem irqHdlPre_of_held {aag : PASA L} {K : State DetExt → Prop} {block call canDonate : Bool} {s : State DetExt} (hi : DecInv aag K block call canDonate s)
    (hK : K s) {irq : Irq} (hh : HeldOwned aag s (.irqHandlerCap irq)) : IrqHdlPre aag K irq s := by
  have e := irqHandler_label hi.refined hh
  refine ⟨hi.refined, hK, ?_, ?_⟩
  · show SubjectReads aag.policy aag.subject (aag.irqAbs irq)
    rw [e]; exact SubjectReads.lrefl
  · rw [← hi.refined.irqMap irq] at e
    exact canRead_subject e

theorem irqSetHandler_pre {aag : PASA L} {K : State DetExt → Prop} {block call canDonate : Bool} {s : State DetExt} (hi : DecInv aag K block call canDonate s)
    (hK : K s) {irq : Irq} (hh : HeldOwned aag s (.irqHandlerCap irq)) {hs : CslotPtr} (hsl : aag.objAbs hs.1 = aag.subject) :
    IrqHdlPre aag K irq s ∧ aag.canRead hs.1 ∧ aag.objAbs hs.1 = aag.objAbs (s.interruptIrqNode irq) :=
  ⟨irqHdlPre_of_held hi hK hh, canRead_subject hsl,
    by rw [hi.refined.irqMap irq, irqHandler_label hi.refined hh]; exact hsl⟩

theorem domainArm_pre {aag : PASA L} {K : State DetExt → Prop} {block call canDonate : Bool} {s : State DetExt} (hi : DecInv aag K block call canDonate s)
    (W : Invocation → State DetExt → Prop) (d : DomainInvocation) (hW : ∀ a b, d = .invokeDomainSet a b → W (.invokeDomain d) s) :
    TopPre2 aag K W block call canDonate (.invokeDomain d) s := by
  cases d with
  | invokeDomainSet a b => exact hW a b rfl
  | invokeDomainScheduleConfigure _ _ _ => trivial
  | invokeDomainScheduleSetStart _ => exact hi.noSwitch

theorem ite_throw_ok {s : State DetExt} {fp : Bool} {B : SEMonad DetExt Invocation} {e : SyscallError} {inv : Invocation}
    (h : (Except.ok inv, s) ∈ ((if fp = true then NonDetE.throwError e else B : SEMonad DetExt Invocation) s).1) : (Except.ok inv, s) ∈ (B s).1 := by
  by_cases hf : fp = true
  · rw [if_pos hf] at h; cases (Prod.mk.inj (throwE_mem h)).1
  · rw [if_neg hf] at h; exact h

/-- **The decoded invocation meets its arm precondition** (`TopPre2`), for the covered arms; the TCB arm is the premise `hTcb` (the TCB line, A2b), the arms under `W` the premise `hW`, and the CNode arm the premise `hCn` (`CnodeOk` of the decoded invocation: insert / move / rotate from `CnodeAuth`, revoke / delete from the root-CNode lookup; the badged-send cancel is outside `CnodeOk`)
(each guarded by the decode result: not a free hypothesis on arbitrary invocations). -/
theorem decode_pre2 {aag : PASA L} {K : State DetExt → Prop} {block call canDonate : Bool} {s : State DetExt} (hi : DecInv aag K block call canDonate s)
    (hK : K s) (W : Invocation → State DetExt → Prop) {fp : Bool} {label : Data} {args : List Data} {ci : CapRef} {slot : CslotPtr} {cap : Cap}
    {ex : List (Cap × CslotPtr)} {buf : Option ObjRef} {inv : Invocation} (hh : Held aag s slot cap)
    (hex : ∀ ec ∈ ex, aag.objAbs ec.2.1 = aag.subject ∧ capsOfState s ec.2 = some ec.1)
    (hd : (Except.ok inv, s) ∈ ((decodeInvocation fp label args ci slot cap ex buf : SEMonad DetExt Invocation) s).1)
    (hTcb : ∀ i, inv = .invokeTCB i → TcbSt aag K (W inv) label ex i s) (hCn : ∀ i, inv = .invokeCNode i → CnodeOk aag i)
    (hW : ¬ TopCov2 aag inv → W inv s) :
    TopPre2 aag K W block call canDonate inv s := by
  have hho : ∀ c, capsOfState s slot = some c → HeldOwned aag s c := fun c h => ⟨slot, hh.own, h⟩
  cases cap with
  | endpointCap ep b R => obtain ⟨hw, rfl⟩ := decode_endpoint hd; exact epArm_pre hi hh hw
  | notificationCap n b R => obtain ⟨hw, rfl⟩ := decode_notification hd; exact ntfnArm_pre hi hh hw
  | replyCap r R => rw [decode_reply hd]; exact replyArm_pre hi hh
  | irqControlCap =>
    unfold decodeInvocation at hd
    dsimp only at hd
    obtain ⟨ic, rfl, hic⟩ := liftME_ok hd
    obtain ⟨-, hauth⟩ := decodeIrqControl_auth hi.refined ⟨hh.own, hh.cap⟩ (fun c hc => by
      obtain ⟨ec, hec, rfl⟩ := List.mem_map.1 hc
      exact ⟨ec.2, (hex ec hec).1, (hex ec hec).2⟩) hic
    cases ic with
    | irqControl irq hs cs =>
      obtain ⟨-, hc, hhs⟩ := hauth
      exact ⟨canRead_subject hc, canRead_subject hhs, hc.trans hhs.symm, hi.refined, hK⟩
    | archIRQControl a => exact hW (by simp [TopCov2, TopCov])
  | irqHandlerCap irq =>
    unfold decodeInvocation at hd
    dsimp only at hd
    obtain ⟨ih, rfl, hih⟩ := liftME_ok hd
    obtain ⟨-, hauth⟩ := decodeIrqHandler_auth hi.refined (hho _ hh.cap) hex hih
    cases ih with
    | aCKIrq irq' => trivial
    | clearIRQHandler irq' => exact irqHdlPre_of_held hi hK hauth
    | setIRQHandler irq' c' sl' => exact irqSetHandler_pre hi hK hauth.1 hauth.2.1
  | threadCap t =>
    unfold decodeInvocation at hd
    dsimp only at hd
    obtain ⟨i, rfl, hdi⟩ := liftME_ok (ite_throw_ok hd)
    exact tcbPre_of_decode hi.refined (hho _ hh.cap) hex hh.own hdi (hTcb i rfl) hW
  | domainCap =>
    unfold decodeInvocation at hd
    dsimp only at hd
    obtain ⟨d, rfl, -⟩ := liftME_ok (ite_throw_ok hd)
    exact domainArm_pre hi W d (fun a b e => hW (by subst e; simp [TopCov2, TopCov]))
  | schedContextCap sc n =>
    unfold decodeInvocation at hd
    dsimp only at hd
    obtain ⟨a, rfl, -⟩ := liftME_ok (ite_throw_ok hd)
    exact hW (by simp [TopCov2, TopCov])
  | schedControlCap =>
    unfold decodeInvocation at hd
    dsimp only at hd
    obtain ⟨a, rfl, -⟩ := liftME_ok (ite_throw_ok hd)
    exact hW (by simp [TopCov2, TopCov])
  | cnodeCap o r g =>
    unfold decodeInvocation at hd
    dsimp only at hd
    obtain ⟨i, rfl, -⟩ := liftME_ok (ite_throw_ok hd)
    exact ⟨hCn i rfl, hi.refined, hK⟩
  | untypedCap dev p sz fi =>
    unfold decodeInvocation at hd
    dsimp only at hd
    obtain ⟨a, rfl, -⟩ := liftME_ok hd
    exact hW (by simp [TopCov2, TopCov])
  | archObjectCap a =>
    unfold decodeInvocation at hd
    dsimp only at hd
    obtain ⟨a', rfl, -⟩ := liftME_ok hd
    exact hW (by simp [TopCov2, TopCov])
  | _ => 
    unfold decodeInvocation at hd
    dsimp only at hd
    cases (Prod.mk.inj (throwE_mem hd)).1

/-- **`CnodeOk` of a decoded CNode invocation** (the badged-send cancel excluded: `[S]`, `hnc`): the slots of insert / move / rotate / revoke / delete are the subject's (`decodeCnodeInvocation_auth`). -/
theorem cnodeOk_of_decode {aag : PASA L} {s : State DetExt} (hp : PasRefined aag s) {label : Data} {args : List Data} {cap : Cap} {excaps : List Cap}
    (hcap : ∀ o r g, cap = .cnodeCap o r g → aag.objAbs o = aag.subject)
    (hex : ∀ c ∈ excaps, ∃ ptr, aag.objAbs ptr.1 = aag.subject ∧ capsOfState s ptr = some c) {i : CnodeInvocation} {s' : State DetExt}
    (h : (Except.ok i, s') ∈ ((decodeCnodeInvocation label args cap excaps : SEMonad DetExt CnodeInvocation) s).1)
    (hnc : ∀ c, i ≠ .cancelBadgedSendsCall c) : CnodeOk aag i := by
  obtain ⟨-, ha⟩ := decodeCnodeInvocation_auth hp hcap hex h
  cases i with
  | revokeCall d => exact ha
  | deleteCall d => exact ha
  | insertCall c src dest =>
    have ha' : CnodeAuth aag s (.insertCall c src dest) := ha
    cases ha' with
    | insert _ _ _ h1 h2 _ => exact ⟨h1, h2⟩
  | moveCall c src dest =>
    have ha' : CnodeAuth aag s (.moveCall c src dest) := ha
    cases ha' with
    | move _ _ _ h1 h2 _ => exact ⟨h1, h2⟩
  | rotateCall c1 c2 s1 s2 s3 =>
    have ha' : CnodeAuth aag s (.rotateCall c1 c2 s1 s2 s3) := ha
    cases ha' with
    | rotate _ _ _ _ _ h1 h2 h3 _ _ _ => exact ⟨h1, h2, h3⟩
  | cancelBadgedSendsCall c => exact absurd rfl (hnc c)

end

end Fl4ProofsA64.P4
