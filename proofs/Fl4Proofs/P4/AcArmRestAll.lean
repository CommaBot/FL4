/-
P4 (DESIGN.md §9), X2 W4, x86: **`ArmRest` for the SchedContext, CNode and Untyped caps, and `ArmRest` filled** (`armRest_all`).

* SchedContext (`decPost_schedContext`): the two arms that unbind the context's notification read the back link `Links.scNtfn` (no `reset` edge);
  the held context is not the idle one (`Links.noIdleSc`); the yield arm is `yieldPre_of_links`. No premise beyond `mayEditReadyQueues`.
* CNode (`decPost_cnode`): `decodeCnodeInvocation_auth` at `σ`, S2f's final arms at the perform state. Premises: `ArchFinOk aag FinK''` [W] and
  `HolderOkA` of every slot of the subject's that holds a cap [J] (`AcInvA`).
* Untyped (`decPost_untyped`): S2f's `untyped_decode_perform`. Premises: `UtValid` of held untyped caps [J], `3 ≤ resetChunkBits` [P],
  the subject's domain, the Reply Grant label.
* `armRest_all`: every `RestCase` from the arm theorems, under `RestHooks`. `ArchFinOk` and `TcbHooks` are not among them: they come from
  `tcbHooks` (`SchedHook` is proved, `schedHookU`), leaving the [S] `ArchFinHyp`. The frame-batch arm is not among them either (`frameBatchArm`).
-/
import Fl4Proofs.P4.AcTcbHooksX
import Fl4Proofs.P4.AcDispatchS3b
import Fl4Proofs.P4.AcCurKeepS3b
import Fl4Proofs.P4.AcYieldPre
import Fl4Proofs.P4.AcArmRestNtfn
import Fl4Proofs.P4.AcArmRestIrq
import Fl4Proofs.P4.AcArchPerform
import Fl4Proofs.P4.AcExtFrameBatch
import Fl4Proofs.P4.AcFinScArm
import Fl4Proofs.P4.AcFinThread
import Fl4Proofs.P4.AcInvCnode
import Fl4Proofs.P4.AcInvUt

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ σp : State Unit} {t0 : ObjRef}

/-! ## SchedContext -/

instance (p : ObjRef) : IsCT (schedContextResume p : SMonad Unit Unit) := by
  ctInst schedContextResume

theorem PolicyWf.ntfnBind_sched {aag : PASX L} (hw : aag.PolicyWf) :
    ∀ s n, (s, Auth.ntfnBind, n) ∈ aag.policy → (n, Auth.sigDonate, s) ∈ aag.policy := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hw
  exact h

/-- `ScInvAuth`, with only the ownership of the context `sc0` in the two arms that unbind its notification. -/
def ScInvAuthB (aag : PASX L) (σ : State Unit) (sc0 : ObjRef) : SchedContextInvocation → Prop
  | .invokeSchedContextUnbindObject sc (.notificationCap _ _ _) => sc = sc0
  | .invokeSchedContextUnbind sc => sc = sc0
  | iv => ScInvAuth aag σ iv

theorem decodeSchedContextInvocation_authB {label : Data} {sc : ObjRef} {ex : List Cap} {inv : SchedContextInvocation}
    {s' : State Unit} (hp : PasRefined aag σ) (hs : aag.objAbs sc = aag.subject) (hx : ∀ c ∈ ex, HeldOwned aag σ c)
    (hsb : ∀ n b r, Cap.notificationCap n b r ∈ ex → (aag.objAbs n, Auth.sigDonate, aag.objAbs sc) ∈ aag.policy)
    (h : (Except.ok inv, s') ∈ ((decodeSchedContextInvocation label sc ex : SEMonad Unit SchedContextInvocation) σ).1) :
    ScInvAuthB aag σ sc inv := by
  unfold decodeSchedContextInvocation at h
  generalize genInvocationType label = g at h
  by_cases e1 : g = .schedContextConsumed
  · subst e1
    obtain ⟨rfl, rfl⟩ := returnOkE_ok h
    exact hs
  by_cases e2 : g = .schedContextBind
  · subst e2
    replace h : (Except.ok inv, s') ∈ ((decodeSchedContextBind sc ex : SEMonad Unit SchedContextInvocation) σ).1 := h
    unfold decodeSchedContextBind at h
    obtain ⟨hne, h⟩ := bindE_when h
    rcases ex with _ | ⟨c, cs⟩
    · exact absurd rfl hne
    have hxo := hx c List.mem_cons_self
    cases c
    case threadCap t =>
      dH h; dL h; dW h; dL h; dW h; dL h; dL h; dW h
      obtain ⟨rfl, rfl⟩ := returnOkE_ok h
      exact ⟨hs, hxo.threadCap hp⟩
    case notificationCap p n b =>
      dH h; dL h; dW h; dL h; dW h
      obtain ⟨rfl, rfl⟩ := returnOkE_ok h
      exact ⟨hs, hxo.ntfn_reset hp, hsb _ _ _ List.mem_cons_self⟩
    all_goals (dH h; dL h; thr h)
  by_cases e3 : g = .schedContextUnbindObject
  · subst e3
    replace h : (Except.ok inv, s') ∈ ((decodeSchedContextUnbindObject sc ex : SEMonad Unit SchedContextInvocation) σ).1 := h
    unfold decodeSchedContextUnbindObject at h
    obtain ⟨hne, h⟩ := bindE_when h
    rcases ex with _ | ⟨c, cs⟩
    · exact absurd rfl hne
    cases c
    case threadCap t =>
      dH h; dL h; dW h; dL h; dW h
      obtain ⟨rfl, rfl⟩ := returnOkE_ok h
      exact hs
    case notificationCap p n b =>
      dH h; dL h; dW h
      obtain ⟨rfl, rfl⟩ := returnOkE_ok h
      exact rfl
    all_goals (dH h; thr h)
  by_cases e4 : g = .schedContextYieldTo
  · subst e4
    unfold decodeSchedContextYieldTo at h
    dL h; dW h; dL h; dW h; dL h; dL h; dW h; dL h; dW h
    obtain ⟨rfl, rfl⟩ := returnOkE_ok h
    exact hs
  by_cases e5 : g = .schedContextUnbind
  · subst e5
    dL h; dL h; dW h
    obtain ⟨rfl, rfl⟩ := returnOkE_ok h
    exact rfl
  cases g <;> first
    | exact absurd rfl e1 | exact absurd rfl e2 | exact absurd rfl e3 | exact absurd rfl e4 | exact absurd rfl e5
    | (thr h)

theorem invokeSchedContext_stepL (hm : aag.mayEditReadyQueues) {sc : ObjRef} {iv : SchedContextInvocation}
    {y : List Data × State Unit} (hp : PasRefined aag σ) (hL : Links σ) (hne : sc ≠ idleScPtr)
    (hs : aag.objAbs sc = aag.subject) (hcur : aag.objAbs σ.curThread = aag.subject) (ha : ScInvAuthB aag σ sc iv)
    (h : y ∈ ((invokeSchedContext iv : SMonad Unit (List Data)) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  have full : ScInvAuth aag σ iv → Integrity aag σ y.2 ∧ PasRefined aag y.2 := fun ha' => by
    refine invokeSchedContext_full hm hp ha' hcur (fun sc' e => ?_)
      (fun sc' _ σ' y' hy' => (inferInstance : IsCT (schedContextResume sc' : SMonad Unit Unit)).ct σ' y' hy') h
    subst e
    exact yieldPre_of_links hm hp hL ha'
  cases iv with
  | invokeSchedContextConsumed s => exact full ha
  | invokeSchedContextBind s c => exact full ha
  | invokeSchedContextYieldTo s => exact full ha
  | invokeSchedContextUnbindObject s c =>
    cases c
    case notificationCap n b r =>
      have e : s = sc := ha
      subst e
      simp only [invokeSchedContext] at h
      obtain ⟨⟨u1, σ1⟩, hy1, h1⟩ := bind_mem h
      have I1 := schedContextUnbindNtfn_fin hp hs (fun y' k n' hy hn => hL.scNtfn s y' k n' hy hne hn) hy1
      have e := pure_mem h1
      subst e
      exact I1
    all_goals exact full ha
  | invokeSchedContextUnbind s =>
    have e : s = sc := ha
    subst e
    simp only [invokeSchedContext] at h
    obtain ⟨⟨u1, σ1⟩, hy1, h1⟩ := bind_mem h
    have L1 : Links σ1 := hL.of_KL (KL.ofKB (KB.schedContextUnbindAllTcbs schedKeepB s)) hy1
    obtain ⟨I1, P1⟩ := schedContextUnbindAllTcbs_fin hm hp hs hy1
    obtain ⟨⟨u2, σ2⟩, hy2, h2⟩ := bind_mem h1
    obtain ⟨I2, P2⟩ := schedContextUnbindNtfn_fin P1 hs (fun y' k n' hy hn => L1.scNtfn s y' k n' hy hne hn) hy2
    obtain ⟨⟨u3, σ3⟩, hy3, h3⟩ := bind_mem h2
    obtain ⟨I3, P3, -⟩ := schedContextUnbindReply_pik hp.wf hs σ2 P2 _ hy3
    have e := pure_mem h3
    subst e
    exact ⟨Integrity.trans I1 (Integrity.trans I2 I3), P3⟩

section arms
variable {blocking calling donate first : Bool} {label : Data} {args : List Data} {capIndex : CapRef}
  {slot : CslotPtr} {cap : Cap} {ex : List (Cap × CslotPtr)} {buffer : Option ObjRef}
  {r : Except SyscallError Fl4Invocation} {s' : State Unit}
variable (F : ArmFacts aag σ) (LU : LookedUp aag σ slot cap ex)
  (h : (r, s') ∈ ((fl4DecodeInvocation first label args capIndex slot cap ex buffer :
    SEMonad Unit Fl4Invocation) σ).1)
include F LU h

/-- **A SchedContext invocation** through a held SchedContext cap. -/
theorem decPost_schedContext (hm : aag.mayEditReadyQueues) {sc : ObjRef} {k : Nat} (hc : cap = .schedContextCap sc k) :
    DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F h fun oper ho σp C hcd hpp y hy => ?_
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
      (aag.objAbs n, Auth.sigDonate, aag.objAbs sc) ∈ aag.policy := fun n b R hm' => by
    obtain ⟨x, hx', ex'⟩ := List.mem_map.1 hm'
    have H := LU.extra x hx'
    rw [ex'] at H
    have edge : (aag.subject, Auth.ntfnBind, aag.objAbs n) ∈ aag.policy := by
      rw [← H.own]
      exact F.pas.objs _ _ _ (.caps x.2 _ n .ntfnBind H.cap (by simp [objRefsAc, objRefs])
        (by simp [capAuthConferred, capRightsToAuth]))
    rw [hs]
    exact PolicyWf.ntfnBind_sched F.pas.wf _ _ edge
  have ha := decodeSchedContextInvocation_authB F.pas hs hx hsb hi
  have ha' : ScInvAuthB aag σp sc inv := by
    cases inv with
    | invokeSchedContextConsumed s => exact ha
    | invokeSchedContextBind s c => cases c <;> exact ha
    | invokeSchedContextUnbindObject s c => cases c <;> exact ha
    | invokeSchedContextUnbind s => exact ha
    | invokeSchedContextYieldTo s => exact ha
  unfold fl4PerformInvocation at hy
  obtain ⟨a, hy'⟩ := arm_lift hy
  exact invokeSchedContext_stepL hm hpp (F.kk.carry C).links (F.kk.links.noIdleSc sc k ⟨slot, LU.cap.holder, LU.cap.cap⟩)
    hs (by rw [C.cur]; exact F.own) ha' hy'

/-! ## CNode -/

/-- **A CNode invocation** through a held CNode cap. -/
theorem decPost_cnode [X86HwP] (hm : aag.mayEditReadyQueues) (AF : ArchFinOk aag FinK'')
    (hhold : ∀ s : CslotPtr, aag.objAbs s.1 = aag.subject → ∀ c, capsOfState σ s = some c → HolderOkA σ s.1)
    {o : ObjRef} {bits : Nat} {g : List Bool} (hc : cap = .cnodeCap o bits g) :
    DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  split at ho
  · exact absurd ho throw_no
  obtain ⟨inv, eo, hi⟩ := liftME_ok ho
  subst eo
  have hcap : ∀ o' r' g', Cap.cnodeCap o bits g = .cnodeCap o' r' g' → aag.objAbs o' = aag.subject := fun o' r' g' e => by
    obtain ⟨rfl, -, -⟩ := Cap.cnodeCap.inj e
    exact F.pas.cnodeCap_owned LU.cap.own LU.cap.cap
  have hex : ∀ c ∈ ex.map Prod.fst, ∃ ptr, aag.objAbs ptr.1 = aag.subject ∧ capsOfState σ ptr = some c := fun c hcm => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hcm
    exact ⟨x.2, (LU.extra x hx).own, (LU.extra x hx).cap⟩
  obtain ⟨-, hauth⟩ := decodeCnodeInvocation_auth F.pas hcap hex hi
  cases inv with
  | insertCall c s d => exact perform_cnode hpp C hauth hy
  | moveCall c s d => exact perform_cnode hpp C hauth hy
  | rotateCall c1 c2 s1 s2 s3 => exact perform_cnode hpp C hauth hy
  | revokeCall d => exact perform_cnode_revoke (finRest_K'' hm) AF hpp F.kk C hauth hy
  | deleteCall d => exact perform_cnode_delete (finRest_K'' hm) AF hpp F.kk C hauth hy
  | cancelBadgedSendsCall c =>
    obtain ⟨s, hown, hcs, hrt⟩ := hauth
    cases c <;> try (simp [hasCancelSendRights] at hrt; done)
    rename_i ep b R
    unfold fl4PerformInvocation at hy
    refine arm_unit hy fun z hz => ?_
    unfold invokeCnode withoutPreemption at hz
    obtain ⟨a, s1, h1, e⟩ := liftE_mem hz
    rw [e]
    have hcsp : capsOfState σp s = some (.endpointCap ep b R) := by rw [C.caps]; exact hcs
    have hreset : (aag.subject, Auth.reset, aag.objAbs ep) ∈ aag.policy := by
      have := hpp.objs _ _ _ (.caps s _ ep .reset hcsp (by simp [objRefsAc, objRefs]) (Or.inl rfl))
      rwa [hown] at this
    have H : HeldAt aag σ s (.endpointCap ep b R) := ⟨hhold s hown _ hcs, hown, hcs⟩
    unfold NonDet.when at h1
    split at h1
    · exact cancelBadgedSends_step hm hpp hreset (F.kk.carry C).k ⟨b, R, s, (H.carry C).holder, hcsp⟩ (C.inv F.ipc).dir h1
    · have e1 : (a, s1) = ((), σp) := h1
      rw [(Prod.mk.inj e1).2]
      exact ⟨Integrity.refl _ _, hpp⟩

/-! ## Untyped -/

/-- **An Untyped invocation** through a held untyped cap. -/
theorem decPost_untyped (hut : ∀ sl dev p n f, capsOfState σ sl = some (.untypedCap dev p n f) → UtValid p n f)
    (hcb : 3 ≤ resetChunkBits) (hdom : aag.subject ∈ aag.domainAbs σ.curDomain) (hgr : aag.subject ∈ aag.replyGrantLabels)
    {dev : Bool} {p : ObjRef} {n f : Nat} (hc : cap = .untypedCap dev p n f) :
    DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  obtain ⟨inv, eo, hi⟩ := liftME_ok ho
  subst eo
  have hne : ex.map Prod.fst ≠ [] := fun he => by
    have hi' := hi
    rw [he] at hi'
    unfold fl4DecodeUntypedInvocation decodeUntypedInvocationWith at hi'
    obtain ⟨-, hi'⟩ := bindE_unless hi'
    obtain ⟨-, hi'⟩ := bindE_when hi'
    obtain ⟨hn, -⟩ := bindE_when hi'
    exact hn rfl
  have hroot : ∀ o r' g, (the ((ex.map Prod.fst)[0]?)) = .cnodeCap o r' g → aag.objAbs o = aag.subject := fun o r' g e => by
    obtain ⟨x, hx, ex'⟩ := List.mem_map.1 (the_getElem_mem (ex.map Prod.fst) 0 (List.length_pos_iff.2 hne))
    have H := LU.extra x hx
    rw [ex', e] at H
    exact F.pas.cnodeCap_owned H.own H.cap
  unfold fl4PerformInvocation at hy
  exact arm_unit hy fun z hz => untyped_decode_perform C hpp hcd F.pas LU.cap.own LU.cap.cap
    (hut _ _ _ _ _ LU.cap.cap) hroot hcb hdom hgr hi hz

end arms

/-! ## `ArmRest` -/

/-- What the `RestCase` arms ask of the state `σ` the invocation starts in, beyond `ArmFacts`. -/
structure RestHooks (aag : PASX L) (σ : State Unit) (S : Set ObjRef) : Prop where
  mq : aag.mayEditReadyQueues
  bs : BoundShape S σ
  qb : NtfnQueueBlockedA S σ
  bnd : ∀ t tc n, σ.kheap t = some (.tcb tc) → tc.tcbBoundNotification = some n → n ∈ S
  tag : ArchFinHyp aag
  nowrap : ∀ sl dev p R mt sz md, capsOfState σ sl = some (.archObjectCap (.pageCap dev p R mt sz md)) →
    p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64
  hold : ∀ s : CslotPtr, aag.objAbs s.1 = aag.subject → ∀ c, capsOfState σ s = some c → HolderOkA σ s.1
  arch : ArchEnvA aag σ
  chunk : 3 ≤ resetChunkBits
  replyGrant : aag.subject ∈ aag.replyGrantLabels

theorem armRest_all [X86HwP] [VsMachP] (F : ArmFacts aag σ) {S : Set ObjRef}
    (H : RestHooks aag σ S) (blocking calling donate first : Bool) (cptr : CapRef) :
    ArmRest aag σ blocking calling donate first cptr := by
  intro label args slot cap ex buffer LU hr r s' h
  have T := tcbHooks H.mq H.tag
  rcases hr with ⟨p, b, R, e⟩ | ⟨t, e⟩ | ⟨sc, n, e⟩ | e | ⟨o, bits, g, e⟩ | ⟨d, p, n, f, e⟩ | ⟨c, e⟩
  · exact decPost_notification F LU h H.mq H.bs H.qb H.bnd e
  · exact decPost_thread F LU h H.mq T e (fun c hc a ea dev p R mt sz md ep => by
      have K := (LU.extra c hc).cap
      rw [ea, ep] at K
      exact H.nowrap _ _ _ _ _ _ _ K)
  · exact decPost_schedContext F LU h H.mq e
  · exact decPost_irqControl F LU h e
  · exact decPost_cnode F LU h H.mq T.archFin H.hold e
  · exact decPost_untyped F LU h H.arch.hut H.chunk H.arch.hdom H.replyGrant e
  · exact decPost_arch F LU h H.arch (fun _ => frameBatchArm H.mq H.tag F.pas F.kk) e

end

end Fl4Proofs.P4
