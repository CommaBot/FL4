/-
P4 (DESIGN.md §9), S3b-A, AArch64: **`ArmRest`, per arm**: `DecPost` for the notification cap, (TCB, SchedContext caps and the VCPU
InjectIRQ label in the following sections), joining the decoder's inversion to the performed arm (`AcShellArmsS3b`'s pattern).

Premises (named): the S1 scoped facts at the invocation's start `Inv0 σ` and `NotRecvBound` (carried by the entry top as
`FinFacts`; to be retired by S1's author). New module; no S3b-top file is edited.
-/
import Fl4ProofsA64.P4.AcDispatchS3b
import Fl4ProofsA64.P4.AcPerformTcbS3b
import Fl4ProofsA64.P4.AcPerformTcbArmsS3b
import Fl4ProofsA64.P4.AcDecodeTcbSchedS3b
import Fl4ProofsA64.P4.AcIrqBridge
import Fl4ProofsA64.P4.AcCurKeepS3b
import Fl4ProofsA64.P4.AcS3bTops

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

section notif
variable {blocking calling donate first : Bool} {label : Data} {args : List Data} {capIndex : CapRef}
  {slot : CslotPtr} {cap : Cap} {ex : List (Cap × CslotPtr)} {buffer : Option ObjRef}
  {r : Except SyscallError Fl4Invocation} {s' : State Unit}
variable (F : ArmFacts aag σ) (LU : LookedUp aag σ slot cap ex)
  (hl : fl4LabelOf label ≠ archL .armVCPUInjectIRQ)
  (h : (r, s') ∈ ((fl4DecodeInvocation calling first label args capIndex slot cap ex buffer :
    SEMonad Unit Fl4Invocation) σ).1)
include F LU hl h

/-- **A signal through a held notification cap**: `hQ` is the entry's `sigSet_queueBlocked`, `hI0`/`hrb` S1's scoped facts. -/
theorem decPost_notification (hm : aag.mayEditReadyQueues) (hI0 : Inv0 σ) (hrb : ∀ n, NotRecvBound n σ)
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
      ⟨F.pas, ntfnQB_insert F.ipc.k LU.cap.holder LU.cap.cap hQ, hI0, hrb,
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

end

end Fl4ProofsA64.P4
