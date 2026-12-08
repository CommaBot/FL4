/-
P4 (DESIGN.md §9), X2 W4, x86: **`ArmRest` for the notification cap**: `DecPost` for a signal through a held notification cap, joining the
decoder's inversion (`fl4DecodeInvocation`: `invokeNotification` when `AllowSend`) to `perform_notification`.
The signal set is `S`; a held notification cap's object is added to it (`ntfnQB_insert`, `ntfnBS_insert`: the held object's queue and bound
thread links come from `FinK`). Premises (the entry's, W8): `NtfnQueueBlockedA S σ` [J-bridge: S2f's `sigInv_of_bridgeQ`], `BoundShape S σ`,
every bound notification is in `S`.
-/
import Fl4Proofs.P4.AcDispatchS3b
import Fl4Proofs.P4.AcPerformS3b
import Fl4Proofs.P4.AcPerformTcbS3b
import Fl4Proofs.P4.AcSignal3

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ : State Unit}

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
variable (hS : PerfShort) (F : ArmFacts aag σ) (LU : LookedUp aag σ slot cap ex)
  (h : (r, s') ∈ ((fl4DecodeInvocation first label args capIndex slot cap ex buffer :
    SEMonad Unit Fl4Invocation) σ).1)
include hS F LU h

/-- **A signal through a held notification cap** (module docstring). -/
theorem decPost_notification (hm : aag.mayEditReadyQueues) {S : Set ObjRef} (hbs : BoundShape S σ)
    (hQ : NtfnQueueBlockedA S σ) (hbnd : ∀ t tc n, σ.kheap t = some (.tcb tc) → tc.tcbBoundNotification = some n → n ∈ S)
    {p : ObjRef} {b : Badge} {R : CapRights} (hc : cap = .notificationCap p b R) :
    DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro hS F h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  split at ho
  · rename_i hs
    have e := returnOkE_mem ho
    have eo := Except.ok.inj (Prod.mk.inj e).1
    subst eo
    have hsig : SigInv aag (insert p S) σ :=
      ⟨F.pas, ntfnQB_insert F.ipc.k LU.cap.holder LU.cap.cap hQ, ntfnBS_insert F.ipc.k LU.cap.holder LU.cap.cap hbs,
        fun t tc n hk hb => Set.mem_insert_of_mem _ (hbnd t tc n hk hb)⟩
    exact perform_notification hm (LU.cap.carry C) hs (Set.mem_insert _ _) (hsig.carry hpp C) hy
  · exact absurd ho throw_no

end notif

end

end Fl4Proofs.P4
