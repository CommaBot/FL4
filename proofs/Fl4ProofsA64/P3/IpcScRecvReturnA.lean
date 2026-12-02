/-
P3 (AArch64): a blocking receive on an inactive bound notification can return
the receiver's SC before the endpoint dispatch. SndRunA supplies absence from
the release queue. The receive entry theorem accepts this body at either of
the reply-cap prefix outcomes.
-/
import Fl4ProofsA64.P3.IpcScGlueA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
noncomputable section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

private theorem rcvReturningProgramA (s : S) (a : A) (t e n rv : U64)
    (hz : n ≠ 0#u64) (hb : L.mem s (tBoundA t) = n)
    (hs : stOf (L.mem s) n ≠ obj.NTFN_ACTIVE) :
    rcvBodyA st ar s a t e true rv =
      (notification.maybe_return_sched_context st s n t >>= fun s' => rcvDispA st ar s' a t e true rv) := by
  unfold rcvBodyA
  have hbRead := eq_of_spec_fd (obj.Tcb.bound_ntfn.spec (L := L) s t)
  have hsRead := eq_of_spec_fd (obj.Ntfn.state.spec (L := L) s n)
  rw [hbRead, bind_ok, hb, if_pos (show (n != 0#u64) = true by simpa using hz),
    hsRead, bind_ok, epState_eq, if_neg hs]
  simp only [show (n != 0#u64) = true by simpa using hz, ↓reduceIte, Std.bind_tc_eq,
    Std.bind_assoc, bind_ok]
  rfl

private theorem specBodyReturningA {σ σ' : State Unit} {t e n : ObjRef} {xt : Tcb}
    {x : Endpoint} {xn : Notification} (hkt : σ.kheap t = some (.tcb xt))
    (hke : σ.kheap e = some (.endpoint x)) (hkn : σ.kheap n = some (.notification xn))
    (hb : xt.tcbBoundNotification = some n) (hs : isActive xn = false)
    (hret : maybeReturnSc (Z := Unit) n t σ = ({((), σ')}, False)) (reply : Option ObjRef) :
    specRecvBodyA t e true reply σ = specDispA t e true reply x σ' := by
  unfold specRecvBodyA
  rw [nd_bind_one (getEndpoint_eq hke), nd_bind_one (getTcbObjRef_eq _ hkt)]
  simp only [hb]
  rw [nd_bind_one (getNotification_eq hkn), if_neg (by simp [hs]),
    nd_when_true_bindA (by simp [hb]), the_someA, nd_bind_one hret]
  cases x <;> rfl

/-- The inactive bound-notification body with the real SC-return operation.
The continuation receives the framed dispatch state and the exact spec step. -/
theorem rcv_body_return_scA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {N E R : Set U64} {Bf : Set (U64 × Word)} {s : S} {σ : State Unit} (a : A)
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf)
    (PI : IPlacedA N Z.T E R Bf) (hc : m.curCore < fl4A64Platform.numNodes)
    (HN : NtfnStateRel N Z.T (L.mem s) σ) (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    {t e n rv : U64} (ht : t ∈ Z.T) (hn : n ∈ N)
    {xt : Tcb} {x : Endpoint} {xn : Notification}
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hke : σ.kheap (specPtr e) = some (.endpoint x))
    (hkn : σ.kheap (specPtr n) = some (.notification xn)) (hb : xt.tcbBoundNotification = some (specPtr n))
    (hs : isActive xn = false) (hrun : SndRunA σ (specPtr t) xt)
    (hdisp : ∀ s' σ' Q, maybeReturnSc (Z := Unit) (specPtr n) (specPtr t) σ = ({((), σ')}, False) →
      SchedSRA st { Z with Q := Q } m κ s' σ' →
      NtfnStateRel N Z.T (L.mem s') σ' → EpStateRel Z.T E R Bf (L.mem s') σ' →
      MFrA (st := st) Z m s s' σ σ' →
      rcvDispA st ar s' a t e true rv ⦃ RcvPostA st Z.T E R Bf (IpcSchedRelA st Z m κ)
        (specDispA (specPtr t) (specPtr e) true (optRef rv) x) σ' ⦄) :
    rcvBodyA st ar s a t e true rv ⦃ RcvPostA st Z.T E R Bf (IpcSchedRelA st Z m κ)
      (specRecvBodyA (specPtr t) (specPtr e) true (optRef rv)) σ ⦄ := by
  obtain ⟨hz, hbRead⟩ := bound_wordA (HE.at_tcb ht hkt) hb
  have hns := stOf_not_activeA (HN.at_ntfn hn hkn).obj (fun b e => by
    simp [isActive, e] at hs)
  rw [rcvReturningProgramA (ar := ar) s a t e n rv hz hbRead hns]
  refine WP.spec_bind (maybeReturnIpcA H P PI.e PI.n hc HN HE hn ht hrun.2.1.2) ?_
  rintro s' ⟨σ', Q, h, H', HN', HE', F⟩
  have eqBody := specBodyReturningA hkt hke hkn hb hs h (optRef rv)
  exact WP.spec_mono (hdisp s' σ' Q h H' HN' HE' F) fun out hp => by
    unfold RcvPostA at hp ⊢
    rw [eqBody]
    exact hp

end
end Fl4ProofsA64.P3.Endp
