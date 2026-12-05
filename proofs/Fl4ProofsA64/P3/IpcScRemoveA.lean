/- P3 (AArch64): the spec lookup and the detached arm of reply removal. -/
import Fl4ProofsA64.P3.IpcScPopTopA
import Fl4ProofsA64.P3.IpcScRemoveSpliceA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
noncomputable section

theorem replyRemoveSomeA {σ : State Unit} {t r p : ObjRef}
    {xr : Reply} (hkr : σ.kheap r = some (.reply xr)) (hb : xr.replyTcb = some t)
    (hf : scWithReply r σ = some p)
    {x : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext x n))
    {xt : Tcb} (hkt : σ.kheap t = some (.tcb xt)) :
    replyRemove (Z := Unit) t r σ = replyPopSpecA p t r x.scReplies xt.tcbSchedContext σ := by
  unfold replyRemove replyPopSpecA
  rw [nd_bind_oneSc (getReply_eq hkr), nd_bind_oneSc (assert_trueSc hb σ), nd_gets_bindSc, hf]
  simp only [getTcbObjRef, nd_bind_assocSc, nd_bind_oneSc (scReplies_getA hk),
    nd_bind_oneSc (threadGet_eqSc Tcb.tcbSchedContext hkt)]

theorem replyRemoveNoneA {σ : State Unit} {t r : ObjRef}
    {xr : Reply} (hkr : σ.kheap r = some (.reply xr)) (hb : xr.replyTcb = some t)
    (hf : scWithReply r σ = none) :
    replyRemove (Z := Unit) t r σ = replyUnlinkTcb (Z := Unit) t r σ := by
  unfold replyRemove
  rw [nd_bind_oneSc (getReply_eq hkr), nd_bind_oneSc (assert_trueSc hb σ), nd_gets_bindSc, hf]

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

theorem replyPointerNonzeroA (PE : EPlaced Z.T E R Bf) {r : U64} (hr : r ∈ R) : r ≠ 0#u64 :=
  fun e => (PE.rep r hr).2.1 (by rw [e]; rfl)

theorem replyPointerEvenA (PE : EPlaced Z.T E R Bf) {r : U64} (hr : r ∈ R) : r.val % 2 = 0 := by
  have h := (PE.rep r hr).1
  omega

private theorem replyMaskOfPlacedA (PE : EPlaced Z.T E R Bf) (r : U64)
    (hr : r ≠ 0#u64 → r ∈ R) : r &&& ~~~1#u64 = r := by
  apply mask1_of_even
  by_cases hz : r = 0#u64
  · subst r; decide
  · exact replyPointerEvenA PE (hr hz)

/-- Detach a reply which belongs to no scheduling-context stack. -/
theorem replyRemoveDetachedRefA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : IpcSchedRelA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {r t : U64} (hr : r ∈ R) (ht : t ∈ Z.T) (hd : ∀ sc ∈ Z.C, r ∉ stack sc)
    (hc : ScReplyCovA Z.C m σ (specPtr r))
    {xt : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, xt.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue) :
    ipc.reply_remove st ar s a r t ⦃ out => out.2 = a ∧ ∃ σ',
      replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ')}, False) ∧
      IpcSchedRelA st Z m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack ∧
      ReplyIsolatedA (L.mem out.1) Z.C stack r ⦄ := by
  obtain ⟨Q, RR, H⟩ := H
  obtain ⟨hh, hn, hp⟩ := HS.detached r hr hd
  have hnR : L.mem s (rNextA r) ≠ 0#u64 → L.mem s (rNextA r) ∈ R := fun h => (hn h).1
  have hpR : L.mem s (rPrevA r) ≠ 0#u64 → L.mem s (rPrevA r) ∈ R := fun h => (hp h).1
  have en := (eq_of_spec_fd (obj.Reply.next.spec (L := L) s r)).trans
    (congrArg ok (replyMaskOfPlacedA (Z := Z) PE _ hnR))
  have ep := (eq_of_spec_fd (obj.Reply.prev.spec (L := L) s r)).trans
    (congrArg ok (replyMaskOfPlacedA (Z := Z) PE _ hpR))
  rw [replyRemoveSpliceProgramA (ar := ar) s a r t _ _ en ep hh]
  refine WP.spec_bind (replySplicePrepareRefA H P PE HE hr hnR hpR) ?_
  rintro s1 ⟨H1, E1, mP, mN, mPn, mNp, mPr, mNr⟩
  obtain ⟨S1, i1⟩ := HS.detachedSplice (fun _ hd => replyPointerNonzeroA (Z := Z) PE hd) hr hd mP mN mPn mNp mPr mNr
  refine WP.spec_bind (unlinkReplyRelA H1 P PE E1 S1 ht hr i1 hkt hkr hb hst hq) ?_
  rintro s2 ⟨σ2, hu, H2, E2, S2, i2⟩
  rw [WP.spec_ok, replyRemoveNoneA hkr hb (HS.scWithReply_none hd hc)]
  exact ⟨rfl, σ2, hu, ⟨Q, RR, H2⟩, E2, S2, i2⟩

end Store
end
end Fl4ProofsA64.P3.Endp
