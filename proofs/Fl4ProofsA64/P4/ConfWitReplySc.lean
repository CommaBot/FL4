/-
P4 (DESIGN.md §9), confidentiality **C3d witness W1: the Reply that returns the scheduling context** (one-label policy). The pre-state
is the state after the donating Call of `ConfWitDon` (`callDonStep`): the callee `5` holds the context `7` (stack `[3]`), the caller `1`
is blocked on the Reply object `3` and has no context; the scheduler action is reset (`NoSwitch`) and the callee `5` is current. The Reply
`5 → 1` gives the context back (`replySc_reads_respects`): the head `ReplyScHead` holds, the pre-state is `PasRefined`, both runs have an
outcome, the outcomes are `ReadsEquiv` and `PasRefined`. No premises.
-/
import Fl4ProofsA64.P4.ConfReplySc
import Fl4ProofsA64.P4.ConfWitReply

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

theorem refill_scW (p : ObjRef) (t : Time) :
    refillReady t (refillHd (scW p)) = true ∧ refillSufficient 0 (refillHd (scW p)) = true := by
  simp [scW, refillHd, the, refillReady', refillSufficient, refillCapacity, BitVec.le_def]

theorem runSwStep_kheap_ne {σ : State Unit} {d y : ObjRef} {x : Tcb} (h : y ≠ d) : (runSwStep σ d x).kheap y = σ.kheap y := by
  unfold runSwStep; rw [swStep_kheap, updK_kheap, Function.update_of_ne h]

theorem runSwStep_kheap_d {σ : State Unit} {d : ObjRef} {x : Tcb} :
    (runSwStep σ d x).kheap d = some (.tcb { x with tcbState := .running }) := by
  unfold runSwStep; rw [swStep_kheap, updK_kheap, Function.update_self]

theorem replyDonStep_k {σ : State Unit} {p d r sc : ObjRef} {c : SchedContext} {n : Nat} {xp xd : Tcb} {y : Reply}
    (hp : σ.kheap p = some (.tcb xp)) (hd : σ.kheap d = some (.tcb xd)) (hy : σ.kheap r = some (.reply y))
    (hsc : σ.kheap sc = some (.schedContext c n)) (pd : p ≠ d) :
    (replyDonStep σ p d r sc c n xp xd y).kheap r = some (.reply { { y with replyTcb := some p } with replySc := some sc }) ∧
    (replyDonStep σ p d r sc c n xp xd y).kheap p =
      some (.tcb { { xp with tcbState := .blockedOnReply r } with tcbSchedContext := none }) ∧
    (replyDonStep σ p d r sc c n xp xd y).kheap d = some (.tcb { xd with tcbSchedContext := some sc }) ∧
    (replyDonStep σ p d r sc c n xp xd y).kheap sc =
      some (.schedContext { { c with scReplies := [r] } with scTcb := some d } n) := by
  have pr : p ≠ r := fun e => by rw [e, hy] at hp; cases hp
  have dr : d ≠ r := fun e => by rw [e, hy] at hd; cases hd
  have ps : p ≠ sc := fun e => by rw [e, hsc] at hp; cases hp
  have ds : d ≠ sc := fun e => by rw [e, hsc] at hd; cases hd
  have rs : r ≠ sc := fun e => by rw [e, hsc] at hy; cases hy
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold replyDonStep donStep
  · rw [updK_kheap, Function.update_of_ne dr.symm, updK_kheap, Function.update_of_ne rs, donMid_kheap, Function.update_of_ne pr.symm]
    unfold bindStep; rw [updK_kheap, Function.update_self]
  · rw [updK_kheap, Function.update_of_ne pd, updK_kheap, Function.update_of_ne ps, donMid_kheap, Function.update_self]
  · rw [updK_kheap, Function.update_self]
  · rw [updK_kheap, Function.update_of_ne ds.symm, updK_kheap, Function.update_self]

/-! ### The post-state is a witness state -/

theorem unlinkScHead_witSt {σ : State Unit} (S : WitSt σ) {sc r : ObjRef} {c : SchedContext} {n : Nat} {tl : List ObjRef} {y : Reply}
    (hsc : σ.kheap sc = some (.schedContext c n)) (hl : c.scReplies = r :: tl) (hy : σ.kheap r = some (.reply y))
    (hnx : ∀ r' rs, tl = r' :: rs → r' ≠ r ∧ ∃ y', σ.kheap r' = some (.reply y')) : WitSt (unlinkScHead σ sc r c n tl) := by
  obtain ⟨hsc0, ht, hrs, hyf⟩ := S.scObj hsc
  obtain ⟨hr0, -, hyt⟩ := S.rep r y hy
  have rsc : r ≠ sc := fun e => by rw [e, hsc] at hy; cases hy
  have S1 := S.upd sc (ko := .schedContext (scRepliesUpdate List.tail c) n)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, n, rfl, hsc0, ht, fun r' hr' => hrs r' (by
      have : r' ∈ tl := by simpa [scRepliesUpdate, hl] using hr'
      rw [hl]; exact List.mem_cons_of_mem _ this), hyf⟩))))))
  unfold unlinkScHead
  cases tl with
  | nil =>
    dsimp only
    have ey : replyAt (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r = y := by
      simp only [replyAt, updK_kheap, Function.update_of_ne rsc, hy]
    rw [ey]
    exact S1.upd r (ko := .reply { y with replySc := none })
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hr0, (fun s h => nomatch h), hyt⟩))))
  | cons r' rs =>
    obtain ⟨hr'r, y', hy'⟩ := hnx r' rs rfl
    obtain ⟨hr'0, -, hy't⟩ := S.rep r' y' hy'
    have r'sc : r' ≠ sc := fun e => by rw [e, hsc] at hy'; cases hy'
    have ey' : replyAt (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r' = y' := by
      simp only [replyAt, updK_kheap, Function.update_of_ne r'sc, hy']
    dsimp only
    have S2 := S1.upd r' (ko := .reply { replyAt (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r' with replySc := some sc })
      (by rw [ey']; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hr'0, (fun s h => by cases h; exact hsc0), hy't⟩))))
    have ey : replyAt (updK (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r'
        (.reply { replyAt (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r' with replySc := some sc })) r = y := by
      simp only [replyAt, updK_kheap, Function.update_of_ne rsc, Function.update_of_ne hr'r.symm, hy]
    rw [ey]
    exact S2.upd r (ko := .reply { y with replySc := none })
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hr0, (fun s h => nomatch h), hyt⟩))))

theorem replyScStep_witSt {σ : State Unit} (S : WitSt σ) {p r d sc : ObjRef} {g : Bool} (h : ReplyScHead p r d sc g σ)
    {c : SchedContext} {n : Nat} {tl : List ObjRef} (hsc : σ.kheap sc = some (.schedContext c n)) (hl : c.scReplies = r :: tl) :
    WitSt (replyScStep σ p r d sc c n tl) := by
  obtain ⟨y, x, xp, hy, hx, hp, pd, hback, k1sc, k1p, k1d, k2r, hp3, d3⟩ := replyScHead_k h hsc hl
  obtain ⟨c0, n0, tl0, hsc0, hl0, hcp, hspor, hnx⟩ := h.ctx
  obtain ⟨hcc, hnn⟩ : c = c0 ∧ n = n0 := by rw [hsc] at hsc0; simpa using hsc0
  subst hcc
  subst hnn
  have htt : tl = tl0 := (List.cons.inj (hl.symm.trans hl0)).2
  subst htt
  obtain ⟨hs0, hst, hrs, hyf⟩ := S.scObj hsc
  have S1 := unlinkScHead_witSt S hsc hl hy hnx
  have S2 := donStep_witSt S1 (sc := sc) (d := d) (f := p) (c := scRepliesUpdate List.tail c) (n := n) k1p k1d hs0
    (fun r' hr' => hrs r' (by
      have : r' ∈ tl := by simpa [scRepliesUpdate, hl] using hr'
      rw [hl]; exact List.mem_cons_of_mem _ this)) hyf
  have ep : tcbAt σ p = xp := by simp only [tcbAt, hp]
  have ed : tcbAt σ d = x := by simp only [tcbAt, hx]
  have rd : r ≠ d := by intro e; rw [e, hx] at hy; cases hy
  obtain ⟨S3, -, -, -⟩ := S2.of_unlink (donStep_kd _ _ _ _ _ _ _ _) k2r rd.symm
  have eM : replyScMid σ p r d sc c n tl =
      unlinkStep (donStep (unlinkScHead σ sc r c n tl) sc d p (scRepliesUpdate List.tail c) n xp x) d r := by
    unfold replyScMid; rw [ep, ed]
  rw [← eM] at S3
  obtain ⟨hd0, wd⟩ := S3.tcb d _ d3
  have exo : xferObj p d 0 (replyScMid σ p r d sc c n tl) =
      .tcb (xferTcb { xp with tcbSchedContext := none } { { x with tcbSchedContext := some sc } with tcbState := .inactive } 0) := by
    unfold xferObj tcbOf; rw [hp3, d3]; rfl
  have S4 := S3.upd d (ko := xferObj p d 0 (replyScMid σ p r d sc c n tl))
    (by rw [exo]; exact Or.inr (Or.inl ⟨_, rfl, hd0, witTcb_xfer wd _ 0⟩))
  have et : tcbAt (updK (replyScMid σ p r d sc c n tl) d (xferObj p d 0 (replyScMid σ p r d sc c n tl))) d =
      xferTcb { xp with tcbSchedContext := none } { { x with tcbSchedContext := some sc } with tcbState := .inactive } 0 := by
    rw [exo]; simp only [tcbAt, updK_kheap, Function.update_self]
  unfold replyScStep
  rw [et]
  exact S4.of_runSw' hd0 (witTcb_xfer wd _ 0)

end

end Fl4ProofsA64.P4
