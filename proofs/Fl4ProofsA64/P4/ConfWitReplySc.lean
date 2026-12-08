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
      some (.schedContext { { c with scReplies := r :: c.scReplies } with scTcb := some d } n) := by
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

/-! ### The two-label invariant `Good` through the Reply steps -/

theorem TI_xfer {Q : Auth → Prop} {t : ObjRef} {x : Tcb} (h : TI Q t x) (xs : Tcb) (badge : Badge) : TI Q t (xferTcb xs x badge) :=
  ⟨by rw [(xferTcb_keep xs x badge).1]; exact h.1, fun e5 => by rw [xferTcb_bound]; exact h.2.1 e5,
    by rw [xferTcb_ctable]; exact h.2.2⟩

theorem xferTcb_nrr {x xs : Tcb} {badge : Badge} {s : ThreadState} (h : x.tcbState ≠ s) : (xferTcb xs x badge).tcbState ≠ s := by
  rw [(xferTcb_keep xs x badge).1]; exact h

theorem Good.upd_nt {Q : Auth → Prop} {σ : State Unit} (G : Good Q σ) {p : ObjRef} {ko : KernelObject}
    (hk : ∃ ko0, σ.kheap p = some ko0 ∧ (∀ q, ko0 ≠ .endpoint q) ∧ (∀ x, ko0 ≠ .tcb x))
    (hn : ∀ x, ko ≠ .tcb x) (hc : ∀ n cs, ko ≠ .cnode n cs) : Good Q (updK σ p ko) := by
  obtain ⟨ko0, hk0, h2, h5⟩ := hk
  exact G.upd (p := p) (ko := ko) (fun x hx => absurd hx (hn x)) (fun x hx => absurd hx (hn x))
    (fun e => by
      obtain ⟨q, hq⟩ := G.q2
      rw [e] at hk0
      rw [hk0] at hq
      exact (h2 q (Option.some.inj hq)).elim)
    (fun e => by
      obtain ⟨x, hx⟩ := G.t5
      rw [e] at hk0
      rw [hk0] at hx
      exact (h5 x (Option.some.inj hx)).elim) hc

theorem Good.upd_sc {Q : Auth → Prop} {σ : State Unit} (G : Good Q σ) {p : ObjRef} {c0 c : SchedContext} {n0 n : Nat}
    (hk : σ.kheap p = some (.schedContext c0 n0)) : Good Q (updK σ p (.schedContext c n)) :=
  G.upd_nt ⟨_, hk, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩ (fun _ h => nomatch h) (fun _ _ h => nomatch h)

theorem Good.upd_rep {Q : Auth → Prop} {σ : State Unit} (G : Good Q σ) {p : ObjRef} {y0 y : Reply}
    (hk : σ.kheap p = some (.reply y0)) : Good Q (updK σ p (.reply y)) :=
  G.upd_nt ⟨_, hk, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩ (fun _ h => nomatch h) (fun _ _ h => nomatch h)

theorem Good.of_unlinkScHead {Q : Auth → Prop} {σ : State Unit} (G : Good Q σ) {sc r : ObjRef} {c : SchedContext} {n : Nat}
    {tl : List ObjRef} {y : Reply} (hsc : σ.kheap sc = some (.schedContext c n)) (hy : σ.kheap r = some (.reply y))
    (hnx : ∀ r' rs, tl = r' :: rs → r' ≠ r ∧ ∃ y', σ.kheap r' = some (.reply y')) : Good Q (unlinkScHead σ sc r c n tl) := by
  have rsc : r ≠ sc := fun e => by rw [e, hsc] at hy; cases hy
  have G1 := G.upd_sc (p := sc) (c := scRepliesUpdate List.tail c) (n := n) hsc
  unfold unlinkScHead
  cases tl with
  | nil =>
    dsimp only
    exact G1.upd_rep (p := r) (by rw [updK_kheap, Function.update_of_ne rsc]; exact hy)
  | cons r' rs =>
    obtain ⟨hr'r, y', hy'⟩ := hnx r' rs rfl
    have r'sc : r' ≠ sc := fun e => by rw [e, hsc] at hy'; cases hy'
    dsimp only
    have G2 := G1.upd_rep (p := r') (y := { replyAt (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r' with replySc := some sc })
      (by rw [updK_kheap, Function.update_of_ne r'sc]; exact hy')
    exact G2.upd_rep (p := r)
      (by rw [updK_kheap, Function.update_of_ne hr'r.symm, updK_kheap, Function.update_of_ne rsc]; exact hy)

theorem Good.of_donStep {Q : Auth → Prop} {σ : State Unit} (G : Good Q σ) {sc d f : ObjRef} {c : SchedContext} {n : Nat} {xf xd : Tcb}
    (hf : σ.kheap f = some (.tcb xf)) (hd : σ.kheap d = some (.tcb xd)) (hsc : σ.kheap sc = some (.schedContext c n)) :
    Good Q (donStep σ sc d f c n xf xd) := by
  have fsc : sc ≠ f := fun e => by rw [e, hf] at hsc; cases hsc
  have dsc : sc ≠ d := fun e => by rw [e, hd] at hsc; cases hsc
  have G1 : Good Q (donMid σ f xf) :=
    (G.upd (p := f) (ko := .tcb { xf with tcbSchedContext := none }) (fun y hy ep r pl => by cases hy; exact G.nrr f xf ep r pl hf)
      (fun y hy => by cases hy; exact G.tcb f xf hf)
      (fun e => by obtain ⟨q, hq⟩ := G.q2; rw [e] at hf; rw [hf] at hq; cases hq) (fun _ => ⟨_, rfl⟩) (fun _ _ => nofun)).congr
      (by rw [donMid_kheap, updK_kheap])
  have G2 := G1.upd_sc (p := sc) (c := { c with scTcb := some d }) (n := n)
    (by rw [donMid_kheap, Function.update_of_ne fsc]; exact hsc)
  exact G2.upd (p := d) (ko := .tcb { xd with tcbSchedContext := some sc }) (fun y hy ep r pl => by cases hy; exact G.nrr d xd ep r pl hd)
    (fun y hy => by cases hy; exact G.tcb d xd hd)
    (fun e => by obtain ⟨q, hq⟩ := G.q2; rw [e] at hd; rw [hd] at hq; cases hq) (fun _ => ⟨_, rfl⟩) (fun _ _ => nofun)

theorem Good.of_unlinkStep {Q : Auth → Prop} {σ : State Unit} (G : Good Q σ) {d r : ObjRef} {y : Reply} {x : Tcb}
    (hy : σ.kheap r = some (.reply y)) (hx : σ.kheap d = some (.tcb x)) : Good Q (unlinkStep σ d r) := by
  have rd : r ≠ d := fun e => by rw [e, hx] at hy; cases hy
  rw [unlinkStep_facts hy hx]
  have G1 := G.upd_rep (p := r) (y := { y with replyTcb := none }) hy
  exact G1.of_blockStep (by rw [updK_kheap, Function.update_of_ne rd.symm]; exact hx) (fun _ _ _ h => nomatch h)
    ((G.tcb d x hx).state (fun o a m => by simp [tcbStToAuth] at m))

theorem replyScStep_good {Q : Auth → Prop} {σ : State Unit} (G : Good Q σ) {p r d sc : ObjRef} {g : Bool}
    (h : ReplyScHead p r d sc g σ) {c : SchedContext} {n : Nat} {tl : List ObjRef} (hsc : σ.kheap sc = some (.schedContext c n))
    (hl : c.scReplies = r :: tl) : Good Q (replyScStep σ p r d sc c n tl) := by
  obtain ⟨y, x, xp, hy, hx, hp, pd, hback, k1sc, k1p, k1d, k2r, hp3, d3⟩ := replyScHead_k h hsc hl
  obtain ⟨c0, n0, tl0, hsc0, hl0, hcp, hspor, hnx⟩ := h.ctx
  obtain ⟨hcc, hnn⟩ : c = c0 ∧ n = n0 := by rw [hsc] at hsc0; simpa using hsc0
  subst hcc
  subst hnn
  have htt : tl = tl0 := (List.cons.inj (hl.symm.trans hl0)).2
  subst htt
  have G1 := G.of_unlinkScHead hsc hy hnx
  have G2 := G1.of_donStep (sc := sc) (d := d) (f := p) (c := scRepliesUpdate List.tail c) (n := n) k1p k1d k1sc
  have ep : tcbAt σ p = xp := by simp only [tcbAt, hp]
  have ed : tcbAt σ d = x := by simp only [tcbAt, hx]
  have G3 := G2.of_unlinkStep k2r (donStep_kd _ _ _ _ _ _ _ _)
  have eM : replyScMid σ p r d sc c n tl =
      unlinkStep (donStep (unlinkScHead σ sc r c n tl) sc d p (scRepliesUpdate List.tail c) n xp x) d r := by
    unfold replyScMid; rw [ep, ed]
  rw [← eM] at G3
  have exo : xferObj p d 0 (replyScMid σ p r d sc c n tl) =
      .tcb (xferTcb { xp with tcbSchedContext := none } { { x with tcbSchedContext := some sc } with tcbState := .inactive } 0) := by
    unfold xferObj tcbOf; rw [hp3, d3]; rfl
  have t := G3.tcb d _ d3
  have G4 := G3.upd (p := d) (ko := xferObj p d 0 (replyScMid σ p r d sc c n tl))
    (fun y' hy' ep' r' pl' => by
      rw [exo] at hy'; cases hy'
      exact xferTcb_nrr (G3.nrr d _ ep' r' pl' d3))
    (fun y' hy' => by
      rw [exo] at hy'; cases hy'
      exact TI_xfer t _ 0)
    (fun e => by
      obtain ⟨q, hq⟩ := G3.q2
      have hd2 : (replyScMid σ p r d sc c n tl).kheap d = (replyScMid σ p r d sc c n tl).kheap 2 :=
        congrArg (fun z => (replyScMid σ p r d sc c n tl).kheap z) e
      rw [d3, hq] at hd2
      cases hd2) (fun _ => ⟨_, by rw [exo]⟩) (fun _ _ => by rw [exo]; exact nofun)
  unfold replyScStep
  exact G4.of_runSw (x := xferTcb { xp with tcbSchedContext := none } { { x with tcbSchedContext := some sc } with tcbState := .inactive } 0)
    (by rw [updK_kheap, Function.update_self, exo])

/-! ### W1: the state and the outcome -/

/-- The context `7` of the replier `1`, with the Reply object `3` as its only stack entry. -/
def scR : SchedContext := { scW 1 with scReplies := [3] }

/-- The replier `1` holds the context `7` (stack `[3]`); the caller `5` is blocked on the Reply object `3`, which holds `7`. -/
def rsS (o : Notification) : State Unit :=
  curUpd (schedUpd (updK (updK (updK (jS (fRply o)) 3 (.reply { replyTcb := some 5, replySc := some 7 })) 7 (.schedContext scR 0)) 1
    (.tcb { tcbF .running none with tcbSchedContext := some 7 })) .resumeCurThread) 1

theorem rsS_witSt (o : Notification) (ho : o = nIdle ∨ o = nAct) : WitSt (rsS o) := by
  have S := jS_witSt (fRply_ok o (ntfn_ok ho))
  have S1 := S.upd 3 (ko := .reply { replyTcb := some 5, replySc := some 7 })
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, by decide, (fun s h => by cases h; decide), (fun t h => by cases h; decide)⟩))))
  have S2 := S1.upd 7 (ko := .schedContext scR 0)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨scR, 0, rfl, by decide, (fun t h => by cases h; decide),
      (fun r hr => by simp only [scR, List.mem_singleton] at hr; subst hr; decide), rfl⟩))))))
  have S3 := S2.upd 1 (ko := .tcb { tcbF .running none with tcbSchedContext := some 7 })
    (Or.inr (Or.inl ⟨_, rfl, by decide, witTcb_sc (wt_run (fun _ h => nomatch h) : WitTcb (tcbF .running none)) (by decide)⟩))
  exact S3.of_eq rfl rfl rfl rfl

section
variable (o : Notification)

theorem rsS_kh : (rsS o).kheap = Function.update (Function.update (Function.update (jK (fRply o)) 3
    (some (.reply { replyTcb := some 5, replySc := some 7 }))) 7 (some (.schedContext scR 0))) 1
    (some (.tcb { tcbF .running none with tcbSchedContext := some 7 })) := rfl

theorem rsS_k1 : (rsS o).kheap 1 = some (.tcb { tcbF .running none with tcbSchedContext := some 7 }) := by
  rw [rsS_kh, Function.update_self]

theorem rsS_k3 : (rsS o).kheap 3 = some (.reply { replyTcb := some 5, replySc := some 7 }) := by
  rw [rsS_kh, Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self]

theorem rsS_k7 : (rsS o).kheap 7 = some (.schedContext scR 0) := by
  rw [rsS_kh, Function.update_of_ne (by decide), Function.update_self]

theorem rsS_k5 : (rsS o).kheap 5 = some (.tcb (tcbF (.blockedOnReply 3) none)) := by
  rw [rsS_kh, Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  exact k5_of (fRply o)

theorem rsS_k0 : (rsS o).kheap 0 = some (.notification o) := by
  rw [rsS_kh, Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  simp [jK, fRply, fBase]

theorem rsS_pin (q : ObjRef) : (∃ y n, (rsS o).kheap q = some (.schedContext y n) ∧ 3 ∈ y.scReplies) ↔ q = 7 := by
  constructor
  · rintro ⟨y, n, hk, hm⟩
    by_contra hq
    by_cases h1 : q = 1
    · subst h1; rw [rsS_k1] at hk; cases hk
    by_cases h3 : q = 3
    · subst h3; rw [rsS_k3] at hk; cases hk
    have e : (rsS o).kheap q = jK (fRply o) q := by
      rw [rsS_kh, Function.update_of_ne h1, Function.update_of_ne hq, Function.update_of_ne h3]
    rw [e] at hk
    unfold jK at hk
    split_ifs at hk <;> cases hk
  · rintro rfl
    exact ⟨scR, 0, rsS_k7 o, by simp [scR]⟩

theorem rsS_head : ReplyScHead 1 3 5 7 false (rsS o) where
  reply := ⟨_, rsS_k3 o, rfl, rfl⟩
  caller := ⟨_, rsS_k5 o, rfl, rfl, rfl⟩
  replier := ⟨_, rsS_k1 o⟩
  ctx := ⟨scR, 0, [], rsS_k7 o, rfl, rfl, rfl, fun _ _ h => nomatch h⟩
  pin := rsS_pin o
  refillOk := fun c n hk => by
    rw [rsS_k7] at hk
    simp only [Option.some.injEq, KernelObject.schedContext.injEq] at hk
    obtain ⟨rfl, -⟩ := hk
    exact refill_scW 1 _
  xfer := ⟨by decide, fun xs xr hs hr => by
    rw [rsS_k1] at hs; rw [rsS_k5] at hr
    cases hs; cases hr
    exact ⟨rfl, by simp [ipcBufOfA, tcbF, defaultTcb], Or.inl rfl⟩⟩
  quiet := fun _ h => by cases h
  dcur := by show (5 : ObjRef) ≠ 1; decide

end

theorem rsS_equiv {L : Type} {aag : PASA L} {l : L} {Q : Auth → Prop} (A : WitAag aag l Q) :
    ReadsEquiv aag (rsS nIdle) (rsS nAct) ∧ AffectsEquiv aag l (rsS nIdle) (rsS nAct) := by
  have P := jS_pair_gen aag l A.lsub A.hidden (fRply nIdle) pair_ne
  have w1 := write2_equiv P.1 P.2.1 3 (NonArch.reply { replyTcb := some 5, replySc := some 7 })
    (NonArch.reply { replyTcb := some 5, replySc := some 7 }) fun _ => rfl
  have w2 := write2_equiv w1.1 w1.2 7 (NonArch.schedContext scR 0) (NonArch.schedContext scR 0) fun _ => rfl
  have w3 := write2_equiv w2.1 w2.2 1 (NonArch.tcb { tcbF .running none with tcbSchedContext := some 7 })
    (NonArch.tcb { tcbF .running none with tcbSchedContext := some 7 }) fun _ => rfl
  exact ⟨(w3.1.schedUpd_same _).curUpd_same _, (w3.2.schedUpd_any _ _).curUpd_same _⟩

theorem rsS_good {Q : Auth → Prop} (o : Notification) (ho : o = nIdle ∨ o = nAct) : Good Q (rsS o) := by
  have G := jS_good (Q := Q) (f := fRply o) (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (tiF_run 1) tiF_reply
  have G1 := G.upd (p := 3) (ko := .reply { replyTcb := some 5, replySc := some 7 }) (fun x hx => nomatch hx) (fun x hx => nomatch hx)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun _ _ => nofun)
  have G2 := G1.upd (p := 7) (ko := .schedContext scR 0) (fun x hx => nomatch hx) (fun x hx => nomatch hx)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun _ _ => nofun)
  have G3 := G2.upd (p := 1) (ko := .tcb { tcbF .running none with tcbSchedContext := some 7 })
    (fun y hy ep r pl => by cases hy; exact fun h => nomatch h) (fun y hy => by cases hy; exact tiF_run 1)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun _ _ => nofun)
  exact G3.congr rfl

/-- **The Reply that returns the scheduling context, in full**, under a policy `aag` that fits the family (`WitAag`). -/
def ReplyScOutcomeG {L : Type} (aag : PASA L) : Prop :=
  (∀ o, (o = nIdle ∨ o = nAct) → PasRefined aag (rsS o) ∧ ReplyScHead 1 3 5 7 false (rsS o)) ∧
  ReadsEquiv aag (rsS nIdle) (rsS nAct) ∧ rsS nIdle ≠ rsS nAct ∧
  ∃ s' t' : State Unit,
    ((), s') ∈ (doReplyTransfer (Z := Unit) 1 3 false (rsS nIdle)).1 ∧ ((), t') ∈ (doReplyTransfer (Z := Unit) 1 3 false (rsS nAct)).1 ∧
    ReadsEquiv aag s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
    PasRefined aag s' ∧ PasRefined aag t'

theorem replySc_k0 (o : Notification) : (replyScStep (rsS o) 1 3 5 7 scR 0 []).kheap 0 = some (.notification o) := by
  unfold replyScStep runSwStep replyScMid
  rw [swStep_kheap, updK_kheap, Function.update_of_ne (by decide), updK_kheap, Function.update_of_ne (by decide),
    unl_other (by decide) (by decide)]
  unfold donStep
  rw [updK_kheap, Function.update_of_ne (by decide), updK_kheap, Function.update_of_ne (by decide), donMid_kheap,
    Function.update_of_ne (by decide), ush_other (tl := []) (by decide) (by decide) (fun _ _ h => nomatch h)]
  exact rsS_k0 o

theorem replySc_core_gen {L : Type} {aag : PASA L} {l : L} {Q : Auth → Prop} (A : WitAag aag l Q) : ReplyScOutcomeG aag := by
  have D := rsS_equiv A
  have Rw : ∀ o, (o = nIdle ∨ o = nAct) → PasRefined aag (rsS o) := fun o ho => A.refined _ (rsS_witSt o ho) (rsS_good o ho)
  have hsc : aag.canRead 7 := (Rw nIdle (Or.inl rfl)).canRead_sc (rsS_k1 nIdle) rfl A.rd1
  have ms : ∀ o, ((), replyScOf (rsS o) 1 3 5 7) ∈ (doReplyTransfer (Z := Unit) 1 3 false (rsS o)).1 := fun o => by
    rw [replyScOf_eq (rsS_k7 o) rfl, doReplyTransfer_sc_out (rsS_head o) (rsS_k7 o) rfl]; rfl
  have post : ∀ o, (o = nIdle ∨ o = nAct) → PasRefined aag (replyScOf (rsS o) 1 3 5 7) := fun o ho => by
    rw [replyScOf_eq (rsS_k7 o) rfl]
    exact A.refined _ (replyScStep_witSt (rsS_witSt o ho) (rsS_head o) (rsS_k7 o) rfl)
      (replyScStep_good (rsS_good o ho) (rsS_head o) (rsS_k7 o) rfl)
  have k0 : ∀ o, (replyScOf (rsS o) 1 3 5 7).kheap 0 = some (.notification o) := fun o => by
    rw [replyScOf_eq (rsS_k7 o) rfl]; exact replySc_k0 o
  refine ⟨fun o ho => ⟨Rw o ho, rsS_head o⟩, D.1, ?_, _, _, ms nIdle, ms nAct,
    (replySc_reads_respects aag l 1 3 5 7 false A.rd1 A.rd5 hsc
      _ _ D.1 D.2 (rsS_head nIdle) (rsS_head nAct) _ (ms nIdle) _ (ms nAct)).2.1,
    k0 nIdle, k0 nAct, post nIdle (Or.inl rfl), post nAct (Or.inr rfl)⟩
  intro h
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  rw [rsS_k0, rsS_k0] at this
  simp only [Option.some.injEq, KernelObject.notification.injEq] at this
  exact pair_ne this

/-- One-label policy. -/
theorem replySc_outcome : ReplyScOutcomeG (wAag gF ExL.lo) := replySc_core_gen A1

/-- **Cross-label**: under `aag3` the `lo` replier gives the context back to the `mid` caller. -/
theorem replySc_outcome3 : ReplyScOutcomeG aag3 := replySc_core_gen A3

end

end Fl4ProofsA64.P4
