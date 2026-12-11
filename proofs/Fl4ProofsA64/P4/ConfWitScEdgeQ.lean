/-
P4 (DESIGN.md §9), confidentiality **C9-SC W5, `ConfWitScEdgeQ`**: a concrete witness of `tcbReleaseEnqueue_rr` with a NON-EMPTY release queue.

`zSq o` is `yS false o` (`ConfWitInvSc`) with the release queue `[1]`; thread `2` is enqueued by `tcbReleaseEnqueue`. Both ready times are `0`, so the
ordered insertion puts `2` behind `1`: the queue `[1, 2]` (length `2`, sorted). The runs differ only in the hidden notification `3`.
Not covered: a ready time that moves the head, `consumedTime > 0` through `commitTime`. No [J]/[P]/[W], no hook.
-/
import Fl4ProofsA64.P4.ConfWitScPostpone
import Fl4ProofsA64.P4.ConfRelQueue

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical
noncomputable section

def zB : State DetExt := { yB false with releaseQueue := [1] }
def zSq (o : Notification) : State DetExt := updK zB 3 (.notification o)
/-- After the insertion. -/
def zQ (o : Notification) : State DetExt := { zSq o with releaseQueue := [1, 2] }

theorem zSq_k (o : Notification) : (zSq o).kheap = (yS false o).kheap := rfl

theorem rtGen {σ : State DetExt} {t sc : ObjRef} {x : Tcb} {c : SchedContext} {n : Nat} (k : σ.kheap t = some (.tcb x))
    (hs : x.tcbSchedContext = some sc) (kc : σ.kheap sc = some (.schedContext c n)) (hne : c.scRefills ≠ []) :
    readTcbReadyTime (Z := DetExt) t σ = some (refillHd c).rTime := by
  have tr : threadRead (Z := DetExt) Tcb.tcbSchedContext t σ = some (some sc) := by
    unfold threadRead Lookup.oliftM
    simp [Bind.bind, ReaderT.bind, Option.bind, getTcb_eq.mpr k, Lookup.oreturn, hs] <;> rfl
  have rr : readReadyTime (Z := DetExt) sc σ = some (refillHd c).rTime := by
    unfold readReadyTime
    simp [Bind.bind, ReaderT.bind, Option.bind, readRefillHead_eq kc, hne, Lookup.oreturn] <;> rfl
  unfold readTcbReadyTime
  simp only [Bind.bind, ReaderT.bind]
  rw [tr]
  simp [Option.bind, Lookup.oassert, Lookup.oreturn, the] <;> exact rr

/-- Both threads are ready at time `0` on any state with the heap of `yS`. -/
theorem z_rt {σ : State DetExt} {o : Notification} (h : σ.kheap = (yS false o).kheap) :
    readTcbReadyTime (Z := DetExt) 1 σ = some 0 ∧ readTcbReadyTime (Z := DetExt) 2 σ = some 0 :=
  ⟨rtGen (t := 1) (sc := 7) (by rw [h]; exact yS_k1 false o) rfl (by rw [h]; exact yS_k7 false o) (by simp [scT]),
   rtGen (t := 2) (sc := 9) (by rw [h]; exact yS_k2 false o) rfl (by rw [h]; exact yS_k9 false o) (by simp [y9, scT])⟩

theorem z_enq (o : Notification) : tcbReleaseEnqueue (Z := DetExt) 2 (zSq o) = ({((), zQ o)}, False) := by
  obtain ⟨r1, r2⟩ := z_rt (σ := zSq o) (o := o) rfl
  have g1 : NonDet.getsThe (readTcbReadyTime (Z := DetExt) 1) (zSq o) = ({(0, zSq o)}, False) := by
    unfold NonDet.getsThe; rw [r1]; rfl
  have app : readyTimesAppend (Z := DetExt) 2 [1] (zSq o) = ({([1, 2], zSq o)}, False) := by
    unfold readyTimesAppend orderedInsert
    rw [nd_bind_one (show NonDet.getsThe (readTcbReadyTime (Z := DetExt) 2) (zSq o) = ({(0, zSq o)}, False) by
      unfold NonDet.getsThe; rw [r2]; rfl)]
    refine (nd_bind_one (show NonDet.mapM (fun t' => NonDet.getsThe (readTcbReadyTime (Z := DetExt) t')) [1] (zSq o) = ({([0], zSq o)}, False) by
      unfold NonDet.mapM
      refine (nd_bind_one' g1 _).trans ?_
      refine (nd_bind_one' (show NonDet.mapM (fun t' => NonDet.getsThe (readTcbReadyTime (Z := DetExt) t')) ([] : List ObjRef) (zSq o) = ({([], zSq o)}, False) from rfl) _).trans ?_
      rfl) _).trans ?_
    rw [nd_pure_bind', nd_pure_bind']
    have key : ∀ l : List ObjRef, l = [1, 2] → (pure l : SMonad DetExt (List ObjRef)) (zSq o) = ({([1, 2], zSq o)}, False) := by
      intro l hl; rw [hl]; rfl
    exact key _ (by first | decide | simp | rfl)
  unfold tcbReleaseEnqueue
  rw [nd_gets_bind]
  refine (nd_bind_one app _).trans ?_
  refine (nd_bind_one (show setReleaseQueue (Z := DetExt) [1, 2] (zSq o) = ({((), { zSq o with releaseQueue := [1, 2] })}, False) from rfl) _).trans ?_
  unfold NonDet.when
  rw [if_neg (show ¬ ((zSq o).releaseQueue = [] ∨ the ([1, 2] : List ObjRef).head? ≠ the (zSq o).releaseQueue.head?) from fun h =>
    h.elim (fun e => absurd e (by simp [zSq, zB, updK])) (fun e => e rfl))]
  rfl

theorem zSq_refined (o : Notification) (ho : o.ntfnSc = none) : PasRefined wAagS (zSq o) :=
  PasRefined.of_same (y_refined false o ho) rfl rfl rfl rfl

theorem zSq_pair (o o' : Notification) (hne : o ≠ o') :
    ReadsEquiv wAagS (zSq o) (zSq o') ∧ AffectsEquiv wAagS ExL.lo (zSq o) (zSq o') ∧ zSq o ≠ zSq o' :=
  ⟨(ReadsEquiv.refl wAagS zB).write_unobs (NonArch.notification o) (NonArch.notification o') not_read3,
    (AffectsEquiv.refl wAagS ExL.lo zB).write_unobs (NonArch.notification o) (NonArch.notification o')
      (fun h => not_read3 (by have := gD_reads (d := wAagS.objAbs 3) h.2; simp [wAagS] at this)),
    fun h => hne (by
      have := congrArg (fun σ : State DetExt => σ.kheap 3) h
      simp [zSq, zB, updK_kheap] at this; exact this)⟩

theorem zSq_pre (o : Notification) : RelSorted (zSq o) ∧ SchedRead wAagS ExL.lo (zSq o) := by
  refine ⟨List.pairwise_singleton _ _, fun y sc h => ?_⟩
  unfold threadRead Lookup.oliftM at h
  have h' : (getTcb y (zSq o)).bind (fun a => some a.tcbSchedContext) = some (some sc) := h
  obtain ⟨x, hx, ex⟩ := Option.bind_eq_some_iff.1 h'
  have hk : (yS false o).kheap y = some (.tcb x) := getTcb_kheapZ hx
  have lo2 : (2 : ObjRef) = 1 ∨ (2 : ObjRef) = 2 ∨ (2 : ObjRef) = 7 ∨ (2 : ObjRef) = 9 := Or.inr (Or.inl rfl)
  have lo9 : (9 : ObjRef) = 1 ∨ (9 : ObjRef) = 2 ∨ (9 : ObjRef) = 7 ∨ (9 : ObjRef) = 9 := Or.inr (Or.inr (Or.inr rfl))
  have pair : (y = 1 ∨ y = 2 ∨ y = 7 ∨ y = 9) ∧ (sc = 1 ∨ sc = 2 ∨ sc = 7 ∨ sc = 9) := by
    rcases y_tcb hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl : (7 : ObjRef) = sc := Option.some.inj (Option.some.inj ex)
      exact ⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    · obtain rfl : (9 : ObjRef) = sc := Option.some.inj (Option.some.inj ex)
      exact ⟨lo2, lo9⟩
  refine ⟨fun _ => y_read pair.2, fun ha => ?_⟩
  unfold PAS.canAffect at ha ⊢
  rwa [show wAagS.objAbs sc = wAagS.objAbs y by rw [y_lo pair.2, y_lo pair.1]]

theorem zQ_sorted (o : Notification) : RelSorted (zQ o) := by
  obtain ⟨r1, r2⟩ := z_rt (σ := zQ o) (o := o) rfl
  unfold RelSorted
  show List.Pairwise _ [1, 2]
  refine List.Pairwise.cons (fun b hb => ?_) (List.pairwise_singleton _ _)
  obtain rfl := List.mem_singleton.1 hb
  rw [r1, r2]; simp [the]

/-- **`tcbReleaseEnqueue_rr` into a non-empty release queue, witnessed.** -/
theorem tcbReleaseEnqueue_witnessQ (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PolicyWfNI wAagS ∧ PasRefined wAagS (zSq o) ∧ PasRefined wAagS (zSq o') ∧ zSq o ≠ zSq o' ∧
    PasRefined wAagS (zQ o) ∧ PasRefined wAagS (zQ o') ∧ (zSq o).releaseQueue.length = 1 ∧
    ∃ x y : Unit × State DetExt,
      x ∈ ((tcbReleaseEnqueue 2 : SMonad DetExt Unit) (zSq o)).1 ∧ y ∈ ((tcbReleaseEnqueue 2 : SMonad DetExt Unit) (zSq o')).1 ∧
      2 ≤ x.2.releaseQueue.length ∧ RelSorted x.2 ∧ ReadsEquiv wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  have P := zSq_pair o o' hne
  have hx : ((), zQ o) ∈ ((tcbReleaseEnqueue 2 : SMonad DetExt Unit) (zSq o)).1 := by rw [z_enq]; exact Set.mem_singleton _
  have hy : ((), zQ o') ∈ ((tcbReleaseEnqueue 2 : SMonad DetExt Unit) (zSq o')).1 := by rw [z_enq]; exact Set.mem_singleton _
  have r := tcbReleaseEnqueue_rr (Z := DetExt) wAagS ExL.lo 2 (zSq o) (zSq o') P.1 P.2.1 (zSq_pre o) (zSq_pre o') _ hx _ hy
  refine ⟨wAagS_wfNI, zSq_refined o ho, zSq_refined o' ho', P.2.2, PasRefined.of_same (zSq_refined o ho) rfl rfl rfl rfl,
    PasRefined.of_same (zSq_refined o' ho') rfl rfl rfl rfl, rfl, _, _, hx, hy, by simp [zQ], zQ_sorted o, r.2.1, r.2.2, fun h => hne ?_⟩
  have := congrArg (fun σ : State DetExt => σ.kheap 3) h
  simp [zQ, zSq, zB, updK_kheap] at this; exact this

end
end Fl4ProofsA64.P4
