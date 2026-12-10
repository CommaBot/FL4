/-
P4 (DESIGN.md §9), confidentiality **C3r witnesses: `cancelIpc` of a thread blocked receiving with a Reply object, and of a thread blocked on a reply.**

One parameterised family `cS b n0` on E1's `WitSt` (objects `0` the hidden notification, `2` an endpoint, `3` a Reply object, `5` the blocked thread, `7` a scheduling context):
`b = false`: thread `5` is blocked receiving on the endpoint `2` with the Reply object `3` (queued, linked back); `b = true`: thread `5` is blocked on the reply `3`, which
is the head of the reply stack of the scheduling context `7` (`replySc = 7`, `scReplies = [3]`). The two runs differ in the notification `0`. Both states `PasRefined`,
the precondition `CancelPre` holds in both, `cancelIpc 5` has one outcome in each (`cancelStR` / `cancelStS`), both outcomes `PasRefined`, `ReadsEquiv` (**by
`cancelIpc_reads_respects` itself**), and different. No premises.
-/
import Fl4ProofsA64.P4.ConfCancelIpc
import Fl4ProofsA64.P4.ConfWitFault

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

theorem wtFault {x : Tcb} (w : WitTcb x) : WitTcb { x with tcbFault := none } :=
  ⟨w.c1, w.c2, w.c3, w.c4, w.c5, w.c6, w.c7, w.sc, w.vcpu, w.run, w.dom, w.st, w.rr, w.bn, w.buf⟩

theorem wtInactive {x : Tcb} (w : WitTcb x) : WitTcb { x with tcbState := .inactive } :=
  ⟨w.c1, w.c2, w.c3, w.c4, w.c5, w.c6, w.c7, w.sc, w.vcpu, w.run, w.dom, (fun o a h => by simp [tcbStToAuth] at h),
    (fun ep r pl h => nomatch h), w.bn, w.buf⟩

theorem WitSt.stsAct' {σ : State Unit} (S : WitSt σ) (t : ObjRef) : WitSt (stsAct σ t) :=
  S.of_eq (stsAct_kheap σ t) (by unfold stsAct; split_ifs <;> rfl) (by unfold stsAct; split_ifs <;> rfl) (by unfold stsAct; split_ifs <;> rfl)

/-- The post-state of `cancelIpc` of a receiver with a Reply object stays a witness state. -/
theorem WitSt.of_cancelStR {σ : State Unit} (S : WitSt σ) {t e r : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (he0 : e ≠ 0)
    (hr0 : r ≠ 0) (z : Endpoint) {xr : Reply} (hxr : ∀ s, xr.replySc = some s → s ≠ 0) :
    WitSt (cancelStR σ t e r { x with tcbFault := none } { { x with tcbFault := none } with tcbState := .inactive } (.endpoint z)
      (.reply { xr with replyTcb := none })) := by
  obtain ⟨ht0, w⟩ := S.tcb t x hk
  have wT1 := wtFault w
  have wT2 := wtInactive wT1
  have S1 := S.upd t (ko := .tcb _) (Or.inr (Or.inl ⟨_, rfl, ht0, wT1⟩))
  have S2 := S1.upd e (ko := .endpoint z) (Or.inr (Or.inr (Or.inl ⟨_, rfl, he0⟩)))
  have S3 := S2.upd r (ko := .reply { xr with replyTcb := none }) (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hr0, hxr, (fun t h => nomatch h)⟩))))
  have S4 := S3.upd t (ko := .tcb _) (Or.inr (Or.inl ⟨_, rfl, ht0, wT2⟩))
  have S5 := (S4.stsAct' t).upd t (ko := .tcb _) (Or.inr (Or.inl ⟨_, rfl, ht0, wT2⟩))
  exact S5.stsAct' t

/-- The post-state of `cancelIpc` of a thread blocked on a reply whose stack holds the context `p` stays a witness state. -/
theorem WitSt.of_cancelStS {σ : State Unit} (S : WitSt σ) {t r p : ObjRef} {x : Tcb} {xr : Reply} {y : SchedContext} {n : Nat}
    (hk : σ.kheap t = some (.tcb x)) (hy : σ.kheap p = some (.schedContext y n)) (hr0 : r ≠ 0) (hxr : ∀ s, xr.replySc = some s → s ≠ 0) (hxt : ∀ t', xr.replyTcb = some t' → t' ≠ 0) :
    WitSt (cancelStS σ t p r { x with tcbFault := none } { { x with tcbFault := none } with tcbState := .inactive }
      (.schedContext ((scRepliesUpdate (List.takeWhile fun d => decide (d ≠ r))) y) n) (.reply { xr with replySc := none })
      (.reply { { xr with replySc := none } with replyTcb := none })) := by
  obtain ⟨ht0, w⟩ := S.tcb t x hk
  have wT1 := wtFault w
  have wT2 := wtInactive wT1
  have hsc := S.shape p _ hy
  rcases hsc with ⟨y', e, -⟩ | ⟨x', e, -⟩ | ⟨q, e, -⟩ | ⟨y', e, -⟩ | ⟨n', cs, e, -⟩ | ⟨d, sz, e, -⟩ | ⟨c, n', e, hp0, h1, h2, h3⟩ <;> cases e
  have S1 := S.upd t (ko := .tcb _) (Or.inr (Or.inl ⟨_, rfl, ht0, wT1⟩))
  have S2 := S1.upd p (ko := .schedContext ((scRepliesUpdate (List.takeWhile fun d => decide (d ≠ r))) y) n)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl, hp0, h1, fun r' hr' => h2 r' ((List.takeWhile_sublist _).subset hr'), h3⟩))))))
  have S3 := S2.upd r (ko := .reply { xr with replySc := none }) (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hr0, (fun s h => by simp at h), hxt⟩))))
  have S4 := S3.upd r (ko := .reply { { xr with replySc := none } with replyTcb := none })
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hr0, (fun s h => by simp at h), (fun t h => by simp at h)⟩))))
  have S5 := S4.upd t (ko := .tcb _) (Or.inr (Or.inl ⟨_, rfl, ht0, wT2⟩))
  exact S5.stsAct' t

/-! ### The family -/

def plR : ReceiverPayload := ⟨false⟩
def scB : SchedContext := { (Classical.ofNonempty : SchedContext) with scTcb := none, scReplies := [3], scYieldFrom := none }

def tC (b : Bool) : Tcb := tcbF (if b then .blockedOnReply 3 else .blockedOnReceive 2 (some 3) plR) none

theorem tC_wit (b : Bool) : WitTcb (tC b) := by
  cases b
  · exact witTcb_of (stAuth_recv (by decide) (some 3) plR) (fun ep r pl h => by cases h; decide) (fun _ h => nomatch h)
  · exact witTcb_of (stAuth_none (Or.inr (Or.inr ⟨3, rfl⟩))) (fun _ _ _ h => nomatch h) (fun _ h => nomatch h)

def epC (b : Bool) : Endpoint := if b then .idleEP else .recvEP [5]
def repC (b : Bool) : Reply := ⟨some 5, if b then some 7 else none⟩

def cK (b : Bool) (n0 : Notification) : ObjRef → Option KernelObject := fun x =>
  if x = 0 then some (.notification n0)
  else if x = 2 then some (.endpoint (epC b))
  else if x = 3 then some (.reply (repC b))
  else if x = 5 then some (.tcb (tC b))
  else if x = 7 ∧ b = true then some (.schedContext scB 0) else none

def cS (b : Bool) (n0 : Notification) : State Unit :=
  { exS with kheap := cK b n0, cdt := (fun _ => none), interruptIrqNode := (fun _ => 100) }

theorem cS_kheap (b : Bool) (n0 : Notification) (x : ObjRef) : (cS b n0).kheap x = cK b n0 x := rfl

theorem cS_witSt (b : Bool) {n0 : Notification} (h : n0.ntfnSc = none) : WitSt (cS b n0) where
  cdt := fun _ => rfl
  irq := fun _ => rfl
  asid := fun _ => rfl
  shape := fun p ko hk => by
    rw [cS_kheap] at hk
    unfold cK at hk
    split_ifs at hk with h0 h2 h3 h5 h7
    · cases hk; exact Or.inl ⟨_, rfl, h⟩
    · cases hk; exact Or.inr (Or.inr (Or.inl ⟨_, rfl, by rw [h2]; decide⟩))
    · cases hk
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, by rw [h3]; decide, by cases b <;> simp [repC], by cases b <;> simp [repC]⟩)))
    · cases hk; exact Or.inr (Or.inl ⟨_, rfl, by rw [h5]; decide, tC_wit b⟩)
    · cases hk
      obtain ⟨h7a, h7b⟩ := h7
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl, by rw [h7a]; decide, ?_, ?_, ?_⟩)))))
      · intro t ht; simp [scB] at ht
      · intro r hr; simp [scB] at hr; subst hr; decide
      · simp [scB]

theorem cS_n0 (b : Bool) (o o' : Notification) : cS b o' = updK (cS b o) 0 (.notification o') := by
  have hk : cK b o' = Function.update (cK b o) 0 (some (.notification o')) := by
    funext x
    simp only [cK, Function.update_apply]
    split_ifs <;> simp_all
  have e : cS b o' = { cS b o with kheap := cK b o' } := rfl
  rw [e, hk]
  rfl

/-! ### The facts of the states -/

theorem cS_k0 (b : Bool) (n0 : Notification) : (cS b n0).kheap 0 = some (.notification n0) := by rw [cS_kheap]; simp [cK]
theorem cS_k2 (b : Bool) (n0 : Notification) :
    (cS b n0).kheap 2 = some (.endpoint (epC b)) := by rw [cS_kheap]; simp [cK]
theorem cS_k3 (b : Bool) (n0 : Notification) :
    (cS b n0).kheap 3 = some (.reply (repC b)) := by rw [cS_kheap]; simp [cK]
theorem cS_k5 (b : Bool) (n0 : Notification) : (cS b n0).kheap 5 = some (.tcb (tC b)) := by rw [cS_kheap]; simp [cK]
theorem cS_k7 (n0 : Notification) : (cS true n0).kheap 7 = some (.schedContext scB 0) := by rw [cS_kheap]; simp [cK]

theorem cS_refined (b : Bool) {n0 : Notification} (h : n0.ntfnSc = none) : PasRefined (wAag gF ExL.lo) (cS b n0) :=
  wit_refined (cS_witSt b h)

theorem scWithReply_uniq {σ : State Unit} {r p : ObjRef} {y : SchedContext} {n : Nat} (hy : σ.kheap p = some (.schedContext y n))
    (hm : r ∈ y.scReplies) (hu : ∀ q y' n', σ.kheap q = some (.schedContext y' n') → r ∈ y'.scReplies → q = p) :
    scWithReply (Z := Unit) r σ = some p := by
  unfold scWithReply partialInv
  have hP : decide (∃ sc n, σ.kheap p = some (.schedContext sc n) ∧ r ∈ sc.scReplies) = true := by
    simp only [decide_eq_true_eq]; exact ⟨y, n, hy, hm⟩
  have hex : ∃! q, decide (∃ sc n, σ.kheap q = some (.schedContext sc n) ∧ r ∈ sc.scReplies) = true :=
    ⟨p, hP, fun q hq => by
      simp only [decide_eq_true_eq] at hq
      obtain ⟨sc, n', hk, hm'⟩ := hq
      exact hu q sc n' hk hm'⟩
  rw [if_pos hex]
  congr 1
  unfold The
  rw [dif_pos hex]
  exact ((Classical.choose_spec hex).2 p hP).symm

/-! ### A receiver with a Reply object -/

theorem cancelPre_rcv (n0 : Notification) (h : n0.ntfnSc = none) : CancelPre (wAag gF ExL.lo) 5 (cS false n0) :=
  Or.inr (Or.inr (Or.inl ⟨2, 3, cS_refined false h, tC false, .recvEP [5], ⟨some 5, none⟩, plR, cS_k5 false n0, rfl,
    cS_k2 false n0, by simp [Endpoint.epQueue], cS_k3 false n0, rfl⟩))

theorem cancel_rcv_out (n0 : Notification) :
    cancelIpc 5 (cS false n0) = ({((), cancelStR (cS false n0) 5 2 3 { tC false with tcbFault := none }
      { { tC false with tcbFault := none } with tcbState := .inactive } (.endpoint (epDeq (.recvEP [5]) 5))
      (.reply { (⟨some 5, none⟩ : Reply) with replyTcb := none }))}, False) :=
  cancelIpc_rcv_eq (cS_k5 false n0) rfl (cS_k2 false n0) (by simp [Endpoint.epQueue]) (cS_k3 false n0) rfl

/-- **The receive-with-reply `cancelIpc` witness.** -/
theorem cancel_rcv_witness :
    PasRefined (wAag gF ExL.lo) (cS false bNi) ∧ PasRefined (wAag gF ExL.lo) (cS false bNa) ∧
    CancelPre (wAag gF ExL.lo) 5 (cS false bNi) ∧ CancelPre (wAag gF ExL.lo) 5 (cS false bNa) ∧
    ReadsEquiv (wAag gF ExL.lo) (cS false bNi) (cS false bNa) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (cS false bNi) (cS false bNa) ∧
    cS false bNi ≠ cS false bNa ∧
    ∃ z z', cancelIpc 5 (cS false bNi) = ({((), z)}, False) ∧ cancelIpc 5 (cS false bNa) = ({((), z')}, False) ∧
      PasRefined (wAag gF ExL.lo) z ∧ PasRefined (wAag gF ExL.lo) z' ∧ ReadsEquiv (wAag gF ExL.lo) z z' ∧
      AffectsEquiv (wAag gF ExL.lo) ExL.lo z z' ∧ z ≠ z' := by
  have hI : bNi ≠ bNa := fun h => by have := congrArg Notification.ntfnObj h; simp [bNi, bNa] at this
  obtain ⟨hR, hA, hne⟩ := pair_gen (cS false) (cS_n0 false) (cS_k0 false) bNi bNa hI
  have hsub : (wAag gF ExL.lo).canRead 5 := canRead_of_owned (lo_owned (by decide))
  have hrr := cancelIpc_reads_respects (wAag gF ExL.lo) ExL.lo 5 hsub (cS false bNi) (cS false bNa) hR hA
    (cancelPre_rcv bNi rfl) (cancelPre_rcv bNa rfl) ((), _) (by rw [cancel_rcv_out]; exact Set.mem_singleton _)
    ((), _) (by rw [cancel_rcv_out]; exact Set.mem_singleton _)
  refine ⟨cS_refined false rfl, cS_refined false rfl, cancelPre_rcv _ rfl, cancelPre_rcv _ rfl, hR, hA, hne, _, _, cancel_rcv_out bNi,
    cancel_rcv_out bNa, wit_refined (WitSt.of_cancelStR (cS_witSt false rfl) (cS_k5 false bNi) (by decide) (by decide) _ (fun s h => nomatch h)),
    wit_refined (WitSt.of_cancelStR (cS_witSt false rfl) (cS_k5 false bNa) (by decide) (by decide) _ (fun s h => nomatch h)), hrr.2.1, hrr.2.2, ?_⟩
  intro h
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  simp [cancelStR, updK_kheap, stsAct_kheap, Function.update_of_ne, cS_kheap, cK] at this
  exact hI (by simpa using this)

/-! ### A thread blocked on a reply whose stack holds a scheduling context -/

theorem cancelPre_reply (n0 : Notification) (h : n0.ntfnSc = none) : CancelPre (wAag gF ExL.lo) 5 (cS true n0) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨3, cS_refined true h, tC true, ⟨some 5, some 7⟩, cS_k5 true n0, rfl, cS_k3 true n0, rfl,
    Or.inr ⟨7, scB, 0, scWithReply_uniq (cS_k7 n0) (by simp [scB]) ?_, cS_k7 n0, by simp [scB, the]⟩⟩)))
  intro q y' n' hk hm
  rw [cS_kheap] at hk
  unfold cK at hk
  split_ifs at hk with h0 h2 h3 h5 h7
  all_goals first | (cases hk; done) | exact h7.1

theorem cancel_reply_out (n0 : Notification) (h : n0.ntfnSc = none) :
    cancelIpc 5 (cS true n0) = ({((), cancelStS (cS true n0) 5 7 3 { tC true with tcbFault := none }
      { { tC true with tcbFault := none } with tcbState := .inactive }
      (.schedContext ((scRepliesUpdate (List.takeWhile fun d => decide (d ≠ 3))) scB) 0) (.reply { (⟨some 5, some 7⟩ : Reply) with replySc := none })
      (.reply { { (⟨some 5, some 7⟩ : Reply) with replySc := none } with replyTcb := none }))}, False) :=
  cancelIpc_reply_some_eq (cS_k5 true n0) rfl (cS_k3 true n0) rfl
    (scWithReply_uniq (cS_k7 n0) (by simp [scB]) (fun q y' n' hk hm => by
      rw [cS_kheap] at hk
      unfold cK at hk
      split_ifs at hk with h0 h2 h3 h5 h7
      all_goals first | (cases hk; done) | exact h7.1)) (cS_k7 n0) (by simp [scB, the])

/-- **The reply-stack `cancelIpc` witness.** -/
theorem cancel_reply_witness :
    PasRefined (wAag gF ExL.lo) (cS true bNi) ∧ PasRefined (wAag gF ExL.lo) (cS true bNa) ∧
    CancelPre (wAag gF ExL.lo) 5 (cS true bNi) ∧ CancelPre (wAag gF ExL.lo) 5 (cS true bNa) ∧
    ReadsEquiv (wAag gF ExL.lo) (cS true bNi) (cS true bNa) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (cS true bNi) (cS true bNa) ∧
    cS true bNi ≠ cS true bNa ∧
    ∃ z z', cancelIpc 5 (cS true bNi) = ({((), z)}, False) ∧ cancelIpc 5 (cS true bNa) = ({((), z')}, False) ∧
      PasRefined (wAag gF ExL.lo) z ∧ PasRefined (wAag gF ExL.lo) z' ∧ ReadsEquiv (wAag gF ExL.lo) z z' ∧
      AffectsEquiv (wAag gF ExL.lo) ExL.lo z z' ∧ z ≠ z' := by
  have hI : bNi ≠ bNa := fun h => by have := congrArg Notification.ntfnObj h; simp [bNi, bNa] at this
  obtain ⟨hR, hA, hne⟩ := pair_gen (cS true) (cS_n0 true) (cS_k0 true) bNi bNa hI
  have hsub : (wAag gF ExL.lo).canRead 5 := canRead_of_owned (lo_owned (by decide))
  have hrr := cancelIpc_reads_respects (wAag gF ExL.lo) ExL.lo 5 hsub (cS true bNi) (cS true bNa) hR hA
    (cancelPre_reply bNi rfl) (cancelPre_reply bNa rfl) ((), _) (by rw [cancel_reply_out _ rfl]; exact Set.mem_singleton _)
    ((), _) (by rw [cancel_reply_out _ rfl]; exact Set.mem_singleton _)
  refine ⟨cS_refined true rfl, cS_refined true rfl, cancelPre_reply _ rfl, cancelPre_reply _ rfl, hR, hA, hne, _, _,
    cancel_reply_out bNi rfl, cancel_reply_out bNa rfl,
    wit_refined (WitSt.of_cancelStS (cS_witSt true rfl) (cS_k5 true bNi) (cS_k7 bNi) (by decide) (fun s h => by cases h; decide)
      (fun t h => by cases h; decide)),
    wit_refined (WitSt.of_cancelStS (cS_witSt true rfl) (cS_k5 true bNa) (cS_k7 bNa) (by decide) (fun s h => by cases h; decide)
      (fun t h => by cases h; decide)), hrr.2.1, hrr.2.2, ?_⟩
  intro h
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  simp [cancelStS, updK_kheap, stsAct_kheap, Function.update_of_ne, cS_kheap, cK] at this
  exact hI (by simpa using this)

end

end Fl4ProofsA64.P4
