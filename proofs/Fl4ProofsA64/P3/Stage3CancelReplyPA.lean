/-
P3 (aarch64, A64-P3 Stage 3, line e5c): **the spec facts of `cancel_ipc` of a `BlockedOnReply` thread with a switch
possibly pending** (case (B) of `take_reply`'s cancel).

* `cancelIpcReply_fia` / `_swn` / `_offq`: `FIA ∧ RqDomPrio` (with the `KI`/`BAs` frame), `SwN` and `OffQA` across
  `cancel_ipc` of a reply-blocked thread (twins of `cancelIpcRecv_fia` / `_swn` / `_offq`; `reply_remove_tcb`'s prefix
  only writes SCs and reply objects, then `reply_unlink_tcb`).
* `SPairA.cancelReply`: `SInvXA ∧ SIdleA` across it from a thread that is not the current one (`cancelIpc_invA` assumes no
  switch is pending): the `PStepA` twin of `replyRemoveTcb_invA`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SigSchedValidA
import Fl4ProofsA64.P3.Stage3SigSwA
import Fl4ProofsA64.P3.Stage3NBSignalWakeA
import Fl4ProofsA64.P3.Stage3CancelRecvPInvA
import Fl4ProofsA64.P3.ReplyRemoveInvA
import Fl4ProofsA64.P3.Stage3DelReplyRemoveA
import Fl4ProofsA64.P3.CancelIpcReplyProgA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Endp

noncomputable section

theorem stsAct_neA {σ : State Unit} {t : ObjRef} (h : t ≠ σ.curThread) : stsAct σ t = σ := by
  unfold stsAct
  rw [if_neg (fun h' => h h'.1)]

/-- The thread's TCB (if any) is blocked on a reply. -/
def ReplySt (c : ObjRef) (σ : State Unit) : Prop :=
  ∀ x, σ.kheap c = some (.tcb x) → ∃ r, x.tcbState = .blockedOnReply r

/-- `reply_remove_tcb` is its prefix (state reads, the SC's reply cut and the reply's SC link: TCB- and cell-preserving)
and then `reply_unlink_tcb`. -/
theorem replyRemoveTcb_ht {t r : ObjRef} {P : State Unit → Prop} {Q : Unit → State Unit → Prop}
    (hm : ∀ {α : Type} (m : SMonad Unit α), TPres m → CPres m → HT P m (fun _ => P))
    (hU : HT P (replyUnlinkTcb (Z := Unit) t r) Q) : HT P (replyRemoveTcb (Z := Unit) t r) Q := by
  unfold replyRemoveTcb
  refine HT.bind (Q := fun _ => P) (hm _ (by tpres) (by cpres)) fun _ => ?_
  refine HT.bind (Q := fun _ => P) (hm _ (by tpres) (by cpres)) fun _ => ?_
  refine HT.bind (Q := fun _ => P) (hm _ (by tpres) (by cpres)) fun o => ?_
  cases o with
  | none => exact hU
  | some p =>
    dsimp only
    refine HT.bind (Q := fun _ => P) (hm _ (by tpres) (by cpres)) fun _ => ?_
    refine HT.bind (Q := fun _ => P) (hm _ (by tpres) (by cpres)) fun _ => ?_
    refine HT.bind (Q := fun _ => P) (hm _ (by tpres) (by cpres)) fun _ => ?_
    refine HT.bind (Q := fun _ => P) (hm _ (by tpres) (by cpres)) fun _ => ?_
    exact HT.bind (Q := fun _ => P) (hm _ (by tpres) (by cpres)) fun _ => hU

/-- **`cancel_ipc` of a reply-blocked thread keeps `FIA`.** -/
theorem cancelIpcReply_fia (t : ObjRef) (σ0 : State Unit) :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ) ∧ ReplySt t σ) (cancelIpc (Z := Unit) t)
      (fun _ σ => FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ)) := by
  unfold cancelIpc
  have FK : TFrame (KI t σ0) := KI.frame t σ0
  have keep : ∀ σ σ', TKeepA σ σ' → (KI t σ0 σ ∧ BAs [t] σ) → (KI t σ0 σ' ∧ BAs [t] σ') :=
    fun σ σ' k h => ⟨FK.keep σ σ' k h.1, h.2.ofTKeep k⟩
  refine HT.bind (Q := fun st σ => (FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ)) ∧
      ∃ r, st = .blockedOnReply r) ?_ fun st => ?_
  · show HT _ (threadGet (Z := Unit) Tcb.tcbState t) _
    exact HT.threadGet _ t fun σ hσ x hx => ⟨⟨hσ.1, hσ.2.1, hσ.2.2.1⟩, hσ.2.2.2 x hx⟩
  refine HT.bind (Q := fun _ σ => (FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ)) ∧
      ∃ r, st = .blockedOnReply r) ?_ fun _ => ?_
  · intro σ hσ r hr
    obtain ⟨x, hx, hr2⟩ := threadSet_spec hr
    rw [hr2]
    exact ⟨⟨hσ.1.1.ofTcbUpd hx (x' := { x with tcbFault := none }) rfl (fun _ => rfl),
      hσ.1.2.1.ofTcbRepl hx rfl rfl,
      ⟨FK.repl σ t x { x with tcbFault := none } hx rfl hσ.1.2.2.1, hσ.1.2.2.2.tcbUpd hx rfl⟩⟩, hσ.2⟩
  cases st with
  | blockedOnReply r =>
    dsimp only
    refine HT.mono (P := fun σ => FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ))
      (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ)) ?_ (fun σ h => h.1) (fun _ _ h => h)
    exact replyRemoveTcb_ht (fun {α} m h1 h2 => HT.ofTC' h1 h2 _ keep) (replyUnlinkTcbD t r σ0)
  | _ => exact fun σ hσ _ _ => absurd hσ.2 (by rintro ⟨r, h⟩; cases h)

/-- **`cancel_ipc` of a reply-blocked thread keeps `SwN d`.** -/
theorem cancelIpcReply_swn (d : ObjRef) :
    HT (fun σ => SwN d σ ∧ ReplySt d σ) (cancelIpc (Z := Unit) d) (fun _ => SwN d) := by
  unfold cancelIpc
  refine HT.bind (Q := fun st σ => SwN d σ ∧ ∃ r, st = .blockedOnReply r) ?_ fun st => ?_
  · show HT _ (threadGet (Z := Unit) Tcb.tcbState d) _
    exact HT.threadGet _ d fun σ hσ x hx => ⟨hσ.1, hσ.2 x hx⟩
  refine HT.bind (Q := fun _ σ => SwN d σ ∧ ∃ r, st = .blockedOnReply r)
    (fun σ hσ r hr => ⟨threadSet_swn d _ σ hσ.1 r hr, hσ.2⟩) fun _ => ?_
  cases st with
  | blockedOnReply r =>
    dsimp only
    refine HT.mono (P := SwN d) (Q := fun _ => SwN d) ?_ (fun σ h => h.1) (fun _ _ h => h)
    exact replyRemoveTcb_ht (fun {α} m h1 _ => HT.swn h1 d) (replyUnlinkTcb_swn d r)
  | _ => exact fun σ hσ _ _ => absurd hσ.2 (by rintro ⟨r, h⟩; cases h)

/-- **`cancel_ipc` of a reply-blocked thread keeps `OffQA c`.** -/
theorem cancelIpcReply_offq (c d : ObjRef) :
    HT (fun σ => OffQA c σ ∧ ReplySt d σ) (cancelIpc (Z := Unit) d) (fun _ => OffQA c) := by
  unfold cancelIpc
  refine HT.bind (Q := fun st σ => OffQA c σ ∧ ∃ r, st = .blockedOnReply r) ?_ fun st => ?_
  · show HT _ (threadGet (Z := Unit) Tcb.tcbState d) _
    exact HT.threadGet _ d fun σ hσ x hx => ⟨hσ.1, hσ.2 x hx⟩
  refine HT.bind (Q := fun _ σ => OffQA c σ ∧ ∃ r, st = .blockedOnReply r)
    (fun σ hσ r hr => ⟨threadSet_offq c d _ σ hσ.1 r hr, hσ.2⟩) fun _ => ?_
  cases st with
  | blockedOnReply r =>
    dsimp only
    refine HT.mono (P := OffQA c) (Q := fun _ => OffQA c) ?_ (fun σ h => h.1) (fun _ _ h => h)
    exact replyRemoveTcb_ht (fun {α} m h1 _ => HT.offqT h1 c) (replyUnlinkTcb_offq c d r)
  | _ => exact fun σ hσ _ _ => absurd hσ.2 (by rintro ⟨r, h⟩; cases h)

/-! ## `SInvXA ∧ SIdleA` without `SActA` -/

/-- Replacing a reply object keeps the pair. -/
theorem SPairA.updReply {σ : State Unit} {m : McState} {n : Nat} (h : SPairA σ m n) {p : ObjRef} {y y' : Reply}
    (hk : σ.kheap p = some (.reply y)) : SPairA (updK σ p (.reply y')) m n := by
  refine h.refK ⟨rfl, fun q => ?_, fun g => g.updNs p _ fun _ _ e => by cases e⟩
  show RefObjA (σ.kheap q) (Function.update σ.kheap p (some (.reply y')) q)
  by_cases e : q = p
  · subst e; rw [Function.update_self, hk]; exact .reply _ _
  · rw [Function.update_of_ne e]; exact .same _

/-- Deactivating a blocked thread that is neither current nor idle keeps the pair. -/
theorem SPairA.setInactive {σ : State Unit} {m : McState} {n : Nat} (h : SPairA σ m n) {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (hb : runnable x.tcbState = false) (o : OffCurA σ m n t) :
    SPairA (updK σ t (.tcb { x with tcbState := .inactive })) m n := by
  have o' : OffCurA (hatA σ) m n t := ⟨o.idle, o.idle, o.idles⟩
  have H := h.hat.setBlk (x := x) hk hb o' (ts := .inactive) (Or.inr rfl) (fun e => by cases e)
  have e1 : stsAct (updK (hatA σ) t (.tcb { x with tcbState := .inactive })) t =
      hatA (updK σ t (.tcb { x with tcbState := .inactive })) := by
    unfold stsAct; exact if_neg (fun c => by cases c.2.1)
  rw [e1] at H
  obtain ⟨c, hc⟩ := h.sinv.curTcb
  refine SPairA.ofHat H ⟨c, ?_⟩ (fun hr d p => h.sinv.ctQ hr d p)
  show Function.update σ.kheap t _ σ.curThread = _
  rw [Function.update_of_ne o.cur.symm]
  exact hc

/-- The heap form of `set_simple_ko` of a reply object. -/
theorem setReply_heapA {σ : State Unit} {p : ObjRef} {y' : Reply} {r : Unit × State Unit}
    (hr : r ∈ (setSimpleKo (Z := Unit) KernelObject.reply p y' σ).1) :
    (∃ a, σ.kheap p = some (.reply a)) ∧ r.2 = updK σ p (.reply y') := by
  unfold setSimpleKo at hr
  obtain ⟨o, ho, hr⟩ := eqPres_mem (getObject_eqPres p) hr
  obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨_, hpi, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨ko, hko, e⟩ := setObject_memA hr
  have hgo : σ.kheap p = some o := by
    have ho' : (o, σ) ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := ho
    cases hk : σ.kheap p with
    | none => rw [hk] at ho'; exact absurd ho' (Set.notMem_empty _)
    | some o' =>
      rw [hk] at ho'
      have := congrArg Prod.fst (show (o, σ) = (o', σ) from ho')
      exact congrArg some this.symm
  have hn : ∃ a, o = .reply a := by
    have h1 := hpi.1
    unfold partialInv at h1
    split_ifs at h1 with hu
    · obtain ⟨a, ha, -⟩ := hu
      exact ⟨a, ha.symm⟩
    · exact absurd rfl h1
  obtain ⟨a, ea⟩ := hn
  exact ⟨⟨a, by rw [← ea]; exact hgo⟩, e⟩

/-- **`reply_unlink_tcb`** of a thread that is neither current nor idle keeps the pair, and every other object but
replies. -/
theorem replyUnlinkTcb_pairA {m : McState} {n : Nat} {t rp : ObjRef} {σ : State Unit} (h : SPairA σ m n)
    {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (hb : runnable x.tcbState = false) (o : OffCurA σ m n t)
    {r : Unit × State Unit} (hr : r ∈ (replyUnlinkTcb (Z := Unit) t rp σ).1) :
    SPairA r.2 m n ∧ (∀ q, q ≠ t → (∀ y, σ.kheap q ≠ some (.reply y)) → r.2.kheap q = σ.kheap q) ∧
      r.2 = { σ with kheap := r.2.kheap } ∧ ∃ z, r.2.kheap (rp) = some (.reply z) ∧ z.replyTcb = none := by
  unfold replyUnlinkTcb at hr
  obtain ⟨rep, -, hr⟩ := eqPres_mem (getReply_eqPres rp) hr
  obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
  have hg : PresR (@Eq (State Unit)) (getThreadState (Z := Unit) t) := by
    unfold getThreadState
    exact threadGet_eqPres _ t
  obtain ⟨ts, -, hr⟩ := eqPres_mem hg hr
  obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
  unfold setReplyObjRef updateSkObjRef at ha
  obtain ⟨xr, -, ha⟩ := eqPres_mem (getReply_eqPres rp) ha
  obtain ⟨⟨z, hz⟩, ea⟩ := setReply_heapA ha
  have hrt : t ≠ rp := fun e => by rw [e, hz] at hk; cases hk
  have hA : SPairA a.2 m n := by rw [ea]; exact h.updReply hz
  have hka : a.2.kheap t = some (.tcb x) := by
    rw [ea, updK_kheap, Function.update_of_ne hrt]; exact hk
  have oa : OffCurA a.2 m n t := by rw [ea]; exact ⟨o.cur, o.idle, o.idles⟩
  rw [setThreadState_eq .inactive hka] at hr
  have er : r = ((), stsAct (updK a.2 t (.tcb { x with tcbState := .inactive })) t) := hr
  rw [er, stsAct_neA (by exact oa.cur)]
  refine ⟨hA.setInactive hka hb oa, fun q hqt hqr => ?_, by rw [ea]; rfl, ⟨replyTcbUpdate (fun _ => none) xr, ?_, rfl⟩⟩
  · rw [updK_kheap, Function.update_of_ne hqt, ea, updK_kheap,
      Function.update_of_ne (fun e => hqr z (by rw [e]; exact hz))]
  · rw [updK_kheap, Function.update_of_ne hrt.symm, ea, updK_kheap, Function.update_self]

/-- **`reply_remove_tcb`** of a reply-blocked thread that is not the current one keeps the pair. -/
theorem replyRemoveTcb_pairA {σ : State Unit} {m : McState} {n : Nat} {t rp : ObjRef} {x : Tcb}
    (h : SPairA σ m n) (hk : σ.kheap t = some (.tcb x)) (hst : x.tcbState = .blockedOnReply rp)
    (hne : t ≠ σ.curThread) {r : Unit × State Unit} (hr : r ∈ (replyRemoveTcb (Z := Unit) t rp σ).1) :
    SPairA r.2 m n ∧ (∀ q, q ≠ t → (∀ y n, σ.kheap q ≠ some (.schedContext y n)) →
      (∀ y, σ.kheap q ≠ some (.reply y)) → r.2.kheap q = σ.kheap q) ∧ r.2 = { σ with kheap := r.2.kheap } ∧
      ∃ z, r.2.kheap rp = some (.reply z) ∧ z.replyTcb = none := by
  have oh := h.hat.offBlockedA hk (by rw [hst]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e; cases e))
  have off : OffCurA σ m n t := ⟨hne, oh.idle, oh.idles⟩
  have hb : runnable x.tcbState = false := by rw [hst]; rfl
  unfold replyRemoveTcb at hr
  obtain ⟨ts, -, hr⟩ := eqPres_mem (by unfold getThreadState; exact threadGet_eqPres _ t) hr
  obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨so, hso, hr⟩ := eqPres_mem (PresR.gets _) hr
  have eso : so = scWithReply rp σ := congrArg Prod.fst (show (so, σ) = (scWithReply rp σ, σ) from hso)
  cases so with
  | none =>
    obtain ⟨H, F, G, Z⟩ := replyUnlinkTcb_pairA h hk hb off hr
    exact ⟨H, fun q hqt _ hqr => F q hqt hqr, G, Z⟩
  | some p =>
    dsimp only at hr
    have hp : p ≠ idleScPtr := by
      intro ep
      have hw := eso.symm
      unfold scWithReply partialInv at hw
      split_ifs at hw with hun
      have hsp := (Classical.choose_spec hun).1
      have eThe := Option.some.inj hw
      unfold The at eThe
      rw [dif_pos hun] at eThe
      have hsat : ∃ sc k, σ.kheap p = some (.schedContext sc k) ∧ rp ∈ sc.scReplies := by
        rw [← eThe]
        simpa only [decide_eq_true_eq] using hsp
      obtain ⟨sc, k, hsc, hm⟩ := hsat
      rw [ep] at hsc
      rw [h.sidle.f4 sc k hsc] at hm
      cases hm
    have hg : PresR (@Eq (State Unit))
        (NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Unit) p)) := by
      unfold NonDet.liftM
      refine PresR.bind (getSchedContext_eqPres p) (fun _ => ?_)
      eqpres
    obtain ⟨l, -, hr⟩ := eqPres_mem hg hr
    have hg2 : PresR (@Eq (State Unit)) (getReplyObjRef (Z := Unit) Reply.replySc rp) := by
      unfold getReplyObjRef getSkObjRef getSimpleKo
      refine PresR.bind (PresR.bind (getObject_eqPres _) (fun _ => by eqpres)) (fun _ => ?_)
      eqpres
    obtain ⟨rs, -, hr⟩ := eqPres_mem hg2 hr
    obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
    obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
    obtain ⟨y, k, hy, ea⟩ := updateSchedContext_memA _ _ ha
    have A := h.updSc (y := scRepliesUpdate (List.takeWhile fun d => decide (d ≠ rp)) y) hy hp rfl rfl rfl (Or.inl rfl)
    have hA : SPairA a.2 m n := by rw [ea]; exact A.inv
    obtain ⟨b, hb', hr⟩ := mem_bindA.1 hr
    unfold setReplyObjRef updateSkObjRef at hb'
    obtain ⟨xr, -, hb'⟩ := eqPres_mem (getReply_eqPres rp) hb'
    obtain ⟨⟨z, hz⟩, eb⟩ := setReply_heapA hb'
    have hB : SPairA b.2 m n := by rw [eb]; exact hA.updReply hz
    have htp : t ≠ p := fun e => by rw [e, hy] at hk; cases hk
    have hka : a.2.kheap t = some (.tcb x) := by
      rw [ea]
      show Function.update σ.kheap p _ t = _
      rw [Function.update_of_ne htp]; exact hk
    have hrt : t ≠ rp := fun e => by rw [e, hz] at hka; cases hka
    have hkb : b.2.kheap t = some (.tcb x) := by
      rw [eb, updK_kheap, Function.update_of_ne hrt]; exact hka
    have cb : b.2.curThread = σ.curThread := by rw [eb, ea]; rfl
    have ib : b.2.idleThread = σ.idleThread := by rw [eb, ea]; rfl
    obtain ⟨H, F, G, Z⟩ := replyUnlinkTcb_pairA hB hkb hb ⟨by rw [cb]; exact hne, by rw [ib]; exact off.idle, off.idles⟩ hr
    refine ⟨H, fun q hqt hnsc hqr => ?_, G.trans (by rw [eb, ea]; rfl), Z⟩
    have hqp : q ≠ p := fun e => hnsc y k (by rw [e]; exact hy)
    have hσq : a.2.kheap q = σ.kheap q := by
      rw [ea]; show Function.update σ.kheap p _ q = _; rw [Function.update_of_ne hqp]
    have hqrp : q ≠ rp := fun e => hqr z (by rw [← hσq, e]; exact hz)
    have hbq : b.2.kheap q = σ.kheap q := by rw [eb, updK_kheap, Function.update_of_ne hqrp, hσq]
    rw [F q hqt (fun y' h' => hqr y' (by rw [← hbq]; exact h')), hbq]

/-- **`SInvXA ∧ SIdleA` across `cancel_ipc` of a reply-blocked thread** that is not the current one (a switch may be
pending). -/
theorem SPairA.cancelReply {σ : State Unit} {m : McState} {n : Nat} (h : SPairA σ m n) {t rp : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (hs : x.tcbState = .blockedOnReply rp) (hne : t ≠ σ.curThread)
    {σ' : State Unit} (hr : ((), σ') ∈ (cancelIpc (Z := Unit) t σ).1) :
    SPairA σ' m n ∧ (∀ q, q ≠ t → (∀ y n, σ.kheap q ≠ some (.schedContext y n)) →
      (∀ y, σ.kheap q ≠ some (.reply y)) → σ'.kheap q = σ.kheap q) ∧ σ' = { σ with kheap := σ'.kheap } ∧
      ∃ z, σ'.kheap rp = some (.reply z) ∧ z.replyTcb = none := by
  rw [cancelIpc_replyEqA hk hs] at hr
  have R1 : RefK σ (updK σ t (.tcb { x with tcbFault := none })) := by
    refine ⟨rfl, fun q => ?_, fun g => g.updNs t _ fun _ _ e => by cases e⟩
    show RefObjA (σ.kheap q) (Function.update σ.kheap t (some (.tcb { x with tcbFault := none })) q)
    by_cases e : q = t
    · subst e; rw [Function.update_self, hk]; exact .tcb _ _ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩
    · rw [Function.update_of_ne e]; exact .same _
  obtain ⟨H, F, G, Z⟩ := replyRemoveTcb_pairA (h.refK R1) (x := { x with tcbFault := none })
    (by simp only [updK_kheap, Function.update_self]) hs hne (r := ((), σ')) hr
  refine ⟨H, fun q hqt hnsc hqr => ?_, G, Z⟩
  have e1 : (updK σ t (.tcb { x with tcbFault := none })).kheap q = σ.kheap q := by
    rw [updK_kheap, Function.update_of_ne hqt]
  rw [F q hqt (fun y n h' => hnsc y n (by rw [← e1]; exact h')) (fun y h' => hqr y (by rw [← e1]; exact h')), e1]

end

end Fl4ProofsA64.P3
