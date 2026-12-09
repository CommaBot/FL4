/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1b, I8 (part 2): `cancelIpc` of a thread blocked receiving with a Reply object, blocked on a reply,
and the one `cancelIpc_rr`** (l4v `cancel_ipc_reads_respects`; port of the A64 `ConfCancelReply`, `ConfReplyRemove`, `ConfCancelIpc`).
`scWithReply` agrees in two related runs when the Reply object is readable (`PasRefined`: a reader of the Reply object reads the stack's
context). Hypotheses: `canRead t`, `PasRefined` in the reply arms, the branch precondition in both runs. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcCancelX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-! ### Receive with a Reply object -/

def CxRcvPre (t e r : ObjRef) (σ : State DetExt) : Prop :=
  ∃ x z xr d, σ.kheap t = some (.tcb x) ∧ x.tcbState = .blockedOnReceive e (some r) d ∧ σ.kheap e = some (.endpoint z) ∧
    t ∈ z.epQueue ∧ σ.kheap r = some (.reply xr) ∧ xr.replyTcb = some t

theorem cx_cancel_rcv {σ : State DetExt} {t e r : ObjRef} {x : Tcb} {z : Endpoint} {xr : Reply} {d : ReceiverPayload}
    (hk : σ.kheap t = some (.tcb x)) (hs : x.tcbState = .blockedOnReceive e (some r) d)
    (hke : σ.kheap e = some (.endpoint z)) (hq : t ∈ z.epQueue) (hkr : σ.kheap r = some (.reply xr))
    (hback : xr.replyTcb = some t) :
    cancelIpc (Z := DetExt) t σ = ({((), xbl_blockStep (xbl_blockStep (updK (updK (updK σ t (.tcb (cx_x1 x))) e (.endpoint (cx_epDeq z t))) r
      (.reply { xr with replyTcb := none })) t (cx_x1 x) .inactive) t { cx_x1 x with tcbState := .inactive } .inactive)}, False) := by
  have het : t ≠ e := fun c => by subst c; rw [hk] at hke; cases hke
  have hrt : r ≠ t := fun c => by subst c; rw [hk] at hkr; cases hkr
  have hre : r ≠ e := fun c => by subst c; rw [hke] at hkr; cases hkr
  have hke1 : (updK σ t (.tcb (cx_x1 x))).kheap e = some (.endpoint z) := by
    rw [updK_kheap, Function.update_of_ne het.symm]; exact hke
  have hkr2 : (updK (updK σ t (.tcb (cx_x1 x))) e (.endpoint (cx_epDeq z t))).kheap r = some (.reply xr) := by
    rw [updK_kheap, Function.update_of_ne hre, updK_kheap, Function.update_of_ne hrt]; exact hkr
  have hk2 : (updK (updK σ t (.tcb (cx_x1 x))) e (.endpoint (cx_epDeq z t))).kheap t = some (.tcb (cx_x1 x)) := by
    rw [updK_kheap, Function.update_of_ne het, updK_kheap, Function.update_self]
  have hxe : ({ x with tcbFault := none, tcbState := ThreadState.blockedOnReceive e (some r) d } : Tcb) = cx_x1 x := by
    show _ = ({ x with tcbFault := none } : Tcb); rw [← hs]
  unfold cancelIpc
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk), hs]
  dsimp only
  rw [hxe]
  unfold blockedCancelIpc getBlockingObject
  show ((pure e : NonDet (State DetExt) ObjRef) >>= _) _ = _
  erw [nd_pure_bind']
  show (tcbEpDequeue t e >>= _) _ = _
  erw [nd_bind_one (cx_epDeq_run hke1 hq)]
  show (replyUnlinkTcb t r >>= _) _ = _
  rw [nd_bind_one (xsc_replyUnlinkTcb hkr2 hback hk2 (Or.inr ⟨e, d, hs⟩))]
  exact xbl_setThreadState_block_eq (ts := .inactive) (by rw [xbl_blockStep_kheap, Function.update_self]) rfl

theorem cx_blk3 {aag : PASX L} {l : L} {s s' : State DetExt} (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    {t e r : ObjRef} (hte : t ≠ e) (htr : t ≠ r) (T1 : Tcb) (Qs Qt Rs Rt : KernelObject) (hQs : NonArchObj Qs) (hQt : NonArchObj Qt)
    (hQ : (aag.canRead e ∨ aag.canAffect l e) → Qs = Qt) (hRs : NonArchObj Rs) (hRt : NonArchObj Rt)
    (hR : (aag.canRead r ∨ aag.canAffect l r) → Rs = Rt) :
    ReadsEquivX aag (xbl_blockStep (xbl_blockStep (updK (updK (updK s t (.tcb T1)) e Qs) r Rs) t T1 .inactive) t { T1 with tcbState := .inactive } .inactive)
        (xbl_blockStep (xbl_blockStep (updK (updK (updK s' t (.tcb T1)) e Qt) r Rt) t T1 .inactive) t { T1 with tcbState := .inactive } .inactive) ∧
      AffectsEquivX aag l (xbl_blockStep (xbl_blockStep (updK (updK (updK s t (.tcb T1)) e Qs) r Rs) t T1 .inactive) t { T1 with tcbState := .inactive } .inactive)
        (xbl_blockStep (xbl_blockStep (updK (updK (updK s' t (.tcb T1)) e Qt) r Rt) t T1 .inactive) t { T1 with tcbState := .inactive } .inactive) := by
  have w1 := xbl_write2 hI hA t (a := .tcb T1) (b := .tcb T1) trivial trivial fun _ => rfl
  have w2 := xbl_write2 w1.1 w1.2 e hQs hQt hQ
  have w3 := xbl_write2 w2.1 w2.2 r hRs hRt hR
  have hk : ∀ u : State DetExt, ∀ O P, (updK (updK (updK u t (.tcb T1)) e O) r P).kheap t = some (.tcb T1) := fun u O P => by
    rw [updK_kheap, Function.update_of_ne htr, updK_kheap, Function.update_of_ne hte, updK_kheap, Function.update_self]
  have b1 := xbl_blockStep_equiv w3.1 w3.2 .inactive (hk s Qs Rs) (hk s' Qt Rt)
  exact xbl_blockStep_equiv b1.1 b1.2 .inactive (by rw [xbl_blockStep_kheap, Function.update_self])
    (by rw [xbl_blockStep_kheap, Function.update_self])

theorem cx_rcv_rr (aag : PASX L) (l : L) (t e r : ObjRef) (hsub : aag.canRead t) :
    ReadsRespectsX aag l (fun s => PasRefined aag s ∧ CxRcvPre t e r s) (cancelIpc t : SMonad DetExt Unit) := by
  intro s s' hI hA ⟨hp, x, z, xr, d, hk, hs, hke, hq, hkr, hb⟩ ⟨hp', x', z', xr', d', hk', hs', hke', hq', hkr', hb'⟩ a ha a' ha'
  rw [cx_cancel_rcv hk hs hke hq hkr hb] at ha
  rw [cx_cancel_rcv hk' hs' hke' hq' hkr' hb'] at ha'
  obtain rfl := Set.mem_singleton_iff.mp ha
  obtain rfl := Set.mem_singleton_iff.mp ha'
  refine ⟨rfl, ?_⟩
  obtain rfl := cx_tcb_same hI hA hsub hk hk'
  have het : t ≠ e := fun c => by subst c; rw [hk] at hke; cases hke
  have hrt : t ≠ r := fun c => by subst c; rw [hk] at hkr; cases hkr
  have hrr : aag.canRead r := by
    have := hp.recvReplyLabel t x e r d hk hs
    show SubjectReads aag.policy aag.subject (aag.objAbs r)
    rw [← this]; exact hsub
  have e3 := xix_kheap_eq hI hA (Or.inl hrr)
  rw [hkr, hkr'] at e3
  obtain rfl : xr = xr' := KernelObject.reply.inj (Option.some.inj e3)
  exact cx_blk3 hI hA het hrt _ _ _ _ _ trivial trivial (fun hobs => by
    have e2 := xix_kheap_eq hI hA hobs
    rw [hke, hke'] at e2
    obtain rfl : z = z' := KernelObject.endpoint.inj (Option.some.inj e2)
    rfl) trivial trivial (fun _ => rfl)

/-! ### Blocked on a reply -/

theorem cx_scWithReply_updTcb {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (y : Tcb) (r : ObjRef) :
    scWithReply (Z := DetExt) r (updK σ t (.tcb y)) = scWithReply (Z := DetExt) r σ := by
  have hf : (fun p => decide (∃ sc n, (updK σ t (.tcb y)).kheap p = some (.schedContext sc n) ∧ r ∈ sc.scReplies)) =
      (fun p => decide (∃ sc n, σ.kheap p = some (.schedContext sc n) ∧ r ∈ sc.scReplies)) := by
    funext p
    apply decide_eq_decide.mpr
    by_cases e : p = t
    · subst e
      rw [updK_kheap, Function.update_self, hk]
      simp
    · rw [updK_kheap, Function.update_of_ne e]
  unfold scWithReply
  rw [hf]

theorem cx_sc_stack_readable {aag : PASX L} {σ : State DetExt} (hp : PasRefined aag σ) {sc r : ObjRef}
    (h : ∃ s n, σ.kheap sc = some (.schedContext s n) ∧ r ∈ s.scReplies) (hr : aag.canRead r) : aag.canRead sc :=
  SubjectReads.schedBind hr (hp.objs _ _ _ (StateObjsToPolicy.scReply sc r h))

theorem cx_scWithReply_agree {aag : PASX L} {l : L} {s t : State DetExt} (hps : PasRefined aag s) (hpt : PasRefined aag t)
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {r : ObjRef} (hr : aag.canRead r) :
    scWithReply (Z := DetExt) r s = scWithReply (Z := DetExt) r t := by
  have hf : (fun p => decide (∃ sc n, s.kheap p = some (.schedContext sc n) ∧ r ∈ sc.scReplies)) =
      (fun p => decide (∃ sc n, t.kheap p = some (.schedContext sc n) ∧ r ∈ sc.scReplies)) := by
    funext p
    apply decide_eq_decide.mpr
    constructor
    · intro h
      have e := xix_kheap_eq hI hA (Or.inl (cx_sc_stack_readable hps h hr) : aag.canRead p ∨ aag.canAffect l p)
      obtain ⟨sc, n, hk, hm⟩ := h
      exact ⟨sc, n, by rw [← e]; exact hk, hm⟩
    · intro h
      have e := xix_kheap_eq hI hA (Or.inl (cx_sc_stack_readable hpt h hr) : aag.canRead p ∨ aag.canAffect l p)
      obtain ⟨sc, n, hk, hm⟩ := h
      exact ⟨sc, n, by rw [e]; exact hk, hm⟩
  unfold scWithReply
  rw [hf]

theorem cx_scWithReply_mem {σ : State DetExt} {r p : ObjRef} (h : scWithReply (Z := DetExt) r σ = some p) :
    ∃ y n, σ.kheap p = some (.schedContext y n) ∧ r ∈ y.scReplies := by
  unfold scWithReply partialInv at h
  split_ifs at h with hu
  have e := Option.some.inj h
  unfold The at e
  rw [dif_pos hu] at e
  have := (Classical.choose_spec hu).1
  rw [e] at this
  exact of_decide_eq_true this

theorem cx_reply_readable {aag : PASX L} {σ : State DetExt} (hp : PasRefined aag σ) {t r : ObjRef} {xr : Reply}
    (hkr : σ.kheap r = some (.reply xr)) (hback : xr.replyTcb = some t) (hsub : aag.canRead t) : aag.canRead r :=
  SubjectReads.replyFwd hsub (hp.objs _ _ _ (StateObjsToPolicy.replyTcb r t ⟨xr, hkr, hback⟩))

def CxReplyPre (t r : ObjRef) (σ : State DetExt) : Prop :=
  ∃ x xr, σ.kheap t = some (.tcb x) ∧ x.tcbState = .blockedOnReply r ∧ σ.kheap r = some (.reply xr) ∧ xr.replyTcb = some t ∧
    (scWithReply (Z := DetExt) r σ = none ∨
      ∃ p y n, scWithReply (Z := DetExt) r σ = some p ∧ σ.kheap p = some (.schedContext y n) ∧
        (if the y.scReplies.head? = r then xr.replySc = some p else xr.replySc = none))

theorem cx_cancel_reply_none {σ : State DetExt} {t r : ObjRef} {x : Tcb} {xr : Reply} (hk : σ.kheap t = some (.tcb x))
    (hs : x.tcbState = .blockedOnReply r) (hkr : σ.kheap r = some (.reply xr)) (hback : xr.replyTcb = some t)
    (hf : scWithReply (Z := DetExt) r σ = none) :
    cancelIpc (Z := DetExt) t σ = ({((), xbl_blockStep (updK (updK σ t (.tcb (cx_x1 x))) r (.reply { xr with replyTcb := none })) t (cx_x1 x) .inactive)}, False) := by
  have hrt : r ≠ t := fun c => by subst c; rw [hk] at hkr; cases hkr
  have hxe : ({ x with tcbFault := none, tcbState := ThreadState.blockedOnReply r } : Tcb) = cx_x1 x := by
    show _ = ({ x with tcbFault := none } : Tcb); rw [← hs]
  unfold cancelIpc
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk), hs]
  dsimp only
  rw [hxe]
  exact xsc_replyRemoveTcb_none (x := cx_x1 x) (by rw [updK_kheap, Function.update_of_ne hrt]; exact hkr) hback
    (by rw [updK_kheap, Function.update_self]) hs (by rw [cx_scWithReply_updTcb hk]; exact hf)

theorem cx_cancel_reply_some {σ : State DetExt} {t r p : ObjRef} {x : Tcb} {xr : Reply} {y : SchedContext} {n : Nat}
    (hk : σ.kheap t = some (.tcb x)) (hs : x.tcbState = .blockedOnReply r) (hkr : σ.kheap r = some (.reply xr))
    (hback : xr.replyTcb = some t) (hf : scWithReply (Z := DetExt) r σ = some p) (hy : σ.kheap p = some (.schedContext y n))
    (hass : (if the y.scReplies.head? = r then xr.replySc = some p else xr.replySc = none)) :
    cancelIpc (Z := DetExt) t σ = ({((), xbl_blockStep (updK (updK (updK (updK σ t (.tcb (cx_x1 x))) p
      (.schedContext (scRepliesUpdate (List.takeWhile fun r' => decide (r' ≠ r)) y) n))
      r (.reply (replyScUpdate (fun _ => none) xr))) r (.reply { replyScUpdate (fun _ => none) xr with replyTcb := none })) t (cx_x1 x) .inactive)}, False) := by
  have hrt : r ≠ t := fun c => by subst c; rw [hk] at hkr; cases hkr
  have hpt : p ≠ t := fun c => by subst c; rw [hk] at hy; cases hy
  have hxe : ({ x with tcbFault := none, tcbState := ThreadState.blockedOnReply r } : Tcb) = cx_x1 x := by
    show _ = ({ x with tcbFault := none } : Tcb); rw [← hs]
  unfold cancelIpc
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk), hs]
  dsimp only
  rw [hxe]
  exact xsc_replyRemoveTcb_some (x := cx_x1 x) (by rw [cx_scWithReply_updTcb hk]; exact hf) (by rw [updK_kheap, Function.update_of_ne hpt]; exact hy)
    (by rw [updK_kheap, Function.update_of_ne hrt]; exact hkr) hback (by rw [updK_kheap, Function.update_self]) hs hass

theorem cx_blkS {aag : PASX L} {l : L} {s s' : State DetExt} (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    {t p r : ObjRef} (htp : t ≠ p) (htr : t ≠ r) (T1 : Tcb) (Ss St R1s R1t R2s R2t : KernelObject)
    (h1 : NonArchObj Ss) (h2 : NonArchObj St) (h3 : NonArchObj R1s) (h4 : NonArchObj R1t) (h5 : NonArchObj R2s) (h6 : NonArchObj R2t)
    (hS : (aag.canRead p ∨ aag.canAffect l p) → Ss = St) (hR1 : (aag.canRead r ∨ aag.canAffect l r) → R1s = R1t)
    (hR2 : (aag.canRead r ∨ aag.canAffect l r) → R2s = R2t) :
    ReadsEquivX aag (xbl_blockStep (updK (updK (updK (updK s t (.tcb T1)) p Ss) r R1s) r R2s) t T1 .inactive)
        (xbl_blockStep (updK (updK (updK (updK s' t (.tcb T1)) p St) r R1t) r R2t) t T1 .inactive) ∧
      AffectsEquivX aag l (xbl_blockStep (updK (updK (updK (updK s t (.tcb T1)) p Ss) r R1s) r R2s) t T1 .inactive)
        (xbl_blockStep (updK (updK (updK (updK s' t (.tcb T1)) p St) r R1t) r R2t) t T1 .inactive) := by
  have w1 := xbl_write2 hI hA t (a := .tcb T1) (b := .tcb T1) trivial trivial fun _ => rfl
  have w2 := xbl_write2 w1.1 w1.2 p h1 h2 hS
  have w3 := xbl_write2 w2.1 w2.2 r h3 h4 hR1
  have w4 := xbl_write2 w3.1 w3.2 r h5 h6 hR2
  have hk : ∀ u : State DetExt, ∀ O P Q, (updK (updK (updK (updK u t (.tcb T1)) p O) r P) r Q).kheap t = some (.tcb T1) := fun u O P Q => by
    rw [updK_kheap, Function.update_of_ne htr, updK_kheap, Function.update_of_ne htr, updK_kheap, Function.update_of_ne htp,
      updK_kheap, Function.update_self]
  exact xbl_blockStep_equiv w4.1 w4.2 .inactive (hk s Ss R1s R2s) (hk s' St R1t R2t)

theorem cx_reply_rr (aag : PASX L) (l : L) (t r : ObjRef) (hsub : aag.canRead t) :
    ReadsRespectsX aag l (fun s => PasRefined aag s ∧ CxReplyPre t r s) (cancelIpc t : SMonad DetExt Unit) := by
  intro s s' hI hA ⟨hp, x, xr, hk, hs, hkr, hb, hsc⟩ ⟨hp', x', xr', hk', hs', hkr', hb', hsc'⟩ a ha a' ha'
  obtain rfl := cx_tcb_same hI hA hsub hk hk'
  have hrr := cx_reply_readable hp hkr hb hsub
  have e3 := xix_kheap_eq hI hA (Or.inl hrr)
  rw [hkr, hkr'] at e3
  obtain rfl : xr = xr' := KernelObject.reply.inj (Option.some.inj e3)
  have hag := cx_scWithReply_agree hp hp' hI hA hrr
  have hrt : t ≠ r := fun c => by subst c; rw [hk] at hkr; cases hkr
  rcases hsc with h0 | ⟨p, y, n, h1, hy, hrs⟩
  · rcases hsc' with h0' | ⟨p', y', n', h1', hy', hrs'⟩
    · rw [cx_cancel_reply_none hk hs hkr hb h0] at ha
      rw [cx_cancel_reply_none hk' hs' hkr' hb' h0'] at ha'
      obtain rfl := Set.mem_singleton_iff.mp ha
      obtain rfl := Set.mem_singleton_iff.mp ha'
      exact ⟨rfl, cx_blk2 hI hA hrt _ _ _ trivial trivial (fun _ => rfl)⟩
    · exfalso; rw [h0, h1'] at hag; cases hag
  · rcases hsc' with h0' | ⟨p', y', n', h1', hy', hrs'⟩
    · exfalso; rw [h1, h0'] at hag; cases hag
    · obtain rfl : p = p' := by rw [h1, h1'] at hag; exact Option.some.inj hag
      have hpr : aag.canRead p := by
        obtain ⟨y1, n1, hy1, hm⟩ := cx_scWithReply_mem h1
        exact cx_sc_stack_readable hp ⟨y1, n1, hy1, hm⟩ hrr
      have e4 := xix_kheap_eq hI hA (Or.inl hpr)
      rw [hy, hy'] at e4
      obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj e4)
      have hpt : t ≠ p := fun c => by subst c; rw [hk] at hy; cases hy
      rw [cx_cancel_reply_some hk hs hkr hb h1 hy hrs] at ha
      rw [cx_cancel_reply_some hk' hs' hkr' hb' h1' hy' hrs'] at ha'
      obtain rfl := Set.mem_singleton_iff.mp ha
      obtain rfl := Set.mem_singleton_iff.mp ha'
      exact ⟨rfl, cx_blkS hI hA hpt hrt _ _ _ _ _ _ _ trivial trivial trivial trivial trivial trivial (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩

/-! ### Any other state, and the one theorem -/

def cxTag : ThreadState → Nat
  | .blockedOnNotification _ => 0
  | .blockedOnSend _ _ => 1
  | .blockedOnReceive _ none _ => 1
  | .blockedOnReceive _ (some _) _ => 2
  | .blockedOnReply _ => 3
  | _ => 4

theorem cx_cancel_other {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (h4 : cxTag x.tcbState = 4) :
    cancelIpc (Z := DetExt) t σ = ({((), updK σ t (.tcb (cx_x1 x)))}, False) := by
  unfold cancelIpc
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk)]
  have hxe : ∀ st, x.tcbState = st → ({ x with tcbFault := none, tcbState := st } : Tcb) = cx_x1 x := fun st h => by
    show _ = ({ x with tcbFault := none } : Tcb); rw [← h]
  generalize hst : x.tcbState = st at h4 ⊢
  rw [hxe st hst]
  cases st <;> first
    | rfl
    | (exfalso; simp [cxTag] at h4; done)
    | (rename_i e ro d; cases ro <;> simp [cxTag] at h4)

/-- The precondition of `cancelIpc_rr`: one case per class. -/
def CxPre (aag : PASX L) (t : ObjRef) (s : State DetExt) : Prop :=
  (∃ n, CxNtfnPre t n s) ∨ (∃ e, CxEpPre t e s) ∨ (∃ e r, PasRefined aag s ∧ CxRcvPre t e r s) ∨
  (∃ r, PasRefined aag s ∧ CxReplyPre t r s) ∨ (∃ x, s.kheap t = some (.tcb x) ∧ cxTag x.tcbState = 4)

theorem CxPre.shape {aag : PASX L} {t : ObjRef} {s : State DetExt} (h : CxPre aag t s) :
    ∃ x, s.kheap t = some (.tcb x) ∧
      (((∃ n, CxNtfnPre t n s) ∧ cxTag x.tcbState = 0) ∨ ((∃ e, CxEpPre t e s) ∧ cxTag x.tcbState = 1) ∨
       ((∃ e r, PasRefined aag s ∧ CxRcvPre t e r s) ∧ cxTag x.tcbState = 2) ∨
       ((∃ r, PasRefined aag s ∧ CxReplyPre t r s) ∧ cxTag x.tcbState = 3) ∨ cxTag x.tcbState = 4) := by
  rcases h with ⟨n, h⟩ | ⟨e, h⟩ | ⟨e, r, hp, h⟩ | ⟨r, hp, h⟩ | ⟨x, hk, h4⟩
  · obtain ⟨x, y, hk, hs, -⟩ := id h
    exact ⟨x, hk, Or.inl ⟨⟨n, h⟩, by rw [hs]; rfl⟩⟩
  · obtain ⟨x, z, hk, hs, -⟩ := id h
    refine ⟨x, hk, Or.inr (Or.inl ⟨⟨e, h⟩, ?_⟩)⟩
    rcases hs with ⟨p, hs⟩ | ⟨d, hs⟩ <;> rw [hs] <;> rfl
  · obtain ⟨x, z, xr, d, hk, hs, -⟩ := id h
    exact ⟨x, hk, Or.inr (Or.inr (Or.inl ⟨⟨e, r, hp, h⟩, by rw [hs]; rfl⟩))⟩
  · obtain ⟨x, xr, hk, hs, -⟩ := id h
    exact ⟨x, hk, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨r, hp, h⟩, by rw [hs]; rfl⟩)))⟩
  · exact ⟨x, hk, Or.inr (Or.inr (Or.inr (Or.inr h4)))⟩

/-- **`cancelIpc` respects the equivalence**, for every blocked state of a readable thread. -/
theorem cancelIpc_rr (aag : PASX L) (l : L) (t : ObjRef) (hsub : aag.canRead t) :
    ReadsRespectsX aag l (CxPre aag t) (cancelIpc t : SMonad DetExt Unit) := by
  have hN : ReadsRespectsX aag l (fun s => ∃ n, CxNtfnPre t n s) (cancelIpc t : SMonad DetExt Unit) := by
    refine cx_rr_ex (fun n => cx_ntfn_rr aag l t n hsub) ?_
    intro s t' i j hI hA h1 h2
    obtain ⟨x, y, hk, hs, -⟩ := h1
    obtain ⟨x', y', hk', hs', -⟩ := h2
    obtain rfl := cx_tcb_same hI hA hsub hk hk'
    rw [hs] at hs'; injection hs'
  have hE : ReadsRespectsX aag l (fun s => ∃ e, CxEpPre t e s) (cancelIpc t : SMonad DetExt Unit) := by
    refine cx_rr_ex (fun e => cx_ep_rr aag l t e hsub) ?_
    intro s t' i j hI hA h1 h2
    obtain ⟨x, z, hk, hs, -⟩ := h1
    obtain ⟨x', z', hk', hs', -⟩ := h2
    obtain rfl := cx_tcb_same hI hA hsub hk hk'
    rcases hs with ⟨p, hs⟩ | ⟨d, hs⟩ <;> rcases hs' with ⟨p', hs'⟩ | ⟨d', hs'⟩ <;> rw [hs] at hs' <;> injection hs'
  have hV : ReadsRespectsX aag l (fun s => ∃ er : ObjRef × ObjRef, PasRefined aag s ∧ CxRcvPre t er.1 er.2 s) (cancelIpc t : SMonad DetExt Unit) := by
    refine cx_rr_ex (fun er => cx_rcv_rr aag l t er.1 er.2 hsub) ?_
    intro s t' i j hI hA h1 h2
    obtain ⟨-, x, z, xr, d, hk, hs, -⟩ := h1
    obtain ⟨-, x', z', xr', d', hk', hs', -⟩ := h2
    obtain rfl := cx_tcb_same hI hA hsub hk hk'
    rw [hs] at hs'
    injection hs' with h1 h2
    exact Prod.ext h1 (Option.some.inj h2)
  have hY : ReadsRespectsX aag l (fun s => ∃ r, PasRefined aag s ∧ CxReplyPre t r s) (cancelIpc t : SMonad DetExt Unit) := by
    refine cx_rr_ex (fun r => cx_reply_rr aag l t r hsub) ?_
    intro s t' i j hI hA h1 h2
    obtain ⟨-, x, xr, hk, hs, -⟩ := h1
    obtain ⟨-, x', xr', hk', hs', -⟩ := h2
    obtain rfl := cx_tcb_same hI hA hsub hk hk'
    rw [hs] at hs'; injection hs'
  have hO : ReadsRespectsX aag l (fun s => ∃ x, s.kheap t = some (.tcb x) ∧ cxTag x.tcbState = 4) (cancelIpc t : SMonad DetExt Unit) := by
    intro s s' hI hA ⟨x, hk, h4⟩ ⟨x', hk', h4'⟩ a ha a' ha'
    obtain rfl := cx_tcb_same hI hA hsub hk hk'
    rw [cx_cancel_other hk h4] at ha
    rw [cx_cancel_other hk' h4'] at ha'
    obtain rfl := Set.mem_singleton_iff.mp ha
    obtain rfl := Set.mem_singleton_iff.mp ha'
    exact ⟨rfl, xbl_write2 hI hA t (a := .tcb (cx_x1 x)) (b := .tcb (cx_x1 x)) trivial trivial fun _ => rfl⟩
  intro s s' hI hA hs hs' a ha a' ha'
  obtain ⟨x, hk, hcs⟩ := hs.shape
  obtain ⟨x', hk', hct⟩ := hs'.shape
  obtain rfl := cx_tcb_same hI hA hsub hk hk'
  rcases hcs with ⟨hs1, c1⟩ | ⟨hs1, c1⟩ | ⟨⟨e, r, hp⟩, c1⟩ | ⟨hs1, c1⟩ | c1 <;>
  rcases hct with ⟨ht1, c2⟩ | ⟨ht1, c2⟩ | ⟨⟨e', r', hp'⟩, c2⟩ | ⟨ht1, c2⟩ | c2
  all_goals first
    | exact hN s s' hI hA hs1 ht1 a ha a' ha'
    | exact hE s s' hI hA hs1 ht1 a ha a' ha'
    | exact hV s s' hI hA ⟨(e, r), hp⟩ ⟨(e', r'), hp'⟩ a ha a' ha'
    | exact hY s s' hI hA hs1 ht1 a ha a' ha'
    | exact hO s s' hI hA ⟨x, hk, c1⟩ ⟨x, hk', c2⟩ a ha a' ha'
    | (exfalso; omega)

end

end Fl4Proofs.P4
