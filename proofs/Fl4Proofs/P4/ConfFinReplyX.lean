/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, `replyRemove` in two runs** (l4v `reply_remove_reads_respects`): the final Reply cap's
caller is removed from the reply stack (head, inner or no stack), with the donation of the scheduling context back to the caller.
Hypotheses (`XfrPre`, in both runs): the branch shape, and **[S]** in the donation arm the old owner of the context is readable and a pending
`switchThread` candidate and its context are readable. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcCancelX2
import Fl4Proofs.P4.ConfIpcEvalScX2
import Fl4Proofs.P4.ConfIpcSendDonateX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- A write of a non-TCB over a non-TCB keeps every TCB lookup. -/
theorem xfr_tcb_upd {σ : State DetExt} {p : ObjRef} {o : KernelObject} (hp : ∀ v, σ.kheap p ≠ some (.tcb v)) (ho : ∀ v, o ≠ .tcb v)
    (q : ObjRef) (v : Tcb) : (updK σ p o).kheap q = some (.tcb v) ↔ σ.kheap q = some (.tcb v) := by
  rw [updK_kheap]
  by_cases e : q = p
  · rw [e, Function.update_self]
    exact ⟨fun h => absurd (Option.some.inj h) (ho v), fun h => absurd h (hp v)⟩
  · rw [Function.update_of_ne e]

/-- What `replyUnlinkSc sc r` leaves, in one run. -/
def XfrAfter (σ σ1 : State DetExt) (sc r : ObjRef) (c : SchedContext) (n : Nat) (y : Reply) : Prop :=
  (∀ q v, σ1.kheap q = some (.tcb v) ↔ σ.kheap q = some (.tcb v)) ∧ σ1.schedulerAction = σ.schedulerAction ∧
    (∃ c1, σ1.kheap sc = some (.schedContext c1 n) ∧ c1.scTcb = c.scTcb) ∧
    σ1.kheap r = some (.reply (replyScUpdate (fun _ => none) y))

/-- The next Reply object of a popped stack is another, existing one. -/
def XfrNext (σ : State DetExt) (r : ObjRef) (c : SchedContext) : Prop :=
  the c.scReplies.head? = r → ∀ r' rs, c.scReplies.tail = r' :: rs → r' ≠ r ∧ ∃ y', σ.kheap r' = some (.reply y')

theorem xfr_unlinkSc_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {sc r : ObjRef} {c : SchedContext} {n : Nat} {y : Reply} (hs : s.kheap sc = some (.schedContext c n))
    (ht : t.kheap sc = some (.schedContext c n)) (hy : s.kheap r = some (.reply y)) (hy' : t.kheap r = some (.reply y))
    (hass : if the c.scReplies.head? = r then y.replySc = some sc else y.replySc = none) (hns : XfrNext s r c) (hnt : XfrNext t r c) :
    ∃ s1 t1, replyUnlinkSc (Z := DetExt) sc r s = ({((), s1)}, False) ∧ replyUnlinkSc (Z := DetExt) sc r t = ({((), t1)}, False) ∧
      (ReadsEquivX aag s1 t1 ∧ AffectsEquivX aag l s1 t1) ∧ XfrAfter s s1 sc r c n y ∧ XfrAfter t t1 sc r c n y := by
  have rsc : r ≠ sc := fun e => by rw [e, hs] at hy; cases hy
  have nsc : ∀ σ : State DetExt, σ.kheap sc = some (.schedContext c n) → ∀ v, σ.kheap sc ≠ some (.tcb v) := fun σ h v e => by
    rw [h] at e; cases e
  have nr : ∀ σ : State DetExt, ∀ o : Reply, σ.kheap r = some (.reply o) → ∀ v, σ.kheap r ≠ some (.tcb v) := fun σ o h v e => by
    rw [h] at e; cases e
  have ks : ∀ v, (KernelObject.schedContext (scRepliesUpdate List.tail c) n) ≠ .tcb v := fun v e => by cases e
  have kr : ∀ o : Reply, ∀ v, (KernelObject.reply o) ≠ .tcb v := fun o v e => by cases e
  by_cases hh : the c.scReplies.head? = r
  · rw [if_pos hh] at hass
    have W1 := xbl_write2 hI hA sc (a := .schedContext (scRepliesUpdate List.tail c) n)
      (b := .schedContext (scRepliesUpdate List.tail c) n) trivial trivial fun _ => rfl
    cases htl : c.scReplies.tail with
    | nil =>
      refine ⟨_, _, xsc_unlinkSc_nil hs hy hh hass htl, xsc_unlinkSc_nil ht hy' hh hass htl,
        xbl_write2 W1.1 W1.2 r trivial trivial fun _ => rfl, ?_⟩
      have after : ∀ σ : State DetExt, σ.kheap sc = some (.schedContext c n) → σ.kheap r = some (.reply y) →
          XfrAfter σ (updK (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r (.reply (replyScUpdate (fun _ => none) y)))
            sc r c n y := by
        intro σ h1 h2
        have h3 : (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)).kheap r = some (.reply y) := by
          rw [updK_kheap, Function.update_of_ne rsc]; exact h2
        refine ⟨fun q v => (xfr_tcb_upd (nr _ _ h3) (kr _) q v).trans (xfr_tcb_upd (nsc σ h1) ks q v), rfl,
          ⟨scRepliesUpdate List.tail c, by rw [updK_kheap, Function.update_of_ne rsc.symm, updK_kheap, Function.update_self], rfl⟩,
          by rw [updK_kheap, Function.update_self]⟩
      exact ⟨after s hs hy, after t ht hy'⟩
    | cons r' rs =>
      obtain ⟨ne, zs, hzs⟩ := hns hh r' rs htl
      obtain ⟨-, zt, hzt⟩ := hnt hh r' rs htl
      have r'sc : r' ≠ sc := fun e => by rw [e, hs] at hzs; cases hzs
      have W2 := xbl_write2 W1.1 W1.2 r' (a := .reply (replyScUpdate (fun _ => some sc) zs))
        (b := .reply (replyScUpdate (fun _ => some sc) zt)) trivial trivial fun h => by
          have e := xix_kheap_eq hI hA h
          rw [hzs, hzt] at e
          simp only [Option.some.injEq, KernelObject.reply.injEq] at e
          rw [e]
      refine ⟨_, _, xsc_unlinkSc_cons hs hy hzs hh hass htl ne, xsc_unlinkSc_cons ht hy' hzt hh hass htl ne,
        xbl_write2 W2.1 W2.2 r trivial trivial fun _ => rfl, ?_⟩
      have after : ∀ (σ : State DetExt) (z : Reply), σ.kheap sc = some (.schedContext c n) → σ.kheap r = some (.reply y) →
          σ.kheap r' = some (.reply z) →
          XfrAfter σ (updK (updK (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r' (.reply (replyScUpdate (fun _ => some sc) z)))
            r (.reply (replyScUpdate (fun _ => none) y))) sc r c n y := by
        intro σ z h1 h2 hz
        have h4 : (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)).kheap r' = some (.reply z) := by
          rw [updK_kheap, Function.update_of_ne r'sc]; exact hz
        have h3 : (updK (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r'
            (.reply (replyScUpdate (fun _ => some sc) z))).kheap r = some (.reply y) := by
          rw [updK_kheap, Function.update_of_ne ne.symm, updK_kheap, Function.update_of_ne rsc]; exact h2
        refine ⟨fun q v => ((xfr_tcb_upd (nr _ _ h3) (kr _) q v).trans (xfr_tcb_upd (fun v e => by rw [h4] at e; cases e) (kr _) q v)).trans
            (xfr_tcb_upd (nsc σ h1) ks q v), rfl,
          ⟨scRepliesUpdate List.tail c, by
            rw [updK_kheap, Function.update_of_ne rsc.symm, updK_kheap, Function.update_of_ne r'sc.symm, updK_kheap,
              Function.update_self], rfl⟩,
          by rw [updK_kheap, Function.update_self]⟩
      exact ⟨after s zs hs hy hzs, after t zt ht hy' hzt⟩
  · rw [if_neg hh] at hass
    have e1 : replyScUpdate (fun _ => none) y = y := by
      cases y; simp only at hass; subst hass; rfl
    refine ⟨_, _, xsc_unlinkSc_inner hs hy hh hass, xsc_unlinkSc_inner ht hy' hh hass,
      xbl_write2 hI hA sc trivial trivial fun _ => rfl, ?_⟩
    have after : ∀ σ : State DetExt, σ.kheap sc = some (.schedContext c n) → σ.kheap r = some (.reply y) →
        XfrAfter σ (updK σ sc (.schedContext (scRepliesUpdate (List.takeWhile fun r' => decide (r' ≠ r)) c) n)) sc r c n y := by
      intro σ h1 h2
      refine ⟨fun q v => xfr_tcb_upd (nsc σ h1) (fun v e => by cases e) q v, rfl,
        ⟨scRepliesUpdate (List.takeWhile fun r' => decide (r' ≠ r)) c, by rw [updK_kheap, Function.update_self], rfl⟩,
        by rw [updK_kheap, Function.update_of_ne rsc, e1]; exact h2⟩
    exact ⟨after s hs hy, after t ht hy'⟩

/-- The precondition of one run: the shape of the removal, with the **[S]** facts of the donation arm. -/
def XfrPre (aag : PASX L) (d r : ObjRef) (σ : State DetExt) : Prop :=
  ∃ x y, σ.kheap d = some (.tcb x) ∧ x.tcbState = .blockedOnReply r ∧ σ.kheap r = some (.reply y) ∧ y.replyTcb = some d ∧
    (scWithReply (Z := DetExt) r σ = none ∨ ∃ sc c n, scWithReply (Z := DetExt) r σ = some sc ∧
      σ.kheap sc = some (.schedContext c n) ∧ (if the c.scReplies.head? = r then y.replySc = some sc else y.replySc = none) ∧
      XfrNext σ r c ∧ (the c.scReplies.head? = r → x.tcbSchedContext = none → SwOkX aag σ ∧ XsdSwSc aag σ ∧
        ∀ f, c.scTcb = some f → aag.canRead f ∧ f ≠ d ∧ ∃ xf, σ.kheap f = some (.tcb xf)))

/-- The last step of the removal: the caller is unlinked from its Reply object. -/
theorem xfr_unlinkTcb_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {d r : ObjRef} {x : Tcb} {y : Reply} (hx : s.kheap d = some (.tcb x)) (hx' : t.kheap d = some (.tcb x))
    (hy : s.kheap r = some (.reply y)) (hy' : t.kheap r = some (.reply y)) (hb : y.replyTcb = some d)
    (hst : x.tcbState = .blockedOnReply r) {a a' : Unit × State DetExt}
    (ha : a ∈ ((replyUnlinkTcb d r : SMonad DetExt Unit) s).1) (ha' : a' ∈ ((replyUnlinkTcb d r : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag a.2 a'.2 ∧ AffectsEquivX aag l a.2 a'.2 := by
  rw [xsc_replyUnlinkTcb hy hb hx (Or.inl hst)] at ha
  rw [xsc_replyUnlinkTcb hy' hb hx' (Or.inl hst)] at ha'
  obtain rfl := Set.mem_singleton_iff.mp ha
  obtain rfl := Set.mem_singleton_iff.mp ha'
  have dr : d ≠ r := fun e => by rw [e, hy] at hx; cases hx
  have W := xbl_write2 hI hA r (a := .reply { y with replyTcb := none }) (b := .reply { y with replyTcb := none })
    trivial trivial fun _ => rfl
  exact xbl_blockStep_equiv W.1 W.2 .inactive (by rw [updK_kheap, Function.update_of_ne dr]; exact hx)
    (by rw [updK_kheap, Function.update_of_ne dr]; exact hx')

/-- The guarded donation back to the caller, in two runs, with what it leaves of the caller and the Reply object. -/
theorem xfr_donate_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {P : Prop} [Decidable P] {sc d r : ObjRef} {c : SchedContext} {n : Nat} {x : Tcb} {y : Reply}
    (hs : s.kheap sc = some (.schedContext c n)) (ht : t.kheap sc = some (.schedContext c n))
    (hx : s.kheap d = some (.tcb x)) (hx' : t.kheap d = some (.tcb x))
    (hy : s.kheap r = some (.reply y)) (hy' : t.kheap r = some (.reply y))
    (hdon : P → SwOkX aag s ∧ XsdSwSc aag s ∧ ∀ f, c.scTcb = some f → aag.canRead f ∧ f ≠ d ∧
      ∃ xf, s.kheap f = some (.tcb xf) ∧ t.kheap f = some (.tcb xf))
    {a a' : Unit × State DetExt} (ha : a ∈ ((NonDet.when P (schedContextDonate sc d) : SMonad DetExt Unit) s).1)
    (ha' : a' ∈ ((NonDet.when P (schedContextDonate sc d) : SMonad DetExt Unit) t).1) :
    (ReadsEquivX aag a.2 a'.2 ∧ AffectsEquivX aag l a.2 a'.2) ∧ ∃ x2, x2.tcbState = x.tcbState ∧
      a.2.kheap d = some (.tcb x2) ∧ a'.2.kheap d = some (.tcb x2) ∧
      a.2.kheap r = some (.reply y) ∧ a'.2.kheap r = some (.reply y) := by
  rcases when_memS ha with ⟨hP, h⟩ | ⟨hP, e⟩ <;> rcases when_memS ha' with ⟨hP', h'⟩ | ⟨hP', e'⟩
  rotate_left
  · exact absurd hP hP'
  · exact absurd hP' hP
  · rw [e, e']; exact ⟨⟨hI, hA⟩, x, rfl, hx, hx', hy, hy'⟩
  obtain ⟨hsw, hsws, hf⟩ := hdon hP
  have rd : r ≠ d := fun e => by rw [e, hx] at hy; cases hy
  have rsc : r ≠ sc := fun e => by rw [e, hs] at hy; cases hy
  cases hsc : c.scTcb with
  | none =>
    rw [xsc_donate_none hs hsc hx] at h
    rw [xsc_donate_none ht hsc hx'] at h'
    obtain rfl := Set.mem_singleton_iff.mp h
    obtain rfl := Set.mem_singleton_iff.mp h'
    have W1 := xbl_write2 hI hA sc (a := .schedContext (scTcbUpdate (fun _ => some d) c) n)
      (b := .schedContext (scTcbUpdate (fun _ => some d) c) n) trivial trivial fun _ => rfl
    refine ⟨xbl_write2 W1.1 W1.2 d trivial trivial fun _ => rfl, tcbSchedContextUpdate (fun _ => some sc) x, rfl,
      by rw [updK_kheap, Function.update_self], by rw [updK_kheap, Function.update_self],
      by rw [updK_kheap, Function.update_of_ne rd, updK_kheap, Function.update_of_ne rsc]; exact hy,
      by rw [updK_kheap, Function.update_of_ne rd, updK_kheap, Function.update_of_ne rsc]; exact hy'⟩
  | some f =>
    obtain ⟨hfr, hfd, xf, hxf, hxf'⟩ := hf f hsc
    have rf : r ≠ f := fun e => by rw [e, hxf] at hy; cases hy
    refine ⟨xsd_donate_rr aag l hI hA hsw hsws hfr hs ht hsc hsc hxf hxf' hx hx' hfd h h', ?_⟩
    have left : ∀ (σ : State DetExt) (b : Unit × State DetExt), σ.kheap sc = some (.schedContext c n) → σ.kheap f = some (.tcb xf) →
        σ.kheap d = some (.tcb x) → σ.kheap r = some (.reply y) → b ∈ ((schedContextDonate sc d : SMonad DetExt Unit) σ).1 →
        b.2.kheap d = some (.tcb (tcbSchedContextUpdate (fun _ => some sc) x)) ∧ b.2.kheap r = some (.reply y) := by
      intro σ b h1 h2 h3 h4 hb
      obtain ⟨z, hz, ez⟩ := xsd_donate_run h1 hsc h2 h3 hfd hb
      rw [ez]
      unfold xsdLink
      refine ⟨by rw [updK_kheap, Function.update_self], ?_⟩
      rw [updK_kheap, Function.update_of_ne rd, updK_kheap, Function.update_of_ne rsc, (xsd_test_run hz).1,
        xsc_unbindFrom_kheap, Function.update_of_ne rf]
      exact h4
    have u := left s a hs hxf hx hy h
    have v := left t a' ht hxf' hx' hy' h'
    exact ⟨tcbSchedContextUpdate (fun _ => some sc) x, rfl, u.1, v.1, u.2, v.2⟩

/-- **`replyRemove` of a readable caller respects the equivalence.** -/
theorem xfr_replyRemove_rr (aag : PASX L) (l : L) (d r : ObjRef) (hd : aag.canRead d) :
    ReadsRespectsX aag l (fun s => PasRefined aag s ∧ XfrPre aag d r s) (replyRemove d r : SMonad DetExt Unit) := by
  intro s t hI hA ⟨hp, x, y, hk, hst, hkr, hb, hsc⟩ ⟨hp', x', y', hk', _, hkr', hb', hsc'⟩ a ha a' ha'
  refine ⟨rfl, ?_⟩
  obtain rfl := cx_tcb_same hI hA hd hk hk'
  have hrr := cx_reply_readable hp hkr hb hd
  have e3 := xix_kheap_eq hI hA (Or.inl hrr)
  rw [hkr, hkr'] at e3
  obtain rfl : y = y' := KernelObject.reply.inj (Option.some.inj e3)
  have hag := cx_scWithReply_agree hp hp' hI hA hrr
  unfold replyRemove at ha ha'
  rw [nd_bind_one (getReply_eq hkr), nd_bind_one (xsc_assert hb s), nd_gets_bind] at ha
  rw [nd_bind_one (getReply_eq hkr'), nd_bind_one (xsc_assert hb' t), nd_gets_bind] at ha'
  rcases hsc with h0 | ⟨p, c, n, h1, hs, hass, hns, hdon⟩
  · rcases hsc' with h0' | ⟨p', c', n', h1', -⟩
    · rw [h0] at ha
      rw [h0'] at ha'
      exact xfr_unlinkTcb_rr hI hA hk hk' hkr hkr' hb hst ha ha'
    · exfalso; rw [h0, h1'] at hag; cases hag
  · rcases hsc' with h0' | ⟨p', c', n', h1', ht, _, hnt, hdon'⟩
    · exfalso; rw [h1, h0'] at hag; cases hag
    obtain rfl : p = p' := by rw [h1, h1'] at hag; exact Option.some.inj hag
    have hpr : aag.canRead p := by
      obtain ⟨y1, n1, hy1, hm⟩ := cx_scWithReply_mem h1
      exact cx_sc_stack_readable hp ⟨y1, n1, hy1, hm⟩ hrr
    have e4 := xix_kheap_eq hI hA (Or.inl hpr)
    rw [hs, ht] at e4
    obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj e4)
    obtain ⟨s1, t1, U, U', W, F, F'⟩ := xfr_unlinkSc_rr hI hA hs ht hkr hkr' hass hns hnt
    rw [h1] at ha
    rw [h1'] at ha'
    dsimp only at ha ha'
    rw [nd_bind_one (xsc_getReplies hs), nd_bind_one (xsc_getTcbObjRef hk _), nd_bind_one U] at ha
    rw [nd_bind_one (xsc_getReplies ht), nd_bind_one (xsc_getTcbObjRef hk' _), nd_bind_one U'] at ha'
    obtain ⟨b1, hb1, h2⟩ := bind_mem ha
    obtain ⟨b1', hb1', h2'⟩ := bind_mem ha'
    obtain ⟨c1, hs1, ec1⟩ := F.2.2.1
    obtain ⟨c1', ht1, _⟩ := F'.2.2.1
    have e5 := xix_kheap_eq W.1 W.2 (Or.inl hpr)
    rw [hs1, ht1] at e5
    obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj e5)
    have D := xfr_donate_rr W.1 W.2 hs1 ht1 ((F.1 _ _).2 hk) ((F'.1 _ _).2 hk') F.2.2.2 F'.2.2.2 (fun (hP : _ ∧ _) => by
      obtain ⟨sw, swsc, hf⟩ := hdon hP.1 hP.2
      obtain ⟨-, -, hf'⟩ := hdon' hP.1 hP.2
      refine ⟨fun q hq => sw q (F.2.1 ▸ hq), fun q z sc' hq hz hz' => swsc q z sc' (F.2.1 ▸ hq) ((F.1 _ _).1 hz) hz',
        fun f hf1 => ?_⟩
      rw [ec1] at hf1
      obtain ⟨hfr, hfd, xf, hxf⟩ := hf f hf1
      obtain ⟨-, -, xf', hxf'⟩ := hf' f hf1
      have e6 := xix_kheap_eq hI hA (Or.inl hfr)
      rw [hxf, hxf'] at e6
      obtain rfl : xf = xf' := KernelObject.tcb.inj (Option.some.inj e6)
      exact ⟨hfr, hfd, xf, (F.1 _ _).2 hxf, (F'.1 _ _).2 hxf'⟩) hb1 hb1'
    obtain ⟨W2, x2, ex2, k2, k2', r2, r2'⟩ := D
    exact xfr_unlinkTcb_rr W2.1 W2.2 k2 k2' r2 r2' hb (ex2.trans hst) h2 h2'

end

end Fl4Proofs.P4
