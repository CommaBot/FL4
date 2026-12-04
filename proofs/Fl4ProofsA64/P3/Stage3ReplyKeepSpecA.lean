/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **the spec keeps of the live Reply** to a fault-free receiver, from a
fault-free sender without an extra-cap insert, whose tail sends no timeout (the receiver's timeout handler is no
endpoint cap): `reply_remove`, the refill test, the transfer, `set_thread_state Running`, then the SC tail (nothing,
`possible_switch_to`, or `postpone`).

* **`replyRemove_keepA`**: `SIKA` (donating), `RepSubA` (reply stacks only shrink) and the receiver's SC afterwards.
* **`replyLive_specKeepA`**: `IpcKeepA`, `SInvXA`, `SIdleA`, `SchedValidA`, `QSendA`, `RepSubA` and the user-memory
  frame from the entry state to the final one.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3IpcSchedValidA
import Fl4ProofsA64.P3.Stage3SendQA
import Fl4ProofsA64.P3.Stage3DelXSchedValidA
import Fl4ProofsA64.P3.IpcScReplyTransferA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

/-! ## Reply stacks only shrink -/

/-- Every SC's reply list afterwards is contained in its reply list before. -/
def RepSubA (σ σ' : State Unit) : Prop :=
  ∀ p y' k, σ'.kheap p = some (.schedContext y' k) →
    ∃ y k0, σ.kheap p = some (.schedContext y k0) ∧ ∀ r ∈ y'.scReplies, r ∈ y.scReplies

instance : PreO RepSubA :=
  ⟨fun _ _ y k h => ⟨y, k, h, fun _ a => a⟩, fun h1 h2 p y k h => by
    obtain ⟨y2, k2, e2, a2⟩ := h2 p y k h
    obtain ⟨y1, k1, e1, a1⟩ := h1 p y2 k2 e2
    exact ⟨y1, k1, e1, fun r hr => a1 r (a2 r hr)⟩⟩

theorem RepSubA.of_kheap {σ σ' : State Unit} (h : σ'.kheap = σ.kheap) : RepSubA σ σ' :=
  fun _ y k e => ⟨y, k, by rw [← h]; exact e, fun _ a => a⟩

theorem RepSubA.of_sik {i : ObjRef} {M N : ObjRef → Prop} {σ σ' : State Unit} (R : SIKA i M N false σ σ') :
    RepSubA σ σ' := fun p y k h => by
  obtain ⟨x, e, g⟩ := R.scB h
  exact ⟨x, k, e, fun r a => by rwa [g.reps rfl] at a⟩

theorem repSub_upd {σ : State Unit} {p : ObjRef} {o : KernelObject} (h : ∀ y n, o ≠ .schedContext y n) :
    RepSubA σ { σ with kheap := Function.update σ.kheap p (some o) } := fun q y k e => by
  by_cases hq : q = p
  · subst hq
    simp only [Function.update_self] at e
    exact absurd (Option.some.inj e) (h y k)
  · simp only [Function.update_of_ne hq] at e
    exact ⟨y, k, e, fun _ a => a⟩

theorem updSc_repSub (p : ObjRef) (f : SchedContext → SchedContext)
    (hf : ∀ x, ∀ r ∈ (f x).scReplies, r ∈ x.scReplies) : PresR RepSubA (updateSchedContext (Z := Unit) p f) := by
  intro σ r hr
  obtain ⟨y, n, hk, e⟩ := updateSchedContext_memA p f hr
  rw [e]
  intro q z k hz
  by_cases hq : q = p
  · subst hq
    simp only [Function.update_self] at hz
    cases hz
    exact ⟨y, n, hk, hf y⟩
  · simp only [Function.update_of_ne hq] at hz
    exact ⟨z, k, hz, fun _ a => a⟩

/-! ## `reply_remove` -/

theorem scWithReply_memA {σ : State Unit} {r p : ObjRef} (h : scWithReply r σ = some p) :
    ∃ y n, σ.kheap p = some (.schedContext y n) ∧ r ∈ y.scReplies := by
  unfold scWithReply partialInv at h
  split_ifs at h with hu
  have e := Option.some.inj h
  unfold The at e
  rw [dif_pos hu] at e
  have := (Classical.choose_spec hu).1
  rw [e] at this
  exact of_decide_eq_true this

variable {i t : ObjRef}

private abbrev Mv (t : ObjRef) : ObjRef → Prop := (· = t)

/-- (ruling 14:18Z item 1) **Only `t` gains an SC binding**: every other TCB keeps its binding or loses it to
`none`. -/
def BindKA (t : ObjRef) (σ σ' : State Unit) : Prop :=
  ∀ p x1, σ'.kheap p = some (.tcb x1) → ∃ x0, σ.kheap p = some (.tcb x0) ∧
    (p = t ∨ x1.tcbSchedContext = x0.tcbSchedContext ∨ x1.tcbSchedContext = none)

instance : PreO (BindKA t) :=
  ⟨fun _ p x1 h => ⟨x1, h, Or.inr (Or.inl rfl)⟩, fun {a b c} h1 h2 p x2 e2 => by
    obtain ⟨x1, e1, g2⟩ := h2 p x2 e2
    obtain ⟨x0, e0, g1⟩ := h1 p x1 e1
    refine ⟨x0, e0, ?_⟩
    rcases g2 with g2 | g2 | g2
    · exact Or.inl g2
    · rw [g2]; exact g1
    · exact Or.inr (Or.inr g2)⟩

theorem BindKA.ofSik {i : ObjRef} {M N : ObjRef → Prop} {σ σ' : State Unit} (R : SIKA i M N false σ σ') :
    BindKA t σ σ' := fun p y hy => by
  obtain ⟨x, hx, g⟩ := R.tcbB hy
  exact ⟨x, hx, Or.inr (Or.inl (g.sc.resolve_right fun c => by cases c.1))⟩

theorem BindKA.upd {σ : State Unit} {p : ObjRef} {o : KernelObject} (ho : ∀ x, o ≠ .tcb x) :
    BindKA t σ { σ with kheap := Function.update σ.kheap p (some o) } := fun q y hy => by
  change Function.update σ.kheap p (some o) q = _ at hy
  by_cases e : q = p
  · subst e; rw [Function.update_self] at hy; exact absurd (Option.some.inj hy) (ho y)
  · rw [Function.update_of_ne e] at hy; exact ⟨y, hy, Or.inr (Or.inl rfl)⟩

theorem BindKA.threadSetSc (q : ObjRef) (v : Option ObjRef) (hv : q = t ∨ v = none) :
    PresR (BindKA t) (setTcbObjRef (Z := Unit) tcbSchedContextUpdate q v) := fun σ r hr p y hy => by
  obtain ⟨z, hz, e⟩ := threadSet_memA _ q hr
  rw [e] at hy
  change Function.update σ.kheap q _ p = _ at hy
  by_cases ep : p = q
  · subst ep
    rw [Function.update_self] at hy
    cases hy
    refine ⟨z, hz, ?_⟩
    rcases hv with h | h
    · exact Or.inl h
    · subst h; exact Or.inr (Or.inr rfl)
  · rw [Function.update_of_ne ep] at hy; exact ⟨y, hy, Or.inr (Or.inl rfl)⟩

theorem BindKA.ofEqOff {σ σ' : State Unit} (h : ∀ p, p ≠ t → σ'.kheap p = σ.kheap p)
    (ht : ∀ y, σ'.kheap t = some (.tcb y) → ∃ x, σ.kheap t = some (.tcb x)) : BindKA t σ σ' := fun p y hy => by
  by_cases e : p = t
  · subst e; obtain ⟨x, hx⟩ := ht y hy; exact ⟨x, hx, Or.inl rfl⟩
  · rw [h p e] at hy; exact ⟨y, hy, Or.inr (Or.inl rfl)⟩

/-- A donating `SIKA` step that only shrinks the reply stacks, and binds no thread but `t` anew. -/
private def KR (i t : ObjRef) (σ σ' : State Unit) : Prop :=
  SIKA i (Mv t) (Mv t) true σ σ' ∧ RepSubA σ σ' ∧ BindKA t σ σ'

private instance : PreO (KR i t) :=
  ⟨fun s => ⟨SIKA.refl s, PreO.refl s, PreO.refl s⟩,
    fun h1 h2 => ⟨h1.1.trans h2.1, PreO.trans h1.2.1 h2.2.1, PreO.trans h1.2.2 h2.2.2⟩⟩

private theorem replyUnlinkTcb_krA (r : ObjRef) : PresR (KR i t) (replyUnlinkTcb (Z := Unit) t r) := fun s x hx => by
  have a : SIKA i (Mv t) (Mv t) false s x.2 := replyUnlinkTcb_sikA (i := i) (M := Mv t) (N := Mv t) (don := false) t r rfl s x hx
  exact ⟨a.up, RepSubA.of_sik a, BindKA.ofSik a⟩

/-- The SC-thread donation: the old thread (not `idle_sc_ptr`'s) is unbound, `t` gets the SC. -/
private theorem donate_krA {sc : ObjRef} (hsc : sc ≠ idleScPtr) (ht : t ≠ i) :
    PresRC (KR i t) (fun s => ∀ y k, s.kheap sc = some (.schedContext y k) → y.scTcb ≠ some i)
      (schedContextDonate (Z := Unit) sc t) := by
  intro σ hσ r hr
  unfold schedContextDonate at hr
  obtain ⟨⟨f, s1⟩, h1, hr1⟩ := mem_bindA.1 hr
  obtain ⟨hs, y, k, hk, hv⟩ := getScObjRef_mem h1
  simp only at hs hv hr1
  subst s1
  have tail : PresR (KR i t) (do
      setScObjRef scTcbUpdate sc (some t)
      setTcbObjRef (Z := Unit) tcbSchedContextUpdate t (some sc)) := by
    refine PresR.bind (fun s x hx => ⟨?_, ?_, ?_⟩) (fun _ s x hx => ⟨?_, ?_, BindKA.threadSetSc t _ (Or.inl rfl) s x hx⟩)
    · exact updateSc_sikA sc (scTcbUpdate fun _ => some t) (fun _ => ⟨rfl, rfl, id, fun e => absurd e hsc,
        Or.inr ⟨rfl, fun e => ht (Option.some.inj e)⟩, fun e => by cases e⟩) (fun _ => rfl) s x hx
    · exact updSc_repSub sc (scTcbUpdate fun _ => some t) (fun _ _ a => a) s x hx
    · unfold setScObjRef at hx
      obtain ⟨z, n, -, e⟩ := updateSchedContext_memA sc _ hx
      rw [e]; exact BindKA.upd (fun _ c => by cases c)
    · exact threadSetSc_sikA t ht _ s x hx
    · obtain ⟨z, -, e⟩ := threadSet_memA _ t hx
      rw [e]
      exact repSub_upd (by intro _ _ c; cases c)
  obtain ⟨u, hu, hr2⟩ := mem_bindA.1 hr1
  refine PreO.trans ?_ (tail u.2 r hr2)
  unfold NonDet.when at hu
  split_ifs at hu with hf
  swap
  · have : u = ((), σ) := hu
    rw [this]; exact PreO.refl _
  obtain ⟨o, ho, hu⟩ := mem_bindA.1 hu
  cases f with
  | none => exact absurd rfl hf
  | some f =>
    have eo : o = (f, σ) := ho
    subst eo
    have hfi : f ≠ i := fun e => hσ y k hk (by rw [← hv, e])
    have body : PresR (KR i t) (do
        tcbSchedAction (Z := Unit) tcbSchedDequeue f
        tcbReleaseRemove f
        setTcbObjRef tcbSchedContextUpdate f none
        testReschedule f) := by
      have of0 : ∀ {α : Type} {mm : SMonad Unit α}, PresR (SIKA i (Mv t) (Mv t) false) mm → PresR (KR i t) mm :=
        fun h s x hx => ⟨(h s x hx).up, RepSubA.of_sik (h s x hx), BindKA.ofSik (h s x hx)⟩
      refine PresR.bind (of0 (tcbSchedDeq_sikA _)) fun _ => PresR.bind (of0 (tcbReleaseRemove_sikA _)) fun _ =>
        PresR.bind (fun s x hx => ⟨threadSetSc_sikA _ hfi _ s x hx, ?_, BindKA.threadSetSc f none (Or.inr rfl) s x hx⟩)
          fun _ => of0 (testReschedule_sikA _)
      obtain ⟨z, -, e⟩ := threadSet_memA _ f hx
      rw [e]
      exact repSub_upd (by intro _ _ c; cases c)
    exact body _ _ hu

private theorem replyUnlinkSc_thA (sc r : ObjRef) : PresR ScThA (replyUnlinkSc (Z := Unit) sc r) := by
  have upd : ∀ f : SchedContext → SchedContext, (∀ z, (f z).scTcb = z.scTcb) →
      PresR ScThA (updateSchedContext (Z := Unit) sc f) := fun f hf σ v hv => by
    obtain ⟨z, n, hz, e⟩ := updateSchedContext_memA sc f hv
    rw [e]
    intro q y k hy
    by_cases hq : q = sc
    · subst hq
      simp only [Function.update_self] at hy
      cases hy
      exact ⟨z, hz, hf z⟩
    · simp only [Function.update_of_ne hq] at hy
      exact ⟨y, hy, rfl⟩
  have rd : ∀ {α : Type} {mm : SMonad Unit α}, PresR (@Eq (State Unit)) mm → PresR ScThA mm :=
    fun h s x hx => by rw [← h s x hx]; exact PreO.refl s
  have up1 := upd (scRepliesUpdate List.tail) (fun _ => rfl)
  have up2 := upd (scRepliesUpdate (List.takeWhile fun q => decide (q ≠ r))) (fun _ => rfl)
  unfold replyUnlinkSc NonDet.liftM
  refine PresR.bind (PresR.bind (rd (getSchedContext_eqPres sc)) fun _ => PresR.pure _) fun _ =>
    PresR.bind (rd (getReply_eqPres r)) fun _ => ?_
  split_ifs
  all_goals
    repeat' (first
      | exact setReplyObjRef_scThA _ _ _
      | exact rd (PresR.assert _)
      | exact up1
      | exact up2
      | exact PresR.pure _
      | refine PresR.bind ?_ (fun _ => ?_)
      | split)

private theorem donate_thA (sc t : ObjRef) :
    HT (fun _ => True) (schedContextDonate (Z := Unit) sc t)
      (fun _ σ => ∀ y k, σ.kheap sc = some (.schedContext y k) → y.scTcb = some t) := by
  unfold schedContextDonate
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun _ => ?_
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun _ => ?_
  refine HT.bind (Q := fun _ σ => ∀ y k, σ.kheap sc = some (.schedContext y k) → y.scTcb = some t) ?_ fun _ => ?_
  · intro σ _ v hv y k hy
    unfold setScObjRef at hv
    obtain ⟨z, n, -, e⟩ := updateSchedContext_memA sc _ hv
    rw [e] at hy
    simp only [Function.update_self] at hy
    cases hy
    rfl
  · intro σ hσ v hv y k hy
    obtain ⟨z, hz, e⟩ := threadSet_memA _ t hv
    rw [e] at hy
    by_cases hq : sc = t
    · subst hq; simp only [Function.update_self] at hy; cases hy
    · simp only [Function.update_of_ne hq] at hy
      exact hσ y k hy

private theorem replyUnlinkSc_krA {σ : State Unit} {sc r : ObjRef}
    (hidle : ∀ y k, σ.kheap idleScPtr = some (.schedContext y k) → y.scReplies = []) :
    PresRC (KR i t) (· = σ) (replyUnlinkSc (Z := Unit) sc r) := by
  intro s hs x hx
  subst hs
  unfold replyUnlinkSc NonDet.liftM at hx
  obtain ⟨⟨l, s1⟩, h1, hx1⟩ := mem_bindA.1 hx
  obtain ⟨⟨y, s2⟩, h1a, h1b⟩ := mem_bindA.1 h1
  have e2 : s2 = s := (getSchedContext_eqPres sc s _ h1a).symm
  obtain ⟨-, k, hk⟩ := getSchedContext_mem h1a
  have e1 : (l, s1) = (y.scReplies, s2) := h1b
  obtain ⟨el, es1⟩ := Prod.mk.inj e1
  rw [e2] at es1
  subst es1
  simp only at hx1
  obtain ⟨⟨rp, s3⟩, h3, hx2⟩ := mem_bindA.1 hx1
  have e3 : s1 = s3 := getReply_eqPres r s1 (rp, s3) h3
  subst e3
  simp only at hx2
  have upd : ∀ f : SchedContext → SchedContext, (∀ z, ∀ q ∈ (f z).scReplies, q ∈ z.scReplies) →
      (sc = idleScPtr → (f y).scReplies = y.scReplies) →
      (∀ z, (f z).scYieldFrom = z.scYieldFrom ∧ (f z).scRefillMax = z.scRefillMax ∧ (f z).scRefills = z.scRefills ∧
        (f z).scTcb = z.scTcb) →
      ∀ v ∈ (updateSchedContext (Z := Unit) sc f s1).1, KR i t s1 v.2 := by
    intro f hsub hid hz v hv
    obtain ⟨z, n, hz', e⟩ := updateSchedContext_memA sc f hv
    refine ⟨?_, updSc_repSub sc f hsub s1 v hv, by rw [e]; exact BindKA.upd (fun _ c => by cases c)⟩
    have ez : z = y := by
      rw [hk] at hz'
      cases hz'
      rfl
    rw [e]
    exact SIKA.upd hz' (.sc _ _ _ ⟨(hz z).1, (hz z).2.1, fun a => by rw [(hz z).2.2.1]; exact a,
      fun a => ⟨(hz z).2.2.2, by rw [ez]; exact hid a⟩, Or.inl (hz z).2.2.2, fun a => by cases a⟩)
      (idleRdy_scA hz' (hz z).2.2.1 (hz z).2.1)
  have nil : sc = idleScPtr → y.scReplies = [] := fun e => hidle y k (e ▸ hk)
  have sr : ∀ q v, PresR (KR i t) (setReplyObjRef (Z := Unit) replyScUpdate q v) := fun q v s z hz => by
    refine ⟨setReplyObjRef_sikA _ _ _ (fun e => by cases e) s z hz, ?_⟩
    unfold setReplyObjRef updateSkObjRef at hz
    obtain ⟨a, ha, hz⟩ := mem_bindA.1 hz
    have ex : s = a.2 := getSimpleKo_eqPres _ q s a ha
    rw [← ex] at hz
    obtain ⟨-, -, hz2⟩ := setSimpleKo_memA _ _ _ hz
    rw [hz2]
    exact ⟨repSub_upd (by intro _ _ c; cases c), BindKA.upd (fun _ c => by cases c)⟩
  split_ifs at hx2 with hh
  · obtain ⟨u, hu, hx3⟩ := mem_bindA.1 hx2
    have eu : s1 = u.2 := (PresR.assert (R := @Eq (State Unit)) _) s1 u hu
    rw [← eu] at hx3
    obtain ⟨v, hv, hx4⟩ := mem_bindA.1 hx3
    refine PreO.trans (upd (scRepliesUpdate List.tail) (fun z q a => List.mem_of_mem_tail a) (fun e => ?_) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) v hv) ?_
    · show y.scReplies.tail = y.scReplies
      rw [nil e]; rfl
    refine (?_ : PresR (KR i t) _) v.2 x hx4
    repeat' (first
      | exact sr _ _
      | exact PresR.pure _
      | refine PresR.bind ?_ (fun _ => ?_)
      | split)
  · obtain ⟨u, hu, hx3⟩ := mem_bindA.1 hx2
    have eu : s1 = u.2 := (PresR.assert (R := @Eq (State Unit)) _) s1 u hu
    rw [← eu] at hx3
    refine upd (scRepliesUpdate (List.takeWhile fun q => decide (q ≠ r))) (fun z q a => (List.takeWhile_sublist _).subset a) (fun e => ?_) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) x hx3
    show y.scReplies.takeWhile _ = y.scReplies
    rw [nil e]; rfl

/-- **`reply_remove`** of the caller `t` (not the idle thread): donating `SIKA`, shrinking reply stacks, and the
caller's SC afterwards is its own or an SC that had a reply. -/
theorem replyRemove_keepA {σ σ1 : State Unit} {m : McState} {n : Nat} {r : ObjRef} (hi : σ.idleThread = i)
    (hI : SIdleA σ m n) (ht : t ≠ i) {x : Tcb} (hkt : σ.kheap t = some (.tcb x))
    (h : ((), σ1) ∈ (replyRemove (Z := Unit) t r σ).1) :
    SIKA i (· = t) (· = t) true σ σ1 ∧ RepSubA σ σ1 ∧
      (∀ x1 sc, σ1.kheap t = some (.tcb x1) → x1.tcbSchedContext = some sc →
        (x.tcbSchedContext = some sc ∧ ∀ y1 k1, σ1.kheap sc = some (.schedContext y1 k1) →
          ∃ y k, σ.kheap sc = some (.schedContext y k) ∧ y1.scTcb = y.scTcb) ∨
        ((∃ y k, σ.kheap sc = some (.schedContext y k) ∧ y.scReplies ≠ []) ∧
          ∀ y1 k1, σ1.kheap sc = some (.schedContext y1 k1) → y1.scTcb = some t)) ∧
      BindKA t σ σ1 := by
  have kept : ∀ {a b : State Unit} (K : TKeepA a b) {y : Tcb}, a.kheap t = some (.tcb y) →
      ∀ z, b.kheap t = some (.tcb z) → z.tcbSchedContext = y.tcbSchedContext := by
    intro a b K y hy z hz
    obtain ⟨-, -, -, -, -, back, -⟩ := K
    obtain ⟨y', hy', e, -⟩ := back t z hz
    rw [hy] at hy'
    cases hy'
    exact e
  have unl : ∀ {a b : State Unit}, SIKA i (Mv t) (Mv t) false a b → ∀ {y : Tcb}, a.kheap t = some (.tcb y) →
      ∀ z, b.kheap t = some (.tcb z) → z.tcbSchedContext = y.tcbSchedContext := by
    intro a b R y hy z hz
    obtain ⟨z', hz', e⟩ := R.tcbScA hy
    rw [hz] at hz'
    cases hz'
    exact e
  have thS : ∀ {a b : State Unit}, SIKA i (Mv t) (Mv t) false a b → ScThA a b := by
    intro a b R q y k hy
    obtain ⟨z, hz, g⟩ := R.scB hy
    exact ⟨z, hz, g.th.resolve_right fun c => by cases c.1⟩
  unfold replyRemove at h
  obtain ⟨⟨rp, s1⟩, h1, h⟩ := mem_bindA.1 h
  have e1 : σ = s1 := getReply_eqPres r σ _ h1
  subst e1
  simp only at h
  obtain ⟨u, hu, h⟩ := mem_bindA.1 h
  have eu : σ = u.2 := (PresR.assert (R := @Eq (State Unit)) _) σ u hu
  rw [← eu] at h
  obtain ⟨⟨o, s2⟩, h2, h⟩ := mem_bindA.1 h
  have e2 : σ = s2 := (PresR.gets (R := @Eq (State Unit)) _) σ _ h2
  subst e2
  have eo : o = scWithReply r σ := congrArg Prod.fst (show (o, σ) = (scWithReply r σ, σ) from h2)
  simp only at h
  cases o with
  | none =>
    dsimp only at h
    have h' : ((), σ1) ∈ (replyUnlinkTcb (Z := Unit) t r σ).1 := h
    have S : SIKA i (Mv t) (Mv t) false σ σ1 := replyUnlinkTcb_sikA (i := i) (M := Mv t) (N := Mv t) (don := false) t r rfl σ _ h'
    refine ⟨S.up, RepSubA.of_sik S, (fun x1 sc h1 h2 => Or.inl ⟨by rw [← unl S hkt x1 h1]; exact h2, fun y1 k1 hy => ?_⟩),
      BindKA.ofSik S⟩
    obtain ⟨z, hz, e⟩ := thS S sc y1 k1 hy
    exact ⟨z, k1, hz, e⟩
  | some p =>
    have hsw : scWithReply r σ = some p := eo.symm
    dsimp only at h
    obtain ⟨⟨l, s3⟩, h3, h⟩ := mem_bindA.1 h
    unfold NonDet.liftM at h3
    obtain ⟨⟨y, s4⟩, h3a, h3b⟩ := mem_bindA.1 h3
    have e4 : s4 = σ := (getSchedContext_eqPres p σ _ h3a).symm
    obtain ⟨-, k, hk⟩ := getSchedContext_mem h3a
    obtain ⟨el, es3⟩ := Prod.mk.inj (show (l, s3) = (y.scReplies, s4) from h3b)
    rw [e4] at es3
    rw [es3] at h
    simp only at h
    obtain ⟨⟨c, s5⟩, h5, h⟩ := mem_bindA.1 h
    unfold getTcbObjRef at h5
    obtain ⟨ec, es5⟩ := Prod.mk.inj (threadGet_valA Tcb.tcbSchedContext hkt h5)
    rw [es5] at h
    simp only at h
    obtain ⟨v, hv, h⟩ := mem_bindA.1 h
    have V : KR i t σ v.2 := replyUnlinkSc_krA hI.f4 σ rfl v hv
    have T : TKeepA σ v.2 := replyUnlinkSc_tpres p r σ v hv
    have tv : ∃ z, v.2.kheap t = some (.tcb z) ∧ z.tcbSchedContext = x.tcbSchedContext := by
      obtain ⟨-, -, -, -, -, -, fwd, -⟩ := T
      exact fwd t x hkt
    obtain ⟨z, hz, ez⟩ := tv
    obtain ⟨w, hw, h⟩ := mem_bindA.1 h
    unfold NonDet.when at hw
    split_ifs at hw with hg
    swap
    · have ew : w = ((), v.2) := hw
      rw [ew] at h
      have S : SIKA i (Mv t) (Mv t) false v.2 σ1 := replyUnlinkTcb_sikA (i := i) (M := Mv t) (N := Mv t) (don := false) t r rfl v.2 _ h
      refine ⟨V.1.trans S.up, PreO.trans V.2.1 (RepSubA.of_sik S), (fun x1 sc h1 h2 =>
        Or.inl ⟨by rw [← ez, ← unl S hz x1 h1]; exact h2, fun y1 k1 hy => ?_⟩), PreO.trans V.2.2 (BindKA.ofSik S)⟩
      obtain ⟨z1, hz1, e1⟩ := thS S sc y1 k1 hy
      obtain ⟨z0, hz0, e0⟩ := replyUnlinkSc_thA p r σ v hv sc z1 k1 hz1
      exact ⟨z0, k1, hz0, e1.trans e0⟩
    have ne : y.scReplies ≠ [] := fun e => by
      obtain ⟨y', n', hy', hm⟩ := scWithReply_memA hsw
      rw [hk] at hy'
      cases hy'
      rw [e] at hm
      cases hm
    have hpi : p ≠ idleScPtr := fun e => ne (hI.f4 y k (e ▸ hk))
    have hth : y.scTcb ≠ some i := fun e => hpi (hI.f5 p y k hk (by rw [hi]; exact e))
    have pre : ∀ y' k', v.2.kheap p = some (.schedContext y' k') → y'.scTcb ≠ some i := by
      intro y' k' e
      obtain ⟨y0, e0, g⟩ := V.1.scB e
      rw [hk] at e0
      cases e0
      rcases g.th with a | a
      · rw [a]; exact hth
      · exact a.2
    have D : KR i t v.2 w.2 := donate_krA (i := i) (t := t) hpi ht v.2 pre w hw
    have B := donate_bindsA p t v.2 trivial w hw
    have S : SIKA i (Mv t) (Mv t) false w.2 σ1 := replyUnlinkTcb_sikA (i := i) (M := Mv t) (N := Mv t) (don := false) t r rfl w.2 _ h
    have TH := donate_thA p t v.2 trivial w hw
    refine ⟨V.1.trans (D.1.trans S.up), PreO.trans V.2.1 (PreO.trans D.2.1 (RepSubA.of_sik S)),
      (fun x1 sc h1 h2 => Or.inr ?_), PreO.trans V.2.2 (PreO.trans D.2.2 (BindKA.ofSik S))⟩
    obtain ⟨zw, hzw, -⟩ := D.1.tcbF hz
    have : x1.tcbSchedContext = some p := (unl S hzw x1 h1).trans (B zw hzw)
    rw [this] at h2
    cases h2
    refine ⟨⟨y, k, hk, ne⟩, fun y1 k1 hy => ?_⟩
    obtain ⟨z1, hz1, e1⟩ := thS S p y1 k1 hy
    exact e1.trans (TH z1 k1 hz1)

/-! ## The tail's `postpone` -/

/-- What `postpone` of an SC bound to `t` changes: queues (the release queue gains at most `t`) and the reprogram
flag. -/
structure PostQA (t : ObjRef) (σ σ' : State Unit) : Prop where
  frame : σ' = { σ with readyQueues := σ'.readyQueues, releaseQueue := σ'.releaseQueue,
                        reprogramTimer := σ'.reprogramTimer }
  rq : ∀ d p y, y ∈ σ'.readyQueues d p → y ∈ σ.readyQueues d p
  rls : ∀ y ∈ σ'.releaseQueue, y = t ∨ y ∈ σ.releaseQueue

theorem postpone_postqA {σ σ' : State Unit} {p t : ObjRef} {y : SchedContext} {k : Nat}
    (hk : σ.kheap p = some (.schedContext y k)) (ht : y.scTcb = some t)
    (h : ((), σ') ∈ (postpone (Z := Unit) p σ).1) : PostQA t σ σ' := by
  unfold postpone at h
  obtain ⟨⟨o, s1⟩, h1, h⟩ := mem_bindA.1 h
  obtain ⟨hs, y', k', hk', hv⟩ := getScObjRef_mem h1
  simp only at hs hv h
  rw [hs] at h
  rw [hk] at hk'
  cases hk'
  rw [hv, ht] at h
  obtain ⟨⟨tp, s2⟩, h2, h⟩ := mem_bindA.1 h
  have e2 : (tp, s2) = (t, σ) := h2
  obtain ⟨e2a, e2b⟩ := Prod.mk.inj e2
  rw [e2a, e2b] at h
  simp only at h
  obtain ⟨a, ha, h⟩ := mem_bindA.1 h
  have A : a.2.releaseQueue = σ.releaseQueue ∧ a.2.reprogramTimer = σ.reprogramTimer ∧
      a.2 = { σ with readyQueues := a.2.readyQueues } ∧ ∀ d p y, y ∈ a.2.readyQueues d p → y ∈ σ.readyQueues d p := by
    unfold tcbSchedAction at ha
    obtain ⟨d, -, ha⟩ := eqPres_mem (threadGet_eqPres _ t) ha
    obtain ⟨pr, -, ha⟩ := eqPres_mem (threadGet_eqPres _ t) ha
    have hq : PresR (@Eq (State Unit)) (getTcbQueue (Z := Unit) d pr) := by unfold getTcbQueue; eqpres
    obtain ⟨q, hq', ha⟩ := eqPres_mem hq ha
    have eq : q = σ.readyQueues d pr := by
      unfold getTcbQueue at hq'
      obtain ⟨z, hz, hq'⟩ := mem_bindA.1 hq'
      have ez : z = (σ.readyQueues, σ) := hz
      subst ez
      exact congrArg Prod.fst (show (q, σ) = (σ.readyQueues d pr, σ) from hq')
    obtain ⟨q', hq'', ha⟩ := mem_bindA.1 ha
    have eq' : q' = (tcbSchedDequeue t q, σ) := hq''
    subst eq'
    have er : a = ((), { σ with readyQueues := fun d' p =>
        if d' = d ∧ p = pr then tcbSchedDequeue t q else σ.readyQueues d' p }) := ha
    rw [er]
    refine ⟨rfl, rfl, rfl, fun d' p z hz => ?_⟩
    simp only at hz
    split_ifs at hz with c
    · rw [c.1, c.2, ← eq]; exact (List.mem_filter.1 hz).1
    · exact hz
  obtain ⟨b, hb, h⟩ := mem_bindA.1 h
  have B : ∃ q' bb, b.2 = { a.2 with releaseQueue := q', reprogramTimer := bb } ∧
      ∀ z ∈ q', z = t ∨ z ∈ a.2.releaseQueue := by
    unfold tcbReleaseEnqueue at hb
    obtain ⟨qs, hqs, hb⟩ := eqPres_mem (PresR.gets _) hb
    have eqs : qs = a.2.releaseQueue := congrArg Prod.fst (show (qs, a.2) = (a.2.releaseQueue, a.2) from hqs)
    obtain ⟨u1, h1, hb⟩ := mem_bindA.1 hb
    unfold readyTimesAppend at h1
    obtain ⟨hσ1, hmem⟩ := orderedInsert_spec _ _ _ _ h1
    obtain ⟨u2, h2, hb⟩ := mem_bindA.1 hb
    have e2 : u2 = ((), { u1.2 with releaseQueue := u1.1 }) := h2
    have e3 : ∃ bb, b.2 = { a.2 with releaseQueue := u1.1, reprogramTimer := bb } := by
      unfold NonDet.when at hb
      split_ifs at hb
      · have : b = ((), { u2.2 with reprogramTimer := true }) := hb
        refine ⟨true, ?_⟩
        rw [this, e2]
        show ({ u1.2 with releaseQueue := u1.1, reprogramTimer := true } : State Unit) = _
        rw [hσ1]
      · have : b = u2 := hb
        refine ⟨a.2.reprogramTimer, ?_⟩
        rw [this, e2]
        show ({ u1.2 with releaseQueue := u1.1 } : State Unit) = _
        rw [hσ1]
    obtain ⟨bb, e3⟩ := e3
    exact ⟨u1.1, bb, e3, fun z hz => by rw [← eqs]; exact hmem z hz⟩
  obtain ⟨q', bb, eb, hm⟩ := B
  have er : ((), σ') = ((), { b.2 with reprogramTimer := true }) := h
  have es : σ' = { σ with readyQueues := a.2.readyQueues, releaseQueue := q', reprogramTimer := true } := by
    rw [(Prod.mk.inj er).2, eb, A.2.2.1]
  rw [es]
  exact ⟨rfl, A.2.2.2, fun z hz => by rw [← A.1]; exact hm z hz⟩

theorem _root_.Fl4ProofsA64.P3.SInvXA.postq {σ σ' : State Unit} {m : McState} {n : Nat} {t : ObjRef} (h : SInvXA σ m n)
    (Q : PostQA t σ σ') (ht : ∃ x, σ.kheap t = some (.tcb x) ∧ runnable x.tcbState = true)
    (hz : ∀ x, σ.kheap t = some (.tcb x) → x.tcbSchedContext = some σ.curSc → σ.consumedTime = 0) :
    SInvXA σ' m n := by
  have e := Q.frame
  have hcons : σ'.consumedTime = σ.consumedTime := by rw [e]
  have htime : σ'.curTime = σ.curTime := by rw [e]
  have hk : σ'.kheap = σ.kheap := by rw [e]
  have hc : σ'.curThread = σ.curThread := by rw [e]
  have hi : σ'.idleThread = σ.idleThread := by rw [e]
  have hsc : σ'.curSc = σ.curSc := by rw [e]
  have ha : σ'.schedulerAction = σ.schedulerAction := by rw [e]
  refine
    { mc := h.mc
      view := by unfold McView; rw [hi]; exact h.view
      curTcb := by rw [hk, hc]; exact h.curTcb
      idleTcb := by rw [hk, hi]; exact h.idleTcb
      onlyIdle := by rw [hk]; exact h.onlyIdle
      idleSc := by rw [hk, hi]; exact h.idleSc
      curSc := by rw [hk, hsc]; exact h.curSc
      ctQ := fun a d p hm => by
        rw [ha] at a
        rw [hc] at hm
        exact h.ctQ a d p (Q.rq _ _ _ hm)
      idleQ := fun d p c hcn hm => h.idleQ d p c hcn (Q.rq _ _ _ hm)
      rq := fun d p u hu => by rw [hk]; exact h.rq d p u (Q.rq _ _ _ hu)
      rls := fun u hu => by
        rw [hk]
        rcases Q.rls u hu with a | a
        · rw [a]; exact ht.imp fun _ h => h.1
        · exact h.rls u a
      rpos := by rw [hk]; exact h.rpos
      irqN := by rw [e]; exact ⟨h.irqN.node, h.irqN.slot, h.irqN.ref⟩
      zc := fun u x hx hs hu => by
        rw [hk] at hx
        rw [hsc] at hs
        rw [hcons]
        rcases Q.rls u hu with a | a
        · subst a; exact hz x hx hs
        · exact h.zc u x hx hs a
      rlsRun := fun u hu => by
        rw [hk]
        rcases Q.rls u hu with a | a
        · rw [a]; exact ht
        · exact h.rlsRun u a
      curScReady := by unfold CurRdyA; rw [hk, hsc, hcons, htime]; exact h.curScReady
      faultSt := by unfold FaultStOkA; rw [hk]; exact h.faultSt }

/-- (ruling 14:18Z item 2) **The postponed SC is not a charged current SC**: `postpone` runs only in the `else` branch
of `ready ∧ sufficient 0` (`ipc.rs:287-295`); were `t`'s SC the current one with time consumed, `CurRdyA` gives
`ready` and `hsuf` (`ScInvA.suff` at the arm) `sufficient 0`. -/
theorem postq_zcA {σ : State Unit} {m : McState} {n : Nat} {t p0 : ObjRef} {x : Tcb} {y : SchedContext} {k : Nat}
    (h : SInvXA σ m n) (hx : σ.kheap t = some (.tcb x)) (hp : x.tcbSchedContext = some p0)
    (hk : σ.kheap p0 = some (.schedContext y k)) (act : ActTcbA σ t)
    (hsuf : ∀ x p y k, σ.kheap t = some (.tcb x) → x.tcbSchedContext = some p → σ.kheap p = some (.schedContext y k) →
      scActive y = true → fl4RefillSufficient 0 (refillHd y) = true)
    (hr : ¬(refillReady σ.curTime (refillHd y) = true ∧ fl4RefillSufficient 0 (refillHd y) = true)) :
    ∀ x', σ.kheap t = some (.tcb x') → x'.tcbSchedContext = some σ.curSc → σ.consumedTime = 0 := by
  intro x' hx' hs
  rw [hx] at hx'; cases hx'
  obtain ⟨x1, p1, hx1, hp1, y1, k1, hy1, ha1⟩ := act
  rw [hx] at hx1; cases hx1
  rw [hp] at hp1; cases hp1
  rw [hk] at hy1; cases hy1
  have e : p0 = σ.curSc := Option.some.inj (hp.symm.trans hs)
  by_contra hc
  exact hr ⟨h.curScReady hc y k (by rw [← e]; exact hk) ha1, hsuf x p0 y k hx hp hk ha1⟩

/-! ## The whole reply -/

/-- `set_thread_state` keeps the ready queues. -/
theorem setThreadState_rqA {σ σ' : State Unit} {t : ObjRef} {ts : ThreadState}
    (h : ((), σ') ∈ (setThreadState (Z := Unit) t ts σ).1) : σ'.readyQueues = σ.readyQueues := by
  unfold Fl4SpecA64.setThreadState at h
  obtain ⟨u, hu, h⟩ := mem_bindA.1 h
  obtain ⟨x, -, e⟩ := threadSet_memA _ t hu
  rw [setThreadStateAct_eq] at h
  have : ((), σ') = ((), stsAct u.2 t) := h
  rw [(Prod.mk.inj this).2]
  unfold stsAct
  split_ifs <;> rw [e]

/-- `set_thread_state` keeps every TCB's domain and priority. -/
theorem setThreadState_domA {σ σ' : State Unit} {t f : ObjRef} {ts : ThreadState} {z : Tcb}
    (h : ((), σ') ∈ (setThreadState (Z := Unit) t ts σ).1) (hz : σ'.kheap f = some (.tcb z)) :
    ∃ z0, σ.kheap f = some (.tcb z0) ∧ z0.tcbDomain = z.tcbDomain ∧ z0.tcbPriority = z.tcbPriority := by
  unfold Fl4SpecA64.setThreadState at h
  obtain ⟨u, hu, h⟩ := mem_bindA.1 h
  obtain ⟨x, hx, e⟩ := threadSet_memA _ t hu
  rw [setThreadStateAct_eq] at h
  have : ((), σ') = ((), stsAct u.2 t) := h
  have hk : σ'.kheap = u.2.kheap := by
    rw [(Prod.mk.inj this).2]
    unfold stsAct
    split_ifs <;> rfl
  rw [hk, e] at hz
  by_cases hq : f = t
  · subst hq
    simp only [Function.update_self] at hz
    cases hz
    exact ⟨x, hx, rfl, rfl⟩
  · simp only [Function.update_of_ne hq] at hz
    exact ⟨z, hz, rfl, rfl⟩

instance (t r : ObjRef) : QInst (replyRemove (Z := Unit) t r) := ⟨by unfold replyRemove replyUnlinkSc; qpres⟩

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The live Reply up to the SC tail**: donating `SIKA`, `SchedValidA` (as `FIA`) and the receiver's active SC. -/
theorem replyLive_midA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S)
    {σ σ1 σ2 σ3 σ4 : State Unit} {m : McState} {n : Nat} {sender t r : U64} {grant : Bool}
    {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hst : xt.tcbState = .blockedOnReply (specPtr r))
    (hinv : SInvXA σ m n) (hI : SIdleA σ m n) (hV : SchedValidA σ) (hD : RqDomPrio σ) (hA : ActRepA σ)
    (h1 : ((), σ1) ∈ (replyRemove (Z := Unit) (specPtr t) (specPtr r) σ).1)
    (h2 : ((), σ2) ∈ ((getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
      ifSporadicCurScTestRefillUnblockCheck) σ1).1)
    (hSt : StateRelA th (L.mem sf) σ2) (hSV : SlotsValidA th (L.mem sf)) (htr : th t = some .tcb)
    {xs y2 : Tcb} (hks : σ2.kheap (specPtr sender) = some (.tcb xs))
    (hky : σ2.kheap (specPtr t) = some (.tcb y2)) (hfs : xs.tcbFault = none)
    (hcaps : grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
    (hal : ∀ rb, ipcBufOfA true y2 = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (h3 : ((), σ3) ∈ (doIpcTransfer (Z := Unit) (specPtr sender) none (0 : Badge) grant (specPtr t) σ2).1)
    (h4 : ((), σ4) ∈ (setThreadState (Z := Unit) (specPtr t) .running σ3).1) :
    SIKA σ.idleThread (· = specPtr t) (· = specPtr t) true σ σ4 ∧ FIA σ4 ∧ BoundActive (specPtr t) σ4 := by
  -- the idle thread
  have hidl : ∀ c < n, m.idleThreadOf c ≠ specPtr t := fun c hc e => by
    obtain ⟨x, hx, hs⟩ := hI.f3 c hc
    rw [e, hkt] at hx
    cases hx
    rw [hst] at hs
    cases hs
  have hti : specPtr t ≠ σ.idleThread := fun e => by
    obtain ⟨x, hx, hs⟩ := hinv.idleTcb
    rw [← e, hkt] at hx
    cases hx
    rw [hst] at hs
    cases hs
  -- `reply_remove`
  obtain ⟨S1, P1, hsc1, BK1⟩ := replyRemove_keepA (i := σ.idleThread) (t := specPtr t) rfl hI hti hkt h1
  have F1 : FIA σ1 := replyRemove_fia (specPtr t) (specPtr r) σ ⟨SchedValidA.toFIA hV, hD⟩ _ h1
  have B1 : BAs [specPtr t] σ1 := fun u hu x1 sc hx1 hs => by
    obtain rfl := List.mem_singleton.1 hu
    have act : ScActiveAtA σ sc := by
      rcases hsc1 x1 sc hx1 hs with ⟨a, -⟩ | ⟨⟨y, k, hy, ne⟩, -⟩
      · exact (SchedValidA.toFIA hV).1.blk _ xt sc hkt (by rw [hst]; rfl) a
      · exact ⟨y, k, hy, hA sc y k hy ne⟩
    obtain ⟨y, k, hy, a⟩ := act
    obtain ⟨y', hy', g⟩ := S1.scF hy
    exact ⟨x1, sc, hx1, hs, y', k, hy', by unfold scActive at a ⊢; rw [g.rm]; exact a⟩
  -- the refill test
  have S2 : SIKA σ.idleThread (· = specPtr t) (· = specPtr t) false σ1 σ2 :=
    PresR.bind (eqPres_sikA (by unfold getTcbObjRef; exact threadGet_eqPres _ _))
      (fun o => refillCheck_sikA o) σ1 _ h2
  have F2 : FIA σ2 ∧ BAs [specPtr t] σ2 := by
    obtain ⟨⟨o, s⟩, hg, hr⟩ := mem_bindA.1 h2
    have es : σ1 = s := (show PresR (@Eq (State Unit)) (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t)) by
      unfold getTcbObjRef; exact threadGet_eqPres _ _) σ1 _ hg
    subst es
    exact refillCheckT_fia o (BAs [specPtr t]) (fun _ _ k h => h.ofTKeep k) σ1 ⟨F1, B1⟩ _ hr
  -- the transfer
  have S3 : SIKA σ.idleThread (· = specPtr t) (· = specPtr t) false σ2 σ3 :=
    doIpcTransfer_sikA hPl sf hSt hSV htr hks hky hfs hal none 0 grant hcaps σ2 rfl _ h3
  have T3 : TKeepA σ2 σ3 :=
    (doIpcTransfer_tkA hPl sf hSt hSV htr hks hky hfs hal none 0 grant hcaps _ h3).1
  have F3 : FIA σ3 := F2.1.ofTKeep T3
  have B3 : BAs [specPtr t] σ3 := F2.2.ofTKeep T3
  -- `Running`
  have S4 : SIKA σ.idleThread (· = specPtr t) (· = specPtr t) false σ3 σ4 :=
    setThreadState_sikA (i := σ.idleThread) (M := (· = specPtr t)) (N := (· = specPtr t)) (don := false) (specPtr t) rfl .running (fun c => by cases c) σ3 _ h4
  have F4 : FIA σ4 ∧ BAs [specPtr t] σ4 :=
    setThreadState_fia (specPtr t) .running rfl (BAs [specPtr t]) (fun σ p x x' hx h1 h => h.tcbUpd hx h1)
      (fun σ a h => h.act a) σ3 ⟨F3, B3⟩ _ h4
  have S24 : SIKA σ.idleThread (· = specPtr t) (· = specPtr t) false σ1 σ4 := S2.trans (S3.trans S4)
  have S14 : SIKA σ.idleThread (· = specPtr t) (· = specPtr t) true σ σ4 := S1.trans S24.up
  exact ⟨S14, F4.1, F4.2 _ (List.mem_singleton_self _)⟩

/-- **The spec keeps of the live Reply** (module docstring). `σ1 .. σ4`: after `reply_remove`, the refill test, the
transfer and the `Running` write; `σ5`: after the tail. -/
theorem replyLive_specKeepA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S)
    {σ σ1 σ2 σ3 σ4 σ5 : State Unit} {m : McState} {n : Nat} {sender t r : U64} {grant : Bool}
    {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hst : xt.tcbState = .blockedOnReply (specPtr r))
    (hto : ¬ ReplyTmoCondA σ4 (specPtr t) none) (hfr : xt.tcbFault = none)
    (hback : ∀ sc, xt.tcbSchedContext = some sc → ∀ y k, σ.kheap sc = some (.schedContext y k) →
      y.scTcb = some (specPtr t))
    (hinv : SInvXA σ m n) (hI : SIdleA σ m n) (hV : SchedValidA σ) (hD : RqDomPrio σ) (hA : ActRepA σ)
    (hsw : ∀ u, σ.schedulerAction ≠ .switchThread u) (hnq : ∀ d p, specPtr t ∉ σ.readyQueues d p)
    (hcur : specPtr t ≠ σ.curThread)
    (h1 : ((), σ1) ∈ (replyRemove (Z := Unit) (specPtr t) (specPtr r) σ).1)
    (h2 : ((), σ2) ∈ ((getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
      ifSporadicCurScTestRefillUnblockCheck) σ1).1)
    (hSt : StateRelA th (L.mem sf) σ2) (hSV : SlotsValidA th (L.mem sf)) (htr : th t = some .tcb)
    {xs y2 : Tcb} (hks : σ2.kheap (specPtr sender) = some (.tcb xs))
    (hky : σ2.kheap (specPtr t) = some (.tcb y2)) (hfs : xs.tcbFault = none)
    (hcaps : grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
    (hal : ∀ rb, ipcBufOfA true y2 = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (h3 : ((), σ3) ∈ (doIpcTransfer (Z := Unit) (specPtr sender) none (0 : Badge) grant (specPtr t) σ2).1)
    (hD3 : RqDomPrio σ3)
    (h4 : ((), σ4) ∈ (setThreadState (Z := Unit) (specPtr t) .running σ3).1)
    (hrun : ∀ z, σ4.kheap (specPtr t) = some (.tcb z) → z.tcbState = .running)
    (hsuf4 : ∀ x p y k, σ4.kheap (specPtr t) = some (.tcb x) → x.tcbSchedContext = some p →
      σ4.kheap p = some (.schedContext y k) → scActive y = true → fl4RefillSufficient 0 (refillHd y) = true)
    (h5 : ((), σ5) ∈ (replyTailSpecA (specPtr t) none σ4).1) :
    IpcKeepA σ σ5 ∧ SInvXA σ5 m n ∧ SIdleA σ5 m n ∧ SchedValidA σ5 ∧ QSendA σ σ5 ∧ RepSubA σ σ5 ∧
      UFrA (BufBytesA (ipcBufOfA true y2)) σ σ5 ∧ σ5.kheap = σ4.kheap ∧
      σ5.machineState.underlyingMemory = σ4.machineState.underlyingMemory := by
  -- the idle thread
  have hidl : ∀ c < n, m.idleThreadOf c ≠ specPtr t := fun c hc e => by
    obtain ⟨x, hx, hs⟩ := hI.f3 c hc
    rw [e, hkt] at hx
    cases hx
    rw [hst] at hs
    cases hs
  have hti : specPtr t ≠ σ.idleThread := fun e => by
    obtain ⟨x, hx, hs⟩ := hinv.idleTcb
    rw [← e, hkt] at hx
    cases hx
    rw [hst] at hs
    cases hs
  have mid := replyLive_midA hPl sf hkt hst hinv hI hV hD hA h1 h2 hSt hSV htr hks hky hfs hcaps hal h3 h4
  obtain ⟨S14, F4a, B4⟩ := mid
  obtain ⟨S1, P1, hsc1, BK1⟩ := replyRemove_keepA (i := σ.idleThread) (t := specPtr t) rfl hI hti hkt h1
  have S2 : SIKA σ.idleThread (· = specPtr t) (· = specPtr t) false σ1 σ2 :=
    PresR.bind (eqPres_sikA (by unfold getTcbObjRef; exact threadGet_eqPres _ _))
      (fun o => refillCheck_sikA o) σ1 _ h2
  have S3 : SIKA σ.idleThread (· = specPtr t) (· = specPtr t) false σ2 σ3 :=
    doIpcTransfer_sikA hPl sf hSt hSV htr hks hky hfs hal none 0 grant hcaps σ2 rfl _ h3
  have S4 : SIKA σ.idleThread (· = specPtr t) (· = specPtr t) false σ3 σ4 :=
    setThreadState_sikA (i := σ.idleThread) (M := (· = specPtr t)) (N := (· = specPtr t)) (don := false) (specPtr t) rfl .running (fun c => by cases c) σ3 _ h4
  have S24 : SIKA σ.idleThread (· = specPtr t) (· = specPtr t) false σ1 σ4 := S2.trans (S3.trans S4)
  have hqs : ∀ y, y = specPtr t → ∀ d p, y ∉ σ.readyQueues d p := fun y e => e ▸ hnq
  have hN' : ∀ y, y = specPtr t → ∃ z, σ.kheap y = some (.tcb z) := fun y e => e ▸ ⟨xt, hkt⟩
  have hMrls : ∀ y, y = specPtr t → y ∉ σ.releaseQueue := fun y e hr => by
    obtain ⟨x, hx, hrn⟩ := hinv.rlsRun y hr
    rw [e, hkt] at hx; cases hx
    rw [hst] at hrn; cases hrn
  have BK4 : BindKA (specPtr t) σ σ4 := PreO.trans BK1 (BindKA.ofSik S24)
  have sinv : ∀ σ', SIKA σ.idleThread (· = specPtr t) (· = specPtr t) true σ σ' → σ'.kheap = σ4.kheap →
      SInvXA σ' m n := fun σ' R hk =>
    R.sinv hinv (fun c hc e => hidl c hc e) (fun e => hti e.symm) hqs
      (fun y e => ⟨e ▸ hcur, e ▸ hti, fun c hc a => hidl c hc (a.trans e), fun z hz => by
        rw [e, hk] at hz
        rw [hrun z hz]; rfl⟩) hN' hsw hMrls
      (fun _ u hu x x' hx hx' => by
        rw [hk] at hx'
        obtain ⟨x0, hx0, g⟩ := BK4 u x' hx'
        rw [hx] at hx0; cases hx0
        rcases g with g | g | g
        · exact absurd hu (hMrls u g)
        · exact Or.inl g.symm
        · exact Or.inr g)
      (hI.rdyA hinv)
      (fun p e x y hx hy hf => by
        obtain ⟨x0, hx0, g⟩ := R.tcbB hy
        rw [e, hkt] at hx0; cases hx0
        exact absurd (g.fault.trans hfr) hf)
  have sidle4 : SIdleA σ4 m n := S14.sidle hI (fun c hc e => hidl c hc e) (hI.rdyA hinv)
  -- the receiver's SC and handler at the tail
  obtain ⟨x4, hx4, g4⟩ := S14.tcbF hkt
  have link : ∀ p y k, x4.tcbSchedContext = some p → σ4.kheap p = some (.schedContext y k) →
      y.scTcb = some (specPtr t) := by
    intro p y4 k4 hp hy4
    obtain ⟨x1, hx1, -⟩ := S1.tcbF hkt
    have e4 : x4.tcbSchedContext = x1.tcbSchedContext := by
      obtain ⟨z, hz, e⟩ := S24.tcbScA hx1
      rw [hx4] at hz
      cases hz
      exact e
    obtain ⟨y1, hy1, g⟩ := S24.scB hy4
    have th : y4.scTcb = y1.scTcb := g.th.resolve_right fun a => by cases a.1
    rw [th]
    rcases hsc1 x1 p hx1 (e4 ▸ hp) with ⟨a, b⟩ | ⟨-, b⟩
    · obtain ⟨y0, k0, hy0, e0⟩ := b y1 k4 hy1
      rw [e0]
      exact hback p a y0 k0 hy0
    · exact b y1 k4 hy1
  -- the tail
  have tail : σ5.kheap = σ4.kheap ∧ σ5.idleThread = σ4.idleThread ∧ σ5.curTime = σ4.curTime ∧
      SInvXA σ5 m n ∧ SchedValidA σ5 ∧ QKeepA σ4 σ5 ∧ SchedFrameA σ4 σ5 := by
    have refl : σ5 = σ4 → _ := fun e => (show σ5.kheap = σ4.kheap ∧ σ5.idleThread = σ4.idleThread ∧
        σ5.curTime = σ4.curTime ∧ SInvXA σ5 m n ∧ SchedValidA σ5 ∧ QKeepA σ4 σ5 ∧ SchedFrameA σ4 σ5 by
      rw [e]
      exact ⟨rfl, rfl, rfl, sinv σ4 S14 rfl, F4a.1.toA F4a.2, QKeepA.refl _, PreO.refl _⟩)
    unfold replyTailSpecA at h5
    obtain ⟨⟨o, s1⟩, a1, h5⟩ := mem_bindA.1 h5
    unfold getTcbObjRef at a1
    obtain ⟨eo, es1⟩ := Prod.mk.inj (threadGet_valA Tcb.tcbSchedContext hx4 a1)
    rw [es1] at h5
    simp only at h5
    obtain ⟨⟨ts, s2⟩, a2, h5⟩ := mem_bindA.1 h5
    unfold getThreadState at a2
    obtain ⟨etst, es2⟩ := Prod.mk.inj (threadGet_valA Tcb.tcbState hx4 a2)
    rw [es2] at h5
    simp only at h5
    unfold NonDet.when at h5
    split_ifs at h5 with hg
    swap
    · exact refl (Prod.mk.inj (show ((), σ5) = ((), σ4) from h5)).2
    cases o with
    | none => exact absurd rfl hg.1
    | some p0 =>
      obtain ⟨⟨p, s3⟩, a3, h6⟩ := mem_bindA.1 h5
      have e3 : (p, s3) = (p0, σ4) := a3
      obtain ⟨e3a, e3b⟩ := Prod.mk.inj e3
      rw [e3a, e3b] at h6
      simp only at h6
      obtain ⟨⟨y, s4⟩, a4, h7⟩ := mem_bindA.1 h6
      have e4 : s4 = σ4 := (getSchedContext_eqPres p0 σ4 _ a4).symm
      obtain ⟨-, k, hk⟩ := getSchedContext_mem a4
      rw [e4] at h7
      simp only at h7
      obtain ⟨⟨now, s5⟩, a5, h8⟩ := mem_bindA.1 h7
      have e5 : s5 = σ4 := ((PresR.gets (R := @Eq (State Unit)) _) σ4 _ a5).symm
      have enow : now = σ4.curTime := (Prod.mk.inj (show (now, s5) = (σ4.curTime, σ4) from a5)).1
      rw [e5] at h8
      simp only at h8
      split_ifs at h8 with hr
      · have S5 : SIKA σ.idleThread (· = specPtr t) (· = specPtr t) false σ4 σ5 :=
          possibleSwitchTo_sikA (i := σ.idleThread) (M := (· = specPtr t)) (N := (· = specPtr t)) (don := false) (specPtr t) rfl σ4 _ h8
        have Q5 : QKeepA σ4 σ5 := (inferInstance : QInst (possibleSwitchTo (Z := Unit) (specPtr t))).pres σ4 _ h8
        have M5 : SchedFrameA σ4 σ5 := SPresInst.pres σ4 _ h8
        have hk5 : σ5.kheap = σ4.kheap := by
          obtain ⟨q, -⟩ := possibleSwitchTo_memA (specPtr t) h8
          have e : σ5 = _ := q.1
          rw [e]
        have fr := S5.frame
        refine ⟨hk5, by rw [fr], by rw [fr], sinv σ5 (S14.trans S5.up) hk5, ?_, Q5, M5⟩
        have F5 := possibleSwitchTo_fia' (specPtr t) (fun _ => True) (fun _ _ h => h) (fun _ _ h => h) σ4
          ⟨F4a, B4, trivial⟩ _ h8
        exact F5.1.1.toA F5.1.2
      · unfold replyLateSpecA at h8
        obtain ⟨⟨tc, s6⟩, a6, h9⟩ := mem_bindA.1 h8
        have e6 : (tc, s6) = (x4, σ4) := by
          have hg4 : getTcb (specPtr t) σ4 = some x4 := by simp [getTcb, readObject, hx4]
          have := a6
          unfold NonDet.getsThe at this
          rw [hg4] at this
          exact this
        obtain ⟨e6a, e6b⟩ := Prod.mk.inj e6
        rw [e6a, e6b] at h9
        simp only at h9
        rw [if_neg (fun hc => hto ⟨x4, p0, y, k, hx4, eo.symm, etst ▸ hg.2, hk, enow ▸ hr, hc.1, hc.2⟩)] at h9
        have hlink : y.scTcb = some (specPtr t) := link p0 y k eo.symm hk
        have PQ : PostQA (specPtr t) σ4 σ5 := postpone_postqA hk hlink h9
        have fr := PQ.frame
        have hk5 : σ5.kheap = σ4.kheap := by rw [fr]
        refine ⟨hk5, by rw [fr], by rw [fr], (sinv σ4 S14 rfl).postq PQ ⟨x4, hx4, etst ▸ hg.2⟩
          (postq_zcA (sinv σ4 S14 rfl) hx4 eo.symm hk (B4 x4 p0 hx4 eo.symm) hsuf4 (by rw [← enow]; exact hr)), ?_,
          (inferInstance : QInst (postpone (Z := Unit) p0)).pres σ4 _ h9, SPresInst.pres σ4 _ h9⟩
        have hD4 : RqDomPrio σ4 := by
          intro f d q z hz hm
          rw [setThreadState_rqA h4] at hm
          obtain ⟨z0, hz0, ed, ep⟩ := setThreadState_domA h4 hz
          have := hD3 f d q z0 hz0 hm
          exact ⟨this.1.trans ed, this.2.trans ep⟩
        have act : ActTcbA σ4 (specPtr t) := B4 x4 p0 hx4 eo.symm
        have P5 := postpone_fia p0 (fun _ => True) (fun _ _ _ _ _ => trivial) σ4
          ⟨F4a, hD4, trivial, fun z kz u hz hu => by
            rw [hk] at hz
            cases hz
            rw [hlink] at hu
            cases hu
            exact act, fun z kz u hz hu => by
            rw [hk] at hz
            cases hz
            rw [hlink] at hu
            cases hu
            exact Or.inl (by
              have : σ4.curThread = σ.curThread := by rw [S14.frame]
              rw [this]; exact Ne.symm hcur)⟩ _ h9
        exact P5.1.1.toA P5.1.2
  obtain ⟨hk5, hi5, ht5, sinv5, valid5, Q5, M5⟩ := tail
  have K : IpcKeepA σ σ5 := by
    have K4 := S14.ipcKeep
    exact ⟨fun p x h => by rw [hk5]; exact K4.tcb p x h, fun p y k h => by rw [hk5]; exact K4.scF p y k h,
      fun p y k h => K4.scB p y k (by rw [← hk5]; exact h)⟩
  refine ⟨K, sinv5, sidle4.congr hk5 hi5 (by rw [ht5]; exact BitVec.le_refl _), valid5, ?_, ?_, ?_, hk5, M5.2.2⟩
  · have Q1 : QKeepA σ σ1 := (inferInstance : QInst (replyRemove (Z := Unit) (specPtr t) (specPtr r))).pres σ _ h1
    have Q2 : QKeepA σ1 σ2 := by
      refine (show PresR QKeepA (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
        ifSporadicCurScTestRefillUnblockCheck) from ?_) σ1 _ h2
      unfold ifSporadicCurScTestRefillUnblockCheck; qpres
    have Q3 : QKeepA σ2 σ3 :=
      doIpcTransfer_any_qA hPl sf hSt hSV htr hks hky hal none 0 grant (Or.inl ⟨hfs, hcaps⟩) σ2 rfl _ h3
    have Q4 : QKeepA σ3 σ4 := (inferInstance : QInst (setThreadState (Z := Unit) (specPtr t) .running)).pres σ3 _ h4
    exact (Q1.trans (Q2.trans (Q3.trans (Q4.trans Q5)))).toSend
  · exact PreO.trans P1 (PreO.trans (RepSubA.of_sik S24) (RepSubA.of_kheap hk5))
  · have U1 : UFrA (BufBytesA (ipcBufOfA true y2)) σ σ1 := UFrA.of_fr (SPresInst.pres σ _ h1)
    have U2 : UFrA (BufBytesA (ipcBufOfA true y2)) σ1 σ2 := by
      refine UFrA.of_fr ((show SPresA (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
        ifSporadicCurScTestRefillUnblockCheck) from ?_) σ1 _ h2)
      exact SPresInst.pres
    have U3 : UFrA (BufBytesA (ipcBufOfA true y2)) σ2 σ3 :=
      doIpcTransfer_ufrA hPl sf hSt hSV htr hks hky hfs hal none 0 grant hcaps σ2 rfl _ h3
    exact PreO.trans U1 (PreO.trans U2 (PreO.trans U3 (PreO.trans (UFrA.of_fr (SPresInst.pres σ3 _ h4))
      (UFrA.of_fr M5))))

end

end

end Fl4ProofsA64.P3.Sched
