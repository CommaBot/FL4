/-
P3 (aarch64, A64-P3 Stage 3, T3 G4b / F8, delete hooks): **F8 across `reply_remove`** (second module of item 4, after
`P3/Stage3DelSchedValidA`).

`reply_remove caller r` unlinks `r` from its SC (`replyUnlinkSc`), donates that SC to `caller` when `caller` has none
(`schedContextDonate`, which unbinds the SC from its old owner), and unlinks `caller` (`replyUnlinkTcb`: `Inactive`).

Side hypothesis `RqDomPrio σ` (Architect-cleared form, ruling 00:56Z: a named in-module hypothesis, no record edit):
every ready-queue member sits in the queue of its own domain and priority. `tcbSchedDequeue` filters only that queue;
without the fact the SC's old owner could stay queued after its SC is removed. **Record source** (to be wired at the
entry glue; it is derivable, not a new premise): `SchedRestA` (`P3/JointA`) has `rqDom` (spec queues of other domains
are empty), `rq` (the domain-0 queue of priority `p` is `Z.Q (L.cpu s) p` mapped by `specPtr`) and `prio` (each TCB of
`Z.T` is a spec TCB with domain 0 and `(prioA t).val = x.tcbPriority.toNat`); `SchedCoreA.inQ` (`P3/ScCoreA`) gives
`prioA t = p` for every member `t` of `Q c p`. So a spec queue member `specPtr t` at `(d, p')` has `d = 0 =
x.tcbDomain` and `p' = x.tcbPriority`.

Nothing else is assumed: that `caller` has no SC (the donate guard) puts it out of the ready and release queues and
makes it not the current thread by F8 itself.

Pieces: `CellsEq` (the ready queues and every TCB cell kept) with a `PresR` calculus for the reads and the SC / reply
writes of the prefix; then the donate block as a Hoare triple.
-/
import Fl4ProofsA64.P3.Stage3DelSchedValidA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Classical

noncomputable section

/-- Every ready-queue member sits in the queue of its own domain and priority. -/
def RqDomPrio (σ : State Unit) : Prop :=
  ∀ f d p x, σ.kheap f = some (.tcb x) → f ∈ σ.readyQueues d p → d = x.tcbDomain ∧ p = x.tcbPriority

/-- The ready queues and every TCB cell are kept. -/
def CellsEq (σ σ' : State Unit) : Prop :=
  σ'.readyQueues = σ.readyQueues ∧ ∀ p x, σ.kheap p = some (.tcb x) ↔ σ'.kheap p = some (.tcb x)

instance : PreO CellsEq where
  refl _ := ⟨rfl, fun _ _ => Iff.rfl⟩
  trans h1 h2 := ⟨h2.1.trans h1.1, fun p x => (h1.2 p x).trans (h2.2 p x)⟩

theorem RqDomPrio.ofCells {σ σ' : State Unit} (h : RqDomPrio σ) (c : CellsEq σ σ') : RqDomPrio σ' :=
  fun f d p x hx hm => h f d p x ((c.2 f x).2 hx) (by rw [c.1] at hm; exact hm)

abbrev CPres {α : Type} (m : SMonad Unit α) : Prop := PresR CellsEq m

class CPresInst {α : Type} (m : SMonad Unit α) : Prop where
  pres : CPres m

instance {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} [hm : CPresInst m]
    [hf : ∀ a, CPresInst (f a)] : CPresInst (m >>= f) :=
  ⟨PresR.bind hm.pres fun a => (hf a).pres⟩
instance {α : Type} (a : α) : CPresInst (pure a : SMonad Unit α) := ⟨PresR.pure a⟩
instance {α : Type} (f : State Unit → α) : CPresInst (NonDet.gets f : SMonad Unit α) := ⟨PresR.gets f⟩
instance {α : Type} (f : State Unit → Option α) : CPresInst (NonDet.getsThe f : SMonad Unit α) :=
  ⟨PresR.getsThe f⟩
instance {α : Type} (o : Option α) : CPresInst (NonDet.assertOpt o : SMonad Unit α) := ⟨PresR.assertOpt o⟩
instance (P : Prop) : CPresInst (NonDet.assert P : SMonad Unit Unit) := ⟨PresR.assert P⟩
instance {α : Type} : CPresInst (NonDet.fail : SMonad Unit α) := ⟨PresR.fail⟩
instance {P : Prop} {d : Decidable P} {m : SMonad Unit Unit} [h : CPresInst m] :
    CPresInst (@NonDet.when (State Unit) P d m) := ⟨PresR.when h.pres⟩
instance {α : Type} {P : Prop} {d : Decidable P} {a b : SMonad Unit α} [ha : CPresInst a] [hb : CPresInst b] :
    CPresInst (@ite _ P d a b) := ⟨PresR.ite' ha.pres hb.pres⟩
instance {α β : Type} {f : α → β} {m : SMonad Unit α} [h : CPresInst m] : CPresInst (NonDet.liftM f m) :=
  ⟨PresR.bind h.pres fun a => PresR.pure (f a)⟩

macro "cpres" : tactic => `(tactic|
  repeat' (first
    | exact CPresInst.pres
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.ite' ?_ ?_
    | dsimp only
    | split))

/-- Replacing a non-TCB cell by a non-TCB object keeps the cells. -/
theorem cells_upd {σ : State Unit} {p : ObjRef} {ko o : KernelObject} (hp : σ.kheap p = some ko)
    (h1 : ∀ x, ko ≠ .tcb x) (h2 : ∀ x, o ≠ .tcb x) :
    CellsEq σ { σ with kheap := Function.update σ.kheap p (some o) } := by
  refine ⟨rfl, fun q x => ?_⟩
  by_cases e : q = p
  · subst e
    constructor
    · intro h; rw [hp] at h; exact absurd (Option.some.inj h) (h1 x)
    · intro h
      have : o = .tcb x := by simpa using h
      exact absurd this (h2 x)
  · simp [Function.update_of_ne e]

theorem setSimpleKo_cells {α : Type} [Nonempty α] (f : α → KernelObject) (hf : ∀ e, NSKo (f e)) (p : ObjRef)
    (e : α) : CPres (setSimpleKo (Z := Unit) f p e) := by
  intro σ r hr
  unfold setSimpleKo at hr
  obtain ⟨y1, hy1, h1⟩ := mem_bindA.1 hr
  have hy1' : y1 ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := hy1
  cases hk : σ.kheap p with
  | none => rw [hk] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some ko =>
    rw [hk] at hy1'
    have e1 : y1 = (ko, σ) := hy1'
    subst e1
    obtain ⟨y2, hy2, h2⟩ := mem_bindA.1 h1
    obtain ⟨hP2, rfl⟩ := hy2
    obtain ⟨y3, hy3, h3⟩ := mem_bindA.1 h2
    obtain ⟨hP3, rfl⟩ := hy3
    obtain ⟨ko', hko, hr2⟩ := setObject_memA h3
    have hns : NSKo ko := by
      unfold partialInv at hP3
      by_cases hu : ∃! y, f y = ko
      · obtain ⟨y, hy, _⟩ := hu
        rw [← hy]; exact hf y
      · rw [if_neg hu] at hP3; exact absurd rfl hP3
    rw [hr2]
    exact cells_upd hk hns.1 (hf e).1

theorem getSimpleKo_cells {α : Type} [Nonempty α] (f : α → KernelObject) (p : ObjRef) :
    CPres (getSimpleKo (Z := Unit) f p) := by
  unfold getSimpleKo
  refine PresR.bind (PresR.getsThe _) (fun kobj => ?_)
  refine PresR.bind (PresR.assert _) (fun _ => ?_)
  cases partialInv f kobj with
  | some e => exact PresR.pure e
  | none => exact PresR.fail

theorem updateSc_cells (p : ObjRef) (f : SchedContext → SchedContext) :
    CPres (updateSchedContext (Z := Unit) p f) := by
  intro σ r hr
  obtain ⟨y1, hy1, h⟩ := hr
  have hy1' : y1 ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := hy1
  cases hk : σ.kheap p with
  | none => rw [hk] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some ko =>
    rw [hk] at hy1'
    have e1 : y1 = (ko, σ) := hy1'
    subst e1
    cases ko with
    | schedContext sc n =>
      obtain ⟨ko', hko, hr2⟩ := setObject_memA h
      rw [hr2]
      exact cells_upd hk (fun x h => by cases h) (fun x h => by cases h)
    | _ => exact absurd h (Set.notMem_empty _)

instance (p : ObjRef) : CPresInst (getObject (Z := Unit) p) := ⟨by unfold getObject; exact PresR.getsThe _⟩
instance (p : ObjRef) : CPresInst (getSchedContext (Z := Unit) p) := ⟨by unfold getSchedContext; cpres⟩
instance (p : ObjRef) : CPresInst (getReply (Z := Unit) p) := ⟨getSimpleKo_cells _ p⟩
instance {α : Type} (f : Tcb → α) (t : ObjRef) : CPresInst (threadGet (Z := Unit) f t) :=
  ⟨by unfold threadGet; cpres⟩
instance (f : Tcb → Option ObjRef) (r : ObjRef) : CPresInst (getTcbObjRef (Z := Unit) f r) :=
  ⟨by unfold getTcbObjRef; cpres⟩
instance (p : ObjRef) (f : SchedContext → SchedContext) : CPresInst (updateSchedContext (Z := Unit) p f) :=
  ⟨updateSc_cells p f⟩
instance (r : ObjRef) (u : (Option ObjRef → Option ObjRef) → Reply → Reply) (v : Option ObjRef) :
    CPresInst (setReplyObjRef (Z := Unit) u r v) :=
  ⟨by
    unfold setReplyObjRef updateSkObjRef
    exact PresR.bind (getSimpleKo_cells _ _) fun _ => setSimpleKo_cells _ nsko_reply _ _⟩

instance {α β : Type} {f : α → β} {m : SMonad Unit α} [h : TPresInst m] : TPresInst (NonDet.liftM f m) :=
  ⟨PresR.bind h.pres fun a => PresR.pure (f a)⟩

theorem replyUnlinkSc_tpres (sc rp : ObjRef) : TPres (replyUnlinkSc (Z := Unit) sc rp) := by
  unfold replyUnlinkSc; tpres

theorem replyUnlinkSc_cpres (sc rp : ObjRef) : CPres (replyUnlinkSc (Z := Unit) sc rp) := by
  unfold replyUnlinkSc; cpres


/-! ## `FIX`: `FIA` with exempt threads

`FIX ea eb`: as `FIA`, but the act clause is waived when the current thread satisfies `ea`, and the blocked-SC clause is
waived for the threads satisfying `eb`. Both are transient states of `schedContextDonate` / `replyRemove`. -/

structure SVx (ea eb : ObjRef → Prop) (σ : State Unit) : Prop where
  rq : ∀ d p t, t ∈ σ.readyQueues d p → ActTcbA σ t ∧ t ∉ σ.releaseQueue
  act : σ.schedulerAction = .resumeCurThread → σ.curThread ≠ σ.idleThread → ¬ea σ.curThread →
    ActTcbA σ σ.curThread ∧ σ.curThread ∉ σ.releaseQueue
  blk : ∀ t x sc, σ.kheap t = some (.tcb x) → BlockedTsA x.tcbState = true → x.tcbSchedContext = some sc →
    ¬eb t → ScActiveAtA σ sc

def FIX (ea eb : ObjRef → Prop) (σ : State Unit) : Prop := SVx ea eb σ ∧ ∀ t ∈ σ.releaseQueue, ActTcbA σ t

theorem FIA.toX {σ : State Unit} (h : FIA σ) (ea eb : ObjRef → Prop) : FIX ea eb σ :=
  ⟨⟨h.1.rq, fun e1 e2 _ => h.1.act e1 e2, fun t x sc e1 e2 e3 _ => h.1.blk t x sc e1 e2 e3⟩, h.2⟩

theorem FIX.toA {σ : State Unit} (h : FIX (fun _ => False) (fun _ => False) σ) : FIA σ :=
  ⟨⟨h.1.rq, fun e1 e2 => h.1.act e1 e2 id, fun t x sc e1 e2 e3 => h.1.blk t x sc e1 e2 e3 id⟩, h.2⟩

/-- With the action not `resumeCurThread` (or the current thread idle), the act exemption is moot. -/
theorem FIX.actVac {σ : State Unit} {ea : ObjRef → Prop} {eb : ObjRef → Prop} (h : FIX ea eb σ)
    (hv : σ.schedulerAction ≠ .resumeCurThread) : FIX (fun _ => False) eb σ :=
  ⟨⟨h.1.rq, fun e1 => absurd e1 hv, h.1.blk⟩, h.2⟩

theorem FIX.updRq {σ : State Unit} {ea eb : ObjRef → Prop} (h : FIX ea eb σ) (f : Domain → Priority → List ObjRef)
    (hmem : ∀ d p t, t ∈ f d p → t ∈ σ.readyQueues d p ∨ (ActTcbA σ t ∧ t ∉ σ.releaseQueue)) :
    FIX ea eb { σ with readyQueues := f } := by
  refine ⟨⟨fun d p t hm => ?_, h.1.act, h.1.blk⟩, h.2⟩
  rcases hmem d p t hm with m | ⟨⟨x, sc, e, es, a⟩, n⟩
  · exact h.1.rq d p t m
  · exact ⟨⟨x, sc, e, es, a⟩, n⟩

theorem FIX.act' {σ : State Unit} {ea eb : ObjRef → Prop} (h : FIX ea eb σ) (a : SchedulerAction)
    (hv : a ≠ .resumeCurThread) : FIX (fun _ => False) eb { σ with schedulerAction := a } :=
  ⟨⟨h.1.rq, fun e1 => absurd e1 hv, h.1.blk⟩, h.2⟩

namespace HT

theorem setTcbQueueX {P : State Unit → Prop} {ea eb : ObjRef → Prop} (R : State Unit → Prop)
    (hR : ∀ σ f, R σ → R { σ with readyQueues := f }) (d : Domain) (p : Priority) (q : ReadyQueue)
    (h : ∀ σ, P σ → FIX ea eb σ ∧ R σ ∧ ∀ t ∈ q, t ∈ σ.readyQueues d p ∨ (ActTcbA σ t ∧ t ∉ σ.releaseQueue)) :
    HT P (Fl4SpecA64.setTcbQueue (Z := Unit) d p q) (fun _ σ => FIX ea eb σ ∧ R σ) := by
  unfold Fl4SpecA64.setTcbQueue
  refine HT.modify _ fun σ hσ => ?_
  obtain ⟨hI, hr, hq⟩ := h σ hσ
  refine ⟨hI.updRq _ fun d' p' t hm => ?_, hR σ _ hr⟩
  by_cases e : d' = d ∧ p' = p
  · rw [if_pos e] at hm
    rw [e.1, e.2]; exact hq t hm
  · rw [if_neg e] at hm; exact Or.inl hm

theorem enqX {ea eb : ObjRef → Prop} (t : ObjRef) (R : State Unit → Prop)
    (hR : ∀ σ f, R σ → R { σ with readyQueues := f }) :
    HT (fun σ => FIX ea eb σ ∧ R σ ∧ ActTcbA σ t ∧ t ∉ σ.releaseQueue)
      (tcbSchedAction (Z := Unit) tcbSchedEnqueue t) (fun _ σ => FIX ea eb σ ∧ R σ) := by
  unfold Fl4SpecA64.tcbSchedAction
  refine HT.bind (Q := fun _ σ => FIX ea eb σ ∧ R σ ∧ ActTcbA σ t ∧ t ∉ σ.releaseQueue)
    (HT.threadGet _ t fun σ hσ x hx => hσ) fun d => ?_
  refine HT.bind (Q := fun _ σ => FIX ea eb σ ∧ R σ ∧ ActTcbA σ t ∧ t ∉ σ.releaseQueue)
    (HT.threadGet _ t fun σ hσ x hx => hσ) fun p => ?_
  unfold Fl4SpecA64.getTcbQueue
  refine HT.bind (Q := fun q σ => (FIX ea eb σ ∧ R σ ∧ ActTcbA σ t ∧ t ∉ σ.releaseQueue) ∧ q = σ.readyQueues d p)
    (HT.bind (Q := fun qs σ => (FIX ea eb σ ∧ R σ ∧ ActTcbA σ t ∧ t ∉ σ.releaseQueue) ∧ qs = σ.readyQueues)
      (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun qs =>
      HT.pure _ fun σ hσ => ⟨hσ.1, by rw [hσ.2]⟩) fun queue => ?_
  refine HT.bind (Q := fun q' σ => (FIX ea eb σ ∧ R σ ∧ ActTcbA σ t ∧ t ∉ σ.releaseQueue) ∧
      queue = σ.readyQueues d p ∧ q' = tcbSchedEnqueue t queue)
    (HT.pure _ fun σ hσ => ⟨hσ.1, hσ.2, rfl⟩) fun queue' => ?_
  refine HT.setTcbQueueX R hR d p queue' fun σ hσ => ?_
  obtain ⟨hP, hq, hq'⟩ := hσ
  refine ⟨hP.1, hP.2.1, fun t' ht' => ?_⟩
  rw [hq'] at ht'
  unfold tcbSchedEnqueue at ht'
  by_cases hm : t ∉ queue
  · rw [if_pos hm] at ht'
    rcases List.mem_cons.1 ht' with e | m
    · subst e; exact Or.inr hP.2.2
    · rw [hq] at m; exact Or.inl m
  · rw [if_neg hm] at ht'; rw [hq] at ht'; exact Or.inl ht'

end HT


/-! ## The detach block of `schedContextDonate` -/

def NoQ (t : ObjRef) (σ : State Unit) : Prop := ∀ d p, t ∉ σ.readyQueues d p

theorem actTcb_ne {σ : State Unit} {p : ObjRef} {x x' : Tcb} {u : ObjRef} (hx : σ.kheap p = some (.tcb x))
    (hne : u ≠ p) (h : ActTcbA σ u) :
    ActTcbA { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } u := by
  obtain ⟨z, sc, e, es, y, k, ey, ea⟩ := h
  have hne' : sc ≠ p := fun h => by subst h; rw [hx] at ey; cases ey
  exact ⟨z, sc, by simp [Function.update_of_ne hne, e], es, y, k, by simp [Function.update_of_ne hne', ey], ea⟩

/-- Dequeue: the thread leaves every ready queue (it sat only in its own one). -/
theorem deqD (t : ObjRef) (R : State Unit → Prop) (hR : ∀ σ f, R σ → R { σ with readyQueues := f }) :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ R σ) (tcbSchedAction (Z := Unit) tcbSchedDequeue t)
      (fun _ σ => FIA σ ∧ R σ ∧ NoQ t σ) := by
  unfold Fl4SpecA64.tcbSchedAction
  refine HT.bind (Q := fun d σ => (FIA σ ∧ RqDomPrio σ ∧ R σ) ∧ ∃ x, σ.kheap t = some (.tcb x) ∧ d = x.tcbDomain)
    (HT.threadGet _ t fun σ hσ x hx => ⟨hσ, x, hx, rfl⟩) fun d => ?_
  refine HT.bind (Q := fun p σ => (FIA σ ∧ RqDomPrio σ ∧ R σ) ∧
      ∃ x, σ.kheap t = some (.tcb x) ∧ d = x.tcbDomain ∧ p = x.tcbPriority)
    (HT.threadGet _ t fun σ hσ x hx => ?_) fun p => ?_
  · obtain ⟨hP, x0, e0, hd⟩ := hσ
    rw [hx] at e0
    have : x = x0 := KernelObject.tcb.inj (Option.some.inj e0)
    subst this
    exact ⟨hP, x, hx, hd, rfl⟩
  unfold Fl4SpecA64.getTcbQueue
  refine HT.bind (Q := fun q σ => ((FIA σ ∧ RqDomPrio σ ∧ R σ) ∧
      ∃ x, σ.kheap t = some (.tcb x) ∧ d = x.tcbDomain ∧ p = x.tcbPriority) ∧ q = σ.readyQueues d p)
    (HT.bind (Q := fun qs σ => ((FIA σ ∧ RqDomPrio σ ∧ R σ) ∧
      ∃ x, σ.kheap t = some (.tcb x) ∧ d = x.tcbDomain ∧ p = x.tcbPriority) ∧ qs = σ.readyQueues)
      (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun qs =>
      HT.pure _ fun σ hσ => ⟨hσ.1, by rw [hσ.2]⟩) fun queue => ?_
  refine HT.bind (Q := fun q' σ => (((FIA σ ∧ RqDomPrio σ ∧ R σ) ∧
      ∃ x, σ.kheap t = some (.tcb x) ∧ d = x.tcbDomain ∧ p = x.tcbPriority) ∧ queue = σ.readyQueues d p) ∧
      q' = tcbSchedDequeue t queue)
    (HT.pure _ fun σ hσ => ⟨hσ, rfl⟩) fun queue' => ?_
  unfold Fl4SpecA64.setTcbQueue
  refine HT.modify _ fun σ hσ => ?_
  obtain ⟨⟨⟨⟨hI, hD, hRR⟩, x, ex, hd, hp⟩, hq⟩, hq'⟩ := hσ
  have hmem : ∀ d' p' t', t' ∈ (fun d' p' => if d' = d ∧ p' = p then queue' else σ.readyQueues d' p') d' p' →
      t' ∈ σ.readyQueues d' p' ∨ (ActTcbA σ t' ∧ t' ∉ σ.releaseQueue) := by
    intro d' p' t' hm
    dsimp only at hm
    by_cases e : d' = d ∧ p' = p
    · rw [if_pos e] at hm
      rw [hq'] at hm
      left; rw [e.1, e.2, ← hq]; exact (List.mem_filter.1 hm).1
    · rw [if_neg e] at hm; exact Or.inl hm
  refine ⟨hI.updRq _ hmem, hR σ _ hRR, fun d' p' hm => ?_⟩
  dsimp only at hm
  by_cases e : d' = d ∧ p' = p
  · rw [if_pos e] at hm
    rw [hq'] at hm
    exact (by simpa using (List.mem_filter.1 hm).2 : False)
  · rw [if_neg e] at hm
    obtain ⟨a, b⟩ := hD t d' p' x ex hm
    exact e ⟨a.trans hd.symm, b.trans hp.symm⟩

/-- Release-queue removal: the thread leaves the release queue. -/
theorem relRemoveD (t : ObjRef) (R : State Unit → Prop) (hr : ∀ σ f, R σ → R { σ with releaseQueue := f })
    (hp : ∀ σ b, R σ → R { σ with reprogramTimer := b }) :
    HT (fun σ => FIA σ ∧ R σ) (tcbReleaseRemove (Z := Unit) t) (fun _ σ => FIA σ ∧ R σ ∧ t ∉ σ.releaseQueue) := by
  unfold Fl4SpecA64.tcbReleaseRemove
  refine HT.bind (Q := fun qs σ => (FIA σ ∧ R σ) ∧ qs = σ.releaseQueue) (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun qs => ?_
  refine HT.bind (Q := fun _ σ => (FIA σ ∧ R σ) ∧ qs = σ.releaseQueue)
    (HT.when (fun _ => HT.modify _ fun σ hσ =>
      ⟨⟨hσ.1.1.ofSame rfl rfl rfl rfl rfl rfl rfl, hp σ true hσ.1.2⟩, hσ.2⟩) (fun _ σ hσ => hσ)) fun _ => ?_
  refine HT.bind (Q := fun qs' σ => (FIA σ ∧ R σ) ∧ qs = σ.releaseQueue ∧ qs' = tcbSchedDequeue t qs)
    (HT.pure _ fun σ hσ => ⟨hσ.1, hσ.2, rfl⟩) fun qs' => ?_
  refine HT.modify _ fun σ hσ => ?_
  obtain ⟨⟨hI, hR⟩, hq, hq'⟩ := hσ
  refine ⟨hI.ofRelSub rfl rfl (fun t' ht' => ?_) rfl rfl rfl rfl, hr σ _ hR, fun hm => ?_⟩
  · have ht'' : t' ∈ qs' := ht'
    rw [hq'] at ht''
    rw [← hq]
    exact (List.mem_filter.1 ht'').1
  · have hm' : t ∈ qs' := hm
    rw [hq'] at hm'
    exact (by simpa using (List.mem_filter.1 hm').2 : False)


/-! ## `FIX`-states of the donate block -/

theorem FIX.ofScNone {σ : State Unit} {p : ObjRef} {x x' : Tcb} (h : FIA σ) (hx : σ.kheap p = some (.tcb x))
    (hq : NoQ p σ) (hr : p ∉ σ.releaseQueue) (h1 : x'.tcbSchedContext = none) :
    FIX (fun u => u = p) (fun _ => False) { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } := by
  have scK : ∀ q y k, σ.kheap q = some (.schedContext y k) →
      Function.update σ.kheap p (some (.tcb x')) q = some (.schedContext y k) := fun q y k e => by
    by_cases hq : q = p
    · subst hq; rw [hx] at e; cases e
    · simpa [Function.update_of_ne hq] using e
  have actT : ∀ u, u ≠ p → ActTcbA σ u → ActTcbA { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } u :=
    fun u hu a => actTcb_ne hx hu a
  refine ⟨⟨fun d p' u hm => ?_, fun e1 e2 hn => ?_, fun u z sc e1 e2 e3 _ => ?_⟩, fun u hu => ?_⟩
  · obtain ⟨a, n⟩ := h.1.rq d p' u hm
    have hup : u ≠ p := fun e => hq d p' (e ▸ hm)
    exact ⟨actT u hup a, n⟩
  · obtain ⟨a, n⟩ := h.1.act e1 e2
    exact ⟨actT _ hn a, n⟩
  · by_cases hq' : u = p
    · subst hq'
      have hz : x' = z := by simpa using e1
      subst hz
      rw [h1] at e3; cases e3
    · obtain ⟨y, k, ey, ea⟩ := h.1.blk u z sc (by simpa [Function.update_of_ne hq'] using e1) e2 e3
      exact ⟨y, k, scK sc y k ey, ea⟩
  · have hup : u ≠ p := fun e => hr (e ▸ hu)
    exact actT u hup (h.2 u hu)

theorem FIX.toA' {σ : State Unit} {t : ObjRef} (h : FIX (fun u => u = t) (fun _ => False) σ)
    (hne : σ.curThread ≠ t) : FIA σ :=
  ⟨⟨h.1.rq, fun e1 e2 => h.1.act e1 e2 hne, fun t x sc e1 e2 e3 => h.1.blk t x sc e1 e2 e3 id⟩, h.2⟩

theorem setScNoneD (t : ObjRef) (R : State Unit → Prop)
    (hS : ∀ σ x x', σ.kheap t = some (.tcb x) → x'.tcbSchedContext = none → x'.tcbState = x.tcbState → R σ →
      R { σ with kheap := Function.update σ.kheap t (some (.tcb x')) }) :
    HT (fun σ => FIA σ ∧ R σ ∧ NoQ t σ ∧ t ∉ σ.releaseQueue)
      (setTcbObjRef tcbSchedContextUpdate t none)
      (fun _ σ => FIX (fun u => u = t) (fun _ => False) σ ∧ R σ) := by
  show HT _ (threadSet (Z := Unit) (tcbSchedContextUpdate fun _ => none) t) _
  unfold Fl4SpecA64.threadSet
  intro σ hσ r hr
  obtain ⟨y1, hy1, h⟩ := mem_bindA.1 hr
  change y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 at hy1
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy1; exact absurd hy1 (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1
    have e1 : y1 = (x, σ) := hy1
    subst e1
    obtain ⟨ko, hko, hr2⟩ := setObject_memA h
    rw [hr2]
    have hx := getTcb_kheapA hg
    exact ⟨FIX.ofScNone hσ.1 hx hσ.2.2.1 hσ.2.2.2 (x' := tcbSchedContextUpdate (fun _ => none) x) rfl,
      hS σ x _ hx rfl rfl hσ.2.1⟩

theorem reschedX (ea eb : ObjRef → Prop) (R : State Unit → Prop) (hq : ∀ σ f, R σ → R { σ with readyQueues := f })
    (ha : ∀ σ a, R σ → R { σ with schedulerAction := a }) :
    HT (fun σ => FIX ea eb σ ∧ R σ) (rescheduleRequired (Z := Unit))
      (fun _ σ => FIX (fun _ => False) eb σ ∧ R σ) := by
  unfold Fl4SpecA64.rescheduleRequired
  refine HT.bind (Q := fun a σ => (FIX ea eb σ ∧ R σ) ∧ a = σ.schedulerAction) (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩)
    fun action => ?_
  have fin : HT (fun σ => FIX ea eb σ ∧ R σ) (setSchedulerAction (Z := Unit) .chooseNewThread)
      (fun _ σ => FIX (fun _ => False) eb σ ∧ R σ) := by
    unfold Fl4SpecA64.setSchedulerAction
    exact HT.modify _ fun σ hσ => ⟨hσ.1.act' _ (by intro e; cases e), ha σ _ hσ.2⟩
  cases action with
  | switchThread t =>
    dsimp only
    refine HT.bind (Q := fun b σ => (FIX ea eb σ ∧ R σ) ∧ b = schedulable t σ)
      (HT.gets _ fun σ hσ => ⟨hσ.1, rfl⟩) fun sched => ?_
    refine HT.bind (Q := fun _ σ => FIX ea eb σ ∧ R σ) ?_ fun _ => fin
    refine HT.when (fun hs => ?_) (fun _ σ hσ => hσ.1)
    refine HT.mono (P := fun σ => (FIX ea eb σ ∧ R σ) ∧ schedulable t σ = true) ?_
      (fun σ hσ => ⟨hσ.1, by rw [← hσ.2]; exact hs⟩) (fun _ _ h => h)
    refine HT.bind (Q := fun _ σ => (FIX ea eb σ ∧ R σ) ∧ schedulable t σ = true)
      (HT.threadGet _ t fun σ hσ x hx => hσ) fun scOpt => ?_
    refine HT.bind (Q := fun _ σ => (FIX ea eb σ ∧ R σ) ∧ schedulable t σ = true)
      (HT.assertOpt _ fun a _ σ hσ => hσ) fun scp => ?_
    refine HT.bind (Q := fun _ σ => (FIX ea eb σ ∧ R σ) ∧ schedulable t σ = true)
      (HT.getsThe _ fun σ hσ a _ => hσ) fun suf => ?_
    refine HT.bind (Q := fun _ σ => (FIX ea eb σ ∧ R σ) ∧ schedulable t σ = true)
      (HT.getsThe _ fun σ hσ a _ => hσ) fun rdy => ?_
    refine HT.bind (Q := fun _ σ => (FIX ea eb σ ∧ R σ) ∧ schedulable t σ = true)
      (HT.assert fun _ σ hσ => hσ) fun _ => ?_
    refine HT.mono (HT.enqX (ea := ea) (eb := eb) t R hq) (fun σ hσ => ?_) (fun _ _ h => h)
    obtain ⟨a, n, -⟩ := schedulable_actA hσ.2
    exact ⟨hσ.1.1, hσ.1.2, a, n⟩
  | resumeCurThread =>
    dsimp only
    exact HT.mono fin (fun σ hσ => hσ.1) (fun _ _ h => h)
  | chooseNewThread =>
    dsimp only
    exact HT.mono fin (fun σ hσ => hσ.1) (fun _ _ h => h)

theorem testRescheduleD (t : ObjRef) (R : State Unit → Prop) (hq : ∀ σ f, R σ → R { σ with readyQueues := f })
    (ha : ∀ σ a, R σ → R { σ with schedulerAction := a }) :
    HT (fun σ => FIX (fun u => u = t) (fun _ => False) σ ∧ R σ) (testReschedule (Z := Unit) t)
      (fun _ σ => FIA σ ∧ R σ) := by
  unfold Fl4SpecA64.testReschedule
  refine HT.bind (Q := fun cur σ => (FIX (fun u => u = t) (fun _ => False) σ ∧ R σ) ∧ cur = σ.curThread)
    (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun cur => ?_
  refine HT.bind (Q := fun a σ => ((FIX (fun u => u = t) (fun _ => False) σ ∧ R σ) ∧ cur = σ.curThread) ∧
      a = σ.schedulerAction) (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun action => ?_
  refine HT.bind (Q := fun _ σ => (FIX (fun u => u = t) (fun _ => False) σ ∧ R σ) ∧ cur = σ.curThread)
    (HT.pure _ fun σ hσ => hσ.1) fun flag => ?_
  refine HT.when (fun hc => ?_) (fun hn σ hσ => ?_)
  · exact HT.mono (reschedX (fun u => u = t) (fun _ => False) R hq ha) (fun σ hσ => hσ.1)
      (fun _ σ h => ⟨h.1.toA, h.2⟩)
  · have hne : σ.curThread ≠ t := fun e => hn (Or.inl (by rw [hσ.2, e]))
    exact ⟨hσ.1.1.toA' hne, hσ.1.2⟩

/-- **The detach block of `schedContextDonate`** keeps `FIA`: dequeue, release-remove, SC := none, `testReschedule`. -/
theorem detach_fia (t : ObjRef) (R : State Unit → Prop)
    (hK : ∀ σ σ', σ'.kheap = σ.kheap → σ'.idleThread = σ.idleThread → R σ → R σ')
    (hS : ∀ σ x x', σ.kheap t = some (.tcb x) → x'.tcbSchedContext = none → x'.tcbState = x.tcbState → R σ →
      R { σ with kheap := Function.update σ.kheap t (some (.tcb x')) }) :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ R σ)
      (do tcbSchedAction (Z := Unit) tcbSchedDequeue t
          tcbReleaseRemove t
          setTcbObjRef tcbSchedContextUpdate t none
          testReschedule t)
      (fun _ σ => FIA σ ∧ R σ) := by
  refine HT.bind (Q := fun _ σ => FIA σ ∧ R σ ∧ NoQ t σ) (deqD t R fun σ f h => hK σ _ rfl rfl h) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ (R σ ∧ NoQ t σ) ∧ t ∉ σ.releaseQueue)
    (HT.mono (relRemoveD t (fun σ => R σ ∧ NoQ t σ) (fun σ f h => ⟨hK σ _ rfl rfl h.1, h.2⟩)
      (fun σ b h => ⟨hK σ _ rfl rfl h.1, h.2⟩)) (fun σ h => ⟨h.1, h.2.1, h.2.2⟩)
      (fun _ σ h => ⟨h.1, h.2.1, h.2.2⟩)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIX (fun u => u = t) (fun _ => False) σ ∧ R σ)
    (HT.mono (setScNoneD t R hS) (fun σ h => ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩) (fun _ _ h => h)) fun _ => ?_
  exact testRescheduleD t R (fun σ f h => hK σ _ rfl rfl h) (fun σ a h => hK σ _ rfl rfl h)


/-! ## The rebind to the caller and `replyUnlinkTcb` from the `FIX` state -/

theorem FIX.ofTKeep {σ σ' : State Unit} {ea eb : ObjRef → Prop} (h : FIX ea eb σ) (k : TKeepA σ σ') :
    FIX ea eb σ' := by
  obtain ⟨kc, kr, kq, ki, ka, kb, kf, ks, kcs⟩ := k
  have act : ∀ p, ScActiveAtA σ p → ScActiveAtA σ' p := fun p ⟨y, k, e, a⟩ => by
    obtain ⟨y', e', a'⟩ := ks p y k e
    exact ⟨y', k, e', a'.trans a⟩
  have actT : ∀ t, ActTcbA σ t → ActTcbA σ' t := fun t ⟨x, sc, e, es, a⟩ => by
    obtain ⟨x', e', sc'⟩ := kf t x e
    exact ⟨x', sc, e', sc'.trans es, act sc a⟩
  refine ⟨⟨fun d p t hm => ?_, fun e1 e2 hn => ?_, fun t x sc e1 e2 e3 hne => ?_⟩, fun t ht => ?_⟩
  · rw [kq] at hm
    obtain ⟨a, n⟩ := h.1.rq d p t hm
    exact ⟨actT t a, by rw [kr]; exact n⟩
  · rw [ka] at e1
    rw [kc, ki] at e2
    rw [kc] at hn
    obtain ⟨a, n⟩ := h.1.act e1 e2 hn
    rw [kc]
    exact ⟨actT _ a, by rw [kr]; exact n⟩
  · obtain ⟨x0, e0, sc0, st0⟩ := kb t x e1
    exact act sc (h.1.blk t x0 sc e0 (by rw [← st0]; exact e2) (by rw [← sc0]; exact e3) hne)
  · rw [kr] at ht
    exact actT t (h.2 t ht)

theorem HT.ofTPresX {α : Type} {m : SMonad Unit α} (h : TPres m) (ea eb : ObjRef → Prop) :
    HT (fun σ => FIX ea eb σ) m (fun _ σ => FIX ea eb σ) :=
  fun σ hσ r hr => hσ.ofTKeep (h σ r hr)

theorem HT.ofTC {α : Type} {m : SMonad Unit α} (h1 : TPres m) (h2 : CPres m) (R : State Unit → Prop)
    (hR : ∀ σ σ', TKeepA σ σ' → R σ → R σ') :
    HT (fun σ => FIA σ ∧ R σ ∧ RqDomPrio σ) m (fun _ σ => FIA σ ∧ R σ ∧ RqDomPrio σ) :=
  fun σ hσ r hr => ⟨hσ.1.ofTKeep (h1 σ r hr), hR _ _ (h1 σ r hr) hσ.2.1, hσ.2.2.ofCells (h2 σ r hr)⟩

/-- The thread's TCB (if any) has the SC `v`. -/
def ScIs (c : ObjRef) (v : Option ObjRef) (σ : State Unit) : Prop :=
  ∀ x, σ.kheap c = some (.tcb x) → x.tcbSchedContext = v

theorem ScIs.ofTKeep {c : ObjRef} {v : Option ObjRef} {σ σ' : State Unit} (h : ScIs c v σ) (k : TKeepA σ σ') :
    ScIs c v σ' := by
  intro x hx
  obtain ⟨x0, e0, sc0, -⟩ := k.2.2.2.2.2.1 c x hx
  exact sc0.trans (h x0 e0)

theorem ne_of_act {σ : State Unit} {p u : ObjRef} {x : Tcb} (hx : σ.kheap p = some (.tcb x))
    (hno : x.tcbSchedContext = none) (h : ActTcbA σ u) : u ≠ p := by
  obtain ⟨z, sc, e, es, -⟩ := h
  intro hu; subst hu
  rw [hx] at e
  have : x = z := KernelObject.tcb.inj (Option.some.inj e)
  subst this
  rw [hno] at es; cases es

theorem FIX.ofScSome {σ : State Unit} {p : ObjRef} {x x' : Tcb} {sc0 : ObjRef} (h : FIA σ)
    (hx : σ.kheap p = some (.tcb x)) (hno : x.tcbSchedContext = none) (h1 : x'.tcbSchedContext = some sc0) :
    FIX (fun _ => False) (fun u => u = p) { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } := by
  have scK : ∀ q y k, σ.kheap q = some (.schedContext y k) →
      Function.update σ.kheap p (some (.tcb x')) q = some (.schedContext y k) := fun q y k e => by
    by_cases hq : q = p
    · subst hq; rw [hx] at e; cases e
    · simpa [Function.update_of_ne hq] using e
  refine ⟨⟨fun d p' u hm => ?_, fun e1 e2 _ => ?_, fun u z sc e1 e2 e3 hne => ?_⟩, fun u hu => ?_⟩
  · obtain ⟨a, n⟩ := h.1.rq d p' u hm
    exact ⟨actTcb_ne hx (ne_of_act hx hno a) a, n⟩
  · obtain ⟨a, n⟩ := h.1.act e1 e2
    exact ⟨actTcb_ne hx (ne_of_act hx hno a) a, n⟩
  · obtain ⟨y, k, ey, ea⟩ := h.1.blk u z sc (by simpa [Function.update_of_ne hne] using e1) e2 e3
    exact ⟨y, k, scK sc y k ey, ea⟩
  · exact actTcb_ne hx (ne_of_act hx hno (h.2 u hu)) (h.2 u hu)

theorem rebindD (c scPtr : ObjRef) :
    HT (fun σ => FIA σ ∧ ScIs c none σ) (setTcbObjRef tcbSchedContextUpdate c (some scPtr))
      (fun _ σ => FIX (fun _ => False) (fun u => u = c) σ) := by
  show HT _ (threadSet (Z := Unit) (tcbSchedContextUpdate fun _ => some scPtr) c) _
  unfold Fl4SpecA64.threadSet
  intro σ hσ r hr
  obtain ⟨y1, hy1, h⟩ := mem_bindA.1 hr
  change y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) c σ) σ).1 at hy1
  cases hg : getTcb (Z := Unit) c σ with
  | none => rw [hg] at hy1; exact absurd hy1 (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1
    have e1 : y1 = (x, σ) := hy1
    subst e1
    obtain ⟨ko, hko, hr2⟩ := setObject_memA h
    rw [hr2]
    have hx := getTcb_kheapA hg
    exact FIX.ofScSome hσ.1 hx (hσ.2 x hx) (x' := tcbSchedContextUpdate (fun _ => some scPtr) x) rfl

theorem FIX.ofTcbUpd' {σ : State Unit} {p : ObjRef} {x x' : Tcb}
    (h : FIX (fun _ => False) (fun u => u = p) σ) (hx : σ.kheap p = some (.tcb x))
    (h1 : x'.tcbSchedContext = x.tcbSchedContext) (h2 : BlockedTsA x'.tcbState = false) :
    FIA { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } := by
  have scK : ∀ q y k, σ.kheap q = some (.schedContext y k) →
      Function.update σ.kheap p (some (.tcb x')) q = some (.schedContext y k) := fun q y k e => by
    by_cases hq : q = p
    · subst hq; rw [hx] at e; cases e
    · simpa [Function.update_of_ne hq] using e
  have act : ∀ q, ScActiveAtA σ q → ScActiveAtA { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } q :=
    fun q ⟨y, k, e, a⟩ => ⟨y, k, scK q y k e, a⟩
  have actT : ∀ t, ActTcbA σ t → ActTcbA { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } t :=
    fun t a => by
      obtain ⟨z, sc, e, es, a⟩ := a
      by_cases hq : t = p
      · subst hq
        rw [hx] at e
        have hz : x = z := KernelObject.tcb.inj (Option.some.inj e)
        subst hz
        exact ⟨x', sc, by simp, h1.trans es, act sc a⟩
      · exact ⟨z, sc, by simpa [Function.update_of_ne hq] using e, es, act sc a⟩
  refine ⟨⟨fun d p' t hm => ?_, fun e1 e2 => ?_, fun t z sc e1 e2 e3 => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨a, n⟩ := h.1.rq d p' t hm
    exact ⟨actT t a, n⟩
  · obtain ⟨a, n⟩ := h.1.act e1 e2 id
    exact ⟨actT _ a, n⟩
  · by_cases hq : t = p
    · subst hq
      have hz : x' = z := by simpa using e1
      subst hz
      rw [h2] at e2; cases e2
    · exact act sc (h.1.blk t z sc (by simpa [Function.update_of_ne hq] using e1) e2 e3 hq)
  · exact actT t (h.2 t ht)

theorem setThreadStateX (r : ObjRef) (ts : ThreadState) (hts : BlockedTsA ts = false) :
    HT (fun σ => FIX (fun _ => False) (fun u => u = r) σ) (setThreadState (Z := Unit) r ts) (fun _ σ => FIA σ) := by
  unfold Fl4SpecA64.setThreadState Fl4SpecA64.setThreadStateAct
  refine HT.bind (Q := fun _ σ => FIA σ) ?_ fun _ => ?_
  · intro σ hσ r' hr
    unfold Fl4SpecA64.threadSet at hr
    obtain ⟨y1, hy1, h⟩ := mem_bindA.1 hr
    change y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) r σ) σ).1 at hy1
    cases hg : getTcb (Z := Unit) r σ with
    | none => rw [hg] at hy1; exact absurd hy1 (Set.notMem_empty _)
    | some x =>
      rw [hg] at hy1
      have e1 : y1 = (x, σ) := hy1
      subst e1
      obtain ⟨ko, hko, hr2⟩ := setObject_memA h
      rw [hr2]
      exact FIX.ofTcbUpd' hσ (getTcb_kheapA hg) (x' := { x with tcbState := ts }) rfl hts
  · refine HT.bind (Q := fun _ σ => FIA σ) (HT.gets _ fun σ hσ => hσ) fun cur => ?_
    refine HT.bind (Q := fun _ σ => FIA σ) (HT.gets _ fun σ hσ => hσ) fun act => ?_
    refine HT.bind (Q := fun _ σ => FIA σ) (HT.gets _ fun σ hσ => hσ) fun sched => ?_
    exact HT.when (fun _ => HT.mono (HT.setAct .chooseNewThread (by intro e; cases e) (fun _ => True)
      (fun _ _ _ => trivial)) (fun σ h => ⟨h, trivial⟩) (fun _ _ h => h.1)) (fun _ σ hσ => hσ)

/-- `replyUnlinkTcb` from the `FIX` state (the caller's blocked-SC clause waived) ends in `FIA`. -/
theorem replyUnlinkTcbX (t r : ObjRef) :
    HT (fun σ => FIX (fun _ => False) (fun u => u = t) σ) (replyUnlinkTcb (Z := Unit) t r) (fun _ σ => FIA σ) := by
  unfold replyUnlinkTcb
  have tp : ∀ {β : Type} {m : SMonad Unit β}, TPres m →
      HT (fun σ => FIX (fun _ => False) (fun u => u = t) σ) m
        (fun _ σ => FIX (fun _ => False) (fun u => u = t) σ) := fun h => HT.ofTPresX h _ _
  refine HT.bind (Q := fun _ σ => FIX (fun _ => False) (fun u => u = t) σ) (tp (by tpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIX (fun _ => False) (fun u => u = t) σ) (tp (by tpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIX (fun _ => False) (fun u => u = t) σ) (tp (by tpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIX (fun _ => False) (fun u => u = t) σ) (tp (by tpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIX (fun _ => False) (fun u => u = t) σ) (tp (by tpres)) fun _ => ?_
  exact setThreadStateX t .inactive rfl


/-! ## `schedContextDonate` and `replyRemove` -/

/-! ## The general donate (frame `R`, owner-less SC) -/

/-- A frame predicate for the transient SC moves: closed under `TKeepA`, heap-equal updates and state-keeping TCB
replacement. -/
structure TFrame (R : State Unit → Prop) : Prop where
  keep : ∀ σ σ', TKeepA σ σ' → R σ → R σ'
  kh : ∀ σ σ', σ'.kheap = σ.kheap → σ'.idleThread = σ.idleThread → R σ → R σ'
  repl : ∀ σ p x x', σ.kheap p = some (.tcb x) → x'.tcbState = x.tcbState → R σ →
    R { σ with kheap := Function.update σ.kheap p (some (.tcb x')) }

/-- The thread's TCB, if any, is in the state `ts`. -/
def StIs (c : ObjRef) (ts : ThreadState) (σ : State Unit) : Prop :=
  ∀ x, σ.kheap c = some (.tcb x) → x.tcbState = ts

theorem StIs.frame (c : ObjRef) (ts : ThreadState) : TFrame (StIs c ts) :=
  ⟨fun σ σ' k h x hx => by
    obtain ⟨x0, e0, -, st0⟩ := k.2.2.2.2.2.1 c x hx
    exact st0.trans (h x0 e0),
   fun σ σ' hk _ h x hx => h x (by rw [hk] at hx; exact hx),
   fun σ p x x' hx hst h y hy => by
    by_cases e : c = p
    · subst e
      have : x' = y := by simpa using hy
      subst this
      exact hst.trans (h x hx)
    · exact h y (by simpa [Function.update_of_ne e] using hy)⟩

def DonOK (scPtr : ObjRef) (σ : State Unit) : Prop :=
  RqDomPrio σ ∨ ∀ y k, σ.kheap scPtr = some (.schedContext y k) → y.scTcb = none

theorem getScObjRef_mem {σ : State Unit} {f : SchedContext → Option ObjRef} {p : ObjRef}
    {r : Option ObjRef × State Unit} (h : r ∈ (getScObjRef (Z := Unit) f p σ).1) :
    r.2 = σ ∧ ∃ y k, σ.kheap p = some (.schedContext y k) ∧ r.1 = f y := by
  unfold getScObjRef at h
  obtain ⟨⟨sc, σ2⟩, hx, hr⟩ := mem_bindA.1 h
  have hr' : r = (f sc, σ2) := hr
  unfold getSchedContext at hx
  obtain ⟨y1, hy1, hx2⟩ := mem_bindA.1 hx
  have hy1' : y1 ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := hy1
  cases hk : σ.kheap p with
  | none => rw [hk] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some ko =>
    rw [hk] at hy1'
    have e1 : y1 = (ko, σ) := hy1'
    subst e1
    cases ko with
    | schedContext sc' n =>
      have e3 : (sc, σ2) = (sc', σ) := hx2
      have e4 := Prod.mk.inj e3
      subst hr'
      obtain ⟨e5, e6⟩ := e4
      subst e5
      exact ⟨e6, sc, n, rfl, rfl⟩
    | _ => exact absurd hx2 (Set.notMem_empty _)

theorem rebindR (c scPtr : ObjRef) (R : State Unit → Prop)
    (hS : ∀ σ x x', σ.kheap c = some (.tcb x) → x'.tcbState = x.tcbState → R σ →
      R { σ with kheap := Function.update σ.kheap c (some (.tcb x')) }) :
    HT (fun σ => FIA σ ∧ ScIs c none σ ∧ R σ) (setTcbObjRef tcbSchedContextUpdate c (some scPtr))
      (fun _ σ => FIX (fun _ => False) (fun u => u = c) σ ∧ R σ) := by
  show HT _ (threadSet (Z := Unit) (tcbSchedContextUpdate fun _ => some scPtr) c) _
  unfold Fl4SpecA64.threadSet
  intro σ hσ r hr
  obtain ⟨y1, hy1, h⟩ := mem_bindA.1 hr
  change y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) c σ) σ).1 at hy1
  cases hg : getTcb (Z := Unit) c σ with
  | none => rw [hg] at hy1; exact absurd hy1 (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1
    have e1 : y1 = (x, σ) := hy1
    subst e1
    obtain ⟨ko, hko, hr2⟩ := setObject_memA h
    rw [hr2]
    have hx := getTcb_kheapA hg
    exact ⟨FIX.ofScSome hσ.1 hx (hσ.2.1 x hx) (x' := tcbSchedContextUpdate (fun _ => some scPtr) x) rfl,
      hS σ x _ hx rfl hσ.2.2⟩

/-- **The general donate**: frame `R`, and the SC's old owner either absent or covered by `RqDomPrio`. -/
theorem donateR_fia (scPtr caller : ObjRef) (R : State Unit → Prop) (F : TFrame R) :
    HT (fun σ => FIA σ ∧ ScIs caller none σ ∧ DonOK scPtr σ ∧ R σ) (schedContextDonate (Z := Unit) scPtr caller)
      (fun _ σ => FIX (fun _ => False) (fun u => u = caller) σ ∧ R σ) := by
  unfold schedContextDonate
  have keep : ∀ σ σ', TKeepA σ σ' → ScIs caller none σ → ScIs caller none σ' := fun _ _ k h => h.ofTKeep k
  refine HT.bind (Q := fun fromOpt σ => FIA σ ∧ ScIs caller none σ ∧ R σ ∧ (RqDomPrio σ ∨ fromOpt = none)) ?_
    fun fromOpt => ?_
  · intro σ hσ r hr
    obtain ⟨hs, y, k, hk, hv⟩ := getScObjRef_mem hr
    obtain ⟨a, s'⟩ := r
    simp only at hs hv ⊢
    subst hs
    refine ⟨hσ.1, hσ.2.1, hσ.2.2.2, ?_⟩
    rcases hσ.2.2.1 with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [hv]; exact h y k hk)
  refine HT.bind (Q := fun _ σ => FIA σ ∧ ScIs caller none σ ∧ R σ) ?_ fun _ => ?_
  · refine HT.when (fun hne => ?_) (fun _ σ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    refine HT.bind (Q := fun fromT σ => FIA σ ∧ RqDomPrio σ ∧ ScIs caller none σ ∧ R σ)
      (HT.assertOpt _ fun a ha σ hσ => ⟨hσ.1, ?_, hσ.2.1, hσ.2.2.1⟩) fun fromT => ?_
    · rcases hσ.2.2.2 with h | h
      · exact h
      · exact absurd h hne
    · exact HT.mono (detach_fia fromT (fun σ => ScIs caller none σ ∧ R σ)
        (fun σ σ' hk hid h => ⟨fun x hx => h.1 x (by rw [hk] at hx; exact hx), F.kh σ σ' hk hid h.2⟩)
        (fun σ x x' hx h1 hst h => ⟨fun y hy => by
            by_cases e : caller = fromT
            · subst e
              have : x' = y := by simpa using hy
              subst this; exact h1
            · exact h.1 y (by simpa [Function.update_of_ne e] using hy), F.repl σ fromT x x' hx hst h.2⟩))
        (fun σ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩) (fun _ σ h => ⟨h.1, h.2.1, h.2.2⟩)
  · refine HT.bind (Q := fun _ σ => FIA σ ∧ ScIs caller none σ ∧ R σ)
      (HT.mono (HT.ofTPres (R := fun σ => ScIs caller none σ ∧ R σ) (by tpres)
        (fun σ σ' k h => ⟨h.1.ofTKeep k, F.keep σ σ' k h.2⟩)) (fun σ h => ⟨h.1, h.2.1, h.2.2⟩)
        (fun _ σ h => ⟨h.1, h.2.1, h.2.2⟩)) fun _ => ?_
    exact rebindR caller scPtr R (fun σ x x' hx hst h => F.repl σ caller x x' hx hst h)


theorem donate_fia (scPtr caller : ObjRef) :
    HT (fun σ => FIA σ ∧ ScIs caller none σ ∧ RqDomPrio σ) (schedContextDonate (Z := Unit) scPtr caller)
      (fun _ σ => FIX (fun _ => False) (fun u => u = caller) σ) := by
  unfold schedContextDonate
  have keep : ∀ σ σ', TKeepA σ σ' → ScIs caller none σ → ScIs caller none σ' := fun _ _ k h => h.ofTKeep k
  refine HT.bind (Q := fun _ σ => FIA σ ∧ ScIs caller none σ ∧ RqDomPrio σ)
    (HT.ofTC (by unfold getScObjRef; tpres) (by unfold getScObjRef; cpres) _ keep) fun fromOpt => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ ScIs caller none σ) ?_ fun _ => ?_
  · refine HT.when (fun _ => ?_) (fun _ σ h => ⟨h.1, h.2.1⟩)
    refine HT.bind (Q := fun fromT σ => FIA σ ∧ ScIs caller none σ ∧ RqDomPrio σ)
      (HT.assertOpt _ fun a _ σ hσ => hσ) fun fromT => ?_
    exact HT.mono (detach_fia fromT (ScIs caller none)
      (fun σ σ' hk _ h x hx => h x (by rw [hk] at hx; exact hx))
      (fun σ x x' hx h1 _ h y hy => by
        by_cases e : caller = fromT
        · subst e
          have : x' = y := by simpa using hy
          subst this; exact h1
        · exact h y (by simpa [Function.update_of_ne e] using hy)))
      (fun σ h => ⟨h.1, h.2.2, h.2.1⟩) (fun _ σ h => ⟨h.1, h.2⟩)
  · refine HT.bind (Q := fun _ σ => FIA σ ∧ ScIs caller none σ)
      (HT.mono (HT.ofTPres (by tpres) (ScIs caller none) keep) (fun σ h => h) (fun _ _ h => h)) fun _ => ?_
    exact rebindD caller scPtr

theorem replyRemove_fia (caller r : ObjRef) :
    HT (fun σ => FIA σ ∧ RqDomPrio σ) (replyRemove (Z := Unit) caller r) (fun _ σ => FIA σ) := by
  unfold replyRemove
  have R0 : ∀ σ σ', TKeepA σ σ' → True → True := fun _ _ _ h => h
  have T0 : ∀ {β : Type} {m : SMonad Unit β}, TPres m → CPres m →
      HT (fun σ => FIA σ ∧ True ∧ RqDomPrio σ) m (fun _ σ => FIA σ ∧ True ∧ RqDomPrio σ) :=
    fun h1 h2 => HT.ofTC h1 h2 (fun _ => True) R0
  refine HT.bind (Q := fun _ σ => FIA σ ∧ True ∧ RqDomPrio σ)
    (HT.mono (T0 (by tpres) (by cpres)) (fun σ h => ⟨h.1, trivial, h.2⟩) (fun _ _ h => h)) fun reply => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ True ∧ RqDomPrio σ) (T0 (by tpres) (by cpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ True ∧ RqDomPrio σ) (T0 (by tpres) (by cpres)) fun rScOpt => ?_
  cases rScOpt with
  | none =>
    dsimp only
    exact HT.mono (replyUnlinkTcbX caller r) (fun σ h => h.1.toX _ _) (fun _ _ h => h)
  | some scPtr =>
    dsimp only
    refine HT.bind (Q := fun _ σ => FIA σ ∧ True ∧ RqDomPrio σ) (T0 (by tpres) (by cpres)) fun replies => ?_
    refine HT.bind (Q := fun callerSc σ => FIA σ ∧ ScIs caller callerSc σ ∧ RqDomPrio σ) ?_ fun callerSc => ?_
    · unfold getTcbObjRef
      exact HT.threadGet _ caller fun σ hσ x hx => ⟨hσ.1, fun y hy => by
        rw [hx] at hy
        have : x = y := KernelObject.tcb.inj (Option.some.inj hy)
        subst this; rfl, hσ.2.2⟩
    refine HT.bind (Q := fun _ σ => FIA σ ∧ ScIs caller callerSc σ ∧ RqDomPrio σ)
      (HT.ofTC (replyUnlinkSc_tpres scPtr r) (replyUnlinkSc_cpres scPtr r) (ScIs caller callerSc)
        (fun _ _ k h => h.ofTKeep k)) fun _ => ?_
    refine HT.bind (Q := fun _ σ => FIX (fun _ => False) (fun u => u = caller) σ) ?_
      fun _ => replyUnlinkTcbX caller r
    refine HT.when (fun hc => ?_) (fun _ σ h => h.1.toX _ _)
    exact HT.mono (donate_fia scPtr caller) (fun σ h => ⟨h.1, by rw [hc.2] at h; exact h.2.1, h.2.2⟩)
      (fun _ _ h => h)

end

end Fl4ProofsA64.P3.Sched
