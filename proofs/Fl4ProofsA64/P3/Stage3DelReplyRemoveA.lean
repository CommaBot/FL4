/-
P3 (aarch64, A64-P3 Stage 3, T3 G4b / F8, delete hooks): **F8 across `reply_remove`** (second module of item 4, after
`P3/Stage3DelSchedValidA`).

`reply_remove caller r` unlinks `r` from its SC (`replyUnlinkSc`), donates that SC to `caller` when `caller` has none
(`schedContextDonate`, which unbinds the SC from its old owner), and unlinks `caller` (`replyUnlinkTcb`: `Inactive`).

Side hypothesis `RqDomPrio σ` (Architect-cleared form, ruling 00:56Z: a named in-module hypothesis, no record edit):
every ready-queue member sits in the queue of its own domain and priority. `tcbSchedDequeue` filters only that queue;
without the fact the SC's old owner could stay queued after its SC is removed. **Record source** (to be wired at the
`DelXA` projection): the word-level queue invariant `SchedCoreA.inQ` (`P3/ScCoreA`: a member of `Q c p` has
`aff = c ∧ prio = p`) transported through `SchedRelA`'s `tcb` relation (`prio`/`domain` fields) — see the ledger.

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

theorem setTcbQueueX {P : State Unit → Prop} {ea eb : ObjRef → Prop} (d : Domain) (p : Priority) (q : ReadyQueue)
    (h : ∀ σ, P σ → FIX ea eb σ ∧ ∀ t ∈ q, t ∈ σ.readyQueues d p ∨ (ActTcbA σ t ∧ t ∉ σ.releaseQueue)) :
    HT P (Fl4SpecA64.setTcbQueue (Z := Unit) d p q) (fun _ σ => FIX ea eb σ) := by
  unfold Fl4SpecA64.setTcbQueue
  refine HT.modify _ fun σ hσ => ?_
  obtain ⟨hI, hq⟩ := h σ hσ
  refine hI.updRq _ fun d' p' t hm => ?_
  by_cases e : d' = d ∧ p' = p
  · rw [if_pos e] at hm
    rw [e.1, e.2]; exact hq t hm
  · rw [if_neg e] at hm; exact Or.inl hm

theorem enqX {ea eb : ObjRef → Prop} (t : ObjRef) :
    HT (fun σ => FIX ea eb σ ∧ ActTcbA σ t ∧ t ∉ σ.releaseQueue)
      (tcbSchedAction (Z := Unit) tcbSchedEnqueue t) (fun _ σ => FIX ea eb σ) := by
  unfold Fl4SpecA64.tcbSchedAction
  refine HT.bind (Q := fun _ σ => FIX ea eb σ ∧ ActTcbA σ t ∧ t ∉ σ.releaseQueue)
    (HT.threadGet _ t fun σ hσ x hx => hσ) fun d => ?_
  refine HT.bind (Q := fun _ σ => FIX ea eb σ ∧ ActTcbA σ t ∧ t ∉ σ.releaseQueue)
    (HT.threadGet _ t fun σ hσ x hx => hσ) fun p => ?_
  unfold Fl4SpecA64.getTcbQueue
  refine HT.bind (Q := fun q σ => (FIX ea eb σ ∧ ActTcbA σ t ∧ t ∉ σ.releaseQueue) ∧ q = σ.readyQueues d p)
    (HT.bind (Q := fun qs σ => (FIX ea eb σ ∧ ActTcbA σ t ∧ t ∉ σ.releaseQueue) ∧ qs = σ.readyQueues)
      (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun qs =>
      HT.pure _ fun σ hσ => ⟨hσ.1, by rw [hσ.2]⟩) fun queue => ?_
  refine HT.bind (Q := fun q' σ => (FIX ea eb σ ∧ ActTcbA σ t ∧ t ∉ σ.releaseQueue) ∧ queue = σ.readyQueues d p ∧
      q' = tcbSchedEnqueue t queue)
    (HT.pure _ fun σ hσ => ⟨hσ.1, hσ.2, rfl⟩) fun queue' => ?_
  refine HT.setTcbQueueX d p queue' fun σ hσ => ?_
  obtain ⟨hP, hq, hq'⟩ := hσ
  refine ⟨hP.1, fun t' ht' => ?_⟩
  rw [hq'] at ht'
  unfold tcbSchedEnqueue at ht'
  by_cases hm : t ∉ queue
  · rw [if_pos hm] at ht'
    rcases List.mem_cons.1 ht' with e | m
    · subst e; exact Or.inr hP.2
    · rw [hq] at m; exact Or.inl m
  · rw [if_neg hm] at ht'; rw [hq] at ht'; exact Or.inl ht'

end HT


/-! ## The detach block of `schedContextDonate` -/

def NoQ (t : ObjRef) (σ : State Unit) : Prop := ∀ d p, t ∉ σ.readyQueues d p

theorem actTcb_ne {σ : State Unit} {p : ObjRef} {x' : Tcb} {u : ObjRef} (hne : u ≠ p) (h : ActTcbA σ u) :
    ActTcbA { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } u := by
  obtain ⟨z, sc, e, es, y, k, ey, ea⟩ := h
  have hne' : sc ≠ p := fun h => by subst h; rw [ey] at e; exact absurd e (by simp [hne])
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
    by_cases e : d' = d ∧ p' = p
    · rw [if_pos e] at hm
      rw [hq'] at hm
      left; rw [e.1, e.2, ← hq]; exact (List.mem_filter.1 hm).1
    · rw [if_neg e] at hm; exact Or.inl hm
  refine ⟨hI.updRq _ hmem, hR σ _ hRR, fun d' p' hm => ?_⟩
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

end

end Fl4ProofsA64.P3.Sched
