/-
P3 (aarch64, A64-P3 Stage 3, T3 G4b / F8, queue item 1): **F8 across `send_signal`** (the TCB-timer signals of
`fl4TimerFires`), slice (a): the release-queue side, `postpone` and `sched_context_resume`.

`tcbReleaseEnqueue t` keeps `FIA` when `t` has an active SC (`ActTcbA`), is in no ready queue (`NoQ`) and is not the
current thread of a resuming action (`cur ≠ t ∨ ¬(resume ∧ cur ≠ idle)`). `schedContextResume` guards its `postpone` by
`schedulable` of the SC's thread, which gives the active SC; `NoQ` comes from the guard's "not in its own queue" plus
`RqDomPrio` (`P3/Stage3DelReplyRemoveA`), and the current-thread side condition is the lemma's hypothesis `CurNeSc`.

No premise; new module.
-/
import Fl4ProofsA64.P3.Stage3DelReplyRemoveA
import Fl4ProofsA64.P3.Stage3SchedIdleA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Classical

noncomputable section

instance eqPreO {α : Type} : PreO (@Eq α) := ⟨fun _ => rfl, fun h1 h2 => h1.trans h2⟩

/-- `orderedInsert` reads only: the state is kept, and the new list is `t` and members of the old one. -/
theorem orderedInsert_spec {α β : Type} [Nonempty β] (t : α) (ts : List α) (f : α → RMonad Unit β)
    (R : β → β → Prop) {σ : State Unit} {r : List α × State Unit}
    (h : r ∈ (orderedInsert (Z := Unit) t ts f R σ).1) : r.2 = σ ∧ ∀ y ∈ r.1, y = t ∨ y ∈ ts := by
  unfold orderedInsert at h
  obtain ⟨⟨val, σ1⟩, h1, h2⟩ := mem_bindA.1 h
  have e1 : σ1 = σ := ((PresR.getsThe (R := (@Eq (State Unit))) (f t)) σ _ h1).symm
  obtain ⟨⟨vals, σ2⟩, h3, h4⟩ := mem_bindA.1 h2
  have e2 : σ2 = σ1 := ((PresR.mapM (R := (@Eq (State Unit)))
    (fun a => PresR.getsThe (R := (@Eq (State Unit))) (f a)) ts) σ1 _ h3).symm
  obtain ⟨⟨z, σ3⟩, h5, h6⟩ := mem_bindA.1 h4
  have e3 : ((z, σ3) : _ × State Unit) = (ts.zip vals, σ2) := h5
  obtain ⟨⟨z', σ4⟩, h7, h8⟩ := mem_bindA.1 h6
  have e7 : ((z', σ4) : _ × State Unit) = (z.takeWhile (fun p => decide (R p.2 val)) ++ [(t, val)] ++
      z.dropWhile (fun p => decide (R p.2 val)), σ3) := h7
  have e4 : r = (z'.map Prod.fst, σ4) := h8
  obtain ⟨hz, hs3⟩ := Prod.mk.inj e3
  obtain ⟨hz', hs4⟩ := Prod.mk.inj e7
  subst hz
  refine ⟨by rw [e4]; show σ4 = σ; rw [hs4, hs3, e2, e1], fun y hy => ?_⟩
  rw [e4] at hy
  simp only [List.mem_map] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  rw [hz'] at hp
  simp only [List.mem_append, List.mem_singleton] at hp
  have hsplit := List.takeWhile_append_dropWhile (p := fun q : α × β => decide (R q.2 val)) (l := ts.zip vals)
  rcases hp with (hp | hp) | hp
  · right
    exact (List.of_mem_zip (hsplit ▸ List.mem_append_left _ hp)).1
  · left; rw [hp]
  · right
    exact (List.of_mem_zip (hsplit ▸ List.mem_append_right _ hp)).1

/-- `FIA` across a release queue replaced by the old one plus one thread `t` with an active SC, in no ready queue and not
the current thread of a resuming action. -/
theorem FIA.relIns {σ : State Unit} (h : FIA σ) {t : ObjRef} (hn : NoQ t σ) (ha : ActTcbA σ t)
    (hc : σ.curThread ≠ t ∨ ¬(σ.schedulerAction = .resumeCurThread ∧ σ.curThread ≠ σ.idleThread))
    {q' : List ObjRef} (hq : ∀ y ∈ q', y = t ∨ y ∈ σ.releaseQueue) :
    FIA { σ with releaseQueue := q' } := by
  refine ⟨⟨fun d p u hm => ?_, fun e1 e2 => ?_, h.1.blk⟩, fun u hu => ?_⟩
  · obtain ⟨a, n⟩ := h.1.rq d p u hm
    refine ⟨a, fun hu => ?_⟩
    rcases hq u hu with e | e
    · subst e; exact hn d p hm
    · exact n e
  · obtain ⟨a, n⟩ := h.1.act e1 e2
    refine ⟨a, fun hu => ?_⟩
    rcases hq _ hu with e | e
    · rcases hc with hc | hc
      · exact hc e
      · exact hc ⟨e1, e2⟩
    · exact n e
  · rcases hq u hu with e | e
    · subst e; exact ha
    · exact h.2 u e

theorem tcbReleaseEnqueue_fia (t : ObjRef) (R : State Unit → Prop)
    (hr : ∀ σ f, R σ → R { σ with releaseQueue := f }) (hp : ∀ σ b, R σ → R { σ with reprogramTimer := b }) :
    HT (fun σ => FIA σ ∧ R σ ∧ NoQ t σ ∧ ActTcbA σ t ∧
        (σ.curThread ≠ t ∨ ¬(σ.schedulerAction = .resumeCurThread ∧ σ.curThread ≠ σ.idleThread)))
      (tcbReleaseEnqueue (Z := Unit) t) (fun _ σ => FIA σ ∧ R σ) := by
  unfold tcbReleaseEnqueue
  refine HT.bind (Q := fun q σ => (FIA σ ∧ R σ ∧ NoQ t σ ∧ ActTcbA σ t ∧
        (σ.curThread ≠ t ∨ ¬(σ.schedulerAction = .resumeCurThread ∧ σ.curThread ≠ σ.idleThread))) ∧
      q = σ.releaseQueue) (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun q => ?_
  refine HT.bind (Q := fun q' σ => ((FIA σ ∧ R σ ∧ NoQ t σ ∧ ActTcbA σ t ∧
        (σ.curThread ≠ t ∨ ¬(σ.schedulerAction = .resumeCurThread ∧ σ.curThread ≠ σ.idleThread))) ∧
      q = σ.releaseQueue) ∧ ∀ y ∈ q', y = t ∨ y ∈ q) ?_ fun q' => ?_
  · intro σ hσ r hr
    unfold readyTimesAppend at hr
    obtain ⟨hs, hm⟩ := orderedInsert_spec _ _ _ _ hr
    obtain ⟨a, s'⟩ := r
    simp only at hs hm ⊢
    subst hs
    exact ⟨hσ, hm⟩
  refine HT.bind (Q := fun _ σ => FIA σ ∧ R σ) ?_ fun _ => ?_
  · unfold setReleaseQueue
    refine HT.modify _ fun σ hσ => ?_
    obtain ⟨⟨⟨hI, hR, hn, ha, hc⟩, hq⟩, hm⟩ := hσ
    refine ⟨hI.relIns hn ha hc ?_, hr σ _ hR⟩
    intro y hy
    rcases hm y hy with e | e
    · exact Or.inl e
    · exact Or.inr (by rw [← hq]; exact e)
  · exact HT.when (fun _ => HT.modify _ fun σ hσ => ⟨hσ.1.ofSame rfl rfl rfl rfl rfl rfl rfl, hp σ true hσ.2⟩)
      (fun _ σ hσ => hσ)


/-- The SC's thread (if any) has an active SC. -/
def ScThActive (scPtr : ObjRef) (σ : State Unit) : Prop :=
  ∀ y k t', σ.kheap scPtr = some (.schedContext y k) → y.scTcb = some t' → ActTcbA σ t'

/-- The SC's thread (if any) is not the current thread of a resuming action. -/
def ScThCurNe (scPtr : ObjRef) (σ : State Unit) : Prop :=
  ∀ y k t', σ.kheap scPtr = some (.schedContext y k) → y.scTcb = some t' →
    (σ.curThread ≠ t' ∨ ¬(σ.schedulerAction = .resumeCurThread ∧ σ.curThread ≠ σ.idleThread))

/-- **`postpone` keeps `FIA`.** -/
theorem postpone_fia (scPtr : ObjRef) (R : State Unit → Prop)
    (hK : ∀ σ σ', σ'.kheap = σ.kheap → σ'.idleThread = σ.idleThread → R σ → R σ') :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ R σ ∧ ScThActive scPtr σ ∧ ScThCurNe scPtr σ) (postpone (Z := Unit) scPtr)
      (fun _ σ => FIA σ ∧ R σ) := by
  unfold postpone
  refine HT.bind (Q := fun tcbOpt σ => FIA σ ∧ RqDomPrio σ ∧ R σ ∧ ∀ t', tcbOpt = some t' →
      (ActTcbA σ t' ∧ (σ.curThread ≠ t' ∨ ¬(σ.schedulerAction = .resumeCurThread ∧ σ.curThread ≠ σ.idleThread)))) ?_
    fun tcbOpt => ?_
  · intro σ hσ r hr
    obtain ⟨hs, y, k, hk, hv⟩ := getScObjRef_mem hr
    obtain ⟨a, s'⟩ := r
    simp only at hs hv ⊢
    subst hs
    exact ⟨hσ.1, hσ.2.1, hσ.2.2.1, fun t' ht' => ⟨hσ.2.2.2.1 y k t' hk (by rw [← hv]; exact ht'),
      hσ.2.2.2.2 y k t' hk (by rw [← hv]; exact ht')⟩⟩
  refine HT.bind (Q := fun tcbPtr σ => FIA σ ∧ RqDomPrio σ ∧ R σ ∧ ActTcbA σ tcbPtr ∧
      (σ.curThread ≠ tcbPtr ∨ ¬(σ.schedulerAction = .resumeCurThread ∧ σ.curThread ≠ σ.idleThread)))
    (HT.assertOpt _ fun a ha σ hσ => ⟨hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2 a ha⟩) fun tcbPtr => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ ((R σ ∧ ActTcbA σ tcbPtr ∧
      (σ.curThread ≠ tcbPtr ∨ ¬(σ.schedulerAction = .resumeCurThread ∧ σ.curThread ≠ σ.idleThread))) ∧ NoQ tcbPtr σ))
    (HT.mono (deqD tcbPtr (fun σ => R σ ∧ ActTcbA σ tcbPtr ∧
        (σ.curThread ≠ tcbPtr ∨ ¬(σ.schedulerAction = .resumeCurThread ∧ σ.curThread ≠ σ.idleThread)))
      (fun σ f h => ⟨hK σ _ rfl rfl h.1, h.2⟩))
      (fun σ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩) (fun _ σ h => ⟨h.1, h.2.1, h.2.2⟩)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ R σ)
    (HT.mono (tcbReleaseEnqueue_fia tcbPtr R (fun σ f h => hK σ _ rfl rfl h) (fun σ b h => hK σ _ rfl rfl h))
      (fun σ h => ⟨h.1, h.2.1.1, h.2.2, h.2.1.2.1, h.2.1.2.2⟩) (fun _ _ h => h)) fun _ => ?_
  exact HT.modify _ fun σ hσ => ⟨hσ.1.ofSame rfl rfl rfl rfl rfl rfl rfl, hK σ _ rfl rfl hσ.2⟩

theorem getSchedContext_mem {σ : State Unit} {p : ObjRef} {r : SchedContext × State Unit}
    (h : r ∈ (getSchedContext (Z := Unit) p σ).1) : r.2 = σ ∧ ∃ n, σ.kheap p = some (.schedContext r.1 n) := by
  unfold getSchedContext at h
  obtain ⟨y1, hy1, h2⟩ := mem_bindA.1 h
  have hy1' : y1 ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := hy1
  cases hk : σ.kheap p with
  | none => rw [hk] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some ko =>
    rw [hk] at hy1'
    have e1 : y1 = (ko, σ) := hy1'
    subst e1
    cases ko with
    | schedContext sc n =>
      have e2 : r = (sc, σ) := h2
      subst e2
      exact ⟨rfl, n, rfl⟩
    | _ => exact absurd h2 (Set.notMem_empty _)

/-- **`sched_context_resume` keeps `FIA`.** -/
theorem schedContextResume_fia (scPtr : ObjRef) (R : State Unit → Prop)
    (hK : ∀ σ σ', σ'.kheap = σ.kheap → σ'.idleThread = σ.idleThread → R σ → R σ') :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ R σ ∧ ScThCurNe scPtr σ) (schedContextResume (Z := Unit) scPtr)
      (fun _ σ => FIA σ ∧ R σ) := by
  unfold schedContextResume
  refine HT.bind (Q := fun sc σ => (FIA σ ∧ RqDomPrio σ ∧ R σ ∧ ScThCurNe scPtr σ) ∧
      ∃ n, σ.kheap scPtr = some (.schedContext sc n)) ?_ fun sc => ?_
  · intro σ hσ r hr
    obtain ⟨hs, n, hk⟩ := getSchedContext_mem hr
    obtain ⟨a, s'⟩ := r
    simp only at hs hk ⊢
    subst hs
    exact ⟨hσ, n, hk⟩
  refine HT.bind (Q := fun tptr σ => ((FIA σ ∧ RqDomPrio σ ∧ R σ ∧ ScThCurNe scPtr σ) ∧
      ∃ n, σ.kheap scPtr = some (.schedContext sc n)) ∧ sc.scTcb = some tptr)
    (HT.assertOpt _ fun a ha σ hσ => ⟨hσ, ha⟩) fun tptr => ?_
  refine HT.bind (Q := fun sched σ => (((FIA σ ∧ RqDomPrio σ ∧ R σ ∧ ScThCurNe scPtr σ) ∧
      ∃ n, σ.kheap scPtr = some (.schedContext sc n)) ∧ sc.scTcb = some tptr) ∧ sched = schedulable tptr σ)
    (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun sched => ?_
  refine HT.when (fun hs => ?_) (fun _ σ h => ⟨h.1.1.1.1, h.1.1.1.2.2.1⟩)
  have hsch : ∀ σ, ((((FIA σ ∧ RqDomPrio σ ∧ R σ ∧ ScThCurNe scPtr σ) ∧
      ∃ n, σ.kheap scPtr = some (.schedContext sc n)) ∧ sc.scTcb = some tptr) ∧ sched = schedulable tptr σ) →
      schedulable tptr σ = true := fun σ h => by rw [← h.2]; exact hs
  let Pc : State Unit → Prop := fun σ => ((((FIA σ ∧ RqDomPrio σ ∧ R σ ∧ ScThCurNe scPtr σ) ∧
      ∃ n, σ.kheap scPtr = some (.schedContext sc n)) ∧ sc.scTcb = some tptr) ∧ sched = schedulable tptr σ)
  refine HT.mono (P := Pc) ?_ (fun σ h => h) (fun _ _ h => h)
  refine HT.bind (Q := fun _ σ => Pc σ) (HT.threadGet _ tptr fun σ hσ x hx => hσ) fun ts => ?_
  refine HT.bind (Q := fun _ σ => Pc σ) (HT.getsThe _ fun σ hσ a _ => hσ) fun ready => ?_
  refine HT.bind (Q := fun _ σ => Pc σ) (HT.getsThe _ fun σ hσ a _ => hσ) fun suf => ?_
  refine HT.when (fun _ => ?_) (fun _ σ h => ⟨h.1.1.1.1, h.1.1.1.2.2.1⟩)
  refine HT.bind (Q := fun _ σ => Pc σ) (HT.threadGet _ tptr fun σ hσ x hx => hσ) fun d => ?_
  refine HT.bind (Q := fun _ σ => Pc σ) (HT.threadGet _ tptr fun σ hσ x hx => hσ) fun p => ?_
  refine HT.bind (Q := fun _ σ => Pc σ) ?_ fun q => ?_
  · unfold getTcbQueue
    exact HT.bind (Q := fun _ σ => Pc σ) (HT.gets _ fun σ hσ => hσ) fun qs => HT.pure _ fun σ hσ => hσ
  refine HT.bind (Q := fun _ σ => Pc σ) (HT.assert fun _ σ hσ => hσ) fun _ => ?_
  refine HT.mono (postpone_fia scPtr R hK) (fun σ h => ?_) (fun _ _ h => h)
  obtain ⟨⟨⟨⟨hI, hD, hR, hC⟩, n, hk⟩, hsc⟩, hsd⟩ := h
  have hact : ActTcbA σ tptr := (schedulable_actA (hsch σ ⟨⟨⟨⟨hI, hD, hR, hC⟩, n, hk⟩, hsc⟩, hsd⟩)).1
  refine ⟨hI, hD, hR, fun y k t' hk' hv => ?_, hC⟩
  rw [hk] at hk'
  have e := Option.some.inj hk'
  injection e with e1 e2
  subst e1
  rw [hsc] at hv
  have := Option.some.inj hv
  subst this
  exact hact


theorem setScTcb_spec {σ : State Unit} {p c : ObjRef} {r : Unit × State Unit}
    (h : r ∈ (setScObjRef (Z := Unit) scTcbUpdate p (some c) σ).1) :
    ∃ y n, σ.kheap p = some (.schedContext y n) ∧
      r.2 = { σ with kheap := Function.update σ.kheap p (some (.schedContext (scTcbUpdate (fun _ => some c) y) n)) } := by
  obtain ⟨y1, hy1, h2⟩ := h
  have hy1' : y1 ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := hy1
  cases hk : σ.kheap p with
  | none => rw [hk] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some ko =>
    rw [hk] at hy1'
    have e1 : y1 = (ko, σ) := hy1'
    subst e1
    cases ko with
    | schedContext sc n =>
      obtain ⟨ko', hko, hr2⟩ := setObject_memA h2
      exact ⟨sc, n, rfl, hr2⟩
    | _ => exact absurd h2 (Set.notMem_empty _)

theorem threadSet_spec {σ : State Unit} {c : ObjRef} {f : Tcb → Tcb} {r : Unit × State Unit}
    (h : r ∈ (threadSet (Z := Unit) f c σ).1) :
    ∃ x, σ.kheap c = some (.tcb x) ∧
      r.2 = { σ with kheap := Function.update σ.kheap c (some (.tcb (f x))) } := by
  unfold threadSet at h
  obtain ⟨y1, hy1, h2⟩ := mem_bindA.1 h
  change y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) c σ) σ).1 at hy1
  cases hg : getTcb (Z := Unit) c σ with
  | none => rw [hg] at hy1; exact absurd hy1 (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1
    have e1 : y1 = (x, σ) := hy1
    subst e1
    obtain ⟨ko, hko, hr2⟩ := setObject_memA h2
    exact ⟨x, getTcb_kheapA hg, hr2⟩

theorem RqDomPrio.ofTcbRepl {σ : State Unit} {p : ObjRef} {x x' : Tcb} (h : RqDomPrio σ)
    (hx : σ.kheap p = some (.tcb x)) (hd : x'.tcbDomain = x.tcbDomain) (hp : x'.tcbPriority = x.tcbPriority) :
    RqDomPrio { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } := by
  intro f d p' y hy hm
  by_cases e : f = p
  · subst e
    have : x' = y := by simpa using hy
    subst this
    obtain ⟨a, b⟩ := h f d p' x hx hm
    exact ⟨a.trans hd.symm, b.trans hp.symm⟩
  · exact h f d p' y (by simpa [Function.update_of_ne e] using hy) hm

/-- **The owner-less donate, with its post-state**: the SC's thread becomes `caller`; current thread, action and idle
thread are kept. -/
theorem donateNone_fia (scPtr caller : ObjRef) (R : State Unit → Prop) (F : TFrame R) (σ0 : State Unit) :
    HT (fun σ => σ = σ0 ∧ FIA σ ∧ ScIs caller none σ ∧
        (∀ y k, σ.kheap scPtr = some (.schedContext y k) → y.scTcb = none) ∧ R σ)
      (schedContextDonate (Z := Unit) scPtr caller)
      (fun _ σ => FIX (fun _ => False) (fun u => u = caller) σ ∧ R σ ∧
        (∃ y k, σ.kheap scPtr = some (.schedContext y k) ∧ y.scTcb = some caller) ∧
        σ.curThread = σ0.curThread ∧ σ.schedulerAction = σ0.schedulerAction ∧ σ.idleThread = σ0.idleThread ∧
        (RqDomPrio σ0 → RqDomPrio σ)) := by
  intro σ hσ r hr
  obtain ⟨hσ0, hI, hS, hO, hR⟩ := hσ
  subst hσ0
  unfold schedContextDonate at hr
  obtain ⟨⟨fromOpt, σ1⟩, h1, h2⟩ := mem_bindA.1 hr
  obtain ⟨hs1, y, k, hk, hv⟩ := getScObjRef_mem h1
  have hs1' : σ1 = σ := hs1
  have hnone : fromOpt = none := by
    have : fromOpt = y.scTcb := hv
    rw [this]; exact hO y k hk
  rw [hs1'] at h2
  obtain ⟨⟨u, σ2⟩, h3, h4⟩ := mem_bindA.1 h2
  have e3 : ((u, σ2) : Unit × State Unit) = ((), σ) := by
    unfold NonDet.when at h3
    rw [if_neg (by simp [hnone])] at h3
    exact h3
  have hσ2 : σ2 = σ := (Prod.mk.inj e3).2
  obtain ⟨⟨u2, σ3⟩, h5, h6⟩ := mem_bindA.1 h4
  have h5' : (u2, σ3) ∈ (setScObjRef (Z := Unit) scTcbUpdate scPtr (some caller) σ2).1 := h5
  obtain ⟨y', n, hk', hσ3⟩ := setScTcb_spec h5'
  have hσ3' : σ3 = { σ2 with kheap := Function.update σ2.kheap scPtr (some (.schedContext (scTcbUpdate (fun _ => some caller) y') n)) } := hσ3
  have hkeep : TKeepA σ2 σ3 :=
    (by tpres : TPres (setScObjRef (Z := Unit) scTcbUpdate scPtr (some caller))) σ2 _ h5'
  rw [hσ2] at hkeep hσ3' hk'
  have hcells : CellsEq σ σ3 := by
    rw [hσ3']; exact cells_upd hk' (fun x h => by cases h) (fun x h => by cases h)
  have pre3 : FIA σ3 ∧ ScIs caller none σ3 ∧ R σ3 := ⟨hI.ofTKeep hkeep, hS.ofTKeep hkeep, F.keep σ σ3 hkeep hR⟩
  obtain ⟨hF, hRr⟩ := rebindR caller scPtr R (fun σ x x' hx hst h => F.repl σ caller x x' hx hst h) σ3 pre3 r h6
  obtain ⟨x, hx, hr2⟩ := threadSet_spec (r := r) (f := tcbSchedContextUpdate fun _ => some scPtr) (c := caller) h6
  have hne : scPtr ≠ caller := by
    intro e
    have h3k : σ3.kheap scPtr = some (.schedContext (scTcbUpdate (fun _ => some caller) y') n) := by
      rw [hσ3']; simp
    rw [e] at h3k
    rw [hx] at h3k
    cases h3k
  refine ⟨hF, hRr, ⟨scTcbUpdate (fun _ => some caller) y', n, ?_, rfl⟩, ?_, ?_, ?_, fun hrq => ?_⟩
  · rw [hr2]
    simp only
    rw [Function.update_of_ne hne, hσ3']
    simp
  · rw [hr2, hσ3']
  · rw [hr2, hσ3']
  · rw [hr2, hσ3']
  · have h3 : RqDomPrio σ3 := hrq.ofCells hcells
    rw [hr2]
    exact h3.ofTcbRepl hx rfl rfl


theorem TFrame.and {R S : State Unit → Prop} (a : TFrame R) (b : TFrame S) : TFrame (fun σ => R σ ∧ S σ) :=
  ⟨fun σ σ' k h => ⟨a.keep σ σ' k h.1, b.keep σ σ' k h.2⟩, fun σ σ' hk hid h => ⟨a.kh σ σ' hk hid h.1, b.kh σ σ' hk hid h.2⟩,
   fun σ p x x' hx hst h => ⟨a.repl σ p x x' hx hst h.1, b.repl σ p x x' hx hst h.2⟩⟩

theorem curNe_of_noSc {σ : State Unit} {d : ObjRef} (h : FIA σ) (hS : ScIs d none σ) :
    σ.curThread ≠ d ∨ ¬(σ.schedulerAction = .resumeCurThread ∧ σ.curThread ≠ σ.idleThread) := by
  by_cases hc : σ.schedulerAction = .resumeCurThread ∧ σ.curThread ≠ σ.idleThread
  · left
    obtain ⟨⟨z, sc, e, es, -⟩, -⟩ := h.1.act hc.1 hc.2
    intro hcd
    rw [hcd] at e
    rw [hS z e] at es
    cases es
  · exact Or.inr hc

theorem FIX.ofSt {σ : State Unit} {t : ObjRef} {ts : ThreadState} (h : FIX (fun _ => False) (fun u => u = t) σ)
    (hs : StIs t ts σ) (hb : BlockedTsA ts = false) : FIA σ :=
  ⟨⟨h.1.rq, fun e1 e2 => h.1.act e1 e2 id, fun u x sc e1 e2 e3 => h.1.blk u x sc e1 e2 e3 (fun hu => by
      subst hu; rw [hs x e1, hb] at e2; cases e2)⟩, h.2⟩

instance (p : ObjRef) : CPresInst (getNotification (Z := Unit) p) := ⟨getSimpleKo_cells _ p⟩

/-- The donate-and-resume of `maybeDonateSc` keeps `FIA`. -/
theorem donateResume_fia (scPtr dest : ObjRef) {ts : ThreadState} (hts : BlockedTsA ts = false)
    (R : State Unit → Prop) (F : TFrame R) :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ R σ ∧ StIs dest ts σ ∧ ScIs dest none σ ∧
        (∀ y k, σ.kheap scPtr = some (.schedContext y k) → y.scTcb = none))
      (do schedContextDonate (Z := Unit) scPtr dest
          schedContextResume scPtr)
      (fun _ σ => FIA σ ∧ R σ) := by
  intro σ hσ r hr
  obtain ⟨hI, hD, hR, hSt, hS, hO⟩ := hσ
  obtain ⟨⟨u, σ1⟩, h1, h2⟩ := mem_bindA.1 hr
  have F' : TFrame (fun σ => R σ ∧ StIs dest ts σ) := F.and (StIs.frame dest ts)
  obtain ⟨hF, ⟨hR1, hSt1⟩, ⟨y0, k0, hk0, hv0⟩, hc1, ha1, hi1, hD1⟩ :=
    donateNone_fia scPtr dest (fun σ => R σ ∧ StIs dest ts σ) F' σ σ ⟨rfl, hI, hS, hO, hR, hSt⟩ ⟨u, σ1⟩ h1
  have hI1 : FIA σ1 := FIX.ofSt hF hSt1 hts
  have hne := curNe_of_noSc hI hS
  refine schedContextResume_fia scPtr R (fun σ σ' hk hid h => F.kh σ σ' hk hid h) σ1
    ⟨hI1, hD1 hD, hR1, fun y k t' hk' hv => ?_⟩ r h2
  rw [hk0] at hk'
  have e := Option.some.inj hk'
  injection e with e1 e2
  subst e1
  rw [hv0] at hv
  have hd : t' = dest := (Option.some.inj hv).symm
  show σ1.curThread ≠ t' ∨ ¬(σ1.schedulerAction = .resumeCurThread ∧ σ1.curThread ≠ σ1.idleThread)
  rw [hd, hc1, ha1, hi1]
  exact hne

/-- **`maybe_donate_sc` keeps `FIA`** (the thread is already in a non-blocked state). -/
theorem maybeDonateSc_fia (dest n : ObjRef) {ts : ThreadState} (hts : BlockedTsA ts = false) (R : State Unit → Prop) (F : TFrame R) :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ R σ ∧ StIs dest ts σ) (maybeDonateSc (Z := Unit) dest n)
      (fun _ σ => FIA σ ∧ R σ) := by
  unfold maybeDonateSc
  refine HT.bind (Q := fun scOpt σ => FIA σ ∧ RqDomPrio σ ∧ R σ ∧ StIs dest ts σ ∧ ScIs dest scOpt σ)
    ?_ fun scOpt => ?_
  · unfold getTcbObjRef
    exact HT.threadGet _ dest fun σ hσ x hx => ⟨hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2, fun y hy => by
      rw [hx] at hy
      have : x = y := KernelObject.tcb.inj (Option.some.inj hy)
      subst this; rfl⟩
  refine HT.when (fun hc => ?_) (fun _ σ h => ⟨h.1, h.2.2.1⟩)
  subst hc
  have T0 : ∀ {β : Type} {m : SMonad Unit β}, TPres m → CPres m →
      HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ R σ ∧ StIs dest ts σ ∧ ScIs dest none σ) m
        (fun _ σ => FIA σ ∧ RqDomPrio σ ∧ R σ ∧ StIs dest ts σ ∧ ScIs dest none σ) := fun h1 h2 =>
    HT.mono (HT.ofTC h1 h2 (fun σ => R σ ∧ StIs dest ts σ ∧ ScIs dest none σ)
      (fun σ σ' k h => ⟨F.keep σ σ' k h.1, (StIs.frame dest ts).keep σ σ' k h.2.1, h.2.2.ofTKeep k⟩))
      (fun σ h => ⟨h.1, ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, h.2.1⟩) (fun _ σ h => ⟨h.1, h.2.2, h.2.1.1, h.2.1.2.1, h.2.1.2.2⟩)
  refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ R σ ∧ StIs dest ts σ ∧ ScIs dest none σ)
    (T0 (by unfold getNtfnObjRef getSkObjRef; tpres) (by unfold getNtfnObjRef getSkObjRef; cpres)) fun nsc => ?_
  cases nsc with
  | none => exact HT.pure () (fun σ h => ⟨h.1, h.2.2.1⟩)
  | some scPtr =>
    show HT _ ((do let scTcb ← getScObjRef SchedContext.scTcb scPtr
                   NonDet.when (scTcb = none) (do schedContextDonate scPtr dest; schedContextResume scPtr))) _
    refine HT.bind (Q := fun scTcb σ => (FIA σ ∧ RqDomPrio σ ∧ R σ ∧ StIs dest ts σ ∧ ScIs dest none σ) ∧
      (scTcb = none → ∀ y k, σ.kheap scPtr = some (.schedContext y k) → y.scTcb = none)) ?_ fun scTcb => ?_
    · intro σ hσ r hr
      obtain ⟨hs, y, k, hk, hv⟩ := getScObjRef_mem hr
      obtain ⟨a, s'⟩ := r
      simp only at hs hv ⊢
      subst hs
      refine ⟨hσ, fun hn y' k' hk' => ?_⟩
      rw [hk] at hk'
      have e := Option.some.inj hk'
      injection e with e1 e2
      subst e1
      rw [← hv]; exact hn
    · refine HT.when (fun hn => ?_) (fun _ σ h => ⟨h.1.1, h.1.2.2.1⟩)
      exact HT.mono (donateResume_fia scPtr dest hts R F)
        (fun σ h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2, h.2 hn⟩) (fun _ _ h => h)


/-! ## `updateWaitingNtfn` -/

/-- Every TCB's state is as in `σ0`, but for the thread `t0`. -/
def KE0 (t0 : ObjRef) (σ0 σ : State Unit) : Prop :=
  ∀ p x', σ.kheap p = some (.tcb x') → p ≠ t0 → ∃ x, σ0.kheap p = some (.tcb x) ∧ x'.tcbState = x.tcbState

theorem KE0.refl (t0 : ObjRef) (σ0 : State Unit) : KE0 t0 σ0 σ0 := fun _ x' h _ => ⟨x', h, rfl⟩

/-- `KE0` together with the idle thread of `σ0`. -/
def KI (t0 : ObjRef) (σ0 σ : State Unit) : Prop := KE0 t0 σ0 σ ∧ σ.idleThread = σ0.idleThread

theorem KI.refl (t0 : ObjRef) (σ0 : State Unit) : KI t0 σ0 σ0 := ⟨KE0.refl t0 σ0, rfl⟩

theorem KI.frame (t0 : ObjRef) (σ0 : State Unit) : TFrame (KI t0 σ0) :=
  ⟨fun σ σ' k h => ⟨fun p x' hx hp => by
      obtain ⟨x, e, -, st⟩ := k.2.2.2.2.2.1 p x' hx
      obtain ⟨x0, e0, st0⟩ := h.1 p x e hp
      exact ⟨x0, e0, st.trans st0⟩, k.2.2.2.1.trans h.2⟩,
   fun σ σ' hk hid h => ⟨fun p x' hx hp => h.1 p x' (by rw [hk] at hx; exact hx) hp, hid.trans h.2⟩,
   fun σ p x x' hx hst h => ⟨fun q y hy hq => by
      by_cases e : q = p
      · subst e
        have : x' = y := by simpa using hy
        subst this
        obtain ⟨x0, e0, st0⟩ := h.1 q x hx hq
        exact ⟨x0, e0, hst.trans st0⟩
      · exact h.1 q y (by simpa [Function.update_of_ne e] using hy) hq, h.2⟩⟩

theorem IdleSt.ofKI {σ0 σ : State Unit} {t0 : ObjRef} (hI : IdleSt σ0) (hk : KI t0 σ0 σ)
    (hne : t0 ≠ σ0.idleThread) : IdleSt σ := fun x hx => by
  rw [hk.2] at hx
  obtain ⟨x0, e0, st0⟩ := hk.1 _ x hx hne.symm
  rw [st0]; exact hI x0 e0

theorem asUser_spec {α : Type} {t : ObjRef} {f : UserMonad α} {σ : State Unit} {r : α × State Unit}
    (h : r ∈ (asUser (Z := Unit) t f σ).1) :
    ∃ x uc', σ.kheap t = some (.tcb x) ∧
      r.2 = { σ with kheap := Function.update σ.kheap t (some (.tcb { x with tcbArch := archTcbContextSet uc' x.tcbArch })) } := by
  obtain ⟨y1, hy1, hr⟩ := h
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy1
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1'
    have e1 : y1 = (x, σ) := hy1'
    subst e1
    obtain ⟨y2, hy2, hr⟩ := hr
    have e2 : y2 = (archTcbContextGet x.tcbArch, σ) := hy2
    subst e2
    obtain ⟨⟨⟨a, uc'⟩, s3⟩, hy3, hr⟩ := hr
    have e3 : s3 = σ := hy3.2
    subst e3
    obtain ⟨y4, hy4, hr⟩ := hr
    have e4 : y4 = ({ x with tcbArch := archTcbContextSet uc' x.tcbArch }, s3) := hy4
    subst e4
    obtain ⟨y5, hy5, hr⟩ := hr
    obtain ⟨ko, hko, hr5⟩ := setObject_memA hy5
    have e6 : r = (a, y5.2) := hr
    exact ⟨x, uc', getTcb_kheapA hg, by rw [e6]; exact hr5⟩

theorem asUserD {α : Type} (t : ObjRef) (f : UserMonad α) (R : State Unit → Prop)
    (hR : ∀ σ σ', TKeepA σ σ' → R σ → R σ') :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ R σ) (asUser (Z := Unit) t f)
      (fun _ σ => FIA σ ∧ RqDomPrio σ ∧ R σ) := by
  intro σ hσ r hr
  obtain ⟨x, uc', hx, hr2⟩ := asUser_spec hr
  have k := asUser_tpres t f σ r hr
  refine ⟨hσ.1.ofTKeep k, ?_, hR σ _ k hσ.2.2⟩
  rw [hr2]
  exact hσ.2.1.ofTcbRepl hx rfl rfl

theorem setThreadStateD (r : ObjRef) (ts : ThreadState) (hts : BlockedTsA ts = false) (R : State Unit → Prop)
    (hT : ∀ σ x, σ.kheap r = some (.tcb x) → R σ →
      R { σ with kheap := Function.update σ.kheap r (some (.tcb { x with tcbState := ts })) })
    (hA : ∀ σ a, R σ → R { σ with schedulerAction := a }) :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ R σ) (setThreadState (Z := Unit) r ts)
      (fun _ σ => FIA σ ∧ RqDomPrio σ ∧ R σ ∧ StIs r ts σ) := by
  unfold Fl4SpecA64.setThreadState Fl4SpecA64.setThreadStateAct
  refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ R σ ∧ StIs r ts σ) ?_ fun _ => ?_
  · intro σ hσ r' hr
    obtain ⟨x, hx, hr2⟩ := threadSet_spec hr
    rw [hr2]
    refine ⟨hσ.1.ofTcbUpd hx (x' := { x with tcbState := ts }) rfl (fun hb => by rw [hts] at hb; cases hb),
      hσ.2.1.ofTcbRepl hx rfl rfl, hT σ x hx hσ.2.2, fun y hy => ?_⟩
    have : ({ x with tcbState := ts } : Tcb) = y := by simpa using hy
    rw [← this]
  · refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ R σ ∧ StIs r ts σ) (HT.gets _ fun σ hσ => hσ) fun cur => ?_
    refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ R σ ∧ StIs r ts σ) (HT.gets _ fun σ hσ => hσ) fun act => ?_
    refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ R σ ∧ StIs r ts σ) (HT.gets _ fun σ hσ => hσ) fun sched => ?_
    exact HT.when (fun _ => HT.mono (HT.setAct .chooseNewThread (by intro e; cases e)
      (fun σ => RqDomPrio σ ∧ R σ ∧ StIs r ts σ) (fun σ a h => ⟨h.1, hA σ a h.2.1, h.2.2⟩))
      (fun σ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩) (fun _ _ h => h)) (fun _ σ hσ => hσ)

theorem refillCheckT_fia (scOpt : Option ObjRef) (R : State Unit → Prop) (hR : ∀ σ σ', TKeepA σ σ' → R σ → R σ') :
    HT (fun σ => FIA σ ∧ R σ) (ifSporadicCurScTestRefillUnblockCheck (Z := Unit) scOpt)
      (fun _ σ => FIA σ ∧ R σ) :=
  HT.ofTPres (by unfold ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck; tpres) R hR

instance (p : ObjRef) (e : Notification) : CPresInst (setNotification (Z := Unit) p e) :=
  ⟨setSimpleKo_cells _ nsko_ntfn p e⟩

/-- **The wake-up tail** shared by `update_waiting_ntfn` and the bound-thread arm of `send_signal`: the woken thread
`dest` (blocked before, with an active bound SC) becomes `running`, may be donated the notification's SC, and may be
switched to. -/
theorem wakeTail_fia (dest n : ObjRef) (badge : Badge) (σ0 : State Unit) :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ (KI dest σ0 σ ∧ BAs [dest] σ))
      (do setThreadState (Z := Unit) dest .running
          asUser dest (setRegister badge_register badge)
          maybeDonateSc dest n
          let sched ← NonDet.gets (schedulable dest)
          NonDet.when sched <| possibleSwitchTo dest
          let scopt ← getTcbObjRef Tcb.tcbSchedContext dest
          ifSporadicCurScTestRefillUnblockCheck scopt)
      (fun _ σ => FIA σ ∧ KI dest σ0 σ) := by
  have FK : TFrame (KI dest σ0) := KI.frame dest σ0
  have FR_keep : ∀ σ σ', TKeepA σ σ' → (KI dest σ0 σ ∧ BAs [dest] σ) → (KI dest σ0 σ' ∧ BAs [dest] σ') :=
    fun σ σ' k h => ⟨FK.keep σ σ' k h.1, h.2.ofTKeep k⟩
  refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ (KI dest σ0 σ ∧ BAs [dest] σ) ∧ StIs dest .running σ)
    (setThreadStateD dest .running rfl (fun σ => KI dest σ0 σ ∧ BAs [dest] σ) ?_ ?_) fun _ => ?_
  · intro σ x hx h
    refine ⟨⟨fun p y hy hp => ?_, h.1.2⟩, ?_⟩
    · by_cases e : p = dest
      · exact absurd e hp
      · exact h.1.1 p y (by simpa [Function.update_of_ne e] using hy) hp
    · exact h.2.tcbUpd hx rfl
  · intro σ a h
    exact ⟨h.1, h.2.act a⟩
  refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ (KI dest σ0 σ ∧ BAs [dest] σ) ∧ StIs dest .running σ)
    (HT.mono (asUserD dest _ (fun σ => (KI dest σ0 σ ∧ BAs [dest] σ) ∧ StIs dest .running σ)
      (fun σ σ' k h => ⟨FR_keep σ σ' k h.1, (StIs.frame dest .running).keep σ σ' k h.2⟩))
      (fun σ h => ⟨h.1, h.2.1, h.2.2⟩) (fun _ σ h => ⟨h.1, h.2.1, h.2.2⟩)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ KI dest σ0 σ)
    (HT.mono (maybeDonateSc_fia dest n (ts := .running) rfl (KI dest σ0) FK) (fun σ h => ⟨h.1, h.2.1, h.2.2.1.1, h.2.2.2⟩)
      (fun _ _ h => h)) fun _ => ?_
  refine HT.bind (Q := fun sched σ => (FIA σ ∧ KI dest σ0 σ) ∧ sched = schedulable dest σ)
    (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun sched => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ KI dest σ0 σ) ?_ fun _ => ?_
  · refine HT.when (fun hs => ?_) (fun _ σ h => h.1)
    exact HT.mono (possibleSwitchTo_fia' dest (KI dest σ0) (fun σ f h => h) (fun σ a h => h))
      (fun σ h => ⟨h.1.1, BoundActive.ofAct (schedulable_actA (by rw [← h.2]; exact hs)).1, h.1.2⟩)
      (fun _ _ h => h)
  refine HT.bind (Q := fun _ σ => FIA σ ∧ KI dest σ0 σ)
    (HT.ofTPres (by unfold getTcbObjRef; tpres) (KI dest σ0) FK.keep) fun scopt => ?_
  exact refillCheckT_fia scopt (KI dest σ0) FK.keep


theorem HT.pure_bind {α β : Type} {a : α} {f : α → SMonad Unit β} {P : State Unit → Prop}
    {Q : β → State Unit → Prop} (h : HT P (f a) Q) : HT P ((Pure.pure a : SMonad Unit α) >>= f) Q :=
  fun σ hσ r hr => by
    obtain ⟨x, hx, hr2⟩ := mem_bindA.1 hr
    have : x = (a, σ) := hx
    subst this
    exact h σ hσ r hr2

/-- **`update_waiting_ntfn` keeps `FIA`**, the woken head `the queue.head?` blocked and its state alone changed. -/
theorem updateWaitingNtfn_fia (n : ObjRef) (queue : List ObjRef) (badge : Badge) (σ0 : State Unit) :
    HT (fun σ => σ = σ0 ∧ FIA σ ∧ RqDomPrio σ ∧ queue ≠ [] ∧
        (∀ x, σ.kheap (the queue.head?) = some (.tcb x) → BlockedTsA x.tcbState = true))
      (updateWaitingNtfn (Z := Unit) n queue badge)
      (fun _ σ => FIA σ ∧ KI (the queue.head?) σ0 σ) := by
  unfold updateWaitingNtfn
  refine HT.bind (Q := fun _ σ => σ = σ0 ∧ FIA σ ∧ RqDomPrio σ ∧
      (∀ x, σ.kheap (the queue.head?) = some (.tcb x) → BlockedTsA x.tcbState = true))
    (HT.assert fun _ σ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩) fun _ => ?_
  refine HT.pure_bind ?_
  generalize (the queue.head?) = dest
  have FK : TFrame (KI dest σ0) := KI.frame dest σ0
  have FR_keep : ∀ σ σ', TKeepA σ σ' → (KI dest σ0 σ ∧ BAs [dest] σ) → (KI dest σ0 σ' ∧ BAs [dest] σ') :=
    fun σ σ' k h => ⟨FK.keep σ σ' k h.1, h.2.ofTKeep k⟩
  have pre : ∀ σ, (σ = σ0 ∧ FIA σ ∧ RqDomPrio σ ∧
      (∀ x, σ.kheap dest = some (.tcb x) → BlockedTsA x.tcbState = true)) →
      FIA σ ∧ RqDomPrio σ ∧ (KI dest σ0 σ ∧ BAs [dest] σ) := by
    intro σ ⟨hs, hI, hD, hb⟩
    subst hs
    refine ⟨hI, hD, KI.refl dest σ, fun u hu x sc e hs => ?_⟩
    have hu' : u = dest := List.mem_singleton.1 hu
    subst hu'
    obtain ⟨y, k, ey, ea⟩ := hI.1.blk _ x sc e (hb x e) hs
    exact ⟨x, sc, e, hs, y, k, ey, ea⟩
  refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ (KI dest σ0 σ ∧ BAs [dest] σ))
    (HT.mono (HT.ofTC (R := fun σ => KI dest σ0 σ ∧ BAs [dest] σ) (by unfold tcbNtfnDequeue; tpres)
      (by unfold tcbNtfnDequeue; cpres) FR_keep)
      (fun σ h => by have := pre σ h; exact ⟨this.1, this.2.2, this.2.1⟩)
      (fun _ σ h => ⟨h.1, h.2.2, h.2.1⟩)) fun _ => ?_
  exact wakeTail_fia dest n badge σ0


/-! ## `cancelIpc` of a receive-blocked thread, and `sendSignal` -/

theorem HT.ofTC' {α : Type} {m : SMonad Unit α} (h1 : TPres m) (h2 : CPres m) (R : State Unit → Prop)
    (hR : ∀ σ σ', TKeepA σ σ' → R σ → R σ') :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ R σ) m (fun _ σ => FIA σ ∧ RqDomPrio σ ∧ R σ) :=
  HT.mono (HT.ofTC h1 h2 R hR) (fun σ h => ⟨h.1, h.2.2, h.2.1⟩) (fun _ σ h => ⟨h.1, h.2.2, h.2.1⟩)

instance (p : ObjRef) : CPresInst (getEndpoint (Z := Unit) p) := ⟨getSimpleKo_cells _ p⟩
instance (p : ObjRef) (e : Endpoint) : CPresInst (setEndpoint (Z := Unit) p e) :=
  ⟨setSimpleKo_cells _ nsko_ep p e⟩

theorem IdleSt.ofTKeep {σ σ' : State Unit} (h : IdleSt σ) (k : TKeepA σ σ') : IdleSt σ' := fun x hx => by
  rw [k.2.2.2.1] at hx
  obtain ⟨x0, e0, -, st0⟩ := k.2.2.2.2.2.1 _ x hx
  rw [st0]; exact h x0 e0

/-- `replyUnlinkTcb t r` keeps `FIA`, `RqDomPrio` and the frame `KI t σ0 ∧ BAs [t]`. -/
theorem replyUnlinkTcbD (t r : ObjRef) (σ0 : State Unit) :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ)) (replyUnlinkTcb (Z := Unit) t r)
      (fun _ σ => FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ)) := by
  unfold replyUnlinkTcb
  have FK : TFrame (KI t σ0) := KI.frame t σ0
  have keep : ∀ σ σ', TKeepA σ σ' → (KI t σ0 σ ∧ BAs [t] σ) → (KI t σ0 σ' ∧ BAs [t] σ') :=
    fun σ σ' k h => ⟨FK.keep σ σ' k h.1, h.2.ofTKeep k⟩
  have T : ∀ {β : Type} {m : SMonad Unit β}, TPres m → CPres m →
      HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ)) m
        (fun _ σ => FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ)) := fun h1 h2 => HT.ofTC' h1 h2 _ keep
  refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ)) (T (by tpres) (by cpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ)) (T (by tpres) (by cpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ)) (T (by tpres) (by cpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ)) (T (by tpres) (by cpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ)) (T (by tpres) (by cpres)) fun _ => ?_
  exact HT.mono (setThreadStateD t .inactive rfl (fun σ => KI t σ0 σ ∧ BAs [t] σ) (fun σ x hx h => by
      refine ⟨⟨fun p y hy hp => ?_, h.1.2⟩, h.2.tcbUpd hx rfl⟩
      by_cases e : p = t
      · exact absurd e hp
      · exact h.1.1 p y (by simpa [Function.update_of_ne e] using hy) hp)
    (fun σ a h => ⟨h.1, h.2.act a⟩))
    (fun σ h => h) (fun _ σ h => ⟨h.1, h.2.1, h.2.2.1⟩)

/-- The thread's TCB (if any) is receive-blocked. -/
def RecvSt (c : ObjRef) (σ : State Unit) : Prop :=
  ∀ x, σ.kheap c = some (.tcb x) → ∃ ep rp d, x.tcbState = .blockedOnReceive ep rp d

/-- **`cancel_ipc` of a receive-blocked thread keeps `FIA`.** -/
theorem cancelIpcRecv_fia (t : ObjRef) (σ0 : State Unit) :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ) ∧ RecvSt t σ) (cancelIpc (Z := Unit) t)
      (fun _ σ => FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ)) := by
  unfold cancelIpc
  have FK : TFrame (KI t σ0) := KI.frame t σ0
  have keep : ∀ σ σ', TKeepA σ σ' → (KI t σ0 σ ∧ BAs [t] σ) → (KI t σ0 σ' ∧ BAs [t] σ') :=
    fun σ σ' k h => ⟨FK.keep σ σ' k h.1, h.2.ofTKeep k⟩
  refine HT.bind (Q := fun st σ => (FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ)) ∧
      ∃ ep rp d, st = .blockedOnReceive ep rp d) ?_ fun st => ?_
  · show HT _ (threadGet (Z := Unit) Tcb.tcbState t) _
    exact HT.threadGet _ t fun σ hσ x hx => ⟨⟨hσ.1, hσ.2.1, hσ.2.2.1⟩, hσ.2.2.2 x hx⟩
  refine HT.bind (Q := fun _ σ => (FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ)) ∧
      ∃ ep rp d, st = .blockedOnReceive ep rp d) ?_ fun _ => ?_
  · intro σ hσ r hr
    obtain ⟨x, hx, hr2⟩ := threadSet_spec hr
    rw [hr2]
    exact ⟨⟨hσ.1.1.ofTcbUpd hx (x' := { x with tcbFault := none }) rfl (fun _ => rfl),
      hσ.1.2.1.ofTcbRepl hx rfl rfl,
      ⟨FK.repl σ t x { x with tcbFault := none } hx rfl hσ.1.2.2.1, hσ.1.2.2.2.tcbUpd hx rfl⟩⟩, hσ.2⟩
  cases st with
  | blockedOnReceive ep rp d =>
    dsimp only
    unfold blockedCancelIpc getBlockingObject
    refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ))
      (HT.assertOpt _ fun a _ σ hσ => hσ.1) fun epptr => ?_
    refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ))
      (HT.ofTC' (by unfold tcbEpDequeue; tpres) (by unfold tcbEpDequeue; cpres) _ keep) fun _ => ?_
    cases rp with
    | none =>
      dsimp only
      exact HT.mono (setThreadStateD t .inactive rfl (fun σ => KI t σ0 σ ∧ BAs [t] σ) (fun σ x hx h => by
          refine ⟨⟨fun p y hy hp => ?_, h.1.2⟩, h.2.tcbUpd hx rfl⟩
          by_cases e : p = t
          · exact absurd e hp
          · exact h.1.1 p y (by simpa [Function.update_of_ne e] using hy) hp)
        (fun σ a h => ⟨h.1, h.2.act a⟩)) (fun σ h => h) (fun _ σ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    | some r =>
      dsimp only
      refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ (KI t σ0 σ ∧ BAs [t] σ))
        (replyUnlinkTcbD t r σ0) fun _ => ?_
      exact HT.mono (setThreadStateD t .inactive rfl (fun σ => KI t σ0 σ ∧ BAs [t] σ) (fun σ x hx h => by
          refine ⟨⟨fun p y hy hp => ?_, h.1.2⟩, h.2.tcbUpd hx rfl⟩
          by_cases e : p = t
          · exact absurd e hp
          · exact h.1.1 p y (by simpa [Function.update_of_ne e] using hy) hp)
        (fun σ a h => ⟨h.1, h.2.act a⟩)) (fun σ h => h) (fun _ σ h => ⟨h.1, h.2.1, h.2.2.1⟩)
  | _ => exact fun σ hσ _ _ => absurd hσ.2 (by rintro ⟨ep, rp, d, h⟩; cases h)

/-- A notification's waiting-queue members are TCBs blocked on it. -/
def SigQ (n : ObjRef) (σ : State Unit) : Prop :=
  ∀ x q t, σ.kheap n = some (.notification x) → x.ntfnObj = .waitingNtfn q → t ∈ q →
    ∃ y, σ.kheap t = some (.tcb y) ∧ y.tcbState = .blockedOnNotification n

theorem HT.ntfnSet {m : SMonad Unit Unit} (h : TPres m) (P : State Unit → Prop)
    (hP : ∀ σ, P σ → FIA σ ∧ IdleSt σ) : HT P m (fun _ σ => FIA σ ∧ IdleSt σ) :=
  fun σ hσ r hr => ⟨(hP σ hσ).1.ofTKeep (h σ r hr), (hP σ hσ).2.ofTKeep (h σ r hr)⟩

/-- **`send_signal` keeps `FIA` and `IdleSt`**, given the waiting queue's members are blocked on the notification. -/
theorem sendSignal_fia (n : ObjRef) (badge : Badge) (σ0 : State Unit) :
    HT (fun σ => σ = σ0 ∧ FIA σ ∧ RqDomPrio σ ∧ IdleSt σ ∧ SigQ n σ) (sendSignal (Z := Unit) n badge)
      (fun _ σ => FIA σ ∧ IdleSt σ) := by
  unfold sendSignal
  refine HT.bind (Q := fun ntfn σ => (σ = σ0 ∧ FIA σ ∧ RqDomPrio σ ∧ IdleSt σ ∧ SigQ n σ) ∧
      σ.kheap n = some (.notification ntfn)) ?_ fun ntfn => ?_
  · intro σ hσ r hr
    obtain ⟨hk, hs⟩ := getNotification_mem hr
    obtain ⟨a, s'⟩ := r
    simp only at hk hs ⊢
    subst hs
    exact ⟨hσ, hk⟩
  have nsArm : ∀ (o : Notification), HT (fun σ => (σ = σ0 ∧ FIA σ ∧ RqDomPrio σ ∧ IdleSt σ ∧ SigQ n σ) ∧
        σ.kheap n = some (.notification ntfn))
      (setNotification (Z := Unit) n o) (fun _ σ => FIA σ ∧ IdleSt σ) := fun o =>
    HT.ntfnSet (by tpres) _ fun σ h => ⟨h.1.2.1, h.1.2.2.2.1⟩
  rcases ntfn with ⟨o, bt, nsc⟩
  cases o with
  | idleNtfn =>
    cases bt with
    | none => exact nsArm _
    | some tcb =>
      dsimp only
      refine HT.bind (Q := fun st σ => ((σ = σ0 ∧ FIA σ ∧ RqDomPrio σ ∧ IdleSt σ ∧ SigQ n σ) ∧
          σ.kheap n = some (.notification { ntfnObj := .idleNtfn, ntfnBoundTcb := some tcb, ntfnSc := nsc })) ∧
          ∃ x, σ.kheap tcb = some (.tcb x) ∧ x.tcbState = st) ?_ fun st => ?_
      · show HT _ (threadGet (Z := Unit) Tcb.tcbState tcb) _
        exact HT.threadGet _ tcb fun σ hσ x hx => ⟨hσ, x, hx, rfl⟩
      refine HT.ite (fun hc => ?_) (fun hc => HT.mono (nsArm _) (fun σ h => h.1) (fun _ _ h => h))
      cases st with
      | blockedOnReceive ep rp d =>
        intro σ hσ r hr
        obtain ⟨⟨⟨hs, hI, hD, hid, hq⟩, hk⟩, x, hx, hst⟩ := hσ
        subst hs
        have hBA : BAs [tcb] σ := fun u hu y sc e hsc => by
          have hu' : u = tcb := List.mem_singleton.1 hu
          subst hu'
          rw [hx] at e
          have := KernelObject.tcb.inj (Option.some.inj e)
          subst this
          obtain ⟨y', k, ey, ea⟩ := hI.1.blk u x sc hx (by rw [hst]; rfl) hsc
          exact ⟨x, sc, hx, hsc, y', k, ey, ea⟩
        have hrecv : RecvSt tcb σ := fun y hy => by
          rw [hx] at hy
          have := KernelObject.tcb.inj (Option.some.inj hy)
          subst this
          exact ⟨ep, rp, d, hst⟩
        obtain ⟨⟨u, σ1⟩, h1, h2⟩ := mem_bindA.1 hr
        have hC := cancelIpcRecv_fia tcb σ σ ⟨hI, hD, ⟨KI.refl tcb σ, hBA⟩, hrecv⟩ ⟨u, σ1⟩ h1
        obtain ⟨hF, hKI⟩ := wakeTail_fia tcb n badge σ σ1 hC r h2
        refine ⟨hF, hid.ofKI hKI ?_⟩
        intro he
        rw [he] at hx
        have := hid x hx
        rw [hst] at this
        cases this
      | _ => simp [receiveBlocked] at hc
  | waitingNtfn q =>
    dsimp only
    rcases q with _ | ⟨h, tl⟩
    · intro σ hσ r hr
      unfold updateWaitingNtfn at hr
      obtain ⟨x, hx, -⟩ := mem_bindA.1 hr
      exact absurd rfl hx.1
    · intro σ hσ r hr
      obtain ⟨⟨hs, hI, hD, hid, hq⟩, hk⟩ := hσ
      subst hs
      obtain ⟨y, hy, hst⟩ := hq _ (h :: tl) h hk rfl (List.mem_cons_self ..)
      have hb : ∀ x, σ.kheap (the (h :: tl).head?) = some (.tcb x) → BlockedTsA x.tcbState = true := fun x hx => by
        change σ.kheap h = some (.tcb x) at hx
        rw [hy] at hx
        have := KernelObject.tcb.inj (Option.some.inj hx)
        subst this
        rw [hst]; rfl
      obtain ⟨hF, hKI⟩ := updateWaitingNtfn_fia n (h :: tl) badge σ σ ⟨rfl, hI, hD, List.cons_ne_nil _ _, hb⟩ r hr
      refine ⟨hF, hid.ofKI hKI ?_⟩
      intro he
      change h = σ.idleThread at he
      rw [he] at hy
      have := hid y hy
      rw [hst] at this
      cases this
  | activeNtfn b' => exact nsArm _


/-! ## The timer fires: `hAwk` and `IdleSt` at every post-fire state -/

/-- **F8 and the idle thread across `fl4TimerFires`** (queue items 1 and 3): from `FIA` and `IdleSt` at `σ0`, given at
every post-fire state `RqDomPrio` and that notification wait queues hold blocked threads (`SigQ`), `FIA` and `IdleSt`
at every post-fire state. -/
theorem fires_fia {σ0 : State Unit} (hI : FIA σ0) (hid : IdleSt σ0)
    (hD : ∀ σ1, fl4TimerFires σ0 σ1 → RqDomPrio σ1)
    (hQ : ∀ σ1 n, fl4TimerFires σ0 σ1 → SigQ n σ1) :
    ∀ σ1, fl4TimerFires σ0 σ1 → FIA σ1 ∧ IdleSt σ1 := by
  intro σ1 hf
  induction hf with
  | refl => exact ⟨hI, hid⟩
  | @tail b c hab hbc ih =>
    obtain ⟨σm, hm, hc⟩ := hbc
    have hm' : FIA σm ∧ IdleSt σm := by
      rcases hm with e | ⟨_, _, n, bd, _, _, hs⟩
      · subst e; exact ih
      · have hmem : ((), σm) ∈ (sendSignal (Z := Unit) n bd b).1 := by rw [hs]; rfl
        exact sendSignal_fia n bd b b ⟨rfl, ih.1, hD b hab, ih.2, hQ b n hab⟩ ((), σm) hmem
    subst hc
    exact ⟨hm'.1.ofSame rfl rfl rfl rfl rfl rfl rfl, fun x hx => hm'.2 x hx⟩

/-- **`hAwk`** for `exit_spec`/`exit_noSwitch`: `FIA` after every `fl4TimerFires` outcome. -/
theorem hAwk_of {σ0 : State Unit} (hI : FIA σ0) (hid : IdleSt σ0)
    (hD : ∀ σ1, fl4TimerFires σ0 σ1 → RqDomPrio σ1)
    (hQ : ∀ σ1 n, fl4TimerFires σ0 σ1 → SigQ n σ1) : ∀ σ1, fl4TimerFires σ0 σ1 → FIA σ1 :=
  fun σ1 h => (fires_fia hI hid hD hQ σ1 h).1

/-- **`hidle`** for `exit_spec`: the idle thread's TCB is in `idleThreadState` after `fl4Schedule`. -/
theorem hidle_of (limit : Nat) (timer : State Unit → Fl4TimerView) {σ0 τ1 : State Unit} (hI : FIA σ0)
    (hid : IdleSt σ0) (hD : ∀ σ1, fl4TimerFires σ0 σ1 → RqDomPrio σ1)
    (hQ : ∀ σ1 n, fl4TimerFires σ0 σ1 → SigQ n σ1)
    (h : ((), τ1) ∈ (fl4Schedule (Z := Unit) limit timer σ0).1) :
    ∀ x, τ1.kheap τ1.idleThread = some (.tcb x) → x.tcbState = .idleThreadState :=
  fl4Schedule_idleSt limit timer (fun σ1 hf => (fires_fia hI hid hD hQ σ1 hf).2) h

end

end Fl4ProofsA64.P3.Sched
