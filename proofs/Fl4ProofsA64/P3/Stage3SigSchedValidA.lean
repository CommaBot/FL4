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

end

end Fl4ProofsA64.P3.Sched
