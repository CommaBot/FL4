/-
P3 (aarch64, A64-P3-MCS gen 6): **the release queue** (ruling 23:44Z gen-6 item 1; x86 `P3/ScRelease`, ported).

* **`core_release_step`** (A64 P1 `inv_release_step`, its queue part, over `SchedCoreA`) and
  **`sched.release_enqueue.coreA`** (P1 `sched.release_enqueue.inv` + `.foot`): `release_enqueue t` keeps
  `SchedCoreA` with `t` inserted into its core's release list by `relIns`, writing inside `QFoot … RelOffs`.
* **`specInsTA`** / **`readyTimesAppend_eqA`** / **`tcbReleaseEnqueue_eqA`** (x86 `specInsT` / `readyTimesAppend_eq` /
  `tcbReleaseEnqueue_eq`): the spec's `tcb_release_enqueue` is the ordered insertion by ready time.
* **`SchedSRN.readyTime`** (x86 `readyTime_rel`): a TCB of `Z.T` bound to an active SC has the spec ready time of
  FL4's `ready_time`.
* **`release_enqueue_refinesA`** (x86 `release_enqueue_refines`): on `SchedSRN` (the release queue sorted and its
  members bound to active SCs by `ScInvA`), FL4's `release_enqueue t` of a local thread in no queue bound to an active
  SC refines `tcb_release_enqueue t` up to `reprogram_timer`; the spec's queue is FL4's new release list.

No named premise. Hypotheses: `ht`, `hon` (the local case), `h0` / `hq0` / `hr0` / `hta` (x86's: an SC, in no queue,
active).
-/
import Fl4ProofsA64.P3.ScDonRefA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

/-! ## `SchedCoreA` across a release-queue step -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T Cs : Set U64} {s : S}
  {Q : U64 → U64 → List U64} {R : U64 → List U64}

/-- **`SchedCoreA` after an operation that replaces the release list of core `c` by `ys'`** (A64 P1
`inv_release_step`, the queue part). -/
theorem core_release_step {s' : S} {t c : U64} {W ys' : List U64} {tIn : Prop}
    (h : SchedCoreA st T Cs s Q R) (hcur : L.cpu s ∈ Cs) (ht : t ∈ T) (hca : L.mem s (affA t) = c)
    (hW1 : ∀ w ∈ W, w = t ∨ w ∈ R c) (hWt : t ∈ W → ∀ c' ∈ Cs, ∀ p' : U64, p'.val < 256 → t ∉ Q c' p')
    (hw : WritesIn st s s' (L.QFoot s W c RelOffs t))
    (hRc : QueueRel (L.mem s') T .Sched (L.relQ s' c) ys')
    (hmem : ∀ y, y ∈ ys' ↔ (y = t ∧ tIn) ∨ (y ≠ t ∧ y ∈ R c))
    (hqr : (L.mem s' (inqA t) &&& sched.Q_RELEASE) ≠ 0#u64 ↔ tIn)
    (hqq : L.mem s' (inqA t) &&& sched.Q_QUEUED = L.mem s (inqA t) &&& sched.Q_QUEUED)
    (hnq : tIn → t ∉ Q c (L.mem s (prioA t))) :
    SchedCoreA st T Cs s' Q (Function.update R c ys') := by
  have hT := h.tcbs
  have hc : c ∈ Cs := hca ▸ h.aff t ht
  have hN := h.nodes c hc
  have hN' := h.nodes _ hcur
  have hW : ∀ w ∈ W, w ∈ T := fun w hw' => by
    rcases hW1 w hw' with rfl | hq
    · exact ht
    · exact h.memTR hc hq
  have haff : ∀ y ∈ T, L.mem s' (affA y) = L.mem s (affA y) := fun y hy => aff_qfoot hT hW hN hN' ht hw hy
  have hprio : ∀ y ∈ T, L.mem s' (prioA y) = L.mem s (prioA y) := fun y hy => prio_qfoot hT hW hN hN' ht hw hy
  have hinq : ∀ y ∈ T, y ≠ t → L.mem s' (inqA y) = L.mem s (inqA y) :=
    fun y hy hyt => inq_qfoot hT hW hN hN' ht hw hy hyt
  have hWQ : ∀ c' ∈ Cs, ∀ p' : U64, p'.val < 256 → ∀ y ∈ Q c' p', y ∉ W := by
    intro c' hc' p' hp' y hy hyW
    rcases hW1 y hyW with rfl | hq
    · exact hWt hyW c' hc' p' hp' hy
    · exact h.QR hc' hp' hy hc hq
  have hWR : ∀ c' ∈ Cs, c' ≠ c → ∀ y ∈ R c', y ∉ W := by
    intro c' hc' hne y hy hyW
    have e := h.inR c' hc' y hy
    rcases hW1 y hyW with rfl | hq
    · exact hne (e.symm.trans hca)
    · exact hne (e.symm.trans (h.inR c hc y hq))
  refine ⟨hT, fun c' hc' => (h.nodes c' hc').ksb hw.1, fun y hy => (haff y hy) ▸ h.aff y hy,
    fun y hy => (hprio y hy) ▸ h.prio y hy, fun c' hc' => ?_, fun c' hc' => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h.ready c' hc').qfoot hT hW hN hN' ht hw (h.nodes c' hc')
      (fun _ o ho _ => by simp only [RelOffs]; omega) (hWQ c' hc')
  · by_cases e : c' = c
    · subst e; rw [Function.update_self]; exact hRc
    · rw [Function.update_of_ne e, relQ_qfoot hT hW hN hN' ht hw (h.nodes c' hc') (fun e' => absurd e' e)]
      exact (h.release c' hc').qfoot hT hW hN hN' ht hw (fun _ => hWR c' hc' e)
  · intro c' hc' p' hp' y hy
    have := h.inQ c' hc' p' hp' y hy
    exact ⟨(haff y (h.memT hc' hp' hy)).trans this.1, (hprio y (h.memT hc' hp' hy)).trans this.2⟩
  · intro c' hc' y hy
    rcases mem_upd1.1 hy with ⟨rfl, hy'⟩ | ⟨-, hy'⟩
    · rcases (hmem y).1 hy' with ⟨rfl, -⟩ | ⟨-, hq⟩
      · exact (haff y ht).trans hca
      · exact (haff y (h.memTR hc hq)).trans (h.inR c' hc y hq)
    · exact (haff y (h.memTR hc' hy')).trans (h.inR c' hc' y hy')
  · intro y hy
    rw [haff y hy, hprio y hy]
    by_cases e : y = t
    · subst e; rw [hqq]; exact h.queued y hy
    · rw [hinq y hy e]; exact h.queued y hy
  · intro y hy
    rw [haff y hy]
    by_cases e : y = t
    · subst e
      rw [hqr, hca, Function.update_self, hmem]
      simp
    · rw [hinq y hy e, h.released y hy, mem_upd1]
      constructor
      · intro hq
        by_cases e2 : L.mem s (affA y) = c
        · left; refine ⟨e2, (hmem y).2 (Or.inr ⟨e, ?_⟩)⟩
          rw [← e2]; exact hq
        · exact Or.inr ⟨e2, hq⟩
      · rintro (⟨e3, hq⟩ | ⟨-, hq⟩)
        · rcases (hmem y).1 hq with ⟨e5, -⟩ | ⟨-, hq'⟩
          · exact absurd e5 e
          · rw [e3]; exact hq'
        · exact hq
  · intro y hy hq hr
    rw [haff y hy, hprio y hy] at hq
    rw [haff y hy] at hr
    rcases mem_upd1.1 hr with ⟨e3, hr'⟩ | ⟨-, hr'⟩
    · rcases (hmem y).1 hr' with ⟨rfl, hin⟩ | ⟨-, hr''⟩
      · rw [hca] at hq; exact hnq hin hq
      · exact h.excl y hy hq (by rw [e3]; exact hr'')
    · exact h.excl y hy hq hr'

/-- **`release_enqueue` keeps `SchedCoreA`** (A64 P1 `sched.release_enqueue.inv` + `.foot`), for a thread in no
queue: its core's release list becomes `relIns` of the ready times. -/
theorem sched.release_enqueue.coreA (t : obj.Tcb) (h : SchedCoreA st T Cs s Q R) (hcur : L.cpu s ∈ Cs)
    (ht : t ∈ T) (hq0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64)
    (hr0 : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) :
    sched.release_enqueue st s t ⦃ s' => SchedCoreA st T Cs s' Q (Function.update R (L.mem s (affA t))
        (relIns (L.rtime s) (L.rtime s t) t (R (L.mem s (affA t))))) ∧
      WritesIn st s s' (L.QFootS s (t :: R (L.mem s (affA t))) (L.mem s (affA t)) RelOffs t) ∧
      L.mem s' (inqA t) = L.mem s (inqA t) ||| sched.Q_RELEASE ⦄ := by
  have hT := h.tcbs
  have hc := h.aff t ht
  have hN := h.nodes _ hc
  have hN' := h.nodes _ hcur
  have hn := h.notR ht hr0 hc
  have h1 := sched.release_enqueue.rel s t _ hT ht hn hN hN' (h.release _ hc)
  have h2 := sched.release_enqueue.footS s t _ hT ht hn hN hN' (h.release _ hc)
  refine WP.spec_mono (WP.spec_and h1 h2) ?_
  rintro s' ⟨hRc, hwS, hinq⟩
  have hw := hwS.mono fun _ h => h.toQFoot
  refine ⟨core_release_step (W := t :: R _) (tIn := True) h hcur ht rfl (fun w hw => List.mem_cons.1 hw)
    (fun _ c' hc' p' hp' => h.notQ ht hq0 hc' hp') hw hRc
    (fun y => by rw [mem_relIns]; by_cases e : y = t <;> simp [e]) ?_ ?_
    (fun _ => h.notQ ht hq0 hc (h.prio t ht)), hwS, hinq⟩
  · rw [hinq, or_qr_qr]; simpa using qr_ne
  · rw [hinq, or_qr_qq]

end

/-! ## The spec's `tcb_release_enqueue` (x86 `ScRelease`, spec half) -/

section Spec
open Fl4SpecA64 Fl4Spec

theorem nd_bind_one'Sc {σ α β : Type} {m : NonDet σ α} {s s' : σ} {a : α} (h : m s = ({(a, s')}, False))
    (f : α → NonDet σ β) : NonDet.bind m f s = f a s' := nd_bind_oneSc h f

theorem getsThe_someSc {α : Type} {σ : State Unit} {f : State Unit → Option α} {a : α} (h : f σ = some a) :
    NonDet.getsThe f σ = ({(a, σ)}, False) := by
  simp [NonDet.getsThe, h, NonDet.assertOpt]; rfl

theorem mapM_oneSc {α β : Type} {σ : State Unit} (f : α → NonDet (State Unit) β) (g : α → β) :
    ∀ ys : List α, (∀ y ∈ ys, f y σ = ({(g y, σ)}, False)) → NonDet.mapM f ys σ = ({(ys.map g, σ)}, False)
  | [], _ => rfl
  | y :: ys, h => by
    unfold NonDet.mapM
    rw [nd_bind_one'Sc (h y List.mem_cons_self),
      nd_bind_one'Sc (mapM_oneSc f g ys fun z hz => h z (List.mem_cons_of_mem _ hz))]
    rfl

theorem zip_takeWhileSc {α β : Type} (g : α → β) (p : α × β → Bool) :
    ∀ ts : List α, ((ts.zip (ts.map g)).takeWhile p).map Prod.fst = ts.takeWhile (fun y => p (y, g y))
  | [] => rfl
  | a :: rs => by
    simp only [List.map_cons, List.zip_cons_cons, List.takeWhile_cons]
    split <;> simp [zip_takeWhileSc g p rs]

theorem zip_dropWhileSc {α β : Type} (g : α → β) (p : α × β → Bool) :
    ∀ ts : List α, ((ts.zip (ts.map g)).dropWhile p).map Prod.fst = ts.dropWhile (fun y => p (y, g y))
  | [] => rfl
  | a :: rs => by
    simp only [List.map_cons, List.zip_cons_cons, List.dropWhile_cons]
    split
    · exact zip_dropWhileSc g p rs
    · rw [List.map_cons, List.map_fst_zip (by simp)]

/-- The spec's ordered insertion of `t` (ready time `g t`) into `qs` by the ready times `g` (x86 `specInsT`). -/
def specInsTA (qs : List ObjRef) (g : ObjRef → Time) (t : ObjRef) : List ObjRef :=
  qs.takeWhile (fun y => @decide (g y ≤ g t) (Classical.propDecidable _)) ++
    t :: qs.dropWhile (fun y => @decide (g y ≤ g t) (Classical.propDecidable _))

theorem readyTimesAppend_eqA {σ : State Unit} (t : ObjRef) (qs : List ObjRef) (g : ObjRef → Time)
    (ht : readTcbReadyTime (Z := Unit) t σ = some (g t))
    (hq : ∀ y ∈ qs, readTcbReadyTime (Z := Unit) y σ = some (g y)) :
    readyTimesAppend (Z := Unit) t qs σ = ({(specInsTA qs g t, σ)}, False) := by
  unfold readyTimesAppend orderedInsert
  rw [nd_bind_oneSc (getsThe_someSc ht),
    nd_bind_oneSc (mapM_oneSc (fun t' => NonDet.getsThe (readTcbReadyTime (Z := Unit) t')) g qs
      (fun y hy => getsThe_someSc (hq y hy))),
    nd_pure_bindSc, nd_pure_bindSc]
  show ({(_, σ)}, False) = _
  congr
  simp only [List.map_append, List.map_cons, zip_takeWhileSc, zip_dropWhileSc, List.append_assoc,
    List.singleton_append, specInsTA]

/-- The spec state with the release queue replaced and `reprogram_timer` set to `b` (x86 `setRel`). -/
def setRelA (σ : State Unit) (q : List ObjRef) (b : Bool) : State Unit :=
  { σ with releaseQueue := q, reprogramTimer := b }

theorem tcbReleaseEnqueue_eqA {σ : State Unit} (t : ObjRef) (g : ObjRef → Time)
    (ht : readTcbReadyTime (Z := Unit) t σ = some (g t))
    (hq : ∀ y ∈ σ.releaseQueue, readTcbReadyTime (Z := Unit) y σ = some (g y)) :
    ∃ b, tcbReleaseEnqueue (Z := Unit) t σ = ({((), setRelA σ (specInsTA σ.releaseQueue g t) b)}, False) := by
  unfold tcbReleaseEnqueue
  rw [nd_gets_bindSc, nd_bind_oneSc (readyTimesAppend_eqA t _ g ht hq)]
  unfold setReleaseQueue
  rw [nd_bind_oneSc (show NonDet.modify (fun s : State Unit => { s with releaseQueue := specInsTA σ.releaseQueue g t })
    σ = ({((), { σ with releaseQueue := specInsTA σ.releaseQueue g t })}, False) from rfl)]
  simp only [NonDet.when]
  split
  · exact ⟨true, rfl⟩
  · exact ⟨σ.reprogramTimer, rfl⟩

end Spec

/-! ## `release_enqueue` refines `tcb_release_enqueue` -/

theorem takeWhile_map_spSc (P : Fl4SpecA64.ObjRef → Bool) (Q : U64 → Bool) :
    ∀ R : List U64, (∀ y ∈ R, P (specPtr y) = Q y) → (R.map specPtr).takeWhile P = (R.takeWhile Q).map specPtr
  | [], _ => rfl
  | a :: R, h => by
    simp only [List.map_cons, List.takeWhile_cons, h a List.mem_cons_self]
    split
    · rw [List.map_cons, takeWhile_map_spSc P Q R fun y hy => h y (List.mem_cons_of_mem _ hy)]
    · rfl

theorem dropWhile_map_spSc (P : Fl4SpecA64.ObjRef → Bool) (Q : U64 → Bool) :
    ∀ R : List U64, (∀ y ∈ R, P (specPtr y) = Q y) → (R.map specPtr).dropWhile P = (R.dropWhile Q).map specPtr
  | [], _ => rfl
  | a :: R, h => by
    simp only [List.map_cons, List.dropWhile_cons, h a List.mem_cons_self]
    split
    · exact dropWhile_map_spSc P Q R fun y hy => h y (List.mem_cons_of_mem _ hy)
    · rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The spec ready time of a TCB bound to an active SC is FL4's `ready_time`** (x86 `readyTime_rel`). -/
theorem SchedSRN.readyTimeK {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) (hk' : σ'.kheap = σ.kheap) {u : U64} (hu : u ∈ Z.T) (h0 : L.mem s (scA u) ≠ 0#u64)
    (ha : (L.rmax s (L.mem s (scA u))).val ≠ 0) :
    Fl4SpecA64.readTcbReadyTime (Z := Unit) (specPtr u) σ' = some (L.rtime s u).bv := by
  obtain ⟨x, hk, hsc⟩ := H.sch.tcb u hu
  obtain ⟨y, n, hky, hy⟩ := H.scr.sc _ (H.rest.scMem u hu h0)
  rw [← hk'] at hk hky
  replace hy := hy.act ha
  rw [readTcbReadyTime_eqA hk (by rw [hsc]; unfold optScA; rw [if_neg h0]; rfl) hky
    (by rw [hy.refills]; exact refills_neA hy.wf), refillHd_eqA hy.wf hy.refills]
  rfl

theorem SchedSRN.readyTime {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {u : U64} (hu : u ∈ Z.T) (h0 : L.mem s (scA u) ≠ 0#u64)
    (ha : (L.rmax s (L.mem s (scA u))).val ≠ 0) :
    Fl4SpecA64.readTcbReadyTime (Z := Unit) (specPtr u) σ = some (L.rtime s u).bv :=
  H.readyTimeK rfl hu h0 ha

/-- A TCB of `Z.T` bound to an active spec SC has a nonzero SC word whose `REFILL_MAX` is nonzero. -/
theorem SchedSRN.act_of {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {u : U64} (hu : u ∈ Z.T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr u) = some (.tcb x)) {p : Fl4SpecA64.ObjRef} (hp : x.tcbSchedContext = some p)
    {y : Fl4SpecA64.SchedContext} {n : Nat} (hky : σ.kheap p = some (.schedContext y n))
    (ha : Fl4SpecA64.scActive y = true) :
    L.mem s (scA u) ≠ 0#u64 ∧ (L.rmax s (L.mem s (scA u))).val ≠ 0 := by
  obtain ⟨x', hk', hsc⟩ := H.sch.tcb u hu
  rw [hk] at hk'; cases hk'
  rw [hsc] at hp
  have h0 : L.mem s (scA u) ≠ 0#u64 := fun e => by rw [e] at hp; simp [optScA] at hp
  refine ⟨h0, ?_⟩
  have hp' : scNameA m (L.mem s (scA u)) = p := by
    unfold optScA at hp; rw [if_neg h0] at hp; injection hp
  obtain ⟨y', n', hky', hy⟩ := H.scr.sc _ (H.rest.scMem u hu h0)
  rw [hp', hky] at hky'; cases hky'
  rw [hy.max]
  simp [Fl4SpecA64.scActive, Fl4SpecA64.activeSc] at ha
  omega

/-- The members of the current core's release list are TCBs of `Z.T` bound to active SCs (`ScInvA.relSc`). -/
theorem SchedSRN.relAct {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) :
    ∀ u ∈ Z.R (L.cpu s), u ∈ Z.T ∧ L.mem s (scA u) ≠ 0#u64 ∧ (L.rmax s (L.mem s (scA u))).val ≠ 0 := by
  intro u hu
  have hT := H.core.memTR H.sch.cpuCs hu
  obtain ⟨x, p, y, n, hk, hp, hky, ha⟩ :=
    H.inv.relSc (specPtr u) (by rw [H.rest.rel]; exact List.mem_map_of_mem hu)
  exact ⟨hT, H.act_of hT hk hp hky ha⟩

/-- **The current core's release list is sorted by FL4's ready times** (`ScInvA.sorted` read through
`SchedSRN.readyTime`). -/
theorem SchedSRN.relSorted {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) : TimeSorted (L.rtime s) (Z.R (L.cpu s)) := by
  have hrt : ∀ u ∈ Z.R (L.cpu s), Fl4SpecA64.readTcbReadyTime (Z := Unit) (specPtr u) σ = some (L.rtime s u).bv :=
    fun u hu => H.readyTime (H.relAct u hu).1 (H.relAct u hu).2.1 (H.relAct u hu).2.2
  have := H.inv.sorted
  rw [H.rest.rel, List.pairwise_map] at this
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) this
  unfold specRtA at hab
  rw [hrt a ha, hrt b hb] at hab
  exact hab

/-- **`release_enqueue` refines `tcb_release_enqueue`** (x86 `release_enqueue_refines`; module docstring), for a
thread on the current core with an active SC in no queue. -/
theorem release_enqueue_refinesA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (h0 : L.mem s (scA t) ≠ 0#u64) (hq0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64)
    (hr0 : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) (hta : (L.rmax s (L.mem s (scA t))).val ≠ 0) :
    sched.release_enqueue st s t ⦃ s' => ∃ b,
      Fl4SpecA64.tcbReleaseEnqueue (Z := Unit) (specPtr t) σ = ({((), setRelA σ
        ((relIns (L.rtime s) (L.rtime s t) t (Z.R (L.cpu s))).map specPtr) b)}, False) ∧
      SchedCoreA st Z.T Z.Cs s' Z.Q
        (Function.update Z.R (L.cpu s) (relIns (L.rtime s) (L.rtime s t) t (Z.R (L.cpu s)))) ∧
      WritesIn st s s' (L.QFootN s (t :: Z.R (L.cpu s)) (L.cpu s) RelOffs t) ∧
      L.mem s' (inqA t) = L.mem s (inqA t) ||| sched.Q_RELEASE ⦄ := by
  have hRel := H.rest.rel
  have hrt : ∀ u ∈ Z.R (L.cpu s), Fl4SpecA64.readTcbReadyTime (Z := Unit) (specPtr u) σ = some (L.rtime s u).bv :=
    fun u hu => H.readyTime (H.relAct u hu).1 (H.relAct u hu).2.1 (H.relAct u hu).2.2
  have hsort := H.relSorted
  set g : Fl4SpecA64.ObjRef → Fl4SpecA64.Time := fun p => (L.rtime s (fl4Ptr p)).bv with hg
  have hgs : ∀ u, g (specPtr u) = (L.rtime s u).bv := fun u => by
    show (L.rtime s (fl4Ptr (specPtr u))).bv = _
    rw [fl4Ptr_specPtr]
  obtain ⟨b, he⟩ := tcbReleaseEnqueue_eqA (σ := σ) (specPtr t) g (by rw [hgs]; exact H.readyTime ht h0 hta) (by
    rw [hRel]; intro y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
    rw [hgs]; exact hrt u hu)
  have hP : ∀ y ∈ Z.R (L.cpu s), @decide (g (specPtr y) ≤ g (specPtr t)) (Classical.propDecidable _) =
      decide (L.rtime s y ≤ L.rtime s t) :=
    fun y _ => by rw [hgs, hgs]; exact decide_eq_decide.2 (u64_le_bvSc _ _).symm
  have hq' : specInsTA σ.releaseQueue g (specPtr t) =
      (relIns (L.rtime s) (L.rtime s t) t (Z.R (L.cpu s))).map specPtr := by
    rw [relIns_eq_sorted _ _ t _ hsort, hRel]
    unfold specInsTA
    rw [takeWhile_map_spSc (fun y => @decide (g y ≤ g (specPtr t)) (Classical.propDecidable _))
        (fun y => decide (L.rtime s y ≤ L.rtime s t)) _ hP,
      dropWhile_map_spSc (fun y => @decide (g y ≤ g (specPtr t)) (Classical.propDecidable _))
        (fun y => decide (L.rtime s y ≤ L.rtime s t)) _ hP]
    simp
  refine WP.spec_mono (sched.release_enqueue.coreA t H.core H.sch.cpuCs ht hq0 hr0) ?_
  rintro s' ⟨hc', hw, hinq⟩
  have hwN := hw.qfootN_of hon
  rw [hon] at hc' hwN
  exact ⟨b, by rw [he, hq'], hc', hwN, hinq⟩

end

end

end Fl4ProofsA64.P3.Sched
