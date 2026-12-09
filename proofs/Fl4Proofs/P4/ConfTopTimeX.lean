/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: `postpone` and `endTimeslice` in two runs** (A64 `ConfTime`, second half).
`endTimeslice` without a timeout fault appends the current thread to its ready queue or postpones it to the release queue.
Premises, single-state: [S] the current context and thread are readable, [S] `NoTimeoutPre` (no timeout fault is raised), [S] `PostponePre`
(the context's thread is readable, `RelSorted`, `SchedRead`). No [J]/[P]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfTopAgreeX
import Fl4Proofs.P4.ConfTopIrqX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- A change of one ready queue, the same in both runs, keeps the full relation. -/
theorem rqMap_readsX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (d : Domain) (p : Priority) (f : ReadyQueue → ReadyQueue) :
    ReadsEquivX aag (rqMap s d p f) (rqMap t d p f) ∧ AffectsEquivX aag l (rqMap s d p f) (rqMap t d p f) := by
  obtain ⟨a, b⟩ := rqMap_equiv hI.sched hA d p f
  exact ⟨a.reads hI.curThread hI.schedulerAction, b⟩

/-- The premises of `postpone`/`tcbReleaseEnqueue_rr` for one run: the context's bound thread is readable, the release queue is sorted, and a readable
thread reads a readable context. -/
def PostponePre (aag : PASX L) (l : L) (σ : State DetExt) : Prop :=
  (∀ sc n tp, σ.kheap σ.curSc = some (.schedContext sc n) → sc.scTcb = some tp → aag.canRead tp) ∧ RelSorted σ ∧ SchedRead aag l σ

/-- The release-queue premises only look at the heap and the release queue. -/
theorem relPre_congr (aag : PASX L) (l : L) {σ τ : State DetExt} (hk : σ.kheap = τ.kheap) (hq : σ.releaseQueue = τ.releaseQueue)
    (h : RelSorted σ ∧ SchedRead aag l σ) : RelSorted τ ∧ SchedRead aag l τ := by
  have ea : ∀ a, readTcbReadyTime (Z := DetExt) a σ = readTcbReadyTime (Z := DetExt) a τ :=
    fun a => rtOf_congr (congrFun hk a) (fun sc _ => congrFun hk sc)
  have hT : ∀ y, threadRead Tcb.tcbSchedContext y σ = threadRead Tcb.tcbSchedContext y τ := fun y => by
    unfold threadRead Lookup.oliftM
    show (getTcb y σ).bind (fun a => some a.tcbSchedContext) = (getTcb y τ).bind (fun a => some a.tcbSchedContext)
    rw [show getTcb (Z := DetExt) y σ = getTcb y τ by simp [getTcb, readObject, congrFun hk y]]
  refine ⟨?_, fun y sc hy => h.2 y sc (by rw [hT y]; exact hy)⟩
  unfold RelSorted
  rw [← hq]
  exact h.1.imp fun {a b} hab => by rw [← ea a, ← ea b]; exact hab

/-- **`postpone` of a readable scheduling context** respects the equivalence (dequeue from the ready queue, insert into the release queue, set the timer flag);
the heap and scheduler action are unchanged. -/
theorem postpone_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {p : ObjRef}
    (hp : aag.canRead p) (hbt : ∀ sc n tp, s.kheap p = some (.schedContext sc n) → sc.scTcb = some tp → aag.canRead tp)
    (hrs : RelSorted s ∧ SchedRead aag l s) (hrt : RelSorted t ∧ SchedRead aag l t) {x y : Unit × State DetExt}
    (hx : x ∈ ((postpone p : SMonad DetExt Unit) s).1) (hy : y ∈ ((postpone p : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ x.2.kheap = s.kheap ∧ x.2.schedulerAction = s.schedulerAction ∧
      y.2.kheap = t.kheap ∧ y.2.schedulerAction = t.schedulerAction := by
  have hkp : s.kheap p = t.kheap p := kheap_obsX hI hA (Or.inl hp)
  unfold postpone at hx hy
  refine Agree.rrb (P := RRF aag l s t) (agree_getScObjRef hkp) ?_ x hx y hy
  intro o ho ho' x hx y hy
  refine Agree.rrb (P := RRF aag l s t) (agree_assertOpt o) ?_ x hx y hy
  intro tp htp htp' x hx y hy
  have hot : o = some tp := (assertOpt_memZ htp).1
  obtain ⟨sc, n, hk, he⟩ := getScObjRef_memC ho
  have hcan : aag.canRead tp := hbt sc n tp hk (by have := (Prod.mk.inj he).1; rw [hot] at this; exact this.symm)
  obtain ⟨u, hu, hx2⟩ := bind_mem hx
  obtain ⟨u', hu', hy2⟩ := bind_mem hy
  have hxt : ∃ xs, s.kheap tp = some (.tcb xs) := by
    by_contra hne
    push_neg at hne
    obtain ⟨⟨a, b⟩, hz, -⟩ := bind_mem (m := threadGet Tcb.tcbDomain tp) (by unfold tcbSchedAction at hu; exact hu)
    obtain ⟨xt, hk', -⟩ := threadGet_memZ hz
    exact hne xt hk'
  obtain ⟨xs, hkt⟩ := hxt
  have hkt' : t.kheap tp = some (.tcb xs) := by rw [← kheap_obsX hI hA (Or.inl hcan)]; exact hkt
  rw [tcbSchedAction_eqZ _ hkt] at hu
  rw [tcbSchedAction_eqZ _ hkt'] at hu'
  have eu := Set.mem_singleton_iff.mp hu
  have eu' := Set.mem_singleton_iff.mp hu'
  rw [eu] at hx2
  rw [eu'] at hy2
  obtain ⟨hI2, hA2⟩ := rqMap_readsX hI hA xs.tcbDomain xs.tcbPriority (tcbSchedDequeue tp)
  obtain ⟨v, hv, hx3⟩ := bind_mem hx2
  obtain ⟨v', hv', hy3⟩ := bind_mem hy2
  obtain ⟨hI3, hA3⟩ := tcbReleaseEnqueue_rrX aag l tp hI2 hA2 (relPre_congr aag l (σ := s) rfl rfl hrs) (relPre_congr aag l (σ := t) rfl rfl hrt) hv hv'
  obtain ⟨-, b, hvb⟩ := tcbReleaseEnqueue_runX tp _ v.1 v.2 hv
  obtain ⟨-, b', hvb'⟩ := tcbReleaseEnqueue_runX tp _ v'.1 v'.2 hv'
  have ex : x = ((), { v.2 with reprogramTimer := true }) := hx3
  have ey : y = ((), { v'.2 with reprogramTimer := true }) := hy3
  rw [ex, ey]
  refine ⟨hI3.rtSet true true, hA3.rtSet true true, ?_, ?_, ?_, ?_⟩
  · show v.2.kheap = s.kheap; rw [hvb]; rfl
  · show v.2.schedulerAction = s.schedulerAction; rw [hvb]; rfl
  · show v'.2.kheap = t.kheap; rw [hvb']; rfl
  · show v'.2.schedulerAction = t.schedulerAction; rw [hvb']; rfl

/-- What `endTimeslice` does after the timeout-fault test. -/
def etRest (canTimeout rr : Bool) (scPtr ct : ObjRef) (valid : Bool) : SMonad DetExt Unit :=
  if canTimeout = true ∧ ¬rr = true ∧ valid = true then do
    let sc ← getSchedContext scPtr
    handleTimeout ct (.timeout sc.scBadge)
  else do
    let ready ← getScRefillReady scPtr
    let sufficient ← getScRefillSufficient scPtr 0
    if ready = true ∧ sufficient = true then tcbSchedAction tcbSchedAppend ct else postpone scPtr

/-- The else branch of `endTimeslice` with the thread appended (ready and sufficient). -/
theorem etRest_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hp : aag.canRead s.curSc) (hct : aag.canRead s.curThread) (canTimeout rr valid : Bool)
    (hnc : ¬ (canTimeout = true ∧ ¬rr = true ∧ valid = true)) (hrs : PostponePre aag l s) (hrt : PostponePre aag l t)
    {x y : Unit × State DetExt} (hx : x ∈ ((etRest canTimeout rr s.curSc s.curThread valid : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((etRest canTimeout rr s.curSc s.curThread valid : SMonad DetExt Unit) t).1) :
    RRF aag l s t x y := by
  have hkp : s.kheap s.curSc = t.kheap s.curSc := kheap_obsX hI hA (Or.inl hp)
  have hkc : s.kheap s.curThread = t.kheap s.curThread := kheap_obsX hI hA (Or.inl hct)
  unfold etRest at hx hy
  rw [if_neg hnc] at hx hy
  refine Agree.rrb (P := RRF aag l s t) (Agree.getScRefillReady hkp hI.curTime) ?_ x hx y hy
  intro ready hr1 hr1' x hx y hy
  refine Agree.rrb (P := RRF aag l s t) (Agree.getScRefillSufficient 0 hkp) ?_ x hx y hy
  intro suff hs1 hs1' x hx y hy
  by_cases hrdy : ready = true ∧ suff = true
  swap
  · rw [if_neg hrdy] at hx hy
    exact postpone_rrX aag l hI hA hp hrs.1 hrs.2 hrt.2 hx hy
  rw [if_pos hrdy] at hx hy
  have hxt : ∃ xt, s.kheap s.curThread = some (.tcb xt) := by
    by_contra hne
    push_neg at hne
    obtain ⟨⟨a, b⟩, hz, -⟩ := bind_mem (m := threadGet Tcb.tcbDomain s.curThread) (by unfold tcbSchedAction at hx; exact hx)
    obtain ⟨xt, hk, -⟩ := threadGet_memZ hz
    exact hne xt hk
  obtain ⟨xt, hkt⟩ := hxt
  have hkt' : t.kheap s.curThread = some (.tcb xt) := by rw [← hkc]; exact hkt
  rw [tcbSchedAction_eqZ _ hkt] at hx
  rw [tcbSchedAction_eqZ _ hkt'] at hy
  rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  exact ⟨(rqMap_readsX hI hA _ _ _).1, (rqMap_readsX hI hA _ _ _).2, rfl, rfl, rfl, rfl⟩

/-- **`endTimeslice` (no timeout fault, ready and sufficient: the thread is appended)** respects the equivalence. -/
theorem endTimeslice_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (canTimeout : Bool) (hp : aag.canRead s.curSc) (hct : aag.canRead s.curThread) (hnto : NoTimeoutPre canTimeout s)
    (hrs : PostponePre aag l s) (hrt : PostponePre aag l t) {x y : Unit × State DetExt} (hx : x ∈ ((endTimeslice canTimeout : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((endTimeslice canTimeout : SMonad DetExt Unit) t).1) : RRF aag l s t x y := by
  unfold endTimeslice at hx hy
  have hcs : s.curSc = t.curSc := hI.curSc (Or.inl hp)
  have hkp : s.kheap s.curSc = t.kheap s.curSc := kheap_obsX hI hA (Or.inl hp)
  have hkc : s.kheap s.curThread = t.kheap s.curThread := kheap_obsX hI hA (Or.inl hct)
  refine Agree.rrb (P := RRF aag l s t) (Agree.gets hcs) ?_ x hx y hy
  intro a ha ha' x hx y hy
  obtain rfl : a = s.curSc := (Prod.mk.inj (show (a, s) = (s.curSc, s) from ha)).1
  refine Agree.rrb (P := RRF aag l s t) (Agree.isRoundRobin hkp) ?_ x hx y hy
  intro rr hr hr' x hx y hy
  obtain ⟨sc, n, hksc, hrr⟩ := isRoundRobin_mem hr
  refine Agree.rrb (P := RRF aag l s t) (Agree.gets hI.curThread) ?_ x hx y hy
  intro ct hc hc' x hx y hy
  obtain rfl : ct = s.curThread := (Prod.mk.inj (show (ct, s) = (s.curThread, s) from hc)).1
  refine Agree.rrb (P := RRF aag l s t) (Agree.threadGet (f := Tcb.tcbState) hkc) ?_ x hx y hy
  intro ts hts hts' x hx y hy
  obtain ⟨xt, hkt, ets⟩ := threadGet_memZ hts
  have ets' : ts = xt.tcbState := (Prod.mk.inj ets).1
  have hx' : x ∈ (((etValid ts s.curThread) >>= etRest canTimeout rr s.curSc s.curThread) s).1 := by
    unfold etValid; split_ifs at hx ⊢ <;> exact hx
  have hy' : y ∈ (((etValid ts s.curThread) >>= etRest canTimeout rr s.curSc s.curThread) t).1 := by
    unfold etValid; split_ifs at hy ⊢ <;> exact hy
  refine Agree.rrb (P := RRF aag l s t) (agree_etValid hI hA hct ts) ?_ x hx' y hy'
  intro valid hv hv' x hx y hy
  refine etRest_rrX aag l hI hA hp hct canTimeout rr valid ?_ hrs hrt hx hy
  rintro ⟨hcan, hnrr, hval⟩
  have hper : sc.scPeriod ≠ 0 := by intro h0; apply hnrr; rw [hrr]; simp [h0]
  rcases etValid_mem hv with ⟨h1, h2⟩ | ⟨h1, c, hc, h2⟩
  · rw [h2] at hval; exact absurd hval (by simp)
  · have := hnto hcan sc n hksc hper xt hkt (by rw [← ets']; exact h1) c hc
    rw [h2, this] at hval; exact absurd hval (by simp)

end

end Fl4Proofs.P4
