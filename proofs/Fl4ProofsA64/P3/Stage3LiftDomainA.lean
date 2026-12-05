/-
P3 (aarch64, A64-P3 Lift 1b): **`DomainSetSet` at record level**, on another thread and on the caller.

* `RqOnlyA σ σ'`: `σ'` is `σ` with other ready queues. `SInvXA.rqA` / `SchedValidA.rqA`: the two spec invariants
  across a ready-queue replacement whose new members are old members or a runnable, active, non-current, non-idle
  thread outside the release queue. `SInvXA.chooseRqA` / `SchedValidA.chooseRqA`: the same with the action set to
  `choose_new_thread`, the current thread allowed (`SInvXA.ctQ`, weakened by record edit #8a, is then vacuous).
* `setDomain_otherA`: FL4's `set_domain` of a local thread `t ≠` the current thread (dequeue, the zero domain word,
  enqueue when schedulable, no reschedule) against l4v's `setDomain`, with `YieldQueueRelA`, the `MFrA` frame and both
  spec invariants after. `setDomain_selfA`: the current thread, with the final `reschedule_required`.
* `JStage3A.setDomain_stepA`: the record across either step (`of_stepFinA`); `BlkOK` at the same `Ac` from P1's
  `sched.set_domain.blkF`.
* `JSyscallA.setDomainA`: `decode_invocation` of `DomainSetSet` on the Domain cap at a syscall entry: the stall, the
  caller's Restart (`of_restartCurA`), then `setDomain_stepA`; `fin` from `decodeFinA`.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks` (through `decodeFinA`); [S] `hstall` (the
remote stall of the target is a no-op) and `hon` (the target is on this core), discharged in `P3/Stage3DispDomA`.
Only the accepted decode is lifted. New module.
-/
import Fl4ProofsA64.P3.DomainSetDispatchA
import Fl4ProofsA64.P3.Stage3IpcGlueA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.Stage3RsSiteA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3SyscallA
import Fl4ProofsA64.P3.TcbRestartFrameA
import Fl4ProofsA64.P3.Stage3SchedValidStepA
import Fl4ProofsA64.P1.QueueKeeps
import Fl4ProofsA64.P3.ScSwitchA
import Fl4ProofsA64.P3.ScYieldQueueA
import Fl4ProofsA64.P3.Stage3LiftBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- `σ'` is `σ` with other ready queues. -/
def RqOnlyA (σ σ' : State Unit) : Prop := σ' = { σ with readyQueues := σ'.readyQueues }

theorem RqOnlyA.refl (σ : State Unit) : RqOnlyA σ σ := rfl

theorem RqOnlyA.trans {σ1 σ2 σ3 : State Unit} (h1 : RqOnlyA σ1 σ2) (h2 : RqOnlyA σ2 σ3) : RqOnlyA σ1 σ3 := by
  unfold RqOnlyA at h1 h2 ⊢
  rw [h2]; conv_lhs => rw [h1]

theorem RqOnlyA.kheap {σ σ' : State Unit} (h : RqOnlyA σ σ') : σ'.kheap = σ.kheap := by rw [h]

theorem RqOnlyA.spec {σ σ' : State Unit} (h : RqOnlyA σ σ') : SpecSchedA σ σ' := by
  rw [h]
  exact { kh := fun _ => Or.inl rfl, irqS := rfl, irqN := rfl, asid := rfl, vcur := rfl, cdt := rfl, orig := rfl }

theorem RqOnlyA.setRq (σ : State Unit) (p : Priority) (q : List ObjRef) : RqOnlyA σ (setRqA σ p q) := rfl

/-- A ready-queue action of a domain-0 TCB writes one ready queue. -/
theorem rq_eqA {σ σ' : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (hd : x.tcbDomain = 0)
    {f : ObjRef → List ObjRef → List ObjRef} (h : tcbSchedAction (Z := Unit) f t σ = ({((), σ')}, False)) :
    σ' = setRqA σ x.tcbPriority (f t (σ.readyQueues 0 x.tcbPriority)) := by
  rw [tcbSchedAction_eqA hk hd f] at h
  exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst h))).2.symm

theorem setRq_memA {σ : State Unit} {p : Priority} {q : List ObjRef} {d : Domain} {p' : Priority} {u : ObjRef}
    (h : u ∈ (setRqA σ p q).readyQueues d p') : u ∈ σ.readyQueues d p' ∨ (d = 0 ∧ p' = p ∧ u ∈ q) := by
  unfold setRqA at h
  dsimp only at h
  split at h
  · next e => exact Or.inr ⟨e.1, e.2, h⟩
  · exact Or.inl h

/-- **`SInvXA` across a ready-queue replacement** (module docstring). -/
theorem SInvXA.rqA {σ : State Unit} {m : McState} {n : Nat} (h : SInvXA σ m n) (f : Domain → Priority → List ObjRef)
    (hm : ∀ d p u, u ∈ f d p → u ∈ σ.readyQueues d p ∨
      (u ≠ σ.curThread ∧ (∀ c < n, u ≠ m.idleThreadOf c) ∧ ∃ x, σ.kheap u = some (.tcb x) ∧ runnable x.tcbState = true)) :
    SInvXA { σ with readyQueues := f } m n where
  mc := h.mc
  view := h.view
  curTcb := h.curTcb
  idleTcb := h.idleTcb
  onlyIdle := h.onlyIdle
  idleSc := h.idleSc
  curSc := h.curSc
  ctQ ha d p hc := by
    rcases hm d p _ hc with e | ⟨e, -⟩
    · exact h.ctQ ha d p e
    · exact e rfl
  idleQ d p c hc hi := by
    rcases hm d p _ hi with e | ⟨-, e, -⟩
    · exact h.idleQ d p c hc e
    · exact e c hc rfl
  rq d p u hu := by
    rcases hm d p u hu with e | ⟨-, -, e⟩
    · exact h.rq d p u e
    · exact e
  rls := h.rls
  rpos := h.rpos
  irqN := SpecIrqA.of_eq h.irqN rfl rfl
  zc := h.zc
  rlsRun := h.rlsRun
  curScReady := h.curScReady
  faultSt := h.faultSt

/-- **`SchedValidA` across a ready-queue replacement** (module docstring). -/
theorem SchedValidA.rqA {σ : State Unit} (h : SchedValidA σ) (f : Domain → Priority → List ObjRef)
    (hm : ∀ d p u, u ∈ f d p → u ∈ σ.readyQueues d p ∨ (ActTcbA σ u ∧ u ∉ σ.releaseQueue)) :
    SchedValidA { σ with readyQueues := f } :=
  ⟨fun d p u hu => (hm d p u hu).elim (h.rq d p u) id, h.act, h.blk, h.rls⟩

/-- **`SInvXA` across a ready-queue replacement that requests a new thread**: `ctQ` is vacuous, so the current
thread may be queued. -/
theorem SInvXA.chooseRqA {σ : State Unit} {m : McState} {n : Nat} (h : SInvXA σ m n)
    (f : Domain → Priority → List ObjRef)
    (hm : ∀ d p u, u ∈ f d p → u ∈ σ.readyQueues d p ∨
      ((∀ c < n, u ≠ m.idleThreadOf c) ∧ ∃ x, σ.kheap u = some (.tcb x) ∧ runnable x.tcbState = true)) :
    SInvXA { σ with readyQueues := f, schedulerAction := .chooseNewThread } m n where
  mc := h.mc
  view := h.view
  curTcb := h.curTcb
  idleTcb := h.idleTcb
  onlyIdle := h.onlyIdle
  idleSc := h.idleSc
  curSc := h.curSc
  ctQ e := by cases e
  idleQ d p c hc hi := by
    rcases hm d p _ hi with e | ⟨e, -⟩
    · exact h.idleQ d p c hc e
    · exact e c hc rfl
  rq d p u hu := by
    rcases hm d p u hu with e | ⟨-, e⟩
    · exact h.rq d p u e
    · exact e
  rls := h.rls
  rpos := h.rpos
  irqN := SpecIrqA.of_eq h.irqN rfl rfl
  zc := h.zc
  rlsRun := h.rlsRun
  curScReady := h.curScReady
  faultSt := h.faultSt

/-- **`SchedValidA` across the same step.** -/
theorem SchedValidA.chooseRqA {σ : State Unit} (h : SchedValidA σ) (f : Domain → Priority → List ObjRef)
    (hm : ∀ d p u, u ∈ f d p → u ∈ σ.readyQueues d p ∨ (ActTcbA σ u ∧ u ∉ σ.releaseQueue)) :
    SchedValidA { σ with readyQueues := f, schedulerAction := .chooseNewThread } :=
  ⟨fun d p u hu => (hm d p u hu).elim (h.rq d p u) id, fun e => (nomatch e), h.blk, h.rls⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- A TCB word other than the four scheduler-link words is outside `MWrA`. -/
theorem tcbWordNotMWrA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {t K : U64} (ht : t ∈ Z.T) (hb : K.val < 4096)
    (h1 : K.val ≠ 3464) (h2 : K.val ≠ 3480) (h3 : K.val ≠ 3488) (h4 : K.val ≠ 3592) :
    ¬ MWrA (st := st) Z m σ s (wa t K) := by
  have hv := field_val (H.core.tcbs t ht) hb
  have hks : (wa t K).val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ (wa t K).val := by
    have h := H.tcb_ks ht
    rw [hv]
    omega
  have hsc : ¬ ScFootA Z.C m σ (wa t K) := by
    intro h
    have hn := H.scp.th_out h ((H.thT t).2 ht)
    simp only [ObjKindA.size] at hn
    rw [hv] at hn
    omega
  refine not_mwrA hsc (fun u hu => ?_) hks
  have field {k : U64} (hk : k.val < 4096) (hne : K.val ≠ k.val) :
      wa t K ≠ wa u k := field_ne (H.core.tcbs t ht) (H.core.tcbs u hu) hb hk (fun _ => hne)
  exact ⟨field (k := 3464#u64) (by decide) h1, field (k := 3480#u64) (by decide) h2,
    field (k := 3488#u64) (by decide) h3, field (k := 3592#u64) (by decide) h4⟩

open Sched in
/-- `domainWord_zeroA` (`P3/DomainSetDispatchA`, private there), restated: rewriting the zero domain changes no word
and no spec object. -/
theorem domainWordZeroA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hs : StEqA Z.T (L.mem s) σ) {t : U64} (ht : t ∈ Z.T) :
    obj.Tcb.set_domain st t s 0#u64 ⦃ s' =>
      threadSetDomain (Z := Unit) (specPtr t) 0 σ = ({((), σ)}, False) ∧
      WritesIn st s s' (fun _ => False) ∧ SchedSRA st Z m κ s' σ ∧ StEqA Z.T (L.mem s') σ ⦄ := by
  obtain ⟨x, hk, hd, hw, -⟩ := H.rest.prio t ht
  have hspec : threadSetDomain (Z := Unit) (specPtr t) 0 σ = ({((), σ)}, False) := by
    unfold threadSetDomain
    rw [Notif.threadSet_eq _ hk]
    have e : Notif.updK σ (specPtr t) (.tcb { x with tcbDomain := 0 }) = σ := by
      rw [← hd]
      unfold Notif.updK
      rw [show ({ x with tcbDomain := x.tcbDomain } : Tcb) = x from rfl, ← hk, Function.update_eq_self]
    rw [e]
  have hal : Aligned (domA t) := field_aligned (H.core.tcbs t ht) (by decide) (by decide)
  have hf : WritesIn st s (L.wr s (domA t) 0#u64) (fun _ => False) := by
    refine ⟨L.ksb_wr _ _ _, L.cpu_wr _ _ _, fun b hb _ => ?_⟩
    rw [L.mem_wr _ _ _ _ hal hb]
    split
    · next h => rw [← h, hw]
    · rfl
  unfold obj.Tcb.set_domain
  have off : layout.tcb.DOMAIN = ok 3432#u64 := eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.DOMAIN.spec
  rw [off]
  simp only [bind_ok, lift, L.write_eq]
  refine (WP.spec_ok _).2 ⟨hspec, hf, ?_, ?_⟩
  · exact H.stableR hf (fun _ h => h.elim)
      ⟨SFixA.refl _, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ x h => ⟨x, h, rfl, rfl, rfl⟩,
        fun _ _ _ _ => rfl, fun _ x h => ⟨x, h⟩, fun _ x h => ⟨x, h, rfl⟩⟩ H.run H.rd
  · exact hs.keep (fun u hu => hf.mem_eq (by
        rw [stA_eq]
        exact field_aligned (H.core.tcbs u hu) (by decide) (by decide)) id) (fun _ x h => ⟨x, h, rfl⟩)

/-- **`set_domain` of a local thread other than the current one** (module docstring). -/
theorem setDomain_otherA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit} {n : Nat}
    (E : YieldQueueRelA (st := st) Z m κ s σ) (SI : SInvXA σ m n) (SD : SIdleA σ m n) (V : SchedValidA σ)
    {t : U64} (ht : t ∈ Z.T) (hne : t ≠ L.curW s) (hon : L.mem s (affA t) = L.cpu s) :
    sched.set_domain st s t 0#u64 ⦃ s' => ∃ σ' Q', setDomain (Z := Unit) (specPtr t) 0 σ = ({((), σ')}, False) ∧
      RqOnlyA σ σ' ∧ YieldQueueRelA (st := st) { Z with Q := Q' } m κ s' σ' ∧ MFrA (st := st) Z m s s' σ σ' ∧
      SInvXA σ' m n ∧ SchedValidA σ' ⦄ := by
  have curE : σ.curThread = specPtr (L.curW s) := E.sched.sch.curThread
  have hne' : specPtr t ≠ σ.curThread := fun e => hne (specPtr_inj (e.trans curE))
  obtain ⟨x0, hk0, hd0, -, -⟩ := E.sched.rest.prio t ht
  -- the tail: no reschedule
  have fin {Z' : XSetsA} {s3 : S} {σ3 : State Unit} (H3 : SchedSRA st Z' m κ s3 σ3)
      (hc3 : σ3.curThread = σ.curThread) :
      (do
        let ct ← sched.cur_thread st s3
        let same ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t ct
        if same then sched.reschedule_required st s3 else ok s3) = ok s3 := by
    simp only [cur_thread_ok, bind_ok, obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, decide_eq_true_eq]
    rw [if_neg]
    intro e
    exact hne' (by rw [← hc3, H3.sch.curThread, e])
  unfold sched.set_domain
  refine WP.spec_bind (yieldDequeueA E ht hon) ?_
  rintro s1 ⟨σ1, Q1, hdeq, hk1, -, E1, F1⟩
  have R1 := rq_eqA hk0 hd0 hdeq
  have O1 : RqOnlyA σ σ1 := by rw [R1]; exact RqOnlyA.setRq _ _ _
  have mem1 : ∀ d p u, u ∈ σ1.readyQueues d p → u ∈ σ.readyQueues d p := fun d p u hu => by
    rw [R1] at hu
    rcases setRq_memA hu with h | ⟨rfl, rfl, h⟩
    · exact h
    · exact (List.mem_filter.1 h).1
  have SI1 : SInvXA σ1 m n := by
    rw [O1]; exact SI.rqA _ fun d p u hu => Or.inl (mem1 d p u hu)
  have V1 : SchedValidA σ1 := by
    rw [O1]; exact V.rqA _ fun d p u hu => Or.inl (mem1 d p u hu)
  refine WP.spec_bind (domainWordZeroA E1.sched E1.states ht) ?_
  rintro s2 ⟨hword, w2, H2, hs2⟩
  have M2 := yieldQueueFrameA E1.sched E1.states E1.mcp E1.links rfl (w2.mono fun _ h => h.elim)
  have E2 : YieldQueueRelA (st := st) { Z with Q := Q1 } m κ s2 σ1 := ⟨H2, hs2, M2.2.1, M2.2.2⟩
  have F2 : MFrA (st := st) { Z with Q := Q1 } m s1 s2 σ1 σ1 :=
    MFrA.ofParts (w2.mono fun _ h => h.elim) (SKeepA.refl _) (SSzA.refl _)
  have F12 : MFrA (st := st) Z m s s2 σ σ1 := F1.trans F2 rfl rfl
  have hon2 : L.mem s2 (affA t) = L.cpu s2 := yieldAffKeepA E.sched H2 ht ht hon
  have hc1 : σ1.curThread = σ.curThread := by rw [O1]
  rw [is_schedulable_eqA, bind_ok, schedulable_eqA H2.toSchedSRN ht (H2.relOn ht hon2) hs2]
  have spec : setDomain (Z := Unit) (specPtr t) 0 σ =
      (do
        Fl4Spec.NonDet.when (schedulable (specPtr t) σ1 = true)
          (tcbSchedAction (Z := Unit) tcbSchedEnqueue (specPtr t))
        Fl4Spec.NonDet.when (specPtr t = σ.curThread) (rescheduleRequired (Z := Unit))) σ1 := by
    unfold setDomain
    rw [nd_gets_bindSc, nd_bind_oneSc hdeq, nd_bind_oneSc hword, nd_gets_bindSc]
  by_cases h : schedulable (specPtr t) σ1 = true
  · rw [if_pos h, spec]
    obtain ⟨hrun, hnr⟩ := schedulable_partsA h
    obtain ⟨hact, -, xr, hxr, hxrr⟩ := schedulable_actA h
    refine WP.spec_bind (yieldEnqueueA E2 ht hon2 hrun hnr) ?_
    rintro s3 ⟨σ3, Q3, henq, hk3, -, E3, F3⟩
    have R3 := rq_eqA (hk1 ▸ hk0) hd0 henq
    have O3 : RqOnlyA σ1 σ3 := by rw [R3]; exact RqOnlyA.setRq _ _ _
    have mem3 : ∀ d p u, u ∈ σ3.readyQueues d p → u ∈ σ1.readyQueues d p ∨ u = specPtr t := fun d p u hu => by
      rw [R3] at hu
      rcases setRq_memA hu with h | ⟨rfl, rfl, h⟩
      · exact Or.inl h
      · unfold tcbSchedEnqueue at h
        split at h
        · rcases List.mem_cons.1 h with e | e
          · exact Or.inr e
          · exact Or.inl e
        · exact Or.inl h
    have hidle : ∀ c < n, specPtr t ≠ m.idleThreadOf c := fun c hc e => by
      obtain ⟨y, hy, hys⟩ := SD.f3 c hc
      rw [← e, ← hk1, hxr] at hy
      cases hy
      rw [hys] at hxrr
      cases hxrr
    have SI3 : SInvXA σ3 m n := by
      rw [O3]
      exact SI1.rqA _ fun d p u hu => (mem3 d p u hu).imp id fun e => by
        subst e; exact ⟨by rw [hc1]; exact hne', hidle, xr, hxr, hxrr⟩
    have V3 : SchedValidA σ3 := by
      rw [O3]
      exact V1.rqA _ fun d p u hu => (mem3 d p u hu).imp id fun e => by
        subst e; exact ⟨hact, hnr⟩
    have hc3 : σ3.curThread = σ.curThread := by rw [O3]; exact hc1
    rw [fin E3.sched hc3]
    refine (WP.spec_ok _).2 ⟨σ3, Q3, ?_, O1.trans O3, E3, F12.trans F3 rfl rfl, SI3, V3⟩
    rw [Fl4Spec.NonDet.when, if_pos h, nd_bind_oneSc henq, Fl4Spec.NonDet.when, if_neg hne']
    rfl
  · rw [if_neg h, bind_ok, spec]
    rw [fin E2.sched hc1]
    refine (WP.spec_ok _).2 ⟨σ1, Q1, ?_, O1, E2, F12, SI1, V1⟩
    rw [Fl4Spec.NonDet.when, if_neg h]
    rw [nd_bind_oneSc (show Fl4Spec.NonDet.pure () σ1 = ({((), σ1)}, False) from rfl)]
    rw [Fl4Spec.NonDet.when, if_neg hne']
    rfl

/-- **`set_domain` of the current thread** (module docstring): dequeue, the zero domain word, enqueue when
schedulable, then `reschedule_required`. -/
theorem setDomain_selfA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit} {n : Nat}
    (E : YieldQueueRelA (st := st) Z m κ s σ) (SI : SInvXA σ m n) (SD : SIdleA σ m n) (V : SchedValidA σ)
    {t : U64} (ht : t ∈ Z.T) (hself : t = L.curW s) (hon : L.mem s (affA t) = L.cpu s)
    (hact : σ.schedulerAction = .resumeCurThread) :
    sched.set_domain st s t 0#u64 ⦃ s' => ∃ σ3 Q',
      setDomain (Z := Unit) (specPtr t) 0 σ = ({((), { σ3 with schedulerAction := .chooseNewThread })}, False) ∧
      RqOnlyA σ σ3 ∧
      YieldQueueRelA (st := st) { Z with Q := Q' } m κ s' { σ3 with schedulerAction := .chooseNewThread } ∧
      MFrA (st := st) Z m s s' σ { σ3 with schedulerAction := .chooseNewThread } ∧
      SInvXA { σ3 with schedulerAction := .chooseNewThread } m n ∧
      SchedValidA { σ3 with schedulerAction := .chooseNewThread } ⦄ := by
  have curE : σ.curThread = specPtr (L.curW s) := E.sched.sch.curThread
  have hcur : specPtr t = σ.curThread := by rw [curE, hself]
  obtain ⟨x0, hk0, hd0, -, -⟩ := E.sched.rest.prio t ht
  -- the tail: `reschedule_required`
  have fin {Z' : XSetsA} {s3 : S} {σ3 : State Unit}
      (E3 : YieldQueueRelA (st := st) Z' m κ s3 σ3) (O3 : RqOnlyA σ σ3) :
      (do
        let ct ← sched.cur_thread st s3
        let same ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t ct
        if same then sched.reschedule_required st s3 else ok s3) ⦃ s4 => ∃ Q4,
          rescheduleRequired (Z := Unit) σ3 = ({((), { σ3 with schedulerAction := .chooseNewThread })}, False) ∧
          YieldQueueRelA (st := st) { Z' with Q := Q4 } m κ s4 { σ3 with schedulerAction := .chooseNewThread } ∧
          MFrA (st := st) Z' m s3 s4 σ3 { σ3 with schedulerAction := .chooseNewThread } ⦄ := by
    have hc3 : σ3.curThread = σ.curThread := by rw [O3]
    have e : t = L.curW s3 := specPtr_inj (hcur.trans (hc3.symm.trans E3.sched.sch.curThread))
    have hns : ∀ u, σ3.schedulerAction ≠ .switchThread u := fun u h => by
      have h' : σ.schedulerAction = .switchThread u := by rw [O3] at h; exact h
      rw [hact] at h'
      cases h'
    have hr := rescheduleRequired_noswitchA hns
    simp only [cur_thread_ok, bind_ok, obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, decide_eq_true_eq]
    rw [if_pos e]
    refine WP.spec_mono (yieldRescheduleA E3) ?_
    rintro s4 ⟨σ4, Q4, h4, -, -, E4, F4⟩
    have e4 : σ4 = { σ3 with schedulerAction := .chooseNewThread } :=
      (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (h4.symm.trans hr)))).2
    subst e4
    exact ⟨Q4, hr, E4, F4⟩
  unfold sched.set_domain
  refine WP.spec_bind (yieldDequeueA E ht hon) ?_
  rintro s1 ⟨σ1, Q1, hdeq, hk1, -, E1, F1⟩
  have R1 := rq_eqA hk0 hd0 hdeq
  have O1 : RqOnlyA σ σ1 := by rw [R1]; exact RqOnlyA.setRq _ _ _
  have mem1 : ∀ d p u, u ∈ σ1.readyQueues d p → u ∈ σ.readyQueues d p := fun d p u hu => by
    rw [R1] at hu
    rcases setRq_memA hu with h | ⟨rfl, rfl, h⟩
    · exact h
    · exact (List.mem_filter.1 h).1
  refine WP.spec_bind (domainWordZeroA E1.sched E1.states ht) ?_
  rintro s2 ⟨hword, w2, H2, hs2⟩
  have M2 := yieldQueueFrameA E1.sched E1.states E1.mcp E1.links rfl (w2.mono fun _ h => h.elim)
  have E2 : YieldQueueRelA (st := st) { Z with Q := Q1 } m κ s2 σ1 := ⟨H2, hs2, M2.2.1, M2.2.2⟩
  have F2 : MFrA (st := st) { Z with Q := Q1 } m s1 s2 σ1 σ1 :=
    MFrA.ofParts (w2.mono fun _ h => h.elim) (SKeepA.refl _) (SSzA.refl _)
  have F12 : MFrA (st := st) Z m s s2 σ σ1 := F1.trans F2 rfl rfl
  have hon2 : L.mem s2 (affA t) = L.cpu s2 := yieldAffKeepA E.sched H2 ht ht hon
  rw [is_schedulable_eqA, bind_ok, schedulable_eqA H2.toSchedSRN ht (H2.relOn ht hon2) hs2]
  have spec : setDomain (Z := Unit) (specPtr t) 0 σ =
      (do
        Fl4Spec.NonDet.when (schedulable (specPtr t) σ1 = true)
          (tcbSchedAction (Z := Unit) tcbSchedEnqueue (specPtr t))
        Fl4Spec.NonDet.when (specPtr t = σ.curThread) (rescheduleRequired (Z := Unit))) σ1 := by
    unfold setDomain
    rw [nd_gets_bindSc, nd_bind_oneSc hdeq, nd_bind_oneSc hword, nd_gets_bindSc]
  -- the spec state after the queue steps, with the new action
  have out {σ3 : State Unit} (O3 : RqOnlyA σ σ3)
      (mem : ∀ d p u, u ∈ σ3.readyQueues d p → u ∈ σ.readyQueues d p ∨
        (u = specPtr t ∧ (∀ c < n, u ≠ m.idleThreadOf c) ∧ (∃ x, σ.kheap u = some (.tcb x) ∧ runnable x.tcbState = true) ∧
          ActTcbA σ u ∧ u ∉ σ.releaseQueue)) :
      SInvXA { σ3 with schedulerAction := .chooseNewThread } m n ∧
        SchedValidA { σ3 with schedulerAction := .chooseNewThread } := by
    rw [O3]
    exact ⟨SI.chooseRqA _ fun d p u hu => (mem d p u hu).imp id fun h => ⟨h.2.1, h.2.2.1⟩,
      V.chooseRqA _ fun d p u hu => (mem d p u hu).imp id fun h => ⟨h.2.2.2.1, h.2.2.2.2⟩⟩
  by_cases h : schedulable (specPtr t) σ1 = true
  · rw [if_pos h]
    obtain ⟨hrun, hnr⟩ := schedulable_partsA h
    obtain ⟨hact1, -, xr, hxr, hxrr⟩ := schedulable_actA h
    refine WP.spec_bind (yieldEnqueueA E2 ht hon2 hrun hnr) ?_
    rintro s3 ⟨σ3, Q3, henq, hk3, -, E3, F3⟩
    have R3 := rq_eqA (hk1 ▸ hk0) hd0 henq
    have O3 : RqOnlyA σ1 σ3 := by rw [R3]; exact RqOnlyA.setRq _ _ _
    have mem3 : ∀ d p u, u ∈ σ3.readyQueues d p → u ∈ σ1.readyQueues d p ∨ u = specPtr t := fun d p u hu => by
      rw [R3] at hu
      rcases setRq_memA hu with h | ⟨rfl, rfl, h⟩
      · exact Or.inl h
      · unfold tcbSchedEnqueue at h
        split at h
        · rcases List.mem_cons.1 h with e | e
          · exact Or.inr e
          · exact Or.inl e
        · exact Or.inl h
    have hidle : ∀ c < n, specPtr t ≠ m.idleThreadOf c := fun c hc e => by
      obtain ⟨y, hy, hys⟩ := SD.f3 c hc
      rw [← e, ← hk1, hxr] at hy
      cases hy
      rw [hys] at hxrr
      cases hxrr
    have V1 : SchedValidA σ1 := by
      rw [O1]; exact V.rqA _ fun d p u hu => Or.inl (mem1 d p u hu)
    have act0 : ActTcbA σ (specPtr t) := by rw [O1] at hact1; exact hact1
    have nr0 : specPtr t ∉ σ.releaseQueue := by rw [O1] at hnr; exact hnr
    have run0 : ∃ x, σ.kheap (specPtr t) = some (.tcb x) ∧ runnable x.tcbState = true :=
      ⟨xr, by rw [← hk1]; exact hxr, hxrr⟩
    obtain ⟨SI4, V4⟩ := out (O1.trans O3) fun d p u hu => (mem3 d p u hu).imp (mem1 d p u) fun e => by
      subst e; exact ⟨rfl, hidle, run0, act0, nr0⟩
    refine WP.spec_mono (fin E3 (O1.trans O3)) ?_
    rintro s4 ⟨Q4, hr, E4, F4⟩
    refine ⟨σ3, Q4, ?_, O1.trans O3, E4, (F12.trans F3 rfl rfl).trans F4 rfl rfl, SI4, V4⟩
    rw [spec, Fl4Spec.NonDet.when, if_pos h, nd_bind_oneSc henq, Fl4Spec.NonDet.when, if_pos hcur]
    exact hr
  · rw [if_neg h, bind_ok]
    obtain ⟨SI4, V4⟩ := out O1 fun d p u hu => Or.inl (mem1 d p u hu)
    refine WP.spec_mono (fin E2 O1) ?_
    rintro s4 ⟨Q4, hr, E4, F4⟩
    refine ⟨σ1, Q4, ?_, O1, E4, F12.trans F4 rfl rfl, SI4, V4⟩
    rw [spec, Fl4Spec.NonDet.when, if_neg h]
    rw [nd_bind_oneSc (show Fl4Spec.NonDet.pure () σ1 = ({((), σ1)}, False) from rfl)]
    rw [Fl4Spec.NonDet.when, if_pos hcur]
    exact hr

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 2000000 in
/-- **`set_domain` of a local thread at the record** (module docstring). -/
theorem JStage3A.setDomain_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t : U64} (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s) (hact : σ.schedulerAction = .resumeCurThread) :
    sched.set_domain st s t 0#u64 ⦃ s' => ∃ σ', setDomain (Z := Unit) (specPtr t) 0 σ = ({((), σ')}, False) ∧
      RqActA σ σ' ∧
      (SysL st H Z.Cs OS ia ie s' → SymL st H Z.Cs s' → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' →
        J7A st (J7R2A st ar nA) Z H OS s' σ' m →
        ∃ Q, JStage3A st AR { Z with Q := Q } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) s' a σ' m) ⦄ := by
  have E0 : YieldQueueRelA (st := st) Z m κ s σ :=
    ⟨J.sr, fun _ hu _ hx => (J.ep.at_tcb hu hx).st, J.mcp, J.yieldRel⟩
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have core : sched.set_domain st s t 0#u64 ⦃ s' => ∃ σ' Q',
      setDomain (Z := Unit) (specPtr t) 0 σ = ({((), σ')}, False) ∧ SpecSchedA σ σ' ∧ RqActA σ σ' ∧ σ'.kheap = σ.kheap ∧
      σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory ∧ σ'.idleThread = σ.idleThread ∧
      YieldQueueRelA (st := st) { Z with Q := Q' } m κ s' σ' ∧ MFrA (st := st) Z m s s' σ σ' ∧
      SInvXA σ' m n ∧ SchedValidA σ' ⦄ := by
    by_cases hne : t = L.curW s
    · refine WP.spec_mono (setDomain_selfA E0 J.sinv J.sidle J.schedValid ht hne hon hact) ?_
      rintro s' ⟨σ3, Q', hD, O, E', F, SI', V'⟩
      refine ⟨_, Q', hD, ?_, ⟨σ3.readyQueues, Or.inr (by rw [O])⟩, by rw [O], by rw [O], by rw [O], E', F, SI', V'⟩
      rw [O]
      exact { kh := fun _ => Or.inl rfl, irqS := rfl, irqN := rfl, asid := rfl, vcur := rfl, cdt := rfl, orig := rfl }
    · refine WP.spec_mono (setDomain_otherA E0 J.sinv J.sidle J.schedValid ht hne hon) ?_
      rintro s' ⟨σ', Q', hD, O, E', F, SI', V'⟩
      exact ⟨σ', Q', hD, O.spec, ⟨σ'.readyQueues, Or.inl O⟩, O.kheap, by rw [O], by rw [O], E', F, SI', V'⟩
  refine WP.spec_mono (WP.spec_and core (sched.set_domain.blkF s t 0#u64 (BXI.blk J.sys.ent.bxi) htH)) ?_
  rintro s' ⟨⟨σ', Q', hD, O, hra, hk, hum, hidle, E', F, SI', V'⟩, blk', -⟩
  refine ⟨σ', hD, hra, fun sysl symL userOK j7 => ⟨Q', ?_⟩⟩
  obtain ⟨ntfn, ep, reply, -, -, -⟩ := mcsStepFramesA J.iplaced J.ipcPlace J.sr.toSchedSRN F hum
    (fun q y k h => ⟨y, by rw [hk]; exact h, rfl, rfl⟩) J.ntfn J.ep J.reply J.mcp J.yieldRel
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3464 → K.val ≠ 3480 →
      K.val ≠ 3488 → K.val ≠ 3592 → L.mem s' (wa u K) = L.mem s (wa u K) := fun u hu K h0 h8 h1 h2 h3 h4 =>
    F.wr.mem_eq (field_aligned (J.sr.core.tcbs u hu) h0 h8) (tcbWordNotMWrA J.sr.toSchedSRN hu h0 h1 h2 h3 h4)
  have bufCover : BufCover st Z.T Bf s' σ' := by
    intro u hu z b sb v hz hb hl
    have hib : IbSame (L := L) s s' u := by
      refine ⟨?_, ?_, ?_⟩
      · rw [ibWordA_eq]; exact tw u hu _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      · rw [sbWordA_eq]; exact tw u hu _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      · rw [sbWordA8_eq]; exact tw u hu _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [lookup_ipc_buffer_sameA hib] at hl
    exact J.bufCover u hu z b sb v (by rw [← hk]; exact hz) hb hl
  have bufAl : UtBufAlA Z.T σ' := fun u hu y hy => J.bufAl u hu y (by rw [← hk]; exact hy)
  have idle : IdleNoFaultA m σ' := fun c hc => by
    obtain ⟨y, hy, hf⟩ := J.idleNoFault c hc
    exact ⟨y, by rw [hk]; exact hy, hf⟩
  have rv : RunVcpuInv st Z.T s' := J.runVcpu.keep
    (fun u hu => by
      rw [Fl4ProofsA64.P1.stA_eq]
      exact tw u hu 3328#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
    (fun u hu => by
      unfold runVcpuA
      exact tw u hu 3672#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
  have blkQ : BlkQueuedA Z.T E N (L.mem s') σ' := J.blkQ.keepA
    (fun u hu => by
      unfold Notif.tBlockA
      exact tw u hu 3336#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
    (fun u _ x' h => Or.inr ⟨x', by rw [← hk]; exact h, rfl⟩)
    (fun q z h => by rw [hk]; exact h) (fun q z h => by rw [hk]; exact h)
  exact J.of_stepFinA (Q := Q') (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf)
    (F.wr.mono fun _ h => Or.inl (Or.inl h)) O (SSzA.of_kheap hk)
    (QKeepA.of_kheap hk (by obtain ⟨f, h | h⟩ := hra <;> (subst h; exact DomKeepA.ofKey rfl))) hum (fun _ _ => rfl)
    (BlkOK.bxi blk') sysl symL userOK j7 E'.sched ep ntfn reply bufCover bufAl idle E'.mcp E'.links SI'
    (J.sidle.congr hk hidle
      (by obtain ⟨f, h | h⟩ := hra <;> (subst h; exact Nat.le_refl _))) rv blkQ V'

set_option maxHeartbeats 2000000 in
/-- **`DomainSetSet` at a syscall entry**, the caller included (module docstring). -/
theorem JSyscallA.setDomainA (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {slot len buf x0 t : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Domain)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hl : len ≠ 0#u64) (hd : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok 0#u64)
    (he : Array.index_usize extra 0#usize = ok x0) (hx : x0 ≠ 0#u64) (hx0 : x0 ∈ OS)
    (hcx : capA st s x0 = .Thread t) (hon : L.mem s (affA t) = L.cpu s)
    (hstall : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    ∃ σ1 σ2 s2,
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      invokeDomain (Z := Unit) (.invokeDomainSet (specPtr t) 0) σ1 = ({((), σ2)}, False) ∧
      syscall.decode_invocation st ar s a fl4_abi.label.DomainSetSet len slot (capA st s slot) blk call don false buf
        extra = ok (.Ok (), s2, a) ∧
      (∃ xc, σ.kheap σ.curThread = some (.tcb xc) ∧ RqActA (stUpdA σ σ.curThread xc .restart) σ2) ∧
      ∃ Q, JStage3A st AR { Z with Q := Q } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  obtain ⟨xc, hxc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA
    RS.pl.choose_spec.choose_spec.choose_spec.choose_spec RS.sym RS.run J.toJStage3EntryA.curNotVmA RS.cur RS.vs
    RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hx0).1.2.2.2.2.2 t hcx
  have hon1 := yieldAffKeepA J.sr J1.sr ht ht hon
  obtain ⟨s2, e2, σ2, hD, hra, K⟩ := spec_existsA (J1.setDomain_stepA ht hon1 J.act)
  have hb : ¬ (0#u64 : U64) ≥ layout.NUM_DOMAINS := by
    rw [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
    decide
  have hextra : obj.Slot.cap st x0 s = ok (.Thread t) := by rw [capA_eq, hcx]
  have hdec : syscall.decode_invocation st ar s a fl4_abi.label.DomainSetSet len slot (capA st s slot) blk call don
      false buf extra = ok (.Ok (), s2, a) := by
    rw [hcap, decodeDomain_programA, if_neg Bool.false_ne_true, domainSet_acceptA hl hd hb he hx hextra]
    simp only [hstall, bind_ok, uncurry_apply_pair, hst, e2]
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := fl4_abi.label.DomainSetSet)
    (by rw [hcap]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σ2 m
  obtain ⟨Q, J2⟩ := K sysl symL userOK j7
  exact ⟨_, σ2, s2, hsp, (invokeDomainSet_sameA J1.sr.rest.curDom.1).trans hD, hdec, ⟨xc, hxc, hra⟩, Q, J2⟩

end

end

end Fl4ProofsA64.P3
