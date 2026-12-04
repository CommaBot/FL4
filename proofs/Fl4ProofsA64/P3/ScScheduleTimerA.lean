import Fl4ProofsA64.P3.ScDeadlineA
import Fl4ProofsA64.P3.ScDomainA
import Fl4ProofsA64.P3.ScSchedWordsA
import Fl4ProofsA64.P3.SpecFrA
import Fl4ProofsA64.P3.VsUnmapA

/-! The scheduler's timer phase. [P] `SniHypA` supplies the hardware
deadline operation. [J] The timer queue supplies the observed minimum at
this phase, and the installed current SC has a live refill head. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

private theorem timerGetScA {σ : State Unit} {t : ObjRef} {x : Tcb} {p : ObjRef}
    (ht : σ.kheap t = some (.tcb x)) (link : x.tcbSchedContext = some p) :
    (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t >>= NonDet.assertOpt) σ = ({(p, σ)}, False) := by
  unfold getTcbObjRef
  rw [nd_bind_oneSc (threadGet_eqSc _ ht), link]
  rfl

private theorem deadlineReleaseA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ) :
    ∃ release : Option U64,
      (let t := L.mem s (L.nodeA s layout.node.RELEASE_HEAD)
       match release with
       | none => t = 0#u64
       | some left => t ≠ 0#u64 ∧ sched.ready_time st s t = ok left) ∧
      fl4ReleaseDeadline σ.releaseQueue σ = ({(release.map UScalar.bv, σ)}, False) := by
  have core := H.core.release _ H.sch.cpuCs
  have head : L.mem s (L.nodeA s layout.node.RELEASE_HEAD) = (Z.R (L.cpu s)).headD 0#u64 := core.head
  cases list : Z.R (L.cpu s) with
  | nil =>
    have empty : σ.releaseQueue = [] := by rw [H.rest.rel, list]; rfl
    refine ⟨none, by rw [head, list]; rfl, ?_⟩
    unfold fl4ReleaseDeadline
    rw [empty]
    rfl
  | cons t rest =>
    have q : σ.releaseQueue = specPtr t :: rest.map specPtr := by rw [H.rest.rel, list]; rfl
    have inR : t ∈ Z.R (L.cpu s) := by rw [list]; exact List.mem_cons_self
    have ht : t ∈ Z.T := core.mem _ inR
    have t0 := (tcb_ne01Sc (H.core.tcbs t ht)).1
    have hq : specPtr t ∈ σ.releaseQueue := by rw [q]; exact List.mem_cons_self
    obtain ⟨x, p, y, n, hx, link, hy, active⟩ := H.inv.relSc _ hq
    obtain ⟨x', hx', word⟩ := H.sch.tcb t ht
    rw [hx] at hx'; cases hx'
    let sc := L.mem s (scA t)
    have nz : sc ≠ 0#u64 := by
      intro e
      rw [word, optScA, if_pos e] at link
      cases link
    have nextScName : p = scNameA m sc := by
      rw [word, optScA, if_neg nz] at link
      exact (Option.some.inj link).symm
    subst p
    have hm := H.rest.scMem t ht nz
    obtain ⟨y', k, eq, rel⟩ := H.scr.sc sc hm
    rw [hy] at eq; cases eq
    have strong := rel.strong active
    have hd := refillHd_eqA strong.wf strong.refills
    let raw := (L.refill s sc (L.rhead s sc)).time
    refine ⟨some raw, ?_, ?_⟩
    · rw [head, list]
      exact ⟨t0, eq_of_spec_fd (sched.ready_time.spec s t)⟩
    · unfold fl4ReleaseDeadline
      rw [q]
      change ((getTcbObjRef Tcb.tcbSchedContext (specPtr t) >>= NonDet.assertOpt) >>= _) σ = _
      rw [nd_bind_oneSc (timerGetScA hx link), nd_bind_oneSc (getRefillHead_eqA hy (H.inv.ne hy active)), hd]
      rfl

private theorem yieldMachineStateA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ) (ms : MachineState) :
    YieldQueueRelA (st := st) Z m κ s {σ with machineState := ms} := by
  let R := H.sched
  exact ⟨⟨{
    R.toSchedSRN with
    sch := ⟨R.sch.core, R.sch.cpuCs, R.sch.curOfW, R.sch.curScOfW, R.sch.cur, R.sch.csc, R.sch.idle,
      R.sch.idleOf, R.sch.idleScOf, R.sch.act, R.sch.time, R.sch.aff, R.sch.affT, R.sch.tcb, R.sch.sc, R.sch.scOff⟩
    rest := ⟨R.rest.rq, R.rest.rqDom, R.rest.rel, R.rest.consumed, R.rest.repr, R.rest.curDom, R.rest.domTime,
      R.rest.prio, R.rest.scMem, R.rest.refillMax⟩
    scr := ⟨R.scr.sc⟩
    scp := R.scp.of_kheap (fun _ _ => rfl)
    inv := R.inv.of_kheap rfl rfl }, R.rd⟩, H.states, H.mcp, ⟨H.links.tcb, H.links.toSc, H.links.frm⟩⟩

private theorem setDeadline_chooseA (σ : State Unit) (d : Time) :
    ∃ ms, ((), {σ with machineState := ms}) ∈ (doMachineOp (Z := Unit) (setDeadline d) σ).1 := by
  have ok : NdOkA MsA (doMachineOp (Z := Unit) (setDeadline d)) :=
    doMachineOp_okA (machineOpLift_okA _)
  obtain ⟨⟨u, τ⟩, mem⟩ := (ok σ).2.1
  obtain ⟨ms, rfl⟩ := (ok σ).2.2 _ mem
  cases u
  exact ⟨ms, mem⟩

/-- The same deadline decision, concrete hardware observation and
scheduler relation after setting the timer. -/
theorem set_next_interrupt_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} {a : A} (H : YieldQueueRelA (st := st) Z m κ s σ)
    (domains : numDomains = 1) {timer : A → Nat → DeadlineViewA}
    (P : SniHypA ar timer a (L.cpu s).val) (view : State Unit → Fl4TimerView)
    {earliest : U64} (read : fl4_core_a64.timer.earliest st s = ok earliest)
    (earliestEq : (view σ).earliest = earliest.bv)
    (armedEq : (view σ).armed = (L.mem s (L.nodeA s layout.node.ARMED)).bv)
    {x : Tcb} (tc : σ.kheap σ.curThread = some (.tcb x))
    (link : x.tcbSchedContext = some σ.curSc)
    {y : SchedContext} {n : Nat} (sc : σ.kheap σ.curSc = some (.schedContext y n))
    (active : scActive y = true) :
    sched.set_next_interrupt st ar s a ⦃ r => ∃ τ,
      ((), τ) ∈ (fl4SetNextInterrupt view σ).1 ∧
      YieldQueueRelA (st := st) Z m κ r.1 τ ∧ MFrA (st := st) Z m s r.1 σ τ ∧
      (r.1 = s ∨ ∃ v, r.1 = L.wr s (L.nodeA s layout.node.ARMED) v) ⦄ := by
  let scWord := L.mem s (scA (L.curW s))
  have cur : σ.curThread = specPtr (L.curW s) := by
    rw [← H.sched.sch.cur, H.sched.sch.core]
    exact H.sched.sch.curOfW _ H.sched.sch.cpuCs
  obtain ⟨x', hx, hword⟩ := H.sched.sch.tcb (L.curW s) H.sched.curT
  rw [← cur, tc] at hx; cases hx
  have nz : scWord ≠ 0#u64 := by
    intro e
    rw [hword, optScA, if_pos e] at link
    cases link
  have nextScName : σ.curSc = scNameA m scWord := by
    rw [hword, optScA, if_neg nz] at link
    exact (Option.some.inj link).symm
  obtain ⟨y', k, hk, rel⟩ := H.sched.scr.sc scWord (H.sched.rest.scMem _ H.sched.curT nz)
  rw [← nextScName, sc] at hk; cases hk
  have strong := rel.strong active
  let amount := (L.refill s scWord (L.rhead s scWord)).amount
  have amountEq : (refillHd y).rAmount = amount.bv :=
    congrArg Refill.rAmount (refillHd_eqA strong.wf strong.refills)
  obtain ⟨release, releaseWord, releaseAbs⟩ := deadlineReleaseA H.sched
  let inputs : DeadlineInputsA := ⟨amount, release, earliest, L.curW s, L.idleW s⟩
  have inputRel : SniReadsA (st := st) s inputs := by
    refine ⟨eq_of_spec_fd (sched.cur_thread.spec s), eq_of_spec_fd (sched.idle_thread.spec' s), ?_, releaseWord, read⟩
    dsimp only [inputs]
    rw [eq_of_spec_fd (obj.Tcb.sc.spec s _), bind_ok, eq_of_spec_fd (sporadic.head.spec s _), bind_ok]
  let now := L.curTime s
  let armed := L.mem s (L.nodeA s layout.node.ARMED)
  let d := fl4Deadline now.bv amount.bv none (release.map UScalar.bv) (fl4UsToTicks 1) earliest.bv
  let keep := fl4KeepsDeadline now.bv armed.bv d (decide (L.curW s = L.idleW s))
  have comparison : decide (σ.curThread = σ.idleThread) = decide (L.curW s = L.idleW s) := by
    rw [cur, H.sched.sch.idle]
    exact decide_eq_decide.2 ⟨specPtr_inj, congrArg specPtr⟩
  have σtime : σ.curTime = now.bv := H.sched.sch.time
  have one : ¬ numDomains > 1 := by simp [domains]
  have abs : fl4SetNextInterrupt view σ = (if keep then NonDet.pure () σ else doMachineOp (setDeadline d) σ) := by
    unfold fl4SetNextInterrupt
    rw [nd_bind_oneSc (show NonDet.get σ = ({(σ, σ)}, False) from rfl),
      nd_bind_oneSc (timerGetScA tc link), nd_bind_oneSc (getRefillHead_eqA sc (H.sched.inv.ne sc active))]
    rw [nd_bind_oneSc releaseAbs]
    simp only [if_neg one, σtime, amountEq, earliestEq, armedEq, comparison]
    change (if keep then NonDet.pure () else doMachineOp (setDeadline d)) σ = _
    by_cases h : keep
    · simp only [if_pos h]
    · simp only [if_neg h]
  refine WP.spec_mono (set_next_interrupt_wordsA inputRel P) ?_
  intro r h
  change (if keep then r = (s, a) else DeadlineOutcomeA (st := st) timer s a d r) at h
  by_cases kept : keep
  · rw [if_pos kept] at h
    subst r
    exact ⟨σ, by rw [abs, if_pos kept]; exact Set.mem_singleton _, H, MFrA.refl _ _ _ _, Or.inl rfl⟩
  · rw [if_neg kept] at h
    obtain ⟨value, _, hw, _⟩ := h
    obtain ⟨ms, mem⟩ := setDeadline_chooseA σ d
    let τ := {σ with machineState := ms}
    have base : YieldQueueRelA (st := st) Z m κ s τ := yieldMachineStateA H ms
    have noRepr : layout.node.ARMED ≠ layout.node.REPROGRAM := by
      unfold layout.node.ARMED layout.node.REPROGRAM; decide
    have out := writeSchedulerTimerA base (o := layout.node.ARMED) (Or.inr rfl) value
    refine ⟨τ, by rw [abs, if_neg kept]; exact mem, ?_, ?_, Or.inr ⟨value, hw⟩⟩
    · rw [hw]
      let repr : Bool :=
        if layout.node.ARMED = layout.node.REPROGRAM then decide (value ≠ 0#u64) else τ.reprogramTimer
      have eq : {τ with reprogramTimer := repr} = τ := by simp only [repr, if_neg noRepr]
      exact eq ▸ out.1
    · rw [hw]
      exact ⟨out.2.wr, SKeepA.of_kheap rfl, SSzA.of_kheap rfl⟩

/-- [J] The local timer-queue minimum and the installed live SC at the
point where the scheduler may program the timer. -/
def ScheduleTimerInputsA (s : S) (σ : State Unit) (view : State Unit → Fl4TimerView) : Prop :=
  ∃ earliest, fl4_core_a64.timer.earliest st s = ok earliest ∧ (view σ).earliest = earliest.bv ∧
    (view σ).armed = (L.mem s (L.nodeA s layout.node.ARMED)).bv ∧
    ∃ x y n, σ.kheap σ.curThread = some (.tcb x) ∧ x.tcbSchedContext = some σ.curSc ∧
      σ.kheap σ.curSc = some (.schedContext y n) ∧ scActive y = true

/-- [S] No pending local IPI is sent after the scheduler timer tail. -/
def SilentScheduleIpiA (s : S) : Prop :=
  L.mem s (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING) = 0#u64 ∧
    L.mem s (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING_HI) = 0#u64

/-- A write of the local `ARMED` or `REPROGRAM` word keeps both pending-IPI words. -/
theorem SilentScheduleIpiA.wr_timer {s : S} (H : SilentScheduleIpiA (st := st) s)
    (fit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64) (al : (L.ksb s).val % 8 = 0) (cpu : (L.cpu s).val < 128)
    {o : U64} (ho : o = layout.node.ARMED ∨ o = layout.node.REPROGRAM) (v : U64) :
    SilentScheduleIpiA (st := st) (L.wr s (L.nodeA s o) v) := by
  have ov : o.val = 80 ∨ o.val = 56 := by
    rcases ho with rfl | rfl
    · exact Or.inl (by simp [layout.node.ARMED])
    · exact Or.inr (by simp [layout.node.REPROGRAM])
  have vo := nodeAt_valSc (s := s) (c := L.cpu s) (o := o) fit cpu (by omega)
  have keep (k : U64) (hk : k.val = 120 ∨ k.val = 128) :
      L.mem (L.wr s (L.nodeA s o) v) (L.nodeAt s (L.cpu s) k) = L.mem s (L.nodeAt s (L.cpu s) k) := by
    have vk := nodeAt_valSc (s := s) (c := L.cpu s) (o := k) fit cpu (by omega)
    unfold LawfulStore.nodeA
    apply L.mem_wr_ne
    · unfold Aligned; omega
    · unfold Aligned; omega
    · omega
  unfold SilentScheduleIpiA at H ⊢
  rw [L.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _), nodeAt_of_ksb (L.ksb_wr _ _ _),
    keep _ (Or.inl (by simp [layout.node.IPI_PENDING])), keep _ (Or.inr (by simp [layout.node.IPI_PENDING_HI]))]
  exact H

/-- The armed-deadline decision followed by reprogram-bit clearing and
the local silent send. In the quiet branch the timer is untouched. -/
theorem schedule_timer_tail_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} {a : A} (H : YieldQueueRelA (st := st) Z m κ s σ)
    {timer : A → Nat → DeadlineViewA} (view : State Unit → Fl4TimerView) (domains : numDomains = 1)
    (input : σ.reprogramTimer = true → ScheduleTimerInputsA (st := st) s σ view)
    (platform : σ.reprogramTimer = true → SniHypA ar timer a (L.cpu s).val)
    (silent : SilentScheduleIpiA (st := st) s) :
    (do
      let cpu ← st.cur_cpu s
      let prog ← obj.node_get st s cpu layout.node.REPROGRAM
      let (s1, a1) ← if prog != 0#u64 then do
        let (s2, a2) ← sched.set_next_interrupt st ar s a
        let s3 ← obj.node_set st s2 cpu layout.node.REPROGRAM 0#u64
        ok (s3, a2)
        else ok (s, a)
      smp.send_pending st ar s1 a1) ⦃ r => ∃ τ,
      ((), τ) ∈ ((NonDet.when σ.reprogramTimer (do
        fl4SetNextInterrupt view
        NonDet.modify fun r : State Unit => {r with reprogramTimer := false})) σ).1 ∧
      YieldQueueRelA (st := st) Z m κ r.1 τ ∧ MFrA (st := st) Z m s r.1 σ τ ⦄ := by
  rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_get.spec s _ _), bind_ok]
  have read : (L.mem s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) != 0#u64) = σ.reprogramTimer := by
    rw [H.sched.rest.repr]
    generalize L.mem s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) = w
    apply Bool.eq_iff_iff.2
    exact bne_iff_ne.trans (Iff.of_eq decide_eq_true_eq).symm
  rw [read]
  by_cases h : σ.reprogramTimer = true
  · rw [if_pos h, cfgResultAssocA]
    obtain ⟨earliest, obs, eq, armed, x, y, n, ht, link, hs, alive⟩ := input h
    refine WP.spec_bind (set_next_interrupt_refinesA H domains (platform h) view obs eq armed ht link hs alive) ?_
    rintro ⟨s2, a2⟩ ⟨ρ, abs, rel, frame, shape⟩
    simp only [uncurry_apply_pair]
    rw [← frame.wr.2.1, eq_of_spec_fd (obj.node_set.spec s2 _ _ _), bind_ok, bind_ok]
    let s3 := L.wr s2 (L.nodeA s2 layout.node.REPROGRAM) 0#u64
    let τ := {ρ with reprogramTimer := false}
    have out := writeSchedulerTimerA rel (o := layout.node.REPROGRAM) (Or.inl rfl) 0#u64
    simp only [if_pos rfl, ne_eq, not_true_eq_false, decide_false] at out
    have hs3 : YieldQueueRelA (st := st) Z m κ s3 τ := out.1
    have fm : MFrA (st := st) Z m s s3 σ τ := frame.trans out.2 rfl rfl
    have cpuLt (z : S) (c : (L.cpu z) ∈ Z.Cs) (n : ∃ n, 0 < n ∧ n ≤ 128 ∧ ∀ c : U64, c ∈ Z.Cs ↔ c.val < n) :
        (L.cpu z).val < 128 := by
      obtain ⟨n, _, hn, cs⟩ := n
      have := (cs _).1 c
      omega
    have quiet2 : SilentScheduleIpiA (st := st) s2 := by
      change (s2 = s ∨ ∃ v, s2 = L.wr s (L.nodeA s layout.node.ARMED) v) at shape
      rcases shape with e | ⟨v, e⟩
      · rw [e]; exact silent
      · rw [e]
        exact silent.wr_timer H.sched.ksFit H.sched.toSchedSRN.ksb_al (cpuLt s H.sched.sch.cpuCs H.sched.csN)
          (Or.inl rfl) v
    obtain ⟨lo, hi⟩ : SilentScheduleIpiA (st := st) s3 :=
      quiet2.wr_timer rel.sched.ksFit rel.sched.toSchedSRN.ksb_al (cpuLt s2 rel.sched.sch.cpuCs rel.sched.csN)
        (Or.inr rfl) 0#u64
    change smp.send_pending st ar s3 a2 ⦃ _ ⦄
    rw [send_pending_silentA (ar := ar) s3 a2 lo hi, WP.spec_ok]
    refine ⟨τ, ?_, hs3, fm⟩
    rw [NonDet.when, if_pos h]
    exact mem_bindA.2 ⟨((), ρ), abs, Set.mem_singleton _⟩
  · rw [if_neg h, bind_ok]
    obtain ⟨lo, hi⟩ := silent
    change smp.send_pending st ar s a ⦃ _ ⦄
    rw [send_pending_silentA (ar := ar) s a lo hi, WP.spec_ok]
    refine ⟨σ, ?_, H, MFrA.refl _ _ _ _⟩
    rw [NonDet.when, if_neg h]
    exact Set.mem_singleton _

end

end Fl4ProofsA64.P3.Sched
