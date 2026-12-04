/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 2): **the budget charge's timeout send to a waiting
receiver, with its frame** (`end_timeslice … true` / `charge_budget … true` taking `handle_timeout`).

* **`end_timeslice_sendRecvA`**: at `can = true`, an SC that is not round robin and a current thread not running a VM
  whose timeout handler is an endpoint cap with a receiver waiting: the program runs `handle_timeout`
  (`P3/Stage3TimeoutSendBA`'s `handle_timeout_recvBA`), and `fl4EndTimeslice true` is the spec's `fl4HandleTimeout`
  (one outcome).
* **`charge_budget_sendRecvFrA`**: `charge_budget_noSendFrA`'s sibling on that branch: the charge head, the send, then
  `reschedule_required` / `set_reprogram`. Exports the spec steps (`ChargeSendStepsA`), `YieldQueueRelA`,
  `EpStateRel` and the write set from the entry state (`MFrA`'s, the current thread's fault words and `IpcFpA`).

Named premises: `handle_timeout_recvBA`'s [P] `hmax`, `htu`, `hconv`; its case selectors (`hslot`, `hcap`, `hgc`: the
timeout handler cap; `he`, `hk`, `hd`, `hkd`, `hon`: the receiver waiting on the current core) and record inputs. New
module.
-/
import Fl4ProofsA64.P3.ScEntryBudgetA
import Fl4ProofsA64.P3.Stage3TimeoutSendBA
open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
/-- **`end_timeslice … true` reaching `handle_timeout`**: at an SC that is not round robin and a current thread not
running a VM whose timeout handler is an endpoint cap, the program is `handle_timeout` with the SC's badge, and the
spec is `fl4HandleTimeout`. -/
theorem end_timeslice_timeoutA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit} {t sc : U64} (a : A)
    (H : SchedSRB st Z m κ s σ (specPtr t)) (E0 : StEqA Z.T (L.mem s) σ)
    (ht : t ∈ Z.T) (hc : sc ∈ Z.C)
    (hct : L.curW s = t) (hcs : L.cscW s = sc) (hcur : σ.curSc = scNameA m sc)
    {x : Tcb} (hkx : σ.kheap (specPtr t) = some (.tcb x))
    (hnvm : x.tcbState ≠ .ext .runningVM)
    {y : SchedContext} {n : Nat} (hky : σ.kheap (scNameA m sc) = some (.schedContext y n))
    (hrr : y.scPeriod ≠ 0)
    {slot ep hbg : U64} {sd rv g gr : Bool}
    (hslot : obj.Tcb.slot t layout.tcb.SLOT_TIMEOUT_HANDLER = ok slot)
    (hcap : obj.Slot.cap st slot s = ok (.Endpoint ep hbg sd rv g gr))
    (hgc : getCap (Z := Unit) (getTcbTimeoutHandlerPtr (specPtr t)) σ =
      ({(.endpointCap (specPtr ep) hbg.bv (rightsOfA sd rv g gr), σ)}, False))
    {Post : S × A → Prop}
    (TMO : ∀ bd : U64, bd.bv = y.scBadge → faults.handle_timeout st ar s a t (.Timeout bd) ⦃ r => Post r ⦄) :
    sched.end_timeslice st ar s a true ⦃ r => Post r ⦄ ∧
      fl4EndTimeslice (Z := Unit) true σ = fl4HandleTimeout (Z := Unit) (specPtr t) (.timeout y.scBadge) σ := by
  have hTC := H.sch.curThread.trans (congrArg specPtr hct)
  obtain ⟨y0, n0, hy0, Rs⟩ := H.scr.sc sc hc
  rw [hky] at hy0; cases hy0
  have code : L.mem s (stA t) = sched.TS_RUNNING_VM ↔ x.tcbState = .ext .runningVM := by
    have e : sched.TS_RUNNING_VM = 8#u64 := by unfold sched.TS_RUNNING_VM; rfl
    have eqVal (u v : U64) : u = v ↔ u.val = v.val :=
      ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    rw [e, eqVal, E0 t ht x hkx]
    cases h : x.tcbState with
    | ext q => cases q; simp [tsCodeA]
    | _ => simp [tsCodeA]
  have hv : isValidTimeoutHandler (Z := Unit) (specPtr t) σ = ({(true, σ)}, False) := by
    unfold isValidTimeoutHandler
    rw [nd_pure_bindSc, nd_bind_oneSc hgc]
    rfl
  have spec : fl4EndTimeslice (Z := Unit) true σ = fl4HandleTimeout (specPtr t) (.timeout y.scBadge) σ := by
    unfold fl4EndTimeslice
    rw [nd_gets_bindSc, hcur, nd_bind_oneSc (isRoundRobin_eqA hky), nd_gets_bindSc, hTC]
    unfold getThreadState
    rw [nd_bind_oneSc (threadGet_eqSc _ hkx)]
    let next (b : Bool) : SMonad Unit Unit :=
      if true = true ∧ ¬ decide (y.scPeriod = 0) = true ∧ b = true then do
        let sc ← getSchedContext (scNameA m sc)
        fl4HandleTimeout (specPtr t) (.timeout sc.scBadge)
      else entryRequeueA (scNameA m sc) (specPtr t)
    have ec : (match x.tcbState with
        | .ext .runningVM => (pure false : SMonad Unit Bool) >>= next
        | _ => isValidTimeoutHandler (Z := Unit) (specPtr t) >>= next) =
        (isValidTimeoutHandler (Z := Unit) (specPtr t) >>= next) := by
      cases hts : x.tcbState with
      | ext q => cases q; exact absurd hts hnvm
      | _ => rfl
    change (match x.tcbState with
      | .ext .runningVM => (pure false : SMonad Unit Bool) >>= next
      | _ => isValidTimeoutHandler (Z := Unit) (specPtr t) >>= next) σ = _
    rw [ec, nd_bind_oneSc hv]
    unfold next
    rw [if_pos ⟨rfl, by simpa using hrr, rfl⟩, nd_bind_oneSc (getSchedContext_eqA hky)]
  have guard : (do
      let word ← obj.Tcb.state st t s
      if word != sched.TS_RUNNING_VM then faults.valid_timeout_handler st s t else ok false) ⦃ b =>
        b = true ⦄ := by
    refine WP.spec_bind (obj.Tcb.state.spec s t) ?_
    intro w hw
    rw [hw]
    have ne : L.mem s (stA t) ≠ sched.TS_RUNNING_VM := fun e => hnvm (code.1 e)
    rw [if_pos (bne_iff_ne.2 ne)]
    unfold faults.valid_timeout_handler
    rw [hslot, bind_ok, hcap, bind_ok]
    exact (WP.spec_ok _).2 rfl
  refine ⟨?_, spec⟩
  unfold sched.end_timeslice
  refine WP.spec_bind (sched.cur_sc.spec s) ?_
  intro c ec
  rw [ec.trans hcs]
  refine WP.spec_bind (sched.cur_thread.spec s) ?_
  intro v ev
  rw [ev.trans hct]
  refine WP.spec_bind (is_round_robin_refinesA H.scr hc hky) ?_
  intro rr hrr'
  rw [← cfgResultAssocA]
  refine WP.spec_bind guard ?_
  intro b hb'
  subst hb'
  rw [isRoundRobin_eqA hky] at hrr'
  have e := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hrr'))).1
  rw [← e]
  have hR : ¬ decide (y.scPeriod = 0) = true := by simpa using hrr
  simp only [↓reduceIte, hR, Bool.false_eq_true]
  refine WP.spec_bind (show obj.Sc.badge st sc s ⦃ d => d = L.mem s (scWA sc 48#u64) ⦄ from by
    unfold obj.Sc.badge scWA layout.sc.BADGE
    simp only [lift, bind_ok, L.read_eq, WP.spec_ok]) ?_
  intro bd hbd
  have hBd : bd.bv = y.scBadge := by rw [hbd, Rs.badge]
  exact TMO bd hBd

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
/-- **`end_timeslice` taking the timeout send to a waiting receiver** (module docstring). -/
theorem end_timeslice_sendRecvA {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64}
    {Bf : Set (U64 × Word)} {s : S} {σ : State Unit} {t sc : U64} (a : A)
    (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    {kb : U64} (hPl : PlaceA Z.th kb) (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (core.num.U64.wrapping_add y 8#u64))
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (H : SchedSRB st Z m κ s σ (specPtr t)) (E0 : StEqA Z.T (L.mem s) σ) (hM : McpRelA Z.T m (L.mem s) σ)
    (hY : YieldRelA Z.T Z.C m (L.mem s) σ)
    (ht : t ∈ Z.T) (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64)
    (hct : L.curW s = t) (hcs : L.cscW s = sc) (hcur : σ.curSc = scNameA m sc) (hname : scNameA m sc = specPtr sc)
    (hsc : L.mem s (scA t) = sc)
    {x : Tcb} (hkx : σ.kheap (specPtr t) = some (.tcb x)) (hb : x.tcbSchedContext = some (scNameA m sc))
    (hnvm : x.tcbState ≠ .ext .runningVM) (hRun : SndRunA σ (specPtr t) x) (hD : DonA σ (specPtr t) x)
    {y : SchedContext} {n : Nat} (hky : σ.kheap (scNameA m sc) = some (.schedContext y n))
    (hrr : y.scPeriod ≠ 0)
    {slot ep hbg : U64} {sd rv g gr : Bool}
    (hslot : obj.Tcb.slot t layout.tcb.SLOT_TIMEOUT_HANDLER = ok slot)
    (hcap : obj.Slot.cap st slot s = ok (.Endpoint ep hbg sd rv g gr))
    (hgc : getCap (Z := Unit) (getTcbTimeoutHandlerPtr (specPtr t)) σ =
      ({(.endpointCap (specPtr ep) hbg.bv (rightsOfA sd rv g gr), σ)}, False))
    (he : ep ∈ E) {d : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr ep) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hd : d ∈ Z.T) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hu : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (hrep : RepOKA σ (specPtr d)) (hon : L.mem s (affA d) = L.cpu s)
    (hni : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c) :
    sched.end_timeslice st ar s a true ⦃ r => r.2 = a ∧ ∃ τ,
      fl4EndTimeslice (Z := Unit) true σ = ({((), τ)}, False) ∧
      fl4HandleTimeout (Z := Unit) (specPtr t) (.timeout y.scBadge) σ = ({((), τ)}, False) ∧
      sendIpc (Z := Unit) true false hbg.bv g gr false (specPtr t) (specPtr ep)
        (updK σ (specPtr t) (.tcb { x with tcbFault := some (.timeout y.scBadge) })) = ({((), τ)}, False) ∧
      (∃ Q' R', YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ) ∧
      EpStateRel Z.T E R Bf (L.mem r.1) τ ∧
      WritesIn st s r.1 (fun b => FaultWA t b ∨ Endp.TmoFpA st Z m R Bf σ s t ep d b) ∧ SSzA σ τ ⦄ := by
  -- the handler's inputs in the `specPtr` form
  have hsc' : x.tcbSchedContext = some (specPtr (L.mem s (scA t))) := by rw [hb, hname, hsc]
  have hky' : σ.kheap (specPtr (L.mem s (scA t))) = some (.schedContext y n) := by rw [hsc, ← hname]; exact hky
  have hsc0' : L.mem s (scA t) ≠ 0#u64 := by rw [hsc]; exact hsc0
  have tail := fun bd (hBd : bd.bv = y.scBadge) =>
    handle_timeout_recvBA (st := st) (ar := ar) a P PE HE hPl hSt hV hC hNative hoff hmax htu hconv H hM hY ht hkx
      hRun hD hslot hcap hgc he hk hd hkd hu hal hrep hon hni hsc0' hsc' hky' bd
  have G := fun {Post : S × A → Prop} (TMO : ∀ bd : U64, bd.bv = y.scBadge →
      faults.handle_timeout st ar s a t (.Timeout bd) ⦃ r => Post r ⦄) =>
    end_timeslice_timeoutA (st := st) (ar := ar) a H E0 ht hc hct hcs hcur hkx hnvm hky hrr hslot hcap hgc TMO
  have spec := (G (Post := fun _ => True) fun bd hBd => WP.spec_mono (tail bd hBd) fun _ _ => trivial).2
  refine (G fun bd hBd => WP.spec_mono (tail bd hBd) ?_).1
  rintro r ⟨ha, τ, hsp, hsi, hQ, HE', hw, hz⟩
  rw [hBd] at hsp hsi
  exact ⟨ha, τ, spec.trans hsp, hsp, hsi, hQ, HE', hw, hz⟩

variable (st) in
/-- **The facts after `charge_budget`'s head** (the charge and the consumed reset) that the timeout send gets. -/
structure ChargeHeadA (Z : XSetsA) (m : McState) (κ : U64 → U64) (used : Ticks) (s : S) (σ : State Unit) (s2 : S)
    (τ : State Unit) : Prop where
  head : ∃ y n, fl4ChargeHead (Z := Unit) σ.curSc used σ = ({((), updKSc σ σ.curSc (.schedContext y n))}, False) ∧
    τ = { updKSc σ σ.curSc (.schedContext y n) with consumedTime := 0 }
  frame : MFrA (st := st) Z m s s2 σ τ
  sr : SchedSRB st Z m κ s2 τ τ.curThread
  stq : StEqA Z.T (L.mem s2) τ
  mcp : McpRelA Z.T m (L.mem s2) τ
  yr : YieldRelA Z.T Z.C m (L.mem s2) τ
  keep : ScChargeKeepA σ τ
  run : schedulable τ.curThread τ = true
  cur : τ.curThread = σ.curThread
  csc : τ.curSc = σ.curSc
  act : ∀ z k, σ.kheap σ.curSc = some (.schedContext z k) → scActive z = true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- **`charge_budget … true` taking the timeout send, with the frame** (module docstring): the head as
`charge_budget_noSendFrA`, `end_timeslice` by the callback `SEND` at the head's state, then `reschedule_required` and
`set_reprogram` (`entryRescheduleFrA`). The current thread is schedulable after the head (`hsch`). -/
theorem charge_budget_sendFrA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (E : YieldQueueRelA (st := st) Z m κ s σ) (I : CurInvA σ) (Idle : ActIdleA σ)
    (P : EntryBudgetPlaceA st m κ s σ) (a : A)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄) (used : U64)
    (hsch : ∀ σ1, fl4ChargeHead (Z := Unit) σ.curSc used.bv σ = ({((), σ1)}, False) →
      schedulable σ.curThread { σ1 with consumedTime := 0 } = true)
    {Post : S → State Unit → Prop}
    (SEND : ∀ s2 τ (sc : U64) (x : Tcb) (y : SchedContext) (n : Nat), ChargeHeadA st Z m κ used.bv s σ s2 τ →
      sc ∈ Z.C → L.cscW s2 = sc → σ.curSc = scNameA m sc → sc ≠ 0#u64 → L.mem s2 (scA (L.curW s2)) = sc →
      τ.kheap (specPtr (L.curW s2)) = some (.tcb x) → x.tcbSchedContext = some (scNameA m sc) →
      τ.kheap (scNameA m sc) = some (.schedContext y n) →
      sched.end_timeslice st ar s2 a true ⦃ r => r.2 = a ∧ ∃ τ3,
        fl4EndTimeslice (Z := Unit) true τ = ({((), τ3)}, False) ∧
        (∃ Q' R', YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ3) ∧ Post r.1 τ3 ⦄) :
    sched.charge_budget st ar s a used true ⦃ r => r.2 = a ∧ ∃ s2 τ s3 τ3 τ4 Q3 R3 Q4,
      ChargeHeadA st Z m κ used.bv s σ s2 τ ∧
      fl4EndTimeslice (Z := Unit) true τ = ({((), τ3)}, False) ∧
      YieldQueueRelA (st := st) { Z with Q := Q3, R := R3 } m κ s3 τ3 ∧ Post s3 τ3 ∧
      reschedReprogA τ3 = ({((), τ4)}, False) ∧
      fl4ChargeBudget (Z := Unit) used.bv true σ = ({((), τ4)}, False) ∧
      YieldQueueRelA (st := st) { Z with Q := Q4, R := R3 } m κ r.1 τ4 ∧
      τ4.kheap = τ3.kheap ∧ τ4.releaseQueue = τ3.releaseQueue ∧ τ4.idleThread = τ3.idleThread ∧
      τ4.machineState = τ3.machineState ∧ τ4.curTime = τ3.curTime ∧ τ4.consumedTime = τ3.consumedTime ∧
      τ4.schedulerAction = .chooseNewThread ∧
      MFrA (st := st) { Z with Q := Q3, R := R3 } m s3 r.1 τ3 τ4 ⦄ := by
  let H := E.sched
  let sc := L.cscW s
  let p := scNameA m sc
  have hsc : sc ∈ Z.C := H.cscC
  have hcur : σ.curSc = p := H.currentScA
  obtain ⟨x, n, hk, R⟩ := H.scr.sc sc hsc
  have ha := entryActiveA H.toSchedSRN I P.cores hk
  have hid : m.idleScOf m.curCore = specPtr (L.mem s (L.nodeA s layout.node.IDLE_SC)) := by
    rw [H.sch.core]
    exact H.sch.idleScOf _ H.sch.cpuCs
  have hb : decide (sc ≠ L.mem s (L.nodeA s layout.node.IDLE_SC)) = decide (σ.curSc ≠ idleScPtr) := by
    rw [hcur]
    exact idle_testA hid (H.sch.scOff sc hsc)
  unfold sched.charge_budget
  refine WP.spec_bind (sched.cur_sc.spec s) ?_
  intro c hc
  rw [show c = sc from hc]
  rw [eq_of_spec_fd (sched.idle_sc.specA (st := st) s), bind_ok, sc_ne_eqA, bind_ok]
  refine WP.spec_bind (entryChargeHeadEqA H I a hag hLimit hMin hsc rfl hcur hk P.notIdle used _ hb) ?_
  rintro s1 ⟨y, hHead, H1, hOwn, hAct, hY, hRp, hMx, w1⟩
  have hNe : scActive x = true → y.scRefills ≠ [] := fun hA => by
    obtain ⟨z0, n0, hz0, R1⟩ := H1.scr.sc sc hsc
    change (updKSc σ p (.schedContext y n)).kheap (scNameA m sc) = _ at hz0
    rw [updKSc_same] at hz0; cases hz0
    have hx := R1.strong (hAct.trans hA)
    have ne := refills_neL hx.wf
    simpa [hx.refills] using ne
  have KS : ScChargeKeepA σ (updKSc σ p (.schedContext y n)) :=
    scChargeKeep_updA hk hRp hY hOwn hMx hNe rfl
  let σ1 := updKSc σ p (.schedContext y n)
  change SchedSRB st Z m κ s1 σ1 σ.curThread at H1
  refine WP.spec_bind (sched.set_consumed.spec s1 0#u64) ?_
  rintro s2 rfl
  let τ := { σ1 with consumedTime := 0 }
  let s2 := L.wr s1 (L.nodeA s1 layout.node.CONSUMED) 0#u64
  obtain ⟨H2, w2⟩ := H1.clearConsumedA
  change SchedSRB st Z m κ s2 τ τ.curThread at H2
  have frame1 : MFrA (st := st) Z m s s1 σ σ1 := cfgScFrameA (st := st) hsc hk w1
  have frame2 : MFrA (st := st) Z m s1 s2 σ1 τ :=
    MFrA.of_sw rfl (w2.mono fun _ e => Or.inl (e ▸ H1.node_sks H1.sch.cpuCs (by
      unfold layout.node.CONSUMED; decide)))
  have frame : MFrA (st := st) Z m s s2 σ τ := frame1.trans frame2 rfl rfl
  obtain ⟨E2, M2, Y2⟩ := entryScFrameA E hsc hk (show τ.kheap = σ1.kheap from rfl) hY frame
  have h2 : τ.kheap p = some (.schedContext y n) := updKSc_same _ _ _
  have I2 := entryCurInvA I hcur hk (hAct.trans ha)
  obtain ⟨t, hkt, hB, hIPC⟩ := I2.tcb
  let ct := L.curW s2
  have hCt : τ.curThread = specPtr ct := H2.sch.curThread
  have hkt' : τ.kheap (specPtr ct) = some (.tcb t) := by rwa [← hCt]
  refine WP.spec_bind (sched.cur_thread.spec s2) ?_
  intro c hc
  rw [show c = ct from hc, is_schedulable_eqA, schedulable_eqA H2.toSchedSRN H2.curT
    (H2.relOn H2.curT H2.curOn) E2, bind_ok]
  have hRun : schedulable (specPtr ct) τ = true := by
    rw [← hCt]
    exact hsch σ1 hHead
  rw [if_pos hRun]
  have hcs : L.cscW s2 = sc := by
    apply scRenA_inj m (H2.sch.scOff _ H2.cscC) (H.sch.scOff _ hsc)
    exact H2.currentScA.symm.trans hcur
  have hBack : t.tcbSchedContext = some p := hcur ▸ hB
  obtain ⟨t', eT, hWord⟩ := H2.sch.tcb ct H2.curT
  rw [hkt'] at eT; cases eT
  have hz : L.mem s2 (scA ct) ≠ 0#u64 := by
    intro e
    rw [hBack, e, optScA, if_pos rfl] at hWord
    cases hWord
  have hWordS : L.mem s2 (scA ct) = sc := by
    apply scRenA_inj m (H2.sch.scOff _ (H2.rest.scMem ct H2.curT hz)) (H.sch.scOff _ hsc)
    rw [hBack, optScA, if_neg hz] at hWord
    exact (Option.some.inj hWord).symm
  have sc0 : sc ≠ 0#u64 := hWordS ▸ hz
  have CH : ChargeHeadA st Z m κ used.bv s σ s2 τ :=
    ⟨⟨y, n, by have h := hHead; rw [show scNameA m sc = σ.curSc from hcur.symm] at h; exact h, by rw [hcur]⟩, frame, H2, E2, M2, Y2, KS, hCt.symm ▸ hRun, rfl, rfl,
      fun z k hz => by rw [hcur, hk] at hz; cases hz; exact ha⟩
  refine WP.spec_bind (SEND s2 τ sc t y n CH hsc hcs hcur sc0 hWordS hkt' hBack h2) ?_
  rintro ⟨s3, a3⟩ ⟨ha3, τ3, he, ⟨Q3, R3, H3⟩, hP⟩
  simp only [uncurry_apply_pair]
  rw [← cfgResultAssocA]
  refine WP.spec_bind (entryRescheduleFrA H3) ?_
  rintro s4 ⟨τ4, Q4, he', H4, hk4, hr4, hi4, hm4, ht4, hc4, ha4, f4⟩
  rw [WP.spec_ok]
  refine ⟨ha3, s2, τ, s3, τ3, τ4, Q3, R3, Q4, CH, he, H3, hP, he', ?_, H4, hk4, hr4, hi4, hm4, ht4, hc4, ha4, f4⟩
  unfold fl4ChargeBudget
  rw [nd_gets_bindSc, nd_bind_oneSc hHead]
  rw [nd_bind_oneSc (show NonDet.modify (fun s : State Unit => { s with consumedTime := 0 }) σ1 =
    ({((), τ)}, False) from rfl)]
  repeat rw [nd_gets_bindSc]
  rw [NonDet.when, if_pos (hCt.symm ▸ hRun)]
  rw [nd_bind_oneSc he]
  exact he'

end

end Fl4ProofsA64.P3.Sched
