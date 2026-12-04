/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, Plan A, item 1): **the record across `schedule`**.

`JStage3A.acrossSchedA`: from the record at the entry (for A64 P1's walk of `schedule`), the record and `FireRecA` at
the post-fire state `σ1`, the schedule tail `σ1 → τ` with its footprint (`MFrA`, `SchedFrameA`, `schedule_exitA`) and
`YieldQueueRelA` at `τ`, the record holds at `τ`, at a hardware root related to the new arch state.

Named premises:
* [P] `arR`: after `schedule`'s root switch the new arch state is `AR`-related to some hardware root (`AR` is the
  platform's abstract relation).
* `hC` (record edit #8, item 4: the weakened `ct_not_in_q` at the post-fire record; today `JStage3A.sinv.ctQ`).

New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryFinishA
import Fl4ProofsA64.P3.Stage3SchedBindA
import Fl4ProofsA64.P3.Stage3SchedCtQA
import Fl4ProofsA64.P3.IpcScGlueA
import Fl4ProofsA64.P3.DelPoolKeepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.OuterEntry Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- **The scheduler with its post-fire state, footprint and spec frame**: `schedule_tailMemA` and `schedule_stepA`
together, and the other cores' current threads are kept. -/
theorem schedule_exitA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} {a : A} {tm : A → Nat → DeadlineViewA}
    {AR : A → HwRootA → Prop} (P : ArchSwFA st ar) (view : State Unit → Fl4TimerView)
    (inputs : ScheduleInputsA (st := st) Z m κ s a σ ar tm view AR)
    {FF : S → S → State Unit → State Unit → Prop}
    (fireF : timer.fire st ar s a ⦃ r => ∃ σ1 Q R,
      fl4TimerFires σ σ1 ∧ YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ r.1 σ1 ∧ IdleThreadsA m σ1 ∧
      FF s r.1 σ σ1 ⦄) :
    sched.schedule st ar s a ⦃ r => ∃ s1 σ1 τ Q R Tcur Ccur,
      FF s s1 σ σ1 ∧ fl4TimerFires σ σ1 ∧ ((), τ) ∈ (SchedTail kLimitA view σ1).1 ∧
      YieldQueueRelA (st := st) {Z with Q := Q, R := R, curOf := Tcur, curScOf := Ccur} m κ r.1 τ ∧
      MFrA (st := st) Z m s1 r.1 σ1 τ ∧ SchedFrameA σ1 τ ∧ (∀ k, k ≠ m.curCore → Tcur k = Z.curOf k) ⦄ := by
  rw [schedule_phasesA]
  refine WP.spec_bind (reachedResultA (awaken_stepA fireF)) ?_
  rintro ⟨sA, aA⟩ ⟨wake, sF, σ1, σ2, Q, R, FFh, fires, waking, wakeRel, Fa, Sa⟩
  simp only [uncurry_apply_pair]
  have steps := inputs.selection (sA, aA) σ1 σ2 Q R wake fires waking wakeRel
  refine WP.spec_bind (reachedResultA (select_action_refinesA wakeRel P steps.action steps.domain steps.roots)) ?_
  rintro ⟨s2, a2⟩ ⟨selected, σ3, Q', _, selection, _, H2, frame⟩
  simp only [uncurry_apply_pair]
  have ready := inputs.tail (sA, aA) (s2, a2) σ1 σ2 σ3 Q R Q' wake selected fires waking selection frame H2
  refine WP.spec_mono (schedule_tail_refinesA H2 view inputs.oneDomain inputs.minAgree ready) ?_
  rintro r ⟨τ, C, tail, H3, Ftail⟩
  refine ⟨sF, σ1, τ, Q', R, _, C, FFh, fires, ?_, H3, ?_, ?_, fun k hk => Function.update_of_ne hk _ _⟩
  · unfold SchedTail
    rw [nd_bind_oneSc waking, nd_bind_oneSc (checkDomainTime_single_specA σ2 inputs.oneDomain)]
    unfold fl4SelectThread
    rw [nd_bind_assocSc, nd_bind_oneSc selection]
    exact tail
  · exact (Fa.trans frame rfl rfl).trans Ftail rfl rfl
  · have Sb : SchedFrameA σ2 σ3 := by
      have hm : ((), σ3) ∈ (fl4SelectAction (Z := Unit) layout.NUM_DOMAIN_SCHEDULES.val σ2).1 := by
        rw [selection]; exact Set.mem_singleton _
      exact fl4SelectAction_presA _ σ2 _ hm
    have Sc : SchedFrameA σ3 τ :=
      (inferInstance : SPresInst (setSchedulerAction (Z := Unit) .resumeCurThread >>= fun _ => fl4ScAndTimer view)).pres
        σ3 _ tail
    exact PreO.trans Sa (PreO.trans Sb Sc)

/-! ## Words off the scheduler write set -/

/-- A scheduler write inside a typed object that is not an IRQ-node slot is one of a TCB's four scheduler words. -/
theorem mwr_inThA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {p b : U64} {k : ObjKindA} (hp : Z.th p = some k) (hk : k ≠ .cnode 0)
    (lo : p.val ≤ b.val) (hi : b.val < p.val + k.size) (h : MWrA (st := st) Z m σ s b) :
    k = .tcb ∧ (b.val - p.val = 3464 ∨ b.val - p.val = 3480 ∨ b.val - p.val = 3488 ∨ b.val - p.val = 3592) := by
  have ni : ¬ IrqNodeA (L.ksb s) p := by
    rintro ⟨i, hi, e⟩
    rw [e, H.place.irq i hi] at hp
    exact hk (Option.some.inj hp).symm
  rcases h with ⟨c, hc, x, n, hx, hin⟩ | h | ⟨u, hu, e⟩
  · rcases (H.scp.out c hc x n hx b hin).1 p k hp with h | h <;> omega
  · have ks := SKsA.ks h
    rcases H.place.ks p k hp ni with h | h <;> omega
  · have hin := H.swr_tcb_in hu e
    have hu' := (H.thT u).2 hu
    by_cases c : u = p
    · subst c
      rw [hu'] at hp
      refine ⟨(Option.some.inj hp).symm, ?_⟩
      have hfit := (H.core.tcbs u hu).fits
      have hv : ∀ K : U64, K.val < 4096 → (wa u K).val = u.val + K.val := by
        intro K hK; rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      rcases e with e | e | e | e
      · change b = wa u 3464#u64 at e
        rw [e, hv _ (by simp)]; simp
      · change b = wa u 3480#u64 at e
        rw [e, hv _ (by simp)]; simp
      · change b = wa u 3488#u64 at e
        rw [e, hv _ (by simp)]; simp
      · change b = wa u 3592#u64 at e
        rw [e, hv _ (by simp)]; simp
    · have sz : ObjKindA.tcb.size = 4096 := rfl
      rcases H.place.apart u p _ _ hu' hp c with h | h <;> omega

/-- A TCB word other than the four scheduler words is off the scheduler write set. -/
theorem tcbK_offMWrA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {t K : U64} (ht : t ∈ Z.T) (hK : K.val < 4096)
    (h : K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) : ¬ MWrA (st := st) Z m σ s (wa t K) := by
  intro w
  have hv : (wa t K).val = t.val + K.val := field_val (H.core.tcbs t ht) hK
  have sz : ObjKindA.tcb.size = 4096 := rfl
  have := (mwr_inThA H ((H.thT t).2 ht) (by intro e; cases e) (by omega) (by omega) w).2
  omega

/-- A word of an `other` object is off the scheduler write set. -/
theorem other_offMWrA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {p b : U64} {len : Nat} (hp : Z.th p = some (.other len))
    (lo : p.val ≤ b.val) (hi : b.val < p.val + len) : ¬ MWrA (st := st) Z m σ s b := fun w => by
  have := (mwr_inThA H hp (by intro e; cases e) lo hi w).1
  cases this

/-- The notification relation's footprint is off the scheduler write set. -/
theorem nfoot_offMWrA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit} {N : Set U64}
    (H : SchedSRN st Z m κ s σ) (hN : ∀ n ∈ N, Z.th n = some (.other 64)) {b : U64} (hb : Notif.NFoot N Z.T b) :
    ¬ MWrA (st := st) Z m σ s b := by
  rcases hb with ⟨n, hn, hlo, hhi⟩ | ⟨t, ht, h⟩
  · exact other_offMWrA H (hN n hn) hlo (by omega)
  have hta := H.core.tcbs t ht
  rcases h with h | h | h | h | h | h <;> rw [h] <;>
    simp only [stA_eq, Notif.tBlockA_eq, Notif.badgeRegA_eq, Notif.prioA_eq', Notif.nextEp_eq, Notif.prevEp_eq] <;>
    exact tcbK_offMWrA H ht (by simp) (by simp)

/-! ## The record at a new hardware root -/

/-- **`JStage3A` at a new arch state and hardware root**: nothing else changes. -/
theorem JStage3A.of_hwA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {nA : U64} {s : S} {a a' : A}
    {σ : State Unit} {m : McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {hw : HwRootA} (har : AR a' hw) :
    JStage3A st AR { Z with hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a' σ m := by
  have w : WritesIn st s s (fun _ => False) := WritesIn.refl s _
  have hP : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      (∀ p, SchedPageA st Z OS s p → p ∈ Pt) → ∀ b, False → VsR (L.ksb s) Pt b := fun _ _ _ _ _ h => h.elim
  obtain ⟨Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks, fu, ual, vcu, R⟩ := J.j7
  exact JStage3A.of_vsWrite (hw := hw) (a' := a') J w hP (fun _ h => h.elim) (VsSpecA.refl' σ) (fun _ _ _ h => h)
    (JAtZAX.of_hwA J.j har) J.sys J.vsOk J.sq J.poolOff J.unmPt.hwA J.j5
    ⟨Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks, fu, ual, vcu, R⟩ J.symL J.j5.2.1

/-! ## The record across `schedule` -/

set_option maxHeartbeats 4000000 in
/-- **The record across `schedule`** (module docstring). -/
theorem JStage3A.acrossSchedA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {s s1 s' : S} {a a1 a' : A} {σ σ1 τ : State Unit} {m : McState}
    {view : State Unit → Fl4TimerView}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hcore : m.curCore < fl4A64Platform.numNodes)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {Qf : U64 → U64 → List U64} {Rf : U64 → List U64}
    (J1 : JStage3A st AR { Z with Q := Qf, R := Rf } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
      fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s1 a1 σ1 m)
    (R1 : FireRecA σ1)
    (hC : σ1.schedulerAction = .resumeCurThread → ∀ d p, σ1.curThread ∉ σ1.readyQueues d p)
    (run : sched.schedule st ar s a = ok (s', a'))
    (tail : ((), τ) ∈ (SchedTail kLimitA view σ1).1)
    {Q : U64 → U64 → List U64} {Rl : U64 → List U64} {Tcur Ccur : Fl4SpecA64.CoreId → ObjRef}
    (H3 : YieldQueueRelA (st := st) { Z with Q := Q, R := Rl, curOf := Tcur, curScOf := Ccur } m κ s' τ)
    (F : MFrA (st := st) { Z with Q := Qf, R := Rf } m s1 s' σ1 τ) (SF : SchedFrameA σ1 τ)
    (hcurOf : ∀ k, k ≠ m.curCore → Tcur k = Z.curOf k)
    {hw : HwRootA} (har : AR a' hw) :
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := Tcur, curScOf := Ccur, hw := hw } H OS U Ac Pp Tb Lv ia ie
      N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s' a' τ m := by
  -- A64 P1's walk of the whole `schedule`, from the entry record
  have hc0 : 0#u64 ∈ Z.Cs := by
    obtain ⟨c, hc, e⟩ := J.coresAll 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) hcore)
    have : c = 0#u64 := UScalar.eq_of_val_eq (by rw [e]; rfl)
    exact this ▸ hc
  have W : SW st H Z.Cs OS Z.V ia ie Ac s s' := by
    obtain ⟨Pt, Ub, Pp', Tb', Hr, Te, Kt, Lv', Re, bits, KLv, W⟩ := J7A.unp J.j7
    have I := J.delIn hA hPl W
    have h := sched.schedule.sw (st := st) (ar := ar) hA a I J.sys.sysl J.symL J.blkA hc0 J.ko
      (J.tcbs ▸ J.runVcpu)
    rw [run, WP.spec_ok] at h
    simpa only [WP.uncurry'_pair] using h
  have SB : SBindA σ1 τ := schedTail_bindA _ _ tail
  obtain ⟨fia, own⟩ := schedTail_ctQ _ _ R1 hC tail
  have hc : HcA τ := by
    have h := fl4ScAndTimer_hc view
    obtain ⟨⟨⟨⟩, σ2⟩, -, t⟩ := mem_bindA.1 tail
    obtain ⟨⟨⟨⟩, σ3⟩, -, t⟩ := mem_bindA.1 t
    obtain ⟨⟨⟨⟩, σ4⟩, -, t⟩ := mem_bindA.1 t
    exact h σ4 trivial _ t
  have SK : SKeepA σ1 τ := F.keep
  have HS : SpecSchedA σ1 τ := SF.1
  have SSz : SSzA σ1 τ := SF.2.1
  have hum := SF.2.2
  -- the TCBs are kept
  have tK : ∀ p x, σ1.kheap p = some (.tcb x) → τ.kheap p = some (.tcb x) := fun p x h => by
    obtain ⟨y, hy, o, e⟩ := SK.tcb p x h
    obtain ⟨x0, h0, es⟩ := SB.tcb p y hy
    rw [h] at h0
    obtain rfl := KernelObject.tcb.inj (Option.some.inj h0)
    have : y = x := by
      subst e
      cases x
      simp only at es ⊢
      rw [es]
    rw [hy, this]
  have tB : ∀ p x, τ.kheap p = some (.tcb x) → σ1.kheap p = some (.tcb x) := fun p x h => by
    obtain ⟨y, hy⟩ := HS.tcbBack h
    rw [tK p y hy] at h
    rw [hy, KernelObject.tcb.inj (Option.some.inj h)]
  have scF : ∀ p x k, σ1.kheap p = some (.schedContext x k) →
      ∃ y, τ.kheap p = some (.schedContext y k) ∧ y.scReplies = x.scReplies ∧ y.scTcb = x.scTcb := by
    intro p x k h
    have : ∃ y j, τ.kheap p = some (.schedContext y j) := by
      rcases HS.kh p with e | ⟨u, u', e1, -⟩ | ⟨o, o', e1, e2, f⟩
      · exact ⟨x, k, e.trans h⟩
      · rw [h] at e1; cases e1
      · rw [h] at e1; cases e1
        rcases f with ⟨_, _, y', n', -, rfl⟩ | ⟨_, _, e, -⟩ | ⟨_, _, e, -⟩ | ⟨_, _, e, -⟩
        · exact ⟨y', n', e2⟩
        all_goals cases e
    obtain ⟨y, j, hy⟩ := this
    obtain ⟨y0, h0, r, t⟩ := SB.sc p y j hy
    rw [h] at h0
    have h1 := Option.some.inj h0
    injection h1 with e1 e2
    subst e1 e2
    exact ⟨y, hy, r, t⟩
  -- the write set
  have w : WritesIn st s1 s' (SchedStepWA (st := st) { Z with Q := Qf, R := Rf } m σ1 s1) :=
    F.wr.mono fun _ h => schedStepW_mwr h
  have wN : WritesIn st s1 s' (SchedStepNWA (st := st) N E Rp { Z with Q := Qf, R := Rf } m σ1 s1) :=
    w.mono fun _ h => Or.inl h
  have N1 := J1.sr.toSchedSRN
  have F' : MFrA (st := st) { Z with Q := Qf, R := Rf } m s1 s' σ1 τ := F
  have tw : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) → L.mem s' (wa t K) = L.mem s1 (wa t K) :=
    fun t ht K h1 h2 h3 => F.wr.mem_eq (field_aligned (N1.core.tcbs t ht) h1 h2) (tcbK_offMWrA N1 ht h1 h3)
  have kb : L.ksb s' = L.ksb s1 := F.wr.1
  have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q Rl := by
    obtain ⟨Q0, R0, h⟩ := W.1.blk.1
    exact SchedQueuesInv.reQA h (by rw [J.tcbs]; exact H3.sched.core)
  have poolOff : PoolOff st H Z.Cs OS s' := fun i => by
    have h0 := J1.poolOff i
    rw [vspace.asid_table.eq] at h0 ⊢
    have v := AtOff.v i
    have hks : (L.ksb s1).val + 788736 ≤ 2 ^ 64 := J1.sys.ent.ksw
    have ev : (wa (L.ksb s1) (AtOff i)).val = (L.ksb s1).val + (AtOff i).val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have e : L.mem s' (wa (L.ksb s') (AtOff i)) = L.mem s1 (wa (L.ksb s1) (AtOff i)) := by
      rw [kb]
      refine wN.mem_eq ?_ (J1.asid_offStepNA (by omega) (by omega))
      have h32 := J1.j.1.ksbAl
      show (wa (L.ksb s1) (AtOff i)).val % 8 = 0
      omega
    rw [e]
    refine (WP.spec_ok _).2 fun hne asid => ?_
    have q := (WP.spec_ok _).1 h0 hne asid
    exact ⟨q.al, q.om, q.sg, q.os, RegionOffNodes.ksb kb q.ks⟩
  have hP := J1.iplaced
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') τ := by
    have f := epFrameOfMcsA N1 J1.ipcPlace F' hum
    exact J1.ep.frame hP.e f.1 f.2
  have kv : Notif.KView σ1 τ := by
    refine ⟨fun p x hx => SK.obj p _ hx (by intro _ _ e; cases e) (by intro _ e; cases e), fun p x hx => ?_⟩
    exact ⟨x, tK p x hx, rfl, rfl, rfl⟩
  have ntfn : NtfnStateRel N Z.T (L.mem s') τ :=
    J1.ntfn.frame hP.n (fun b hb hf => F.wr.mem_eq hb (nfoot_offMWrA N1 J1.ipcPlace.notification hf)) kv
  have reply : ReplyStackRelA (L.mem s') Rp Z.C τ (scNameA m) stack := by
    refine J1.reply.frame (fun r hr => ?_) (fun c _ x k hk => ?_) (fun r hr x hx => ?_)
    · obtain ⟨r32, -, rfit⟩ := hP.e.rep r hr
      have one : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa r o) = L.mem s1 (wa r o) := by
        intro o o1 o2
        have v : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        refine F.wr.mem_eq ?_ (other_offMWrA N1 (J1.ipcPlace.reply r hr) (by omega) (by omega))
        show (wa r o).val % 8 = 0
        omega
      have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
      have p8 : (layout.reply.PREV).val = 8 := by unfold layout.reply.PREV; rfl
      exact ⟨one _ (by omega) (by omega), one _ (by omega) (by omega)⟩
    · obtain ⟨y, hy, r, -⟩ := scF _ _ _ hk
      exact ⟨y, k, hy, r⟩
    · obtain ⟨x0, h0⟩ := J1.ep.reply r hr
      have h1 := SK.obj _ _ h0.1 (by intro _ _ e; cases e) (by intro _ e; cases e)
      rw [h1] at hx
      obtain rfl := KernelObject.reply.inj (Option.some.inj hx)
      exact ⟨x0, h0.1, rfl⟩
  have bufCover : BufCover st Z.T Bf s' τ :=
    J1.bufCover_wA F.wr (fun t ht K hK => tcbK_offMWrA N1 ht (by omega) (by omega))
      (fun p x h => ⟨x, tK p x h, rfl, rfl⟩)
  have bq : BlkQueuedA Z.T E N (L.mem s') τ :=
    J1.blkQ.keepA (fun u hu => by
        rw [Notif.tBlockA_eq]; exact tw u hu 3336#u64 (by simp) (by simp) (by simp))
      (fun u hu x hx => Or.inr ⟨x, tB _ x hx, rfl⟩)
      (fun p y h => SK.obj p _ h (by intro _ _ e; cases e) (by intro _ e; cases e))
      (fun p y h => SK.obj p _ h (by intro _ _ e; cases e) (by intro _ e; cases e))
  have rv : RunVcpuInv st Z.T s' := J1.runVcpu.rvSt fun y hy => by
    refine ⟨?_, ?_⟩
    · rw [stA_eq]; exact tw y hy 3328#u64 (by simp) (by simp) (by simp)
    · exact tw y hy 3672#u64 (by simp) (by simp) (by simp)
  have scCov : ScCovA Z.C m τ := fun p x k h => by
    obtain ⟨y, hy⟩ := SSz p x k h
    exact J1.scCov p y k hy
  have f3 : ∀ c < fl4A64Platform.numNodes, ∃ x, τ.kheap (m.idleThreadOf c) = some (.tcb x) ∧
      x.tcbState = .idleThreadState := fun c hc => by
    obtain ⟨x, hx, hs⟩ := J1.sidle.f3 c hc
    exact ⟨x, tK _ x hx, hs⟩
  have idle : τ.idleThread = σ1.idleThread := SB.idle
  have sidle : SIdleA τ m fl4A64Platform.numNodes := by
    refine ⟨f3, fun y k hy => ?_, fun p y k hy he => ?_, J1.sidle.f6.of_eq HS.specCapAt⟩
    · obtain ⟨y0, h0, r, -⟩ := SB.sc _ y k hy
      rw [r]; exact J1.sidle.f4 y0 k h0
    · obtain ⟨y0, h0, -, t⟩ := SB.sc _ y k hy
      exact J1.sidle.f5 p y0 k h0 (by rw [← t, he, idle])
  have run3 := H3.sched.run
  have idleQ : ∀ d p, ∀ c < fl4A64Platform.numNodes, m.idleThreadOf c ∉ τ.readyQueues d p := by
    intro d p c hc hm
    obtain ⟨x, hx, hr⟩ := run3.1 d p _ hm
    obtain ⟨y, hy, hs⟩ := f3 c hc
    rw [hy] at hx
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
    rw [hs] at hr
    cases hr
  have curT : τ.curThread = specPtr (L.curW s') := H3.sched.sch.curThread
  obtain ⟨xc, hxc, -⟩ := H3.sched.sch.tcb (L.curW s') H3.sched.curT
  have ctQ : ∀ d p, τ.curThread ∉ τ.readyQueues d p := by
    intro d p hm
    by_cases hd : d = 0
    swap
    · rw [H3.sched.rest.rqDom d p hd] at hm; cases hm
    subst hd
    have hpv : (⟨BitVec.ofNat 64 p.toNat⟩ : U64).val = p.toNat := by
      show (BitVec.ofNat 64 p.toNat).toNat = p.toNat
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := p.isLt; omega)
    have hp256 : (⟨BitVec.ofNat 64 p.toNat⟩ : U64).val < 256 := by rw [hpv]; exact p.isLt
    have e := H3.sched.rest.rq ⟨BitVec.ofNat 64 p.toNat⟩ hp256
    rw [hpv, BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
    have hm0 := hm
    rw [e, curT, List.mem_map] at hm
    obtain ⟨u, hu, eu⟩ := hm
    have := specPtr_inj eu
    subst this
    have pw := (H3.sched.core.inQ _ H3.sched.sch.cpuCs _ hp256 _ hu).2
    obtain ⟨x, hx, dom, -, pr⟩ := H3.sched.rest.prio (L.curW s') H3.sched.curT
    have ep : x.tcbPriority = p := by
      apply BitVec.eq_of_toNat_eq
      rw [← pr, pw, hpv]
    rcases own with o | o
    · obtain ⟨y, hy, hr⟩ := run3.1 0 p _ hm0
      obtain ⟨z, hz, hs⟩ := J1.sinv.idleTcb
      rw [o, idle, tK _ z hz] at hy
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
      rw [hs] at hr
      cases hr
    · have := o x (by rw [curT]; exact hx)
      rw [dom, ep] at this
      exact this hm0
  have sinv : SInvXA τ m fl4A64Platform.numNodes := by
    refine
      { mc := J1.sinv.mc
        view := ?_
        curTcb := ⟨xc, by rw [curT]; exact hxc⟩
        idleTcb := ?_
        onlyIdle := fun t x h => J1.sinv.onlyIdle t x (tB t x h)
        idleSc := ?_
        curSc := ?_
        ctQ := ctQ
        idleQ := idleQ
        rq := run3.1
        rls := fun t ht => let ⟨x, h, _⟩ := run3.2 t ht; ⟨x, h⟩
        rpos := ?_
        irqN := ?_ }
    · show τ.idleThread = m.idleThreadOf m.curCore
      rw [idle]; exact J1.sinv.view
    · obtain ⟨x, hx, hs⟩ := J1.sinv.idleTcb
      exact ⟨x, by rw [idle]; exact tK _ x hx, hs⟩
    · obtain ⟨x, y, k, hx, e, hy, t⟩ := J1.sinv.idleSc
      obtain ⟨y', hy', -, t'⟩ := scF _ _ _ hy
      exact ⟨x, y', k, by rw [idle]; exact tK _ x hx, e, hy', by rw [t', t, idle]⟩
    · have e := hc xc (by rw [curT]; exact hxc)
      obtain ⟨x, hx, sc⟩ := H3.sched.sch.tcb (L.curW s') H3.sched.curT
      rw [hxc] at hx
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
      rw [sc] at e
      by_cases z : L.mem s' (scA (L.curW s')) = 0#u64
      · rw [optScA, if_pos z] at e; cases e
      rw [optScA, if_neg z] at e
      obtain ⟨y, k, hy, -⟩ := H3.sched.scr.sc _ (H3.sched.rest.scMem _ H3.sched.curT z)
      exact ⟨y, k, by rw [← Option.some.inj e]; exact hy⟩
    · intro p y k h act
      obtain ⟨c, hcC, rfl⟩ := scCov p y k h
      obtain ⟨y', k', hy, R⟩ := H3.sched.scr.sc c hcC
      rw [h] at hy
      have h1 := Option.some.inj hy
      injection h1 with e1 e2
      subst e1 e2
      have pos : 0 < y.scRefillMax := of_decide_eq_true act
      have R1 := R.act (by rw [R.max]; omega)
      rw [R1.refills]
      intro e
      exact refills_neL R1.wf (List.map_eq_nil_iff.1 e)
    · have cn : ∀ p k t, σ1.kheap p = some (.cnode k t) ↔ τ.kheap p = some (.cnode k t) := by
        intro p k t
        refine ⟨fun h => SK.obj p _ h (by intro _ _ e; cases e) (by intro _ e; cases e), fun h => ?_⟩
        rcases HS.kh p with e | ⟨_, _, -, e2, -⟩ | ⟨_, _, -, e2, f⟩
        · rw [← e]; exact h
        · rw [h] at e2; cases e2
        · rw [h] at e2; cases e2
          rcases f with ⟨_, _, _, _, -, e⟩ | ⟨_, _, -, e⟩ | ⟨_, _, -, e⟩ | ⟨_, _, -, e⟩ <;> cases e
      have cap : ∀ p o b c, τ.kheap p = some o → capOf o b = some c →
          ∃ o0, σ1.kheap p = some o0 ∧ capOf o0 b = some c := by
        intro p o b c ho hc
        cases o with
        | cnode k t => exact ⟨_, (cn p k t).2 ho, hc⟩
        | tcb x => exact ⟨_, tB p x ho, hc⟩
        | _ => cases hc
      have ct : ∀ n p, capTableAt n p τ ↔ capTableAt n p σ1 := fun n p => by
        unfold Fl4SpecA64.capTableAt
        exact exists_congr fun cs => and_congr (cn p n cs).symm Iff.rfl
      refine
        { node := ?_
          slot := fun irq hi o b c ho hc => ?_
          ref := fun p o b c ho hc => ?_ }
      · have h := J1.sinv.irqN.node
        unfold Fl4SpecA64.IrqNodeFl4 Fl4SpecA64.validIrqNodeFl4 Fl4SpecA64.irqNodeDomFl4 at h ⊢
        simp only [HS.irqN, ct]
        exact h
      · rw [HS.irqN] at ho
        obtain ⟨o0, h0, c0⟩ := cap _ _ _ _ ho hc
        exact J1.sinv.irqN.slot irq hi o0 b c h0 c0
      · rw [HS.irqN]
        obtain ⟨o0, h0, c0⟩ := cap _ _ _ _ ho hc
        exact J1.sinv.irqN.ref p o0 b c h0 c0
  have j := J1.j57_stepNWA wN τ
  have J2 := JStage3A.of_schedWr (J5 := J5A st) (Rj := J7R2A st ar hPl.ipa) J1 (Q := Q) (Rl := Rl) (curOf := Tcur)
    (curScOf := Ccur) (s' := s') (a' := a1) (σ' := τ) w HS SSz hum J1.j.1.ar hcurOf
    (fun t ht y hy => J1.bufAl t ht y (tB _ y hy))
    ⟨J1.ent_stepNWA wN W.1.blk, W.1.sys⟩ sq poolOff H3.sched scCov ep ntfn reply bufCover
    (J1.idleNoFault.of_skeep SK) H3.mcp H3.links sinv sidle rv bq W.1.sym (SchedValidB.toA fia.1 fia.2) j.1 j.2
  exact JStage3A.of_hwA J2 har

set_option maxHeartbeats 1000000 in
/-- **The record through the whole local scheduler**: from the entry record and `SwA`, `schedule` returns, the spec
`fl4Schedule` has the outcome `τ` (a post-fire state `σ1`, then the tail), and the record holds at `τ`. The inputs of
the selection and the tail are `ScheduleInputsA` given its `fire` field (proved here). -/
theorem JStage3A.scheduleRecA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {s : S} {a : A} {σ : State Unit} {m : McState}
    {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hSw : SwA σ)
    (hSig : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (s : S) (a : A) (σ : State Unit) (t badge : U64),
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m →
      SwA σ → t ∈ Z.T → L.mem s (boundA t) ≠ 0#u64 →
      notification.send_signal st ar s a (L.mem s (boundA t)) badge ⦃ r =>
        ∃ σ' b Q' Rl', sendSignal (Z := Unit) (specPtr (L.mem s (boundA t))) b σ = ({((), σ')}, False) ∧
          JStage3A st AR { Z with Q := Q', R := Rl' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
            fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ' m ⦄)
    (hSched : timer.fire st ar s a ⦃ r => ∃ σ1 Q R,
        fl4TimerFires σ σ1 ∧ YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ r.1 σ1 ∧ IdleThreadsA m σ1 ⦄ →
      ScheduleInputsA (st := st) Z m κ s a σ ar tm view AR)
    (arR : sched.schedule st ar s a ⦃ r => ∃ hw, AR r.2 hw ⦄) :
    sched.schedule st ar s a ⦃ r => ∃ (f : S × A) (σ1 τ : State Unit) (Qf : U64 → U64 → List U64)
      (Rf : U64 → List U64) (Q : U64 → U64 → List U64) (Rl : U64 → List U64)
      (Tcur Ccur : Fl4SpecA64.CoreId → ObjRef) (hw : HwRootA),
      timer.fire st ar s a = ok f ∧
      JStage3A st AR { Z with Q := Qf, R := Rf } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) f.1 f.2 σ1 m ∧
      FireRecA σ1 ∧ fl4TimerFires σ σ1 ∧ ((), τ) ∈ (SchedTail kLimitA view σ1).1 ∧
      ((), τ) ∈ (fl4Schedule kLimitA view σ).1 ∧
      YieldQueueRelA (st := st) { Z with Q := Q, R := Rl, curOf := Tcur, curScOf := Ccur } m κ r.1 τ ∧
      JStage3A st AR { Z with Q := Q, R := Rl, curOf := Tcur, curScOf := Ccur, hw := hw } H OS U Ac Pp Tb Lv ia ie
        N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 τ m ⦄ := by
  have hcore : m.curCore < fl4A64Platform.numNodes := by
    rw [J.sr.sch.core]; exact hCs _ J.sr.sch.cpuCs
  have F0 : timer.fire st ar s a ⦃ r => ∃ σ1 Q R,
      fl4TimerFires σ σ1 ∧ YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ r.1 σ1 ∧ IdleThreadsA m σ1 ∧
      (timer.fire st ar s a = ok r ∧
        JStage3A st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
          fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ1 m ∧ FireRecA σ1) ⦄ := by
    refine WP.spec_mono (reachedResultA (JStage3A.fire_recA hA hPl J hcore hSw hSig)) ?_
    rintro r ⟨er, σ1, Q, Rl, hf, J1, R1⟩
    refine ⟨σ1, Q, Rl, hf, J1.yieldQueueA, fun c hc x hx => ?_, er, J1, R1⟩
    obtain ⟨y, hy, hs⟩ := J1.sidle.f3 c hc
    rw [hy] at hx
    have := KernelObject.tcb.inj (Option.some.inj hx)
    subst this
    rw [hs]; rfl
  have inputs := hSched (WP.spec_mono F0 fun _ ⟨σ1, Q, R, h1, h2, h3, _⟩ => ⟨σ1, Q, R, h1, h2, h3⟩)
  have T := schedule_exitA arch view inputs
    (FF := fun _ s1 _ σ1 => ∃ (a1 : A) (Q : U64 → U64 → List U64) (R : U64 → List U64),
      timer.fire st ar s a = ok (s1, a1) ∧
      JStage3A st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s1 a1 σ1 m ∧ FireRecA σ1)
    (WP.spec_mono F0 fun r ⟨σ1, Q, R, h1, h2, h3, ef, J1, R1⟩ => ⟨σ1, Q, R, h1, h2, h3, r.2, Q, R, ef, J1, R1⟩)
  refine WP.spec_mono (WP.spec_and (reachedResultA T) arR) ?_
  rintro r ⟨⟨run, s1, σ1, τ, Q, Rl, Tcur, Ccur, ⟨a1, Qf, Rf, ef, J1, R1⟩, hf, tail, H3, F, SF, hcur⟩, hw, har⟩
  have J2 := JStage3A.acrossSchedA hA hPl hcore J J1 R1 (fun _ => J1.sinv.ctQ) run tail H3
    ⟨F.wr, F.keep, F.sz⟩ SF hcur har
  exact ⟨(s1, a1), σ1, τ, Qf, Rf, Q, Rl, Tcur, Ccur, hw, ef, J1, R1, hf, tail,
    fl4Schedule_of_tail kLimitA view hf tail, H3, J2⟩

end

end

end Fl4ProofsA64.P3.Sched
