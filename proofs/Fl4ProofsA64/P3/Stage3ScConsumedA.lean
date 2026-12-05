/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **SchedContext Consumed at the record**.

`decode_invocation` on a SchedContext cap with the Consumed label at a syscall entry (`JSyscallA.scConsumedA`): the
caller's Restart (`of_restartCurA`, the base record), `update_consumed` (the SC's `CONSUMED` word; spec
`schedContextUpdateConsumed`, a `RefK` step: `scConsumed_refKA`), then the one-word reply of the consumed time and the
caller's Running (`replyOneMidA`, the relations at the state after `update_consumed`).

The reply part is `JSyscallA.consumedReplyA`, shared with YieldTo's reply arm.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`, `hmax`, `htu`; [S] `h1`
(`numNodes = 1`, the remote stall). New module.
-/
import Fl4ProofsA64.P3.Stage3Lift3QA
import Fl4ProofsA64.P3.Stage3ReplyMidA
import Fl4ProofsA64.P3.Stage3ScNtfnA
import Fl4ProofsA64.P3.ScConsumeOpA
import Fl4ProofsA64.P3.ScFrameA
import Fl4ProofsA64.P3.ScYieldQueueA
import Fl4ProofsA64.P3.ScYieldFrameA
import Fl4ProofsA64.P3.Stage3EntryProjA
import Fl4ProofsA64.P3.DelSinvLoopA
import Fl4ProofsA64.P3.Stage3TcbTlsSelfA
import Fl4ProofsA64.P3.Stage3TcbBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The SC consumed-time update is a `RefK` step. -/
theorem scConsumed_refKA {σ : State Unit} {p : ObjRef} {x : SchedContext} {k : Nat} (v : Word)
    (hs : σ.kheap p = some (.schedContext x k)) :
    RefK σ (updKSc σ p (.schedContext { x with scConsumed := v } k)) := by
  refine ⟨rfl, fun r => ?_, fun hr => RdyA.updSc hr hs rfl (fun h => h)⟩
  simp only [updKSc_kheap, Function.update_apply]
  by_cases h1 : r = p
  · subst h1
    rw [if_pos rfl, hs]
    exact .sc _ _ _ ⟨rfl, rfl, rfl, id⟩
  · rw [if_neg h1]
    exact .same _

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- The remote stall on an SC cap's bound thread is a no-op on one node. -/
theorem JSyscallA.scStallA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot sc sz : U64} (hslot : slot ∈ OS) (hcap : capA st s slot = .SchedContext sc sz) :
    (if L.mem s (scTcbA sc) != 0#u64 then smp.remote_tcb_stall st ar s a (L.mem s (scTcbA sc)) else ok (s, a)) =
      ok (s, a) := by
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hH : H sc = some (.sc sz.val) := (T0.capTy slot hslot).2.2.2.1 sc sz hcap
  have hcH : sc ∈ H.scs := ⟨_, hH⟩
  by_cases h0 : L.mem s (scTcbA sc) = 0#u64
  · rw [h0]; rfl
  · have ht : L.mem s (scTcbA sc) ∈ Z.T := by rw [← J.tcbs]; exact T0.blkA.2.2.1.2.2.yt.1 sc hcH h0
    rw [if_pos (bne_iff_ne.2 h0)]
    exact T0.stall_singleA hCs h1 ht

/-- The caller's `Restart` at a syscall entry. -/
theorem JSyscallA.restartCurEqA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨-, -, hst, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  exact hst

/-- A TCB word other than the SC link and the ready-queue words is outside the scheduler write set. -/
theorem tcbWordNotMWrA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {t K : U64} (ht : t ∈ Z.T) (hK : K.val < 4096) (h1 : K.val ≠ 3464)
    (h2 : K.val ≠ 3480) (h3 : K.val ≠ 3488) (h4 : K.val ≠ 3592) : ¬ MWrA (st := st) Z m σ s (wa t K) := by
  obtain ⟨hks, hsc⟩ := yieldTcbOffA H ht hK
  refine not_mwrA hsc (fun u hu => ?_) hks
  have field (k : U64) (hk : k.val < 4096) (hne : K.val ≠ k.val) : wa t K ≠ wa u k :=
    field_ne (H.core.tcbs t ht) (H.core.tcbs u hu) hK hk (fun _ => hne)
  exact ⟨field 3464#u64 (by simp) (by simpa using h1), field 3480#u64 (by simp) (by simpa using h2),
    field 3488#u64 (by simp) (by simpa using h3), field 3592#u64 (by simp) (by simpa using h4)⟩

set_option maxHeartbeats 4000000 in
/-- **The consumed-time reply after a ready-queue change**: from the caller's `Restart` (`s1`, `σ1`), a step to
`(sq, σq)` that changes only the ready queues (spec) and scheduler words (concrete), then `update_consumed`, the
one-word reply and `Running`. Consumed takes the empty step; YieldTo's requeue arm the dequeue/enqueue of the target. -/
theorem JSyscallA.consumedMidA (hA : P0.ArchTotal ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {slot sc sz : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (call : Bool)
    {xc : Tcb} (hkc : σ.kheap σ.curThread = some (.tcb xc))
    {sq : S} {σq : State Unit} {Q' : U64 → U64 → List U64}
    (hQ : YieldQueueRelA (st := st) { Z with Q := Q' } m κ sq σq)
    (wq : WritesIn st (L.wr s (stA (L.curW s)) sched.TS_RESTART) sq
      (MWrA (st := st) Z m (stUpdA σ σ.curThread xc .restart) (L.wr s (stA (L.curW s)) sched.TS_RESTART)))
    (eqσ : σq = { stUpdA σ σ.curThread xc .restart with readyQueues := σq.readyQueues })
    (hscq : ∀ u ∈ Z.T, L.mem sq (scA u) = L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (scA u))
    (hiqq : L.mem sq (inqA (L.curW s)) = L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (inqA (L.curW s)))
    (LIq : LoopInvA σq m n) (svq : SchedValidA σq)
    (blkq : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac sq)
    (fin : ∀ c su, schedcontext.update_consumed st ar sq a sc = ok (c, su) →
      ∀ s', vspace.reply1 st su (L.curW s) call c = ok s' → ∀ σX : State Unit,
        SysL st H Z.Cs OS ia ie s' ∧ SymL st H Z.Cs s' ∧ Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' ∧
          J7A st (J7R2A st ar nA) Z H OS s' σX m) :
    ∃ c su σ2 σ3 s3, schedcontext.update_consumed st ar sq a sc = ok (c, su) ∧
      Fl4SpecA64.returnConsumed (Z := Unit) (scNameA m sc) σq = ({(wordsFromTime c.bv, σ2)}, False) ∧
      ((), σ3) ∈ ((do
        Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, wordsFromTime c.bv))
        Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1 ∧
      vspace.reply1 st su (L.curW s) call c = ok s3 ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s3 a σ3 m ∧ Sched.BodyEndA σ σ3 m := by
  -- the entry: restart, the SC, the stall
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc', hkc', hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have exc : xc' = xc := by rw [hkc] at hkc'; cases hkc'; rfl
  subst xc'
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hH : H sc = some (.sc sz.val) := (T0.capTy slot hslot).2.2.2.1 sc sz hcap
  have hcH : sc ∈ H.scs := ⟨_, hH⟩
  have hc : sc ∈ Z.C := by rw [← J.scs]; exact hcH
  have hci : specPtr sc ≠ m.idleScOf m.curCore := T0.ciSc slot hslot sc sz hcap
  have hname : scNameA m sc = specPtr sc := by unfold scNameA; rw [if_neg hci]
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have kq : σq.kheap = σ1.kheap := congrArg (fun z => z.kheap) eqσ
  have ctq : σq.curThread = σ1.curThread := congrArg (fun z => z.curThread) eqσ
  have rlq : σq.releaseQueue = σ1.releaseQueue := congrArg (fun z => z.releaseQueue) eqσ
  -- the current thread's words across the restart
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  set t := L.curW s with htdef
  have htZ : t ∈ Z.T := J.sr.curT
  have hta : TcbAddr t := J.sr.core.tcbs _ htZ
  have sA : Aligned (stA t) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  have far : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 → L.mem s1 (wa t K) = L.mem s (wa t K) :=
    fun K h1 h2 h3 => mem_wr_ne' sA (field_aligned hta h1 h2)
      (by rw [stA_eq]; exact field_ne (K2 := K) hta hta (by simp) h1 (fun _ => by simpa using Ne.symm h3))
  have hcurq : L.curW sq = t := specPtr_inj (hQ.sched.sch.curThread.symm.trans (ctq.trans ct))
  have hP := J1.iplaced
  -- the relations after the ready-queue step
  have qk : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3464 → K.val ≠ 3480 → K.val ≠ 3488 →
      K.val ≠ 3592 → L.mem sq (wa u K) = L.mem s1 (wa u K) := fun u hu K k1 k2 n1 n2 n3 n4 =>
    wq.mem_eq (field_aligned (J1.sr.core.tcbs u hu) k1 k2) (tcbWordNotMWrA J1.sr.toSchedSRN hu k1 n1 n2 n3 n4)
  have srq : SchedSRA st { Z with Q := Q' } m κ sq σq := hQ.sched
  have epq : EpStateRel Z.T E Rp Bf (L.mem sq) σq :=
    J1.ep.frame hP.e (fun b hb hf => wq.mem_eq hb fun h => endpFootOffWrite J1.sr.toSchedSRN J1.ipcPlace hf h)
      ⟨fun _ _ h => by rw [kq]; exact h, fun _ x h => ⟨x, by rw [kq]; exact h, rfl⟩,
        fun _ y h => ⟨y, by rw [kq]; exact h, rfl, rfl, rfl, rfl, rfl⟩,
        congrArg (fun z => z.machineState.underlyingMemory) eqσ⟩
  have ntq : NtfnStateRel N Z.T (L.mem sq) σq :=
    J1.ntfn.frame hP.n (fun b hb hf => wq.mem_eq hb fun h =>
        notifFootOffMWrA J1.sr.toSchedSRN J1.ipcPlace.notification hf h)
      ⟨fun _ _ h => by rw [kq]; exact h, fun _ y h => ⟨y, by rw [kq]; exact h, rfl, rfl, rfl⟩⟩
  have rpq : ReplyStackRelA (L.mem sq) Rp Z.C σq (scNameA m) stack := by
    refine J1.reply.frame (fun r hr => ?_) (fun _ _ y k h => ⟨y, k, by rw [kq]; exact h, rfl⟩)
      (fun r _ x' h => ⟨x', by rw [kq] at h; exact h, rfl⟩)
    have hr3 := hP.e.rep r hr
    have one : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem sq (wa r O) = L.mem s1 (wa r O) := by
      intro O hO
      have hv : (wa r O).val = r.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine wq.mem_eq (by unfold Aligned; rw [hv]; omega) fun h => ?_
      exact otherWordOffMWrA J1.sr.toSchedSRN (J1.ipcPlace.reply r hr) (by omega) (by omega) h
    exact ⟨one _ (Or.inr (by simp [layout.reply.NEXT])), one _ (Or.inl (by simp [layout.reply.PREV]))⟩
  have rvq : RunVcpuInv st Z.T sq := fun u hu h0 => by
    have e1 : L.mem sq (runVcpuA u) = L.mem s1 (runVcpuA u) := by
      unfold runVcpuA
      exact qk u hu 3672#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have e2 : L.mem sq (Fl4ProofsA64.P1.stA u) = L.mem s1 (Fl4ProofsA64.P1.stA u) := by
      rw [Fl4ProofsA64.P1.stA_eq]
      exact qk u hu 3328#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [e2]; exact J1.runVcpu u hu (e1 ▸ h0)
  have bqq : BlkQueuedA Z.T E N (L.mem sq) σq :=
    J1.blkQ.keepA (fun u hu => by
        rw [Notif.tBlockA_eq]
        exact qk u hu 3336#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
      (fun u _ y h => Or.inr ⟨y, by rw [kq] at h; exact h, rfl⟩)
      (fun q y h => by rw [kq]; exact h) (fun q y h => by rw [kq]; exact h)
  -- update_consumed at the base record
  obtain ⟨⟨c, su⟩, hu, x, n0, v, hk, hsp2, esu, wsu, srU⟩ :=
    exists_of_specA (update_consumed_refinesA srq a hc hmax (htu a))
  simp only at hsp2 esu wsu srU
  set σu := updKSc σq (scNameA m sc) (.schedContext { x with scConsumed := v.bv } n0) with hσu
  have notSc : ∀ b, ScObjA sc n0 b → ScFootA Z.C m σq b := fun b hb => ⟨sc, hc, x, n0, hk, hb⟩
  have thOff : ∀ b, ScObjA sc n0 b → ∀ q k, Z.th q = some k → b.val < q.val ∨ q.val + k.size ≤ b.val :=
    fun b hb q k hq => srq.scp.th_out (notSc b hb) hq
  have tcbW : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem su (wa u K) = L.mem sq (wa u K) := by
    intro u hu K k1 k2
    have hua : TcbAddr u := J1.sr.core.tcbs u hu
    refine wsu.mem_eq (field_aligned hua k1 k2) fun hb => ?_
    have h := thOff _ hb u .tcb ((J1.sr.thT u).2 hu)
    rw [Notif.tfield_val hua k1] at h
    have sz : ObjKindA.size .tcb = 4096 := rfl
    omega
  have hcurU : L.curW su = t := by
    have e1 := srU.sch.curThread
    have e0 : σu.curThread = specPtr t := (srq.sch.curThread).trans (congrArg specPtr hcurq)
    exact specPtr_inj (e1.symm.trans e0)
  have tw1 : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3464 → K.val ≠ 3480 → K.val ≠ 3488 →
      K.val ≠ 3592 → L.mem su (wa u K) = L.mem s1 (wa u K) := fun u hu K k1 k2 n1 n2 n3 n4 =>
    (tcbW u hu K k1 k2).trans (qk u hu K k1 k2 n1 n2 n3 n4)
  -- the spec step and the mid relations
  have Fb : SchedFrameA σ1 σu := PreO.trans
    (SchedFrameA.of_eq (σ := σ1) (σ' := σq) kq (congrArg (fun z => z.interruptStates) eqσ)
      (congrArg (fun z => z.interruptIrqNode) eqσ) (congrArg (fun z => z.archState.armAsidTable) eqσ)
      (congrArg (fun z => z.cdt) eqσ) (congrArg (fun z => z.isOriginalCap) eqσ)
      (congrArg (fun z => z.machineState.underlyingMemory) eqσ)
      (congrArg (fun z => z.archState.armCurrentVcpu) eqσ))
    (SchedFrameA.upd_sc hk)
  have RK : RefK σq σu := scConsumed_refKA v.bv hk
  have keepO : ∀ q o, σq.kheap q = some o → (∀ y k, o ≠ .schedContext y k) → σu.kheap q = some o :=
    fun q o h n1 => by
      rw [hσu, updKSc_kheap, Function.update_of_ne (fun e => by rw [e, hk] at h; exact n1 x n0 (Option.some.inj h).symm)]
      exact h
  have backO : ∀ q o, σu.kheap q = some o → (∀ y k, o ≠ .schedContext y k) → σq.kheap q = some o :=
    fun q o h n1 => by
      by_cases e : q = scNameA m sc
      · rw [e, hσu, updKSc_kheap, Function.update_self] at h
        exact absurd (Option.some.inj h).symm (n1 _ _)
      · rw [hσu, updKSc_kheap, Function.update_of_ne e] at h; exact h
  have scK : ∀ q y k, σq.kheap q = some (.schedContext y k) → ∃ y', σu.kheap q = some (.schedContext y' k) ∧
      y'.scReplies = y.scReplies ∧ y'.scYieldFrom = y.scYieldFrom := fun q y k h => by
    by_cases e : q = scNameA m sc
    · rw [e, hk] at h; cases h
      exact ⟨{ x with scConsumed := v.bv }, by rw [e, hσu, updKSc_kheap, Function.update_self], rfl, rfl⟩
    · exact ⟨y, by rw [hσu, updKSc_kheap, Function.update_of_ne e]; exact h, rfl, rfl⟩
  have scB : ∀ q y k, σu.kheap q = some (.schedContext y k) → ∃ y0, σq.kheap q = some (.schedContext y0 k) ∧
      y.scYieldFrom = y0.scYieldFrom := fun q y k h => by
    by_cases e : q = scNameA m sc
    · rw [e, hσu, updKSc_kheap, Function.update_self] at h; cases h
      exact ⟨x, e ▸ hk, rfl⟩
    · rw [hσu, updKSc_kheap, Function.update_of_ne e] at h; exact ⟨y, h, rfl⟩
  have Kb : IpcKeepA σ1 σu :=
    ⟨fun q y h => ⟨y, keepO q _ (by rw [kq]; exact h) (fun _ _ e => by cases e), rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun q y k h => by obtain ⟨y', h', -, e⟩ := scK q y k (by rw [kq]; exact h); exact ⟨y', k, h', e⟩,
      fun q y k h => by obtain ⟨y0, h0, e⟩ := scB q y k h; exact ⟨y0, k, by rw [kq] at h0; exact h0, e⟩⟩
  have hk1 : σ1.kheap (scNameA m sc) = some (.schedContext x n0) := by rw [← kq]; exact hk
  have wb : WritesIn st s1 su (SchedStepNWA (st := st) N E Rp Z m σ1 s1) :=
    (wq.trans (wsu.mono fun b hb => mwr_scObj (m := m) (s := sq) hc hk hb)).mono fun b hb =>
      Or.inl (Or.inl (hb.elim id fun h => mwr_back (Z' := { Z with Q := Q' }) rfl rfl
        (SSzA.of_kheap kq) wq.1 h))
  have epM : EpStateRel Z.T E Rp Bf (L.mem su) σu :=
    epq.frame hP.e (fun b hb hf => wsu.mem_eq hb fun hso =>
      endpFootOffWrite srq.toSchedSRN J1.ipcPlace hf (mwr_scObj hc hk hso))
      (endpKView_updA hk (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e))
  have ntM : NtfnStateRel N Z.T (L.mem su) σu := by
    refine ntq.frame hP.n (fun b hb hf => wsu.mem_eq hb fun hso => ?_)
      (ntfnKView_updA hk (fun _ e => by cases e) (fun _ e => by cases e))
    rcases hf with ⟨q, hq, h1, h2⟩ | ⟨u, hu, h⟩
    · have := thOff b hso q _ (J1.ipcPlace.notification q hq)
      simp only [ObjKindA.size] at this
      omega
    · have hua := hP.n.tcb u hu
      have v4 : ∀ K : U64, K.val < 4096 → (wa u K).val = u.val + K.val := fun K hK => Notif.tfield_val hua hK
      have rng : u.val ≤ b.val ∧ b.val < u.val + 4096 := by
        rcases h with h | h | h | h | h | h <;> rw [h]
        · rw [stA_eq, v4 _ (by simp)]; simp
        · rw [Notif.tBlockA_eq, v4 _ (by simp)]; simp
        · rw [Notif.badgeRegA_eq, v4 _ (by simp)]; simp
        · rw [Notif.prioA_eq', v4 _ (by simp)]; simp
        · rw [Notif.nextEp_eq, v4 _ (by simp)]; simp
        · rw [Notif.prevEp_eq, v4 _ (by simp)]; simp
      have := thOff b hso u .tcb ((J1.sr.thT u).2 hu)
      have sz : ObjKindA.size .tcb = 4096 := rfl
      omega
  have rpM : ReplyStackRelA (L.mem su) Rp Z.C σu (scNameA m) stack := by
    refine rpq.frame (fun r hr => ?_) (fun c' _ y k h => by
        obtain ⟨y', h', e, -⟩ := scK _ y k h; exact ⟨y', k, h', e⟩)
      (fun r _ x' h => ⟨x', backO _ _ h (fun _ _ e => by cases e), rfl⟩)
    have hr3 := hP.e.rep r hr
    have one : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem su (wa r O) = L.mem sq (wa r O) := by
      intro O hO
      have hv : (wa r O).val = r.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine wsu.mem_eq (by unfold Aligned; rw [hv]; omega) fun hso => ?_
      have := thOff _ hso r _ (J1.ipcPlace.reply r hr)
      simp only [ObjKindA.size] at this
      omega
    exact ⟨one _ (Or.inr (by simp [layout.reply.NEXT])), one _ (Or.inl (by simp [layout.reply.PREV]))⟩
  have mcpM : McpRelA Z.T m (L.mem su) σu :=
    hQ.mcp.congrA (fun u hu => ⟨tcbW u hu _ (by simp) (by simp), tcbW u hu _ (by simp) (by simp)⟩)
      fun u hu y hy => ⟨y, keepO _ _ hy (fun _ _ e => by cases e), rfl, rfl⟩
  have ye : ∀ u ∈ Z.T, L.mem su (yieldA u) = L.mem sq (yieldA u) := fun u hu => by
    unfold yieldA; exact tcbW u hu _ (by simp) (by simp)
  have yM : YieldRelA Z.T Z.C m (L.mem su) σu := by
    refine ⟨fun u hu => ?_, fun u hu h => ?_, fun c' hc' y k h p hp => ?_⟩
    · obtain ⟨y, hy, e⟩ := hQ.links.tcb u hu
      exact ⟨y, keepO _ _ hy (fun _ _ e => by cases e), by rw [ye u hu]; exact e⟩
    · rw [ye u hu] at h ⊢
      obtain ⟨hC, y, k, hy, e⟩ := hQ.links.toSc u hu h
      obtain ⟨y', hy', -, e'⟩ := scK _ y k hy
      exact ⟨hC, y', k, hy', e'.trans e⟩
    · obtain ⟨y0, h0, e⟩ := scB _ y k h
      obtain ⟨u, hu, e1, e2⟩ := hQ.links.frm c' hc' y0 k h0 p (e ▸ hp)
      exact ⟨u, hu, e1, by rw [ye u hu]; exact e2⟩
  have LI := LIq.refK RK
  have rvM : RunVcpuInv st Z.T su := fun u hu h0 => by
    have e1 : L.mem su (runVcpuA u) = L.mem sq (runVcpuA u) := by
      unfold runVcpuA; exact tcbW u hu 3672#u64 (by simp) (by simp)
    have e2 : L.mem su (Fl4ProofsA64.P1.stA u) = L.mem sq (Fl4ProofsA64.P1.stA u) := by
      rw [Fl4ProofsA64.P1.stA_eq]; exact tcbW u hu 3328#u64 (by simp) (by simp)
    rw [e2]; exact rvq u hu (e1 ▸ h0)
  have bqM : BlkQueuedA Z.T E N (L.mem su) σu :=
    bqq.keepA (fun u hu => by rw [Notif.tBlockA_eq]; exact tcbW u hu 3336#u64 (by simp) (by simp))
      (fun u _ y h => Or.inr ⟨y, backO _ _ h (fun _ _ e => by cases e), rfl⟩)
      (fun q y h => keepO q _ h (fun _ _ e => by cases e)) (fun q y h => keepO q _ h (fun _ _ e => by cases e))
  have blkM : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac su := by
    have q := schedcontext.update_consumed.blk (st := st) hA sq a sc blkq hcH
    rw [hu, WP.spec_ok] at q
    exact q.1
  -- the current thread's facts at the mid state
  have hx1 : σu.kheap σu.curThread = some (.tcb { xc with tcbState := .restart }) := by
    have h0 : σq.kheap σq.curThread = some (.tcb { xc with tcbState := .restart }) := by
      rw [kq, ctq]
      simp only [hσ1, stUpdA, setObjA, Function.update_self]
    exact keepO _ _ h0 (fun _ _ e => by cases e)
  have hsc : L.mem s (scA t) ≠ 0#u64 := RS.cur.2.1
  set w := L.mem s (scA t) with hw
  have hscU : L.mem su (scA t) = w :=
    (tcbW t htZ 3464#u64 (by simp) (by simp)).trans ((hscq t htZ).trans (far 3464#u64 (by simp) (by simp) (by simp)))
  have hiqU : L.mem su (inqA t) = L.mem s (inqA t) :=
    (tcbW t htZ 3592#u64 (by simp) (by simp)).trans (hiqq.trans (far 3592#u64 (by simp) (by simp) (by simp)))
  have hwC : w ∈ Z.C := J.j.1.rest.scMem t htZ hsc
  have hscx : xc.tcbSchedContext = some (scRenA m w) := by
    obtain ⟨y, hy, -, hsx⟩ := J.j.1.sch.tcb t htZ
    rw [← ct, hkc] at hy; cases hy
    rw [hsx]; unfold optScA; rw [← hw, if_neg hsc]
  have hpos : ∃ y k, σu.kheap (scRenA m w) = some (.schedContext y k) ∧ 0 < y.scRefillMax := by
    have hbx := J.sys.ent.bxi
    obtain ⟨-, -, -, -, hS⟩ := hbx
    have hwH : w ∈ H.scs := by rw [J.scs]; exact hwC
    have hrm : L.rmax s w ≠ 0#u64 := (hS.act w hwH).1 RS.cur.2.2
    obtain ⟨y, k, ey, eyr⟩ := J.j.1.rest.refillMax w hwC
    have e3 : L.rmax s w = L.mem s (wa w 72#u64) := by unfold LawfulStore.rmax; rw [maxA_eqA]
    rw [e3] at hrm
    have hp0 : 0 < y.scRefillMax := by
      rw [eyr]; exact Nat.pos_of_ne_zero (fun e => hrm (UScalar.eq_of_val_eq (by simpa using e)))
    have ey1 : σ1.kheap (scRenA m w) = some (.schedContext y k) := by
      simp only [hσ1, stUpdA, setObjA]
      rw [Function.update_of_ne (fun e => by rw [e, hkc] at ey; cases ey)]; exact ey
    obtain ⟨y', ey', E⟩ := (RK.2.1 _).scF (show σq.kheap (scRenA m w) = some (.schedContext y k) by rw [kq]; exact ey1)
    exact ⟨y', k, ey', by rw [E.2.2.1]; exact hp0⟩
  have hrq : σu.curThread ∉ σu.releaseQueue := by
    show σq.curThread ∉ σq.releaseQueue
    rw [ctq, rlq]
    show σ.curThread ∉ σ.releaseQueue
    rw [ct, J.j.1.rest.rel]; intro hm
    obtain ⟨q, hq, eq⟩ := List.mem_map.1 hm
    have e' : q = t := specPtr_inj eq
    subst e'
    have haf := J.sq.inR _ J.sq.cur _ hq
    exact ((J.sq.released _ (by rw [J.tcbs]; exact htZ)).2 (by rw [haf]; exact hq)) RS.cur.1
  -- the reply
  have Qb : QKeepA σ1 σu := QKeepA.ofBwd (D := ⟨congrArg (fun z => z.domainIndex) eqσ,
      congrArg (fun z => z.domainStartIndex) eqσ, congrArg (fun z => z.domainList) eqσ, congrArg (fun z => z.archState.armUsGlobalVspace) eqσ⟩) fun q o h => by
    rw [← kq]
    simp only [hσu, updKSc_kheap, Function.update_apply] at h
    split at h
    · rename_i e
      cases h
      exact ⟨.schedContext x n0, by rw [e]; exact hk, QObjA.ofSc fun hr => ⟨hr, id⟩⟩
    · exact ⟨o, h, QObjA.refl o⟩
  have R := J1.replyOneMidA (Q0 := Q') (R0 := Z.R) wb Fb Kb.toF Qb
    (fun u hu O h h8 => tw1 u hu O (by omega) h8 (by omega) (by omega) (by omega) (by omega)) srU epM ntM rpM mcpM yM LI.sinv LI.sidle rvM bqM (svq.refKA RK) blkM
    srU.sch.curThread hx1 rfl (by rw [hcurU, hscU]; exact hsc) (by rw [hcurU, hscU]; exact RS.cur.2.2)
    (by rw [hcurU, hiqU]; exact RS.cur.1) hrq (by rw [hcurU, hscU]; exact hwC)
    (by rw [hcurU, hscU]; exact hscx) (by rw [hcurU, hscU]; exact hpos) call c
    (fun s' h2 σX => fin c su hu s' (by rw [← hcurU]; exact h2) σX)
  rw [hcurU] at R
  obtain ⟨s3, e3, σ3, hrun, hsh, Q, Rl, J2⟩ := exists_of_specA R
  have hwft : wordsFromTime c.bv = [c.bv] := by simp [wordsFromTime, ucast]
  refine ⟨c, su, σu, σ3, s3, hu, ?_, by rw [hwft, ← (show σu.curThread = σ.curThread from ctq)]; exact hrun, e3, Q, Rl, J2,
    Sched.BodyEndA.ofConsumedReply J hkc eqσ hk hσu hsh⟩
  change Fl4SpecA64.returnConsumed (Z := Unit) (scNameA m sc) σq = _
  unfold Fl4SpecA64.returnConsumed
  rw [nd_bind_oneSc hsp2]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The consumed-time reply at a syscall entry**: the caller's `Restart`, `update_consumed` on the SC of the slot's
cap, the one-word reply and `Running` (shared by Consumed and YieldTo's reply arm). `fin` is `decodeFinA`'s output for
the caller's decode at the final state. -/
theorem JSyscallA.consumedReplyA (hA : P0.ArchTotal ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {slot sc sz : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (call : Bool)
    (fin : ∀ c su, schedcontext.update_consumed st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a sc = ok (c, su) →
      ∀ s', vspace.reply1 st su (L.curW s) call c = ok s' → ∀ σX : State Unit,
        SysL st H Z.Cs OS ia ie s' ∧ SymL st H Z.Cs s' ∧ Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' ∧
          J7A st (J7R2A st ar nA) Z H OS s' σX m) :
    ∃ xc σ1 c su σ2 σ3 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      schedcontext.update_consumed st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a sc = ok (c, su) ∧
      Fl4SpecA64.returnConsumed (Z := Unit) (scNameA m sc) σ1 = ({(wordsFromTime c.bv, σ2)}, False) ∧
      ((), σ3) ∈ ((do
        Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, wordsFromTime c.bv))
        Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1 ∧
      vspace.reply1 st su (L.curW s) call c = ok s3 ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s3 a σ3 m ∧ Sched.BodyEndA σ σ3 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have sact1 : SActA (stUpdA σ σ.curThread xc .restart) :=
    ⟨fun u h => J.sact.f1 u h, ⟨{ xc with tcbState := .restart }, by simp only [stUpdA, setObjA,
      Function.update_self], Or.inr (Or.inl rfl)⟩⟩
  obtain ⟨c, su, σ2, σ3, s3, hu, hret, hrun, e3, hJ⟩ :=
    J.consumedMidA hA hmax htu hslot hcov hcap hext call hkc (Q' := Z.Q) J1.yieldQueueA (WritesIn.refl _ _) rfl
      (fun _ _ => rfl) rfl ⟨J1.sinv, J1.sidle, sact1⟩ J1.schedValid (BXI.blk J1.sys.ent.bxi) fin
  exact ⟨xc, _, c, su, σ2, σ3, s3, hkc, rfl, hsp, hu, hret, hrun, e3, hJ⟩

/-- `returnConsumed` writes only the scheduling context: a thread's state is kept. -/
theorem returnConsumed_stateA {σ σ2 : State Unit} {p t : ObjRef} {y : SchedContext} {k : Nat} {x : Tcb}
    {d : List Data} (hk : σ.kheap p = some (.schedContext y k)) (hx : σ.kheap t = some (.tcb x))
    (hr : x.tcbState = .restart) (hret : returnConsumed (Z := Unit) p σ = ({(d, σ2)}, False)) :
    getThreadState (Z := Unit) t σ2 = ({(.restart, σ2)}, False) := by
  obtain ⟨tm, y', -, he⟩ := yieldConsumed_viewA hk
  have e1 : returnConsumed (Z := Unit) p σ =
      ({(wordsFromTime tm, updKSc σ p (.schedContext y' k))}, False) := by
    unfold returnConsumed
    rw [nd_bind_oneSc he]
    rfl
  have e2 : updKSc σ p (.schedContext y' k) = σ2 :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (e1.symm.trans hret)))).2
  have ne : t ≠ p := fun e => by rw [e, hk] at hx; cases hx
  have hk2 : σ2.kheap t = some (.tcb x) := by
    rw [← e2, updKSc_kheap, Function.update_of_ne ne]; exact hx
  rw [← hr]
  exact threadGet_eqSc Tcb.tcbState hk2

set_option maxHeartbeats 4000000 in
/-- **SchedContext Consumed at a syscall entry** (module docstring). -/
theorem JSyscallA.scConsumedA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {slot lbl len buf sc sz : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.SchedContextConsumed) :
    ∃ xc σ1 σ2 d σ3 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      invokeSchedContext (Z := Unit) (.invokeSchedContextConsumed (specPtr sc)) σ1 = ({(d, σ2)}, False) ∧
      getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) ∧
      ((), σ3) ∈ ((do
        Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, d))
        Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s3, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m ∧ Sched.BodyEndA σ σ3 m := by
  have hstall : (if L.mem s (scTcbA sc) != 0#u64 then smp.remote_tcb_stall st ar s a (L.mem s (scTcbA sc))
      else ok (s, a)) = ok (s, a) := J.scStallA hCs h1 hslot hcap
  have htSc : obj.Sc.tcb st sc s = ok (L.mem s (scTcbA sc)) := eq_of_spec_fd (P1.obj.Sc.tcb.spec s sc)
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hst : sched.set_thread_state st s (L.curW s) sched.TS_RESTART =
      ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) := J.restartCurEqA hext hslot hcov
  have hprog : ∀ c su, schedcontext.update_consumed st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a sc = ok (c, su) →
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        (do let s4 ← vspace.reply1 st su (L.curW s) call c; ok (core.result.Result.Ok (), s4, a)) := fun c su hu => by
    rw [hcap, decodeSc_programA, if_neg Bool.false_ne_true, hlbl, sc_decode_consumed_eqA, htSc, bind_ok, hstall,
      bind_ok]
    simp only [uncurry_apply_pair]
    rw [cur_thread_ok, bind_ok, hst, bind_ok]
    unfold schedcontext.set_consumed vspace.reply1
    rw [hu, bind_ok]
    cases call <;> simp [Std.bind_assoc] <;> rfl
  obtain ⟨xc, σ1, c, su, σ2, σ3, s3, hkc, e1, hsp, hu, hret, hrun, e3, Q, Rl, J2⟩ :=
    J.consumedReplyA hA hmax htu hslot hcov hcap hext call (fun c su hu s' h2 σX => by
      have hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
          ok (core.result.Result.Ok (), s', a) := by rw [hprog c su hu, h2, bind_ok]
      obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
        (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
        (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
          DecArmS1aC, capFam])
        (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hd σX m
      exact ⟨sysl, symL, userOK, j7⟩)
  refine ⟨xc, σ1, σ2, wordsFromTime c.bv, σ3, s3, hkc, e1, hsp, ?_, ?_, hrun, ?_, Q, Rl, J2⟩
  rotate_left
  · obtain ⟨y0, k0, hk0, -⟩ := J.sr.scr.sc sc (by
      have T0 := J.toJStage3A.toTA J.sact J.noSwitch
      rw [← J.scs]; exact ⟨_, (T0.capTy slot hslot).2.2.2.1 sc sz hcap⟩)
    have hk1 : σ1.kheap (scNameA m sc) = some (.schedContext y0 k0) := by
      rw [e1]
      simp only [stUpdA, setObjA]
      rw [Function.update_of_ne (fun e => by rw [e, hkc] at hk0; cases hk0)]; exact hk0
    exact returnConsumed_stateA hk1 (x := { xc with tcbState := .restart })
      (by rw [e1]; simp only [stUpdA, setObjA, Function.update_self]) rfl hret
  rotate_right
  · have T0 := J.toJStage3A.toTA J.sact J.noSwitch
    have hci : specPtr sc ≠ m.idleScOf m.curCore := T0.ciSc slot hslot sc sz hcap
    have hname : scNameA m sc = specPtr sc := by unfold scNameA; rw [if_neg hci]
    rw [← hname]
    exact hret
  · rw [hprog c su hu, e3, bind_ok]

end

end

end Fl4ProofsA64.P3
