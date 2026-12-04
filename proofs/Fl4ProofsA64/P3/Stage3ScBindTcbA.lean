/-
P3 (aarch64, A64-P3 Stage 3, scbind): **binding and unbinding a scheduling context and a TCB at the record**.

* `JStage3A.of_mfrA`: `JStage3A` after a scheduler step given by its `MFrA` frame (writes in `MWrA`, TCBs changed only
  in their SC binding, other non-SC objects kept), its spec frame, the spec invariants at the end and every SC's
  replies and yielder kept; the P1 facts at the end state are inputs (`of_ipcStepA`, as `JSyscallA.scCfgA`).
* **`JStage3A.scBindTcbA`**: `schedcontext.bind_tcb` of an unbound thread and an unbound SC refines
  `schedContextBindTcb` and keeps the record (`sc_bind_tcb_localA`, `bindTcb_specA`).
* **`JStage3A.scUnbindTcbA`**: `schedcontext.unbind_tcb` of a bound SC refines `schedContextUnbindTcb` and keeps the
  record (`sc_unbind_tcb_localA`, `unbindTcb_stepA`, `schedContextUnbindTcb_fia`).

Both are stated at any `JStage3A` state with `SActA` and no pending switch (a caller in the middle of a TCB arm), with
pre-state facts as inputs: the thread and SC sets, the link words, the idle exclusions and, for Bind, the current
thread's binding (`CurBA`) and the decoder's check that a blocked target's SC is released (`hb`). The P1 facts at the
end state (`BXI`, `SysL`, `SymL`, `UserOK`, `J7A`) are inputs of the record, as in every Stage-3 step.
Named premises: [P] `hCs`, Bind's `hmb`; [S] `h1` (`numNodes = 1`: same core). New module.
-/
import Fl4ProofsA64.P3.Stage3ScBindSpecA
import Fl4ProofsA64.P3.Stage3ScCfgRecA
import Fl4ProofsA64.P3.ScBindTopA
import Fl4ProofsA64.P3.DelThrScA
import Fl4ProofsA64.P3.Stage3DelSvSuspendA
import Fl4ProofsA64.P3.Stage3KEntryBudgetA
import Fl4ProofsA64.P3.Stage3BodyCurA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

instance (p t : ObjRef) : QInst (schedContextBindTcb (Z := Unit) p t) := ⟨by unfold schedContextBindTcb; qpres⟩

/-- `sched_context_unbind_tcb` keeps every TCB but its thread's. -/
theorem unbindTcb_othA {σ σ' : State Unit} {p t : ObjRef} {x : SchedContext} {k : Nat}
    (hk : σ.kheap p = some (.schedContext x k)) (ht : x.scTcb = some t)
    (hr : ((), σ') ∈ (schedContextUnbindTcb (Z := Unit) p σ).1) :
    ∀ q z, q ≠ t → σ.kheap q = some (.tcb z) → σ'.kheap q = some (.tcb z) := by
  intro q z hq hz
  unfold schedContextUnbindTcb at hr
  rw [nd_bind_oneSc (Sched.getSchedContext_eqA hk), ht,
    nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (some t) σ = ({(t, σ)}, False) from rfl),
    nd_gets_bindSc] at hr
  obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
  have A : a.2.kheap = σ.kheap := by
    unfold Fl4Spec.NonDet.when at ha
    split_ifs at ha
    · have e := (rescheduleRequired_memA ha).1.1
      rw [e]
    · have : a = ((), σ) := ha
      rw [this]
  obtain ⟨b, hb, hr⟩ := mem_bindA.1 hr
  have B : b.2.kheap = σ.kheap := (tcbSchedDeq_kheapA t hb).trans A
  obtain ⟨c, hc', hr⟩ := mem_bindA.1 hr
  have C : c.2.kheap = σ.kheap := (tcbReleaseRemove_kheapA t hc').trans B
  obtain ⟨d, hd, hr⟩ := mem_bindA.1 hr
  unfold setTcbObjRef at hd
  obtain ⟨zt, hzt, ez⟩ := threadSet_memA _ _ hd
  unfold setScObjRef at hr
  obtain ⟨y, j, hy, ey⟩ := updateSchedContext_memA _ _ hr
  simp only at ey
  have hqp : q ≠ p := fun e => by rw [e, hk] at hz; cases hz
  rw [ey]
  change Function.update d.2.kheap p _ q = _
  rw [Function.update_of_ne hqp, ez]
  change Function.update c.2.kheap t _ q = _
  rw [Function.update_of_ne hq, C]; exact hz

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 3200000 in
/-- **`JStage3A` after an `MFrA` scheduler step** (module docstring). -/
theorem JStage3A.of_mfrA {Ac' : Set U64} {s' : S} {σ' : State Unit} {Q : U64 → U64 → List U64} {Rl : U64 → List U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (F : MFrA (st := st) Z m s s' σ σ') (Fr : SchedFrameA σ σ') (Qk : QKeepA σ σ')
    (sr : SchedSRA st { Z with Q := Q, R := Rl } m κ s' σ') (hsc : ScRYKeepA σ σ')
    (LI : LoopInvA σ' m n) (sv : SchedValidA σ')
    (bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s')
    (j7 : J7A st (J7R2A st ar nA) Z H OS s' σ' m) :
    JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s' a σ' m := by
  have wr := F.wr
  have hP := J.iplaced
  have um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory := Fr.2.2
  have keepO : ∀ q o, σ.kheap q = some o → (∀ y k, o ≠ .schedContext y k) → (∀ x, o ≠ .tcb x) →
      σ'.kheap q = some o := F.keep.obj
  have qk : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3464 → K.val ≠ 3480 → K.val ≠ 3488 →
      K.val ≠ 3592 → L.mem s' (wa u K) = L.mem s (wa u K) := fun u hu K k1 k2 n1 n2 n3 n4 =>
    wr.mem_eq (field_aligned (J.sr.core.tcbs u hu) k1 k2) (tcbWordNotMWrA J.sr.toSchedSRN hu k1 n1 n2 n3 n4)
  have epq : EpStateRel Z.T E Rp Bf (L.mem s') σ' :=
    J.ep.frame hP.e (fun b hb hf => wr.mem_eq hb (endpFootOffWrite J.sr.toSchedSRN J.ipcPlace hf))
      ⟨fun q _ h => keepO q _ h (fun _ _ e => by cases e) (fun _ e => by cases e),
        fun q x h => ⟨x, keepO q _ h (fun _ _ e => by cases e) (fun _ e => by cases e), rfl⟩,
        fun q x h => by
          obtain ⟨y, hy, o, rfl⟩ := F.keep.tcb q x h
          exact ⟨_, hy, rfl, rfl, rfl, rfl, rfl⟩, um⟩
  have ntq : NtfnStateRel N Z.T (L.mem s') σ' :=
    J.ntfn.frame hP.n (fun b hb hf => wr.mem_eq hb (notifFootOffMWrA J.sr.toSchedSRN J.ipcPlace.notification hf))
      ⟨fun q _ h => keepO q _ h (fun _ _ e => by cases e) (fun _ e => by cases e), fun q x h => by
        obtain ⟨y, hy, o, rfl⟩ := F.keep.tcb q x h
        exact ⟨_, hy, rfl, rfl, rfl⟩⟩
  have rpq : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c _ y k h => ?_) (fun r hr x' h => ?_)
    · have hr3 := hP.e.rep r hr
      have one : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem s' (wa r O) = L.mem s (wa r O) := by
        intro O hO
        have hv : (wa r O).val = r.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        exact wr.mem_eq (by unfold Aligned; rw [hv]; omega)
          (otherWordOffMWrA J.sr.toSchedSRN (J.ipcPlace.reply r hr) (by omega) (by omega))
      exact ⟨one _ (Or.inr (by simp [layout.reply.NEXT])), one _ (Or.inl (by simp [layout.reply.PREV]))⟩
    · obtain ⟨y', h', e, -⟩ := hsc _ _ _ h
      exact ⟨y', k, h', e⟩
    · obtain ⟨z0, hz0, -⟩ := J.ep.reply r hr
      have := keepO _ _ hz0 (fun _ _ e => by cases e) (fun _ e => by cases e)
      rw [h] at this
      cases this
      exact ⟨_, hz0, rfl⟩
  have rvq : RunVcpuInv st Z.T s' := fun u hu h0 => by
    have e1 : L.mem s' (runVcpuA u) = L.mem s (runVcpuA u) := by
      unfold runVcpuA
      exact qk u hu 3672#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have e2 : L.mem s' (Fl4ProofsA64.P1.stA u) = L.mem s (Fl4ProofsA64.P1.stA u) := by
      rw [Fl4ProofsA64.P1.stA_eq]
      exact qk u hu 3328#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [e2]; exact J.runVcpu u hu (e1 ▸ h0)
  have bqq : BlkQueuedA Z.T E N (L.mem s') σ' :=
    J.blkQ.keepA (fun u hu => by
        rw [Notif.tBlockA_eq]
        exact qk u hu 3336#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
      (fun u hu y h => by
        obtain ⟨x, hx, -⟩ := J.ep.tcb u hu
        obtain ⟨y', hy', o, rfl⟩ := F.keep.tcb _ x hx
        rw [h] at hy'
        cases hy'
        exact Or.inr ⟨x, hx, rfl⟩)
      (fun q y h => keepO q _ h (fun _ _ e => by cases e) (fun _ e => by cases e))
      (fun q y h => keepO q _ h (fun _ _ e => by cases e) (fun _ e => by cases e))
  have K : IpcKeepA σ σ' :=
    ⟨fun q x h => by
        obtain ⟨y, hy, o, rfl⟩ := F.keep.tcb q x h
        exact ⟨_, hy, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun q y k h => by
        obtain ⟨y', h', -, e⟩ := hsc q y k h
        exact ⟨y', k, h', e⟩,
      fun q y' k h => by
        obtain ⟨y, hy⟩ := F.sz q y' k h
        obtain ⟨y2, h2, -, e⟩ := hsc q y k hy
        rw [h] at h2
        cases h2
        exact ⟨y, k, hy, e⟩⟩
  have tw : ∀ u ∈ Z.T, ∀ O : U64, O.val < 224 ∨ O.val = 3440 ∨ O.val = 3472 ∨ O.val = 3512 ∨ O.val = 3456 →
      O.val % 8 = 0 → L.mem s' (wa u O) = L.mem s (wa u O) :=
    fun u hu O h h8 => qk u hu O (by omega) h8 (by omega) (by omega) (by omega) (by omega)
  exact J.of_ipcStepA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf)
    (wr.mono fun _ h => Or.inl (Or.inl h)) Fr.1 Fr.2.1 Qk um (fun _ _ => rfl) bxi sysl symL userOK j7 sr epq ntq rpq K
    tw LI.sinv LI.sidle rvq bqq sv

set_option maxHeartbeats 3200000 in
/-- **`unbind_tcb` of a bound SC at the record** (module docstring). -/
theorem JStage3A.scUnbindTcbA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (sact : SActA σ) (nsw : NoSwA σ)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {sc : U64} (hc : sc ∈ Z.C) (hni : NotIdleScA m (scNameA m sc)) (ht0 : L.mem s (scTcbA sc) ≠ 0#u64) :
    schedcontext.unbind_tcb st s sc ⦃ s' => ∃ σ' Q Rl,
      schedContextUnbindTcb (Z := Unit) (scNameA m sc) σ = ({((), σ')}, False) ∧
      LoopInvA σ' m n ∧ NoSwA σ' ∧ SchedValidA σ' ∧ σ'.curThread = σ.curThread ∧
      (∀ q z, q ≠ specPtr (L.mem s (scTcbA sc)) → σ.kheap q = some (.tcb z) → σ'.kheap q = some (.tcb z)) ∧
      ∀ Ac', BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s' →
        SysL st H Z.Cs OS ia ie s' → SymL st H Z.Cs s' → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' →
        J7A st (J7R2A st ar nA) Z H OS s' σ' m →
        JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) s' a σ' m ⦄ := by
  have hcH : sc ∈ H.scs := by rw [J.scs]; exact hc
  have sc0 : sc ≠ 0#u64 := J.scNZ sc hc
  have htT0 : L.mem s (scTcbA sc) ∈ Z.T := by rw [← J.tcbs]; exact J.sys.ent.bxi.2.2.1.2.2.yt.1 sc hcH ht0
  have hts0 : L.mem s (scA (L.mem s (scTcbA sc))) = sc := J.sys.ent.bxi.2.2.1.2.2.tsc sc hcH sc0 ht0
  generalize htdef : L.mem s (scTcbA sc) = t at ht0 htT0 hts0 ⊢
  have hon : L.mem s (affA t) = L.cpu s := by
    have x := hCs _ (J.sr.core.aff t htT0)
    have y := hCs _ J.sr.sch.cpuCs
    exact UScalar.eq_of_val_eq (by omega)
  have L0 : LoopInvA σ m n := ⟨J.sinv, J.sidle, sact⟩
  obtain ⟨xs, ns, hk, hxr⟩ := J.sr.scr.sc sc hc
  have ht0' := (tcb_ne01Sc (J.sr.core.tcbs t htT0)).1
  have hxsT : xs.scTcb = some (specPtr t) := by
    rw [hxr.tcb, ← scTcbA_eqSc, htdef, optRefS_ne ht0']
  refine WP.spec_mono (sc_unbind_tcb_localA J.sr J.stEqA hc sc0 htT0 htdef hts0 hon) ?_
  rintro s1 ⟨σ1, Q1, R1, sp1, H1, F1⟩
  have m1 : ((), σ1) ∈ (schedContextUnbindTcb (Z := Unit) (scNameA m sc) σ).1 := by rw [sp1]; exact rfl
  have S1 := unbindTcb_stepA L0 hk hni.1 hxsT m1
  have Rp1 := unbindTcb_repA hk hxsT m1
  have Fr : SchedFrameA σ σ1 :=
    (inferInstance : SPresInst (schedContextUnbindTcb (Z := Unit) (scNameA m sc))).pres σ ((), σ1) m1
  have sv : SchedValidA σ1 :=
    (schedContextUnbindTcb_fia _ σ ⟨Sched.SchedValidA.toFIA J.schedValid, Sched.JStage3A.rqDomPrioA J⟩ ((), σ1) m1).toValid
  have hsc : ScRYKeepA σ σ1 := fun q y k h => by
    obtain ⟨y1, e1, r1⟩ := Rp1 q y k h
    obtain ⟨y2, e2, f2, -, -⟩ := S1.sc q y k h
    rw [e1] at e2
    cases e2
    exact ⟨y1, e1, r1, f2⟩
  exact ⟨σ1, Q1, R1, sp1, S1.inv, S1.ns nsw, sv, S1.cur, unbindTcb_othA hk hxsT m1, fun Ac' bxi sysl symL userOK j7 =>
    J.of_mfrA F1 Fr (Sched.qk_of m1) H1 hsc S1.inv sv bxi sysl symL userOK j7⟩

set_option maxHeartbeats 3200000 in
/-- **`bind_tcb` of an unbound thread and an unbound SC at the record** (module docstring). -/
theorem JStage3A.scBindTcbA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (sact : SActA σ) (nsw : NoSwA σ)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    {sc t : U64} (hc : sc ∈ Z.C) (ht : t ∈ Z.T) (hni : NotIdleScA m (scNameA m sc))
    (hti : specPtr t ≠ σ.idleThread) (hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t)
    (ht0 : L.mem s (scA t) = 0#u64) (hs0 : L.mem s (scTcbA sc) = 0#u64) (hcb : CurBA σ)
    (hb : ∀ x y k, σ.kheap (specPtr t) = some (.tcb x) → σ.kheap (scNameA m sc) = some (.schedContext y k) →
      ipcQueuedThreadState x.tcbState = true → scReleased σ.curTime y = true) :
    schedcontext.bind_tcb st ar s a sc t ⦃ r => r.2 = a ∧ ∃ σ' Q Rl,
      schedContextBindTcb (Z := Unit) (scNameA m sc) (specPtr t) σ = ({((), σ')}, False) ∧
      LoopInvA σ' m n ∧ NoSwA σ' ∧ SchedValidA σ' ∧ ScRYKeepA σ σ' ∧
      (∀ q z, q ≠ specPtr t → σ.kheap q = some (.tcb z) → σ'.kheap q = some (.tcb z)) ∧
      ∀ Ac', BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' r.1 →
        SysL st H Z.Cs OS ia ie r.1 → SymL st H Z.Cs r.1 → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U r.1 →
        J7A st (J7R2A st ar nA) Z H OS r.1 σ' m →
        JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) r.1 a σ' m ⦄ := by
  have sc0 : sc ≠ 0#u64 := J.scNZ sc hc
  have hon : L.mem s (affA t) = L.cpu s := by
    have x := hCs _ (J.sr.core.aff t ht)
    have y := hCs _ J.sr.sch.cpuCs
    exact UScalar.eq_of_val_eq (by omega)
  have hcpu : L.mem s (scCoreA sc) = L.cpu s := by
    rw [J.sr.scCore sc hc]
    have x := J.scCpu _ hc
    have y := hCs _ J.sr.sch.cpuCs
    rw [h1] at x y
    exact UScalar.eq_of_val_eq (by omega)
  obtain ⟨xt, hkt, hxo⟩ := J.sr.sch.tcb t ht
  have hxn : xt.tcbSchedContext = none := by rw [hxo, ht0, optScA, if_pos rfl]
  obtain ⟨y, k, hky, hy⟩ := J.sr.scr.sc sc hc
  have hyn : y.scTcb = none := by rw [hy.tcb, ← scTcbA_eqSc, hs0, optRefS_zero]
  obtain ⟨xc, hxc, hcs⟩ := hcb
  have htc : specPtr t ≠ σ.curThread := fun e => by
    rw [e, hxc] at hkt; cases hkt; rw [hcs] at hxn; cases hxn
  have hpc : scNameA m sc ≠ σ.curSc := fun e => by
    obtain ⟨yc, jc, hyc, hyt⟩ := J.sr.inv.back _ _ _ hxc hcs
    rw [← e, hky] at hyc; cases hyc; rw [hyn] at hyt; cases hyt
  have hnq : runnable xt.tcbState = true → ∀ d p, specPtr t ∉ σ.readyQueues d p := fun _ d p hm => by
    obtain ⟨⟨x', sc', e, es, -⟩, -⟩ := J.schedValid.rq d p _ hm
    rw [hkt] at e; cases e; rw [hxn] at es; cases es
  have hb1 : runnable xt.tcbState = false → inClassRSc xt.tcbState xt.tcbFault →
      scActive y = true → refillReady σ.curTime (refillHd y) = true := fun hr c a' => by
    have e := hb _ _ _ hkt hky (bind_inClass_blocked'A hr c)
    rw [scReleased, a', Bool.true_and] at e
    exact e
  have hact : BlockedTsA xt.tcbState = true → scActive y = true := fun hbl => by
    have e := hb _ _ _ hkt hky (blockedTs_ipcQueuedA hbl)
    simp only [scReleased, Bool.and_eq_true] at e
    exact e.1
  refine WP.spec_mono (sc_bind_tcb_localA J.sr J.stEqA a hmb ht hc sc0 ht0 hs0 hon hcpu hni hkt hky hnq hb1) ?_
  rintro ⟨s', a'⟩ ⟨ea, σ', Q', R', hspec, HF, F⟩
  have hm : ((), σ') ∈ (schedContextBindTcb (Z := Unit) (scNameA m sc) (specPtr t) σ).1 := by rw [hspec]; exact rfl
  obtain ⟨LI, NS, SV, RY, OT⟩ := bindTcb_specA ⟨J.sinv, J.sidle, sact⟩ nsw J.schedValid (Sched.JStage3A.rqDomPrioA J)
    hkt hky hxn hyn hni.1 hti htc hidles hpc hact hm
  have Fr : SchedFrameA σ σ' :=
    (inferInstance : SPresInst (schedContextBindTcb (Z := Unit) (scNameA m sc) (specPtr t))).pres σ ((), σ') hm
  exact ⟨ea, σ', Q', R', hspec, LI, NS, SV, RY, OT, fun Ac' bxi sysl symL userOK j7 =>
    J.of_mfrA F Fr (Sched.qk_of hm) HF RY LI SV bxi sysl symL userOK j7⟩

end

end

end Fl4ProofsA64.P3
