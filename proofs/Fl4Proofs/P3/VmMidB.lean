/-
P3 (line mmuAD, Stage 3, `VMidF` producer, plan part (ii); spec only): **the first-phase non-blocking non-calling
extended invocation keeps `CQ ∧ BI`** (`midRunB_shellVF`: XTopJointChooseB's `midRunB_shell` for
`fl4HandleInvocationVF`), hence **`jMidChooseFactVF`** (`CtOK`: `CurInv`, or the current thread holds no SC).

* The virtualization steps write no SC field, no SC and no release queue (`SV`): the VMEnter report
  (`sck_vmReportF`), every VCPU and EPT invocation, the frame batch (P3/VmMidFb).
* `pc_sendSignalVF`: the VM branch donates to a `runningVM` thread, hence not `ct` (`NotRvm`, P3/VmMidRunQ).
* The Untyped, IRQ handler set / clear and ASID control performs rest on the native premises [W] `JMidPerfHypQ` /
  `JMidPerfHypB` (XTopJointChooseB; the VCPU initialisation writes no SC field): no new premise.

Named premises: [W] `JMidPerfHypQ`, [W] `JMidPerfHypB`. New file.
-/
import Fl4Proofs.P3.VmMidRunQ
import Fl4Proofs.P3.XTopJointChooseB
open Classical

namespace Fl4Proofs.P3.MidRun
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.Vs

noncomputable section

set_option maxRecDepth 20000

/-! ## The SC view across the virtualization steps -/

theorem sck_of_keepSt {α : Type} {m : NonDet (State Unit) α} (h : KeepSt m) : SV m := fk_of_keepSt h

theorem sck_setArchObjV (p : ObjRef) (a : ArchKernelObj) : SV (setObject (Z := Unit) p (.archObj a)) :=
  sck_setObject_ns p _ (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)

theorem sck_vcpuUpdateV (v : ObjRef) (g : VcpuState → VcpuState) : SV (vcpuUpdate (Z := Unit) v g) :=
  fk_vcpuUpdate (fun p a => sck_setArchObjV p a) v g

theorem sck_getTcbVcpu (t : ObjRef) : SV (getTcbVcpu (Z := Unit) t) := by
  unfold getTcbVcpu; exact dk_gets _

theorem sck_vmFullReply (t : ObjRef) : SV (vmFullReply (Z := Unit) t) := by
  unfold vmFullReply; exact dk_bind (sck_asUser _ _) fun _ => dk_pure _

theorem sck_getThreadStateV (t : ObjRef) : SV (getThreadState (Z := Unit) t) := by
  unfold getThreadState threadGet; dk_auto0

theorem sck_vmReportF (t : ObjRef) (b : Word) : SV (vmReportF (Z := Unit) t b) := by
  unfold vmReportF vmFaultIpNext
  repeat' (first
    | with_reducible exact sck_getTcbVcpu _
    | with_reducible exact sck_of_keepSt (keepSt_getVcpu _)
    | with_reducible exact sck_vmFullReply _
    | with_reducible exact sck_lookupIpcBuffer _ _
    | with_reducible exact sck_setMrs' _ _ _
    | with_reducible exact sck_vcpuUpdateV _ _
    | with_reducible exact sck_asUser _ _
    | with_reducible exact sck_setThreadState _ _
    | dk_step0)

theorem sck_vcpuDetachF (t : ObjRef) : SV (vcpuDetachF (Z := Unit) t) := by
  unfold vcpuDetachF
  refine dk_bind (sck_getTcbVcpu _) fun vo => ?_
  cases vo with
  | none => exact dk_pure _
  | some v =>
    exact dk_bind (sck_getThreadStateV _) fun _ => dk_bind (dk_when _ (sck_vmReportF _ _)) fun _ => sck_vcpuUpdateV _ _

theorem sck_associateVcpuTcbF (v t : ObjRef) : SV (associateVcpuTcbF (Z := Unit) v t) := by
  unfold associateVcpuTcbF
  refine dk_bind (sck_vcpuDetachF _) fun _ => ?_
  refine dk_bind (sck_of_keepSt (keepSt_getVcpu v)) fun st => ?_
  cases st.tcb with
  | none =>
    first
      | (with_reducible exact sck_vcpuUpdateV _ _)
      | (with_reducible exact dk_bind (dk_pure _) fun _ => sck_vcpuUpdateV _ _)
  | some old => with_reducible exact dk_bind (sck_vcpuDetachF _) fun _ => sck_vcpuUpdateV _ _

theorem sck_performVcpuInvocationF (i : VcpuInvocation) : SV (performVcpuInvocationF (Z := Unit) i) := by
  cases i with
  | setTcb v t =>
    unfold performVcpuInvocationF
    exact dk_bind (sck_associateVcpuTcbF _ _) fun _ => dk_pure _
  | _ => exact fk_performVcpuInvocationF (fun p a => sck_setArchObjV p a) (fun _ _ => sck_setCap _ _) _ trivial

theorem sck_storeAsidPoolEntryV (p : ObjRef) (a : Asid) (b : Option ObjRef) :
    SV (storeAsidPoolEntry (Z := Unit) p a b) := by
  unfold storeAsidPoolEntry setAsidPool getAsidPool
  repeat' (first | exact sck_setArchObjV _ _ | dk_step0)

theorem sck_performEptInvocation (i : EptInvocation) : SV (performEptInvocation (Z := Unit) i) :=
  fk_performEptInvocation (fun p a => sck_setArchObjV p a) (fun _ _ => sck_setCap _ _) (fun _ => sck_getCap _)
    (fun _ _ _ => sck_storeAsidPoolEntryV _ _ _) i

set_option maxHeartbeats 4000000 in
theorem sck_performFrameBatchVF (bi : Fl4FrameBatchInvocation) : SV (performFrameBatchVF bi) := by
  intro σ' x hx
  have k : ∀ {α : Type} {m : NonDet (State Unit) α}, SV m →
      Fl4Proofs.P3.SInv.IK (fun s => sV s = sV σ') m :=
    fun h s hs y hy => (h s y hy).trans hs
  refine Fl4Proofs.P3.SInvU.ik_performFrameBatchVF_w (P := fun s => sV s = sV σ') bi
    (fun _ _ _ _ => k (sck_capInsert _ _ _)) (fun _ => k (sck_performPageInvocation _))
    (fun _ _ => k ?_) (fun _ _ _ _ _ => k (fk_guestUnmap (fun p a => sck_setArchObjV p a) _ _ _ _ _))
    (fun _ => k ?_) (fun _ _ _ _ => k ?_) (fun _ _ _ => k (sck_setCap _ _)) (k (sck_flushAll _ _)) σ' rfl x hx
  · simp only [archFinaliseCap]; sck_auto2
  · unfold emptySlot; sck_auto2
  · unfold unmapPageUnflushed; sck_auto2

theorem scke_midEV (t : ObjRef) (info : MessageInfo) (cptr : CapRef) (a) : SVE (midEV t info cptr a) := by
  obtain ⟨sl, cap, ex, buf⟩ := a
  unfold midEV
  exact dke_bind (dke_liftE (sck_getMrs _ _ _)) fun _ =>
    fke_decodeFirstV _ _ _ _ _ _ _ (scke_decodeFirst _ _ _ _ _ _ _)

/-! ## `send_signal` -/

section
variable {ct : ObjRef}

set_option maxHeartbeats 4000000 in
theorem pc_sendSignalVF (onCore remoteCur : ObjRef → Bool) (n : ObjRef) (b : Badge) :
    ∀ σ x, CQ ct σ → BI ct σ → NQ ct σ → NotRvm ct σ →
      x ∈ (sendSignalVF (Z := Unit) onCore remoteCur n b σ).1 → CQ ct x.2 ∧ BI ct x.2 := by
  intro σ x hs hb hq hnr hx
  unfold sendSignalVF at hx
  obtain ⟨⟨nt, s1⟩, h1, hx⟩ := hx
  obtain ⟨e1, hk⟩ := getSimpleKo_mem h1
  simp only at e1 hk
  subst e1
  rcases hno : nt.ntfnObj with _ | q | b' <;> rcases hbt : nt.ntfnBoundTcb with _ | tcb <;>
    simp only [hno, hbt] at hx
  case idleNtfn.some =>
    obtain ⟨⟨st, s2⟩, h2, hx⟩ := hx
    unfold getThreadState threadGet at h2
    obtain ⟨⟨xt, s0⟩, h20, h21⟩ := h2
    obtain ⟨e0, e0'⟩ := mem_getsThe' h20
    simp only at e0 e0'
    subst e0'
    have h21 := mem_pure' h21
    simp only [Prod.mk.injEq] at h21
    obtain ⟨rfl, rfl⟩ := h21
    obtain ⟨⟨comp, s3⟩, h3, hx⟩ := hx
    have ev := fv_vmSignalCompletes (ct := ct) onCore remoteCur tcb _ _ h3
    simp only [fV, Prod.mk.injEq] at ev
    have hs3 : CQ ct s3 := ⟨CtRs.of_ctV ev.1 hs.1, qk_of_qv (qv_vmSignalCompletes _ _ _) _ _ h3 hs.2⟩
    have hq3 : NQ ct s3 := NQ.of_nV ev.2 hq
    have hb3 : BI ct s3 := by
      refine BI.of_sV ?_ hb
      have h : SV (vmSignalCompletes (Z := Unit) onCore remoteCur tcb) := by
        unfold vmSignalCompletes
        refine dk_bind (sck_getTcbVcpu _) fun vo => ?_
        cases vo with
        | none => exact dk_pure _
        | some v =>
          exact dk_bind (sck_of_keepSt (keepSt_getVcpu v)) fun _ => dk_bind (sck_vmFullReply _) fun _ => dk_pure _
      exact h _ _ h3
    dsimp only at hx
    split at hx
    · next hc =>
      have hd : tcb ≠ ct := fun e => by
        subst e
        exact hnr _ (getTcb_some e0) hc.1
      refine (?_ : PC ct _) s3 x hs3 hb3 trivial hx
      refine pcp_bind (pcp_of (pq_vmReportF _ _) (sck_vmReportF _ _)) fun _ => ?_
      refine pcp_bind (pc_maybeDonateSc _ _ hd) fun _ => ?_
      refine pcp_bind (by pc_step) fun _ => ?_
      refine pcp_bind (pcp_of (pq_when _ (pq_of (kf_possibleSwitchTo' _) (PPNQ.qk_possibleSwitchTo hd)))
        (dk_when _ (sck_possibleSwitchTo _))) fun _ => ?_
      refine pcp_bind (pcp_of (pq_of (kf_getTcbObjRef' _ _) (PPNQ.qk_getTcbObjRef' _ _))
        (by unfold getTcbObjRef threadGet; dk_auto0)) fun scOpt => ?_
      cases scOpt with
      | none => exact pcp_of (pq_of (dk_pure' _) (PPNQ.qk_pure' _)) (dk_pure' _)
      | some scp =>
        show PC ct _
        unfold NonDet.maybeM
        dsimp only
        refine pcp_bind (pcp_of (pq_of (kf_getScActive' _) (by unfold getScActive; exact PPNQ.qk_getsThe _))
          (by unfold getScActive; exact dk_getsThe _)) fun _ => ?_
        refine pcp_of (pq_when _ (by pq_step)) (dk_when _ (by sck_auto2))
    · exact pc_sendSignal n b s3 x hs3 hb3 hq3 hx
  all_goals exact pc_sendSignal n b _ x hs hb hq hx

/-! ## The perform -/

/-- **The perform of a first-phase extended invocation keeps `CQ ∧ BI`**, `ct` not `runningVM`; the `PerfW` ones by
`hW`. -/
theorem perf_firstBVF (onCore remoteCur : ObjRef → Bool) (don : Bool) (inv : Fl4InvocationV) (hf : FirstInvV inv)
    {σ : State Unit} (hs : CQ ct σ) (hq : NQ ct σ) (hb : BI ct σ) (hnr : NotRvm ct σ)
    (hW : ∀ b, inv = .base b → PerfW b →
      ∀ y ∈ ((fl4PerformInvocation (Z := Unit) false false don b).run σ).1, CQ ct y.2 ∧ BI ct y.2) :
    ∀ y ∈ ((fl4PerformInvocationVF (Z := Unit) onCore remoteCur false false don inv).run σ).1,
      CQ ct y.2 ∧ BI ct y.2 := by
  cases inv with
  | vcpu i =>
    simp only [fl4PerformInvocationVF]
    exact post_liftE (Q := fun s => CQ ct s ∧ BI ct s)
      (pc_post (pcp_of (pq_performVcpuInvocationF_all i) (sck_performVcpuInvocationF i)) hs hb)
  | ept i =>
    simp only [fl4PerformInvocationVF]
    exact post_liftE (Q := fun s => CQ ct s ∧ BI ct s)
      (pc_post (pcp_of (pq_bind (pq_performEptInvocation i) fun _ => pq_pure _)
        (dk_bind (sck_performEptInvocation i) fun _ => dk_pure _)) hs hb)
  | setEptRoot _ => exact absurd hf id
  | base b =>
    have nat : ∀ y ∈ ((fl4PerformInvocation (Z := Unit) false false don b).run σ).1, CQ ct y.2 ∧ BI ct y.2 := by
      by_cases h : PerfW b
      · exact hW b rfl h
      · exact perf_firstB don b hf h hs hq hb
    cases b
    case invokeUntyped i =>
      intro y hy
      simp only [fl4PerformInvocationVF] at hy
      unfold fl4InvokeUntypedV at hy
      have nat' : ∀ z ∈ ((fl4InvokeUntyped (Z := Unit) i).run σ).1, CQ ct z.2 ∧ BI ct z.2 := by
        intro z hz
        obtain ⟨r, s⟩ := z
        cases r with
        | error e =>
          refine nat (.error e, s) ?_
          simp only [fl4PerformInvocation]
          rw [ExceptT.run_bind]
          exact ⟨(.error e, s), hz, Set.mem_singleton _⟩
        | ok u =>
          refine nat (.ok [], s) ?_
          simp only [fl4PerformInvocation]
          rw [ExceptT.run_bind]
          exact ⟨(.ok u, s), hz, Set.mem_singleton _⟩
      have hV : ∀ z ∈ ((do
            fl4InvokeUntyped (Z := Unit) i
            match i with
              | .retype _ _ _ retypeBase newType objSz slots _ =>
                NonDetE.liftE (NonDet.when (newType = ApiObjectType.archObject AObjectType.vcpuObj)
                  (NonDet.mapMx (fun v => setVcpu v (initVcpu virtKind))
                    (retypeAddrs fl4ObjBitsApi retypeBase slots.length objSz newType)))
            : PMonad Unit Unit).run σ).1, CQ ct z.2 ∧ BI ct z.2 := by
        refine post_bindE (R := fun s => CQ ct s ∧ BI ct s) (Q := fun s => CQ ct s ∧ BI ct s) nat' (fun _ h => h)
          (fun _ s' h z hz => ?_)
        have h' : CQ ct s' ∧ BI ct s' := nat' _ h
        cases i with
        | retype _ _ _ retypeBase newType objSz slots _ =>
          refine post_liftE (Q := fun s => CQ ct s ∧ BI ct s)
            (pc_post (pcp_of (pq_when _ ?_) (dk_when _ ?_)) h'.1 h'.2) z hz
          · refine pq_of (dk_mapMx (fun v => ?_) _) (PPNQ.qk_mapMx (fun v => ?_) _)
            · unfold setVcpu; exact kf_setArchObj _ _
            · unfold setVcpu; exact PPNQ.qk_setObject' _ _
          · refine dk_mapMx (fun v => ?_) _
            unfold setVcpu; exact sck_setArchObjV _ _
      refine post_bindE (R := fun s => CQ ct s ∧ BI ct s) (Q := fun s => CQ ct s ∧ BI ct s) hV (fun _ h => h)
        (fun _ s' h z hz => ?_) y hy
      rw [NonDetE.returnOk, ExceptT.run_pure] at hz
      rw [Set.mem_singleton_iff.1 hz]; exact hV _ h
    case invokeNotification ep badge =>
      simp only [fl4PerformInvocationVF, withoutPreemption]
      have h1 := post_liftE (ε := Unit) (Q := fun s => CQ ct s ∧ BI ct s)
        (fun x hx => pc_sendSignalVF onCore remoteCur ep badge σ x hs hb hq hnr hx)
      refine post_bindE (R := fun s => CQ ct s ∧ BI ct s) (Q := fun s => CQ ct s ∧ BI ct s) h1 (fun _ h => h)
        fun _ s' hm y hy => ?_
      rw [NonDetE.returnOk, ExceptT.run_pure] at hy
      rw [Set.mem_singleton_iff.1 hy]
      exact h1 _ hm
    case invokeTCB _ => exact absurd hf id
    case invokeCNode _ => exact absurd hf id
    case invokeArchObject i =>
      cases i with
      | frameBatch bi =>
        simp only [fl4PerformInvocationVF]
        exact pce_post (Fl4Proofs.P3.Vs.dke_liftE (kf_performFrameBatchVF bi))
          (Fl4Proofs.P3.Vs.dke_liftE (qv_performFrameBatchVF bi))
          (Fl4Proofs.P3.Vs.dke_liftE (sck_performFrameBatchVF bi)) hs hb
      | _ => simp only [fl4PerformInvocationVF]; exact nat
    all_goals (simp only [fl4PerformInvocationVF]; exact nat)

end

/-! ## The shell and the fact -/

set_option maxHeartbeats 1000000 in
/-- **The extended shell with `CQ ∧ BI`**: from `CQ ∧ NQ ∧ BI` at the entry, every outcome of the first-phase
non-blocking non-calling extended invocation is `CQ ∧ BI`. -/
theorem midRunB_shellVF (onCore remoteCur : ObjRef → Bool) (rep don : Bool) (cptr : CapRef) (σ : State Unit)
    (hs : CQ σ.curThread σ) (hq : NQ σ.curThread σ) (hb : BI σ.curThread σ) (hW : JMidPerfHypQ don cptr σ)
    (hWB : JMidPerfHypB don cptr σ) :
    ∀ y ∈ ((fl4HandleInvocationVF (Z := Unit) onCore remoteCur rep false false don true cptr).run σ).1,
      CQ σ.curThread y.2 ∧ BI σ.curThread y.2 := by
  intro y hy
  unfold fl4HandleInvocationVF at hy
  obtain ⟨z, hz, ⟨t, ht, hy⟩ | ⟨e, he, -⟩⟩ := mem_bindE_inv' hy
  swap
  · obtain ⟨w, -, rfl⟩ := mem_liftE_inv' hz; cases he
  obtain ⟨w, hw, rfl⟩ := mem_liftE_inv' hz
  obtain rfl : w = (σ.curThread, σ) := hw
  simp only [Except.ok.injEq] at ht
  subst ht
  obtain ⟨z, hz, ⟨info, hi, hy⟩ | ⟨e, he, -⟩⟩ := mem_bindE_inv' hy
  swap
  · obtain ⟨w, -, rfl⟩ := mem_liftE_inv' hz; cases he
  obtain ⟨⟨info', σa⟩, hia, rfl⟩ := mem_liftE_inv' hz
  simp only [Except.ok.injEq] at hi
  subst hi
  have hIa := fqb_I (fv_getMessageInfo (ct := σ.curThread) _) (qv_getMessageInfo' _) (sck_getMessageInfo' _)
    ⟨⟨hs, hq⟩, hb⟩ _ hia
  refine syscall_post (mF := midF σ.curThread info' cptr) (mE := midEV σ.curThread info' cptr)
    (I := fun s => (CQ σ.curThread s ∧ NQ σ.curThread s) ∧ BI σ.curThread s)
    (Q := fun s => CQ σ.curThread s ∧ BI σ.curThread s)
    (fun w hw => fqbe_I (fve_midF _ _ _) (qve_midF _ _ _) (scke_midF _ _ _) hIa w hw) ?_
    (fun a s has w hw => fqbe_I (fve_midEV _ _ _ a) (qve_midEV _ _ _ a) (scke_midEV _ _ _ a)
      (fqbe_I (fve_midF _ _ _) (qve_midF _ _ _) (scke_midF _ _ _) hIa _ has) w hw) ?_ ?_ y hy
  · intro f s hI v hv
    simp only [NonDet.when, Bool.false_eq_true, ↓reduceIte] at hv
    obtain rfl : v = ((), s) := hv
    exact ⟨hI.1.1, hI.2⟩
  · intro e s hI v hv
    simp only [NonDet.when, Bool.false_eq_true, ↓reduceIte] at hv
    obtain rfl : v = ((), s) := hv
    exact ⟨hI.1.1, hI.2⟩
  · intro a s b s' has hbs hI y hy
    have hout := midEV_out hbs
    refine post_bindE
      (R := fun s => (CQ σ.curThread s ∧ NQ σ.curThread s) ∧ BI σ.curThread s)
      (Q := fun s => CQ σ.curThread s ∧ BI σ.curThread s) ?_ (fun _ h => ⟨h.1.1, h.2⟩) ?_ y hy
    · unfold withoutPreemption
      exact post_liftE (Q := fun s => (CQ σ.curThread s ∧ NQ σ.curThread s) ∧ BI σ.curThread s) fun x hx =>
        ⟨⟨pq_setThreadState_run _ _ rfl s' x hI.1.1 hx, NQ.of_nV (nv_setThreadState _ _ s' x hx) hI.1.2⟩,
          bi_setThreadState hx hI.2⟩
    intro u s1 h1 y hy
    obtain ⟨⟨u', s1'⟩, h1', e1⟩ := mem_liftE_inv' h1
    simp only [Prod.mk.injEq] at e1
    obtain ⟨-, rfl⟩ := e1
    have hI1 : (CQ σ.curThread s1 ∧ NQ σ.curThread s1) ∧ BI σ.curThread s1 :=
      ⟨⟨pq_setThreadState_run _ _ rfl s' _ hI.1.1 h1', NQ.of_nV (nv_setThreadState _ _ s' _ h1') hI.1.2⟩,
        bi_setThreadState h1' hI.2⟩
    have hnr : NotRvm σ.curThread s1 := sts_restart_notRvm h1'
    have hP : ∀ z ∈ ((fl4PerformInvocationVF (Z := Unit) onCore remoteCur false false don b).run s1).1,
        CQ σ.curThread z.2 ∧ BI σ.curThread z.2 :=
      perf_firstBVF onCore remoteCur don b hout.1 hI1.1.1 hI1.1.2 hI1.2 hnr fun b0 e hw z hz => by
        have hA : MidPerfAt cptr σ b0 s1 := ⟨info', σa, a, s, s', hia, has, hout.2 b0 e, h1'⟩
        exact ⟨hW b0 s1 hA hw z hz, hWB b0 s1 hA hw hI1.2 z hz⟩
    refine post_bindE (R := fun s => CQ σ.curThread s ∧ BI σ.curThread s)
      (Q := fun s => CQ σ.curThread s ∧ BI σ.curThread s) hP (fun _ h => h) ?_ y hy
    intro r s2 h2 y hy
    have hs2 : CQ σ.curThread s2 ∧ BI σ.curThread s2 := hP (.ok r, s2) h2
    unfold withoutPreemption at hy
    refine post_liftE (Q := fun s => CQ σ.curThread s ∧ BI σ.curThread s) ?_ y hy
    refine pc_post ?_ hs2.1 hs2.2
    refine pcp_gts_bind _ fun ts _ => ?_
    split
    · refine pcp_bind (by pc_step) fun _ => ?_
      exact pcp_of (fun σ x hs hx => pq_setThreadState_run _ _ rfl σ x hs hx) (sck_setThreadState _ _)
    · pc_step

/-- **The first-phase spec fact at the extended handler**: from the dispatch state, every outcome of the first-phase
extended invocation satisfies `CtOK` (`CurInv`, or the current thread holds no SC). -/
theorem jMidChooseFactVF (onCore remoteCur : ObjRef → Bool) (rep don : Bool) (cptr : CapRef) (σ : State Unit)
    (hs : CQ σ.curThread σ) (hq : NQ σ.curThread σ) (hC : Sched.CurInv σ) (hI : Sched.Inv σ)
    (hW : JMidPerfHypQ don cptr σ) (hWB : JMidPerfHypB don cptr σ) :
    ∀ y ∈ ((fl4HandleInvocationVF (Z := Unit) onCore remoteCur rep false false don true cptr).run σ).1,
      CtOK y.2 := by
  intro y hy
  obtain ⟨h1, h2⟩ := midRunB_shellVF onCore remoteCur rep don cptr σ hs hq (bi_of hC hI) hW hWB y hy
  have e : y.2.curThread = σ.curThread := h1.1.1
  rw [← e] at h1 h2
  exact ctOK_of h1 h2

end

end Fl4Proofs.P3.MidRun
