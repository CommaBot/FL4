/-
P3 (line mmuAD, Stage 3, `VMidF` producer, plan part (i); spec only): **the first-phase non-blocking non-calling
extended invocation keeps `CQ`** (`midRunQ_shellVF`: XTopJointMidRunQ's `midRunQ_shell` for
`fl4HandleInvocationVF`).

* `pq_vcpuDetachF`, `pq_associateVcpuTcbF`: the VMEnter report to ANY thread keeps `CQ`: its only state write is
  `setThreadState t Running`, a runnable state (so no "`t ≠ ct`" is needed for SetTCB); every other step is a
  P3/SpecPPRQ `QK` step keeping `ct`'s state. Hence **`pq_performVcpuInvocationF_all`**.
* `kf_performFrameBatchVF`, `qv_performFrameBatchVF` (P3/VmMidFb).
* `pq_sendSignalVF`: the VM branch wakes a `runningVM` thread, hence not `ct` when `ct` is not `runningVM`; at the
  perform `ct` is `Restart` (`NotRvm`, from `setThreadState ct Restart`).
* The decode: `okr_decodeFirstV` (only `FirstInvV` invocations: no SetEPTRoot, no TCB / CNode invocation),
  `fve_decodeFirstV`, `qve_decodeFirstV`.
* `perf_firstQVF`, **`midRunQ_shellVF`**. The Untyped, IRQ handler set / clear and ASID control performs rest on the
  native premise [W] `JMidPerfHypQ` (XTopJointMidRunQ; the Untyped's VCPU initialisation after it writes no TCB and
  no queue): no new premise.

Named premise: [W] `JMidPerfHypQ`. New file.
-/
import Fl4Proofs.P3.VmMidQ
import Fl4Proofs.P3.VmMidFb
import Fl4Proofs.P3.VmFinDecode
open Classical

namespace Fl4Proofs.P3.MidRun
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.Vs

noncomputable section

set_option maxRecDepth 20000

/-! ## The VMEnter report keeps `CQ` -/

section
variable {ct : ObjRef}

theorem kf_of_keepSt {α : Type} {m : NonDet (State Unit) α} (h : KeepSt m) : KF ct m := fk_of_keepSt h

theorem kf_getTcbVcpu (t : ObjRef) : KF ct (getTcbVcpu (Z := Unit) t) := by
  unfold getTcbVcpu; exact dk_gets _

theorem kf_vmFullReply (t : ObjRef) : KF ct (vmFullReply (Z := Unit) t) := by
  unfold vmFullReply; exact dk_bind (kf_asUser _ _) fun _ => dk_pure _

theorem kf_lookupIpcBufferV (b : Bool) (t : ObjRef) : KF ct (lookupIpcBuffer (Z := Unit) b t) :=
  fun σ x hx => congrArg Prod.fst (fv_lookupIpcBuffer (ct := ct) b t σ x hx)

theorem pr_vmReportF (t : ObjRef) (b : Word) : PR ct (vmReportF (Z := Unit) t b) := by
  unfold vmReportF vmFaultIpNext
  repeat' (first
    | with_reducible exact pr_of_kf (dk_pure _)
    | with_reducible exact pr_of_kf (kf_getTcbVcpu _)
    | with_reducible exact pr_of_kf (kf_getVcpu _)
    | with_reducible exact pr_of_kf (kf_vmFullReply _)
    | with_reducible exact pr_of_kf (kf_lookupIpcBufferV _ _)
    | with_reducible exact pr_of_kf (kf_setMrs' _ _ _)
    | with_reducible exact pr_of_kf (kf_vcpuUpdate _ _)
    | with_reducible exact pr_of_kf (kf_asUser _ _)
    | with_reducible exact pr_setThreadState_run _ _ rfl
    | (with_reducible refine pr_bind ?_ fun _ => ?_)
    | split
    | dsimp only)

theorem pq_vmReportF (t : ObjRef) (b : Word) : PQ ct (vmReportF (Z := Unit) t b) :=
  fun σ x hs hx => ⟨pr_vmReportF t b σ x hs.1 hx, qk_vmReportF t b σ x hx hs.2⟩

theorem pq_vcpuUpdate (v : ObjRef) (g : VcpuState → VcpuState) : PQ ct (vcpuUpdate (Z := Unit) v g) :=
  pq_of (kf_vcpuUpdate v g) (qk_of_qv (qv_vcpuUpdate v g))

theorem pq_of_keepSt {α : Type} {m : NonDet (State Unit) α} (h : KeepSt m) : PQ ct m :=
  fun σ x hs hx => by rw [h σ x hx]; exact hs

theorem pq_gets {α : Type} (g : State Unit → α) : PQ ct (NonDet.gets g) :=
  pq_of (dk_gets _) (PPNQ.qk_gets _)

theorem pq_pure {α : Type} (a : α) : PQ ct (pure a : NonDet (State Unit) α) :=
  pq_of (dk_pure _) (PPNQ.qk_pure _)

theorem pq_when (P : Prop) [Decidable P] {m : NonDet (State Unit) Unit} (h : PQ ct m) : PQ ct (NonDet.when P m) := by
  unfold NonDet.when
  split
  · exact h
  · exact pq_of (dk_pure' _) (PPNQ.qk_pure' _)

theorem pq_getTcbVcpu (t : ObjRef) : PQ ct (getTcbVcpu (Z := Unit) t) := by
  unfold getTcbVcpu; exact pq_gets _

theorem pq_getThreadState (t : ObjRef) : PQ ct (getThreadState (Z := Unit) t) :=
  pq_of (by unfold getThreadState; exact kf_threadGet' _ _) (PPNQ.qk_getThreadState' _)

theorem pq_vcpuDetachF (t : ObjRef) : PQ ct (vcpuDetachF (Z := Unit) t) := by
  unfold vcpuDetachF
  refine pq_bind (pq_getTcbVcpu _) fun vo => ?_
  cases vo with
  | none => exact pq_pure _
  | some v =>
    exact pq_bind (pq_getThreadState _) fun _ => pq_bind (pq_when _ (pq_vmReportF _ _)) fun _ => pq_vcpuUpdate _ _

theorem pq_associateVcpuTcbF (v t : ObjRef) : PQ ct (associateVcpuTcbF (Z := Unit) v t) := by
  unfold associateVcpuTcbF
  refine pq_bind (pq_vcpuDetachF _) fun _ => ?_
  refine pq_bind (pq_of_keepSt (keepSt_getVcpu v)) fun st => ?_
  cases st.tcb with
  | none =>
    first
      | (with_reducible exact pq_vcpuUpdate _ _)
      | (with_reducible exact pq_bind (pq_pure _) fun _ => pq_vcpuUpdate _ _)
  | some old => with_reducible exact pq_bind (pq_vcpuDetachF _) fun _ => pq_vcpuUpdate _ _

/-- **Every VCPU invocation keeps `CQ`.** -/
theorem pq_performVcpuInvocationF_all (i : VcpuInvocation) : PQ ct (performVcpuInvocationF (Z := Unit) i) := by
  cases i with
  | setTcb v t =>
    unfold performVcpuInvocationF
    exact pq_bind (pq_associateVcpuTcbF _ _) fun _ => pq_pure _
  | _ => exact pq_performVcpuInvocationF _ trivial

/-! ## The frame batch -/

theorem kf_performFrameBatchVF (bi : Fl4FrameBatchInvocation) : KF ct (performFrameBatchVF bi) := by
  intro σ' x hx
  have k : ∀ {α : Type} {m : NonDet (State Unit) α}, KF ct m →
      Fl4Proofs.P3.SInv.IK (fun s => ctV ct s = ctV ct σ') m :=
    fun h s hs y hy => (h s y hy).trans hs
  refine Fl4Proofs.P3.SInvU.ik_performFrameBatchVF_w (P := fun s => ctV ct s = ctV ct σ') bi
    (fun _ _ _ _ => k (kf_capInsert _ _ _)) (fun _ => k (kf_performPageInvocation _))
    (fun _ _ => k (kf_archFinaliseCap' _ _)) (fun _ _ _ _ _ => k (kf_guestUnmap _ _ _ _ _))
    (fun _ => k (kf_emptySlot' _ _))
    (fun _ _ _ _ => k ?_) (fun _ _ _ => k (kf_setCap _ _)) (k (kf_flushAll _ _)) σ' rfl x hx
  unfold unmapPageUnflushed; kf_auto

set_option maxHeartbeats 4000000 in
theorem qv_performFrameBatchVF (bi : Fl4FrameBatchInvocation) : QV (performFrameBatchVF bi) := by
  intro σ' x hx
  have k : ∀ {α : Type} {m : NonDet (State Unit) α}, QV m →
      Fl4Proofs.P3.SInv.IK (fun s => qV s = qV σ') m :=
    fun h s hs y hy => (h s y hy).trans hs
  refine Fl4Proofs.P3.SInvU.ik_performFrameBatchVF_w (P := fun s => qV s = qV σ') bi
    (fun _ _ _ _ => k (qv_capInsert _ _ _)) (fun _ => k (qv_performPageInvocation _))
    (fun _ _ => k ?_) (fun _ _ _ _ _ => k (qv_guestUnmap _ _ _ _ _)) (fun _ => k ?_)
    (fun _ _ _ _ => k ?_) (fun _ _ _ => k (qv_setCap _ _)) (k (qv_flushAll _ _)) σ' rfl x hx
  · simp only [archFinaliseCap]; qv_auto2
  · unfold emptySlot; qv_auto2
  · unfold unmapPageUnflushed; qv_auto2

/-! ## `send_signal` -/

/-- `ct`'s TCB (if any) is not `runningVM`. -/
def NotRvm (ct : ObjRef) (σ : State Unit) : Prop :=
  ∀ x, σ.kheap ct = some (.tcb x) → x.tcbState ≠ .runningVM

theorem NotRvm.of_ctV {σ σ' : State Unit} (e : ctV ct σ' = ctV ct σ) (h : NotRvm ct σ) : NotRvm ct σ' := by
  intro x hx
  have e2 := congrArg Prod.snd e
  simp only [ctV] at e2
  rw [hx] at e2
  rcases hk : σ.kheap ct with _ | k
  · rw [hk] at e2; simp [tsV] at e2
  · rw [hk] at e2
    cases k <;> simp [tsV] at e2
    rw [e2.1]; exact h _ hk

theorem fv_vmSignalCompletes (onCore remoteCur : ObjRef → Bool) (t : ObjRef) :
    FV ct (vmSignalCompletes (Z := Unit) onCore remoteCur t) := by
  unfold vmSignalCompletes getTcbVcpu
  refine dk_bind (dk_gets _) fun vo => ?_
  cases vo with
  | none => exact dk_pure _
  | some v =>
    refine dk_bind (fk_of_keepSt (keepSt_getVcpu v)) fun _ => ?_
    refine dk_bind ?_ fun _ => dk_pure _
    unfold vmFullReply
    exact dk_bind (fv_asUser _ _) fun _ => dk_pure _

theorem qv_vmSignalCompletes (onCore remoteCur : ObjRef → Bool) (t : ObjRef) :
    QV (vmSignalCompletes (Z := Unit) onCore remoteCur t) := by
  unfold vmSignalCompletes getTcbVcpu
  refine dk_bind (dk_gets _) fun vo => ?_
  cases vo with
  | none => exact dk_pure _
  | some v =>
    refine dk_bind (qv_getVcpu v) fun _ => ?_
    refine dk_bind ?_ fun _ => dk_pure _
    unfold vmFullReply
    exact dk_bind (qv_asUser _ _) fun _ => dk_pure _

set_option maxHeartbeats 2000000 in
theorem pq_sendSignalVF (onCore remoteCur : ObjRef → Bool) (n : ObjRef) (b : Badge) :
    ∀ σ x, CQ ct σ → NQ ct σ → NotRvm ct σ → x ∈ (sendSignalVF (Z := Unit) onCore remoteCur n b σ).1 →
      CQ ct x.2 := by
  intro σ x hs hq hnr hx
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
    have eq' := qv_vmSignalCompletes onCore remoteCur tcb _ _ h3
    simp only [fV, Prod.mk.injEq] at ev
    have hs3 : CQ ct s3 := ⟨CtRs.of_ctV ev.1 hs.1, qk_of_qv (qv_vmSignalCompletes _ _ _) _ _ h3 hs.2⟩
    have hq3 : NQ ct s3 := NQ.of_nV ev.2 hq
    dsimp only at hx
    split at hx
    · next hc =>
      have hd : tcb ≠ ct := fun e => by
        subst e
        exact hnr _ (getTcb_some e0) hc.1
      refine (?_ : PQ ct _) s3 x hs3 hx
      refine pq_bind (pq_vmReportF _ _) fun _ => ?_
      refine pq_bind (pq_of (kf_maybeDonateSc' _ _) (qk_maybeDonateScQ _ _)) fun _ => ?_
      refine pq_bind (pq_gets _) fun _ => ?_
      refine pq_bind (pq_when _ (pq_of (kf_possibleSwitchTo' _) (PPNQ.qk_possibleSwitchTo hd))) fun _ => ?_
      refine pq_bind (pq_of (kf_getTcbObjRef' _ _) (PPNQ.qk_getTcbObjRef' _ _)) fun scOpt => ?_
      cases scOpt with
      | none => exact pq_of (dk_pure' _) (PPNQ.qk_pure' _)
      | some scp =>
        show PQ ct _
        unfold NonDet.maybeM
        dsimp only
        refine pq_bind (pq_of (kf_getScActive' _) (by unfold getScActive; exact PPNQ.qk_getsThe _)) fun _ => ?_
        refine pq_when _ ?_
        pq_step
    · exact pq_sendSignal n b s3 x hs3 hq3 hx
  all_goals exact pq_sendSignal n b _ x hs hq hx

/-! ## The first-phase decode -/

/-- The invocations a first-phase decode yields. -/
def FirstInvV : Fl4InvocationV → Prop
  | .base b => FirstInv b
  | .setEptRoot _ => False
  | _ => True

theorem okr_decodeFirstV (label : Data) (args : List Data) (ci : CapRef) (sl : CslotPtr) (cap : Cap)
    (ex : List (Cap × CslotPtr)) (buf : Option ObjRef) (σ s : State Unit) (i : Fl4InvocationV)
    (h : ((.ok i, s) : Except SyscallError Fl4InvocationV × State Unit) ∈
      ((fl4DecodeInvocationV (Z := Unit) true label args ci sl cap ex buf).run σ).1) : FirstInvV i := by
  cases i with
  | base b =>
    have h' := Fl4Proofs.P3.VmFin.fl4DecodeInvocationV_base true label args ci sl cap ex buf σ s b h
    exact okAll_decodeFirst label args ci sl cap ex buf σ _ h' b rfl
  | vcpu _ => trivial
  | ept _ => trivial
  | setEptRoot r =>
    have vm : ∀ {α : Type} (f : α → Fl4InvocationV) (_ : ∀ a, f a ≠ .setEptRoot r) (m : SEMonad Unit α),
        ((.ok (.setEptRoot r), s) : Except SyscallError Fl4InvocationV × State Unit) ∉ ((NonDetE.liftME f m).run σ).1 :=
      fun f hf m hm => (Fl4Proofs.P3.VmFin.okr_liftME (P := fun x => x ≠ .setEptRoot r) (m := m) fun _ a _ _ => hf a) σ _ s hm rfl
    have thr : ∀ e : SyscallError, ((.ok (.setEptRoot r), s) : Except SyscallError Fl4InvocationV × State Unit) ∉
        ((NonDetE.throwError e : SEMonad Unit Fl4InvocationV).run σ).1 :=
      fun e hm => (Fl4Proofs.P3.VmFin.okr_throw (P := fun _ => False) e) σ _ s hm
    unfold fl4DecodeInvocationV at h
    dsimp only at h
    split at h
    · exact absurd h (vm _ (fun _ => by simp) _)
    · exact absurd h (vm _ (fun _ => by simp) _)
    · split at h
      · exact absurd h (vm _ (fun _ => by simp) _)
      split at h
      · exact absurd h (thr _)
      split at h
      · have e := Set.mem_singleton_iff.1 h; simp at e
      · exact absurd h (vm _ (fun _ => by simp) _)
    · split at h
      · exact absurd h (vm _ (fun _ => by simp) _)
      · exact absurd h (vm _ (fun _ => by simp) _)
    · split at h
      · next hc => exact absurd rfl hc.1
      · exact absurd h (vm _ (fun _ => by simp) _)
    · split at h
      · exact absurd h (thr _)
      · exact absurd h (vm _ (fun _ => by simp) _)
    · exact absurd h (vm _ (fun _ => by simp) _)

/-! ### The VM decoders read only -/

theorem fke_of_id {β ε α : Type} {f : State Unit → β} {m : NonDetE (State Unit) ε α}
    (h : FKE (fun σ : State Unit => σ) m) : FKE f m := fun σ x hx => congrArg f (h σ x hx)

theorem rd_getVcpu (v : ObjRef) : FK (fun σ : State Unit => σ) (getVcpu (Z := Unit) v) :=
  fk_of_keepSt (keepSt_getVcpu v)

theorem rd_getEpt (p : ObjRef) : FK (fun σ : State Unit => σ) (getEpt (Z := Unit) p) := fk_of_keepSt (keepSt_getEpt p)

theorem rd_getAsidPool (p : ObjRef) : FK (fun σ : State Unit => σ) (getAsidPool (Z := Unit) p) := by
  unfold getAsidPool; dk_auto0

theorem rd_isFinalCap (c : Cap) : FK (fun σ : State Unit => σ) (isFinalCap (Z := Unit) c) := by
  unfold isFinalCap; exact dk_gets _

theorem rd_eptCapRoot (c : Cap) : FKE (fun σ : State Unit => σ) (eptCapRoot (Z := Unit) c) := by
  unfold eptCapRoot
  split
  · exact dke_bind (dke_handleE (fk_of_keepSt (keepSt_findGuestRoot _)) fun _ => dke_throw _) fun _ =>
      dke_bind (dke_whenE _ (dke_throw _)) fun _ => dke_returnOk _
  · exact dke_throw _

theorem rd_guestSlot (r : ObjRef) (g : Word) (l : Nat) : FKE (fun σ : State Unit => σ) (guestSlot (Z := Unit) r g l) := by
  unfold guestSlot
  exact dke_handleE (fk_of_keepSt (keepSt_guestLookupSlot _ _ _)) fun _ => dke_throw _

theorem rd_decodeVcpuInvocation (label : Data) (args : List Data) (v : ObjRef) (ex : List (Cap × CslotPtr)) :
    FKE (fun σ : State Unit => σ) (decodeVcpuInvocation (Z := Unit) label args v ex) := by
  unfold decodeVcpuInvocation
  repeat' (first | exact rd_getVcpu _ | dk_step0)

theorem rd_decodeEptInvocation (label : Data) (args : List Data) (sl : CslotPtr) (c : ArchCap)
    (ex : List (Cap × CslotPtr)) : FKE (fun σ : State Unit => σ) (decodeEptInvocation (Z := Unit) label args sl c ex) := by
  unfold decodeEptInvocation
  repeat' (first | exact rd_getEpt _ | exact rd_isFinalCap _ | exact rd_eptCapRoot _ | exact rd_guestSlot _ _ _ | dk_step0)

theorem rd_decodePageMapEpt (args : List Data) (sl : CslotPtr) (c : ArchCap) (ex : List (Cap × CslotPtr)) :
    FKE (fun σ : State Unit => σ) (decodePageMapEpt (Z := Unit) args sl c ex) := by
  unfold decodePageMapEpt
  repeat' (first | exact rd_getEpt _ | exact rd_eptCapRoot _ | exact rd_guestSlot _ _ _ | dk_step0)

theorem rd_decodeEptAsidPoolAssign (p : ObjRef) (b : Asid) (x : CslotPtr) :
    FKE (fun σ : State Unit => σ) (decodeEptAsidPoolAssign (Z := Unit) p b x) := by
  unfold decodeEptAsidPoolAssign selectExt
  repeat' (first | exact rd_getAsidPool _ | dk_step0)

/-- The first-phase extended decode keeps what the first-phase native decode keeps. -/
theorem fke_decodeFirstV {β : Type} {f : State Unit → β} (label : Data) (args : List Data) (ci : CapRef)
    (sl : CslotPtr) (cap : Cap) (ex : List (Cap × CslotPtr)) (buf : Option ObjRef)
    (hb : FKE f (fl4DecodeInvocation (Z := Unit) true label args ci sl cap ex buf)) :
    FKE f (fl4DecodeInvocationV (Z := Unit) true label args ci sl cap ex buf) := by
  have hb' : FKE f (NonDetE.liftME Fl4InvocationV.base
      (fl4DecodeInvocation (Z := Unit) true label args ci sl cap ex buf)) := dke_liftME _ hb
  unfold fl4DecodeInvocationV
  dsimp only
  split
  · exact dke_liftME _ (fke_of_id (rd_decodeVcpuInvocation _ _ _ _))
  · exact dke_liftME _ (fke_of_id (rd_decodeEptInvocation _ _ _ _ _))
  · refine dke_ite _ (dke_liftME _ (fke_of_id (rd_decodePageMapEpt _ _ _ _))) ?_
    exact dke_ite _ (dke_throw _) (dke_ite _ (dke_returnOk _) hb')
  · exact dke_ite _ (dke_liftME _ (fke_of_id (rd_decodeEptAsidPoolAssign _ _ _))) hb'
  · rw [if_neg (fun h => h.1 rfl)]; exact hb'
  · exact dke_ite _ (dke_throw _) hb'
  · exact hb'

/-- The first-phase decode phase of the extended invocation. -/
def midEV (thread : ObjRef) (info : MessageInfo) (cptr : CapRef) :
    CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef → SEMonad Unit Fl4InvocationV :=
  fun (slot, cap, extracaps, buffer) => do
    let args ← NonDetE.liftE <| getMrs thread buffer info
    fl4DecodeInvocationV true info.miLabel args cptr slot cap extracaps buffer

theorem fve_midEV (t : ObjRef) (info : MessageInfo) (cptr : CapRef) (a) : FVE ct (midEV t info cptr a) := by
  obtain ⟨sl, cap, ex, buf⟩ := a
  unfold midEV
  exact dke_bind (dke_liftE (fv_getMrs _ _ _)) fun _ => fke_decodeFirstV _ _ _ _ _ _ _ (fve_decodeFirst _ _ _ _ _ _ _)

theorem qve_midEV (t : ObjRef) (info : MessageInfo) (cptr : CapRef) (a) : QVE (midEV t info cptr a) := by
  obtain ⟨sl, cap, ex, buf⟩ := a
  unfold midEV
  exact dke_bind (dke_liftE (qv_getMrs _ _ _)) fun _ => fke_decodeFirstV _ _ _ _ _ _ _ (qve_decodeFirst _ _ _ _ _ _ _)

/-- An outcome of the extended decode phase: `FirstInvV`, and a `.base` one is an outcome of the native phase. -/
theorem midEV_out {t : ObjRef} {info : MessageInfo} {cptr : CapRef} {a} {σ s : State Unit} {i : Fl4InvocationV}
    (h : ((.ok i, s) : Except SyscallError _ × State Unit) ∈ ((midEV t info cptr a).run σ).1) :
    FirstInvV i ∧ ∀ b, i = .base b →
      ((.ok b, s) : Except SyscallError _ × State Unit) ∈ ((midE t info cptr a).run σ).1 := by
  obtain ⟨sl, cap, ex, buf⟩ := a
  unfold midEV at h
  obtain ⟨z, hz, ⟨args, ha, h⟩ | ⟨e, he, h'⟩⟩ := mem_bindE_inv' h
  swap
  · obtain ⟨w, -, rfl⟩ := mem_liftE_inv' hz; cases he
  refine ⟨okr_decodeFirstV _ _ _ _ _ _ _ _ _ _ h, fun b e => ?_⟩
  subst e
  have hn := Fl4Proofs.P3.VmFin.fl4DecodeInvocationV_base _ _ _ _ _ _ _ _ _ _ _ h
  unfold midE
  rw [ExceptT.run_bind]
  refine ⟨z, hz, ?_⟩
  obtain ⟨r, s'⟩ := z
  simp only at ha
  subst ha
  exact hn

/-! ## The perform -/

/-- **The perform of a first-phase extended invocation keeps `CQ`**, `ct` not `runningVM`; the `PerfW` ones by
`hW`. -/
theorem perf_firstQVF (onCore remoteCur : ObjRef → Bool) (don : Bool) (inv : Fl4InvocationV) (hf : FirstInvV inv)
    {σ : State Unit} (hs : CQ ct σ) (hq : NQ ct σ) (hnr : NotRvm ct σ)
    (hW : ∀ b, inv = .base b → PerfW b →
      ∀ y ∈ ((fl4PerformInvocation (Z := Unit) false false don b).run σ).1, CQ ct y.2) :
    ∀ y ∈ ((fl4PerformInvocationVF (Z := Unit) onCore remoteCur false false don inv).run σ).1, CQ ct y.2 := by
  cases inv with
  | vcpu i =>
    simp only [fl4PerformInvocationVF]
    exact post_liftE (pq_post (pq_performVcpuInvocationF_all i) hs)
  | ept i =>
    simp only [fl4PerformInvocationVF]
    exact post_liftE (pq_post (pq_bind (pq_performEptInvocation i) fun _ => pq_pure _) hs)
  | setEptRoot _ => exact absurd hf id
  | base b =>
    have gen : ¬ PerfW b → ∀ y ∈ ((fl4PerformInvocation (Z := Unit) false false don b).run σ).1, CQ ct y.2 :=
      fun h => perf_firstQ don b hf h hs hq
    have nat : ∀ y ∈ ((fl4PerformInvocation (Z := Unit) false false don b).run σ).1, CQ ct y.2 := by
      by_cases h : PerfW b
      · exact hW b rfl h
      · exact gen h
    cases b
    case invokeUntyped i =>
      intro y hy
      simp only [fl4PerformInvocationVF] at hy
      unfold fl4InvokeUntypedV at hy
      have nat' : ∀ z ∈ ((fl4InvokeUntyped (Z := Unit) i).run σ).1, CQ ct z.2 := by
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
            : PMonad Unit Unit).run σ).1, CQ ct z.2 := by
        refine post_bindE (R := CQ ct) (Q := CQ ct) nat' (fun _ h => h) (fun _ s' h z hz => ?_)
        have h' : CQ ct s' := nat' _ h
        cases i with
        | retype _ _ _ retypeBase newType objSz slots _ =>
          refine post_liftE (pq_post (pq_when _ ?_) h') z hz
          refine pq_of (dk_mapMx (fun v => ?_) _) (PPNQ.qk_mapMx (fun v => ?_) _)
          · unfold setVcpu; exact kf_setArchObj _ _
          · unfold setVcpu; exact PPNQ.qk_setObject' _ _
      refine post_bindE (R := CQ ct) (Q := CQ ct) hV (fun _ h => h) (fun _ s' h z hz => ?_) y hy
      rw [NonDetE.returnOk, ExceptT.run_pure] at hz
      rw [Set.mem_singleton_iff.1 hz]; exact hV _ h
    case invokeNotification ep badge =>
      simp only [fl4PerformInvocationVF, withoutPreemption]
      have h1 := post_liftE (ε := Unit) (fun x hx => pq_sendSignalVF onCore remoteCur ep badge σ x hs hq hnr hx)
      refine post_bindE (R := CQ ct) h1 (fun _ h => h) fun _ s' hm y hy => ?_
      rw [NonDetE.returnOk, ExceptT.run_pure] at hy
      rw [Set.mem_singleton_iff.1 hy]
      exact h1 _ hm
    case invokeTCB _ => exact absurd hf id
    case invokeCNode _ => exact absurd hf id
    case invokeArchObject i =>
      cases i with
      | frameBatch bi =>
        simp only [fl4PerformInvocationVF]
        exact pqe_post (Fl4Proofs.P3.Vs.dke_liftE (kf_performFrameBatchVF bi))
          (Fl4Proofs.P3.Vs.dke_liftE (qv_performFrameBatchVF bi)) hs
      | _ => simp only [fl4PerformInvocationVF]; exact nat
    all_goals (simp only [fl4PerformInvocationVF]; exact nat)

/-! ## The shell -/

theorem sts_restart_notRvm {t : ObjRef} {σ : State Unit} {x : Unit × State Unit}
    (hx : x ∈ (setThreadState (Z := Unit) t .restart σ).1) : NotRvm t x.2 := by
  unfold setThreadState at hx
  obtain ⟨u, hu, hx'⟩ := hx
  obtain ⟨x0, -, hu2⟩ := SInv.mem_threadSet hu
  have hk : x.2.kheap t = some (.tcb { x0 with tcbState := .restart }) :=
    SInv.setThreadStateAct_kheap t (P := fun k => k t = some (.tcb { x0 with tcbState := .restart })) u.2
      (by rw [hu2]; simp) x hx'
  intro y hy
  rw [hk] at hy
  cases hy
  simp

end

set_option maxHeartbeats 1000000 in
/-- **The extended shell with `CQ`**: from `CQ ∧ NQ` at the entry, every outcome of the first-phase non-blocking
non-calling extended invocation is `CQ`. -/
theorem midRunQ_shellVF (onCore remoteCur : ObjRef → Bool) (rep don : Bool) (cptr : CapRef) (σ : State Unit)
    (hs : CQ σ.curThread σ) (hq : NQ σ.curThread σ) (hW : JMidPerfHypQ don cptr σ) :
    ∀ y ∈ ((fl4HandleInvocationVF (Z := Unit) onCore remoteCur rep false false don true cptr).run σ).1,
      CQ σ.curThread y.2 := by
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
  have hIa := fq_I (fv_getMessageInfo (ct := σ.curThread) _) (qv_getMessageInfo' _) ⟨hs, hq⟩ _ hia
  refine syscall_post (mF := midF σ.curThread info' cptr) (mE := midEV σ.curThread info' cptr)
    (I := fun s => CQ σ.curThread s ∧ NQ σ.curThread s) (Q := CQ σ.curThread)
    (fun w hw => fq_I (fve_midF _ _ _) (qve_midF _ _ _) hIa w hw) ?_
    (fun a s has w hw => fq_I (fve_midEV _ _ _ a) (qve_midEV _ _ _ a)
      (fq_I (fve_midF _ _ _) (qve_midF _ _ _) hIa _ has) w hw) ?_ ?_ y hy
  · intro f s hI v hv
    simp only [NonDet.when, Bool.false_eq_true, ↓reduceIte] at hv
    obtain rfl : v = ((), s) := hv
    exact hI.1
  · intro e s hI v hv
    simp only [NonDet.when, Bool.false_eq_true, ↓reduceIte] at hv
    obtain rfl : v = ((), s) := hv
    exact hI.1
  · intro a s b s' has hbs hI y hy
    have hout := midEV_out hbs
    refine post_bindE
      (R := fun s => CQ σ.curThread s ∧ NQ σ.curThread s ∧ NotRvm σ.curThread s ∧
        ((), s) ∈ (setThreadState (Z := Unit) σ.curThread .restart s').1) ?_ (fun _ h => h.1) ?_ y hy
    · unfold withoutPreemption
      refine post_liftE (Q := fun s => CQ σ.curThread s ∧ NQ σ.curThread s ∧ NotRvm σ.curThread s ∧
        ((), s) ∈ (setThreadState (Z := Unit) σ.curThread .restart s').1) fun x hx => ?_
      exact ⟨pq_setThreadState_run _ _ rfl s' x hI.1 hx, NQ.of_nV (nv_setThreadState _ _ s' x hx) hI.2,
        sts_restart_notRvm hx, hx⟩
    intro u s1 h1 y hy
    obtain ⟨⟨u', s1'⟩, h1', e1⟩ := mem_liftE_inv' h1
    simp only [Prod.mk.injEq] at e1
    obtain ⟨-, rfl⟩ := e1
    have hI1 : CQ σ.curThread s1 ∧ NQ σ.curThread s1 :=
      ⟨pq_setThreadState_run _ _ rfl s' _ hI.1 h1', NQ.of_nV (nv_setThreadState _ _ s' _ h1') hI.2⟩
    have hnr : NotRvm σ.curThread s1 := sts_restart_notRvm h1'
    have hP : ∀ y ∈ ((fl4PerformInvocationVF (Z := Unit) onCore remoteCur false false don b).run s1).1,
        CQ σ.curThread y.2 :=
      perf_firstQVF onCore remoteCur don b hout.1 hI1.1 hI1.2 hnr fun b0 e hw =>
        hW b0 s1 ⟨info', σa, a, s, s', hia, has, hout.2 b0 e, h1'⟩ hw
    refine post_bindE (R := CQ σ.curThread) hP (fun _ h => h) ?_ y hy
    intro r s2 h2 y hy
    have hs2 : CQ σ.curThread s2 := hP (.ok r, s2) h2
    unfold withoutPreemption at hy
    refine post_liftE (pq_post ?_ hs2) y hy
    refine pq_gts_bind _ fun ts _ => ?_
    split
    · refine pq_bind (pq_of (dk_pure _) (PPNQ.qk_pure _)) fun _ => ?_
      exact pq_setThreadState_run _ _ rfl
    · exact pq_of (dk_pure _) (PPNQ.qk_pure _)

end

end Fl4Proofs.P3.MidRun
