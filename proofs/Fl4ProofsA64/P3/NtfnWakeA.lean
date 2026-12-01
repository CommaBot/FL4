/-
P3 (aarch64, A64-P3-IPC gen 3): **`send_signal` wakes a thread**, refining `Fl4SpecA64.sendSignal` (`Z = Unit`)
over the scheduler interface `SchedHypsA` / `SchedOpsA` (`P3/SchedOpsA`); x86 `P3/NtfnSched`'s wake-up and
`P3/NtfnWake`, ported (FL4's AArch64 `send_signal`, `set_thread_state`, `ntfn_dequeue` are the x86 text):

* `set_thread_state_running`, `wake_refines`: the wake-up of a TCB in no notification queue (state word, then
  `schedule_tcb`; the badge register `X0`; then the scheduler tail `rustWakeTail` ↔ `specWakeTail`);
* `send_signal_waiting`: on a waiting notification, the first waiter is dequeued (the notification becomes idle if
  it was the last), set running, gets the badge, then the scheduler tail;
* `send_signal_idle_bound_recv`: on an idle notification whose bound TCB is blocked on a receive, its IPC is
  cancelled (`SchedOpsA.cancelIpc`), then the same wake-up.

From states related by `NtfnStateRel` and `SR`, the spec does not fail and every FL4 outcome is related
(`NtfnStateRel ∧ SR`) to one of the spec's. Case hypotheses only (`hw` / `hidle` / `hb` / `hrb`), the placement
`NPlaced`, and the interface; no named premise.

(gen 7, ruling item 3) The woken thread is on the current core (`hon`, at the entry state: `SchedOpsA.wakeTail`'s
local-core precondition, carried to the tail by the law `SchedOpsA.coreKeep`).

(gen 8, ruling Q1) The donation clause `DL s n` (`SchedOpsA`'s `donLocal`) is taken at the entry state (`hdl` of
`send_signal_waiting` / `send_signal_idle_bound_recv`) and carried to `wakeTail` by one `SchedOpsA.donLocalKeep` in
`wake_after_state`: the notification's SC word is kept (`nsc_word`: `NtfnRel1.sc` at both ends) because the spec keeps
its SC pointer on the way (`NScK`: the dequeue, the TCB writes, `set_thread_state_act`, and `cancel_ipc` of the bound
receiver, `cancelIpc_recv_nscK`, every outcome of which writes only the TCB, the endpoint and the reply: `NKeep`).

Kernel cost: the wake-up is split at the spec state `set_thread_state` leaves (`wake_spine` / `wake_from_state` /
`wake_after_state`): checked as one term, the composite proof's kernel check ran away in memory (> 20 GiB; the
`stsAct` state names `specPtr t`); each part checks in a few GiB.
-/
import Fl4ProofsA64.P3.SchedOpsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Notif
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

/-- The spec's wake-up after the state and the badge register (stated for any object names). -/
theorem specWake_eq {σ : Fl4SpecA64.State Unit} {t n : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap t = some (.tcb x)) (badge : Fl4SpecA64.Word) :
    specWake t n badge σ = specWakeTail t n (updK (stsAct (updK σ t (.tcb { x with tcbState := .running })) t) t
      (.tcb (setReg { x with tcbState := .running } Fl4SpecA64.badge_register badge))) := by
  have hk2 : (stsAct (updK σ t (.tcb { x with tcbState := .running })) t).kheap t =
      some (.tcb { x with tcbState := .running }) := by
    rw [stsAct_kheap, updK_kheap, Function.update_self]
  unfold specWake
  rw [nd_bind_one (setThreadState_eq _ hk), nd_bind_one (asUser_setRegister_eq _ _ hk2)]

/-! ## (gen 8) The notifications' SC pointers along the spec's steps (the donation clause) -/

section NSc
open Fl4SpecA64

/-- (gen 8) Every notification of `σ` is one of `σ'`, with the same SC pointer. -/
def NScK (σ σ' : State Unit) : Prop :=
  ∀ p z, σ.kheap p = some (.notification z) → ∃ z', σ'.kheap p = some (.notification z') ∧ z'.ntfnSc = z.ntfnSc

theorem NScK.refl (σ : State Unit) : NScK σ σ := fun _ z h => ⟨z, h, rfl⟩

theorem NScK.trans {σ1 σ2 σ3 : State Unit} (h1 : NScK σ1 σ2) (h2 : NScK σ2 σ3) : NScK σ1 σ3 := fun p z h => by
  obtain ⟨z2, h2', e2⟩ := h1 p z h
  obtain ⟨z3, h3, e3⟩ := h2 p z2 h2'
  exact ⟨z3, h3, e3.trans e2⟩

theorem NScK.of_kheap {σ σ' : State Unit} (h : σ'.kheap = σ.kheap) : NScK σ σ' := fun _ z hp => ⟨z, h ▸ hp, rfl⟩

/-- Writing over an object that is not a notification. -/
theorem NScK.upd {σ : State Unit} {p : ObjRef} (hp : ∀ z, σ.kheap p ≠ some (.notification z)) (o : KernelObject) :
    NScK σ (updK σ p o) := fun q z hq => by
  have hqp : q ≠ p := fun e => hp z (e ▸ hq)
  exact ⟨z, by rw [updK_kheap, Function.update_of_ne hqp, hq], rfl⟩

/-- Replacing a notification by one with the same SC pointer. -/
theorem NScK.updN {σ : State Unit} {p : ObjRef} {x : Notification} (hp : σ.kheap p = some (.notification x))
    (y : Notification) (hy : y.ntfnSc = x.ntfnSc) : NScK σ (updK σ p (.notification y)) := fun q z hq => by
  by_cases e : q = p
  · subst e
    rw [hp] at hq; cases hq
    exact ⟨y, by rw [updK_kheap, Function.update_self], hy⟩
  · exact ⟨z, by rw [updK_kheap, Function.update_of_ne e, hq], rfl⟩

/-- (gen 8) Every outcome of `m` keeps `NScK`. -/
def NKeep {α : Type} (m : SMonad Unit α) : Prop := ∀ σ r, r ∈ (m σ).1 → NScK σ r.2

theorem nk_bind {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (hm : NKeep m)
    (hf : ∀ a, NKeep (f a)) : NKeep (m >>= f) := fun σ r hr => by
  rw [nd_bind_apply'] at hr
  obtain ⟨x, hx, hr⟩ := hr
  exact (hm σ x hx).trans (hf x.1 x.2 r hr)

theorem nk_pure {α : Type} (a : α) : NKeep (pure a : SMonad Unit α) := fun σ r hr => by
  have e : r = (a, σ) := hr
  rw [e]; exact NScK.refl σ

theorem nk_fail {α : Type} : NKeep (Fl4Spec.NonDet.fail : SMonad Unit α) := fun _ _ hr => hr.elim

theorem nk_assert (P : Prop) : NKeep (Fl4Spec.NonDet.assert P : SMonad Unit Unit) := fun σ r hr => by
  have e : P ∧ r = ((), σ) := hr
  rw [e.2]; exact NScK.refl σ

theorem nk_getsThe {α : Type} (f : State Unit → Option α) : NKeep (Fl4Spec.NonDet.getsThe f) := fun σ r hr => by
  have h : r ∈ (Fl4Spec.NonDet.assertOpt (f σ) σ).1 := hr
  cases e : f σ with
  | none => rw [e] at h; exact h.elim
  | some a =>
    rw [e] at h
    have e' : r = (a, σ) := h
    rw [e']; exact NScK.refl σ

theorem nk_getSimpleKo {α : Type} [Nonempty α] (C : α → KernelObject) (p : ObjRef) :
    NKeep (getSimpleKo (Z := Unit) C p) := by
  unfold getSimpleKo
  refine nk_bind (nk_getsThe _) fun k => nk_bind (nk_assert _) fun _ => ?_
  split
  · exact nk_pure _
  · exact nk_fail

/-- `set_object` never writes over a notification unless it writes one (`aType` checked). -/
theorem nk_setObject {p : ObjRef} {o : KernelObject} (ho : aType o ≠ .aNTFN) :
    NKeep (setObject (Z := Unit) p o) := fun σ r hr => by
  cases hk : σ.kheap p with
  | none =>
    unfold setObject at hr
    rw [nd_bind_apply'] at hr
    obtain ⟨x, hx, -⟩ := hr
    have h : x ∈ (Fl4Spec.NonDet.assertOpt (σ.kheap p) σ).1 := hx
    rw [hk] at h; exact h.elim
  | some k =>
    by_cases ht : aType k = aType o
    · rw [setObject_eq hk ht] at hr
      have e : r = ((), updK σ p o) := hr
      rw [e]
      refine NScK.upd (fun z hz => ho ?_) o
      rw [hk] at hz; cases hz; exact ht.symm
    · unfold setObject at hr
      rw [nd_bind_apply', getObject_eq hk] at hr
      obtain ⟨x, hx, hr⟩ := hr
      have e : x = (k, σ) := hx
      subst e
      rw [nd_bind_apply'] at hr
      obtain ⟨y, hy, -⟩ := hr
      have hy' : aType k = aType o ∧ y = ((), σ) := hy
      exact absurd hy'.1 ht

theorem nk_setSimpleKo {α : Type} [Nonempty α] (C : α → KernelObject) (p : ObjRef) (v : α)
    (hC : aType (C v) ≠ .aNTFN) : NKeep (setSimpleKo (Z := Unit) C p v) := by
  unfold setSimpleKo
  exact nk_bind (nk_getsThe _) fun _ => nk_bind (nk_assert _) fun _ =>
    nk_bind (nk_assert _) fun _ => nk_setObject hC

theorem nk_threadSet (f : Tcb → Tcb) (t : ObjRef) : NKeep (threadSet (Z := Unit) f t) := by
  unfold threadSet
  exact nk_bind (nk_getsThe _) fun _ => nk_setObject (by simp [aType])

theorem nk_threadGet {γ : Type} (f : Tcb → γ) (t : ObjRef) : NKeep (threadGet (Z := Unit) f t) := by
  unfold threadGet
  exact nk_bind (nk_getsThe _) fun _ => nk_pure _

theorem nk_setThreadState (t : ObjRef) (ts : ThreadState) : NKeep (setThreadState (Z := Unit) t ts) := by
  unfold setThreadState
  refine nk_bind (nk_threadSet _ _) fun _ σ r hr => ?_
  rw [setThreadStateAct_eq] at hr
  have e : r = ((), stsAct σ t) := hr
  rw [e]; exact NScK.of_kheap (stsAct_kheap σ t)

theorem nk_tcbEpDequeue (t e : ObjRef) : NKeep (tcbEpDequeue (Z := Unit) t e) := by
  unfold tcbEpDequeue
  exact nk_bind (nk_getSimpleKo _ _) fun _ => nk_bind (nk_pure _) fun _ =>
    nk_bind (nk_assert _) fun _ => nk_bind (nk_pure _) fun _ => nk_bind (nk_pure _) fun _ =>
      nk_setSimpleKo _ _ _ (by simp [aType])

theorem nk_replyUnlinkTcb (t r : ObjRef) : NKeep (replyUnlinkTcb (Z := Unit) t r) := by
  unfold replyUnlinkTcb
  exact nk_bind (nk_getSimpleKo _ _) fun _ => nk_bind (nk_assert _) fun _ =>
    nk_bind (nk_threadGet _ _) fun _ => nk_bind (nk_assert _) fun _ =>
      nk_bind (nk_bind (nk_getSimpleKo _ _) fun _ => nk_setSimpleKo _ _ _ (by simp [aType])) fun _ =>
        nk_setThreadState _ _

theorem nk_blockedCancelIpc (ts : ThreadState) (t : ObjRef) (ro : Option ObjRef) :
    NKeep (blockedCancelIpc (Z := Unit) ts t ro) := by
  cases ro with
  | none =>
    unfold blockedCancelIpc
    first
      | exact nk_bind (nk_getsThe _) fun _ => nk_bind (nk_tcbEpDequeue _ _) fun _ => nk_setThreadState _ _
      | exact nk_bind (nk_getsThe _) fun _ => nk_bind (nk_tcbEpDequeue _ _) fun _ =>
          nk_bind (nk_pure _) fun _ => nk_setThreadState _ _
  | some r =>
    unfold blockedCancelIpc
    exact nk_bind (nk_getsThe _) fun _ => nk_bind (nk_tcbEpDequeue _ _) fun _ =>
      nk_bind (nk_replyUnlinkTcb _ _) fun _ => nk_setThreadState _ _

/-- (gen 8) **`cancel_ipc` of a receiver keeps every notification and its SC pointer** (it writes the TCB, the
endpoint and the reply only). -/
theorem cancelIpc_recv_nscK {σ σ' : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hrb : receiveBlocked x.tcbState = true) (hc : cancelIpc (Z := Unit) t σ = ({((), σ')}, False)) : NScK σ σ' := by
  obtain ⟨e, ro, d, hst⟩ : ∃ e ro d, x.tcbState = .blockedOnReceive e ro d := by
    generalize x.tcbState = ts at hrb ⊢
    cases ts <;> first | exact ⟨_, _, _, rfl⟩ | simp [receiveBlocked] at hrb
  have h1 : cancelIpc (Z := Unit) t σ =
      blockedCancelIpc (Z := Unit) x.tcbState t ro (updK σ t (.tcb { x with tcbFault := none })) := by
    unfold cancelIpc
    rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk), hst]
  have hmem : ((), σ') ∈ (cancelIpc (Z := Unit) t σ).1 := by rw [hc]; rfl
  rw [h1] at hmem
  exact (NScK.upd (fun z h => by rw [hk] at h; cases h) _).trans (nk_blockedCancelIpc _ _ _ _ _ hmem)

end NSc

theorem optRef_inj {a b : U64} (h : optRef a = optRef b) : a = b := by
  by_cases ha : a = 0#u64 <;> by_cases hb : b = 0#u64
  · rw [ha, hb]
  · simp [optRef, ha, hb] at h
  · simp [optRef, ha, hb] at h
  · simp only [optRef, ha, hb, ↓reduceIte, Option.some.injEq] at h
    exact specPtr_inj h

/-- (gen 8) **The notification's SC word is kept** between two related states whose spec states agree on its SC
pointer (`NtfnRel1.sc` at both ends). -/
theorem nsc_word {N T : Set U64} {m m' : U64 → U64} {σ σ' : Fl4SpecA64.State Unit} (hR : NtfnStateRel N T m σ)
    (hR' : NtfnStateRel N T m' σ') {n : U64} (hn : n ∈ N) (hK : NScK σ σ') : m' (nScA n) = m (nScA n) := by
  obtain ⟨x, hx, hr⟩ := hR.ntfn n hn
  obtain ⟨x', hx', hr'⟩ := hR'.ntfn n hn
  obtain ⟨z', hz', e⟩ := hK _ _ hx
  rw [hx'] at hz'; cases hz'
  have h := hr'.sc
  rw [e, hr.sc] at h
  exact optRef_inj h.symm

section Wake
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {N T : Set U64}
  {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}

/-- (gen 5) The state word of a TCB in no notification queue, set to a state blocked on no notification (`code`),
for a step that blocks no thread: related, and `SR` kept. -/
theorem set_thread_state_ntfn (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hP : NPlaced T N) (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ n ∈ N, ∀ z, σ.kheap (specPtr n) = some (.notification z) → (specPtr t) ∉ z.ntfnObj.ntfnQueue)
    (ts : Fl4SpecA64.ThreadState) (hts : ∀ n, ts ≠ .blockedOnNotification n) (code : U64)
    (hcode : code.val = tsCode ts) (hNB : Endp.NoBlockE σ (updK σ (specPtr t) (.tcb { x with tcbState := ts }))) :
    sched.set_thread_state st s t code ⦃ s' =>
      NtfnStateRel N T (L.mem s') (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)) ∧
      SR s' (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)) ⦄ := by
  unfold sched.set_thread_state
  step
  subst s1_post
  have hx := hR.at_tcb ht hk
  obtain ⟨hw, hoth⟩ := twr_wr (st := st) hP ht (K := 3328#u64) (Or.inl rfl) s code
  rw [← stA_eq] at hw hoth
  have hR1 : NtfnStateRel N T (L.mem (L.wr s (stA t) code))
      (updK σ (specPtr t) (.tcb { x with tcbState := ts })) := by
    refine hR.upd_tcb ht _ hw.ntfn hw.tcb hw.links (Or.inl hq) ⟨?_, ?_, ?_, ?_⟩
    · rw [rd_wr_eq (foot_st hP ht).1]; exact hcode
    · intro n hn; exact absurd hn (hts n)
    · show (L.mem _ (badgeRegA t)).bv = badgeOf x
      rw [badgeRegA_eq, hoth _ (by simp) (by simp) (by simp), ← badgeRegA_eq]; exact hx.badge
    · show (L.mem _ (prioA t)).val = x.tcbPriority.toNat
      rw [prioA_eq', hoth _ (by simp) (by simp) (by simp), ← prioA_eq']; exact hx.prio
  have hSR1 := hH.stable _ _ _ _ hSR hw.foot (NtfnStep.tcb hk ts x.tcbArch) hNB
  refine WP.spec_mono (hO.scheduleTcb _ _ t hR1 hSR1 ht) ?_
  rintro s2 ⟨hf, hS⟩
  exact ⟨hR1.frame hP hf (KView.stsAct _ _), hS⟩

/-- The state word of a TCB in no notification queue, set to running:
related, and `SR` kept. -/
theorem set_thread_state_running (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hP : NPlaced T N) (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ n ∈ N, ∀ z, σ.kheap (specPtr n) = some (.notification z) → (specPtr t) ∉ z.ntfnObj.ntfnQueue)
    (hcls : inClassR x.tcbState x.tcbFault ∨ RelIfBound σ (specPtr t)) (hni : x.tcbState ≠ .idleThreadState) :
    sched.set_thread_state st s t sched.TS_RUNNING ⦃ s' =>
      NtfnStateRel N T (L.mem s') (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running })) (specPtr t)) ∧
      SR s' (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running })) (specPtr t)) ⦄ :=
  set_thread_state_ntfn hH hO hP s σ hR hSR ht hk hq .running (fun _ h => by cases h) sched.TS_RUNNING
    (by rw [tsVals.1]; rfl) (Endp.NoBlockE.updT hk _ (Or.inr (Or.inl ⟨rfl, hni, hcls⟩)))

/-- The wake-up after the state word: the badge register, then the scheduler tail (`σ2`: the spec state after
`set_thread_state t Running`). -/
theorem wake_after_state (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hP : NPlaced T N) (s2 : S)
    (a : A) (σ2 : Fl4SpecA64.State Unit) (hR2 : NtfnStateRel N T (L.mem s2) σ2) (hSR2 : SR s2 σ2) {t n : U64}
    (ht : t ∈ T) (hn : n ∈ N) {x : Fl4SpecA64.Tcb} (hk2 : σ2.kheap (specPtr t) = some (.tcb x))
    (hrun : x.tcbState = .running) (hNQ : NotQueued σ2 (specPtr t)) (badge : U64)
    (hon : L.mem s2 (affA t) = L.cpu s2) {s0 : S} {σ0 : Fl4SpecA64.State Unit}
    (hR0 : NtfnStateRel N T (L.mem s0) σ0) (hSR0 : SR s0 σ0) (hdl : DL s0 n) (hK : NScK σ0 σ2) :
    (do
      let s3 ← obj.Tcb.set_reg st t s2 layout.reg.BADGE badge
      rustWakeTail st ar s3 a t n) ⦃ r =>
      ¬ (specWakeTail (specPtr t) (specPtr n) (updK σ2 (specPtr t) (.tcb (setReg x Fl4SpecA64.badge_register
        badge.bv)))).2 ∧
      ∃ σ', ((), σ') ∈ (specWakeTail (specPtr t) (specPtr n) (updK σ2 (specPtr t) (.tcb (setReg x
        Fl4SpecA64.badge_register badge.bv)))).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ := by
  step
  subst s3_post
  obtain ⟨hR3, hW3, hS3⟩ := set_badge_reg_rel hP hR2 ht hk2 badge
  have hSR3 := hH.stable _ _ _ _ hSR2 hW3 hS3 (Endp.NoBlockE.tcbK hk2 (setReg x Fl4SpecA64.badge_register badge.bv) rfl rfl)
  have hk3 : (updK σ2 (specPtr t) (.tcb (setReg x Fl4SpecA64.badge_register badge.bv))).kheap (specPtr t) =
      some (.tcb (setReg x Fl4SpecA64.badge_register badge.bv)) := by rw [updK_kheap, Function.update_self]
  have hNQ3 : NotQueued (updK σ2 (specPtr t) (.tcb (setReg x Fl4SpecA64.badge_register badge.bv))) (specPtr t) :=
    hNQ
  have hK3 : NScK σ0 (updK σ2 (specPtr t) (.tcb (setReg x Fl4SpecA64.badge_register badge.bv))) :=
    hK.trans (NScK.upd (fun z h => by rw [hk2] at h; cases h) _)
  refine WP.spec_mono (hO.wakeTail _ a _ t n _ hR3 hSR3 ht hn hk3 hrun hNQ3
    ((hO.coreKeep _ _ _ _ hSR2 hSR3).onCore ht hon)
    (hO.donLocalKeep _ _ _ _ n hn hR0 hR3 hSR0 hSR3 (nsc_word hR0 hR3 hn hK3) hdl)) ?_
  rintro r ⟨hnf, σ', hmem, hf, hv, hS⟩
  exact ⟨hnf, σ', hmem, hR3.frame hP hf hv, hS⟩

/-- The wake-up after `set_thread_state t Running`, at the spec state that operation leaves (its `NotQueued` and
TCB facts from `σ`'s). -/
theorem wake_from_state (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hP : NPlaced T N) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hSR : SR s σ) {t n : U64} (ht : t ∈ T)
    (hn : n ∈ N) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) (badge : U64)
    (hnr : Fl4SpecA64.runnable x.tcbState = false) (hon : L.mem s (affA t) = L.cpu s) {s0 : S}
    {σ0 : Fl4SpecA64.State Unit} (hR0 : NtfnStateRel N T (L.mem s0) σ0) (hSR0 : SR s0 σ0) (hdl : DL s0 n)
    (hK : NScK σ0 σ) (s2 : S)
    (hR2 : NtfnStateRel N T (L.mem s2) (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running }))
      (specPtr t)))
    (hSR2 : SR s2 (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running })) (specPtr t))) :
      (do
        let s3 ← obj.Tcb.set_reg st t s2 layout.reg.BADGE badge
        rustWakeTail st ar s3 a t n) ⦃ r =>
      ¬ (specWakeTail (specPtr t) (specPtr n) (updK (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running }))
        (specPtr t)) (specPtr t) (.tcb (setReg { x with tcbState := .running } Fl4SpecA64.badge_register badge.bv)))).2 ∧
      ∃ σ', ((), σ') ∈ (specWakeTail (specPtr t) (specPtr n) (updK (stsAct (updK σ (specPtr t)
        (.tcb { x with tcbState := .running })) (specPtr t)) (specPtr t) (.tcb (setReg { x with tcbState := .running }
        Fl4SpecA64.badge_register badge.bv)))).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ := by
  have h0 := hH.notQueued s σ t x hSR hk hnr
  have hNQ : NotQueued (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running })) (specPtr t)) (specPtr t) :=
    ⟨fun d p => by rw [stsAct_readyQueues]; exact h0.1 d p, by rw [stsAct_releaseQueue]; exact h0.2⟩
  have hk2 : (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running })) (specPtr t)).kheap (specPtr t) =
      some (.tcb { x with tcbState := .running }) := by rw [stsAct_kheap, updK_kheap, Function.update_self]
  exact wake_after_state hH hO hP s2 a _ hR2 hSR2 ht hn hk2 rfl hNQ badge
    ((hO.coreKeep _ _ _ _ hSR hSR2).onCore ht hon) hR0 hSR0 hdl
    (hK.trans ((NScK.upd (fun z h => by rw [hk] at h; cases h) _).trans (NScK.of_kheap (stsAct_kheap _ _))))

/-- The wake-up up to the state word, with the rest (`wake_from_state`) as a parameter: a separate declaration, so
the kernel checks the two halves independently (checked together, the composite term's check ran away in memory). -/
theorem wake_spine (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hP : NPlaced T N) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ) {t n : U64} (ht : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ n ∈ N, ∀ z, σ.kheap (specPtr n) = some (.notification z) → (specPtr t) ∉ z.ntfnObj.ntfnQueue) (badge : U64)
    (hcls : inClassR x.tcbState x.tcbFault ∨ RelIfBound σ (specPtr t))
    (hni : x.tcbState ≠ .idleThreadState)
    (hcut : ∀ s2, NtfnStateRel N T (L.mem s2) (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running }))
      (specPtr t)) → SR s2 (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running })) (specPtr t)) →
      (do
        let s3 ← obj.Tcb.set_reg st t s2 layout.reg.BADGE badge
        rustWakeTail st ar s3 a t n) ⦃ r =>
      ¬ (specWakeTail (specPtr t) (specPtr n) (updK (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running }))
        (specPtr t)) (specPtr t) (.tcb (setReg { x with tcbState := .running } Fl4SpecA64.badge_register badge.bv)))).2 ∧
      ∃ σ', ((), σ') ∈ (specWakeTail (specPtr t) (specPtr n) (updK (stsAct (updK σ (specPtr t)
        (.tcb { x with tcbState := .running })) (specPtr t)) (specPtr t) (.tcb (setReg { x with tcbState := .running }
        Fl4SpecA64.badge_register badge.bv)))).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ⦄) :
    rustWake st ar s a t n badge ⦃ r => ¬ (specWake (specPtr t) (specPtr n) badge.bv σ).2 ∧
      ∃ σ', ((), σ') ∈ (specWake (specPtr t) (specPtr n) badge.bv σ).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ := by
  rw [specWake_eq hk badge.bv]
  unfold rustWake
  refine WP.spec_bind (set_thread_state_running hH hO hP s σ hR hSR ht hk hq hcls hni) ?_
  rintro s2 ⟨hR2, hSR2⟩
  exact hcut s2 hR2 hSR2

/-- The wake-up of a TCB in no notification queue refines the spec's. -/
theorem wake_refines (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hP : NPlaced T N) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ) {t n : U64} (ht : t ∈ T)
    (hn : n ∈ N) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ n ∈ N, ∀ z, σ.kheap (specPtr n) = some (.notification z) → (specPtr t) ∉ z.ntfnObj.ntfnQueue) (badge : U64)
    (hcls : inClassR x.tcbState x.tcbFault ∨ RelIfBound σ (specPtr t)) (hnr : Fl4SpecA64.runnable x.tcbState = false)
    (hni : x.tcbState ≠ .idleThreadState) (hon : L.mem s (affA t) = L.cpu s) {s0 : S}
    {σ0 : Fl4SpecA64.State Unit} (hR0 : NtfnStateRel N T (L.mem s0) σ0) (hSR0 : SR s0 σ0) (hdl : DL s0 n)
    (hK : NScK σ0 σ) :
    rustWake st ar s a t n badge ⦃ r => ¬ (specWake (specPtr t) (specPtr n) badge.bv σ).2 ∧
      ∃ σ', ((), σ') ∈ (specWake (specPtr t) (specPtr n) badge.bv σ).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ :=
  wake_spine hH hO hP s a σ hR hSR ht hk hq badge hcls hni
    (fun s2 hR2 hSR2 => wake_from_state hH hO hP s a σ hSR ht hn hk badge hnr hon hR0 hSR0 hdl hK s2 hR2 hSR2)

end Wake

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {N T : Set U64}
  {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}

/-- The spec's notification after dequeuing `d` from the waiting queue
`xs`. -/
def afterDequeue (x : Fl4SpecA64.Notification) (d : U64) : Fl4SpecA64.Notification :=
  Fl4SpecA64.ntfnObjUpdate (fun _ =>
    match Fl4SpecA64.removeAll (specPtr d) (Fl4SpecA64.ntfnQueueOf x) with
    | [] => Fl4SpecA64.Ntfn.idleNtfn
    | _ => Fl4SpecA64.Ntfn.waitingNtfn (Fl4SpecA64.removeAll (specPtr d) (Fl4SpecA64.ntfnQueueOf x))) x

/-- After `ntfn_dequeue` of the head of a waiting notification: related to
the spec's `tcb_ntfn_dequeue`, and the dequeued TCB is in no queue. -/
theorem rel_after_dequeue {s s1 : S} {σ : Fl4SpecA64.State Unit}
    (hR : NtfnStateRel N T (L.mem s) σ) {n : U64} (hn : n ∈ N) {x : Fl4SpecA64.Notification}
    (hk : σ.kheap (specPtr n) = some (.notification x)) {xs : List U64} (hxs : x.ntfnObj = .waitingNtfn (xs.map specPtr))
    (hQ : QueueRel (L.mem s) T .Ep (qOf (L.mem s) n) xs) (hB : ∀ y ∈ xs, BlockedOn (L.mem s) n y)
    {d : U64} (hd : d ∈ xs)
    (h1 : QueueRel (L.mem s1) T .Ep (qOf (L.mem s1) n) (xs.erase d))
    (h2 : stOf (L.mem s1) n = (if xs.erase d = [] then 0#u64 else stOf (L.mem s) n))
    (h3 : QKeeps st N T n xs s s1) (hst : stOf (L.mem s) n = 1#u64) :
    NtfnStateRel N T (L.mem s1) (updK σ (specPtr n) (.notification (afterDequeue x d))) ∧
      ∀ n' ∈ N, ∀ z, (updK σ (specPtr n) (.notification (afterDequeue x d))).kheap (specPtr n') = some (.notification z) →
        (specPtr d) ∉ z.ntfnObj.ntfnQueue := by
  have hx := hR.at_ntfn hn hk
  have hrm : Fl4SpecA64.removeAll (specPtr d) (Fl4SpecA64.ntfnQueueOf x) = (xs.erase d).map specPtr := by
    show Fl4SpecA64.removeAll (specPtr d) x.ntfnObj.ntfnQueue = _
    rw [hxs]; exact removeAll_map hQ.nodup d
  have hobj : NtfnObjRel (L.mem s1) T n (afterDequeue x d).ntfnObj := by
    show NtfnObjRel _ T n (match Fl4SpecA64.removeAll (specPtr d) (Fl4SpecA64.ntfnQueueOf x) with
      | [] => Fl4SpecA64.Ntfn.idleNtfn
      | _ => Fl4SpecA64.Ntfn.waitingNtfn (Fl4SpecA64.removeAll (specPtr d) (Fl4SpecA64.ntfnQueueOf x)))
    rw [hrm]
    cases he : xs.erase d with
    | nil =>
      rw [he] at h1 h2
      exact ⟨by rw [h2]; rfl, h1⟩
    | cons y ys =>
      rw [he] at h1 h2
      simp only [List.map_cons]
      refine ⟨by rw [h2]; simpa using hst, y :: ys, List.cons_ne_nil _ _, rfl, h1, fun z hz => ?_⟩
      have hz' : z ∈ xs := by
        have : z ∈ xs.erase d := by rw [he]; exact hz
        exact List.mem_of_mem_erase this
      obtain ⟨e1, e2⟩ := hB z hz'
      exact ⟨(h3.tcb z (hQ.mem z hz')).st ▸ e1, (h3.tcb z (hQ.mem z hz')).blk ▸ e2⟩
  have hR1 := hR.upd_ntfn hn (afterDequeue x d) h3.ntfn h3.tcb
    (fun y hy hb => h3.links y hy (fun hyx => hb (hB y hyx).2))
    ⟨hobj, by rw [h3.bound]; exact hx.bound, by rw [h3.bound]; exact hx.bound_mem,
      by rw [h3.sc]; exact hx.sc⟩
  refine ⟨hR1, fun n' hn' z hz hdz => ?_⟩
  by_cases e : n' = n
  · subst e
    simp only [updK_kheap, Function.update_self, Option.some.injEq, Fl4SpecA64.KernelObject.notification.injEq] at hz
    subst hz
    have := hobj
    revert hdz
    show (specPtr d) ∉ (match Fl4SpecA64.removeAll (specPtr d) (Fl4SpecA64.ntfnQueueOf x) with
      | [] => Fl4SpecA64.Ntfn.idleNtfn
      | _ => Fl4SpecA64.Ntfn.waitingNtfn (Fl4SpecA64.removeAll (specPtr d) (Fl4SpecA64.ntfnQueueOf x))).ntfnQueue
    rw [hrm]
    have hnd : d ∉ xs.erase d := hQ.nodup.not_mem_erase
    cases he : xs.erase d with
    | nil => simp [Fl4SpecA64.Ntfn.ntfnQueue]
    | cons y ys =>
      rw [he] at hnd
      simp only [List.map_cons, Fl4SpecA64.Ntfn.ntfnQueue]
      intro hm
      rw [← List.map_cons] at hm
      obtain ⟨w, hw, hwd⟩ := List.mem_map.1 hm
      exact hnd (specPtr_inj hwd ▸ hw)
  · have hz0 : σ.kheap (specPtr n') = some (.notification z) := by
      simpa [updK_kheap, bv_inj e] using hz
    obtain ⟨-, -, hb'⟩ := (hR.at_ntfn hn' hz0).obj.blocked hdz
    exact e (hb'.symm.trans (hB d hd).2)

theorem the_head {α : Type} [Nonempty α] (a : α) (l : List α) : Fl4SpecA64.the (a :: l).head? = a := rfl

/-- **Waiting**: the first waiter is woken with the badge. -/
theorem send_signal_waiting (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hP : NPlaced T N) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ) {n : U64} (hn : n ∈ N)
    {x : Fl4SpecA64.Notification} (hk : σ.kheap (specPtr n) = some (.notification x)) {q : List Fl4SpecA64.ObjRef}
    (hw : x.ntfnObj = .waitingNtfn q) (badge : U64)
    (hon : ∀ d ∈ T, specPtr d ∈ q → L.mem s (affA d) = L.cpu s) (hdl : DL s n) :
    notification.send_signal st ar s a n badge ⦃ r => ¬ (Fl4SpecA64.sendSignal (specPtr n) badge.bv σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.sendSignal (specPtr n) badge.bv σ).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ := by
  have hx := hR.at_ntfn hn hk
  have hobj := hx.obj
  rw [hw] at hobj
  obtain ⟨hst, xs, hne, rfl, hQ, hB⟩ := hobj
  obtain ⟨d, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hd : d ∈ d :: rest := List.mem_cons_self
  have hdT : d ∈ T := hQ.mem d hd
  obtain ⟨xd, hkd, -⟩ := hR.tcb d hdT
  -- the spec
  have hmem : (specPtr d) ∈ Fl4SpecA64.ntfnQueueOf x := by
    show (specPtr d) ∈ x.ntfnObj.ntfnQueue
    rw [hw]; simp [Fl4SpecA64.Ntfn.ntfnQueue]
  set σ1 := updK σ (specPtr n) (.notification (afterDequeue x d))
  have hspec : Fl4SpecA64.sendSignal (specPtr n) badge.bv σ = specWake (specPtr d) (specPtr n) badge.bv σ1 := by
    unfold Fl4SpecA64.sendSignal
    rw [nd_bind_one (getNotification_eq hk)]
    simp only [hw]
    unfold Fl4SpecA64.updateWaitingNtfn
    rw [nd_bind_one (assert_true (by simp) σ), nd_pure_bind', List.map_cons, the_head,
      nd_bind_one (tcbNtfnDequeue_eq hk hmem)]
    rfl
  rw [hspec]
  -- FL4
  unfold notification.send_signal
  step
  have hsw : st = obj.NTFN_WAITING := by rw [st_post]; exact stOf_waiting (q := _) hx.obj hw
  simp only [hsw, ntfn_consts.1, ntfn_consts.2.1, show (1#u64 : U64) ≠ 0#u64 by decide, ↓reduceIte]
  step
  have hqh : q.head = d := by rw [q_post, epQ_eq, hQ.head]; rfl
  rw [hqh]
  refine WP.spec_bind (ntfn_dequeue_full hP s hn d _ hQ hd) ?_
  rintro s1 ⟨h1, h2, h3⟩
  obtain ⟨hR1, hq1⟩ := rel_after_dequeue hR hn hk hw hQ hB hd h1 h2 h3 hst
  have hSR1 : SR s1 σ1 := hH.stable _ _ _ _ hSR h3.foot (NtfnStep.ntfnK (y := afterDequeue x d) hk rfl rfl)
    (Endp.NoBlockE.ntfnK _ _ _)
  have hk1 : σ1.kheap (specPtr d) = some (.tcb xd) := by
    have : (specPtr d) ≠ (specPtr n) := by intro e; rw [e, hk] at hkd; cases hkd
    simp [σ1, this, hkd]
  have hcls : inClassR xd.tcbState xd.tcbFault ∨ RelIfBound σ1 (specPtr d) := by
    left; right; left
    have h6 := (hB d hd).1
    have := (hR.at_tcb hdT hkd).st
    rw [h6] at this
    exact tsCode_six' this.symm
  have hnr : Fl4SpecA64.runnable xd.tcbState = false := by
    obtain ⟨m, hm⟩ : ∃ m, xd.tcbState = .blockedOnNotification m := by
      have h6 := (hB d hd).1
      have := (hR.at_tcb hdT hkd).st
      rw [h6] at this
      exact tsCode_six' this.symm
    rw [hm]; rfl
  have hni : xd.tcbState ≠ .idleThreadState := by
    obtain ⟨m, hm⟩ : ∃ m, xd.tcbState = .blockedOnNotification m := by
      have h6 := (hB d hd).1
      have := (hR.at_tcb hdT hkd).st
      rw [h6] at this
      exact tsCode_six' this.symm
    rw [hm]; exact fun h => by cases h
  exact wake_refines hH hO hP s1 a σ1 hR1 hSR1 hdT hn hk1 hq1 badge hcls hnr hni
    ((hO.coreKeep _ _ _ _ hSR hSR1).onCore hdT (hon d hdT (by simp))) hR hSR hdl
    (NScK.updN hk (afterDequeue x d) rfl)

/-- **Idle, bound TCB blocked on a receive**: its IPC is cancelled, then it
is woken with the badge. -/
theorem send_signal_idle_bound_recv (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hP : NPlaced T N) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ) {n : U64} (hn : n ∈ N)
    {x : Fl4SpecA64.Notification} (hk : σ.kheap (specPtr n) = some (.notification x)) (hidle : x.ntfnObj = .idleNtfn)
    {t : Fl4SpecA64.ObjRef} {tcb : Fl4SpecA64.Tcb} (hb : x.ntfnBoundTcb = some t) (hkt : σ.kheap t = some (.tcb tcb))
    (hrb : Fl4SpecA64.receiveBlocked tcb.tcbState = true) (badge : U64)
    (hon : L.mem s (affA (L.mem s (nBoundA n))) = L.cpu s) (hdl : DL s n) :
    notification.send_signal st ar s a n badge ⦃ r => ¬ (Fl4SpecA64.sendSignal (specPtr n) badge.bv σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.sendSignal (specPtr n) badge.bv σ).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ := by
  have hx := hR.at_ntfn hn hk
  obtain ⟨hb0, hbt⟩ := optRef_some (hx.bound ▸ hb)
  subst hbt
  have hiT := hx.bound_mem hb0
  have hy := hR.at_tcb hiT hkt
  have hs3 : L.mem s (stA (L.mem s (nBoundA n))) = sched.TS_BLOCKED_ON_RECV := by
    have h3 := hy.st
    rw [tsVals.2.2.1]
    apply UScalar.eq_of_val_eq
    revert hrb h3
    cases tcb.tcbState with
    | ext e => cases e <;> simp [tsCode, Fl4SpecA64.receiveBlocked]
    | _ => simp [tsCode, Fl4SpecA64.receiveBlocked]
  unfold notification.send_signal
  step
  have : st = obj.NTFN_IDLE := by rw [st_post]; exact stOf_idle hx.obj hidle
  simp only [this, ↓reduceIte]
  step
  step
  subst i_post
  simp only [b_post, hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
  step
  simp only [i1_post, hs3, ↓reduceIte]
  refine WP.spec_bind (hO.cancelIpc s a σ _ tcb hR hSR hiT hkt hrb) ?_
  rintro ⟨s1, a1⟩ ⟨σ1, x1, hc, hR1, hSR1, hk1, hin, hrb1⟩
  have hspec : Fl4SpecA64.sendSignal (specPtr n) badge.bv σ = specWake (specPtr (L.mem s (nBoundA n))) (specPtr n) badge.bv σ1 := by
    unfold Fl4SpecA64.sendSignal
    rw [nd_bind_one (getNotification_eq hk)]
    simp only [hidle, hb]
    rw [nd_bind_one (getThreadState_eq hkt)]
    simp only [hrb, ↓reduceIte]
    rw [nd_bind_one hc]
    rfl
  rw [hspec]
  have hq1 : ∀ n' ∈ N, ∀ z, σ1.kheap (specPtr n') = some (.notification z) →
      specPtr (L.mem s (nBoundA n)) ∉ z.ntfnObj.ntfnQueue := by
    intro n' hn' z hz hm
    obtain ⟨-, h6, -⟩ := (hR1.at_ntfn hn' hz).obj.blocked hm
    have := (hR1.at_tcb hiT hk1).st
    rw [hin, h6] at this
    cases this
  exact wake_refines hH hO hP s1 a1 σ1 hR1 hSR1 hiT hn hk1 hq1 badge (Or.inr hrb1) (by rw [hin]; rfl)
    (by rw [hin]; exact fun h => by cases h) ((hO.coreKeep _ _ _ _ hSR hSR1).onCore hiT hon) hR hSR hdl
    (cancelIpc_recv_nscK hkt hrb hc)


end

end

end Fl4ProofsA64.P3.Notif
