/-
P4 (DESIGN.md §9), S0, AArch64: **`integrity_refl` and `integrity_trans`** (l4v `Access_AC.thy:916-1020`) for
`P4/AcIntegrity`'s `IntegritySubjects`. The object, interrupt, ready-queue, release-queue and device clauses are
transitive in `Fl4AcBase`; here: the CDT clause (`cdt_trans`, an induction along the descendant chain), the ASID clause
(`asids_trans`), and the memory clause, whose three thread-state facts (l4v `can_receive_ipc_backward`,
`auth_ipc_buffers_tro`, `tsos_tro_running`) are the `TcbStep` closure lemma over the atomic steps.
No premises.
-/
import Fl4ProofsA64.P4.AcIntegrity

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64
open Classical

noncomputable section

variable {L Z : Type}

/-! ### Reflexivity -/

theorem IntegritySubjects.refl (aag : PASA L) (subjects : Set L) (activate : Prop) (σ : State Z) :
    IntegritySubjects aag subjects activate σ σ where
  obj _ := IntegrityObj.refl _ _
  cdt _ := Or.inl rfl
  irq i := IntegrityIrq.refl _ _ _ _
  rq _ _ := IntegrityRq.refl _ _ _ _
  relq := IntegrityRelQ.refl _ _ _ _
  mem _ := .orefl rfl
  dev _ := .orefl rfl
  asids x a := by
    refine ⟨fun h => absurd rfl h, fun _ pool hy => ⟨⟨pool, hy⟩, fun pool' h hne => ?_⟩⟩
    rw [hy] at h
    simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at h
    exact absurd h hne
  hyp _ := ⟨rfl, fun _ => ⟨rfl, VcpuRunRel.refl _ _⟩⟩
  fpu _ := fun _ => rfl

theorem Integrity.refl (aag : PASA L) (σ : State Z) : Integrity aag σ σ :=
  IntegritySubjects.refl _ _ _ _

/-! ### The thread facts of `integrity_trans` -/

/-- What a chain of atomic steps does to a thread object at a label outside the subjects (backward: a post-state
TCB comes from a pre-state TCB with the same IPC frame and buffer, and a receiving post-state is the pre-state;
forward: a running thread stays a running thread). -/
def TcbStep (ko ko' : Option KernelObject) : Prop :=
  (∀ t', ko' = some (.tcb t') → ∃ t, ko = some (.tcb t) ∧ t'.tcbIpcframe = t.tcbIpcframe ∧
      t'.tcbIpcBuffer = t.tcbIpcBuffer ∧ (canReceiveIpc t'.tcbState → t.tcbState = t'.tcbState)) ∧
  (∀ t, ko = some (.tcb t) → ∃ t', ko' = some (.tcb t') ∧ (t.tcbState = .running → t'.tcbState = .running))

theorem TcbStep.refl (ko : Option KernelObject) : TcbStep ko ko :=
  ⟨fun t' h => ⟨t', h, rfl, rfl, fun _ => rfl⟩, fun t h => ⟨t, h, id⟩⟩

theorem TcbStep.trans {a b c : Option KernelObject} (h1 : TcbStep a b) (h2 : TcbStep b c) : TcbStep a c := by
  refine ⟨fun t'' h => ?_, fun t h => ?_⟩
  · obtain ⟨tb, hb, f1, f2, r1⟩ := h2.1 t'' h
    obtain ⟨t, ha, g1, g2, r2⟩ := h1.1 tb hb
    refine ⟨t, ha, f1.trans g1, f2.trans g2, fun hc => ?_⟩
    have e := r1 hc
    exact (r2 (by rw [e]; exact hc)).trans e
  · obtain ⟨tb, hb, r1⟩ := h1.2 t h
    obtain ⟨tc, hc, r2⟩ := h2.2 tb hb
    exact ⟨tc, hc, fun hr => r2 (r1 hr)⟩

theorem atomic_tcbStep {aag : PASA L} {activate : Prop} {subjects : Set L} {l : L} {ko ko' : Option KernelObject}
    (h : IntegrityAtomic aag activate subjects l ko ko') (hl : l ∉ subjects) : TcbStep ko ko' := by
  have none_tcb : ∀ {k k' : KernelObject}, (∀ t, k ≠ .tcb t) → (∀ t, k' ≠ .tcb t) →
      TcbStep (some k) (some k') := fun hk hk' =>
    ⟨fun t' h => absurd (Option.some.inj h) (hk' t'), fun t h => absurd (Option.some.inj h) (hk t)⟩
  cases h with
  | lrefl _ _ hs => exact absurd hs hl
  | ntfn _ _ _ _ _ _ _ => exact none_tcb (by simp) (by simp)
  | ep _ _ _ _ _ _ _ => exact none_tcb (by simp) (by simp)
  | epUnblock _ _ _ _ _ _ _ => exact none_tcb (by simp) (by simp)
  | scCharge _ _ _ _ _ _ => exact none_tcb (by simp) (by simp)
  | scReturn _ _ _ _ _ _ => exact none_tcb (by simp) (by simp)
  | replyLink _ _ _ _ _ _ _ _ _ _ => exact none_tcb (by simp) (by simp)
  | replyUnlinkRecv _ _ _ _ _ _ => exact none_tcb (by simp) (by simp)
  | replyScUnlink _ _ _ _ => exact none_tcb (by simp) (by simp)
  | scSubjectBound _ _ _ _ _ _ _ _ _ => exact none_tcb (by simp) (by simp)
  | scUnbindNtfn _ _ _ _ _ _ _ => exact none_tcb (by simp) (by simp)
  | scYieldClear _ _ _ _ => exact none_tcb (by simp) (by simp)
  | ntfnUnbindSc _ _ _ _ => exact none_tcb (by simp) (by simp)
  | replyCancelRecv _ _ _ _ _ _ _ _ => exact none_tcb (by simp) (by simp)
  | replySetSc _ _ _ _ _ _ _ _ => exact none_tcb (by simp) (by simp)
  | replyUnlinkRecvVia _ _ _ _ _ _ _ _ => exact none_tcb (by simp) (by simp)
  | replyLinkVia _ _ _ _ _ _ _ => exact none_tcb (by simp) (by simp)
  | scLink _ _ _ _ _ _ => exact none_tcb (by simp) (by simp)
  | scPushReply _ _ _ _ _ _ _ _ _ => exact none_tcb (by simp) (by simp)
  | epVia _ _ _ _ _ => exact none_tcb (by simp) (by simp)
  | replyDrop _ _ _ _ => exact none_tcb (by simp) (by simp)
  | replyDropKeep _ _ _ _ => exact none_tcb (by simp) (by simp)
  | asidPool _ _ _ => exact none_tcb (by simp) (by simp)
  | vcpu _ _ => exact none_tcb (by simp) (by simp)
  | tcbSend t regs ep hd =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨t, rfl, rfl, rfl, fun hc => by simp [canReceiveIpc] at hc⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨_, rfl, fun _ => rfl⟩
  | tcbBoundWake t regs ep ntfn sc' f' s' hr hb hs hn hrc hsc =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨t, rfl, rfl, rfl, fun hc => by simp [canReceiveIpc] at hc⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨_, rfl, fun _ => rfl⟩
  | tcbCallDonate t regs ep sc hd hn hs =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨t, rfl, rfl, rfl, fun hc => by simp [canReceiveIpc] at hc⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨_, rfl, fun _ => rfl⟩
  | tcbReply t regs st sc' hst hd =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      refine ⟨t, rfl, rfl, rfl, fun hc => ?_⟩
      rcases hst with h | h | ⟨_, h⟩ <;> (simp only []; rw [h] at hc; simp [canReceiveIpc] at hc)
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      refine ⟨_, rfl, fun hr => ?_⟩
      obtain ⟨hw, _⟩ := hd
      rcases hw with hw | ⟨ep, ⟨pl, hpl, _⟩, _⟩
      · simp [awaitingReply, hr] at hw
      · simp [hr] at hpl
  | tcbReceive t ep st sc' hst hsb hr hsc =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      refine ⟨t, rfl, rfl, rfl, fun hc => ?_⟩
      rcases hst with h | ⟨h, _⟩ | ⟨h, _⟩ <;> (simp only []; first
        | (rw [h] at hc; simp [canReceiveIpc] at hc)
        | (revert hc; cases st <;> simp_all [awaitingReply, canReceiveIpc]))
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      refine ⟨_, rfl, fun hrn => ?_⟩
      simp [sendBlockedOn, hrn] at hsb
  | tcbNtfnWake t regs ntfn sc' f' s' hs hn hr hst hsc hf =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨t, rfl, rfl, rfl, fun hc => by simp [canReceiveIpc] at hc⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      refine ⟨_, rfl, fun hrn => ?_⟩
      simp [hst] at hrn
  | scNtfnDonate _ _ _ _ _ _ _ _ _ _ => exact none_tcb (by simp) (by simp)
  | tcbActivateRegs t hrs hact =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨t, rfl, rfl, rfl, fun hc => by simp [hrs, canReceiveIpc] at hc⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨_, rfl, fun hrn => by simp [hrs] at hrn⟩
  | ntfnActivateConsume _ _ _ _ _ _ _ => exact none_tcb (by simp) (by simp)
  | tcbVcpuComplete t regs hst hact =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨t, rfl, rfl, rfl, fun hc => by simp [canReceiveIpc] at hc⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨_, rfl, fun h' => by simp [hst] at h'⟩
  | tcbActivateRun t hrs hact =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨t, rfl, rfl, rfl, fun hc => by simp [canReceiveIpc] at hc⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨_, rfl, fun _ => rfl⟩
  | tcbRestart t ep hb =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨t, rfl, rfl, rfl, fun hc => by simp [canReceiveIpc] at hc⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨_, rfl, fun hrn => absurd hrn hb.not_running⟩
  | tcbInactiveFault t ep hb hf =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨t, rfl, rfl, rfl, fun hc => by simp [canReceiveIpc] at hc⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨_, rfl, fun hrn => absurd hrn hb.not_running⟩
  | tcbTimeoutReply t f ep regs sc' st hw ha hp hst =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      refine ⟨t, rfl, rfl, rfl, fun hc => ?_⟩
      rcases hst with h | h
      · revert hc h; cases st <;> simp [awaitingReply, canReceiveIpc]
      · simp [h, canReceiveIpc] at hc
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨_, rfl, fun hrn => by simp [awaitingReply, hrn] at hw⟩
  | tcbSendVia t regs ep tl hr hp hb =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨t, rfl, rfl, rfl, fun hc => by simp [canReceiveIpc] at hc⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨_, rfl, fun _ => rfl⟩
  | tcbScReclaim t sc h1 h2 =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨t, rfl, rfl, rfl, fun _ => rfl⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨_, rfl, id⟩
  | tcbCompleteYieldTo t regs sc h1 h2 h3 =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨t, rfl, rfl, rfl, fun _ => rfl⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨_, rfl, id⟩
  | tcbCompleteYieldToAct t regs h1 h2 =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨t, rfl, rfl, rfl, fun _ => rfl⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨_, rfl, id⟩
  | tcbSc t sc' ha =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨t, rfl, rfl, rfl, fun _ => rfl⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨_, rfl, id⟩
  | tcbTimeoutBlock t f ep pl regs sc' hw ha hp =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨t, rfl, rfl, rfl, fun hc => by simp [canReceiveIpc] at hc⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨_, rfl, fun hrn => by simp [awaitingReply, hrn] at hw⟩
  | tcbUnbind t n hb ha =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨t, rfl, rfl, rfl, fun _ => rfl⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨_, rfl, id⟩
  | tcbActivate t hrs hact =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨t, rfl, rfl, rfl, fun hc => by simp [canReceiveIpc] at hc⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨_, rfl, fun _ => rfl⟩
  | tcbFpu t a' h1 h2 =>
    refine ⟨fun t' h => ?_, fun t0 h => ?_⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨t, rfl, rfl, rfl, fun _ => rfl⟩
    · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨_, rfl, id⟩

/-- A chain of atomic steps never puts a thread outside the subjects into a blocked-on-send / blocked-on-reply state
unless it already was in one (the backward fact `IntegrityMem.trans` needs for `replyBuf`). -/
def TcbBlk (ko ko' : Option KernelObject) : Prop :=
  ∀ t', ko' = some (.tcb t') → blockedBR t'.tcbState → ∃ t, ko = some (.tcb t) ∧ blockedBR t.tcbState

theorem TcbBlk.refl (ko : Option KernelObject) : TcbBlk ko ko := fun t' h hb => ⟨t', h, hb⟩

theorem TcbBlk.trans {a b c : Option KernelObject} (h1 : TcbBlk a b) (h2 : TcbBlk b c) : TcbBlk a c := fun t'' h hb => by
  obtain ⟨tb, hb', hbb⟩ := h2 t'' h hb
  exact h1 tb hb' hbb

theorem TcbBlk.keep {t t' : Tcb} (h : ¬ blockedBR t'.tcbState ∨ t'.tcbState = t.tcbState) :
    TcbBlk (some (.tcb t)) (some (.tcb t')) := fun t'' h' hb => by
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at h'
  subst h'
  rcases h with h | h
  · exact absurd hb h
  · exact ⟨t, rfl, by rw [← h]; exact hb⟩

theorem TcbBlk.pre {t t' : Tcb} (h : blockedBR t.tcbState) : TcbBlk (some (.tcb t)) (some (.tcb t')) :=
  fun t'' h' _ => ⟨t, rfl, h⟩

theorem atomic_tcbBlk {aag : PASA L} {activate : Prop} {subjects : Set L} {l : L} {ko ko' : Option KernelObject}
    (h : IntegrityAtomic aag activate subjects l ko ko') (hl : l ∉ subjects) : TcbBlk ko ko' := by
  have none_tcb : ∀ {k k' : KernelObject}, (∀ t, k' ≠ .tcb t) → TcbBlk (some k) (some k') := fun hk' =>
    fun t' h _ => absurd (Option.some.inj h) (hk' t')
  cases h with
  | lrefl _ _ hs => exact absurd hs hl
  | ntfn _ _ _ _ _ _ _ => exact none_tcb (by simp)
  | ep _ _ _ _ _ _ _ => exact none_tcb (by simp)
  | epUnblock _ _ _ _ _ _ _ => exact none_tcb (by simp)
  | scCharge _ _ _ _ _ _ => exact none_tcb (by simp)
  | scReturn _ _ _ _ _ _ => exact none_tcb (by simp)
  | replyLink _ _ _ _ _ _ _ _ _ _ => exact none_tcb (by simp)
  | replyUnlinkRecv _ _ _ _ _ _ => exact none_tcb (by simp)
  | replyScUnlink _ _ _ _ => exact none_tcb (by simp)
  | scSubjectBound _ _ _ _ _ _ _ _ _ => exact none_tcb (by simp)
  | scUnbindNtfn _ _ _ _ _ _ _ => exact none_tcb (by simp)
  | scYieldClear _ _ _ _ => exact none_tcb (by simp)
  | ntfnUnbindSc _ _ _ _ => exact none_tcb (by simp)
  | replyCancelRecv _ _ _ _ _ _ _ _ => exact none_tcb (by simp)
  | replySetSc _ _ _ _ _ _ _ _ => exact none_tcb (by simp)
  | replyUnlinkRecvVia _ _ _ _ _ _ _ _ => exact none_tcb (by simp)
  | replyLinkVia _ _ _ _ _ _ _ => exact none_tcb (by simp)
  | scLink _ _ _ _ _ _ => exact none_tcb (by simp)
  | scPushReply _ _ _ _ _ _ _ _ _ => exact none_tcb (by simp)
  | epVia _ _ _ _ _ => exact none_tcb (by simp)
  | replyDrop _ _ _ _ => exact none_tcb (by simp)
  | replyDropKeep _ _ _ _ => exact none_tcb (by simp)
  | asidPool _ _ _ => exact none_tcb (by simp)
  | vcpu _ _ => exact none_tcb (by simp)
  | scNtfnDonate _ _ _ _ _ _ _ _ _ _ => exact none_tcb (by simp)
  | tcbSend t regs ep hd => exact TcbBlk.keep (Or.inl (by simp [blockedBR]))
  | tcbBoundWake t regs ep ntfn sc' f' s' hr hb hs hn hrc hsc => exact TcbBlk.keep (Or.inl (by simp [blockedBR]))
  | tcbCallDonate t regs ep sc hd hn hs => exact TcbBlk.keep (Or.inl (by simp [blockedBR]))
  | tcbReply t regs st sc' hst hd => exact TcbBlk.keep (Or.inl (by rcases hst with h | h | ⟨_, h⟩ <;> simp [h, blockedBR]))
  | tcbReceive t ep st sc' hst hsb hr hsc => exact TcbBlk.pre (by cases h' : t.tcbState <;> simp_all [sendBlockedOn, blockedBR])
  | tcbNtfnWake t regs ntfn sc' f' s' hs hn hr hst hsc hf => exact TcbBlk.keep (Or.inl (by simp [blockedBR]))
  | tcbActivateRegs t hrs hact => exact TcbBlk.keep (Or.inr rfl)
  | tcbActivateRun t hrs hact => exact TcbBlk.keep (Or.inl (by simp [blockedBR]))
  | tcbVcpuComplete t regs hst hact => exact TcbBlk.keep (Or.inl (by simp [blockedBR]))
  | ntfnActivateConsume _ _ _ _ _ _ _ => exact none_tcb (by simp)
  | tcbRestart t ep hb => exact TcbBlk.keep (Or.inl (by simp [blockedBR]))
  | tcbInactiveFault t ep hb hf => exact TcbBlk.keep (Or.inl (by simp [blockedBR]))
  | tcbTimeoutReply t f ep regs sc' st hw ha hp hst => exact TcbBlk.pre (by cases h' : t.tcbState <;> simp_all [awaitingReply, blockedBR])
  | tcbSendVia t regs ep tl hr hp hb => exact TcbBlk.keep (Or.inl (by simp [blockedBR]))
  | tcbScReclaim t sc h1 h2 => exact TcbBlk.keep (Or.inr rfl)
  | tcbCompleteYieldTo t regs sc h1 h2 h3 => exact TcbBlk.keep (Or.inr rfl)
  | tcbCompleteYieldToAct t regs h1 h2 => exact TcbBlk.keep (Or.inr rfl)
  | tcbSc t sc' ha => exact TcbBlk.keep (Or.inr rfl)
  | tcbTimeoutBlock t f ep pl regs sc' hw ha hp => exact TcbBlk.pre (by cases h' : t.tcbState <;> simp_all [awaitingReply, blockedBR])
  | tcbUnbind t n hb ha => exact TcbBlk.keep (Or.inr rfl)
  | tcbActivate t hrs hact => exact TcbBlk.keep (Or.inl (by simp [blockedBR]))
  | tcbFpu t a' h1 h2 => exact TcbBlk.keep (Or.inr rfl)

theorem tcbBlk_closure {aag : PASA L} {activate : Prop} {subjects : Set L} {l : L} {ko ko' : Option KernelObject}
    (h : IntegrityObj (IntegrityAtomic aag activate subjects l) ko ko') (hl : l ∉ subjects) : TcbBlk ko ko' := by
  induction h with
  | refl => exact TcbBlk.refl _
  | tail _ step ih => exact ih.trans (atomic_tcbBlk step hl)

theorem tcbStep_closure {aag : PASA L} {activate : Prop} {subjects : Set L} {l : L} {ko ko' : Option KernelObject}
    (h : IntegrityObj (IntegrityAtomic aag activate subjects l) ko ko') (hl : l ∉ subjects) : TcbStep ko ko' := by
  induction h with
  | refl => exact TcbStep.refl _
  | tail _ step ih => exact ih.trans (atomic_tcbStep step hl)

/-! ### Memory-clause hypotheses from object integrity -/

section
variable {aag : PASA L} {activate : Prop} {subjects : Set L} {σ σ' : State Z}

theorem tcbStep_at (hobj : ∀ x, IntegrityObj (IntegrityAtomic aag activate subjects (aag.objAbs x)) (σ.kheap x)
    (σ'.kheap x)) {p : ObjRef} (hl : aag.objAbs p ∉ subjects) : TcbStep (σ.kheap p) (σ'.kheap p) :=
  tcbStep_closure (hobj p) hl

theorem mem_hBack (hobj : ∀ x, IntegrityObj (IntegrityAtomic aag activate subjects (aag.objAbs x)) (σ.kheap x)
    (σ'.kheap x)) :
    ∀ p', (∃ a, tcbStates σ' p' = some a ∧ canReceiveIpc a) → aag.objAbs p' ∉ subjects →
      ∃ a, tcbStates σ p' = some a ∧ canReceiveIpc a := by
  rintro p' ⟨a, ha, hc⟩ hl
  unfold tcbStates tcbOf at ha ⊢
  cases hk : σ'.kheap p' with
  | none => simp [hk] at ha
  | some ko =>
    cases ko <;> simp [hk] at ha
    rename_i t'
    obtain ⟨t, ht, _, _, hr⟩ := (tcbStep_at hobj hl).1 t' hk
    subst ha
    exact ⟨t.tcbState, by simp [ht], by rw [hr hc]; exact hc⟩

/-- No atomic step puts a thread of another label into the guest-running state. -/
def TcbRun (ko ko' : Option KernelObject) : Prop :=
  ∀ t', ko' = some (.tcb t') → t'.tcbState = .ext .runningVM → ∃ t, ko = some (.tcb t) ∧ t.tcbState = .ext .runningVM

theorem TcbRun.refl (ko : Option KernelObject) : TcbRun ko ko := fun t' h hr => ⟨t', h, hr⟩

theorem TcbRun.trans {a b c : Option KernelObject} (h1 : TcbRun a b) (h2 : TcbRun b c) : TcbRun a c := fun t'' h hr => by
  obtain ⟨tb, hb, hrb⟩ := h2 t'' h hr
  exact h1 tb hb hrb

theorem atomic_tcbRun {aag : PASA L} {activate : Prop} {subjects : Set L} {l : L} {ko ko' : Option KernelObject}
    (h : IntegrityAtomic aag activate subjects l ko ko') (hl : l ∉ subjects) : TcbRun ko ko' := by
  unfold TcbRun
  intro t' h' hr
  cases h <;> first
    | (rename_i hs; exact absurd hs hl)
    | (exfalso; simp at h'; done)
    | (simp only [Option.some.injEq, KernelObject.tcb.injEq] at h'; subst h'
       first
         | (exact ⟨_, rfl, by simpa using hr⟩; done)
         | (exfalso; simp_all; done)
         | (exfalso; simp_all [awaitingReply, callBlocked, allowedCallBlocked]; done))

theorem tcbRun_closure {aag : PASA L} {activate : Prop} {subjects : Set L} {l : L} {ko ko' : Option KernelObject}
    (h : IntegrityObj (IntegrityAtomic aag activate subjects l) ko ko') (hl : l ∉ subjects) : TcbRun ko ko' := by
  induction h with
  | refl => exact TcbRun.refl _
  | tail _ step ih => exact ih.trans (atomic_tcbRun step hl)

theorem mem_hBackB (hobj : ∀ x, IntegrityObj (IntegrityAtomic aag activate subjects (aag.objAbs x)) (σ.kheap x)
    (σ'.kheap x)) :
    ∀ p', (∃ a, tcbStates σ' p' = some a ∧ blockedBR a) → aag.objAbs p' ∉ subjects →
      ∃ a, tcbStates σ p' = some a ∧ blockedBR a := by
  rintro p' ⟨a, ha, hc⟩ hl
  unfold tcbStates tcbOf at ha ⊢
  cases hk : σ'.kheap p' with
  | none => simp [hk] at ha
  | some ko =>
    cases ko <;> simp [hk] at ha
    rename_i t'
    subst ha
    obtain ⟨t, ht, hb⟩ := tcbBlk_closure (hobj p') hl t' hk hc
    exact ⟨t.tcbState, by simp [ht], hb⟩

theorem mem_hBackV (hobj : ∀ x, IntegrityObj (IntegrityAtomic aag activate subjects (aag.objAbs x)) (σ.kheap x)
    (σ'.kheap x)) :
    ∀ p', (∃ a, tcbStates σ' p' = some a ∧ a = ThreadState.ext ExtThreadState.runningVM) → aag.objAbs p' ∉ subjects →
      ∃ a, tcbStates σ p' = some a ∧ a = ThreadState.ext ExtThreadState.runningVM := by
  rintro p' ⟨a, ha, rfl⟩ hl
  unfold tcbStates tcbOf at ha ⊢
  cases hk : σ'.kheap p' with
  | none => simp [hk] at ha
  | some ko =>
    cases ko <;> simp [hk] at ha
    rename_i t'
    have hc : TcbRun (σ.kheap p') (σ'.kheap p') := tcbRun_closure (hobj p') hl
    obtain ⟨t, ht, hr⟩ := hc t' hk ha
    exact ⟨t.tcbState, by simp [ht], hr⟩

theorem mem_hFwd (hobj : ∀ x, IntegrityObj (IntegrityAtomic aag activate subjects (aag.objAbs x)) (σ.kheap x)
    (σ'.kheap x)) :
    ∀ p', (∃ a, tcbStates σ p' = some a ∧ a = ThreadState.running) → aag.objAbs p' ∉ subjects →
      ∃ a, tcbStates σ' p' = some a ∧ a = ThreadState.running := by
  rintro p' ⟨a, ha, rfl⟩ hl
  unfold tcbStates tcbOf at ha ⊢
  cases hk : σ.kheap p' with
  | none => simp [hk] at ha
  | some ko =>
    cases ko <;> simp [hk] at ha
    rename_i t
    obtain ⟨t', ht', hr⟩ := (tcbStep_at hobj hl).2 t hk
    exact ⟨t'.tcbState, by simp [ht'], hr ha⟩

theorem mem_hIpc (hobj : ∀ x, IntegrityObj (IntegrityAtomic aag activate subjects (aag.objAbs x)) (σ.kheap x)
    (σ'.kheap x)) (p : ObjRef) :
    ∀ p', p ∈ authIpcBuffers σ' p' → aag.objAbs p' ∉ subjects → p ∈ authIpcBuffers σ p' := by
  intro p' hp hl
  unfold authIpcBuffers tcbOf at hp ⊢
  cases hk : σ'.kheap p' with
  | none => simp [hk] at hp
  | some ko =>
    cases ko <;> simp [hk] at hp
    rename_i t'
    obtain ⟨t, ht, f1, f2, _⟩ := (tcbStep_at hobj hl).1 t' hk
    simpa [ht, f1, f2] using hp

theorem mem_hVmb (hobj : ∀ x, IntegrityObj (IntegrityAtomic aag activate subjects (aag.objAbs x)) (σ.kheap x)
    (σ'.kheap x)) (p : ObjRef) :
    ∀ p', p ∈ vmRunBuffers σ' p' → aag.objAbs p' ∉ subjects → p ∈ vmRunBuffers σ p' := by
  intro p' hp hl
  unfold vmRunBuffers tcbOf at hp ⊢
  cases hk : σ'.kheap p' with
  | none => simp [hk] at hp
  | some ko =>
    cases ko <;> simp [hk] at hp
    rename_i t'
    obtain ⟨t, ht, f1, f2, _⟩ := (tcbStep_at hobj hl).1 t' hk
    simpa [ht, f1] using hp

end

/-! ### CDT and ASID clauses -/

theorem cdt_trans {S : Type} (own : S → Prop) (m1 m2 : S → Option S) (v1 v2 v3 : S → Option S × Bool)
    (e1 : ∀ q, (v1 q).1 = m1 q) (e2 : ∀ q, (v2 q).1 = m2 q)
    (h1 : ∀ q, IntegrityCdt own m1 q (v1 q) (v2 q)) (h2 : ∀ q, IntegrityCdt own m2 q (v2 q) (v3 q)) :
    ∀ q, IntegrityCdt own m1 q (v1 q) (v3 q) := by
  have key : ∀ pp q, CdtDesc m2 pp q → own pp → CdtAllowed own m1 q := by
    intro pp q hd ho
    induction hd with
    | refl => exact ⟨pp, Relation.ReflTransGen.refl, ho⟩
    | @tail r q _ step ih =>
      by_cases hq : v1 q = v2 q
      · obtain ⟨pp', d, o⟩ := ih
        have : m1 q = some r := by rw [← e1, hq, e2]; exact step
        exact ⟨pp', d.tail this, o⟩
      · exact Or.resolve_left (h1 q) hq
  intro q
  by_cases e : v1 q = v2 q
  · rcases h2 q with e' | ⟨pp, d, o⟩
    · exact Or.inl (e.trans e')
    · exact Or.inr (key pp q d o)
  · exact Or.inr (Or.resolve_left (h1 q) e)

theorem asids_trans {aag : PASA L} {subjects : Set L} {σ σ' σ'' : State Z}
    (h1 : ∀ x a, IntegrityAsids aag subjects x a σ σ') (h2 : ∀ x a, IntegrityAsids aag subjects x a σ' σ'') :
    ∀ x a, IntegrityAsids aag subjects x a σ σ'' := by
  intro x a
  refine ⟨fun hne => ?_, fun hx pool hp => ?_⟩
  · by_cases e1 : σ.archState.armAsidTable (asidHighBitsOf a) = σ'.archState.armAsidTable (asidHighBitsOf a)
    · exact (h2 x a).1 (fun e => hne (e1.trans e))
    · have f1 := (h1 x a).1 e1
      by_cases e2 : σ'.archState.armAsidTable (asidHighBitsOf a) = σ''.archState.armAsidTable (asidHighBitsOf a)
      · exact ⟨fun y hy => f1.1 y (e2 ▸ hy), f1.2⟩
      · exact (h2 x a).1 e2
  · obtain ⟨⟨pool1, hp1⟩, k1⟩ := (h1 x a).2 hx pool hp
    obtain ⟨⟨pool2, hp2⟩, k2⟩ := (h2 x a).2 hx pool1 hp1
    refine ⟨⟨pool2, hp2⟩, fun pool'' hp'' hne => ?_⟩
    by_cases hpp : pool = pool1
    · subst hpp
      have : pool2 = pool'' := by
        rw [hp2] at hp''
        simpa using hp''
      subst this
      obtain ⟨b, hb⟩ := k2 pool2 hp2 hne
      by_cases e : σ.archState.armAsidTable (asidHighBitsOf b) = σ'.archState.armAsidTable (asidHighBitsOf b)
      · exact ⟨b, e ▸ hb⟩
      · exact absurd ((h1 x b).1 e |>.1 x hb) hx
    · exact k1 pool1 hp1 hpp

/-! ### Transitivity -/

theorem IntegritySubjects.trans {aag : PASA L} {subjects : Set L} {activate : Prop} {σ σ' σ'' : State Z}
    (h1 : IntegritySubjects aag subjects activate σ σ') (h2 : IntegritySubjects aag subjects activate σ' σ'') :
    IntegritySubjects aag subjects activate σ σ'' where
  obj x := IntegrityObj.trans (h1.obj x) (h2.obj x)
  cdt := cdt_trans _ σ.cdt σ'.cdt (cdtView σ) (cdtView σ') (cdtView σ'') (fun _ => rfl) (fun _ => rfl)
    h1.cdt h2.cdt
  irq i := IntegrityIrq.trans (h1.irq i) (h2.irq i)
  rq d p := IntegrityRq.trans (h1.rq d p) (h2.rq d p)
  relq := IntegrityRelQ.trans h1.relq h2.relq
  mem x := IntegrityMem.trans (mem_hBackB h1.obj) (mem_hBack h1.obj) (mem_hBackV h1.obj) (mem_hIpc h1.obj x) (mem_hVmb h1.obj x) (mem_hFwd h2.obj) (h1.mem x) (h2.mem x)
  dev x := IntegrityDevice.trans (h1.dev x) (h2.dev x)
  asids := asids_trans h1.asids h2.asids
  hyp x := ⟨(h1.hyp x).1.trans (h2.hyp x).1, fun hl =>
    ⟨((h1.hyp x).2 hl).1.trans ((h2.hyp x).2 hl).1, VcpuRunRel.trans ((h1.hyp x).2 hl).2 ((h2.hyp x).2 hl).2⟩⟩
  fpu x := fun hl => (h1.fpu x hl).trans (h2.fpu x hl)

theorem Integrity.trans {aag : PASA L} {σ σ' σ'' : State Z} (h1 : Integrity aag σ σ') (h2 : Integrity aag σ' σ'') :
    Integrity aag σ σ'' := IntegritySubjects.trans h1 h2

end

end Fl4ProofsA64.P4
