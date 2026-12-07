/-
P4 (DESIGN.md §9), S1, AArch64: **the wake-up, part 5: scheduling-context donation, and `updateWaitingNtfn`.**
`maybeDonateSc_ivh`: the donation is one `scNtfnDonate` step on the context and extends the woken thread's `tcbNtfnWake`
step with the binding; both edges are in the policy by `PolicyWf`'s donation closure. `updateWaitingNtfn_iv`: waking
the head of a waiting notification's queue is integrity-respecting and keeps `SigInv`. Tags: [J] `NtfnQueueBlockedA`
(inside `SigInv`), [S] `Inv0`; `hauth` is the signaller's `notify` authority. No other premises.
-/
import Fl4ProofsA64.P4.AcWake4

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L} {S : Set ObjRef}

instance (f : Notification → Option ObjRef) (n : ObjRef) : IsRO (getNtfnObjRef f n : SMonad Z (Option ObjRef)) :=
  ⟨fun σ x hx => by obtain ⟨_, _, rfl⟩ := getNtfnObjRef_mem hx; rfl⟩

theorem IVH.when' {σ0 : State Z} {P : State Z → Prop} {Q : Unit → State Z → Prop} (c : Prop) (d : Decidable c)
    {m : SMonad Z Unit} (h : c → IVH aag σ0 P m Q) (hn : ¬ c → ∀ s, P s → Hold aag σ0 s ∧ Q () s) :
    IVH aag σ0 P (@NonDet.when _ c d m) Q := by
  unfold NonDet.when
  by_cases hc : c
  · letI := d; rw [if_pos hc]; exact h hc
  · letI := d; rw [if_neg hc]; exact IVH.ofRO _ (fun s hs => (hn hc s hs).1) fun s x hs hx => by
      have : x = ((), s) := hx
      rw [this]; exact (hn hc s hs).2

theorem IVH.pull {σ0 : State Z} {α : Type} {φ : Prop} {P : State Z → Prop} {Q : α → State Z → Prop}
    {m : SMonad Z α} (hp : ∀ σ, P σ → φ) (h : φ → IVH aag σ0 P m Q) : IVH aag σ0 P m Q :=
  fun σ hs x hx => h (hp σ hs) σ hs x hx

theorem IVH.assoc {σ0 : State Z} {α β γ : Type} {P : State Z → Prop} {Q : γ → State Z → Prop} {a : SMonad Z α}
    {b : α → SMonad Z β} {f : β → SMonad Z γ} (h : IVH aag σ0 P ((a >>= b) >>= f) Q) :
    IVH aag σ0 P (a >>= fun u => b u >>= f) Q := by
  intro σ hs x hx
  obtain ⟨y, hy, z, hz, hx'⟩ := hx
  exact h σ hs x ⟨z, ⟨y, hy, hz⟩, hx'⟩

theorem maybeDonateSc_ivh (hm : aag.mayEditReadyQueues) (d n : ObjRef)
    (hauth : (aag.subject, .notify, aag.objAbs n) ∈ aag.policy) (σ0 : State Z) (t0 : Tcb)
    (h0 : σ0.kheap d = some (.tcb t0)) (hb : t0.tcbState = .blockedOnNotification n)
    (hrecv : (aag.objAbs d, .receive, aag.objAbs n) ∈ aag.policy) :
    IVH aag σ0 (fun σ => Hold aag σ0 σ ∧ (SigInv aag S σ ∧ NotQueued S d σ) ∧
        ∃ regs, σ.kheap d = some (.tcb { t0 with tcbArch := setRegs t0.tcbArch regs, tcbState := .running }))
      (maybeDonateSc d n : SMonad Z Unit) (fun _ σ => SigInv aag S σ ∧ NotQueued S d σ) := by
  unfold maybeDonateSc
  refine IVH.bind (Q' := fun o σ => (SigInv aag S σ ∧ NotQueued S d σ) ∧ (∃ regs, σ.kheap d = some
        (.tcb { t0 with tcbArch := setRegs t0.tcbArch regs, tcbState := .running })) ∧ o = t0.tcbSchedContext)
    (IVH.ofRO _ (fun σ hs => hs.1) fun σ x hs hx => ?_) fun o => ?_
  · obtain ⟨t, ht, rfl⟩ := getTcbObjRef_mem hx
    obtain ⟨_, hK, regs, hk⟩ := hs
    rw [hk] at ht; cases ht
    exact ⟨hK, ⟨regs, hk⟩, rfl⟩
  refine IVH.when' _ _ (fun hnone => ?_) fun _ σ hs => ⟨hs.1, hs.2.1⟩
  refine IVH.pull (φ := t0.tcbSchedContext = none) (fun σ hs => by rw [← hs.2.2.2]; exact hnone) fun hsc0 => ?_
  refine IVH.bind (Q' := fun osc σ => ((SigInv aag S σ ∧ NotQueued S d σ) ∧ (∃ regs, σ.kheap d = some
        (.tcb { t0 with tcbArch := setRegs t0.tcbArch regs, tcbState := .running }))) ∧
        ∃ y, σ.kheap n = some (.notification y) ∧ osc = y.ntfnSc)
    (IVH.ofRO _ (fun σ hs => hs.1) fun σ x hs hx => ?_) fun osc => ?_
  · obtain ⟨y, hy, rfl⟩ := getNtfnObjRef_mem hx
    exact ⟨⟨hs.2.1, hs.2.2.1⟩, y, hy, rfl⟩
  cases osc with
  | none =>
    unfold NonDet.maybeM
    exact IVH.ofRO _ (fun σ hs => hs.1) fun σ x hs hx => hs.2.1.1
  | some sc =>
    unfold NonDet.maybeM
    dsimp only
    refine IVH.pull (φ := (aag.objAbs n, .sigDonate, aag.objAbs sc) ∈ aag.policy)
      (fun σ hs => by
        obtain ⟨y, hy, he⟩ := hs.2.2
        exact hs.2.1.1.1.pas.objs _ _ _ (.ntfnSc n sc ⟨y, hy, he.symm⟩)) fun e2 => ?_
    refine IVH.pull (φ := (aag.objAbs sc, .schedBind, aag.objAbs d) ∈ aag.policy)
      (fun σ hs => PolicyWf.donate hs.2.1.1.1.pas.wf hrecv e2) fun e3 => ?_
    refine IVH.bind (Q' := fun st σ => ((SigInv aag S σ ∧ NotQueued S d σ) ∧ (∃ regs, σ.kheap d = some
          (.tcb { t0 with tcbArch := setRegs t0.tcbArch regs, tcbState := .running }))) ∧
          ∃ s k, σ.kheap sc = some (.schedContext s k) ∧ st = s.scTcb)
      (IVH.ofRO _ (fun σ hs => hs.1) fun σ x hs hx => ?_) fun st => ?_
    · obtain ⟨s, k, hk, rfl⟩ := getScObjRef_mem hx
      exact ⟨hs.2.1, s, k, hk, rfl⟩
    refine IVH.when' _ _ (fun hst => ?_) fun _ σ hs => ⟨hs.1, hs.2.1.1⟩
    refine IVH.bind (Q' := fun _ σ => SigInv aag S σ ∧ NotQueued S d σ) ?_ fun _ => ?_
    swap
    · refine IVH.ofFC hm (inferInstance : IsFC _).fc (fun σ hs => hs.1) ?_
      rintro σ x ⟨hh, hK⟩ hx
      have hf := (inferInstance : IsFC (schedContextResume (Z := Z) sc)).fc σ x hx
      exact ⟨hK.1.of_frameC hf, hK.2.of_frameC hf⟩
    unfold schedContextDonate
    refine IVH.bind (Q' := fun fo σ => (((SigInv aag S σ ∧ NotQueued S d σ) ∧ (∃ regs, σ.kheap d = some
          (.tcb { t0 with tcbArch := setRegs t0.tcbArch regs, tcbState := .running }))) ∧
          ∃ s k, σ.kheap sc = some (.schedContext s k) ∧ s.scTcb = none) ∧ fo = none)
      (IVH.ofRO _ (fun σ hs => hs.1) fun σ x hs hx => ?_) fun fo => ?_
    · obtain ⟨s, k, hk, rfl⟩ := getScObjRef_mem hx
      obtain ⟨_, hK, s', k', hk', hs'⟩ := hs
      rw [hk'] at hk; cases hk
      exact ⟨⟨hK, _, _, hk', by rw [← hs']; exact hst⟩, by rw [← hs']; exact hst⟩
    refine IVH.bind (Q' := fun _ σ => ((SigInv aag S σ ∧ NotQueued S d σ) ∧ (∃ regs, σ.kheap d = some
          (.tcb { t0 with tcbArch := setRegs t0.tcbArch regs, tcbState := .running }))) ∧
          ∃ s k, σ.kheap sc = some (.schedContext s k) ∧ s.scTcb = none)
      (IVH.when' _ _ (fun hc σ hs => absurd hs.2.2 hc) fun _ σ hs => ⟨hs.1, hs.2.1⟩) fun _ => ?_
    refine IVH.bind (Q' := fun _ σ => (SigInv aag S σ ∧ NotQueued S d σ) ∧ (∃ regs, σ.kheap d = some
          (.tcb { t0 with tcbArch := setRegs t0.tcbArch regs, tcbState := .running }))) ?_ fun _ => ?_
    · unfold setScObjRef updateSchedContext
      refine IVH.bind (Q' := fun obj σ => (((SigInv aag S σ ∧ NotQueued S d σ) ∧ (∃ regs, σ.kheap d = some
            (.tcb { t0 with tcbArch := setRegs t0.tcbArch regs, tcbState := .running }))) ∧
            ∃ s k, σ.kheap sc = some (.schedContext s k) ∧ s.scTcb = none) ∧ σ.kheap sc = some obj)
        (IVH.ofRO _ (fun σ hs => hs.1) fun σ x hs hx => ⟨hs.2, (getObject_mem hx).1⟩) fun obj => ?_
      cases obj
      case schedContext s k =>
        refine IVH.setObject_rule hm σ0 sc _ (fun σ hs => ?_) fun σ hs => ?_
        · obtain ⟨hh, hQ, hk⟩ := hs
          have hfree0 : s.scTcb = none := by
            obtain ⟨s0, k0, hk0, hf0⟩ := hQ.2
            have e := KernelObject.schedContext.inj (Option.some.inj (hk0.symm.trans hk))
            rw [← e.1]; exact hf0
          refine ⟨hh, hQ, hk, trivial, trivial, fun hw => rfl, ?_⟩
          refine Relation.ReflTransGen.tail (hh.int.obj sc) ?_
          rw [hk]
          exact IntegrityAtomic.scNtfnDonate s k (some d) n aag.subject rfl hauth e2 hfree0 ⟨d, rfl, hrecv⟩
        · obtain ⟨_, ⟨⟨hK, regs, hd⟩, _⟩, hk⟩ := hs
          have hne : d ≠ sc := by
            intro e; rw [e, hk] at hd; cases hd
          refine ⟨⟨hK.1.of_scTcbSet hk rfl rfl rfl rfl e3, ?_⟩, regs, ?_⟩
          · intro m y q2 hmS hm' hy
            refine hK.2 m y q2 hmS ?_ hy
            by_cases hx : m = sc
            · subst hx; simp only [Function.update_self] at hm'; cases hm'
            · simpa only [Function.update_of_ne hx] using hm'
          · show Function.update _ _ _ d = _
            rw [Function.update_of_ne hne]; exact hd
      all_goals
        intro σ hs
        obtain ⟨_, ⟨_, s, k, h1, -⟩, h2⟩ := hs
        rw [h1] at h2
        cases h2
    · unfold setTcbObjRef
      refine IVH.threadSet_obj hm σ0 _ d (fun σ hs => hs.1) ?_ ?_
      · rintro σ t ⟨hh, hK, regs, hk⟩ hkt
        rw [hk] at hkt; cases hkt
        refine ⟨?_, fun hw => rfl⟩
        rw [h0]
        exact wake_chain hauth hrecv hb regs (some sc) t0.tcbFault (Or.inr ⟨hsc0, sc, rfl, e2⟩) (Or.inl rfl)
      · rintro σ t ⟨hh, hK, regs, hk⟩ hkt
        rw [hk] at hkt; cases hkt
        exact SigInv.of_tcbScBind hK.1 hK.2 hk rfl rfl rfl rfl e3

theorem updateWaitingNtfn_iv (hm : aag.mayEditReadyQueues) (n : ObjRef) (queue : List ObjRef) (badge : Badge)
    (hauth : (aag.subject, .notify, aag.objAbs n) ∈ aag.policy) (hnS : n ∈ S) :
    IV aag (fun σ => SigInv aag S σ ∧ ∃ x q, σ.kheap n = some (.notification x) ∧ x.ntfnObj = .waitingNtfn q)
      (updateWaitingNtfn n queue badge : SMonad Z Unit) (fun _ σ => SigInv aag S σ) := by
  unfold updateWaitingNtfn
  refine IV.bind (Q' := fun _ σ => SigInv aag S σ ∧ ∃ x q, σ.kheap n = some (.notification x) ∧
      x.ntfnObj = .waitingNtfn q) (IV.assert' _ fun σ hs _ => hs) fun _ => ?_
  refine IV.bind (Q' := fun _ σ => SigInv aag S σ ∧ ∃ x q, σ.kheap n = some (.notification x) ∧
      x.ntfnObj = .waitingNtfn q) (IV.pure _ fun σ hs => hs) fun dest => ?_
  refine IV.bind (tcbNtfnDequeue_iv hm dest n hauth hnS) fun _ => ?_
  refine IVH.toIV fun σ0 hP => ?_
  obtain ⟨hI, ⟨t0, h0, hb⟩, hnq⟩ := hP
  have hrecv := recv_edge hI.pas h0 hb
  refine IVH.assoc ?_
  refine IVH.bind (Q' := fun _ σ => (SigInv aag S σ ∧ NotQueued S dest σ) ∧ ∃ regs, σ.kheap dest = some
      (.tcb { t0 with tcbArch := setRegs t0.tcbArch regs, tcbState := .running }))
    (IVH.conseq (wakeRegs_ivh hm dest n badge hauth σ0 t0 h0 hb hI hnq) (fun σ hs => ⟨hs.1, hs.2.1⟩)
      fun _ _ h => h) fun _ => ?_
  refine IVH.bind (Q' := fun _ σ => SigInv aag S σ ∧ NotQueued S dest σ)
    (maybeDonateSc_ivh hm dest n hauth σ0 t0 h0 hb hrecv) fun _ => ?_
  refine IVH.ofFC hm (inferInstance : IsFC _).fc (fun σ hs => hs.1) ?_
  intro σ x hs hx
  have hf : FrameC σ x.2 := (inferInstance : IsFC _).fc σ x hx
  exact hs.2.1.of_frameC hf

end

end Fl4ProofsA64.P4
