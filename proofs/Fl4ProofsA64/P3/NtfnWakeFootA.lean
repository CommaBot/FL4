/-
P3 (aarch64, A64-P3 Stage-3 integration, D8/T1 step 2): **the footprint twins of the notification wake chain**
(`set_thread_state_ntfn`, `set_thread_state_running`, `wake_after_state`, `wake_from_state`, `wake_spine`,
`wake_refines`, `send_signal_waiting`), generated from `NtfnWakeA` by `WS/handoff/tools/gen_ntfnwakefoot.py`: the
same proofs with `hF : SchedFootNA`, `WP.spec_and` at each scheduler operation and `FpNA` in the post. The ratified
statements are unchanged (the originals have other users).

No named premise.
-/
import Fl4ProofsA64.P3.NtfnWakeA
import Fl4ProofsA64.P3.SchedFootNA
import Fl4ProofsA64.P3.EpFootHelpA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Notif
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched

noncomputable section

theorem ssz_updK_ntfn (σ : Fl4SpecA64.State Unit) (p : Fl4SpecA64.ObjRef) (x : Fl4SpecA64.Notification) :
    SSzA σ (updK σ p (.notification x)) := fun q y n h => by
  rw [updK_kheap] at h
  by_cases e : q = p
  · subst e; rw [Function.update_self] at h; cases h
  · rw [Function.update_of_ne e] at h; exact ⟨y, h⟩

section Wake
open Fl4SpecA64
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {N T : Set U64}
  {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

theorem set_thread_state_ntfnF (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hF : SchedFootNA st ar N T SR DL Wr) (hP : NPlaced T N) (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ n ∈ N, ∀ z, σ.kheap (specPtr n) = some (.notification z) → (specPtr t) ∉ z.ntfnObj.ntfnQueue)
    (ts : Fl4SpecA64.ThreadState) (hts : ∀ n, ts ≠ .blockedOnNotification n) (code : U64)
    (hcode : code.val = tsCode ts) (hNB : Endp.NoBlockE σ (updK σ (specPtr t) (.tcb { x with tcbState := ts }))) :
    sched.set_thread_state st s t code ⦃ s' =>
      NtfnStateRel N T (L.mem s') (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)) ∧
      SR s' (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)) ∧
      FpNA st N T Wr σ s s' ⦄ := by
  unfold sched.set_thread_state
  step with obj.Tcb.set_state.spec as ⟨s1, s1_post⟩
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
  refine WP.spec_mono (WP.spec_and (hO.scheduleTcb _ _ t hR1 hSR1 ht) (hF.scheduleTcb _ _ t hR1 hSR1 ht)) ?_
  rintro s2 ⟨⟨hf, hS⟩, hw2⟩
  exact ⟨hR1.frame hP hf (KView.stsAct _ _), hS,
    FpNA.trans hF.back (FpNA.of_nw hw.foot) (Endp.ssz_updK_tcb σ _ _) (FpNA.of_wr hw2)⟩

theorem set_thread_state_runningF (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hF : SchedFootNA st ar N T SR DL Wr) (hP : NPlaced T N) (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ n ∈ N, ∀ z, σ.kheap (specPtr n) = some (.notification z) → (specPtr t) ∉ z.ntfnObj.ntfnQueue)
    (hcls : inClassR x.tcbState x.tcbFault ∨ RelIfBound σ (specPtr t)) (hni : x.tcbState ≠ .idleThreadState) :
    sched.set_thread_state st s t sched.TS_RUNNING ⦃ s' =>
      NtfnStateRel N T (L.mem s') (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running })) (specPtr t)) ∧
      SR s' (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running })) (specPtr t)) ∧
      FpNA st N T Wr σ s s' ⦄ :=
  set_thread_state_ntfnF hH hO hF hP s σ hR hSR ht hk hq .running (fun _ h => by cases h) sched.TS_RUNNING
    (by rw [tsVals.1]; rfl) (Endp.NoBlockE.updT hk _ (Or.inr (Or.inl ⟨rfl, hni, hcls⟩)))

theorem wake_after_stateF (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hF : SchedFootNA st ar N T SR DL Wr) (hP : NPlaced T N) (s2 : S)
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
        Fl4SpecA64.badge_register badge.bv)))).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ∧ FpNA st N T Wr σ2 s2 r.1 ⦄ := by
  step with Endp.obj.Tcb.set_reg.spec as ⟨s3, s3_post⟩
  subst s3_post
  obtain ⟨hR3, hW3, hS3⟩ := set_badge_reg_rel hP hR2 ht hk2 badge
  have hSR3 := hH.stable _ _ _ _ hSR2 hW3 hS3 (Endp.NoBlockE.tcbK hk2 (setReg x Fl4SpecA64.badge_register badge.bv) rfl rfl)
  have hk3 : (updK σ2 (specPtr t) (.tcb (setReg x Fl4SpecA64.badge_register badge.bv))).kheap (specPtr t) =
      some (.tcb (setReg x Fl4SpecA64.badge_register badge.bv)) := by rw [updK_kheap, Function.update_self]
  have hNQ3 : NotQueued (updK σ2 (specPtr t) (.tcb (setReg x Fl4SpecA64.badge_register badge.bv))) (specPtr t) :=
    hNQ
  have hK3 : NScK σ0 (updK σ2 (specPtr t) (.tcb (setReg x Fl4SpecA64.badge_register badge.bv))) :=
    hK.trans (NScK.upd (fun z h => by rw [hk2] at h; cases h) _)
  have hcore := (hO.coreKeep _ _ _ _ hSR2 hSR3).onCore ht hon
  have hdl3 := hO.donLocalKeep _ _ _ _ n hn hR0 hR3 hSR0 hSR3 (nsc_word hR0 hR3 hn hK3) hdl
  refine WP.spec_mono (WP.spec_and (hO.wakeTail _ a _ t n _ hR3 hSR3 ht hn hk3 hrun hNQ3 hcore hdl3)
    (hF.wakeTail _ a _ t n _ hR3 hSR3 ht hn hk3 hrun hNQ3 hcore hdl3)) ?_
  rintro r ⟨⟨hnf, σ', hmem, hf, hv, hS⟩, hw⟩
  exact ⟨hnf, σ', hmem, hR3.frame hP hf hv, hS,
    FpNA.trans hF.back (FpNA.of_nw hW3) (Endp.ssz_updK_tcb σ2 _ _) (FpNA.of_wr hw)⟩

theorem wake_from_stateF (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hF : SchedFootNA st ar N T SR DL Wr) (hP : NPlaced T N) (s : S) (a : A)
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
        Fl4SpecA64.badge_register badge.bv)))).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ∧
        FpNA st N T Wr (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running })) (specPtr t)) s2 r.1 ⦄ := by
  have h0 := hH.notQueued s σ t x hSR hk hnr
  have hNQ : NotQueued (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running })) (specPtr t)) (specPtr t) :=
    ⟨fun d p => by rw [stsAct_readyQueues]; exact h0.1 d p, by rw [stsAct_releaseQueue]; exact h0.2⟩
  have hk2 : (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running })) (specPtr t)).kheap (specPtr t) =
      some (.tcb { x with tcbState := .running }) := by rw [stsAct_kheap, updK_kheap, Function.update_self]
  exact wake_after_stateF hH hO hF hP s2 a _ hR2 hSR2 ht hn hk2 rfl hNQ badge
    ((hO.coreKeep _ _ _ _ hSR hSR2).onCore ht hon) hR0 hSR0 hdl
    (hK.trans ((NScK.upd (fun z h => by rw [hk] at h; cases h) _).trans (NScK.of_kheap (stsAct_kheap _ _))))

theorem wake_spineF (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hF : SchedFootNA st ar N T SR DL Wr) (hP : NPlaced T N) (s : S) (a : A)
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
        Fl4SpecA64.badge_register badge.bv)))).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ∧
        FpNA st N T Wr (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running })) (specPtr t)) s2 r.1 ⦄) :
    rustWake st ar s a t n badge ⦃ r => ¬ (specWake (specPtr t) (specPtr n) badge.bv σ).2 ∧
      ∃ σ', ((), σ') ∈ (specWake (specPtr t) (specPtr n) badge.bv σ).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ∧
        FpNA st N T Wr σ s r.1 ⦄ := by
  rw [specWake_eq hk badge.bv]
  unfold rustWake
  refine WP.spec_bind (set_thread_state_runningF hH hO hF hP s σ hR hSR ht hk hq hcls hni) ?_
  rintro s2 ⟨hR2, hSR2, hfp2⟩
  refine WP.spec_mono (hcut s2 hR2 hSR2) ?_
  rintro r ⟨hnf, σ', hm, h1, h2, h3⟩
  exact ⟨hnf, σ', hm, h1, h2,
    FpNA.trans hF.back hfp2 ((Endp.ssz_updK_tcb σ _ _).trans (Endp.ssz_stsAct _ _)) h3⟩

theorem wake_refinesF (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hF : SchedFootNA st ar N T SR DL Wr) (hP : NPlaced T N) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ) {t n : U64} (ht : t ∈ T)
    (hn : n ∈ N) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ n ∈ N, ∀ z, σ.kheap (specPtr n) = some (.notification z) → (specPtr t) ∉ z.ntfnObj.ntfnQueue) (badge : U64)
    (hcls : inClassR x.tcbState x.tcbFault ∨ RelIfBound σ (specPtr t)) (hnr : Fl4SpecA64.runnable x.tcbState = false)
    (hni : x.tcbState ≠ .idleThreadState) (hon : L.mem s (affA t) = L.cpu s) {s0 : S}
    {σ0 : Fl4SpecA64.State Unit} (hR0 : NtfnStateRel N T (L.mem s0) σ0) (hSR0 : SR s0 σ0) (hdl : DL s0 n)
    (hK : NScK σ0 σ) :
    rustWake st ar s a t n badge ⦃ r => ¬ (specWake (specPtr t) (specPtr n) badge.bv σ).2 ∧
      ∃ σ', ((), σ') ∈ (specWake (specPtr t) (specPtr n) badge.bv σ).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ∧
        FpNA st N T Wr σ s r.1 ⦄ :=
  wake_spineF hH hO hF hP s a σ hR hSR ht hk hq badge hcls hni
    (fun s2 hR2 hSR2 => wake_from_stateF hH hO hF hP s a σ hSR ht hn hk badge hnr hon hR0 hSR0 hdl hK s2 hR2 hSR2)

end Wake

section
open Fl4SpecA64
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {N T : Set U64}
  {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

theorem send_signal_waitingF (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hF : SchedFootNA st ar N T SR DL Wr) (hP : NPlaced T N) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ) {n : U64} (hn : n ∈ N)
    {x : Fl4SpecA64.Notification} (hk : σ.kheap (specPtr n) = some (.notification x)) {q : List Fl4SpecA64.ObjRef}
    (hw : x.ntfnObj = .waitingNtfn q) (badge : U64)
    (hon : ∀ d ∈ T, specPtr d ∈ q → L.mem s (affA d) = L.cpu s) (hdl : DL s n) :
    notification.send_signal st ar s a n badge ⦃ r => ¬ (Fl4SpecA64.sendSignal (specPtr n) badge.bv σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.sendSignal (specPtr n) badge.bv σ).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ∧
        FpNA st N T Wr σ s r.1 ⦄ := by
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
  step with obj.Ntfn.state.spec as ⟨nst, nst_post⟩
  have hsw : nst = obj.NTFN_WAITING := by rw [nst_post]; exact stOf_waiting (q := _) hx.obj hw
  simp only [hsw, ntfn_consts.1, ntfn_consts.2.1, show (1#u64 : U64) ≠ 0#u64 by decide, ↓reduceIte]
  step with notification.get_queue.spec as ⟨q, q_post⟩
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
  refine WP.spec_mono (wake_refinesF hH hO hF hP s1 a σ1 hR1 hSR1 hdT hn hk1 hq1 badge hcls hnr hni
    ((hO.coreKeep _ _ _ _ hSR hSR1).onCore hdT (hon d hdT (by simp))) hR hSR hdl
    (NScK.updN hk (afterDequeue x d) rfl)) ?_
  rintro r ⟨hnf, σ', hm, h1', h2', h3'⟩
  exact ⟨hnf, σ', hm, h1', h2',
    FpNA.trans hF.back (FpNA.of_nw h3.foot) (ssz_updK_ntfn σ (specPtr n) (afterDequeue x d)) h3'⟩

end

end

end Fl4ProofsA64.P3.Notif
