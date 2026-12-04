/-
P3 (aarch64, A64-P3 Stage 3, Lift 2a): **the fine write set of Notification send waking a waiter**
(`send_signal_waitingW`), the last piece of `P3/Stage3SigWakeFootA` / `P3/Stage3SigWakeFoot2A` (split for memory).
No named premise; new module.
-/
import Fl4ProofsA64.P3.Stage3SigWakeFoot2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Notif
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched

noncomputable section


section
open Fl4SpecA64
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {N T : Set U64}
  {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

set_option linter.all false in
theorem waitingW_rest (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hF : SchedFootNA st ar N T SR DL Wr) (hP : NPlaced T N)
    (hAr : ∀ s (a : A) σ (t n : U64) (x : Fl4SpecA64.Tcb), NtfnStateRel N T (L.mem s) σ → SR s σ → t ∈ T →
      n ∈ N → σ.kheap (specPtr t) = some (.tcb x) → x.tcbState = .running → NotQueued σ (specPtr t) →
      L.mem s (affA t) = L.cpu s → DL s n → rustWakeTail st ar s a t n ⦃ r => r.2 = a ⦄) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ) {n : U64} (hn : n ∈ N)
    {x : Fl4SpecA64.Notification} (hk : σ.kheap (specPtr n) = some (.notification x)) {d : U64} {rest' : List U64}
    (hw : x.ntfnObj = .waitingNtfn ((d :: rest').map specPtr)) (badge : U64)
    (hon : ∀ e ∈ T, specPtr e ∈ (d :: rest').map specPtr → L.mem s (affA e) = L.cpu s) (hdl : DL s n)
    {Q : Set U64} (hQs : ∀ w ∈ T, specPtr w ∈ (d :: rest').map specPtr → w ∈ Q)
    (hst : stOf (L.mem s) n = 1#u64) (hQ : QueueRel (L.mem s) T .Ep (qOf (L.mem s) n) (d :: rest'))
    (hB : ∀ y ∈ d :: rest', BlockedOn (L.mem s) n y) (hd : d ∈ d :: rest') (hdT : d ∈ T)
    {xd : Fl4SpecA64.Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd)) {s1 : S}
    (h1 : QueueRel (L.mem s1) T .Ep (qOf (L.mem s1) n) ((d :: rest').erase d))
    (h2 : stOf (L.mem s1) n = (if (d :: rest').erase d = [] then 0#u64 else stOf (L.mem s) n))
    (h3 : QKeeps st N T n (d :: rest') s s1) :
    rustWake st ar s1 a d n badge ⦃ r =>
      r.2 = a ∧ ¬ (specWake (specPtr d) (specPtr n) badge.bv (updK σ (specPtr n) (.notification (afterDequeue x d)))).2 ∧
      ∃ σ', ((), σ') ∈ (specWake (specPtr d) (specPtr n) badge.bv (updK σ (specPtr n) (.notification (afterDequeue x d)))).1 ∧
        NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ∧
        FpW st Wr (fun b => SigWrA Q n b ∨ b = badgeRegA d) σ s r.1 ∧
        ((), σ') ∈ (specWake (specPtr d) (specPtr n) badge.bv
          (updK σ (specPtr n) (.notification (afterDequeue x d)))).1 ⦄ := by
  set σ1 := updK σ (specPtr n) (.notification (afterDequeue x d)) with hσ1
  have hQd : d ∈ Q := hQs d hdT (by simp)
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
  refine WP.spec_mono (wake_refinesW hH hO hF hP hAr (W := fun b => SigWrA Q n b ∨ b = badgeRegA d) s1 a σ1 hR1 hSR1 hdT hn hk1 hq1 badge hcls hnr hni
    ((hO.coreKeep _ _ _ _ hSR hSR1).onCore hdT (hon d hdT (by simp))) hR hSR hdl
    (NScK.updN hk (afterDequeue x d) rfl) (Or.inl (Or.inr ⟨d, hQd, Or.inl rfl⟩)) (Or.inr rfl)) ?_
  rintro r ⟨har, hnf, σ', hm, h1', h2', h3'⟩
  refine ⟨har, hnf, σ', hm, h1', h2', FpW.trans hF.back (FpW.of_w ?_)
    (ssz_updK_ntfn σ (specPtr n) (afterDequeue x d)) h3', hm⟩
  refine ⟨h3.foot.1, h3.foot.2.1, fun b hb hn' => h3.agree b hb (fun w hw => ?_) (fun e => ?_) (fun e => ?_)⟩
  · have hwQ : w ∈ Q := hQs w (hQ.mem w hw) (List.mem_map_of_mem hw)
    exact ⟨fun e => hn' (Or.inl (Or.inr ⟨w, hwQ, Or.inr (Or.inl e)⟩)),
      fun e => hn' (Or.inl (Or.inr ⟨w, hwQ, Or.inr (Or.inr e)⟩))⟩
  · refine hn' (Or.inl (Or.inl ?_))
    rw [e, epHeadA_eq, nfield_val (hP.ntfn n hn) (by simp)]; simp
  · refine hn' (Or.inl (Or.inl ?_))
    rw [e, epTSA_eq, nfield_val (hP.ntfn n hn) (by simp)]; simp



set_option linter.all false in
theorem send_signal_waitingW (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hF : SchedFootNA st ar N T SR DL Wr) (hP : NPlaced T N)
    (hAr : ∀ s (a : A) σ (t n : U64) (x : Fl4SpecA64.Tcb), NtfnStateRel N T (L.mem s) σ → SR s σ → t ∈ T →
      n ∈ N → σ.kheap (specPtr t) = some (.tcb x) → x.tcbState = .running → NotQueued σ (specPtr t) →
      L.mem s (affA t) = L.cpu s → DL s n → rustWakeTail st ar s a t n ⦃ r => r.2 = a ⦄) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ) {n : U64} (hn : n ∈ N)
    {x : Fl4SpecA64.Notification} (hk : σ.kheap (specPtr n) = some (.notification x)) {q : List Fl4SpecA64.ObjRef}
    (hw : x.ntfnObj = .waitingNtfn q) (badge : U64)
    (hon : ∀ d ∈ T, specPtr d ∈ q → L.mem s (affA d) = L.cpu s) (hdl : DL s n)
    {Q : Set U64} (hQs : ∀ w ∈ T, specPtr w ∈ q → w ∈ Q) :
    notification.send_signal st ar s a n badge ⦃ r => r.2 = a ∧ ¬ (Fl4SpecA64.sendSignal (specPtr n) badge.bv σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.sendSignal (specPtr n) badge.bv σ).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ∧
        ∃ d ∈ T, ∃ rest : List Fl4SpecA64.ObjRef, q = specPtr d :: rest ∧
        FpW st Wr (fun b => SigWrA Q n b ∨ b = badgeRegA d) σ s r.1 ∧
        ((), σ') ∈ (specWake (specPtr d) (specPtr n) badge.bv
          (updK σ (specPtr n) (.notification (afterDequeue x d)))).1 ⦄ := by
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
  have hspec : Fl4SpecA64.sendSignal (specPtr n) badge.bv σ = specWake (specPtr d) (specPtr n) badge.bv (updK σ (specPtr n) (.notification (afterDequeue x d))) := by
    unfold Fl4SpecA64.sendSignal
    rw [nd_bind_one (getNotification_eq hk)]
    simp only [hw]
    unfold Fl4SpecA64.updateWaitingNtfn
    rw [nd_bind_one (assert_true (by simp) σ), nd_pure_bind', List.map_cons, the_head,
      nd_bind_one (tcbNtfnDequeue_eq hk hmem)]
    rfl
  rw [hspec]
  have hQd : d ∈ Q := hQs d hdT (by simp)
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
  refine WP.spec_mono (waitingW_rest hH hO hF hP hAr s a σ hR hSR hn hk hw badge hon hdl hQs hst hQ hB hd hdT hkd h1 h2 h3) ?_
  rintro r ⟨har, hnf, σ', hm, h1', h2', hfp, hm'⟩
  exact ⟨har, hnf, σ', hm, h1', h2', d, hdT, rest.map specPtr, by simp, hfp, hm'⟩

end

end

end Fl4ProofsA64.P3.Notif
