/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **the narrow write set of a blocking receive on a notification**
(`receive_signal_block`'s sibling; the ratified statement is unchanged).

* **`receive_signal_block_narrowA`**: a blocking `receive_signal` on an idle or waiting notification writes the
  caller's state and block words, the scheduler's words (`Wr`: `schedule_tcb`, `maybe_return_sched_context`), the
  notification's two queue words and the `Ep` links of the caller and the queue. The arch state is unchanged.

No named premise. New module.
-/
import Fl4ProofsA64.P3.NtfnBlockA
import Fl4ProofsA64.P3.SchedFootNA
import Fl4ProofsA64.P3.NtfnWakeFootA
import Fl4ProofsA64.P3.EpFootHelpA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Notif
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
  {N T : Set U64} {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

/-- The write set of a blocking receive on a notification (module docstring). -/
def NtfnBlkFpA (Wr : Fl4SpecA64.State Unit → S → U64 → Prop) (σ : Fl4SpecA64.State Unit) (s : S) (t n : U64)
    (xs : List U64) (b : U64) : Prop :=
  (b = stA t ∨ b = tBlockA t) ∨ Wr σ s b ∨ (b = epHeadA n ∨ b = epTSA n) ∨
    ∃ w ∈ t :: xs, b = nextA .Ep w ∨ b = prevA .Ep w

/-- **Blocking `receive_signal`'s narrow write set** (module docstring). -/
theorem receive_signal_block_narrowA (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL)
    (hF : SchedFootNA st ar N T SR DL Wr) (hP : NPlaced T N)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : ∀ m, xt.tcbState ≠ .blockedOnNotification m)
    {n : U64} (hn : n ∈ N) {x : Fl4SpecA64.Notification} (hk : σ.kheap (specPtr n) = some (.notification x))
    (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b)
    {xs : List U64} (hQ : QueueRel (L.mem s) T .Ep (qOf (L.mem s) n) xs)
    (hxs : x.ntfnObj.ntfnQueue = xs.map specPtr)
    (hsorted : PrioSorted (fun y => L.mem s (prioA y)) xs)
    (hAR : ActReady σ) (hNQ : NotQueued σ (specPtr t))
    (hRB : RelIfBound σ (specPtr t)) (hsane : ∀ u, σ.schedulerAction = .switchThread u → u ≠ (specPtr t))
    (hnidle : (specPtr t) ≠ σ.idleThread) :
    notification.receive_signal st ar s a t n true ⦃ r =>
      r.2 = a ∧ WritesIn st s r.1 (NtfnBlkFpA Wr σ s t n xs) ⦄ := by
  have hx := hR.at_ntfn hn hk
  have hxt := hR.at_tcb ht hkt
  have hnm := not_member hR ht hkt hnb
  have hst : stOf (L.mem s) n = obj.NTFN_IDLE ∨ stOf (L.mem s) n = obj.NTFN_WAITING := by
    cases h : x.ntfnObj with
    | idleNtfn => exact Or.inl (stOf_idle (T := T) (h ▸ hx.obj) rfl)
    | waitingNtfn q => exact Or.inr (stOf_waiting (T := T) (h ▸ hx.obj) rfl)
    | activeNtfn b => exact absurd h (hna b)
  have htxs : t ∉ xs := fun h => hnm n hn x hk (by rw [hxs]; exact List.mem_map_of_mem h)
  set x1 : Fl4SpecA64.Tcb := { xt with tcbState := .blockedOnNotification (specPtr n) }
  set σ1 := updK σ (specPtr t) (.tcb x1)
  set s2 := L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_NTFN) (tBlockA t) n
  obtain ⟨hw1, hoth1⟩ := twr_wr (st := st) hP ht (K := 3328#u64) (Or.inl rfl) s sched.TS_BLOCKED_ON_NTFN
  obtain ⟨hw2, hoth2⟩ := twr_wr (st := st) hP ht (K := 3336#u64) (Or.inr (Or.inl rfl))
    (L.wr s (stA t) sched.TS_BLOCKED_ON_NTFN) n
  rw [← stA_eq] at hw1 hoth1
  rw [← tBlockA_eq] at hw2 hoth2
  have hw := hw1.trans hw2
  have W2 : WritesIn st s s2 (fun b => b = stA t ∨ b = tBlockA t) :=
    ⟨by simp only [s2, LawfulStore.ksb_wr], by simp only [s2, LawfulStore.cpu_wr], fun b hb hnb' => by
      show L.mem (L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_NTFN) (tBlockA t) n) b = L.mem s b
      rw [rd_wr_ne (foot_blk hP ht).1 hb (Ne.symm fun h => hnb' (Or.inr h)),
        rd_wr_ne (foot_st hP ht).1 hb (Ne.symm fun h => hnb' (Or.inl h))]⟩
  have hR1 : NtfnStateRel N T (L.mem s2) σ1 := by
    refine hR.upd_tcb ht _ hw.ntfn hw.tcb hw.links (Or.inl hnm) ⟨?_, ?_, ?_, ?_⟩
    · show (L.mem s2 (stA t)).val = 6
      rw [stA_eq, hoth2 _ (by simp) (by simp) (by simp), ← stA_eq, rd_wr_eq (foot_st hP ht).1, six_val]
    · intro m hm
      cases hm
      show specPtr (L.mem s2 (tBlockA t)) = (specPtr n)
      rw [rd_wr_eq (foot_blk hP ht).1]
    · show (L.mem s2 (badgeRegA t)).bv = badgeOf xt
      rw [badgeRegA_eq, hoth2 _ (by simp) (by simp) (by simp), hoth1 _ (by simp) (by simp) (by simp),
        ← badgeRegA_eq]; exact hxt.badge
    · show (L.mem s2 (prioA t)).val = xt.tcbPriority.toNat
      rw [prioA_eq', hoth2 _ (by simp) (by simp) (by simp), hoth1 _ (by simp) (by simp) (by simp),
        ← prioA_eq']; exact hxt.prio
  have hSR1 := hH.block _ _ _ _ t hSR hNQ hRB hsane hnidle hw.foot (NtfnStep.tcb hkt (.blockedOnNotification (specPtr n)) xt.tcbArch)
    (fun p x y h1 h2 hp => by
      simp only [Function.update_apply, hp, ↓reduceIte] at h2; rw [h1] at h2; cases h2; exact ⟨rfl, id⟩)
  have hnt : (specPtr n) ≠ (specPtr t) := by intro e; rw [e, hkt] at hk; cases hk
  obtain ⟨σ2, hσ2⟩ : ∃ σ2, stsAct σ1 (specPtr t) = σ2 := ⟨_, rfl⟩
  have hkh2 : σ2.kheap = σ1.kheap := by rw [← hσ2, stsAct_kheap]
  have hk2 : σ2.kheap (specPtr n) = some (.notification x) := by
    rw [hkh2]; simp [σ1, hnt, hk]
  have hkt2 : σ2.kheap (specPtr t) = some (.tcb x1) := by rw [hkh2]; simp [σ1]
  have hsa2 : σ2.schedulerAction = σ1.schedulerAction ∨ σ2.schedulerAction = .chooseNewThread := by
    rw [← hσ2]; exact stsAct_sa _ _
  have hct2 : σ2.curTime = σ1.curTime := by rw [← hσ2]; exact stsAct_curTime _ _
  have hrq2 : σ2.releaseQueue = σ1.releaseQueue := by rw [← hσ2]; exact stsAct_releaseQueue _ _
  have hid2 : σ2.idleThread = σ1.idleThread := by rw [← hσ2]; exact stsAct_idleThread _ _
  have hkv2 : KView σ1 σ2 := by rw [← hσ2]; exact KView.stsAct _ _
  have key : (do
      let s1 ← obj.Tcb.set_state st t s sched.TS_BLOCKED_ON_NTFN
      let s2 ← obj.Tcb.set_block_obj st t s1 n
      let s3 ← sched.schedule_tcb st s2 t
      let s4 ← notification.ntfn_append st s3 n t
      let s5 ← notification.maybe_return_sched_context st s4 n t
      ok (s5, a)) ⦃ r => r.2 = a ∧ WritesIn st s r.1 (NtfnBlkFpA Wr σ s t n xs) ⦄ := by
    step with obj.Tcb.set_state.spec as ⟨s1', h1'⟩
    step with obj.Tcb.set_block_obj.spec as ⟨s2', h2'⟩
    subst h1' h2'
    refine WP.spec_bind (WP.spec_and (hO.scheduleTcb _ σ1 t hR1 hSR1 ht) (hF.scheduleTcb _ σ1 t hR1 hSR1 ht)) ?_
    rintro s3 ⟨⟨hf3, hS3⟩, hw3⟩
    rw [hσ2] at hS3
    have hR3 : NtfnStateRel N T (L.mem s3) σ2 := hR1.frame hP hf3 hkv2
    have hwp : ∀ y ∈ T, y ≠ t → L.mem s2 (prioA y) = L.mem s (prioA y) :=
      fun y hyT hyt => (hw.tcb y hyT hyt).prio
    obtain ⟨xs3, hQ3, hxs3, -⟩ := (hR3.at_ntfn hn hk2).obj.queue
    have e3 : xs3 = xs := by
      rw [hxs] at hxs3
      exact (List.map_injective_iff.2 (fun a b h => specPtr_inj h) hxs3).symm
    subst e3
    refine WP.spec_bind (WP.spec_and (block_append hP s s2 s3 σ2 ht hn hk2 hkt2 hQ hxs htxs hsorted hwp hf3 hR3)
      (ntfn_append_full hP s3 hn t xs3 hQ3 ht htxs)) ?_
    rintro s4 ⟨⟨hR4, hW4⟩, -, -, hA3⟩
    have hsorted3 : PrioSorted (fun y => L.mem s3 (prioA y)) xs3 := prioSorted_congr hsorted (fun y hy =>
      (hf3.tfields hP (hQ.mem y hy)).prio.trans (hwp y (hQ.mem y hy) (fun e => htxs (e ▸ hy))))
    obtain ⟨l4, hl4⟩ : ∃ l : List Fl4SpecA64.ObjRef,
        l = (insPrio (fun y => L.mem s3 (prioA y)) (L.mem s3 (prioA t)) t xs3).map specPtr := ⟨_, rfl⟩
    rw [← hl4] at hR4
    obtain ⟨y4, hy4⟩ : ∃ y : Fl4SpecA64.Notification, y = { x with ntfnObj := .waitingNtfn l4 } := ⟨_, rfl⟩
    rw [← hy4] at hR4
    have hSR4 := hH.stable _ _ _ _ hS3 hW4 (NtfnStep.ntfnK (y := y4) hk2 (by rw [hy4]) (by rw [hy4]))
      (Endp.NoBlockE.ntfnK _ _ _)
    have hbs := block_step (σ2 := σ2) hk hkt hkt2 (fun p hp => by rw [hkh2]; simp [σ1, hp]) hsa2 hct2 hrq2 y4
    have hni : specPtr t ≠ σ2.idleThread := by rw [hid2]; exact hnidle
    refine WP.spec_bind (WP.spec_and (hO.returnSc s4 σ _ t n hR4 hSR4 ht hn hAR hbs hni)
      (hF.returnSc s4 σ _ t n hR4 hSR4 ht hn hAR hbs hni)) ?_
    rintro s5 ⟨-, hw5⟩
    simp only [WP.spec_ok]
    refine ⟨trivial, ?_⟩
    have Wa : WritesIn st s3 s4 (fun b => (b = epHeadA n ∨ b = epTSA n) ∨
        ∃ w ∈ t :: xs3, b = nextA .Ep w ∨ b = prevA .Ep w) :=
      ⟨hA3.foot.1, hA3.foot.2.1, fun b hb hnb' => hA3.agree b hb
        (fun w hw => ⟨fun h => hnb' (Or.inr ⟨w, hw, Or.inl h⟩), fun h => hnb' (Or.inr ⟨w, hw, Or.inr h⟩)⟩)
        (fun h => hnb' (Or.inl (Or.inl h))) (fun h => hnb' (Or.inl (Or.inr h)))⟩
    have z1 : SSzA σ σ1 := Endp.ssz_updK_tcb σ (specPtr t) _
    have z2 : SSzA σ (updK σ2 (specPtr n) (.notification y4)) :=
      (z1.trans (SSzA.of_kheap hkh2)).trans (ssz_updK_ntfn σ2 (specPtr n) _)
    have k2 : L.ksb s2 = L.ksb s := W2.1
    have k4 : L.ksb s4 = L.ksb s := (Wa.1.trans hw3.1).trans k2
    refine (((W2.trans hw3).trans Wa).trans hw5).mono fun b h => ?_
    rcases h with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hF.back z1 k2 h))
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (hF.back z2 k4 h))
  unfold notification.receive_signal
  step with obj.Ntfn.state.spec as ⟨v, hv⟩
  rw [hv, epState_eq]
  rcases hst with hst | hst
  · simp only [hst, ↓reduceIte]
    exact key
  · simp only [hst, ntfn_consts.1, ntfn_consts.2.1, show (1#u64 : U64) ≠ 0#u64 by decide, ↓reduceIte]
    exact key

end

end

end Fl4ProofsA64.P3.Notif
