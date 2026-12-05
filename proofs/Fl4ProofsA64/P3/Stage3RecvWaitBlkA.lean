/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **a blocking `receive_signal` on a notification without an SC**: FL4's four
stores and `ntfn_append` (`maybe_return_sched_context` does nothing), the spec's one outcome (`blkWaitA`), with the
notification and endpoint relations, the scheduler relation and the write set at the new state.

[S] the notification has no SC. No premise. New module.
-/
import Fl4ProofsA64.P3.NtfnBlockA
import Fl4ProofsA64.P3.EpRecvBlkA
import Fl4ProofsA64.P3.EpRecvBndA
import Fl4ProofsA64.P3.Stage3SortInsA
import Fl4ProofsA64.P3.Stage3RecvSigKeepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched
  Fl4Spec Fl4SpecA64

noncomputable section

/-- The waiter's TCB after a blocking receive on the notification at `n`. -/
abbrev waitTcbA (xt : Tcb) (n : ObjRef) : Tcb := { xt with tcbState := .blockedOnNotification n }

/-- The spec state `set_thread_state` leaves. -/
def waitStsA (σ : State Unit) (t n : ObjRef) (xt : Tcb) : State Unit :=
  stsAct (updK σ t (.tcb (waitTcbA xt n))) t

/-- The notification after the waiter is queued. -/
def waitNtfnA (σ : State Unit) (t : ObjRef) (x : Notification) (xt : Tcb) : Notification :=
  { x with ntfnObj := .waitingNtfn (specIns (ntfnQueueOf x) (prioOf σ) xt.tcbPriority t) }

/-- **The spec's state after a blocking `receive_signal`** (module docstring). -/
def blkWaitA (σ : State Unit) (t n : ObjRef) (x : Notification) (xt : Tcb) : State Unit :=
  updK (waitStsA σ t n xt) n (.notification (waitNtfnA σ t x xt))

theorem waitStsA_kheap (σ : State Unit) (t n : ObjRef) (xt : Tcb) :
    (waitStsA σ t n xt).kheap = Function.update σ.kheap t (some (.tcb (waitTcbA xt n))) := by
  unfold waitStsA
  rw [stsAct_kheap, updK_kheap]

/-- The write set of a blocking `receive_signal` (as `NtfnBlkFpA`). -/
def WaitFpA (Wr : State Unit → _root_.Aeneas.Std.U64 → Prop) (σ : State Unit) (t n : U64) (xs : List U64)
    (b : U64) : Prop :=
  (b = stA t ∨ b = tBlockA t) ∨ Wr σ b ∨ (b = epHeadA n ∨ b = epTSA n) ∨
    ∃ w ∈ t :: xs, b = nextA .Ep w ∨ b = prevA .Ep w

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
  {N T E R : Set U64} {Bf : Set (U64 × Word)} {SR : S → State Unit → Prop}
  {Wr : State Unit → S → U64 → Prop}

set_option maxHeartbeats 2000000 in
/-- **The FL4 body of a blocking `receive_signal`** (module docstring). -/
theorem receive_signal_waitA {DL : S → U64 → Prop} (hH : SchedHypsA st N T SR) (hOE : SchedOpsEA st T E R Bf SR)
    (hOn : SchedOpsA st ar N T SR DL) (hF : SchedFootNA st ar N T SR DL Wr)
    (hP : IPlacedA N T E R Bf)
    (s : S) (a : A) (σ : State Unit) (hN : NtfnStateRel N T (L.mem s) σ) (hE : EpStateRel T E R Bf (L.mem s) σ)
    (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hsr : SndRunA σ (specPtr t) xt)
    {n : U64} (hn : n ∈ N) {x : Notification} (hk : σ.kheap (specPtr n) = some (.notification x))
    (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b) (hsc : x.ntfnSc = none)
    {xs : List U64} (hQ : QueueRel (L.mem s) T .Ep (qOf (L.mem s) n) xs)
    (hxs : x.ntfnObj.ntfnQueue = xs.map specPtr)
    (hsorted : PrioSorted (fun y => L.mem s (prioA y)) xs) :
    notification.receive_signal st ar s a t n true ⦃ r =>
      r.2 = a ∧ NtfnStateRel N T (L.mem r.1) (blkWaitA σ (specPtr t) (specPtr n) x xt) ∧
      EpStateRel T E R Bf (L.mem r.1) (blkWaitA σ (specPtr t) (specPtr n) x xt) ∧
      SR r.1 (blkWaitA σ (specPtr t) (specPtr n) x xt) ∧
      WritesIn st s r.1 (WaitFpA (fun σ b => Wr σ s b) σ t n xs) ⦄ := by
  have hPn := hP.n
  obtain ⟨σ2, hσ2⟩ : ∃ σ2, waitStsA σ (specPtr t) (specPtr n) xt = σ2 := ⟨_, rfl⟩
  obtain ⟨y4, hy4⟩ : ∃ y4, waitNtfnA σ (specPtr t) x xt = y4 := ⟨_, rfl⟩
  have hσ4 : blkWaitA σ (specPtr t) (specPtr n) x xt = updK σ2 (specPtr n) (.notification y4) := by
    unfold blkWaitA; rw [hσ2, hy4]
  rw [hσ4]
  have hxt := hN.at_tcb ht hkt
  have hx := hN.at_ntfn hn hk
  obtain ⟨hrun, hNQ, hsane, hni⟩ := hsr
  have hRB : RelIfBound σ (specPtr t) := hOE.rd _ _ _ _ hSR hkt (Or.inl hrun)
  have hnb : ∀ m, xt.tcbState ≠ .blockedOnNotification m := fun m c => by
    rw [c] at hrun; simp [runnable] at hrun
  have hnm := not_member hN ht hkt hnb
  have hnt : specPtr n ≠ specPtr t := fun e => by rw [e, hkt] at hk; cases hk
  have htxs : t ∉ xs := fun h => hnm n hn x hk (by rw [hxs]; exact List.mem_map_of_mem h)
  have htq := not_queued_codeA hE ht hkt (runnable_codeA hrun)
  have hst : stOf (L.mem s) n = obj.NTFN_IDLE ∨ stOf (L.mem s) n = obj.NTFN_WAITING := by
    cases h : x.ntfnObj with
    | idleNtfn => exact Or.inl (stOf_idle (T := T) (h ▸ hx.obj) rfl)
    | waitingNtfn q => exact Or.inr (stOf_waiting (T := T) (h ▸ hx.obj) rfl)
    | activeNtfn b => exact absurd h (hna b)
  have hBlk : ∀ y ∈ xs, L.mem s (tBlockA y) = n := by
    obtain ⟨ys, hQ', hys, hB⟩ := hx.obj.queue
    obtain rfl : ys = xs := by
      rw [hxs] at hys
      exact (List.map_injective_iff.2 (fun a b h => specPtr_inj h) hys).symm
    exact fun y hy => (hB y hy).2
  set x1 : Tcb := waitTcbA xt (specPtr n) with hx1
  set σ1 := updK σ (specPtr t) (.tcb x1) with hσ1
  set s2 := L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_NTFN) (tBlockA t) n with hs2
  obtain ⟨hw1, hoth1⟩ := twr_wr (st := st) hPn ht (K := 3328#u64) (Or.inl rfl) s sched.TS_BLOCKED_ON_NTFN
  obtain ⟨hw2, hoth2⟩ := twr_wr (st := st) hPn ht (K := 3336#u64) (Or.inr (Or.inl rfl))
    (L.wr s (stA t) sched.TS_BLOCKED_ON_NTFN) n
  rw [← stA_eq] at hw1 hoth1
  rw [← tBlockA_eq] at hw2 hoth2
  have hw := hw1.trans hw2
  have W2 : WritesIn st s s2 (fun b => b = stA t ∨ b = tBlockA t) :=
    ⟨by simp only [s2, LawfulStore.ksb_wr], by simp only [s2, LawfulStore.cpu_wr], fun b hb hnb' => by
      show L.mem (L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_NTFN) (tBlockA t) n) b = L.mem s b
      rw [rd_wr_ne (foot_blk hPn ht).1 hb (Ne.symm fun h => hnb' (Or.inr h)),
        rd_wr_ne (foot_st hPn ht).1 hb (Ne.symm fun h => hnb' (Or.inl h))]⟩
  have hN1 : NtfnStateRel N T (L.mem s2) σ1 := by
    refine hN.upd_tcb ht _ hw.ntfn hw.tcb hw.links (Or.inl hnm) ⟨?_, ?_, ?_, ?_⟩
    · show (L.mem s2 (stA t)).val = 6
      rw [stA_eq, hoth2 _ (by simp) (by simp) (by simp), ← stA_eq, rd_wr_eq (foot_st hPn ht).1, six_val]
    · intro m hm
      cases hm
      show specPtr (L.mem s2 (tBlockA t)) = specPtr n
      rw [rd_wr_eq (foot_blk hPn ht).1]
    · show (L.mem s2 (badgeRegA t)).bv = badgeOf xt
      rw [badgeRegA_eq, hoth2 _ (by simp) (by simp) (by simp), hoth1 _ (by simp) (by simp) (by simp),
        ← badgeRegA_eq]; exact hxt.badge
    · show (L.mem s2 (prioA t)).val = xt.tcbPriority.toNat
      rw [prioA_eq', hoth2 _ (by simp) (by simp) (by simp), hoth1 _ (by simp) (by simp) (by simp),
        ← prioA_eq']; exact hxt.prio
  have hSR1 := hH.block _ _ _ _ t hSR hNQ hRB hsane hni hw.foot (NtfnStep.tcb hkt (.blockedOnNotification (specPtr n)) xt.tcbArch)
    (fun p x y h1 h2 hp => by
      simp only [Function.update_apply, hp, ↓reduceIte] at h2; rw [h1] at h2; cases h2; exact ⟨rfl, id⟩)
  -- the endpoint relation across the two words
  have hta := hP.e.tcb t ht
  have hE1 : EpStateRel T E R Bf (L.mem s2) σ1 := by
    have v1 := val_st hta; have v2 := val_blk hta
    have hxE := hE.at_tcb ht hkt
    have hA : Agree (L.mem s) (L.mem s2) (fun b => EFoot T E R Bf b ∧ ¬ TF t b) := fun b hb hh => by
      refine W2.2.2 b hb fun c => ?_
      rcases c with c | c
      · exact hh.2 (TF.of_val (a_st hta).2 (by rw [c]))
      · exact hh.2 (TF.of_val (a_blk hta).2 (by rw [c]))
    refine hE.upd_tcb hP.e ht _ hA (Or.inl htq) ?_
    refine hxE.restateA hta (m' := L.mem s2) (fun b hb hh => ?_) rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_
    · refine W2.2.2 b hb fun c => ?_
      rcases c with c | c <;> have := congrArg (fun w : U64 => w.val) c <;> have := hh.2 <;> omega
    · show (L.mem s2 (stA t)).val = tsCode (.blockedOnNotification (specPtr n))
      rw [stA_eq, hoth2 _ (by simp) (by simp) (by simp), ← stA_eq, rd_wr_eq (foot_st hPn ht).1, six_val]
      rfl
    · intro e' h; simp [epBlocked] at h
    · intro e' d h; cases h
    · intro e' r d h; cases h
    · intro r h; cases h
  have hSE : SR s2 σ1 := hSR1
  have hsts : stsAct σ1 (specPtr t) = σ2 := by rw [← hσ2]; rfl
  have hkh2 : σ2.kheap = σ1.kheap := by rw [← hsts, stsAct_kheap]
  have hkv : Notif.KView σ1 σ2 := by rw [← hsts]; exact Notif.KView.stsAct _ _
  have hkvE : Endp.KView σ1 σ2 := by rw [← hsts]; exact KView.stsAct' _ _
  have hky : σ2.kheap (specPtr n) = some (.notification x) := by
    rw [hkh2, hσ1, updK_kheap, Function.update_of_ne hnt, hk]
  have key : (do
      let s1 ← obj.Tcb.set_state st t s sched.TS_BLOCKED_ON_NTFN
      let s2 ← obj.Tcb.set_block_obj st t s1 n
      let s3 ← sched.schedule_tcb st s2 t
      let s4 ← notification.ntfn_append st s3 n t
      let s5 ← notification.maybe_return_sched_context st s4 n t
      ok (s5, a)) ⦃ r =>
      r.2 = a ∧ NtfnStateRel N T (L.mem r.1) (updK σ2 (specPtr n) (.notification y4)) ∧
      EpStateRel T E R Bf (L.mem r.1) (updK σ2 (specPtr n) (.notification y4)) ∧
      SR r.1 (updK σ2 (specPtr n) (.notification y4)) ∧
      WritesIn st s r.1 (WaitFpA (fun σ b => Wr σ s b) σ t n xs) ⦄ := by
    step with obj.Tcb.set_state.spec as ⟨s1', h1'⟩
    step with obj.Tcb.set_block_obj.spec as ⟨s2', h2'⟩
    subst h1' h2'
    refine WP.spec_bind (WP.spec_and (WP.spec_and (hOn.scheduleTcb _ σ1 t hN1 hSR1 ht) (hF.scheduleTcb _ σ1 t hN1 hSR1 ht))
      (hOE.scheduleTcb _ σ1 t hE1 hSE ht)) ?_
    rintro s3 ⟨⟨⟨hf3, hS3⟩, hw3⟩, hfE, -⟩
    rw [hsts] at hS3
    have hS3' : SR s3 σ2 := hS3
    have hN3 : NtfnStateRel N T (L.mem s3) σ2 := hN1.frame hPn hf3 hkv
    have hE3 : EpStateRel T E R Bf (L.mem s3) σ2 := hE1.frame hP.e hfE hkvE
    have hk3 : σ2.kheap (specPtr n) = some (.notification x) := hky
    have hkt3 : σ2.kheap (specPtr t) = some (.tcb x1) := by rw [hkh2, hσ1, updK_kheap, Function.update_self]
    have hwp : ∀ y ∈ T, y ≠ t → L.mem s2 (prioA y) = L.mem s (prioA y) := fun y hyT hyt => (hw.tcb y hyT hyt).prio
    obtain ⟨xs3, hQ3, hxs3, -⟩ := (hN3.at_ntfn hn hk3).obj.queue
    have e3 : xs3 = xs := by
      rw [hxs] at hxs3
      exact (List.map_injective_iff.2 (fun a b h => specPtr_inj h) hxs3).symm
    subst e3
    refine WP.spec_bind (WP.spec_and (block_append hPn s s2 s3 _ ht hn hk3 hkt3 hQ hxs htxs hsorted hwp hf3 hN3)
      (ntfn_append_full hPn s3 hn t xs3 hQ3 ht htxs)) ?_
    rintro s4 ⟨⟨hN4, hW4⟩, -, -, hA3⟩
    have hprs : ∀ y ∈ xs3, L.mem s3 (prioA y) = L.mem s (prioA y) := fun y hy =>
      (hf3.tfields hPn (hQ.mem y hy)).prio.trans (hwp y (hQ.mem y hy) (fun e => htxs (e ▸ hy)))
    have hsorted3 : PrioSorted (fun y => L.mem s3 (prioA y)) xs3 := prioSorted_congr hsorted hprs
    have hlist := specIns_map (σ2 := σ2) hsorted3 (hN3.at_tcb ht hkt3).prio
      (fun y hy => by
        obtain ⟨z, hz, hzr⟩ := hN3.tcb y (hQ.mem y hy)
        exact ⟨z, hz, hzr.prio⟩)
    have hpo : ∀ y ∈ xs3, prioOf σ2 (specPtr y) = prioOf σ (specPtr y) := by
      intro y hy
      have hne : specPtr y ≠ specPtr t := fun e => htxs (specPtr_inj e ▸ hy)
      have : σ2.kheap (specPtr y) = σ.kheap (specPtr y) := by
        rw [hkh2, hσ1, updK_kheap, Function.update_of_ne hne]
      simp only [prioOf, Fl4Spec.optMapSome, Fl4Spec.optMap, tcbsOf, tcbsOfKh, this]
    have hspec : specIns (ntfnQueueOf x) (prioOf σ) xt.tcbPriority (specPtr t) =
        specIns (ntfnQueueOf x) (prioOf σ2) xt.tcbPriority (specPtr t) := by
      have hq' : ntfnQueueOf x = xs3.map specPtr := hxs
      have hc : ∀ z ∈ ntfnQueueOf x,
          (fun y => @decide (prioOf σ y ≥ xt.tcbPriority) (Classical.propDecidable _)) z =
          (fun y => @decide (prioOf σ2 y ≥ xt.tcbPriority)
            (Classical.propDecidable _)) z := by
        intro z hz
        rw [hq'] at hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
        exact decide_eq_decide.2 (by rw [hpo y hy])
      unfold specIns
      rw [takeWhile_congr' hc, dropWhile_congr' hc]
    have hN4' : NtfnStateRel N T (L.mem s4) (updK σ2 (specPtr n) (.notification y4)) := by
      obtain ⟨l4, hl4⟩ : ∃ l : List ObjRef,
          l = (insPrio (fun y => L.mem s3 (prioA y)) (L.mem s3 (prioA t)) t xs3).map specPtr := ⟨_, rfl⟩
      rw [← hl4] at hN4 hlist
      have e4 : y4 = { x with ntfnObj := .waitingNtfn l4 } := by
        rw [← hy4]
        unfold waitNtfnA
        rw [hspec, show ntfnQueueOf x = xs3.map specPtr from hxs, hlist]
      rw [e4]
      exact hN4
    have hSR4 : SR s4 (updK σ2 (specPtr n) (.notification y4)) :=
      hH.stable _ _ _ _ hS3' hW4 (NtfnStep.ntfnK (y := y4) hk3 (by rw [← hy4]; rfl) (by rw [← hy4]; rfl))
        (Endp.NoBlockE.ntfnK _ _ _)
    have Wa : WritesIn st s3 s4 (fun b => (b = epHeadA n ∨ b = epTSA n) ∨
        ∃ w ∈ t :: xs3, b = nextA .Ep w ∨ b = prevA .Ep w) :=
      ⟨hA3.foot.1, hA3.foot.2.1, fun b hb hnb' => hA3.agree b hb
        (fun w hw => ⟨fun h => hnb' (Or.inr ⟨w, hw, Or.inl h⟩), fun h => hnb' (Or.inr ⟨w, hw, Or.inr h⟩)⟩)
        (fun h => hnb' (Or.inl (Or.inl h))) (fun h => hnb' (Or.inl (Or.inr h)))⟩
    have hxT : ∀ w ∈ t :: xs3, w ∈ T := fun w hw => by
      rcases List.mem_cons.1 hw with rfl | hw
      exacts [ht, hQ.mem w hw]
    -- the endpoint relation across `ntfn_append`: no written word is read
    have hE4 : EpStateRel T E R Bf (L.mem s4) (updK σ2 (specPtr n) (.notification y4)) := by
      have hxq : ∀ w ∈ t :: xs3, ∀ e ∈ E, ∀ z, σ2.kheap (specPtr e) =
          some (.endpoint z) → specPtr w ∉ z.epQueue := by
        intro w hw e he z hz hm
        have hz0 : σ.kheap (specPtr e) = some (.endpoint z) := by
          have hne : specPtr e ≠ specPtr t := fun c => by rw [c, hkt3] at hz; cases hz
          rwa [hkh2, hσ1, updK_kheap, Function.update_of_ne hne] at hz
        rcases List.mem_cons.1 hw with rfl | hw
        · exact htq e he z hz0 hm
        · obtain ⟨z', hz', hr⟩ := hE.ep e he
          rw [hz0] at hz'; cases hz'
          have h1 := (hr.blocked hm).2
          rw [hBlk w hw] at h1
          have := hP.ne n hn e he
          rw [h1] at this
          omega
      have off : ∀ b, Aligned b → ¬ (n.val ≤ b.val ∧ b.val < n.val + 40) →
          (∀ w ∈ t :: xs3, ¬ TL w b) → L.mem s4 b = L.mem s3 b := fun b hb h1 h2 => by
        refine Wa.2.2 b hb ?_
        rintro ((c | c) | ⟨w, hw, c⟩)
        · exact h1 (by rw [c, Notif.epHeadA_eq, Notif.nfield_val (hPn.ntfn n hn) (by simp)]; simp)
        · exact h1 (by rw [c, Notif.epTSA_eq, Notif.nfield_val (hPn.ntfn n hn) (by simp)]; simp)
        · have hwa := hP.e.tcb w (hxT w hw)
          rcases c with c | c
          · exact h2 w hw (c ▸ (a_next hwa).2)
          · exact h2 w hw (c ▸ (a_prev hwa).2)
      have offT : ∀ y ∈ T, ∀ b, Aligned b → y.val ≤ b.val → b.val < y.val + 4096 →
          (y ∈ t :: xs3 → ¬ TL y b) → L.mem s4 b = L.mem s3 b := by
        intro y hy b hb h1 h2 h3
        refine off b hb (fun c => ?_) (fun w hw c => ?_)
        · have := hPn.disj n hn y hy; omega
        · by_cases e : w = y
          · subst e; exact h3 hw c
          · have := tcb_disj hP.e (hxT w hw) hy (fun c => e c.symm)
            unfold TL at c; omega
      have offE : ∀ b, Aligned b → (∃ e ∈ E, b.val = e.val ∨ b.val = e.val + 8) → L.mem s4 b = L.mem s3 b := by
        rintro b hb ⟨e, he, c⟩
        refine off b hb (fun d => ?_) (fun w hw d => ?_)
        · have := hP.ne n hn e he; omega
        · have := hP.e.et e he w (hxT w hw); unfold TL at d; omega
      refine ⟨fun e he => ?_, fun r hr => ?_, fun y hy => ?_, fun bp hb k hk' => ?_⟩
      · obtain ⟨z, hz, hr⟩ := hE3.ep e he
        have hne : specPtr e ≠ specPtr n := fun c => by rw [c, hk3] at hz; cases hz
        refine ⟨z, by rw [updK_kheap, Function.update_of_ne hne]; exact hz,
          hr.frame (offE _ (a_head hP.e he).1 ⟨e, he, Or.inl (val_head e)⟩)
            (offE _ (a_ts hP.e he).1 ⟨e, he, Or.inr (val_ts hP.e he)⟩) fun y hy hq => ?_⟩
        have hyx : y ∉ t :: xs3 := fun c => hxq y c e he z hz hq
        have hya := hP.e.tcb y hy
        have k : ∀ b, Aligned b → y.val ≤ b.val → b.val < y.val + 4096 → L.mem s4 b = L.mem s3 b :=
          fun b hb h1 h2 => offT y hy b hb h1 h2 (fun c => absurd c hyx)
        have r1 := val_st hya; have r2 := val_blk hya; have r3 := val_next hya; have r4 := val_prev hya
        have := hya.fits
        exact ⟨k _ (a_st hya).1 (by omega) (by omega), k _ (a_blk hya).1 (by omega) (by omega),
          k _ (a_prev hya).1 (by omega) (by omega), k _ (a_next hya).1 (by omega) (by omega)⟩
      · obtain ⟨z, hz, hz'⟩ := hE3.reply r hr
        have hne : specPtr r ≠ specPtr n := fun c => by rw [c, hk3] at hz; cases hz
        refine ⟨z, by rw [updK_kheap, Function.update_of_ne hne]; exact hz, ?_⟩
        rw [hz', off _ (a_rtcb hP.e hr).1 (fun c => by
          have := hP.nr n hn r hr; rw [Endp.rTcbA_val] at c; omega) (fun w hw c => by
          have := hP.e.rt r hr w (hxT w hw); rw [TL, Endp.rTcbA_val] at c; omega)]
      · obtain ⟨z, hz, hz'⟩ := hE3.tcb y hy
        have hne : specPtr y ≠ specPtr n := fun c => by rw [c, hk3] at hz; cases hz
        refine ⟨z, by rw [updK_kheap, Function.update_of_ne hne]; exact hz,
          hz'.frame (hP.e.tcb y hy) fun b hb hf => ?_⟩
        have := TF.range hf
        exact offT y hy b hb hf.1 (by omega) (fun _ c => TL.not_tf c hf)
      · have hbw : BufW Bf (bufW bp.1 k) := ⟨bp, hb, k, hk', rfl⟩
        have e : L.mem s4 (bufW bp.1 k) = L.mem s3 (bufW bp.1 k) := by
          refine off _ (hP.e.balign _ hbw) (fun c => ?_) (fun w hw c => ?_)
          · have := hP.nb n hn _ hbw; omega
          · have := hP.e.bt _ hbw w (hxT w hw)
            unfold TL at c; omega
        rw [e]
        exact hE3.buf bp hb k hk'
    -- `maybe_return_sched_context` does nothing
    have hsc4 : L.mem s4 (nScA n) = 0#u64 := by
      have hk4 : (updK σ2 (specPtr n) (.notification y4)).kheap (specPtr n) = some (.notification y4) := by
        rw [updK_kheap, Function.update_self]
      have h := (hN4'.at_ntfn hn hk4).sc
      have hy4sc : y4.ntfnSc = none := by rw [← hy4]; exact hsc
      exact optRef_none (h.symm.trans hy4sc)
    have hret : notification.maybe_return_sched_context st s4 n t ⦃ r => r = s4 ⦄ := by
      unfold notification.maybe_return_sched_context
      step with obj.Ntfn.sc.spec as ⟨i, hi⟩
      rw [hsc4] at hi
      subst hi
      obtain ⟨b, hb, eb⟩ := spec_existsA (P1.obj.Sc.is_null.spec 0#u64)
      rw [hb, bind_ok, eb]
      simp
    refine WP.spec_bind hret ?_
    rintro s5 rfl
    simp only [WP.spec_ok]
    refine ⟨trivial, hN4', hE4, hSR4, ?_⟩
    refine ((W2.trans hw3).trans Wa).mono fun b h => ?_
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hF.back (ssz_updK_tcb σ (specPtr t) _) W2.1 h))
    · exact Or.inr (Or.inr h)
  unfold notification.receive_signal
  step with obj.Ntfn.state.spec as ⟨v, hv⟩
  rw [hv, epState_eq]
  rcases hst with hst | hst
  · simp only [hst, ↓reduceIte]
    exact key
  · simp only [hst, ntfn_consts.1, ntfn_consts.2.1, show (1#u64 : U64) ≠ 0#u64 by decide, ↓reduceIte]
    exact key

/-- The spec's blocking `receive_signal` on a notification without an SC has this one outcome. -/
theorem blkWait_specA {σ : State Unit} {t n : U64} {x : Notification} {xt : Tcb}
    (hk : σ.kheap (specPtr n) = some (.notification x)) (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b) (hsc : x.ntfnSc = none)
    (htq : specPtr t ∉ ntfnQueueOf x)
    (hq : ∀ y ∈ ntfnQueueOf x, ∃ z, σ.kheap y = some (.tcb z) ∧ z.tcbPriority = prioOf σ y)
    (cb : Badge) (cr : CapRights) :
    receiveSignal (Z := Unit) (specPtr t) (.notificationCap (specPtr n) cb cr) true σ =
      ({((), blkWaitA σ (specPtr t) (specPtr n) x xt)}, False) := by
  have hnt : specPtr n ≠ specPtr t := fun e => by rw [e, hkt] at hk; cases hk
  obtain ⟨σ2, hσ2⟩ : ∃ σ2, stsAct (updK σ (specPtr t)
      (.tcb { xt with tcbState := .blockedOnNotification (specPtr n) })) (specPtr t) = σ2 := ⟨_, rfl⟩
  obtain ⟨y4, hy4⟩ : ∃ y4, waitNtfnA σ (specPtr t) x xt = y4 := ⟨_, rfl⟩
  have hσ4 : blkWaitA σ (specPtr t) (specPtr n) x xt = updK σ2 (specPtr n) (.notification y4) := by
    unfold blkWaitA waitStsA waitTcbA; rw [hσ2, hy4]
  have hkh : σ2.kheap = Function.update σ.kheap (specPtr t)
      (some (.tcb { xt with tcbState := .blockedOnNotification (specPtr n) })) := by
    rw [← hσ2, stsAct_kheap, updK_kheap]
  have heq : ∀ y ∈ ntfnQueueOf x, σ2.kheap y = σ.kheap y := fun y hy => by
    rw [hkh, Function.update_of_ne (show y ≠ specPtr t from fun e => htq (e ▸ hy))]
  have hpo : ∀ y ∈ ntfnQueueOf x, prioOf σ2 y = prioOf σ y := fun y hy => by
    simp only [prioOf, Fl4Spec.optMapSome, Fl4Spec.optMap, tcbsOf, tcbsOfKh, heq y hy]
  have hq2 : ∀ y ∈ ntfnQueueOf x, ∃ z, σ2.kheap y = some (.tcb z) ∧ z.tcbPriority = prioOf σ2 y := fun y hy => by
    obtain ⟨z, hz, e⟩ := hq y hy
    exact ⟨z, (heq y hy).trans hz, by rw [hpo y hy]; exact e⟩
  have hl : specIns (ntfnQueueOf x) (prioOf σ2) xt.tcbPriority (specPtr t) =
      specIns (ntfnQueueOf x) (prioOf σ) xt.tcbPriority (specPtr t) := by
    have hc : ∀ z ∈ ntfnQueueOf x,
        (fun y => @decide (prioOf σ2 y ≥ xt.tcbPriority) (Classical.propDecidable _)) z =
        (fun y => @decide (prioOf σ y ≥ xt.tcbPriority) (Classical.propDecidable _)) z := fun z hz => by
      exact decide_eq_decide.2 (by rw [hpo z hz])
    unfold specIns
    rw [takeWhile_congr' hc, dropWhile_congr' hc]
  obtain ⟨l, hl'⟩ : ∃ l, specIns (ntfnQueueOf x) (prioOf σ) xt.tcbPriority (specPtr t) = l := ⟨_, rfl⟩
  have ey : y4 = { x with ntfnObj := .waitingNtfn l } := by
    rw [← hy4]; unfold waitNtfnA; rw [hl']
  rw [block_spec_eq hk hkt hna hσ2 hq2 (l := l) (hl.trans hl') cb cr, hσ4, ← ey]
  have h1 : (updK σ2 (specPtr n) (.notification y4)).kheap (specPtr n) = some (.notification y4) := by
    rw [updK_kheap, Function.update_self]
  have h2 : (updK σ2 (specPtr n) (.notification y4)).kheap (specPtr t) =
      some (.tcb { xt with tcbState := .blockedOnNotification (specPtr n) }) := by
    rw [updK_kheap, Function.update_of_ne (Ne.symm hnt), hkh, Function.update_self]
  have hysc : y4.ntfnSc = none := by rw [ey]; exact hsc
  exact maybeReturnSc_noopA h1 h2 (fun c => c.2 hysc)

end

end

end Fl4ProofsA64.P3
