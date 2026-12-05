/-
P3 (aarch64, delete hooks W3, contract §44, executor 17): **the footprint-and-keep sibling of `cancel_all_signals`'
loop** (`P3/NtfnCancelAllA`'s `sig_tail` / `sig_deq` / `sig_loop` / `cancel_all_signals_rel`, whose statements are
unchanged). `cancel_all_signals_rel` exports only `NtfnStateRel ∧ SR`; the sibling also exports

* `NtfnSpecKeepA σ σ'` (every object kept, or replaced by the same kind with the MCP / yield fields kept: the
  spec dequeue, `set_thread_state`, `Endp.specRestartTail`, `rescheduleRequired`, from `P3/SigKeepA`),
* `NtfnTcbKeepA σ σ'` (`P3/SigTcbKeepA`: endpoints, replies, user memory and the TCB fields `EpStateRel` reads),
* `SSzA σ σ'`, and
* `FpSA`: the exact write set `SigWrA` of the loop (the notification `n`'s 40 bytes and the `Ep` links / state word of
  the TCBs) plus the scheduler words `Wr σ s` of `SchedFootNA`. The fault-type word `t + 3376` of `NWrite` is **not**
  in it: `ntfn_dequeue` writes only the head / tail words of `n` and the `Ep` links of the queue (`QKeeps.agree`),
  `set_thread_state` only the state word. The TCB words are those of a set `Q` holding the
queued threads (a parameter of the sibling), so the other TCBs' `Ep` links are kept.

No named premise (the interfaces are `SchedOpsA` / `SchedFootNA`, as before); new module.
-/
import Fl4ProofsA64.P3.NtfnCancelAllA
import Fl4ProofsA64.P3.NtfnWakeFootA
import Fl4ProofsA64.P3.SchedFootNA
import Fl4ProofsA64.P3.SigTcbKeepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Notif
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp

noncomputable section

section Fp
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {N T : Set U64}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

/-- The words the loop writes (without the scheduler words and the fault type). -/
def SigWrA (T : Set U64) (n b : U64) : Prop :=
  (n.val ≤ b.val ∧ b.val < n.val + 40) ∨ ∃ t ∈ T, b = stA t ∨ b = nextA .Ep t ∨ b = prevA .Ep t

variable (st T Wr) in
/-- The footprint shape of the loop's posts. -/
def FpSA (n : U64) (σ : Fl4SpecA64.State Unit) (s s' : S) : Prop :=
  WritesIn st s s' (fun b => SigWrA T n b ∨ Wr σ s b)

theorem FpSA.refl {n : U64} (σ : Fl4SpecA64.State Unit) (s : S) : FpSA st T Wr n σ s s := WritesIn.refl _ _

theorem FpSA.of_sw {n : U64} {σ : Fl4SpecA64.State Unit} {s s' : S} (h : WritesIn st s s' (SigWrA T n)) :
    FpSA st T Wr n σ s s' := h.mono fun _ hb => Or.inl hb

theorem FpSA.of_wr {n : U64} {σ : Fl4SpecA64.State Unit} {s s' : S} (h : WritesIn st s s' (Wr σ s)) :
    FpSA st T Wr n σ s s' := h.mono fun _ hb => Or.inr hb

theorem FpSA.trans {n : U64} {σ σ1 : Fl4SpecA64.State Unit} {s s1 s2 : S}
    (hb : ∀ {σ σ1 : Fl4SpecA64.State Unit} {s s1 : S} {b : U64}, SSzA σ σ1 → L.ksb s1 = L.ksb s →
      Wr σ1 s1 b → Wr σ s b)
    (h1 : FpSA st T Wr n σ s s1) (hz : SSzA σ σ1) (h2 : FpSA st T Wr n σ1 s1 s2) : FpSA st T Wr n σ s s2 :=
  (WritesIn.trans (st := st) h1 h2).mono fun _ h => by
    rcases h with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inr (hb hz h1.1 h)

/-- **`ntfn_dequeue` writes only `n`'s head / tail words and the `Ep` links of the queue.** -/
theorem QKeeps.sigW {Q : Set U64} (hP : NPlaced T N) {n : U64} (hn : n ∈ N) {W : List U64}
    (hW : ∀ w ∈ W, w ∈ Q) {s s' : S} (h : QKeeps st N T n W s s') : WritesIn st s s' (SigWrA Q n) := by
  refine ⟨h.foot.1, h.foot.2.1, fun b hb hnot => h.agree b hb ?_ ?_ ?_⟩
  · intro w hw
    exact ⟨fun e => hnot (Or.inr ⟨w, hW w hw, Or.inr (Or.inl e)⟩), fun e => hnot (Or.inr ⟨w, hW w hw, Or.inr (Or.inr e)⟩)⟩
  · intro e
    apply hnot; left
    rw [e, epHeadA_eq, nfield_val (hP.ntfn n hn) (by simp)]
    simp
  · intro e
    apply hnot; left
    rw [e, epTSA_eq, nfield_val (hP.ntfn n hn) (by simp)]
    simp

end Fp

section Wk
open Fl4SpecA64
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {N T : Set U64}
  {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

theorem set_thread_state_sigF (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hF : SchedFootNA st ar N T SR DL Wr) (hP : NPlaced T N) (n : U64) (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ n ∈ N, ∀ z, σ.kheap (specPtr n) = some (.notification z) → (specPtr t) ∉ z.ntfnObj.ntfnQueue)
    {Q : Set U64} (htQ : t ∈ Q)
    (ts : Fl4SpecA64.ThreadState) (hts : ∀ n, ts ≠ .blockedOnNotification n) (code : U64)
    (hcode : code.val = tsCode ts) (hNB : Endp.NoBlockE σ (updK σ (specPtr t) (.tcb { x with tcbState := ts }))) :
    sched.set_thread_state st s t code ⦃ s' =>
      NtfnStateRel N T (L.mem s') (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)) ∧
      SR s' (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)) ∧
      FpSA st Q Wr n σ s s' ⦄ := by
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
    FpSA.trans hF.back (FpSA.of_sw ((writesIn_wr (a := stA t)
      (by rw [stA_eq]; exact tword hP ht (K := 3328#u64) (by simp) (by simp))).mono fun b hb =>
      Or.inr ⟨t, htQ, Or.inl hb⟩)) (Endp.ssz_updK_tcb σ _ _) (FpSA.of_wr hw2)⟩
end Wk

section Loop
open Fl4SpecA64
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {N T : Set U64}
  {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

variable (st N T SR Wr) in
/-- `NInv` with the keep, the SC sizes and the footprint from the loop's entry `(σ0, s0)`. -/
def NInvF (Q : Set U64) (n : U64) (σ0 : Fl4SpecA64.State Unit) (s0 : S) (q0 : List Fl4SpecA64.ObjRef) (x : S × U64 × U64) :
    Prop :=
  ∃ σ' y, ∃ rest : List U64, NtfnStateRel N T (L.mem x.1) σ' ∧ SR x.1 σ' ∧
    σ'.kheap (specPtr n) = some (.notification y) ∧
    (rest ≠ [] → y.ntfnObj = .waitingNtfn (rest.map specPtr)) ∧ x.2.1 = rest.headD 0#u64 ∧
    rest.length ≤ x.2.2.val ∧ (∀ t ∈ rest, t ∈ T → L.mem x.1 (affA t) = L.cpu x.1) ∧
    (∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rrn n) (rest.map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rrn n) q0 σ0).1) ∧
    ((Fl4Spec.NonDet.mapMx (rrn n) q0 σ0).2 → (Fl4Spec.NonDet.mapMx (rrn n) (rest.map specPtr) σ').2) ∧
    NtfnSpecKeepA σ0 σ' ∧ SSzA σ0 σ' ∧ FpSA st Q Wr n σ0 s0 x.1 ∧ (∀ t ∈ rest, t ∈ Q) ∧ NtfnTcbKeepA σ0 σ'

/-- The restart tail of the dequeued head, re-establishing `NInvF` (`sig_tail` with the keep and footprint). -/
theorem sigF_tail (hO : SchedOpsA st ar N T SR DL) (hF : SchedFootNA st ar N T SR DL Wr) (hP : NPlaced T N)
    {Q : Set U64} {n : U64} (σ0 : Fl4SpecA64.State Unit) (s0 : S) (q0 : List Fl4SpecA64.ObjRef) {s2 : S}
    {σ' : Fl4SpecA64.State Unit}
    {y : Fl4SpecA64.Notification} {rest' : List U64} {t0 nx fuel1 : U64}
    (hky : σ'.kheap (specPtr n) = some (.notification y))
    (hw : y.ntfnObj = .waitingNtfn ((t0 :: rest').map specPtr)) (hnd : (t0 :: rest').Nodup) (ht0T : t0 ∈ T)
    {xt : Fl4SpecA64.Tcb}
    (hktd : (updK σ' (specPtr n) (.notification (afterDequeue y t0))).kheap (specPtr t0) = some (.tcb xt))
    (hq1 : ∀ n' ∈ N, ∀ z, (updK σ' (specPtr n) (.notification (afterDequeue y t0))).kheap (specPtr n') =
      some (.notification z) → specPtr t0 ∉ z.ntfnObj.ntfnQueue)
    (hR2 : NtfnStateRel N T (L.mem s2) (stsAct (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0)))
      (specPtr t0) (.tcb { xt with tcbState := .restart })) (specPtr t0)))
    (hS2 : SR s2 (stsAct (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0)))
      (specPtr t0) (.tcb { xt with tcbState := .restart })) (specPtr t0)))
    (hdq : Fl4SpecA64.tcbNtfnDequeue (Z := Unit) (specPtr t0) (specPtr n) σ' =
      ({((), updK σ' (specPtr n) (.notification (afterDequeue y t0)))}, False))
    (hnx : nx = rest'.headD 0#u64) (hlen : rest'.length ≤ fuel1.val)
    (hon : ∀ t ∈ t0 :: rest', t ∈ T → L.mem s2 (affA t) = L.cpu s2)
    (hNQ : NotQueued (stsAct (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0)))
      (specPtr t0) (.tcb { xt with tcbState := .restart })) (specPtr t0)) (specPtr t0))
    (hinc : ∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rrn n) ((t0 :: rest').map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rrn n) q0 σ0).1)
    (hfail : (Fl4Spec.NonDet.mapMx (rrn n) q0 σ0).2 →
      (Fl4Spec.NonDet.mapMx (rrn n) ((t0 :: rest').map specPtr) σ').2)
    (hK2 : NtfnSpecKeepA σ0 (stsAct (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0)))
      (specPtr t0) (.tcb { xt with tcbState := .restart })) (specPtr t0)))
    (hZ2 : SSzA σ0 (stsAct (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0)))
      (specPtr t0) (.tcb { xt with tcbState := .restart })) (specPtr t0)))
    (hfp2 : FpSA st Q Wr n σ0 s0 s2) (hqs : ∀ t ∈ rest', t ∈ Q)
    (hM2 : NtfnTcbKeepA σ0 (stsAct (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0)))
      (specPtr t0) (.tcb { xt with tcbState := .restart })) (specPtr t0))) :
    (do
      let s3 ← notification.unblock_sporadic st s2 t0
      let s4 ← sched.possible_switch_to st s3 t0
      ok (ControlFlow.cont (s4, nx, fuel1) : ControlFlow (S × U64 × U64) S)) ⦃ r =>
      ∃ x' : S × U64 × U64, r = (ControlFlow.cont x' : ControlFlow (S × U64 × U64) S) ∧
        NInvF st N T SR Wr Q n σ0 s0 q0 x' ∧ x'.2.2 = fuel1 ⦄ := by
  have hte : specPtr t0 ≠ specPtr n := by
    intro h; rw [h, updK_kheap, Function.update_self] at hktd; cases hktd
  have hk2 : (stsAct (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0))) (specPtr t0)
      (.tcb { xt with tcbState := .restart })) (specPtr t0)).kheap (specPtr t0) =
      some (.tcb { xt with tcbState := .restart }) := by
    rw [stsAct_kheap, updK_kheap, Function.update_self]
  have hkn2 : (stsAct (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0))) (specPtr t0)
      (.tcb { xt with tcbState := .restart })) (specPtr t0)).kheap (specPtr n) =
      some (.notification (afterDequeue y t0)) := by
    rw [stsAct_kheap, updK_kheap, Function.update_of_ne hte.symm, updK_kheap, Function.update_self]
  have hq2 : ∀ n' ∈ N, ∀ z, (stsAct (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0))) (specPtr t0)
      (.tcb { xt with tcbState := .restart })) (specPtr t0)).kheap (specPtr n') =
      some (.notification z) → specPtr t0 ∉ z.ntfnObj.ntfnQueue := by
    intro n' hn' z hz
    have hne : specPtr n' ≠ specPtr t0 := by intro h; rw [h, hk2] at hz; cases hz
    rw [stsAct_kheap, updK_kheap, Function.update_of_ne hne] at hz
    exact hq1 n' hn' z hz
  have hrr : Fl4SpecA64.removeAndRestartNtfnQueuedThread (Z := Unit) (specPtr t0) (specPtr n) σ' = _ :=
    rrn_eq hdq hktd
  have hprog : (do
      let s3 ← notification.unblock_sporadic st s2 t0
      let s4 ← sched.possible_switch_to st s3 t0
      ok (ControlFlow.cont (s4, nx, fuel1) : ControlFlow (S × U64 × U64) S)) =
      (rustRestartTailN st s2 t0 >>= fun s4 => ok (ControlFlow.cont (s4, nx, fuel1) : ControlFlow (S × U64 × U64) S)) := by
    first
      | (simp only [rustRestartTailN, bind_assoc]; done)
      | (unfold rustRestartTailN; rw [bind_assoc_eq])
      | (unfold rustRestartTailN; simp only [Std.bind_tc_eq, Std.bind_assoc])
      | rfl
  rw [hprog]
  refine WP.spec_bind (WP.spec_and
    (hO.restartTail s2 _ t0 _ hR2 hS2 ht0T hk2 rfl hq2 (hon t0 List.mem_cons_self ht0T) hNQ)
    (hF.restartTail s2 _ t0 _ hR2 hS2 ht0T hk2 rfl hq2 (hon t0 List.mem_cons_self ht0T) hNQ)) ?_
  rintro s4 ⟨⟨hnf, σ'', hres, hf, hv, hS4⟩, hw4⟩
  rw [WP.spec_ok]
  have hresx : ((), σ'') ∈ (Endp.specRestartTail (specPtr t0) (stsAct (updK (updK σ' (specPtr n)
      (.notification (afterDequeue y t0))) (specPtr t0) (.tcb { xt with tcbState := .restart })) (specPtr t0))).1 :=
    hres
  refine ⟨_, rfl, ⟨σ'', afterDequeue y t0, rest', hR2.frame hP hf hv, hS4, hv.1 _ _ hkn2,
    afterDequeue_obj hw hnd, hnx, hlen,
    fun t ht hT => (hO.coreKeep _ _ _ _ hS2 hS4).onCore hT (hon t (List.mem_cons_of_mem _ ht) hT),
    fun z hz => hinc z (Endp.mapMx_cons_mem (g := rrn n) (l := rest'.map specPtr) (by (try simp only [rrn]); rw [hrr]; exact hres) z hz),
    fun hw' => Det.detAt_bind_fail ((Det.det_removeAndRestartNtfn _ _).at σ') (by (try simp only [rrn]); rw [hrr]; exact hnf)
      (by (try simp only [rrn]); rw [hrr]; exact hres) (hfail hw'),
    hK2.trans (specRestartTail_nkA _ _ _ hresx), hZ2.trans (specRestartTail_ssz _ hresx),
    FpSA.trans hF.back hfp2 hZ2 (FpSA.of_wr hw4), hqs,
    hM2.trans (NtfnTcbKeepA.of_scOnly (specRestartTail_tkA _ _ _ hresx))⟩, rfl⟩

/-- **One dequeue-and-restart step of the loop** with the keep and footprint. -/
theorem sigF_deq (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hF : SchedFootNA st ar N T SR DL Wr)
    (hP : NPlaced T N) {Q : Set U64} {n : U64}
    (hn : n ∈ N) (σ0 : Fl4SpecA64.State Unit) (s0 : S) (q0 : List Fl4SpecA64.ObjRef) {s : S}
    {σ' : Fl4SpecA64.State Unit}
    {y : Fl4SpecA64.Notification} {rest' : List U64} {t0 nx fuel1 : U64}
    (hR : NtfnStateRel N T (L.mem s) σ') (hSR : SR s σ') (hky : σ'.kheap (specPtr n) = some (.notification y))
    (hw : y.ntfnObj = .waitingNtfn ((t0 :: rest').map specPtr)) (hst : stOf (L.mem s) n = 1#u64)
    (hQ : QueueRel (L.mem s) T .Ep (qOf (L.mem s) n) (t0 :: rest'))
    (hB : ∀ z ∈ t0 :: rest', BlockedOn (L.mem s) n z)
    (hnx : nx = rest'.headD 0#u64) (hlen : rest'.length ≤ fuel1.val)
    (hon : ∀ t ∈ t0 :: rest', t ∈ T → L.mem s (affA t) = L.cpu s)
    (hinc : ∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rrn n) ((t0 :: rest').map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rrn n) q0 σ0).1)
    (hfail : (Fl4Spec.NonDet.mapMx (rrn n) q0 σ0).2 →
      (Fl4Spec.NonDet.mapMx (rrn n) ((t0 :: rest').map specPtr) σ').2)
    (hK : NtfnSpecKeepA σ0 σ') (hZ : SSzA σ0 σ') (hfp : FpSA st Q Wr n σ0 s0 s)
    (hqs : ∀ t ∈ t0 :: rest', t ∈ Q) (hM : NtfnTcbKeepA σ0 σ') :
    (do
      let s1 ← notification.ntfn_dequeue st s n t0
      let s2 ← sched.set_thread_state st s1 t0 sched.TS_RESTART
      let s3 ← notification.unblock_sporadic st s2 t0
      let s4 ← sched.possible_switch_to st s3 t0
      ok (ControlFlow.cont (s4, nx, fuel1) : ControlFlow (S × U64 × U64) S)) ⦃ r =>
      ∃ x' : S × U64 × U64, r = (ControlFlow.cont x' : ControlFlow (S × U64 × U64) S) ∧
        NInvF st N T SR Wr Q n σ0 s0 q0 x' ∧ x'.2.2 = fuel1 ⦄ := by
  have hd : t0 ∈ t0 :: rest' := List.mem_cons_self
  have ht0T : t0 ∈ T := hQ.mem t0 hd
  obtain ⟨xt, hkt, hxt⟩ := hR.tcb t0 ht0T
  obtain ⟨m6, hm6⟩ : ∃ m, xt.tcbState = .blockedOnNotification m := by
    have := hxt.st
    rw [(hB t0 hd).1] at this
    exact tsCode_six' this.symm
  have hmem : specPtr t0 ∈ Fl4SpecA64.ntfnQueueOf y := by
    show specPtr t0 ∈ y.ntfnObj.ntfnQueue
    rw [hw]; simp [Fl4SpecA64.Ntfn.ntfnQueue]
  have hdq : Fl4SpecA64.tcbNtfnDequeue (Z := Unit) (specPtr t0) (specPtr n) σ' =
      ({((), updK σ' (specPtr n) (.notification (afterDequeue y t0)))}, False) := tcbNtfnDequeue_eq hky hmem
  have hte : specPtr t0 ≠ specPtr n := by intro h; rw [h, hky] at hkt; cases hkt
  have hktd : (updK σ' (specPtr n) (.notification (afterDequeue y t0))).kheap (specPtr t0) = some (.tcb xt) := by
    rw [updK_kheap, Function.update_of_ne hte, hkt]
  refine WP.spec_bind (ntfn_dequeue_full hP s hn t0 _ hQ hd) ?_
  rintro s1 ⟨h1, h2, h3⟩
  obtain ⟨hR1, hq1⟩ := rel_after_dequeue hR hn hky hw hQ hB hd h1 h2 h3 hst
  have hSR1 : SR s1 (updK σ' (specPtr n) (.notification (afterDequeue y t0))) :=
    hH.stable _ _ _ _ hSR h3.foot (NtfnStep.ntfnK (y := afterDequeue y t0) hky rfl rfl) (Endp.NoBlockE.ntfnK _ _ _)
  have hKa : NtfnSpecKeepA σ' (updK σ' (specPtr n) (.notification (afterDequeue y t0))) :=
    NtfnSpecKeepA.of_upd hky rfl ⟨_, rfl⟩
  have hKb : NtfnSpecKeepA (updK σ' (specPtr n) (.notification (afterDequeue y t0)))
      (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0))) (specPtr t0)
        (.tcb { xt with tcbState := .restart })) :=
    NtfnSpecKeepA.of_upd hktd rfl ⟨_, rfl, rfl, rfl, rfl⟩
  have hKc : NtfnSpecKeepA (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0))) (specPtr t0)
        (.tcb { xt with tcbState := .restart }))
      (stsAct (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0))) (specPtr t0)
        (.tcb { xt with tcbState := .restart })) (specPtr t0)) := fun p => Or.inl (by rw [stsAct_kheap])
  have hZ1 : SSzA σ0 (updK σ' (specPtr n) (.notification (afterDequeue y t0))) :=
    hZ.trans (ssz_updK_ntfn _ _ _)
  have hZ1' := hZ1.trans (ssz_updK_tcb _ (specPtr t0) { xt with tcbState := .restart })
  have hfp1 : FpSA st Q Wr n σ0 s0 s1 :=
    FpSA.trans hF.back hfp hZ (FpSA.of_sw (h3.sigW hP hn hqs))
  have hMa : NtfnTcbKeepA σ' (updK σ' (specPtr n) (.notification (afterDequeue y t0))) :=
    NtfnTcbKeepA.of_ntfn hky rfl rfl
  have hMb : NtfnTcbKeepA (updK σ' (specPtr n) (.notification (afterDequeue y t0)))
      (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0))) (specPtr t0)
        (.tcb { xt with tcbState := .restart })) :=
    NtfnTcbKeepA.of_tcb hktd rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨⟨m6, hm6⟩, rfl⟩⟩ rfl
  have hMc : NtfnTcbKeepA (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0))) (specPtr t0)
        (.tcb { xt with tcbState := .restart }))
      (stsAct (updK (updK σ' (specPtr n) (.notification (afterDequeue y t0))) (specPtr t0)
        (.tcb { xt with tcbState := .restart })) (specPtr t0)) :=
    NtfnTcbKeepA.of_scOnly ⟨fun p o h _ => by rw [stsAct_kheap]; exact h, by unfold stsAct; split <;> rfl⟩
  refine WP.spec_bind (set_thread_state_sigF hH hO hF hP n s1 _ hR1 hSR1 ht0T hktd hq1 (hqs t0 hd) .restart (fun _ h => by cases h)
    sched.TS_RESTART (by rw [tsVals.2.1]; rfl)
    (Endp.NoBlockE.updT hktd _ (Or.inr (Or.inl ⟨rfl, (by rw [hm6]; exact fun h => by cases h),
      Or.inl (Or.inr (Or.inl ⟨m6, hm6⟩))⟩)))) ?_
  rintro s2 ⟨hR2, hS2, hfs2⟩
  exact sigF_tail hO hF hP σ0 s0 q0 hky hw hQ.nodup ht0T hktd hq1 hR2 hS2 hdq hnx hlen
    (fun t ht hT => (hO.coreKeep _ _ _ _ hSR hS2).onCore hT (hon t ht hT))
    ((hH.notQueued s1 _ t0 xt hSR1 hktd (by rw [hm6]; rfl)).sts _ _ _) hinc hfail
    (hK.trans (hKa.trans (hKb.trans hKc))) (hZ1'.trans (ssz_stsAct _ _))
    (FpSA.trans hF.back hfp1 hZ1 hfs2) (fun t ht => hqs t (List.mem_cons_of_mem _ ht))
    (hM.trans (hMa.trans (hMb.trans hMc)))

set_option maxHeartbeats 4000000 in
/-- **The loop of `cancel_all_signals`** with the keep and footprint. -/
theorem sigF_loop (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hF : SchedFootNA st ar N T SR DL Wr)
    (hP : NPlaced T N)
    {Q : Set U64} {n : U64} (hn : n ∈ N) (σ0 : Fl4SpecA64.State Unit) (s0 : S) (q0 : List Fl4SpecA64.ObjRef)
    (x0 : S × U64 × U64) (h0 : NInvF st N T SR Wr Q n σ0 s0 q0 x0) :
    notification.cancel_all_signals_loop st x0.1 n x0.2.1 x0.2.2 ⦃ s' =>
      ¬ (Fl4Spec.NonDet.mapMx (rrn n) q0 σ0).2 ∧
      ∃ σf, ((), σf) ∈ (Fl4Spec.NonDet.mapMx (rrn n) q0 σ0).1 ∧ NtfnStateRel N T (L.mem s') σf ∧ SR s' σf ∧
        NtfnSpecKeepA σ0 σf ∧ SSzA σ0 σf ∧ FpSA st Q Wr n σ0 s0 s' ∧ NtfnTcbKeepA σ0 σf ⦄ := by
  unfold notification.cancel_all_signals_loop
  apply loop.spec_decr_nat (measure := fun x : S × U64 × U64 => x.2.2.val)
    (inv := NInvF st N T SR Wr Q n σ0 s0 q0) _ _ x0 ?_ h0
  rintro ⟨s, t, fuel⟩ ⟨σ', y, rest, hR, hSR, hky, hw, ht, hlen, hon, hinc, hfail, hK, hZ, hfp, hqs, hM⟩
  simp only at hR hSR hky hw ht hlen hon hinc hfail hK hZ hfp hqs hM ⊢
  unfold notification.cancel_all_signals_loop.body
  step with obj.Tcb.is_null.spec as ⟨bn, hbn⟩
  cases rest with
  | nil =>
    simp only [List.headD_nil] at ht
    subst ht
    simp only [hbn, decide_true, ↓reduceIte, WP.spec_ok]
    exact ⟨fun h => hfail h, σ', hinc _ rfl, hR, hSR, hK, hZ, hfp, hM⟩
  | cons t0 rest' =>
    simp only [List.headD_cons] at ht
    subst t
    have hw' := hw (List.cons_ne_nil _ _)
    have hobj := (hR.at_ntfn hn hky).obj
    rw [hw'] at hobj
    obtain ⟨hst, xs, -, hxs, hQ, hB⟩ := hobj
    have hxs' : xs = t0 :: rest' :=
      (List.map_injective_iff.2 (fun a b h => specPtr_inj h) hxs).symm
    subst hxs'
    have ht0T : t0 ∈ T := hQ.mem t0 (by simp)
    have ht00 : t0 ≠ 0#u64 := hQ.ne0 hP.tcb t0 (by simp)
    have hf0 : fuel > 0#u64 := by
      simp only [List.length_cons] at hlen
      show (0#u64 : U64).val < fuel.val; simp; omega
    simp only [hbn, ht00, decide_false, Bool.false_eq_true, ↓reduceIte, hf0]
    step as ⟨fuel1, hfuel1⟩
    have hseg := hQ.seg
    rw [show t0 :: rest' = [] ++ t0 :: rest' from rfl, Seg_mid] at hseg
    obtain ⟨-, -, hnext, -⟩ := hseg
    unfold tcbqueue.next_of
    step with tcbqueue.next.spec as ⟨nx, hnx⟩
    try simp only [bind_ok]
    refine WP.spec_mono (sigF_deq hH hO hF hP hn σ0 s0 q0 hR hSR hky hw' hst hQ hB (by rw [hnx, hnext])
      (by rw [hfuel1]; simp only [List.length_cons] at hlen; scalar_tac) hon hinc hfail hK hZ hfp hqs hM) ?_
    rintro r ⟨x', rfl, hI, hf⟩
    exact ⟨hI, by rw [hf, hfuel1]; scalar_tac⟩

set_option maxHeartbeats 4000000 in
/-- **`cancel_all_signals` refines `cancel_all_signals`** on `NtfnStateRel ∧ SR`, also exporting the spec keep, the
SC sizes and the loop's write set. -/
theorem cancel_all_signals_relF (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL)
    (hF : SchedFootNA st ar N T SR DL Wr) (hP : NPlaced T N)
    (s : S) (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ) {n : U64} (hn : n ∈ N)
    (hon : ∀ z, σ.kheap (specPtr n) = some (.notification z) → ∀ t ∈ T, specPtr t ∈ z.ntfnObj.ntfnQueue →
      L.mem s (affA t) = L.cpu s)
    {Q : Set U64} (hQs : ∀ z, σ.kheap (specPtr n) = some (.notification z) → ∀ t ∈ T,
      specPtr t ∈ z.ntfnObj.ntfnQueue → t ∈ Q) :
    notification.cancel_all_signals st s n ⦃ s' => ¬ (Fl4SpecA64.cancelAllSignals (Z := Unit) (specPtr n) σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.cancelAllSignals (Z := Unit) (specPtr n) σ).1 ∧
      NtfnStateRel N T (L.mem s') σ' ∧ SR s' σ' ∧ NtfnSpecKeepA σ σ' ∧ SSzA σ σ' ∧ FpSA st Q Wr n σ s s' ∧
      NtfnTcbKeepA σ σ' ⦄ := by
  obtain ⟨y, hky, hy⟩ := hR.ntfn n hn
  unfold notification.cancel_all_signals
  step with obj.Ntfn.state.spec as ⟨i, hi⟩
  rw [epState_eq] at hi
  cases hw : y.ntfnObj with
  | waitingNtfn q =>
    have hsw : i = obj.NTFN_WAITING := by rw [hi]; exact stOf_waiting hy.obj hw
    have hsp : Fl4SpecA64.cancelAllSignals (Z := Unit) (specPtr n) σ =
        (Fl4Spec.NonDet.mapMx (rrn n) q >>= fun _ => Fl4SpecA64.rescheduleRequired) σ := by
      unfold Fl4SpecA64.cancelAllSignals
      rw [nd_bind_one (getNotification_eq hky), hw]
    simp only [hsw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hobj := hy.obj
    rw [hw] at hobj
    obtain ⟨-, xs, -, hqx, hQ, -⟩ := hobj
    step with notification.get_queue.spec as ⟨qq, hqq⟩
    have hfuel : layout.WALK_FUEL.val = 2 ^ 64 - 1 := by simp [layout.WALK_FUEL, U64.rMax]
    have hI0 : NInvF st N T SR Wr Q n σ s q (s, qq.head, layout.WALK_FUEL) :=
      ⟨σ, y, xs, hR, hSR, hky, fun _ => by rw [hw, hqx], by rw [hqq, epQ_eq, hQ.head],
        by rw [hfuel]; exact Endp.len_le_max xs hQ.nodup (hQ.ne0 hP.tcb),
        fun t ht hT => hon y hky t hT (by rw [hw]; show specPtr t ∈ q; rw [hqx]; exact List.mem_map.2 ⟨t, ht, rfl⟩),
        fun z hz => by rw [hqx]; exact hz, fun h => by rw [← hqx]; exact h,
        NtfnSpecKeepA.refl σ, SSzA.refl σ, FpSA.refl σ s,
        fun t ht => hQs y hky t (hQ.mem t ht) (by rw [hw]; show specPtr t ∈ q; rw [hqx]; exact List.mem_map.2 ⟨t, ht, rfl⟩),
        NtfnTcbKeepA.refl σ⟩
    refine WP.spec_bind (sigF_loop hH hO hF hP hn σ s q _ hI0) ?_
    rintro s1 ⟨hnf, σf, hmf, hRf, hSf, hKf, hZf, hFf, hMf⟩
    refine WP.spec_mono (WP.spec_and (hO.reschedule s1 σf hRf hSf) (hF.reschedule s1 σf hRf hSf)) ?_
    rintro s2 ⟨⟨hnr2, σr, hrs, hf2, hv2, hS2⟩, hw2⟩
    refine ⟨?_, σr, ?_, hRf.frame hP hf2 hv2, hS2, hKf.trans (rescheduleRequired_nkA _ _ hrs),
      hZf.trans (rescheduleRequired_ssz hrs), FpSA.trans hF.back hFf hZf (FpSA.of_wr hw2),
      hMf.trans (NtfnTcbKeepA.of_scOnly (rescheduleRequired_tkA _ _ hrs))⟩
    · rw [hsp]
      exact fun h => hnr2 (Det.detAt_bind_fail
        ((Det.det_mapMx (fun a => Det.det_removeAndRestartNtfn a _) q).at σ) hnf hmf h)
    rw [hsp]
    exact ⟨((), σf), hmf, hrs⟩
  | idleNtfn =>
    have hsw : i = obj.NTFN_IDLE := by rw [hi]; exact stOf_idle hy.obj hw
    have hsp : Fl4SpecA64.cancelAllSignals (Z := Unit) (specPtr n) σ = ({((), σ)}, False) := by
      unfold Fl4SpecA64.cancelAllSignals
      rw [nd_bind_one (getNotification_eq hky), hw]
      rfl
    simp only [hsw, ntfn_consts.1, ntfn_consts.2.1, show (0#u64 : U64) ≠ 1#u64 by decide, bne_iff_ne, ne_eq,
      not_false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨by rw [hsp]; exact fun h => h, σ, by rw [hsp]; rfl, hR, hSR, NtfnSpecKeepA.refl σ, SSzA.refl σ,
      FpSA.refl σ s, NtfnTcbKeepA.refl σ⟩
  | activeNtfn b =>
    have hsw : i = obj.NTFN_ACTIVE := by rw [hi]; exact stOf_active hy.obj hw
    have hsp : Fl4SpecA64.cancelAllSignals (Z := Unit) (specPtr n) σ = ({((), σ)}, False) := by
      unfold Fl4SpecA64.cancelAllSignals
      rw [nd_bind_one (getNotification_eq hky), hw]
      rfl
    simp only [hsw, ntfn_consts.2.1, ntfn_consts.2.2, show (2#u64 : U64) ≠ 1#u64 by decide, bne_iff_ne, ne_eq,
      not_false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨by rw [hsp]; exact fun h => h, σ, by rw [hsp]; rfl, hR, hSR, NtfnSpecKeepA.refl σ, SSzA.refl σ,
      FpSA.refl σ s, NtfnTcbKeepA.refl σ⟩

end Loop

end

end Fl4ProofsA64.P3.Notif
