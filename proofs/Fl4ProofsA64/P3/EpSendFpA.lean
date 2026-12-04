/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-2b): **the narrow write set of `send_ipc` to a waiting receiver**, the sibling of
`EpSendRecvA.send_ipc_recvA`'s footprint `FpA` (whose `EWrite` covers the links and block word of every TCB).

**`send_ipc_recv_fpA`**: under `send_ipc_recvA`'s hypotheses, FL4 writes only `SendFpA`: the dequeue's and the
transfer's words (`RecvFpA`: the endpoint, the `Ep` links of the threads blocked on it, the receiver's registers,
the IPC buffers), reply objects' thread words, the state words of the sender and the receiver, and scheduler words.
The `*_fpA` helpers are the narrow write sets of `EpSendRecvA`'s steps, also used by the donating arm
(`IpcScSendPushA`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.EpSendRecvA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

variable (st T R Bf Wr) in
/-- The write set of `send_ipc` from `t` to the waiting receiver `d` of the endpoint `e` (module docstring); the
sender's state word only if it may block (`W`: a call or a faulted sender). -/
def SendFpA (σ : Fl4SpecA64.State Unit) (s : S) (t e d : U64) (W : Prop) (b : U64) : Prop :=
  RecvFpA st T Bf s e d b ∨ (∃ r ∈ R, b = rTcbA r) ∨ (W ∧ b = stA t) ∨ b = stA d ∨ Wr σ s b

/-- A later segment (its scheduler words taken at its own entry state) stays inside an earlier write set. -/
theorem WritesIn.schedA (F : SchedFootEA st T E R Bf SR Wr) {σ σ1 : Fl4SpecA64.State Unit} {s s1 s2 : S}
    {Q B : U64 → Prop} (h1 : WritesIn st s s1 Q) (hz : SSzA σ σ1)
    (h2 : WritesIn st s1 s2 (fun b => B b ∨ Wr σ1 s1 b)) (hB : ∀ b, B b → Q b) (hW : ∀ b, Wr σ s b → Q b) :
    WritesIn st s s2 Q :=
  (WritesIn.trans (st := st) h1 h2).mono fun b h =>
    h.elim id fun h => h.elim (hB b) fun h => hW b (F.back hz h1.1 h)

/-- `set_thread_state_fromF`'s narrow write set: the state word and scheduler words. -/
theorem set_thread_state_fpA (hO : SchedOpsE0A st T E R Bf SR) (hF : SchedFootE0A st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) {s0 : S}
    {σ0 : Fl4SpecA64.State Unit} (hSR0 : SR s0 σ0) (s : S) (σ : Fl4SpecA64.State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hW0 : WritesIn st s0 s (EWrite T E R Bf)) (hS0 : EpStep σ0 σ)
    {t : U64} (ht : t ∈ T) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (ts : Fl4SpecA64.ThreadState) (hts : tsCode ts < 3) (code : U64) (hcode : code.val = tsCode ts)
    (hNB : NoBlockE σ0 (updK σ (specPtr t) (.tcb { x with tcbState := ts }))) :
    sched.set_thread_state st s t code ⦃ s' => WritesIn st s s' (fun b => b = stA t ∨ Wr σ s b) ⦄ := by
  unfold sched.set_thread_state
  step with obj.Tcb.set_state.spec as ⟨s1, hs1⟩
  subst hs1
  obtain ⟨hR1, hW1, hS1⟩ := write_state_rel hP s σ hR ht hk hq ts hts code hcode
  have hSR1 := hO.stable _ _ _ _ hSR0 (WritesIn.ew hW0 hW1) (hS0.trans hS1) hNB
  have hw1 : WritesIn st s (L.wr s (stA t) code) (fun b => b = stA t) := writesIn_wr (a_st (hP.tcb t ht)).1
  refine WP.spec_mono (hF.scheduleTcb _ _ t hR1 hSR1 ht) fun s2 hw => ?_
  exact (WritesIn.trans (st := st) hw1 hw).mono fun b h => h.imp id (hF.back (ssz_updK_tcb σ _ _) hw1.1)

/-- `set_thread_state_blockA`'s narrow write set. -/
theorem set_thread_state_block_fpA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hNQ : NotQueued σ (specPtr t)) (hRB : RelIfBound σ (specPtr t))
    (hsane : ∀ u, σ.schedulerAction = .switchThread u → u ≠ specPtr t) (hni : specPtr t ≠ σ.idleThread)
    (ts : Fl4SpecA64.ThreadState) (hts : tsCode ts < 3) (code : U64) (hcode : code.val = tsCode ts) :
    sched.set_thread_state st s t code ⦃ s' => WritesIn st s s' (fun b => b = stA t ∨ Wr σ s b) ⦄ := by
  unfold sched.set_thread_state
  step with obj.Tcb.set_state.spec as ⟨s1, hs1⟩
  subst hs1
  obtain ⟨hR1, hW1, hS1⟩ := write_state_rel hP s σ hR ht hk hq ts hts code hcode
  have hSR1 := hO.block _ _ _ _ t hSR hNQ hRB hsane hni hW1 hS1 fun p x' y' h1 h2 hp => by
    rw [updK_kheap, Function.update_of_ne hp, h1] at h2
    injection h2 with h2; injection h2 with h2; subst h2; exact ⟨rfl, id⟩
  have hw1 : WritesIn st s (L.wr s (stA t) code) (fun b => b = stA t) := writesIn_wr (a_st (hP.tcb t ht)).1
  refine WP.spec_mono (hF.scheduleTcb _ _ t hR1 hSR1 ht) fun s2 hw => ?_
  exact (WritesIn.trans (st := st) hw1 hw).mono fun b h => h.imp id (hF.back (ssz_updK_tcb σ _ _) hw1.1)

/-- `send_recv_replyA`'s narrow write set. -/
theorem send_recv_reply_fpA (hO : SchedOpsE0A st T E R Bf SR) (hF : SchedFootE0A st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) {s1 s2 : S}
    {σ1 σ2 : Fl4SpecA64.State Unit} (hS1 : SR s1 σ1) (hR2 : EpStateRel T E R Bf (L.mem s2) σ2)
    (hW2 : WritesIn st s1 s2 (EWrite T E R Bf)) (hE2 : EpStep σ1 σ2) {t d : U64} (hdT : d ∈ T)
    (hfr2 : ∀ p, p ≠ specPtr d → σ2.kheap p = σ1.kheap p) (htd' : specPtr t ≠ specPtr d)
    {xd x2 : Fl4SpecA64.Tcb} (hkd1 : σ1.kheap (specPtr d) = some (.tcb xd))
    (hkd2 : σ2.kheap (specPtr d) = some (.tcb x2)) {e : Fl4SpecA64.ObjRef} {rep : Option Fl4SpecA64.ObjRef}
    {dd : Fl4SpecA64.ReceiverPayload}
    (hst1 : xd.tcbState = .blockedOnReceive e rep dd) (hst2 : x2.tcbState = .blockedOnReceive e rep dd)
    (hrr : ∀ r, rep = some r → ∃ xr, σ2.kheap r = some (.reply xr) ∧ xr.replyTcb = some (specPtr d))
    (hq2 : ∀ e ∈ E, ∀ z, σ2.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue)
    (i : U64) (hi : i = L.mem s2 (tReplyA d)) :
    (if (i != 0#u64) = true then ipc.reply_unlink st s2 i d else ok s2) ⦃ s3 =>
      WritesIn st s2 s3 (fun b => (∃ r ∈ R, b = rTcbA r) ∨ b = stA d ∨ Wr σ2 s2 b) ⦄ := by
  subst hi
  have hxd2 := hR2.at_tcb hdT hkd2
  obtain ⟨hrw, hrR⟩ := hxd2.recv _ _ _ hst2
  have hO2 : OnlyT σ1 σ2 (specPtr d) := fun q hq x' y' h1 h2 => by
    rw [hfr2 q hq, h1] at h2; injection h2 with h2; injection h2 with h2; exact h2.symm
  have hblk : Fl4SpecA64.runnable xd.tcbState = false ∧ xd.tcbState ≠ .idleThreadState := by
    rw [hst1]; exact ⟨rfl, fun h => by cases h⟩
  cases rep with
  | none =>
    have h0 : L.mem s2 (tReplyA d) = 0#u64 := optRef_none hrw
    simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact WritesIn.refl _ _
  | some r =>
    obtain ⟨hw0, hwr⟩ := optRef_some hrw
    have hwR := hrR (by simp)
    have hne0 : (L.mem s2 (tReplyA d) != 0#u64) = true := by simpa using hw0
    simp only [hne0, ↓reduceIte]
    subst hwr
    obtain ⟨xr, hkr, -⟩ := hrr _ rfl
    generalize L.mem s2 (tReplyA d) = i at hwR hkr ⊢
    have hit : specPtr i ≠ specPtr d := by intro h; rw [h, hkd2] at hkr; cases hkr
    have hal := (a_rtcb hP hwR).1
    have hag := agree_wr (L := L) (s := s2) (v := 0#u64) hal
    have hR3 : EpStateRel T E R Bf (L.mem (L.wr s2 (rTcbA i) 0#u64))
        (updK σ2 (specPtr i) (.reply { xr with replyTcb := none })) :=
      hR2.upd_reply hP hwR _ (hag.mono fun b hb => by rw [Endp.rTcbA_val]; exact hb.2) (by rw [rd_wr_eq hal, optRef_zero])
    have hW3 : WritesIn st s2 (L.wr s2 (rTcbA i) 0#u64) (EWrite T E R Bf) :=
      (writesIn_wr hal).mono fun b hb => by subst hb; exact Or.inr (Or.inl ⟨i, hwR, Endp.rTcbA_val i⟩)
    have hk3 : (updK σ2 (specPtr i) (.reply { xr with replyTcb := none })).kheap (specPtr d) = some (.tcb x2) := by
      rw [updK_kheap, Function.update_of_ne hit.symm, hkd2]
    have hq3 := notq_updR (E := E) hq2 i { xr with replyTcb := none }
    unfold ipc.reply_unlink
    step with obj.Reply.set_tcb.spec as ⟨s3, hs3⟩
    subst hs3
    have hw1 : WritesIn st s2 (L.wr s2 (rTcbA i) 0#u64) (fun b => b = rTcbA i) := writesIn_wr hal
    refine WP.spec_mono (set_thread_state_fpA hO hF hP hS1 _ _ hR3 (WritesIn.ew hW2 hW3)
      (hE2.trans (EpStep.reply hkr none)) hdT hk3 hq3 .inactive (by decide) sched.TS_INACTIVE
      (by unfold sched.TS_INACTIVE; rfl)
      (NoBlockE.only hkd1 (by rw [updK_kheap, Function.update_self]) ((hO2.updO _ fun _ h => by cases h).updP _)
        (Or.inr (Or.inr ⟨rfl, hblk⟩)))) fun s4 hw => ?_
    exact (WritesIn.trans (st := st) hw1 hw).mono fun b h => h.elim (fun h => Or.inl ⟨i, hwR, h⟩)
      fun h => Or.inr (h.imp id (hF.back (ssz_updK_reply σ2 _ _) hw1.1))

/-- `send_tail_fromA`'s narrow write set: scheduler words. -/
theorem send_tail_fpA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (a : A) {s s3 s5 : S} {σ σ3 : Fl4SpecA64.State Unit} (hSR : SR s σ) {d : U64} (hdT : d ∈ T)
    (hon : L.mem s (affA d) = L.cpu s) {x3 : Fl4SpecA64.Tcb} (hS3 : SR s3 σ3)
    (hkd3 : σ3.kheap (specPtr d) = some (.tcb x3)) (hnr : Fl4SpecA64.runnable x3.tcbState = false)
    (hq3 : ∀ e ∈ E, ∀ z, σ3.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue)
    (hR5 : EpStateRel T E R Bf (L.mem s5)
      (stsAct (updK σ3 (specPtr d) (.tcb { x3 with tcbState := .running })) (specPtr d)))
    (hS5 : SR s5 (stsAct (updK σ3 (specPtr d) (.tcb { x3 with tcbState := .running })) (specPtr d))) :
    (do
      let s6 ← endpoint.unblock_sporadic st s5 d
      let s7 ← sched.possible_switch_to st s6 d
      ok (s7, a)) ⦃ r => WritesIn st s5 r.1
        (Wr (stsAct (updK σ3 (specPtr d) (.tcb { x3 with tcbState := .running })) (specPtr d)) s5) ⦄ := by
  obtain ⟨hk5, hq5, -, -⟩ := sts_facts hkd3 hq3 .running
  have hprog : (do
      let s6 ← endpoint.unblock_sporadic st s5 d
      let s7 ← sched.possible_switch_to st s6 d
      ok (s7, a)) = (rustRestartTail st s5 d >>= fun s7 => ok (s7, a)) := by
    first
      | (simp only [rustRestartTail, bind_assoc]; done)
      | (unfold rustRestartTail; simp only [Std.bind_tc_eq, Std.bind_assoc])
  rw [hprog]
  have hcore := (hO.coreKeep _ _ _ _ hSR hS5).onCore hdT hon
  have hnq : NotQueued (stsAct (updK σ3 (specPtr d) (.tcb { x3 with tcbState := .running })) (specPtr d))
      (specPtr d) := (hO.notQueued _ _ d x3 hS3 hkd3 hnr).sts _ _ _
  refine WP.spec_bind (hF.restartTail s5 _ d _ hR5 hS5 hdT hk5 (Or.inl rfl) hq5 hcore hnq) fun s7 hw => ?_
  rw [WP.spec_ok]
  exact hw

/-- `send_block_tailA`'s narrow write set: the two state words and scheduler words. -/
theorem send_block_tail_fpA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) (a : A) {s s3 : S}
    {σ σ3 : Fl4SpecA64.State Unit} (hSR : SR s σ) {t d : U64} (ht : t ∈ T) (hdT : d ∈ T) (htd : t ≠ d)
    (hon : L.mem s (affA d) = L.cpu s) {xt x3 : Fl4SpecA64.Tcb} (hR3 : EpStateRel T E R Bf (L.mem s3) σ3)
    (hS3 : SR s3 σ3) (hkt3 : σ3.kheap (specPtr t) = some (.tcb xt)) (hsr : SndRunA σ3 (specPtr t) xt)
    (hkd3 : σ3.kheap (specPtr d) = some (.tcb x3)) (hnr3 : Fl4SpecA64.runnable x3.tcbState = false)
    (hni3 : x3.tcbState ≠ .idleThreadState) (hcls3 : inClassR x3.tcbState x3.tcbFault ∨ RelIfBound σ3 (specPtr d))
    (hq3 : ∀ e ∈ E, ∀ z, σ3.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue) :
    (do
      let (s4, a1) ← (do
        let s5 ← sched.set_thread_state st s3 t sched.TS_INACTIVE
        ok (s5, a))
      let s5 ← sched.set_thread_state st s4 d sched.TS_RUNNING
      let s6 ← endpoint.unblock_sporadic st s5 d
      let s7 ← sched.possible_switch_to st s6 d
      ok (s7, a1)) ⦃ r => WritesIn st s3 r.1 (fun b => b = stA t ∨ b = stA d ∨ Wr σ3 s3 b) ⦄ := by
  obtain ⟨hrun, hNQ, hsane, hni⟩ := hsr
  have hqt := not_queued_codeA hR3 ht hkt3 (runnable_codeA hrun)
  have hRB : RelIfBound σ3 (specPtr t) := hO.rd _ _ _ _ hS3 hkt3 (Or.inl hrun)
  have hdt' : specPtr d ≠ specPtr t := fun h => htd (specPtr_inj h).symm
  have hA : (do
      let s5 ← sched.set_thread_state st s3 t sched.TS_INACTIVE
      ok (s5, a)) ⦃ r => (EpStateRel T E R Bf (L.mem r.1)
        (stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive })) (specPtr t)) ∧
        SR r.1 (stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive })) (specPtr t))) ∧
        WritesIn st s3 r.1 (fun b => b = stA t ∨ Wr σ3 s3 b) ⦄ :=
    WP.spec_bind (WP.spec_and (set_thread_state_blockA hO hF hP s3 σ3 hR3 hS3 ht hkt3 hqt hNQ hRB hsane hni
      .inactive (by decide) sched.TS_INACTIVE (by unfold sched.TS_INACTIVE; rfl))
      (set_thread_state_block_fpA hO hF hP s3 σ3 hR3 hS3 ht hkt3 hqt hNQ hRB hsane hni
      .inactive (by decide) sched.TS_INACTIVE (by unfold sched.TS_INACTIVE; rfl)))
      fun s5 h5 => by rw [WP.spec_ok]; exact ⟨⟨h5.1.1, h5.1.2.1⟩, h5.2⟩
  refine WP.spec_bind hA ?_
  rintro ⟨s4, a1⟩ ⟨⟨hR4, hS4⟩, hw4⟩
  dsimp only at hR4 hS4 hw4 ⊢
  have hk4 : (stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive })) (specPtr t)).kheap (specPtr d) =
      some (.tcb x3) := by rw [stsAct_kheap, updK_kheap, Function.update_of_ne hdt', hkd3]
  have hq4 : ∀ e ∈ E, ∀ z, (stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive }))
      (specPtr t)).kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue := by
    intro e he z hz
    rw [stsAct_kheap, updK_kheap] at hz
    by_cases hne : specPtr e = specPtr t
    · rw [hne, Function.update_self] at hz; cases hz
    · rw [Function.update_of_ne hne] at hz; exact hq3 e he z hz
  have hcls4 : inClassR x3.tcbState x3.tcbFault ∨ RelIfBound (stsAct (updK σ3 (specPtr t)
      (.tcb { xt with tcbState := .inactive })) (specPtr t)) (specPtr d) :=
    hcls3.imp id fun h => RelIfBound.keep h (by rw [stsAct_releaseQueue]; rfl) (by rw [stsAct_curTime]; rfl)
    (fun x' hx' => ⟨x', by rwa [stsAct_kheap, updK_kheap, Function.update_of_ne hdt'] at hx', rfl⟩)
    (fun q y n hq' => by
      rw [stsAct_kheap, updK_kheap, Function.update_apply] at hq'
      split_ifs at hq' <;> first | exact hq' | cases hq')
  have hNB := NoBlockE.updT (σ := stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive })) (specPtr t))
    hk4 { x3 with tcbState := .running } (Or.inr (Or.inl ⟨rfl, hni3, hcls4⟩))
  have hz4 : SSzA σ3 (stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive })) (specPtr t)) :=
    (ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _)
  refine WP.spec_bind (WP.spec_and
    (set_thread_state_relF hO hF hP s4 _ hR4 hS4 hdT hk4 hq4 .running (by decide)
      sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl) hNB)
    (set_thread_state_fpA hO.to0 hF.to0 hP hS4 s4 _ hR4 (WritesIn.refl _ _) (EpStep.refl _) hdT hk4 hq4 .running
      (by decide) sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl) hNB)) ?_
  rintro s5 ⟨⟨hR5, hS5, -⟩, hw5⟩
  have h5 : WritesIn st s3 s5 (fun b => b = stA t ∨ b = stA d ∨ Wr σ3 s3 b) :=
    WritesIn.schedA hF (hw4.mono fun b h => h.imp id Or.inr) hz4 hw5 (fun _ h => Or.inr (Or.inl h))
      (fun _ h => Or.inr (Or.inr h))
  refine WP.spec_mono (send_tail_fpA hO hF a1 hSR hdT hon hS4 hk4 hnr3 hq4 hR5 hS5) fun r hr => ?_
  exact WritesIn.schedA hF h5 (hz4.trans ((ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _)))
    (B := fun _ => False) (hr.mono fun _ h => Or.inr h) (fun _ h => h.elim) (fun _ h => Or.inr (Or.inr h))

open Fl4SpecA64 in
/-- **The narrow write set of `send_ipc` to a waiting receiver** (module docstring), under `send_ipc_recvA`'s
hypotheses. -/
theorem send_ipc_recv_fpA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (hC : BufCover st T Bf s σ)
    (hNative : BufNativeA T (L.mem s))
    (hoff : ∀ y, IsSlotA th y → ¬ EWrite T E R Bf y ∧ ¬ EWrite T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ T) (hth : th t = some .tcb) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 3)
    {e d : U64} (he : e ∈ E) {q : List ObjRef} (hk : σ.kheap (specPtr e) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hdh : th d = some .tcb) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hu : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hrep : RepOKA σ (specPtr d)) (hon : L.mem s (affA d) = L.cpu s)
    (badge : U64) (g gr : Bool) (blk call cd : Bool)
    (hcase : (xt.tcbFault = none ∧ (g = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ f, xt.tcbFault = some f ∧ FaultOKA (L := L) s t (ipcBufOfA true xd) xt f)
    (hbr : (call = false ∧ xt.tcbFault = none ∧ cd = false) ∨
      ((call = true ∨ xt.tcbFault ≠ none) ∧
        ((g = false ∧ gr = false) ∨ ∀ e' r dd, xd.tcbState ≠ .blockedOnReceive e' (some r) dd) ∧
        SndRunA σ (specPtr t) xt)) :
    endpoint.send_ipc st ar s a blk call badge g gr cd t e
      ⦃ r => WritesIn st s r.1 (SendFpA st T R Bf Wr σ s t e d (call = true ∨ xt.tcbFault ≠ none)) ⦄ := by
  refine send_ipc_recvContA hO hP hPl s a σ hR hSR hSt hV hC hNative hoff ht hth hkt hnb
    he hk hdh hkd hu hrep badge g gr blk call cd hcase ?_
  intro s1 s2 σ2 x2 rep dd σ1 hdT htd hde hS1 hR2 hS2 hWf hE hW2 hE2 hfr2 hkt2 hkd1 hkd2 hstd hst2' hrr hq2 hT hfp
  have htd' : specPtr t ≠ specPtr d := fun h => htd (specPtr_inj h)
  have hK2 := SchedKeepA.step hE
  generalize hW : (call = true ∨ xt.tcbFault ≠ none) = W
  have h2 : WritesIn st s s2 (SendFpA st T R Bf Wr σ s t e d W) := hfp.mono fun _ h => Or.inl h
  have hz2 : SSzA σ σ2 := ssz_of_epStep hE
  unfold sendRecvAfterTransferA sendRecvAfterUnlinkA
  step with obj.Tcb.reply_obj.spec as ⟨i, hi⟩
  have hi0 : rep = none → i = 0#u64 := fun h => by
    rw [hi]; exact optRef_none (((hR2.at_tcb hdT hkd2).recv _ _ _ hst2').1.trans h)
  refine WP.spec_bind (WP.spec_and
    (send_recv_replyA hO.to0 hF.to0 hP hS1 hR2 hS2 hW2 hE2 hdT hfr2 htd' hkt2 hkd1 hkd2 hstd hst2' hrr hq2 i hi)
    (send_recv_reply_fpA hO.to0 hF.to0 hP hS1 hR2 hW2 hE2 hdT hfr2 htd' hkd1 hkd2 hstd hst2' hrr hq2 i hi)) ?_
  rintro s3 ⟨⟨⟨σ3, x3, hR3, hS3, hU, hkt3, hkd3, hnr3, hni3, hcls3, hq3, hK3, hz3⟩, -⟩, hw3⟩
  have hzσ3 : SSzA σ σ3 := (ssz_of_epStep hE).trans hz3
  have h3 : WritesIn st s s3 (SendFpA st T R Bf Wr σ s t e d W) :=
    WritesIn.schedA hF h2 hz2 (B := fun b => (∃ r ∈ R, b = rTcbA r) ∨ b = stA d)
      (hw3.mono fun _ h => or_assoc.mpr h)
      (fun _ h => h.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr (Or.inr (Or.inl h))))
      (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hxt3 := hR3.at_tcb ht hkt3
  rcases hbr with ⟨rfl, hft, rfl⟩ | ⟨hcf, hnp, hsr⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step with obj.Tcb.fault_type.spec as ⟨i1, hi1⟩
    have hf0 : i1 = fl4_abi.consts.fault.NullFault := by
      rw [hi1, hxt3.fault0.2 hft]; unfold fl4_abi.consts.fault.NullFault; rfl
    simp only [hf0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    apply ok_bind_specA
    have hNB := NoBlockE.updT (σ := σ3) hkd3 { x3 with tcbState := .running } (Or.inr (Or.inl ⟨rfl, hni3, hcls3⟩))
    refine WP.spec_bind (WP.spec_and
      (set_thread_state_relF hO hF hP s3 σ3 hR3 hS3 hdT hkd3 hq3 .running (by decide)
        sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl) hNB)
      (set_thread_state_fpA hO.to0 hF.to0 hP hS3 s3 σ3 hR3 (WritesIn.refl _ _) (EpStep.refl _) hdT hkd3 hq3 .running
        (by decide) sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl) hNB)) ?_
    rintro s5 ⟨⟨hR5, hS5, -⟩, hw5⟩
    have h5 : WritesIn st s s5 (SendFpA st T R Bf Wr σ s t e d W) :=
      WritesIn.schedA hF h3 hzσ3 hw5 (fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h))))
        (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h))))
    refine WP.spec_mono (send_tail_fpA hO hF a hSR hdT hon hS3 hkd3 hnr3 hq3 hR5 hS5) fun r hr => ?_
    exact WritesIn.schedA hF h5 (hzσ3.trans ((ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _)))
      (B := fun _ => False) (hr.mono fun _ h => Or.inr h) (fun _ h => h.elim)
      (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h))))
  · have hsr3 := hsr.keep (hK2.trans hK3)
    have hnp' : (g = false ∧ gr = false) ∨ rep = none := hnp.imp id fun h => by
      cases rep with
      | none => rfl
      | some r => exact absurd hstd (h _ r dd)
    have hw : W := hW ▸ hcf
    have htail : (do
        let (s4, a1) ← (do
          let s5 ← sched.set_thread_state st s3 t sched.TS_INACTIVE
          ok (s5, a))
        let s5 ← sched.set_thread_state st s4 d sched.TS_RUNNING
        let s6 ← endpoint.unblock_sporadic st s5 d
        let s7 ← sched.possible_switch_to st s6 d
        ok (s7, a1)) ⦃ r => WritesIn st s r.1 (SendFpA st T R Bf Wr σ s t e d W) ⦄ := by
      refine WP.spec_mono (send_block_tail_fpA hO hF hP a hSR ht hdT htd hon hR3 hS3 hkt3 hsr3 hkd3 hnr3 hni3
        hcls3 hq3) fun r hr => ?_
      refine WritesIn.schedA hF h3 hzσ3 (B := fun b => b = stA t ∨ b = stA d)
        (hr.mono fun _ h => or_assoc.mpr h)
        (fun _ h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨hw, h⟩))) fun h => Or.inr (Or.inr (Or.inr (Or.inl h))))
        (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h))))
    cases call with
    | true =>
      simp only [↓reduceIte]
      rcases hnp' with ⟨rfl, rfl⟩ | hrn
      · simp only [Bool.false_eq_true, ↓reduceIte, ite_self]
        exact htail
      · simp only [hi0 hrn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact htail
    | false =>
      have hfn : xt.tcbFault ≠ none := hcf.resolve_left (by simp)
      simp only [Bool.false_eq_true, ↓reduceIte]
      step with obj.Tcb.fault_type.spec as ⟨i1, hi1⟩
      have hb1 : (i1 != fl4_abi.consts.fault.NullFault) = true := by
        rw [bne_iff_ne, hi1]
        intro h
        apply hfn
        apply hxt3.fault0.1
        rw [h]; unfold fl4_abi.consts.fault.NullFault; rfl
      simp only [hb1, ↓reduceIte]
      rcases hnp' with ⟨rfl, rfl⟩ | hrn
      · simp only [Bool.false_eq_true, ↓reduceIte, ite_self]
        exact htail
      · simp only [hi0 hrn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact htail

end

end

end Fl4ProofsA64.P3.Endp

