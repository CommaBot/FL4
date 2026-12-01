/-
P3 (aarch64, A64-P3-IPC gen 3): **`cancel_badged_sends` refines `Fl4SpecA64.cancelBadgedSends`** (`Z = Unit`; the
CNode CancelBadgedSends invocation's IPC step, CNode label 26) over `EpStateRel` and the endpoint scheduler interface
`SchedOpsEA` (`P3/SchedOpsA`). FL4's AArch64 `cancel_badged_sends`, its loop, `restart_thread_if_no_fault`,
`set_thread_state` and `ep_dequeue` are the x86 text (extraction diffed). Ported from x86:

* `P3/EpSched` (`write_state_rel`, `set_thread_state_rel`, `TcbRelE.with_state`, `KView.stsAct'`, `tsCode_four`);
* `P3/EpDeq` (`ep_dequeue_rel`: `ep_dequeue` of a queued thread refines `tcb_ep_dequeue`, single outcome, no TCB
  field changed; `dequeued_not_queued`, `epDeq_not_mem`);
* `P3/IpcCancelBadged`'s loop on `EpStateRel ∧ SR` instead of x86's `IRel`: `restart_rel`
  (`restart_thread_if_no_fault`: the fault word read against `tcbFault`, the state word, then
  `SchedOpsEA.restartTail`; or `Inactive` for a faulted thread), `badged_loop` (by the queue still to visit, the
  spec's outcomes from it included in the whole's, `mapMx`; FL4's fuel `WALK_FUEL` exceeds any queue of distinct TCB
  addresses), **`cancel_badged_rel`** (then `SchedOpsEA.reschedule`).

The scheduler facts x86 carried in its loop invariant (`ScBack`, `ActReady`, `MemOKE` of the queued threads) are
`SR`'s business here (they are what `SchedOpsEA.restartTail` / `.reschedule` need). Result: every FL4 outcome is
related (`EpStateRel ∧ SR`) to one of the spec's (as x86's `cancel_badged_irel`). Hypotheses: `EPlaced`, `e ∈ E`, the
interface; no named premise.

(gen 4, ruling item 1) **The spec does not fail**: `restart_*` / `restart_rel` also give `¬ failed` of
`restart_thread_if_no_fault` (from `SchedOpsEA.restartTail`'s, or the faulted branch's single outcome); `BInv` carries
"the whole loop fails only if the rest from here does" (`mapMx_cons_fail`: each step has one outcome, `P3/SpecDetA`'s
`det_removeAndRestartBadged`, and does not fail; `rrb_deq_eq` / `rrb_keep_eq`), so `badged_loop` and
**`cancel_badged_rel`** state `¬ (cancelBadgedSends …).2` (the reschedule's by `Det.detAt_bind_fail`).

(gen 5, ruling Q1) `SchedOpsEA.stable` takes `NoBlockE`: `set_thread_state_rel` takes the step's `NoBlockE` (`hNB`),
`ep_dequeue_rel` gives it by `NoBlockE.updO` (no TCB changes), and `restart_spine` / `restart_rel` take the restarted
thread's state blocked on an endpoint (`hblk : inClass ∧ ¬ runnable`, from the queue): `Restart` without a fault is
`NoBlockE`'s branch 2 (`inClassR` with no fault), `Inactive` with one its branch 3. For `cancel_ipc`
(`P3/EpCancelIpcA`): `set_thread_state_from` (one `stable` step for endpoint writes since an earlier state;
`set_thread_state_rel` is its instance) and `ep_dequeue_raw` (`ep_dequeue_rel` without `SR`: its writes and spec step).

(gen 6, ruling (a)) `restart_spine` / **`restart_relO`** take `RestartOK` (not runnable, not idle, and without a
fault `inClassR` or `RelIfBound`) instead of `hblk`; `restart_rel` (statement unchanged) is `restart_relO` with
`RestartOK.of_blk`. `KeepO` also keeps the replies not pointing to the restarted thread (`KeepO.trans`, `.of_kview`,
`.updE`); `RelIfBound.keep`.

(gen 7, ruling item 3) `restart_from_state` / `restart_cut` / `restart_relO` / `restart_rel` take the restarted
thread on the current core (`hon`, `SchedOpsEA.restartTail`'s precondition; carried across the state word by
`SchedOpsEA.coreKeep`), `BInv` carries it for the threads still to visit, and `cancel_badged_rel` takes it for
every thread queued on the endpoint.

Kernel cost: the restart (`restart_spine` / `restart_cut` / `restart_cutI` / `restart_from_state`) and the loop's
dequeue step (`badged_deq`, `rrb_deq_mem`, `epDeq_send_rm`) are separate declarations: checked inside one proof
(as x86's), the kernel check ran away in memory (> 20 GiB).
-/
import Fl4ProofsA64.P3.SchedOpsA
import Fl4ProofsA64.P3.EpRegsA
import Fl4ProofsA64.P3.SpecDetA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

noncomputable section

section
open Fl4SpecA64 Fl4Spec
variable {Z : Type}

theorem stsAct_ms (σ : State Z) (t : ObjRef) : (stsAct σ t).machineState = σ.machineState := by
  unfold stsAct; split_ifs <;> rfl

theorem KView.stsAct' (σ : State Z) (t : ObjRef) : KView σ (stsAct σ t) := by
  refine ⟨fun p x h => ?_, fun p x h => ⟨x, ?_, rfl⟩, fun p x h => ⟨x, ?_, rfl, rfl, rfl, rfl, rfl⟩, by rw [stsAct_ms]⟩ <;>
    rw [stsAct_kheap] <;> exact h

theorem tsCode_four {ts : ThreadState} (h : tsCode ts = 4) : ∃ e d, ts = .blockedOnSend e d := by
  rcases ts with _ | _ | _ | _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> simp [tsCode] at h ⊢

theorem ep_state_vals : obj.EP_IDLE = 0#u64 ∧ obj.EP_SEND = 1#u64 ∧ obj.EP_RECV = 2#u64 := by
  unfold obj.EP_IDLE obj.EP_SEND obj.EP_RECV; exact ⟨rfl, rfl, rfl⟩

end

/-! ## The state word -/

section
variable {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}

/-- A related TCB with a new state whose payload the relation ignores, from memory that agrees on all of its fields
but the state word. -/
theorem TcbRelE.with_state {m m' : U64 → U64} {t : U64} {x : Fl4SpecA64.Tcb} (ht : TcbAddr t)
    (h : TcbRelE R m t x) (ts : Fl4SpecA64.ThreadState) (hts : tsCode ts < 3)
    (hst : (m' (stA t)).val = tsCode ts) (hA : Agree m m' (fun b => TF t b ∧ b.val ≠ (stA t).val)) :
    TcbRelE R m' t { x with tcbState := ts } := by
  have g : ∀ {b}, Aligned b ∧ TF t b → b.val ≠ (stA t).val → m' b = m b := fun hb hne => hA _ hb.1 ⟨hb.2, hne⟩
  have v := val_st ht
  refine ⟨hst, fun e he => ?_, fun e d he => ?_, fun e r d he => ?_, fun r he => ?_, fun r => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases ts with _ | _ | _ | _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> simp [tsCode, Fl4SpecA64.epBlocked] at hts he
  · subst he; simp [tsCode] at hts
  · subst he; simp [tsCode] at hts
  · subst he; simp [tsCode] at hts
  · rw [g (a_reg ht r) (by rw [regA_val ht (regIdxA_lt r), v]; have := regIdxA_lt r; omega)]; exact h.regs r
  · rw [g (a_prio ht) (by rw [val_prio ht, v]; omega)]; exact h.prio
  · rw [g (a_fault ht) (by rw [val_fault ht, v]; omega)]; exact h.fault0
  · rw [g (a_fault ht) (by rw [val_fault ht, v]; omega)]; exact h.faultT
  · rw [g (a_bound ht) (by rw [val_bound ht, v]; omega)]; exact h.bound
  · exact h.faultR.congr (g (a_fault ht) (by rw [val_fault ht, v]; omega)) (g (a_fw0 ht) (by rw [val_fw0 ht, v]; omega))
      (g (a_fw1 ht) (by rw [val_fw1 ht, v]; omega)) (g (a_lf ht) (by rw [val_lf ht, v]; omega))
      (g (a_lf0 ht) (by rw [val_lf0 ht, v]; omega)) (g (a_lf1 ht) (by rw [val_lf1 ht, v]; omega))
      (g (a_fw2 ht) (by rw [val_fw2 ht, v]; omega))

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {SR : S → Fl4SpecA64.State Unit → Prop}

/-- Writing the state word of a TCB in no endpoint queue: related to the spec's TCB with the new (unblocked)
state. -/
theorem write_state_rel (hP : EPlaced T E R Bf) (s : S) (σ : Fl4SpecA64.State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) {t : U64} (ht : t ∈ T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (ts : Fl4SpecA64.ThreadState) (hts : tsCode ts < 3) (code : U64) (hcode : code.val = tsCode ts) :
    EpStateRel T E R Bf (L.mem (L.wr s (stA t) code)) (updK σ (specPtr t) (.tcb { x with tcbState := ts })) ∧
      WritesIn st s (L.wr s (stA t) code) (EWrite T E R Bf) ∧
      EpStep σ (updK σ (specPtr t) (.tcb { x with tcbState := ts })) := by
  have hta := hP.tcb t ht
  have hx := hR.at_tcb ht hk
  have ha := a_st hta
  have hag := agree_wr (L := L) (s := s) (v := code) ha.1
  refine ⟨hR.upd_tcb hP ht _ (hag.mono fun b hb => tf_ne_of hb.2 ha.2) (Or.inl hq)
    (hx.with_state hta ts hts (by rw [rd_wr_eq ha.1]; exact hcode) (hag.mono fun b hb => hb.2)), ?_,
    EpStep.tcb hk ts x.tcbArch⟩
  refine (writesIn_wr ha.1).mono fun b hb => ?_
  subst hb
  refine Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl ⟨ha.2.1, ?_⟩⟩))
  rw [val_st hta]; unfold TWOffN; omega

/-- (gen 5) Two endpoint write sets compose. -/
theorem WritesIn.ew {s1 s2 s3 : S} (h1 : WritesIn st s1 s2 (EWrite T E R Bf)) (h2 : WritesIn st s2 s3 (EWrite T E R Bf)) :
    WritesIn st s1 s3 (EWrite T E R Bf) :=
  (h1.trans h2).mono fun _ h => h.elim id id

/-- (gen 5) **`set_thread_state t ts`** after endpoint writes / spec steps from `(s0, σ0)`, with one `stable` step for
the whole (ruling Q4b: `cancel_ipc`'s fault clear, dequeue and state write before `schedule_tcb`). -/
theorem set_thread_state_from (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) {s0 : S}
    {σ0 : Fl4SpecA64.State Unit} (hSR0 : SR s0 σ0) (s : S) (σ : Fl4SpecA64.State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hW0 : WritesIn st s0 s (EWrite T E R Bf)) (hS0 : EpStep σ0 σ)
    {t : U64} (ht : t ∈ T) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (ts : Fl4SpecA64.ThreadState) (hts : tsCode ts < 3) (code : U64) (hcode : code.val = tsCode ts)
    (hNB : NoBlockE σ0 (updK σ (specPtr t) (.tcb { x with tcbState := ts }))) :
    sched.set_thread_state st s t code ⦃ s' =>
      EpStateRel T E R Bf (L.mem s') (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)) ∧
      SR s' (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)) ⦄ := by
  unfold sched.set_thread_state
  step with obj.Tcb.set_state.spec as ⟨s1, hs1⟩
  subst hs1
  obtain ⟨hR1, hW1, hS1⟩ := write_state_rel hP s σ hR ht hk hq ts hts code hcode
  refine WP.spec_mono (hO.scheduleTcb _ _ t hR1 (hO.stable _ _ _ _ hSR0 (WritesIn.ew hW0 hW1) (hS0.trans hS1) hNB) ht) ?_
  rintro s2 ⟨hf, hS⟩
  exact ⟨hR1.frame hP hf (KView.stsAct' _ _), hS⟩

/-- **`set_thread_state t ts`** for a thread in no endpoint queue and a state that is `Inactive`, `Running` or
`Restart`. -/
theorem set_thread_state_rel (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (ts : Fl4SpecA64.ThreadState) (hts : tsCode ts < 3) (code : U64) (hcode : code.val = tsCode ts)
    (hNB : NoBlockE σ (updK σ (specPtr t) (.tcb { x with tcbState := ts }))) :
    sched.set_thread_state st s t code ⦃ s' =>
      EpStateRel T E R Bf (L.mem s') (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)) ∧
      SR s' (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)) ⦄ :=
  set_thread_state_from hO hP hSR s σ hR (WritesIn.refl _ _) (EpStep.refl _) ht hk hq ts hts code hcode hNB

/-! ## The dequeue -/

/-- The TCB fields of all TCBs. -/
def AllTF (T : Set U64) (b : U64) : Prop := ∃ y ∈ T, TF y b

/-- (gen 5) `ep_dequeue` of a queued thread against `tcb_ep_dequeue`, its writes and spec step (no `SR`). -/
theorem ep_dequeue_raw (hP : EPlaced T E R Bf) (s : S) (σ : Fl4SpecA64.State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) {e : U64} (he : e ∈ E) {x : Fl4SpecA64.Endpoint}
    (hk : σ.kheap (specPtr e) = some (.endpoint x)) {d : U64} (hd : specPtr d ∈ x.epQueue) :
    endpoint.ep_dequeue st s e d ⦃ s' =>
      Fl4SpecA64.tcbEpDequeue (Z := Unit) (specPtr d) (specPtr e) σ =
        ({((), updK σ (specPtr e) (.endpoint (epDeq x (specPtr d))))}, False) ∧
      EpStateRel T E R Bf (L.mem s') (updK σ (specPtr e) (.endpoint (epDeq x (specPtr d)))) ∧
      WritesIn st s s' (EWrite T E R Bf) ∧ EpStep σ (updK σ (specPtr e) (.endpoint (epDeq x (specPtr d)))) ∧
      Agree (L.mem s) (L.mem s') (AllTF T) ⦄ := by
  have hx := hR.at_ep he hk
  obtain ⟨xs, hQ, hxs, hB⟩ := hx.queue
  have hdx : d ∈ xs := by
    rw [hxs, List.mem_map] at hd
    obtain ⟨y, hy, ey⟩ := hd
    rw [← specPtr_inj ey]; exact hy
  refine WP.spec_mono (ep_dequeue_full hP s he d xs hQ hdx) ?_
  rintro s' ⟨hQ', hst', hA, hW, -, -⟩
  have hfield : Agree (L.mem s) (L.mem s') (AllTF T) := by
    intro b hb ⟨y, hy, hf⟩
    refine hA b hb ⟨fun hw => ?_, fun ⟨w, hw, hl⟩ => ?_⟩
    · have := hf.range; have := hP.et e he y hy; unfold EW at hw; omega
    · have hwT := hQ.mem w hw
      by_cases ew : w = y
      · subst ew; exact hl.not_tf hf
      · exact notTF_tcb hP hy hwT ew (Or.inr hl) hf
  refine ⟨tcbEpDequeue_eq hk hd, ?_, hW, EpStep.ep hk, hfield⟩
  refine hR.upd_ep hP he _ (hA.mono fun b ⟨h1, h2, h3⟩ => ⟨h2, fun ⟨w, hw, hl⟩ => h3 ⟨w, hQ.mem w hw, (hB w hw).1, hl⟩⟩) ?_
  have hrm : Fl4SpecA64.removeAll (specPtr d) x.epQueue = (xs.erase d).map specPtr := by
    rw [hxs]; exact removeAll_map hQ.nodup d
  have hmem : ∀ y ∈ xs.erase d, L.mem s' (stA y) = L.mem s (stA y) ∧ L.mem s' (tBlockA y) = L.mem s (tBlockA y) := by
    intro y hy
    have hy' := (List.erase_subset hy)
    have hya := hP.tcb y (hQ.mem y hy')
    have nst : ¬ EW e (stA y) ∧ ¬ ∃ w ∈ xs, TL w (stA y) := by
      refine ⟨fun hw => ?_, fun ⟨w, hw, hl⟩ => ?_⟩
      · have := hP.et e he y (hQ.mem y hy'); unfold EW at hw; rw [val_st hya] at hw; omega
      · by_cases ew : w = y
        · subst ew; exact hl.not_tf (a_st hya).2
        · have := tcb_disj hP (hQ.mem w hw) (hQ.mem y hy') (Ne.symm ew); unfold TL at hl; rw [val_st hya] at hl; omega
    have nbl : ¬ EW e (tBlockA y) ∧ ¬ ∃ w ∈ xs, TL w (tBlockA y) := by
      refine ⟨fun hw => ?_, fun ⟨w, hw, hl⟩ => ?_⟩
      · have := hP.et e he y (hQ.mem y hy'); unfold EW at hw; rw [val_blk hya] at hw; omega
      · by_cases ew : w = y
        · subst ew; exact hl.not_tf (a_blk hya).2
        · have := tcb_disj hP (hQ.mem w hw) (hQ.mem y hy') (Ne.symm ew); unfold TL at hl; rw [val_blk hya] at hl; omega
    exact ⟨hA _ (a_st hya).1 nst, hA _ (a_blk hya).1 nbl⟩
  unfold epDeq
  rw [hrm]
  by_cases hemp : xs.erase d = []
  · rw [hemp]
    refine ⟨by rw [hst', if_pos hemp], ?_⟩
    rw [← hemp]; exact hQ'
  · have hne : (xs.erase d).map specPtr ≠ [] := by simpa using hemp
    obtain ⟨h, tl, hht⟩ := List.exists_cons_of_ne_nil hne
    rw [hht]
    simp only
    rw [← hht]
    cases x with
    | idleEP => simp [Fl4SpecA64.Endpoint.epQueue] at hd
    | sendEP q =>
      obtain ⟨hx1, xs', -, hq', hQ'', h3⟩ := hx
      have e' : xs' = xs := hQ''.unique hP.tcb hQ
      subst e'
      refine ⟨by rw [hst', if_neg hemp]; exact hx1, xs'.erase d, hemp, rfl, hQ', fun y hy => ?_⟩
      obtain ⟨c1, c2⟩ := h3 y (List.erase_subset hy)
      exact ⟨by rw [(hmem y hy).1]; exact c1, by rw [(hmem y hy).2]; exact c2⟩
    | recvEP q =>
      obtain ⟨hx1, xs', -, hq', hQ'', h3⟩ := hx
      have e' : xs' = xs := hQ''.unique hP.tcb hQ
      subst e'
      refine ⟨by rw [hst', if_neg hemp]; exact hx1, xs'.erase d, hemp, rfl, hQ', fun y hy => ?_⟩
      obtain ⟨c1, c2⟩ := h3 y (List.erase_subset hy)
      exact ⟨by rw [(hmem y hy).1]; exact c1, by rw [(hmem y hy).2]; exact c2⟩

/-- **`ep_dequeue` of a queued thread refines `tcb_ep_dequeue`** (x86 `P3/EpDeq`). -/
theorem ep_dequeue_rel (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S) (σ : Fl4SpecA64.State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {e : U64} (he : e ∈ E) {x : Fl4SpecA64.Endpoint}
    (hk : σ.kheap (specPtr e) = some (.endpoint x)) {d : U64} (hd : specPtr d ∈ x.epQueue) :
    endpoint.ep_dequeue st s e d ⦃ s' =>
      Fl4SpecA64.tcbEpDequeue (Z := Unit) (specPtr d) (specPtr e) σ =
        ({((), updK σ (specPtr e) (.endpoint (epDeq x (specPtr d))))}, False) ∧
      EpStateRel T E R Bf (L.mem s') (updK σ (specPtr e) (.endpoint (epDeq x (specPtr d)))) ∧
      SR s' (updK σ (specPtr e) (.endpoint (epDeq x (specPtr d)))) ∧
      Agree (L.mem s) (L.mem s') (AllTF T) ⦄ :=
  WP.spec_mono (ep_dequeue_raw hP s σ hR he hk hd) fun _ ⟨h1, h2, hW, hS, h5⟩ =>
    ⟨h1, h2, hO.stable _ _ _ _ hSR hW hS (NoBlockE.updO _ _ fun _ h => by cases h), h5⟩

/-- After its dequeue, a thread blocked on `e` is in no endpoint queue. -/
theorem dequeued_not_queued {m : U64 → U64} {σ : Fl4SpecA64.State Unit} (hR : EpStateRel T E R Bf m σ)
    {e d : U64} (he : e ∈ E) (hb : m (tBlockA d) = e) {x : Fl4SpecA64.Endpoint}
    (hk : σ.kheap (specPtr e) = some (.endpoint x)) (hnd : specPtr d ∉ x.epQueue) :
    ∀ e' ∈ E, ∀ z, σ.kheap (specPtr e') = some (.endpoint z) → specPtr d ∉ z.epQueue := by
  intro e' he' z hz hm
  obtain ⟨-, hb'⟩ := (hR.at_ep he' hz).blocked hm
  have : e' = e := hb'.symm.trans hb
  subst this
  rw [hk] at hz; cases hz
  exact hnd hm

/-! ## The restart

Split in declarations at the `stsAct` state `set_thread_state` leaves (as `wake_spine` in `P3/NtfnWakeA`): checked as
one term, such proofs ran away in the kernel. -/

/-- The spec's restart, unfolded to its tail after the state. -/
theorem restartThreadIfNoFault_eq {σ : Fl4SpecA64.State Unit} {t : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap t = some (.tcb x)) (hf : x.tcbFault = none) :
    Fl4SpecA64.restartThreadIfNoFault (Z := Unit) t σ =
      specRestartTail t (stsAct (updK σ t (.tcb { x with tcbState := .restart })) t) := by
  unfold Fl4SpecA64.restartThreadIfNoFault
  rw [nd_bind_one (threadGet_eq _ hk)]
  show (if x.tcbFault = none then (_ : Fl4SpecA64.SMonad Unit Unit) else _) σ = _
  rw [if_pos hf, nd_bind_one (setThreadState_eq .restart hk)]
  rfl

/-- The spec's restart of a faulted thread. -/
theorem restartThreadIfNoFault_fault {σ : Fl4SpecA64.State Unit} {t : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap t = some (.tcb x)) (hf : x.tcbFault ≠ none) :
    Fl4SpecA64.restartThreadIfNoFault (Z := Unit) t σ =
      ({((), stsAct (updK σ t (.tcb { x with tcbState := .inactive })) t)}, False) := by
  unfold Fl4SpecA64.restartThreadIfNoFault
  rw [nd_bind_one (threadGet_eq _ hk)]
  simp only [hf, ↓reduceIte]
  exact setThreadState_eq .inactive hk

/-- (gen 4) The other TCBs keep their thread states (for `cancel_all_ipc`'s loop); (gen 6) and the replies not
pointing to `t` keep their TCB (for `RepOKA` of the threads still queued). -/
def KeepO (σ σ' : Fl4SpecA64.State Unit) (t : Fl4SpecA64.ObjRef) : Prop :=
  (∀ p x, p ≠ t → σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧ y.tcbState = x.tcbState) ∧
  (∀ p x, σ.kheap p = some (.reply x) → x.replyTcb ≠ some t →
    ∃ y, σ'.kheap p = some (.reply y) ∧ y.replyTcb = x.replyTcb)

theorem KeepO.trans {σ1 σ2 σ3 : Fl4SpecA64.State Unit} {t : Fl4SpecA64.ObjRef} (h1 : KeepO σ1 σ2 t)
    (h2 : KeepO σ2 σ3 t) : KeepO σ1 σ3 t := by
  refine ⟨fun p x hp hx => ?_, fun p x hx hn => ?_⟩
  · obtain ⟨y, hy, e1⟩ := h1.1 p x hp hx
    obtain ⟨z, hz, e2⟩ := h2.1 p y hp hy
    exact ⟨z, hz, e2.trans e1⟩
  · obtain ⟨y, hy, e1⟩ := h1.2 p x hx hn
    obtain ⟨z, hz, e2⟩ := h2.2 p y hy (by rw [e1]; exact hn)
    exact ⟨z, hz, e2.trans e1⟩

theorem KeepO.of_kview {σ σ' : Fl4SpecA64.State Unit} (h : KView σ σ') (t : Fl4SpecA64.ObjRef) : KeepO σ σ' t :=
  ⟨fun p x _ hx => by obtain ⟨y, hy, e, -⟩ := h.2.2.1 p x hx; exact ⟨y, hy, e⟩,
    fun p x hx _ => h.2.1 p x hx⟩

/-- (gen 6) Writing an endpoint keeps the TCBs and replies. -/
theorem KeepO.updE {σ : Fl4SpecA64.State Unit} {q : Fl4SpecA64.ObjRef} {z : Fl4SpecA64.Endpoint}
    (hq : σ.kheap q = some (.endpoint z)) (z' : Fl4SpecA64.Endpoint) (t : Fl4SpecA64.ObjRef) :
    KeepO σ (updK σ q (.endpoint z')) t := by
  refine ⟨fun p x _ hx => ⟨x, ?_, rfl⟩, fun p x hx _ => ⟨x, ?_, rfl⟩⟩
  · have hpq : p ≠ q := fun e => by rw [e, hq] at hx; cases hx
    rw [updK_kheap, Function.update_of_ne hpq, hx]
  · have hpq : p ≠ q := fun e => by rw [e, hq] at hx; cases hx
    rw [updK_kheap, Function.update_of_ne hpq, hx]

/-- (gen 6) `RelIfBound` only reads the TCB's SC pointer, the SC objects, the release queue and the time. -/
theorem RelIfBound.keep {σ σ' : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} (h : RelIfBound σ p)
    (hrq : σ'.releaseQueue = σ.releaseQueue) (hct : σ'.curTime = σ.curTime)
    (hp : ∀ x', σ'.kheap p = some (.tcb x') → ∃ x, σ.kheap p = some (.tcb x) ∧
      x.tcbSchedContext = x'.tcbSchedContext)
    (hsc : ∀ q y n, σ'.kheap q = some (.schedContext y n) → σ.kheap q = some (.schedContext y n)) :
    RelIfBound σ' p := by
  intro x' scp y n hx' hs hy hact hnr
  obtain ⟨x, hx, e⟩ := hp x' hx'
  have := h x scp y n hx (e.trans hs) (hsc _ _ _ hy) hact (by rw [← hrq]; exact hnr)
  unfold released at this ⊢
  rw [hct]; exact this

/-- (gen 6, ruling (a)) **What the restart of `restart_thread_if_no_fault` needs of the thread**: not runnable, not
idle (the faulted branch: `NoBlockE`'s branch 3), and, without a fault, `inClassR` or a released SC (branch 2). An
endpoint-blocked thread has it (`RestartOK.of_blk`); so has a receiver that `reply_unlink` made `Inactive`, from
`SchedOpsEA.rd` before the unlink (`P3/EpCancelAllA`). -/
def RestartOK (σ : Fl4SpecA64.State Unit) (p : Fl4SpecA64.ObjRef) (x : Fl4SpecA64.Tcb) : Prop :=
  Fl4SpecA64.runnable x.tcbState = false ∧ x.tcbState ≠ .idleThreadState ∧
    (x.tcbFault = none → inClassR x.tcbState x.tcbFault ∨ RelIfBound σ p)

theorem RestartOK.of_blk {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb}
    (h : inClass x.tcbState ∧ Fl4SpecA64.runnable x.tcbState = false) : RestartOK σ p x :=
  ⟨h.2, h.1.ne_idle h.2, fun hf => Or.inl (inClassR_nf h.1 fun b e => by rw [hf] at e; cases e)⟩

/-- The restart tail from the state `σ1` that `set_thread_state t Restart` leaves. -/
theorem restart_from_state (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (s1 : S)
    (σ σ1 : Fl4SpecA64.State Unit) (hR1 : EpStateRel T E R Bf (L.mem s1) σ1) (hS1 : SR s1 σ1) {t : U64} (ht : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk1 : σ1.kheap (specPtr t) = some (.tcb { x with tcbState := .restart }))
    (hq1 : ∀ e ∈ E, ∀ z, σ1.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hkeep : ∀ p y, σ.kheap p = some (.endpoint y) → σ1.kheap p = some (.endpoint y))
    (hkT : KeepO σ σ1 (specPtr t)) (hon : L.mem s1 (affA t) = L.cpu s1) (hNQ : NotQueued σ1 (specPtr t)) :
    rustRestartTail st s1 t ⦃ s' => ¬ (specRestartTail (specPtr t) σ1).2 ∧
      ∃ σ', ((), σ') ∈ (specRestartTail (specPtr t) σ1).1 ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧
      (∀ p y, σ.kheap p = some (.endpoint y) → σ'.kheap p = some (.endpoint y)) ∧ KeepO σ σ' (specPtr t) ⦄ := by
  refine WP.spec_mono (hO.restartTail s1 σ1 t _ hR1 hS1 ht hk1 (Or.inr rfl) hq1 hon hNQ) ?_
  rintro s2 ⟨hnf, σ', hm, hf2, hv, hS2⟩
  exact ⟨hnf, σ', hm, hR1.frame hP hf2 hv, hS2, fun p y hy => hv.1 _ _ (hkeep p y hy), hkT.trans (KeepO.of_kview hv _)⟩

/-- The facts at the state `set_thread_state t ts` leaves, for a TCB in no endpoint queue. -/
theorem sts_facts {σ : Fl4SpecA64.State Unit} {t : U64} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (ts : Fl4SpecA64.ThreadState) :
    (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)).kheap (specPtr t) =
      some (.tcb { x with tcbState := ts }) ∧
    (∀ e ∈ E, ∀ z, (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)).kheap (specPtr e) =
      some (.endpoint z) → specPtr t ∉ z.epQueue) ∧
    (∀ p y, σ.kheap p = some (.endpoint y) →
      (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)).kheap p = some (.endpoint y)) ∧
    KeepO σ (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)) (specPtr t) := by
  have hkp : ∀ p y, σ.kheap p = some (.endpoint y) → p ≠ specPtr t := fun p y hy e => by
    rw [e, hk] at hy; cases hy
  refine ⟨by rw [stsAct_kheap, updK_kheap, Function.update_self], fun e he z hz => ?_, fun p y hy => ?_,
    fun p z hp hz => ⟨z, by rw [stsAct_kheap, updK_kheap, Function.update_of_ne hp, hz], rfl⟩,
    fun p z hz _ => ⟨z, ?_, rfl⟩⟩
  · rw [stsAct_kheap, updK_kheap] at hz
    by_cases hne : specPtr e = specPtr t
    · rw [hne, Function.update_self] at hz; cases hz
    · rw [Function.update_of_ne hne] at hz; exact hq e he z hz
  · rw [stsAct_kheap, updK_kheap, Function.update_of_ne (hkp p y hy), hy]
  · have hp : p ≠ specPtr t := fun e => by rw [e, hk] at hz; cases hz
    rw [stsAct_kheap, updK_kheap, Function.update_of_ne hp, hz]

/-- The restart up to the state word, the rest a parameter. -/
theorem restart_spine (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S) (σ : Fl4SpecA64.State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hblk : RestartOK σ (specPtr t) x)
    (hcut : x.tcbFault = none → ∀ s1, EpStateRel T E R Bf (L.mem s1)
      (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .restart })) (specPtr t)) →
      SR s1 (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .restart })) (specPtr t)) →
      rustRestartTail st s1 t ⦃ s' => ¬ (Fl4SpecA64.restartThreadIfNoFault (Z := Unit) (specPtr t) σ).2 ∧
        ∃ σ', ((), σ') ∈ (Fl4SpecA64.restartThreadIfNoFault (Z := Unit) (specPtr t) σ).1 ∧
        EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧
        (∀ p y, σ.kheap p = some (.endpoint y) → σ'.kheap p = some (.endpoint y)) ∧ KeepO σ σ' (specPtr t) ⦄)
    (hcutI : x.tcbFault ≠ none → ∀ s1, EpStateRel T E R Bf (L.mem s1)
      (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) →
      SR s1 (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) →
      ¬ (Fl4SpecA64.restartThreadIfNoFault (Z := Unit) (specPtr t) σ).2 ∧ ∃ σ', ((), σ') ∈ (Fl4SpecA64.restartThreadIfNoFault (Z := Unit) (specPtr t) σ).1 ∧
        EpStateRel T E R Bf (L.mem s1) σ' ∧ SR s1 σ' ∧
        (∀ p y, σ.kheap p = some (.endpoint y) → σ'.kheap p = some (.endpoint y)) ∧ KeepO σ σ' (specPtr t)) :
    endpoint.restart_thread_if_no_fault st s t ⦃ s' => ¬ (Fl4SpecA64.restartThreadIfNoFault (Z := Unit) (specPtr t) σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.restartThreadIfNoFault (Z := Unit) (specPtr t) σ).1 ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧
      (∀ p y, σ.kheap p = some (.endpoint y) → σ'.kheap p = some (.endpoint y)) ∧ KeepO σ σ' (specPtr t) ⦄ := by
  have hx := hR.at_tcb ht hk
  unfold endpoint.restart_thread_if_no_fault
  step with obj.Tcb.fault_type.spec as ⟨i, hi⟩
  by_cases h0 : i = fl4_abi.consts.fault.NullFault
  · rw [if_pos h0]
    have hf : x.tcbFault = none := hx.fault0.1 (by rw [← hi, h0]; unfold fl4_abi.consts.fault.NullFault; rfl)
    have hcode : sched.TS_RESTART.val = tsCode .restart := by unfold sched.TS_RESTART; rfl
    refine WP.spec_bind (set_thread_state_rel hO hP s σ hR hSR ht hk hq .restart (by decide) sched.TS_RESTART
      hcode (NoBlockE.updT hk _ (Or.inr (Or.inl ⟨rfl, hblk.2.1, hblk.2.2 hf⟩)))) ?_
    rintro s1 ⟨hR1, hS1⟩
    exact hcut hf s1 hR1 hS1
  · rw [if_neg h0]
    have hf : x.tcbFault ≠ none := fun e => h0 (by rw [hi, hx.fault0.2 e]; unfold fl4_abi.consts.fault.NullFault; rfl)
    have hcode : sched.TS_INACTIVE.val = tsCode .inactive := by unfold sched.TS_INACTIVE; rfl
    refine WP.spec_mono (set_thread_state_rel hO hP s σ hR hSR ht hk hq .inactive (by decide) sched.TS_INACTIVE
      hcode (NoBlockE.updT hk _ (Or.inr (Or.inr ⟨rfl, hblk.1, hblk.2.1⟩)))) ?_
    rintro s1 ⟨hR1, hS1⟩
    exact hcutI hf s1 hR1 hS1

/-- The no-fault branch after the state word. -/
theorem restart_cut (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) {σ : Fl4SpecA64.State Unit} {t : U64}
    (ht : t ∈ T) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    {s0 : S} (hSR0 : SR s0 σ) (hon : L.mem s0 (affA t) = L.cpu s0)
    (hnr : Fl4SpecA64.runnable x.tcbState = false) (hf : x.tcbFault = none) (s1 : S) (hR1 : EpStateRel T E R Bf (L.mem s1)
      (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .restart })) (specPtr t)))
    (hS1 : SR s1 (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .restart })) (specPtr t))) :
    rustRestartTail st s1 t ⦃ s' => ¬ (Fl4SpecA64.restartThreadIfNoFault (Z := Unit) (specPtr t) σ).2 ∧
        ∃ σ', ((), σ') ∈ (Fl4SpecA64.restartThreadIfNoFault (Z := Unit) (specPtr t) σ).1 ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧
      (∀ p y, σ.kheap p = some (.endpoint y) → σ'.kheap p = some (.endpoint y)) ∧ KeepO σ σ' (specPtr t) ⦄ := by
  obtain ⟨hk1, hq1, hkeep, hkT⟩ := sts_facts hk hq .restart
  rw [restartThreadIfNoFault_eq hk hf]
  exact restart_from_state hO hP s1 σ _ hR1 hS1 ht hk1 hq1 hkeep hkT ((hO.coreKeep _ _ _ _ hSR0 hS1).onCore ht hon)
    ((hO.notQueued s0 σ t x hSR0 hk hnr).sts _ _ _)

/-- The faulted branch after the state word. -/
theorem restart_cutI {σ : Fl4SpecA64.State Unit} {t : U64} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hf : x.tcbFault ≠ none) (s1 : S) (hR1 : EpStateRel T E R Bf (L.mem s1)
      (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)))
    (hS1 : SR s1 (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t))) :
    ¬ (Fl4SpecA64.restartThreadIfNoFault (Z := Unit) (specPtr t) σ).2 ∧ ∃ σ', ((), σ') ∈ (Fl4SpecA64.restartThreadIfNoFault (Z := Unit) (specPtr t) σ).1 ∧
      EpStateRel T E R Bf (L.mem s1) σ' ∧ SR s1 σ' ∧
      (∀ p y, σ.kheap p = some (.endpoint y) → σ'.kheap p = some (.endpoint y)) ∧ KeepO σ σ' (specPtr t) := by
  obtain ⟨-, -, hkeep, hkT⟩ := sts_facts hk hq .inactive
  rw [restartThreadIfNoFault_fault hk hf]
  exact ⟨fun h => h, _, rfl, hR1, hS1, hkeep, hkT⟩

/-- (gen 6) **`restart_thread_if_no_fault`** of a TCB in no endpoint queue with `RestartOK` refines
`restart_thread_if_no_fault`, keeping the endpoints (and `KeepO`). -/
theorem restart_relO (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S) (σ : Fl4SpecA64.State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hblk : RestartOK σ (specPtr t) x) (hon : L.mem s (affA t) = L.cpu s) :
    endpoint.restart_thread_if_no_fault st s t ⦃ s' => ¬ (Fl4SpecA64.restartThreadIfNoFault (Z := Unit) (specPtr t) σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.restartThreadIfNoFault (Z := Unit) (specPtr t) σ).1 ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧
      (∀ p y, σ.kheap p = some (.endpoint y) → σ'.kheap p = some (.endpoint y)) ∧ KeepO σ σ' (specPtr t) ⦄ :=
  restart_spine hO hP s σ hR hSR ht hk hq hblk (restart_cut hO hP ht hk hq hSR hon hblk.1) (restart_cutI hk hq)

/-- **`restart_thread_if_no_fault`** of a TCB in no endpoint queue refines `restart_thread_if_no_fault`, keeping the
endpoints. -/
theorem restart_rel (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S) (σ : Fl4SpecA64.State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hblk : inClass x.tcbState ∧ Fl4SpecA64.runnable x.tcbState = false) (hon : L.mem s (affA t) = L.cpu s) :
    endpoint.restart_thread_if_no_fault st s t ⦃ s' => ¬ (Fl4SpecA64.restartThreadIfNoFault (Z := Unit) (specPtr t) σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.restartThreadIfNoFault (Z := Unit) (specPtr t) σ).1 ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧
      (∀ p y, σ.kheap p = some (.endpoint y) → σ'.kheap p = some (.endpoint y)) ∧ KeepO σ σ' (specPtr t) ⦄ :=
  restart_relO hO hP s σ hR hSR ht hk hq (RestartOK.of_blk hblk) hon

end

/-! ## The loop -/

section Loop
open Fl4SpecA64 in
/-- One step of the spec's loop. -/
abbrev rrb (e b : U64) (t : ObjRef) : SMonad Unit Unit := removeAndRestartBadgedThread t (specPtr e) b.bv

theorem mapMx_cons_mem {σ' σ'' : Fl4SpecA64.State Unit} {g : Fl4SpecA64.ObjRef → Fl4SpecA64.SMonad Unit Unit}
    {a : Fl4SpecA64.ObjRef} {l : List Fl4SpecA64.ObjRef} (h : ((), σ'') ∈ (g a σ').1) :
    ∀ z, z ∈ (Fl4Spec.NonDet.mapMx g l σ'').1 → z ∈ (Fl4Spec.NonDet.mapMx g (a :: l) σ').1 :=
  fun z hz => ⟨((), σ''), h, hz⟩

theorem epDeq_send_queue {y : Fl4SpecA64.Endpoint} (hnr : ∀ q, y ≠ .recvEP q) (t : Fl4SpecA64.ObjRef) :
    (epDeq y t).epQueue = Fl4SpecA64.removeAll t y.epQueue ∧ ∀ q, epDeq y t ≠ .recvEP q := by
  unfold epDeq
  split
  · rename_i h; exact ⟨by rw [h]; rfl, fun q e => by cases e⟩
  · cases y with
    | idleEP => rename_i h; exact absurd rfl h
    | sendEP q => exact ⟨rfl, fun q' e => by cases e⟩
    | recvEP q => exact absurd rfl (hnr q)

theorem len_le_max (l : List U64) (hnd : l.Nodup) (h0 : ∀ x ∈ l, x ≠ 0#u64) : l.length ≤ 2 ^ 64 - 1 := by
  have hnd' : (l.map (fun x : U64 => x.val)).Nodup := hnd.map (fun a b h => UScalar.eq_of_val_eq h)
  calc l.length = (l.map (fun x : U64 => x.val)).toFinset.card := by
        rw [List.toFinset_card_of_nodup hnd', List.length_map]
    _ ≤ (Finset.Icc 1 (2 ^ 64 - 1)).card := by
        apply Finset.card_le_card
        intro v hv
        simp only [List.mem_toFinset, List.mem_map] at hv
        obtain ⟨x, hx, rfl⟩ := hv
        have h1 : x.val ≠ 0 := fun e => h0 x hx (UScalar.eq_of_val_eq (by simpa using e))
        have h2 := x.hBounds
        simp only [Finset.mem_Icc]
        constructor <;> scalar_tac
    _ = 2 ^ 64 - 1 := by simp

end Loop

section Loop2
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {SR : S → Fl4SpecA64.State Unit → Prop}

variable (st T E R Bf SR) in
/-- The loop's invariant: the queue still to visit `rest` (after the kept `kept`), FL4's cursor at its head, the
spec's outcomes from it among the whole loop's; (gen 7) the threads still to visit on the current core. -/
def BInv (e b : U64) (σ0 : Fl4SpecA64.State Unit) (q0 : List Fl4SpecA64.ObjRef) (x : S × U64 × U64) : Prop :=
  ∃ σ' y, ∃ kept rest : List U64, EpStateRel T E R Bf (L.mem x.1) σ' ∧ SR x.1 σ' ∧
    σ'.kheap (specPtr e) = some (.endpoint y) ∧
    y.epQueue = (kept ++ rest).map specPtr ∧ (∀ q, y ≠ .recvEP q) ∧ x.2.1 = rest.headD 0#u64 ∧
    rest.length ≤ x.2.2.val ∧ (∀ t ∈ rest, t ∈ T → L.mem x.1 (affA t) = L.cpu x.1) ∧
    (∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rrb e b) (rest.map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rrb e b) q0 σ0).1) ∧
    ((Fl4Spec.NonDet.mapMx (rrb e b) q0 σ0).2 → (Fl4Spec.NonDet.mapMx (rrb e b) (rest.map specPtr) σ').2)

/-- (gen 4) The whole loop fails only where its rest from a step's one outcome fails (`Det`). -/
theorem mapMx_cons_fail {σ' σ'' : Fl4SpecA64.State Unit} {e b : U64} {a : Fl4SpecA64.ObjRef}
    {l : List Fl4SpecA64.ObjRef} (h0 : ¬ (rrb e b a σ').2) (h : ((), σ'') ∈ (rrb e b a σ').1) :
    (Fl4Spec.NonDet.mapMx (rrb e b) (a :: l) σ').2 → (Fl4Spec.NonDet.mapMx (rrb e b) l σ'').2 :=
  fun hf => Det.detAt_bind_fail ((Det.det_removeAndRestartBadged a _ _).at σ') h0 h hf

/-- (gen 4) The spec's step on a matching thread, as the restart from the dequeued state. -/
theorem rrb_deq_eq {σ' σd : Fl4SpecA64.State Unit} {t e : Fl4SpecA64.ObjRef} {bd : Fl4SpecA64.Badge}
    {xt : Fl4SpecA64.Tcb} {d : Fl4SpecA64.SenderPayload} (hkt : σ'.kheap t = some (.tcb xt))
    (hst : xt.tcbState = .blockedOnSend e d) (hb : d.senderBadge = bd)
    (hdq : Fl4SpecA64.tcbEpDequeue (Z := Unit) t e σ' = ({((), σd)}, False)) :
    Fl4SpecA64.removeAndRestartBadgedThread (Z := Unit) t e bd σ' = Fl4SpecA64.restartThreadIfNoFault t σd := by
  unfold Fl4SpecA64.removeAndRestartBadgedThread
  rw [nd_bind_one (getThreadState_eq hkt), hst]
  have hb' : Fl4SpecA64.blockingIpcBadge (.blockedOnSend e d) = bd := by rw [Fl4SpecA64.blockingIpcBadge, hb]
  simp only [Fl4Spec.NonDet.when, hb', ↓reduceIte]
  exact nd_bind_one hdq _

/-- (gen 4) The spec's step on a thread whose badge does not match, as an equation. -/
theorem rrb_keep_eq {σ' : Fl4SpecA64.State Unit} {t e : Fl4SpecA64.ObjRef} {bd : Fl4SpecA64.Badge}
    {xt : Fl4SpecA64.Tcb} {d : Fl4SpecA64.SenderPayload} (hkt : σ'.kheap t = some (.tcb xt))
    (hst : xt.tcbState = .blockedOnSend e d) (hb : d.senderBadge ≠ bd) :
    Fl4SpecA64.removeAndRestartBadgedThread (Z := Unit) t e bd σ' = ({((), σ')}, False) := by
  unfold Fl4SpecA64.removeAndRestartBadgedThread
  rw [nd_bind_one (getThreadState_eq hkt), hst]
  have hb' : Fl4SpecA64.blockingIpcBadge (.blockedOnSend e d) ≠ bd := by rw [Fl4SpecA64.blockingIpcBadge]; exact hb
  simp only [Fl4Spec.NonDet.when, hb', ↓reduceIte]
  rfl

/-- The spec's step on a thread whose badge matches: dequeued, then restarted. -/
theorem rrb_deq_mem {σ' σd σ'' : Fl4SpecA64.State Unit} {t e : Fl4SpecA64.ObjRef} {bd : Fl4SpecA64.Badge}
    {xt : Fl4SpecA64.Tcb} {d : Fl4SpecA64.SenderPayload} (hkt : σ'.kheap t = some (.tcb xt))
    (hst : xt.tcbState = .blockedOnSend e d) (hb : d.senderBadge = bd)
    (hdq : Fl4SpecA64.tcbEpDequeue (Z := Unit) t e σ' = ({((), σd)}, False))
    (hres : ((), σ'') ∈ (Fl4SpecA64.restartThreadIfNoFault (Z := Unit) t σd).1) :
    ((), σ'') ∈ (Fl4SpecA64.removeAndRestartBadgedThread (Z := Unit) t e bd σ').1 := by
  unfold Fl4SpecA64.removeAndRestartBadgedThread
  rw [nd_bind_one (getThreadState_eq hkt), hst]
  have hb' : Fl4SpecA64.blockingIpcBadge (.blockedOnSend e d) = bd := by rw [Fl4SpecA64.blockingIpcBadge, hb]
  simp only [Fl4Spec.NonDet.when, hb', ↓reduceIte]
  exact ⟨((), σd), by rw [hdq]; rfl, hres⟩

/-- The spec's step on a thread whose badge does not match: nothing. -/
theorem rrb_keep_mem {σ' : Fl4SpecA64.State Unit} {t e : Fl4SpecA64.ObjRef} {bd : Fl4SpecA64.Badge}
    {xt : Fl4SpecA64.Tcb} {d : Fl4SpecA64.SenderPayload} (hkt : σ'.kheap t = some (.tcb xt))
    (hst : xt.tcbState = .blockedOnSend e d) (hb : d.senderBadge ≠ bd) :
    ((), σ') ∈ (Fl4SpecA64.removeAndRestartBadgedThread (Z := Unit) t e bd σ').1 := by
  unfold Fl4SpecA64.removeAndRestartBadgedThread
  rw [nd_bind_one (getThreadState_eq hkt), hst]
  have hb' : Fl4SpecA64.blockingIpcBadge (.blockedOnSend e d) ≠ bd := by rw [Fl4SpecA64.blockingIpcBadge]; exact hb
  simp only [Fl4Spec.NonDet.when, hb', ↓reduceIte]
  rfl

/-- The endpoint after dequeuing `t0` from the send queue `kept ++ t0 :: rest'`. -/
theorem epDeq_send_rm {y : Fl4SpecA64.Endpoint} (hnr : ∀ q, y ≠ .recvEP q) {kept rest' : List U64} {t0 : U64}
    (hq : y.epQueue = (kept ++ t0 :: rest').map specPtr) (hnd : (kept ++ t0 :: rest').Nodup) :
    (epDeq y (specPtr t0)).epQueue = (kept ++ rest').map specPtr ∧ specPtr t0 ∉ (epDeq y (specPtr t0)).epQueue ∧
      ∀ q, epDeq y (specPtr t0) ≠ .recvEP q := by
  obtain ⟨hdqq, hdnr⟩ := epDeq_send_queue hnr (specPtr t0)
  have hrm : Fl4SpecA64.removeAll (specPtr t0) y.epQueue = (kept ++ rest').map specPtr := by
    rw [hq, removeAll_map hnd]
    congr 1
    have hnk : t0 ∉ kept := fun h => by
      have := List.nodup_append.1 hnd
      exact this.2.2 _ h _ (by simp) rfl
    rw [List.erase_append_right _ hnk, List.erase_cons_head]
  refine ⟨by rw [hdqq, hrm], ?_, hdnr⟩
  rw [hdqq, hrm, List.mem_map]
  rintro ⟨z, hz, ez⟩
  have : z = t0 := specPtr_inj ez
  subst this
  have := List.nodup_append.1 hnd
  rcases List.mem_append.1 hz with h | h
  · exact this.2.2 _ h _ (by simp) rfl
  · exact (List.nodup_cons.1 this.2.1).1 h

/-- **One dequeue-and-restart step of the loop**, re-establishing the invariant (a separate declaration from the
loop, see `restart_spine`). -/
theorem badged_deq (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) {e b : U64} (he : e ∈ E)
    (σ0 : Fl4SpecA64.State Unit) (q0 : List Fl4SpecA64.ObjRef) {s : S} {σ' : Fl4SpecA64.State Unit}
    {y : Fl4SpecA64.Endpoint} {kept rest' : List U64} {t0 nx fuel1 : U64}
    (hR : EpStateRel T E R Bf (L.mem s) σ') (hSR : SR s σ') (hky : σ'.kheap (specPtr e) = some (.endpoint y))
    (hq : y.epQueue = (kept ++ t0 :: rest').map specPtr) (hnr : ∀ q, y ≠ .recvEP q)
    (hQ : QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) (kept ++ t0 :: rest')) (ht0T : t0 ∈ T) {xt : Fl4SpecA64.Tcb}
    (hkt : σ'.kheap (specPtr t0) = some (.tcb xt)) {d : Fl4SpecA64.SenderPayload}
    (hst : xt.tcbState = .blockedOnSend (specPtr e) d) (hbe : L.mem s (tBlockA t0) = e) (hb : d.senderBadge = b.bv)
    (hnx : nx = rest'.headD 0#u64) (hlen : rest'.length ≤ fuel1.val)
    (hon : ∀ t ∈ t0 :: rest', t ∈ T → L.mem s (affA t) = L.cpu s)
    (hinc : ∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rrb e b) ((t0 :: rest').map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rrb e b) q0 σ0).1)
    (hfail : (Fl4Spec.NonDet.mapMx (rrb e b) q0 σ0).2 →
      (Fl4Spec.NonDet.mapMx (rrb e b) ((t0 :: rest').map specPtr) σ').2) :
    (do
      let s1 ← endpoint.ep_dequeue st s e t0
      let s2 ← endpoint.restart_thread_if_no_fault st s1 t0
      ok (ControlFlow.cont (s2, nx, fuel1) : ControlFlow (S × U64 × U64) S)) ⦃ r =>
      ∃ x' : S × U64 × U64, r = (ControlFlow.cont x' : ControlFlow (S × U64 × U64) S) ∧ BInv st T E R Bf SR e b σ0 q0 x' ∧ x'.2.2 = fuel1 ⦄ := by
  have hd : specPtr t0 ∈ y.epQueue := by rw [hq]; simp
  refine WP.spec_bind (ep_dequeue_rel hO hP s σ' hR hSR he hky hd) ?_
  rintro s1 ⟨hdq, hR1, hS1, hA1⟩
  have hte : specPtr t0 ≠ specPtr e := by intro h; rw [h, hky] at hkt; cases hkt
  have hktd : (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))).kheap (specPtr t0) = some (.tcb xt) := by
    rw [updK_kheap, Function.update_of_ne hte, hkt]
  have hkyd : (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))).kheap (specPtr e) =
      some (.endpoint (epDeq y (specPtr t0))) := by rw [updK_kheap, Function.update_self]
  have hta := hP.tcb t0 ht0T
  have hb1 : L.mem s1 (tBlockA t0) = e := (hA1 _ (a_blk hta).1 ⟨t0, ht0T, (a_blk hta).2⟩).trans hbe
  obtain ⟨hrq, hnq, hdnr⟩ := epDeq_send_rm hnr hq hQ.nodup
  have hq1 := dequeued_not_queued hR1 he hb1 hkyd hnq
  refine WP.spec_bind (restart_rel hO hP s1 _ hR1 hS1 ht0T hktd hq1
    ⟨Or.inr (Or.inr (Or.inl ⟨_, _, hst⟩)), by rw [hst]; rfl⟩
    ((hO.coreKeep _ _ _ _ hSR hS1).onCore ht0T (hon t0 List.mem_cons_self ht0T))) ?_
  rintro s2 ⟨hnf, σ'', hres, hR2, hS2, hkeep, -⟩
  rw [WP.spec_ok]
  have heq : rrb e b (specPtr t0) σ' = _ := rrb_deq_eq hkt hst hb hdq
  exact ⟨_, rfl, ⟨σ'', epDeq y (specPtr t0), kept, rest', hR2, hS2, hkeep _ _ hkyd, hrq, hdnr, hnx, hlen,
    fun t ht hT => (hO.coreKeep _ _ _ _ hSR hS2).onCore hT (hon t (List.mem_cons_of_mem _ ht) hT),
    fun z hz => hinc z (mapMx_cons_mem (g := rrb e b) (l := rest'.map specPtr) (rrb_deq_mem hkt hst hb hdq hres) z hz),
    fun hw => mapMx_cons_fail (l := rest'.map specPtr) (by rw [heq]; exact hnf) (by rw [heq]; exact hres)
      (hfail hw)⟩, rfl⟩

set_option maxHeartbeats 4000000 in
/-- **The loop of `cancel_badged_sends`** on `EpStateRel ∧ SR`. -/
theorem badged_loop (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf)
    {e b : U64} (he : e ∈ E) (σ0 : Fl4SpecA64.State Unit) (q0 : List Fl4SpecA64.ObjRef) (x0 : S × U64 × U64)
    (h0 : BInv st T E R Bf SR e b σ0 q0 x0) :
    endpoint.cancel_badged_sends_loop st x0.1 e b x0.2.1 x0.2.2 ⦃ s' => ¬ (Fl4Spec.NonDet.mapMx (rrb e b) q0 σ0).2 ∧ ∃ σf,
      ((), σf) ∈ (Fl4Spec.NonDet.mapMx (rrb e b) q0 σ0).1 ∧ EpStateRel T E R Bf (L.mem s') σf ∧ SR s' σf ⦄ := by
  unfold endpoint.cancel_badged_sends_loop
  apply loop.spec_decr_nat (measure := fun x : S × U64 × U64 => x.2.2.val)
    (inv := BInv st T E R Bf SR e b σ0 q0) _ _ x0 ?_ h0
  rintro ⟨s, t, fuel⟩ ⟨σ', y, kept, rest, hR, hSR, hky, hq, hnr, ht, hlen, hon, hinc, hfail⟩
  simp only at hR hSR hky hq hnr ht hlen hon hinc hfail ⊢
  have hEP := hR.at_ep he hky
  obtain ⟨xs, hQ, hxs, hB⟩ := hEP.queue
  have hxs' : xs = kept ++ rest := by
    rw [hq] at hxs
    exact (List.map_injective_iff.2 (fun a b h => specPtr_inj h) hxs).symm
  subst hxs'
  unfold endpoint.cancel_badged_sends_loop.body
  step with obj.Tcb.is_null.spec as ⟨bn, hbn⟩
  cases rest with
  | nil =>
    simp only [List.headD_nil] at ht
    subst ht
    simp only [hbn, decide_true, ↓reduceIte, WP.spec_ok]
    exact ⟨fun h => hfail h, σ', hinc _ rfl, hR, hSR⟩
  | cons t0 rest' =>
    simp only [List.headD_cons] at ht
    subst t
    have ht0T : t0 ∈ T := hQ.mem t0 (by simp)
    have ht00 : t0 ≠ 0#u64 := hQ.ne0 hP.tcb t0 (by simp)
    simp only [hbn, ht00, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hf0 : fuel > 0#u64 := by
      simp only [List.length_cons] at hlen
      show (0#u64 : U64).val < fuel.val; simp; omega
    simp only [hf0, ↓reduceIte]
    step as ⟨fuel1, hfuel1⟩
    -- the successor
    have hseg := hQ.seg
    rw [Seg_mid] at hseg
    obtain ⟨-, -, hnext, -⟩ := hseg
    unfold tcbqueue.next_of
    step with tcbqueue.next.spec as ⟨nx, hnx⟩
    try simp only [bind_ok]
    -- the thread's state
    obtain ⟨hbe, hcode⟩ := hB t0 (by simp)
    obtain ⟨xt, hkt, hTRE⟩ := hR.tcb t0 ht0T
    have h4 : (L.mem s (stA t0)).val = 4 := by
      cases y with
      | idleEP => simp [Fl4SpecA64.Endpoint.epQueue] at hq
      | recvEP q => exact absurd rfl (hnr q)
      | sendEP q =>
        obtain ⟨-, ys, -, hys, hQ', hqo⟩ := hEP
        have := hQ'.unique hP.tcb hQ
        rw [this] at hqo
        exact (hqo t0 (by simp)).1
    obtain ⟨e', d, hst⟩ : ∃ e' d, xt.tcbState = .blockedOnSend e' d := by
      have := hTRE.st; rw [h4] at this
      exact tsCode_four this.symm
    have he' : e' = specPtr e := by
      rw [← hTRE.blk e' (by simp [hst, Fl4SpecA64.epBlocked]), hbe]
    subst he'
    have hbdg : (L.mem s (tBadgeA t0)).bv = d.senderBadge := (hTRE.send _ d hst).1
    step with obj.Tcb.block_badge.spec as ⟨i, hi⟩
    subst hi
    by_cases hm : L.mem s (tBadgeA t0) = b
    · -- dequeued and restarted
      simp only [hm, ↓reduceIte]
      have hb' : d.senderBadge = b.bv := by rw [← hbdg, hm]
      refine WP.spec_mono (badged_deq hO hP he σ0 q0 hR hSR hky hq hnr hQ ht0T hkt hst hbe hb' (by rw [hnx, hnext])
        (by rw [hfuel1]; simp only [List.length_cons] at hlen; scalar_tac) hon hinc hfail) ?_
      rintro r ⟨x', rfl, hI, hf⟩
      exact ⟨hI, by rw [hf, hfuel1]; scalar_tac⟩
    · -- kept
      simp only [hm, ↓reduceIte, WP.spec_ok]
      have hkq : rrb e b (specPtr t0) σ' = ({((), σ')}, False) :=
        rrb_keep_eq hkt hst (fun h => hm (eq_of_bv (hbdg.trans h)))
      refine ⟨⟨σ', y, kept ++ [t0], rest', hR, hSR, hky, by rw [hq]; simp, hnr, by rw [hnx, hnext], ?_,
        fun t ht hT => hon t (List.mem_cons_of_mem _ ht) hT, ?_, ?_⟩, ?_⟩
      · rw [hfuel1]; simp only [List.length_cons] at hlen; scalar_tac
      · exact fun z hz => hinc z (mapMx_cons_mem (g := rrb e b) (l := rest'.map specPtr)
          (rrb_keep_mem hkt hst (fun h => hm (eq_of_bv (hbdg.trans h)))) z hz)
      · exact fun hw => mapMx_cons_fail (l := rest'.map specPtr) (by rw [hkq]; exact fun h => h)
          (by rw [hkq]; rfl) (hfail hw)
      · rw [hfuel1]; scalar_tac

set_option maxHeartbeats 4000000 in
/-- **`cancel_badged_sends` refines `cancel_badged_sends`** on `EpStateRel ∧ SR`: every FL4 outcome is related to
one of the spec's. -/
theorem cancel_badged_rel (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf)
    (s : S) (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {e : U64} (he : e ∈ E)
    (b : U64) (hon : ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → ∀ t ∈ T, specPtr t ∈ z.epQueue →
      L.mem s (affA t) = L.cpu s) :
    endpoint.cancel_badged_sends st s e b ⦃ s' => ¬ (Fl4SpecA64.cancelBadgedSends (Z := Unit) (specPtr e) b.bv σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.cancelBadgedSends (Z := Unit) (specPtr e) b.bv σ).1 ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ⦄ := by
  obtain ⟨y, hky, hEP⟩ := hR.ep e he
  unfold endpoint.cancel_badged_sends
  step with obj.Ep.state.spec as ⟨i, hi⟩
  rw [epState_eq] at hi
  have hsp : Fl4SpecA64.cancelBadgedSends (Z := Unit) (specPtr e) b.bv σ = (match y with
        | .sendEP queue => (do
            Fl4Spec.NonDet.mapMx (fun t => Fl4SpecA64.removeAndRestartBadgedThread t (specPtr e) b.bv) queue
            Fl4SpecA64.rescheduleRequired)
        | _ => return ()) σ := by
    unfold Fl4SpecA64.cancelBadgedSends
    rw [nd_bind_one (getEndpoint_eq hky)]
    rfl
  cases y with
  | idleEP =>
    have h0 : i ≠ obj.EP_SEND := by rw [hi, hEP.1, ep_state_vals.2.1]; decide
    simp only [h0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨by rw [hsp]; exact fun h => h, σ, by rw [hsp]; rfl, hR, hSR⟩
  | recvEP q =>
    have h0 : i ≠ obj.EP_SEND := by rw [hi, hEP.1, ep_state_vals.2.1]; decide
    simp only [h0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨by rw [hsp]; exact fun h => h, σ, by rw [hsp]; rfl, hR, hSR⟩
  | sendEP q =>
    have h0 : i = obj.EP_SEND := by rw [hi, hEP.1, ep_state_vals.2.1]
    simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨-, xs, -, hqx, hQ, -⟩ := hEP
    step with endpoint.get_queue.spec as ⟨qq, hqq⟩
    have hfuel : layout.WALK_FUEL.val = 2 ^ 64 - 1 := by simp [layout.WALK_FUEL, U64.rMax]
    have hI0 : BInv st T E R Bf SR e b σ q (s, qq.head, layout.WALK_FUEL) :=
      ⟨σ, .sendEP q, [], xs, hR, hSR, hky, by rw [hqx]; rfl, (fun q' e' => by cases e'),
        by rw [hqq, epQ_eq, hQ.head], by rw [hfuel]; exact len_le_max xs hQ.nodup (hQ.ne0 hP.tcb),
        fun t ht hT => hon _ hky t hT (by show specPtr t ∈ q; rw [hqx]; exact List.mem_map.2 ⟨t, ht, rfl⟩),
        fun z hz => by rw [hqx]; exact hz, fun h => by rw [← hqx]; exact h⟩
    refine WP.spec_bind (badged_loop hO hP he σ q _ hI0) ?_
    rintro s1 ⟨hnf, σf, hmf, hRf, hSf⟩
    refine WP.spec_mono (hO.reschedule s1 σf hRf hSf) ?_
    rintro s2 ⟨hnr2, σr, hrs, hf2, hv2, hS2⟩
    refine ⟨?_, σr, ?_, hRf.frame hP hf2 hv2, hS2⟩
    · rw [hsp]
      exact fun h => hnr2 (Det.detAt_bind_fail ((Det.det_mapMx (fun a => Det.det_removeAndRestartBadged a _ _) q).at σ)
        hnf hmf h)
    rw [hsp]
    exact ⟨((), σf), hmf, hrs⟩

end Loop2

end

end Fl4ProofsA64.P3.Endp
