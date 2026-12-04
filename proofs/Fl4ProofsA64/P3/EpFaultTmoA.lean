/-
P3 (aarch64, A64-P3-IPC gen 10, Architect 00:51Z `update_consumed` contract): **the timeout fault of a sender
with a scheduling context** (x86 `P3/IpcTmo`'s `makeFaultMsg_timeoutSC` / `schedContextUpdateConsumed_eq`, on the
endpoint relation).

* **`TimeoutScOpA`** (composition op, not a premise; MCS discharges it): FL4's `schedcontext::update_consumed` of the
  nonzero SC word of a timeout-faulted `t ∈ T` with caller-local `NotIdle t` under `EpStateRel ∧ SR` has one outcome for
  `sched_context_update_consumed`, keeps the footprint (`FootEq`), `KView σ σ'` and `SR`.
* Spec: `getSchedContext_eqA`, `updateSchedContext_eqA`, **`updateConsumed_oneA`** (an SC object: one outcome, only
  that SC changed), `nd_one_injA`, **`makeFaultMsg_timeoutScA`**.
* FL4: **`set_mrs_fault_timeoutScA`** (the arm, on a family of message laws from the state after `update_consumed`)
  and **`do_fault_transfer_timeoutScA`** (with or without a receive buffer, l4v `do_fault_transfer`'s one outcome;
  the kheap kept but at the receiver and the SC).

Case selectors / placement: the sender's timeout fault, its SC (`tcbSchedContext = some (specPtr w)`, `w` its FL4 SC
word, nonzero), the SC object at `w` (`hky`). No named premise.
-/
import Fl4ProofsA64.P3.EpFaultXferA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

noncomputable section

section Spec
open Fl4SpecA64

theorem getSchedContext_eqA {σ : State Unit} {p : ObjRef} {y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) : getSchedContext (Z := Unit) p σ = ({(y, σ)}, False) := by
  unfold getSchedContext
  rw [nd_bind_one (getObject_eq hk)]
  rfl

theorem updateSchedContext_eqA {σ : State Unit} {p : ObjRef} {y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) (f : SchedContext → SchedContext) :
    updateSchedContext (Z := Unit) p f σ = ({((), updK σ p (.schedContext (f y) n))}, False) := by
  unfold updateSchedContext
  rw [nd_bind_one (getObject_eq hk)]
  exact setObject_eq hk rfl

/-- `sched_context_update_consumed` of an SC object: one outcome, only that SC changed. -/
theorem updateConsumed_oneA {σ : State Unit} {p : ObjRef} {y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) :
    ∃ v y', schedContextUpdateConsumed (Z := Unit) p σ = ({(v, updK σ p (.schedContext y' n))}, False) := by
  unfold schedContextUpdateConsumed
  rw [nd_bind_one (getSchedContext_eqA hk), nd_pure_bind']
  by_cases h : maxTicksToUs ≤ y.scConsumed
  · rw [if_pos h]
    exact ⟨_, _, by rw [nd_bind_one (updateSchedContext_eqA hk _)]; rfl⟩
  · rw [if_neg h]
    exact ⟨_, _, by rw [nd_bind_one (updateSchedContext_eqA hk _)]; rfl⟩

theorem nd_one_injA {α β : Type} {a c : α} {b d : β}
    (h : (({(a, b)} : Set (α × β)), False) = ({(c, d)}, False)) : a = c ∧ b = d := by
  have := congrArg Prod.fst h
  simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq] at this
  exact this

/-- The fault message of a timeout of a sender with an SC (x86 `makeFaultMsg_timeoutSC`). -/
theorem makeFaultMsg_timeoutScA {σ σu : State Unit} {t sc : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hsc : x.tcbSchedContext = some sc) {cv : Time}
    (hu : schedContextUpdateConsumed (Z := Unit) sc σ = ({(cv, σu)}, False)) (b : Word) :
    makeFaultMsg (Z := Unit) (.timeout b) t σ = ({((5, [b, cv]), σu)}, False) := by
  rw [makeFaultMsg]
  show (Fl4Spec.NonDet.getsThe _ >>= _) σ = _
  rw [nd_bind_one (getTcb_eq hk), hsc]
  show (schedContextUpdateConsumed sc >>= _) σ = _
  rw [nd_bind_one hu]
  simp [wordsFromTime, ucast]

end Spec

section Fl4
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}

variable (st) in
open Fl4SpecA64 in
/-- **The `update_consumed` op of a timeout message** (Architect 00:51Z; a composition interface, MCS discharges
it): FL4's `update_consumed` of the nonzero SC word of `t ∈ T` refines l4v `sched_context_update_consumed` (one
outcome `(v.bv, σ')`), keeping the endpoint footprint, `KView` and `SR`. -/
structure TimeoutScOpA {A : Type} (ar : machine.Arch A) (T E R : Set U64) (Bf : Set (U64 × Word))
    (SR : S → State Unit → Prop) (NotIdle : U64 → Prop) : Prop where
  upd : ∀ (s : S) (a : A) (σ : State Unit) (t : U64), EpStateRel T E R Bf (L.mem s) σ → SR s σ → t ∈ T →
    NotIdle t →
    L.mem s (scA t) ≠ 0#u64 →
    schedcontext.update_consumed st ar s a (L.mem s (scA t)) ⦃ r => ∃ σ',
      schedContextUpdateConsumed (Z := Unit) (specPtr (L.mem s (scA t))) σ = ({(r.1.bv, σ')}, False) ∧
      FootEq T E R Bf (L.mem s) (L.mem r.2) ∧ KView σ σ' ∧ SR r.2 σ' ∧
      (∀ y n, σ.kheap (specPtr (L.mem s (scA t))) = some (.schedContext y n) → WritesIn st s r.2
        (fun b => (L.mem s (scA t)).val ≤ b.val ∧ b.val < (L.mem s (scA t)).val + 2 ^ (n + minSchedContextBits))) ⦄

variable {A : Type} {ar : machine.Arch A} {NotIdle : U64 → Prop}

open Fl4SpecA64 in
/-- **`set_mrs_fault` of a timeout of a sender with an SC**: `update_consumed`, then `[badge, consumed]` written
under the message law `J s1 σ1` of the state after it. -/
theorem set_mrs_fault_timeoutScA (hTO : TimeoutScOpA st ar T E R Bf SR NotIdle) (hP : EPlaced T E R Bf) (s : S) (a : A) (σ : State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {snd rcv : U64} (hs : snd ∈ T) {xs : Tcb}
    (hks : σ.kheap (specPtr snd) = some (.tcb xs)) {b : Word} (hf : xs.tcbFault = some (.timeout b))
    (hni : NotIdle snd) (hsc0 : L.mem s (scA snd) ≠ 0#u64) {J : S → State Unit → S → List Word → Prop} {buf : U64} {g : Nat → Nat}
    (hg1 : g 1 = 1)
    (hJ : ∀ s1 σ1 v, schedContextUpdateConsumed (Z := Unit) (specPtr (L.mem s (scA snd))) σ = ({(v, σ1)}, False) →
      EpStateRel T E R Bf (L.mem s1) σ1 → SR s1 σ1 → MsgLawA st Bf (J s1 σ1) rcv buf g s1) :
    faults.set_mrs_fault st ar s a snd rcv buf ⦃ r => ∃ s1 σ1 v,
      schedContextUpdateConsumed (Z := Unit) (specPtr (L.mem s (scA snd))) σ = ({(v, σ1)}, False) ∧
      FootEq T E R Bf (L.mem s) (L.mem s1) ∧ EpStateRel T E R Bf (L.mem s1) σ1 ∧ SR s1 σ1 ∧
      (∀ y n, σ.kheap (specPtr (L.mem s (scA snd))) = some (.schedContext y n) → WritesIn st s s1
        (fun b => (L.mem s (scA snd)).val ≤ b.val ∧
          b.val < (L.mem s (scA snd)).val + 2 ^ (n + minSchedContextBits))) ∧
      r.1.val = g 2 ∧ J s1 σ1 r.2 [b, v] ⦄ := by
  have hxs := hR.at_tcb hs hks
  have hfr := hxs.faultR
  unfold FaultRel at hfr
  rw [hf] at hfr
  obtain ⟨hty, hw0⟩ := hfr
  refine set_mrs_fault_tmo_specA s a hty (fun h => absurd h hsc0) (fun _ => ?_)
  refine WP.spec_bind (hTO.upd s a σ snd hR hSR hs hni hsc0) ?_
  rintro ⟨cv, s1⟩ ⟨σ1, heq, hF, hK, hS1, hWs⟩
  have hR1 := hR.frame hP hF hK
  have hM := hJ s1 σ1 cv.bv heq hR1 hS1
  refine WP.spec_bind (hM.set _ _ hM.start 0#u64 rfl (by decide) (L.mem s (tFw0A snd))) ?_
  rintro ⟨len, s2⟩ ⟨hl, hI2⟩
  have hl' : len.val = 1 := hl.trans hg1
  refine WP.spec_mono (hM.set _ _ hI2 len (by rw [hl']; rfl) (by rw [hl']; decide) cv) ?_
  rintro ⟨k, s3⟩ ⟨hk, hI3⟩
  refine ⟨s1, σ1, cv.bv, heq, hF, hR1, hS1, hWs, ?_, ?_⟩
  · rw [hk, hl']
  · rw [hw0] at hI3; simpa using hI3

open Fl4SpecA64 in
/-- **`do_fault_transfer` of a timeout of a sender with an SC**, with or without a receive buffer: l4v
`do_fault_transfer`'s one outcome (`update_consumed`, then `[badge, consumed]`); the kheap kept but at the receiver
and the SC, the writes in `EWrite` after `update_consumed`. -/
theorem do_fault_transfer_timeoutScA (hTO : TimeoutScOpA st ar T E R Bf SR NotIdle) (hO : SchedOpsE0A st T E R Bf SR)
    (hP : EPlaced T E R Bf) (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T) (hne : snd ≠ rcv) {xs xr : Tcb}
    (hks : σ.kheap (specPtr snd) = some (.tcb xs)) (hkr : σ.kheap (specPtr rcv) = some (.tcb xr)) {b : Word}
    (hf : xs.tcbFault = some (.timeout b)) (hsc : xs.tcbSchedContext = some (specPtr (L.mem s (scA snd))))
    (hni : NotIdle snd) (hsc0 : L.mem s (scA snd) ≠ 0#u64) {y : SchedContext} {n : Nat}
    (hky : σ.kheap (specPtr (L.mem s (scA snd))) = some (.schedContext y n))
    {rbw : U64} {rbo : Option ObjRef}
    (hrw : (rbo = none ∧ rbw = 0#u64) ∨ (∃ br ∈ Bf, rbo = some br.2 ∧ rbw = br.1 ∧ br.1 ≠ 0#u64)) (badge : U64) :
    ipc.do_fault_transfer st ar s a badge snd rcv rbw ⦃ s' => ∃ σ',
      doFaultTransfer (Z := Unit) badge.bv (specPtr snd) (specPtr rcv) rbo σ = ({((), σ')}, False) ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧
      (∃ s1, FootEq T E R Bf (L.mem s) (L.mem s1) ∧ WritesIn st s1 s' (EWrite T E R Bf) ∧
        WritesIn st s s1 (fun b => (L.mem s (scA snd)).val ≤ b.val ∧
          b.val < (L.mem s (scA snd)).val + 2 ^ (n + minSchedContextBits)) ∧
        Agree (L.mem s1) (L.mem s') (fun b => ¬ RcvRegA rcv b ∧ ¬ BufW Bf b)) ∧
      (σ'.readyQueues = σ.readyQueues ∧ σ'.releaseQueue = σ.releaseQueue ∧ σ'.idleThread = σ.idleThread ∧
        σ'.schedulerAction = σ.schedulerAction) ∧
      (∃ y', σ'.kheap (specPtr (L.mem s (scA snd))) = some (.schedContext y' n)) ∧
      (∀ p, p ≠ specPtr rcv → p ≠ specPtr (L.mem s (scA snd)) → σ'.kheap p = σ.kheap p) ∧
      ∃ x', σ'.kheap (specPtr rcv) = some (.tcb x') ∧ x' = { xr with tcbArch := x'.tcbArch } ⦄ := by
  have hsa := hP.tcb snd hs
  obtain ⟨v0, y', hU⟩ := updateConsumed_oneA hky
  have hσ1 : ∀ v σ', schedContextUpdateConsumed (Z := Unit) (specPtr (L.mem s (scA snd))) σ = ({(v, σ')}, False) →
      v = v0 ∧ σ' = updK σ (specPtr (L.mem s (scA snd))) (.schedContext y' n) :=
    fun v σ' h => nd_one_injA (h.symm.trans hU)
  have hrsc : specPtr rcv ≠ specPtr (L.mem s (scA snd)) := fun e => by rw [e, hky] at hkr; cases hkr
  have hkr1 : (updK σ (specPtr (L.mem s (scA snd))) (.schedContext y' n)).kheap (specPtr rcv) = some (.tcb xr) := by
    rw [updK_kheap, Function.update_of_ne hrsc, hkr]
  have hmsg := makeFaultMsg_timeoutScA hks hsc hU b
  have hfr := (hR.at_tcb hs hks).faultR
  unfold FaultRel at hfr
  rw [hf] at hfr
  have hlab : (L.mem s (tFaultA snd)).bv &&& mask msgLabelBits = 5 := by rw [hfr.1, mask52A]; decide
  have hfoot : EFoot T E R Bf (tFaultA snd) := Or.inr (Or.inr (Or.inl ⟨snd, hs, Or.inl (a_fault hsa).2⟩))
  rcases hrw with ⟨rfl, rfl⟩ | ⟨br, hbr, rfl, rfl, hbr0⟩
  · have harm := set_mrs_fault_timeoutScA (ar := ar) hTO hP s a σ hR hSR hs hks hf hni hsc0 (rcv := rcv)
      (buf := 0#u64) (J := fun s1 σ1 s' ms => MrInvNA (L := L) T E R Bf SR s1 σ1 rcv xr s' ms ∧
        WritesIn st s1 s' (EWrite T E R Bf)) (g := fun n => min n 4) rfl (fun s1 σ1 v heq hR1 hS1 => by
        obtain ⟨-, rfl⟩ := hσ1 _ _ heq
        exact (msgLaw_nobuf hO hP hR1 hS1 hr hkr1).withW hP hr (Or.inl rfl))
    refine WP.spec_mono (do_fault_transfer_tailA (Q := fun s1 => FootEq T E R Bf (L.mem s) (L.mem s1) ∧
        WritesIn st s s1 (fun b => (L.mem s (scA snd)).val ≤ b.val ∧
          b.val < (L.mem s (scA snd)).val + 2 ^ (n + minSchedContextBits)))
      (σm := mrStateNA (updK σ (specPtr (L.mem s (scA snd))) (.schedContext y' n)) (specPtr rcv) xr [b, v0])
      hO hP s a hs hr hne (mrStateNA_kheap _ _ _ _) hlab (n := 2) (by decide)
      (WP.spec_mono harm fun r ⟨s1, σ1, v, heq, hF, _, _, hWs, hk, hJ⟩ => by
        obtain ⟨rfl, rfl⟩ := hσ1 _ _ heq
        exact ⟨hk, hJ.1.1, hJ.1.2.1, s1, ⟨hF, hWs y n hky⟩, hF _ (a_fault hsa).1 hfoot, hJ.1.2.2, hJ.2⟩) badge) ?_
    rintro s' ⟨h1, h2, ⟨s1, ⟨hF, hWs'⟩, hAg, h4⟩, -⟩
    refine ⟨_, ?_, h1, h2, ⟨s1, hF, h4, hWs', hAg⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨y', ?_⟩, fun q hq hq' => ?_, _,
      by rw [updK_kheap, Function.update_self], faultTcbA_with _ _ _ _ _⟩
    · rw [doFaultTransfer_eqNA hks hkr1 hf hmsg badge.bv]
      rfl
    · rw [updK_kheap, Function.update_of_ne hrsc.symm]
      unfold mrStateNA
      rw [updK_kheap, Function.update_of_ne hrsc.symm, updK_kheap, Function.update_self]
    · rw [updK_kheap, Function.update_of_ne hq]
      unfold mrStateNA
      rw [updK_kheap, Function.update_of_ne hq, updK_kheap, Function.update_of_ne hq']
  · have harm := set_mrs_fault_timeoutScA (ar := ar) hTO hP s a σ hR hSR hs hks hf hni hsc0 (rcv := rcv)
      (buf := br.1) (J := fun s1 σ1 s' ms => MrInvA (L := L) T E R Bf SR s1 σ1 rcv xr br.2 s' ms ∧
        WritesIn st s1 s' (EWrite T E R Bf)) (g := id) rfl (fun s1 σ1 v heq hR1 hS1 => by
        obtain ⟨-, rfl⟩ := hσ1 _ _ heq
        exact (msgLaw_buf hO hP hR1 hS1 hr hkr1 hbr hbr0).withW hP hr (Or.inr ⟨br, hbr, rfl⟩))
    have hal : ∀ q ∈ mrPairs [b, v0], (bufAddr br.2 q.1).toNat % 8 = 0 ∧
        inUserFrame (bufAddr br.2 q.1) (updK σ (specPtr (L.mem s (scA snd))) (.schedContext y' n)) := by
      intro q hq; simp [mrPairs] at hq
    refine WP.spec_mono (do_fault_transfer_tailA (Q := fun s1 => FootEq T E R Bf (L.mem s) (L.mem s1) ∧
        WritesIn st s s1 (fun b => (L.mem s (scA snd)).val ≤ b.val ∧
          b.val < (L.mem s (scA snd)).val + 2 ^ (n + minSchedContextBits)))
      (σm := mrState (updK σ (specPtr (L.mem s (scA snd))) (.schedContext y' n)) (specPtr rcv) xr br.2 [b, v0])
      hO hP s a hs hr hne (mrState_kheap _ _ _ _ _) hlab (n := 2) (by decide)
      (WP.spec_mono harm fun r ⟨s1, σ1, v, heq, hF, _, _, hWs, hk, hJ⟩ => by
        obtain ⟨rfl, rfl⟩ := hσ1 _ _ heq
        exact ⟨hk, hJ.1.1, hJ.1.2.1, s1, ⟨hF, hWs y n hky⟩, hF _ (a_fault hsa).1 hfoot, hJ.1.2.2, hJ.2⟩) badge) ?_
    rintro s' ⟨h1, h2, ⟨s1, ⟨hF, hWs'⟩, hAg, h4⟩, -⟩
    refine ⟨_, ?_, h1, h2, ⟨s1, hF, h4, hWs', hAg⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨y', ?_⟩, fun q hq hq' => ?_, _,
      by rw [updK_kheap, Function.update_self], faultTcbA_with _ _ _ _ _⟩
    · rw [doFaultTransfer_eqA hks hkr1 hf hmsg br.2 hal badge.bv]
      rfl
    · rw [updK_kheap, Function.update_of_ne hrsc.symm]
      show (updK _ (specPtr rcv) _).kheap _ = _
      rw [updK_kheap, Function.update_of_ne hrsc.symm, updK_kheap, Function.update_self]
    · rw [updK_kheap, Function.update_of_ne hq]
      show (updK _ (specPtr rcv) _).kheap q = _
      rw [updK_kheap, Function.update_of_ne hq, updK_kheap, Function.update_of_ne hq']

end Fl4

end

end Fl4ProofsA64.P3.Endp
