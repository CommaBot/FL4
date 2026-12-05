/-
P3 (AArch64, delete hooks): **record edit #4's per-hook facts**: `vr` across a finaliser that keeps the stacked
replies' callers blocked on reply (`vr_specA`, by `ReplyInv.reply` at the new state), and no pending thread switch
across the spec's `cancel_all_ipc` / `cancel_all_signals` (both end in `reschedule_required` unless they do nothing).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3BA
import Fl4ProofsA64.P3.DelSinvLoopA
import Fl4ProofsA64.P3.IpcCancelA
import Fl4ProofsA64.P3.DelNtfnEntA
import Fl4ProofsA64.P1.QueueFinRv
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} [J7PpA st J7] {s s' : S} {a : A} {σ σ' : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

/-- **`vr` after a finaliser** (module docstring): the stacked replies' callers keep their spec state and their
`TCB.REPLY` word. -/
theorem JStage3BA.vr_specA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {Ac' : Set U64} (blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s')
    {stack' : U64 → List U64} (hsub : ∀ c, ∀ r ∈ stack' c, r ∈ stack c)
    (hst : ∀ sc ∈ Z.C, ∀ r ∈ stack' sc, ∀ c ∈ Z.T, c = L.mem s (Fl4ProofsA64.P1.rTcbA r) →
      ∀ x q, σ.kheap (specPtr c) = some (.tcb x) → x.tcbState = .blockedOnReply q →
        ∃ y, σ'.kheap (specPtr c) = some (.tcb y) ∧ y.tcbState = x.tcbState)
    (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (hrep : ∀ c ∈ Z.T, L.mem s' (tReplyA c) = L.mem s (tReplyA c)) :
    ∀ sc ∈ Z.C, ∀ r ∈ stack' sc, RBlk st s' r := by
  intro sc hc r h
  have hr := hsub sc r h
  have mR : r ∈ Rp := (J.reply.stackRel sc hc).2.1 r hr
  have old := J.vr sc hc r hr
  have back := J.blkA.2.2.1.2.1.back r (J.utIpc.reply r mR) old.tcb
  obtain ⟨c, ec⟩ : ∃ c, L.mem s (Fl4ProofsA64.P1.rTcbA r) = c := ⟨_, rfl⟩
  have hcH : c ∈ H.tcbs := ec ▸ back.2.1
  have cT : c ∈ Z.T := J.tcbs ▸ hcH
  have h5 : (L.mem s (Fl4ProofsA64.P1.stA c)).val = 5 := by
    have e := old.blk
    rw [ec] at e
    rw [e]; unfold sched.TS_BLOCKED_ON_REPLY; rfl
  obtain ⟨x, hx, rel⟩ := J.ep.tcb c cT
  have h5x : Notif.tsCode x.tcbState = 5 := by rw [← rel.st]; exact h5
  obtain ⟨q, hq⟩ := tsCode_five h5x
  obtain ⟨y, hy, ey⟩ := hst sc hc r h c cT ec.symm x q hx hq
  obtain ⟨y', hy', rel'⟩ := E'.tcb c cT
  rw [hy] at hy'
  cases hy'
  have e5 : L.mem s' (Fl4ProofsA64.P1.stA c) = sched.TS_BLOCKED_ON_REPLY := by
    apply UScalar.eq_of_val_eq
    have : (L.mem s' (Fl4ProofsA64.P1.stA c)).val = 5 := by
      have := rel'.st
      rw [ey, h5x] at this
      exact this
    rw [this]; unfold sched.TS_BLOCKED_ON_REPLY; rfl
  have R' := blk'.2.2.1.2.1.reply c hcH e5
  have eA : Fl4ProofsA64.P1.replyA c = tReplyA c := by
    unfold Fl4ProofsA64.P1.replyA tReplyA; rfl
  have er : L.mem s' (Fl4ProofsA64.P1.replyA c) = r := by
    rw [eA, hrep c cT, ← eA, ← ec]
    exact back.2.2.1
  have et : L.mem s' (Fl4ProofsA64.P1.rTcbA r) = c := by
    have := R'.2
    rwa [er] at this
  exact ⟨by rw [et, ← ec]; exact old.tcb, by rw [et]; exact e5⟩

/-- `JStage3BA.vr_specA` at `JStage3TA`. -/
theorem JStage3TA.vr_specA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {Ac' : Set U64} (blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s')
    {stack' : U64 → List U64} (hsub : ∀ c, ∀ r ∈ stack' c, r ∈ stack c)
    (hst : ∀ sc ∈ Z.C, ∀ r ∈ stack' sc, ∀ c ∈ Z.T, c = L.mem s (Fl4ProofsA64.P1.rTcbA r) →
      ∀ x q, σ.kheap (specPtr c) = some (.tcb x) → x.tcbState = .blockedOnReply q →
        ∃ y, σ'.kheap (specPtr c) = some (.tcb y) ∧ y.tcbState = x.tcbState)
    (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (hrep : ∀ c ∈ Z.T, L.mem s' (tReplyA c) = L.mem s (tReplyA c)) :
    ∀ sc ∈ Z.C, ∀ r ∈ stack' sc, RBlk st s' r :=
  J.toBA.vr_specA blk' hsub hst E' hrep

end

/-- No thread switch is pending. -/
abbrev NoSwA (σ : State Unit) : Prop := ∀ u, σ.schedulerAction ≠ .switchThread u

theorem cancelAllIpc_noSwA (p : ObjRef) {σ : State Unit} (h : NoSwA σ) {r : Unit × State Unit}
    (hr : r ∈ (cancelAllIpc (Z := Unit) p σ).1) : NoSwA r.2 := by
  unfold cancelAllIpc at hr
  have hg : PresR (@Eq (State Unit)) (getEndpoint (Z := Unit) p) := by
    show PresR (@Eq (State Unit)) (getSimpleKo KernelObject.endpoint p)
    unfold getSimpleKo
    refine PresR.bind (getObject_eqPres p) (fun _ => ?_)
    eqpres
  obtain ⟨ep, -, hr⟩ := eqPres_mem hg hr
  have fin : ∀ (f : NonDet (State Unit) Unit) (τ : State Unit),
      r ∈ ((f >>= fun _ => rescheduleRequired (Z := Unit)) τ).1 → NoSwA r.2 := fun f τ hf u c => by
    obtain ⟨w, -, hf⟩ := mem_bindA.1 hf
    rw [(rescheduleRequired_memA hf).2] at c
    cases c
  cases ep with
  | idleEP =>
    have : r = ((), σ) := hr
    rw [this]; exact h
  | sendEP q =>
    obtain ⟨qq, -, hr⟩ := eqPres_mem (PresR.pure _) hr
    exact fin _ _ hr
  | recvEP q =>
    obtain ⟨qq, -, hr⟩ := eqPres_mem (PresR.pure _) hr
    exact fin _ _ hr

theorem cancelAllSignals_noSwA (p : ObjRef) {σ : State Unit} (h : NoSwA σ) {r : Unit × State Unit}
    (hr : r ∈ (cancelAllSignals (Z := Unit) p σ).1) : NoSwA r.2 := by
  unfold cancelAllSignals at hr
  have hg : PresR (@Eq (State Unit)) (getNotification (Z := Unit) p) := by
    show PresR (@Eq (State Unit)) (getSimpleKo KernelObject.notification p)
    unfold getSimpleKo
    refine PresR.bind (getObject_eqPres p) (fun _ => ?_)
    eqpres
  obtain ⟨x, -, hr⟩ := eqPres_mem hg hr
  have idle : r ∈ ((pure () : NonDet (State Unit) Unit) σ).1 → NoSwA r.2 := fun hr => by
    have : r = ((), σ) := hr
    rw [this]; exact h
  cases hx : x.ntfnObj with
  | waitingNtfn q =>
    simp only [hx] at hr
    intro u c
    obtain ⟨w, -, hr⟩ := mem_bindA.1 hr
    rw [(rescheduleRequired_memA hr).2] at c
    cases c
  | idleNtfn =>
    simp only [hx] at hr
    exact idle hr
  | activeNtfn b =>
    simp only [hx] at hr
    exact idle hr

end

end Fl4ProofsA64.P3
