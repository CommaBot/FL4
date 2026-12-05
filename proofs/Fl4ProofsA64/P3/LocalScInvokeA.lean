/-
P3 (AArch64): early reply ownership at the SC decoder exit.
The Consumed and YieldTo producers supply their existing local and
platform guards. Both retain the state on which the outer reply guard runs.
-/
import Fl4ProofsA64.P3.LocalInvokePostA
import Fl4ProofsA64.P3.ScYieldTopA
import Fl4ProofsA64.P3.SpecFrA
import Fl4ProofsA64.P3.SchedOpsA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Fl4Spec Sched

noncomputable section

private theorem runningAfterA {σ τ : State Unit} {p : ObjRef}
    (h : ((), τ) ∈ (setThreadState (Z := Unit) p .running σ).1) :
    ∃ x, τ.kheap p = some (.tcb x) ∧ x.tcbState = .running := by
  have get : ∃ x, σ.kheap p = some (.tcb x) := by
    unfold setThreadState threadSet at h
    rw [nd_bind_assocSc] at h
    obtain ⟨⟨x, vx⟩, hx, _⟩ := mem_bindA.1 h
    cases e : σ.kheap p with
    | none => simp [NonDet.getsThe, getTcb, readObject, e, NonDet.assertOpt, NonDet.fail] at hx
    | some k =>
      cases k <;> simp [NonDet.getsThe, getTcb, readObject, e, NonDet.assertOpt, NonDet.fail] at hx
      exact ⟨_, rfl⟩
  obtain ⟨x, hx⟩ := get
  rw [Notif.setThreadState_eq .running hx, Set.mem_singleton_iff] at h
  obtain rfl := (Prod.mk.inj h).2
  refine ⟨{ x with tcbState := .running }, ?_, rfl⟩
  rw [Notif.stsAct_kheap, Notif.updK_kheap, Function.update_self]

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- A reached Running successor makes the common outer Restart guard
false. The comparison reads the concrete TCB state word. -/
theorem scEarlyReplyGuardA {Z : XSetsA} {s : S} {σ τ : State Unit} {t : U64}
    (ht : t ∈ Z.T) (states : StEqA Z.T (L.mem s) τ)
    (h : ((), τ) ∈ (setThreadState (Z := Unit) (specPtr t) .running σ).1) :
    obj.Tcb.state st t s = ok sched.TS_RUNNING ∧ sched.TS_RUNNING ≠ sched.TS_RESTART := by
  obtain ⟨x, hx, hs⟩ := runningAfterA h
  have e := states t ht x hx
  rw [hs] at e
  refine ⟨?_, ?_⟩
  · rw [eq_of_spec_fd (Fl4ProofsA64.P1.obj.Tcb.state.spec (L := L) s t)]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [e, ts_vals.1]
    rfl
  · intro eq
    rw [ts_vals.1, ts_vals.2.1] at eq
    exact (by decide : (1#u64 : U64) ≠ 2#u64) eq

/-- Consumed's local perform result precedes its decoder-owned Running
transition. Carry both through the common invocation post. -/
theorem scConsumed_localA (hA : P0.ArchTotal ar)
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s1 : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    {a a1 : A} {sc target ct size len src buf : U64} (hc : sc ∈ Z.C) (hct : ct ∈ Z.T)
    (ctEq : σ.curThread = specPtr ct)
    {xc : Tcb} (hkc : σ.kheap (specPtr ct) = some (.tcb xc)) (hr : runnable xc.tcbState = true)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, ar.ticks_to_us a1 v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (ht : obj.Sc.tcb st sc s = ok target)
    (he : (if target != 0#u64 then smp.remote_tcb_stall st ar s a target else ok (s, a)) = ok (s1, a1))
    (hq : target != 0#u64 → smp.remote_tcb_stall st ar s a target = ok (s, a))
    (hcur : sched.cur_thread st s1 = ok ct)
    {block call donate : Bool} {extra : Array obj.Slot 3#usize} {label : Data}
    (hl : genInvocationType label = .schedContextConsumed) (caps : List Cap) :
    syscall.decode_invocation st ar s a fl4_abi.label.SchedContextConsumed len src
      (.SchedContext sc size) block call donate false buf extra ⦃ LocalInvokePostA
        (fun s' a' σ3 => a' = a1 ∧ ∃ σ4,
          setThreadState (Z := Unit) (specPtr ct) .running σ3 = ({((), σ4)}, False) ∧
          SchedSRA st Z m κ s' σ4 ∧ StEqA Z.T (L.mem s') σ4 ∧
          obj.Tcb.state st ct s' = ok sched.TS_RUNNING)
        block call donate (.invokeSchedContext (.invokeSchedContextConsumed (scNameA m sc))) σ ⦄ := by
  apply sc_local_performA
  refine WP.spec_mono (sc_decode_consumed_callA hA H hst hc hct hkc hr hmax htu ht he hq hcur call extra hl caps) ?_
  rintro r ⟨hr', ha, tm, σ2, σ3, σ4, _, pre, inv, run, H4, states, _⟩
  refine ⟨hr', σ2, σ3, wordsFromTime tm, by rw [ctEq]; exact pre, ?_, ha, σ4, run, H4, states,
    (scEarlyReplyGuardA (σ := σ3) hct states ?_).1⟩
  · rw [inv]; rfl
  · rw [run]; rfl

/-- Lift the selected YieldTo decoder through the same cap dispatch.
The one-word arm carries the reached Running word and its reply.
The deferred arm returns the perform state for outer finish. -/
theorem scYieldTo_localA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {a : A} {sc ct size len src buf : U64} (hct : ct ∈ Z.T) (ctEq : σ.curThread = specPtr ct)
    {block call donate : Bool} {extra : Array obj.Slot 3#usize}
    (yield : schedcontext.decode st ar s a fl4_abi.label.SchedContextYieldTo sc call extra ⦃ r =>
      r.1 = .Ok () ∧ ∃ data σ0 σ1 σ' Q',
        setThreadState (Z := Unit) (specPtr ct) .restart σ = ({((), σ0)}, False) ∧
        invokeSchedContext (Z := Unit) (.invokeSchedContextYieldTo (scNameA m sc)) σ0 = ({(data, σ1)}, False) ∧
        ((data = [] ∧ σ' = σ1) ∨ ∃ tm, data = wordsFromTime tm ∧
          (do NonDet.when (call = true) (replyFromKernel (specPtr ct) (0, data))
              setThreadState (specPtr ct) .running) σ1 = ({((), σ')}, False)) ∧
        YieldQueueRelA (st := st) {Z with Q := Q'} m κ r.2.1 σ' ⦄) :
    syscall.decode_invocation st ar s a fl4_abi.label.SchedContextYieldTo len src
      (.SchedContext sc size) block call donate false buf extra ⦃ LocalInvokePostA
        (fun s' _ σ1 => ∃ σ' Q', YieldQueueRelA (st := st) {Z with Q := Q'} m κ s' σ' ∧
          (σ' = σ1 ∨ ∃ tm,
            (do NonDet.when (call = true) (replyFromKernel (specPtr ct) (0, wordsFromTime tm))
                setThreadState (specPtr ct) .running) σ1 = ({((), σ')}, False) ∧
            obj.Tcb.state st ct s' = ok sched.TS_RUNNING))
        block call donate (.invokeSchedContext (.invokeSchedContextYieldTo (scNameA m sc))) σ ⦄ := by
  apply sc_local_performA
  refine WP.spec_mono yield ?_
  rintro r ⟨hr, data, σ0, σ1, σ', Q', h0, h1, owns, HS⟩
  refine ⟨hr, σ0, σ1, data, ?_, ?_, σ', Q', HS, ?_⟩
  · rw [ctEq]; exact h0
  · rw [h1]; rfl
  · rcases owns with ⟨_, h⟩ | ⟨tm, rfl, h⟩
    · exact Or.inl h
    · have reached : ((), σ') ∈ ((do
          NonDet.when (call = true) (replyFromKernel (specPtr ct) (0, wordsFromTime tm))
          setThreadState (specPtr ct) .running) σ1).1 := by rw [h]; rfl
      obtain ⟨⟨_, υ⟩, _, run⟩ := mem_bindA.1 reached
      exact Or.inr ⟨tm, h, (scEarlyReplyGuardA hct HS.states run).1⟩

end
end
end Fl4ProofsA64.P3
