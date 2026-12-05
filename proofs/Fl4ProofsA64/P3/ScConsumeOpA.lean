/-
P3 (AArch64): the SC half of the Consumed invocation, porting the consumption
case of x86 `ScJointConsumed.sc_consumedReplyJ`. The boolean selects the no-message
path. The caller's restart/running transitions are external to the SC step.
No named premises beyond the existing time-conversion premises of `ScFrameA`.
-/
import Fl4ProofsA64.P3.ScFrameA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

/-- The literal AArch64 decoder arm, including its stall, restart, and return to Running. -/
theorem sc_decode_consumed_eqA {S A : Type} (st : machine.Store S) (ar : machine.Arch A)
    (s : S) (a : A) (sc : U64) (call : Bool) (extra : Aeneas.Std.Array obj.Slot 3#usize) :
    schedcontext.decode st ar s a fl4_abi.label.SchedContextConsumed sc call extra = (do
      let t ← obj.Sc.tcb st sc s
      let (s1, a1) ← if t != 0#u64 then smp.remote_tcb_stall st ar s a t else ok (s, a)
      let ct ← sched.cur_thread st s1
      let s2 ← sched.set_thread_state st s1 ct sched.TS_RESTART
      let s3 ← schedcontext.set_consumed st ar s2 a1 sc ct call
      let s4 ← sched.set_thread_state st s3 ct sched.TS_RUNNING
      ok (core.result.Result.Ok (), s4, a1)) := by
  unfold schedcontext.decode
  simp only [↓reduceIte]

theorem decodeSchedContextConsumed_eqA {σ : Fl4SpecA64.State Unit} {sc : Fl4SpecA64.ObjRef}
    {label : Fl4SpecA64.Data} (hl : Fl4SpecA64.genInvocationType label = .schedContextConsumed)
    (caps : List Fl4SpecA64.Cap) :
    (Fl4SpecA64.decodeSchedContextInvocation (Z := Unit) label sc caps).run σ =
      ({(.ok (.invokeSchedContextConsumed sc), σ)}, False) := by
  unfold Fl4SpecA64.decodeSchedContextInvocation
  rw [hl]
  rfl

/-- In the no-message path, FL4 charges the SC and the spec returns the
converted time as message words. The SC post-state is exactly the same. -/
theorem sc_consumed_no_msgA {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
    {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (a : A) {sc : U64} (hc : sc ∈ Z.C) (t : U64)
    (hmax : Fl4SpecA64.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, ar.ticks_to_us a v ⦃ r => r.bv = Fl4SpecA64.ticksToUs v.bv ⦄) :
    schedcontext.set_consumed st ar s a sc t false ⦃ s' => ∃ (tm : Fl4SpecA64.Ticks) (σ' : Fl4SpecA64.State Unit),
      Fl4SpecA64.invokeSchedContext (Z := Unit) (.invokeSchedContextConsumed (scNameA m sc)) σ =
        ({(Fl4SpecA64.wordsFromTime tm, σ')}, False) ∧
      SchedSRA st Z m κ s' σ' ∧ MFrA (st := st) Z m s s' σ σ' ⦄ := by
  unfold schedcontext.set_consumed
  refine WP.spec_bind (update_consumed_frameA H a hc hmax htu) ?_
  rintro ⟨time, s'⟩ ⟨σ', hc', H', F, -⟩
  change (ok s' : Result S) ⦃ _ => _ ⦄
  apply (WP.spec_ok _).2
  refine ⟨time.bv, σ', ?_, H', F⟩
  change Fl4SpecA64.returnConsumed (Z := Unit) (scNameA m sc) σ = _
  unfold Fl4SpecA64.returnConsumed
  rw [nd_bind_oneSc hc']
  rfl

end

end Fl4ProofsA64.P3.Sched
