import Fl4ProofsA64.P1.S1aActComp3
import Fl4ProofsA64.P1.QueueSchedCtl

/-!
P1 (aarch64, A64-P1 Wave-28 slot 5): **`SchedAct` through `configure_flags`**, over QueueSchedCtl's Rule-R split
`schedcontext.configure_flags.pre` (the lookup of the SC's thread and the first block `cfA'`: stall, release / ready queue removal,
the current SC charged).

* **`SchedAct.cfPre`**: at the middle state of `pre` `SchedAct` holds again: the scheduler words, every `STATE` word and every
  `IN_QUEUES` word but the thread's are kept, and the thread's own queue bits are clear.
* **`schedcontext.configure_flags.pre.schedAct`**: `pre` with `SchedAct` at the middle state added to the continuation's facts.

No premise; nothing is hypothesised about any step.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

/-- **`SchedAct` at the middle state of `configure_flags.pre`** (module docstring). -/
theorem SchedAct.cfPre {s s1 : S} {i : U64} {b : Bool} (hs : SchedAct st s) (hcT : L.curW s ∈ T)
    (hq : b = false → (L.mem s1 (inqA i) &&& sched.Q_QUEUED) = 0#u64 ∧ (L.mem s1 (inqA i) &&& sched.Q_RELEASE) = 0#u64)
    (ea : L.actionW s1 = L.actionW s) (ec : L.curW s1 = L.curW s) (ei : L.idleW s1 = L.idleW s)
    (hst : ∀ y ∈ T, L.mem s1 (stA y) = L.mem s (stA y))
    (hiq : ∀ y ∈ T, (y ≠ i ∨ b = true) → L.mem s1 (inqA y) = L.mem s (inqA y)) : SchedAct st s1 := by
  intro h0 hn
  rw [ea] at h0
  rw [ei, ec] at hn
  obtain ⟨hr, hq0, hr0⟩ := hs h0 hn
  rw [ec, hst _ hcT]
  refine ⟨hr, ?_⟩
  by_cases hc : L.curW s = i ∧ b = false
  · obtain ⟨e, hb⟩ := hc
    rw [e]
    exact hq hb
  · have hy : L.curW s ≠ i ∨ b = true := by
      by_contra hn'
      push_neg at hn'
      exact hc ⟨hn'.1, by simpa using hn'.2⟩
    rw [hiq _ hcT hy]
    exact ⟨hq0, hr0⟩

/-- **`configure_flags.pre` with `SchedAct` carried across the first block** (module docstring). -/
theorem schedcontext.configure_flags.pre.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (a : A)
    {s : S} (target : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (htS : target ∈ Scs) (ht0 : target ≠ 0#u64)
    (hna : ∀ y ∈ T, L.actionW s ≠ y) (hs : SchedAct st s) (K : U64 → Bool → S → A → Result (S × A))
    (P : S × A → Prop)
    (hK : ∀ (i : U64) (b : Bool) (s1 : S) (a1 : A), i = L.mem s (scTcbA target) → b = decide (i = 0#u64) →
      BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s1 →
      (b = false → (L.mem s1 (inqA i) &&& sched.Q_QUEUED) = 0#u64 ∧ (L.mem s1 (inqA i) &&& sched.Q_RELEASE) = 0#u64 ∧
        L.mem s1 (scA i) = target) → (∀ y ∈ T, L.actionW s1 ≠ y) → (∀ y ∈ T, L.mem s1 (scA y) = target → y = i) →
      (b = false → L.mem s1 (runVcpuA i) = L.mem s (runVcpuA i)) → L.ksb s1 = L.ksb s →
      L.actionW s1 = L.actionW s → L.curW s1 = L.curW s → L.idleW s1 = L.idleW s → SchedAct st s1 →
      K i b s1 a1 ⦃ r => P r ⦄) :
    (do
      let i ← obj.Sc.tcb st target s
      let b ← obj.Tcb.is_null i
      let (s1, a1) ←
        if b then ok (s, a)
        else
          do
          let (s2, a2) ← smp.remote_tcb_stall st ar s a i
          let s3 ← sched.release_remove st s2 i
          let s4 ← sched.dequeue st s3 i
          let s5 ← sched.cur_sc st s4
          let b1 ← obj.Sc.Insts.CoreCmpPartialEqSc.eq s5 target
          let t ← if b1 then sched.commit_time st ar s4 a2 else ok s4
          ok (t, a2)
      K i b s1 a1) ⦃ r => P r ⦄ :=
  schedcontext.configure_flags.pre hA a target h htS ht0 hna K P
    fun i b s1 a1 ei eb h1 hq1 ha1 hu1 rv1 kb1 ea1 ec1 ei1 st1 iq1 =>
      hK i b s1 a1 ei eb h1 hq1 ha1 hu1 rv1 kb1 ea1 ec1 ei1
        (hs.cfPre h.1.choose_spec.choose_spec.curT (fun hb => ⟨(hq1 hb).1, (hq1 hb).2.1⟩) ea1 ec1 ei1 st1 iq1)

end

end Fl4ProofsA64.P1
