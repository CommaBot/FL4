import Fl4ProofsA64.P1.S1aActSw2
import Fl4ProofsA64.P1.S1aActPrim

/-!
P1 (aarch64, A64-P1 Wave-26 slot 1): **`SchedAct` through `sched::schedule`** (first block of the `Yield` vertical slice; the architecture is the
parallel predicate: `SchedAct` is carried beside `BoundInv`, never inside it, so mid-step states may break it).

* **`sched.schedule.schedAct`**: `schedule` leaves `SchedAct`. The three ways `schedule` picks a new current thread (`S1aActSw`, `S1aActSw2`)
  leave `CurFacts` from the queue invariant alone; the resume branch keeps the entry `SchedAct` over `awaken`. After the branch the tail
  (`set_action 0`, `switch_sched_context`, `set_next_interrupt`, `node_set REPROGRAM`, `send_pending`) writes only free words:
  `CurFacts.free` per step.

The proof reads the middle states off `sched.schedule.mid` (`QueueSchedule`): the dispatch outcome gives `CurFacts`, `set_action 0` keeps
it, and the tail writes only free words (`CurFacts.free`).

**Premises**: `hfire` (`timer::fire` keeps the invariants, as in `sched.schedule.inv`) and `hawk` [S]: `SchedAct s → awaken ⦃ SchedAct ⦄` for this
very `s`, instantiated by `sched.awaken.schedAct'` (`S1aActSig2`, no `[S]`) in `S1aActYield`'s `finish.schedAct`.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {A : Type _} {ar : machine.Arch A}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

/-- **`schedule` leaves `SchedAct`** (module docstring); `hawk` is the `[S]` premise. -/
theorem sched.schedule.schedAct (hA : P0.ArchTotal ar) (s : S) (a : A)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SCsOK st T Ω Sg Scs Z Ac s)
    (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hfire : timer.fire st ar s a ⦃ s1 _ => Good st T Cs Ω H Sg Rp Scs Nt Z Ac s1 ⦄)
    (hsa : SchedAct st s) (hawk : SchedAct st s → sched.awaken st ar s a ⦃ s' _ => SchedAct st s' ⦄) :
    sched.schedule st ar s a ⦃ s' _ => SchedAct st s' ⦄ := by
  refine WP.spec_mono (sched.schedule.mid hA s a Q R h hB hS hX hfire) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨-, -, -, -, -, -, -, s1, a1, ⟨s3, a2⟩, s4, Q3, R3, haw, hdisp, h3, hsa4, htail⟩ := hr
  have hsa1 : SchedAct st s1 := by
    have h1 := hawk hsa
    rw [haw] at h1
    simpa only [WP.spec_ok, WP.uncurry'_pair] using h1
  have cf3 : CurFacts st s3 := by
    rcases hdisp with ⟨e0, e⟩ | ⟨s2, Q2, R2, h2, hB2, hS2, hb⟩
    · cases e
      exact fun hne => hsa1 e0 hne
    · have key : ∀ {m : Result (S × A)}, m ⦃ r => CurFacts st r.1 ⦄ → m = ok (s3, a2) → CurFacts st s3 := by
        intro m hm e
        rw [e] at hm
        simpa only [WP.spec_ok] using hm
      rcases hb with e | ⟨hT, ⟨app, e⟩ | e⟩
      · exact key (WP.spec_mono (sched.schedule_choose_new_thread.curFacts hA s2 a1 Q2 R2 h2 hB2 hS2)
          fun r hr => by obtain ⟨x, y⟩ := r; exact hr.2) e
      · exact key (WP.spec_mono (cand_choose.curFacts hA s2 a1 _ Q2 R2 h2 hB2 hS2 rfl hT app)
          fun r hr => by obtain ⟨x, y⟩ := r; exact hr.2) e
      · have hok := h2.actOK hT
        exact key (WP.spec_mono (sched.switch_to_thread.curFactsAct hA s2 a1 _ Q2 R2 h2 hB2 hS2.sg hT hok.1 hok.2
          (hB2.act hT) (hB2.actA hT)) fun r hr => by obtain ⟨x, y⟩ := r; exact hr.2) e
  have cf4 : CurFacts st s4 := by
    have h4 := sched.set_action.curFacts s3 0#u64 h3 cf3
    rw [hsa4] at h4
    exact ((WP.spec_ok _).1 h4).1
  exact SchedAct.ofFacts (htail (CurFacts st) (fun _ _ _ _ hq w c => (CurFacts.free hq w c).1) cf4)

end

end Fl4ProofsA64.P1
