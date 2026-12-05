/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 1): **the `timer::fire` loop at an invariant**.

* `timer.fire_recA`: `timer.fire` keeps any invariant `Inv` kept by its three kinds of step, and the spec side is an
  `fl4TimerFires` outcome. Each loop iteration is one `fl4TimerFire`: `timer.remove` (spec stutter), at most one
  notification signal (`fl4TimerSignal`), then the `REPROGRAM` word (spec `reprogramTimer := true`).
* `JStage3A.fireRecA`: the record with `SwA` gives the exit's `FireRecA` (`P3/Stage3ExitAtA`).
* `JStage3A.timerMinA`: the record places the core's `TIMER_MIN` word (the loop's `hMin`).

Named premises of `timer.fire_recA` (open, none discharged here): `hRem` ([J], `timer.remove` at the record; on
`JStage3TA` only today, `timerRm_recA`, whose `noSwitch` does not hold after a waking signal), `hSig` ([J], the
record-level signal arm, all four cases of `send_signal`), `hRep` ([J], the `REPROGRAM` write).
-/
import Fl4ProofsA64.P3.Stage3ExitAtA
import Fl4ProofsA64.P1.IbKeepHolds
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Classical

noncomputable section

section loop
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {T : Set U64} {Inv : S → A → State Unit → Prop}

/-- **`timer::fire` at an invariant** (module docstring). -/
theorem timer.fire_recA
    (hMin : ∀ s a σ, Inv s a σ → L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64 →
      L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ∈ T)
    (hRem : ∀ s a σ t, Inv s a σ → t ∈ T → timer.remove st s t ⦃ s' => Inv s' a σ ∧ True ⦄)
    (hSig : ∀ s a σ t badge, Inv s a σ → t ∈ T → L.mem s (boundA t) ≠ 0#u64 →
      notification.send_signal st ar s a (L.mem s (boundA t)) badge ⦃ r =>
        ∃ σ', fl4TimerSignal σ σ' ∧ Inv r.1 r.2 σ' ⦄)
    (hRep : ∀ s a σ c, Inv s a σ → c.val = (L.cpu s).val → obj.node_set st s c layout.node.REPROGRAM 1#u64 ⦃ s' =>
      Inv s' a { σ with reprogramTimer := true } ⦄)
    (s : S) (a : A) (σ : State Unit) (h : Inv s a σ) :
    timer.fire st ar s a ⦃ r => ∃ σ1, fl4TimerFires σ σ1 ∧ Inv r.1 r.2 σ1 ⦄ := by
  unfold timer.fire
  refine WP.spec_bind (L.cur_cpu_spec s) fun c _ => ?_
  refine WP.spec_bind (obj.node_get.spec s c _) fun now _ => ?_
  unfold timer.fire_loop
  apply loop.spec_decr_nat (measure := fun x => 32 - x.2.2.val)
    (inv := fun x => ∃ σ1, fl4TimerFires σ σ1 ∧ Inv x.1 x.2.1 σ1)
  · rintro ⟨s1, a1, i1⟩ ⟨σ1, hf, h1⟩
    simp only at hf h1
    unfold timer.fire_loop.body
    dsimp only
    split
    · rename_i hi
      have hi32 : i1.val < 32 := by simpa [timer.FIRE_BATCH] using hi
      step with LawfulStore.cur_cpu_spec as ⟨c, ec⟩
      step with obj.node_get.spec as ⟨t, et⟩
      step with obj.Tcb.is_null.spec as ⟨b, eb⟩
      split
      · exact (WP.spec_ok _).2 ⟨σ1, hf, h1⟩
      rename_i hb
      have ht0 : t ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
      have htT : t ∈ T := by
        have := hMin s1 a1 σ1 h1
        have ec' : c = L.cpu s1 := by
          first | exact ec | exact UScalar.eq_of_val_eq ec
        rw [ec'] at et
        rw [← et] at this
        exact this ht0
      step with obj.Tcb.timer_deadline.val as ⟨d, ed⟩
      split
      · exact (WP.spec_ok _).2 ⟨σ1, hf, h1⟩
      step with obj.Tcb.timer_badge.val as ⟨bd, ebd⟩
      refine WP.spec_bind (hRem s1 a1 σ1 t h1 htT) fun s2 h2 => ?_
      step with obj.Tcb.bound_ntfn.val as ⟨n, en⟩
      refine WP.spec_bind (Pₘ := fun r : S × A => ∃ σm, (σm = σ1 ∨ fl4TimerSignal σ1 σm) ∧ Inv r.1 r.2 σm) ?_ ?_
      · split
        · rename_i hn0
          have hn0' : L.mem s2 (boundA t) ≠ 0#u64 := by rw [← en]; exact bne_ne hn0
          rw [en]
          exact WP.spec_mono (hSig s2 a1 σ1 t bd h2.1 htT hn0') fun r ⟨σ', hs, hI⟩ => ⟨σ', Or.inr hs, hI⟩
        · exact (WP.spec_ok _).2 ⟨σ1, Or.inl rfl, h2.1⟩
      rintro ⟨s3, a3⟩ ⟨σm, hm, h3⟩
      simp only at h3
      try simp only [WP.uncurry'_pair]
      step with LawfulStore.cur_cpu_spec as ⟨c3, ec3⟩
      refine WP.spec_bind (hRep s3 a3 σm c3 h3 (by rw [ec3])) fun s4 h4 => ?_
      step as ⟨i4, ei4⟩
      try simp only [WP.spec_ok]
      exact ⟨⟨_, hf.tail ⟨σm, hm, rfl⟩, h4⟩, by omega⟩
    · exact (WP.spec_ok _).2 ⟨σ1, hf, h1⟩
  · exact ⟨σ, Relation.ReflTransGen.refl, h⟩

end loop

section record
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **`FireRecA` from the record and `SwA`.** -/
theorem JStage3A.fireRecA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) (hSw : SwA σ) : FireRecA σ := by
  refine ⟨SchedValidA.toFIA J.schedValid, fun x hx => ?_, hSw, J.sr.run.2⟩
  obtain ⟨y, hy, hs⟩ := J.sinv.idleTcb
  rw [hx] at hy
  have := KernelObject.tcb.inj (Option.some.inj hy)
  subst this
  exact hs

/-- **The record places the core's `TIMER_MIN` word.** -/
theorem JStage3A.timerMinA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (h0 : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64) :
    L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ∈ Z.T := by
  obtain ⟨⟨Q1, R1, h1q⟩, -, hX1, -, -⟩ := J.sys.ent.bxi
  have := hX1.2.2.tm.min _ h1q.cur
  rcases this with e | e
  · exact absurd e h0
  · exact J.tcbs ▸ e

end record

end

end Fl4ProofsA64.P3.Sched
