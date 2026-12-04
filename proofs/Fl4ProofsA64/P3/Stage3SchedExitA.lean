/-
P3 (aarch64, A64-P3 Stage 3, T3 G4b / F8): **F8 across the schedule exit, template step 3: the whole `fl4Schedule`**.

* `FIA.ofActKeep`: the spec computations `P3/Stage3SchedActResA` covers (`fl4ScAndTimer`: it keeps the action, current
  thread, queues, idle thread, TCB objects and SC activity) keep `FIA`; `scAndTimer_fia`.
* **`fl4Schedule_fia`**: every outcome of `fl4Schedule` from an `FIA` state is an `FIA` state, given
  - the timer step (`fl4Awaken`: `hAwk`, F8 across the TCB-timer signals: the notification-signal line's obligation),
  - the pending-switch fact at the state selection starts from (`hSw`, the record's `ActIdleA.1`, the input
    `ScheduleSelectionInputsA.action` of `schedule_refinesA`).
  The `awaken` loop, `checkDomainTime`, selection and `fl4ScAndTimer` are proved
  (`P3/Stage3SchedValidStepA`, `P3/Stage3SchedSelectA`).

Named premises: the temporary F8(d) inside `FIA`; `hAwk`; `hSw`.
-/
import Fl4ProofsA64.P3.Stage3SchedSelectA
import Fl4ProofsA64.P3.Stage3SchedActResA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Classical

noncomputable section

theorem FIA.ofActKeep {σ σ' : State Unit} (h : FIA σ) (k : ActKeepA σ σ') : FIA σ' := by
  obtain ⟨ka, kc, kr, kt, kq, ki, ks⟩ := k
  have act : ∀ p, ScActiveAtA σ p → ScActiveAtA σ' p := fun p ⟨y, k, e, a⟩ => by
    obtain ⟨y', e', a'⟩ := ks p y k e
    exact ⟨y', k, e', a'.trans a⟩
  have actT : ∀ t, ActTcbA σ t → ActTcbA σ' t := fun t ⟨x, sc, e, es, a⟩ =>
    ⟨x, sc, (kt t x).2 e, es, act sc a⟩
  refine ⟨⟨fun d p t hm => ?_, fun e1 e2 => ?_, fun t x sc e1 e2 e3 => ?_⟩, fun t ht => ?_⟩
  · rw [kq] at hm
    obtain ⟨a, n⟩ := h.1.rq d p t hm
    exact ⟨actT t a, by rw [kr]; exact n⟩
  · rw [ka] at e1
    rw [kc, ki] at e2
    obtain ⟨a, n⟩ := h.1.act e1 e2
    rw [kc]
    exact ⟨actT _ a, by rw [kr]; exact n⟩
  · exact act sc (h.1.blk t x sc ((kt t x).1 e1) e2 e3)
  · rw [kr] at ht
    exact actT t (h.2 t ht)

theorem scAndTimer_fia (timer : State Unit → Fl4TimerView) :
    HT FIA (fl4ScAndTimer (Z := Unit) timer) (fun _ σ => FIA σ) :=
  fun σ hσ r hr => FIA.ofActKeep hσ (fl4ScAndTimer_apres timer σ r hr)

/-- **`fl4Schedule` keeps `FIA`** (module docstring). -/
theorem fl4Schedule_fia (limit : Nat) (timer : State Unit → Fl4TimerView) {σ τ : State Unit} (hσ : FIA σ)
    (hAwk : ∀ σ1, fl4TimerFires σ σ1 → FIA σ1)
    (hSw : ∀ σ1 σ2 σ3, fl4TimerFires σ σ1 → ((), σ2) ∈ (awaken (Z := Unit) σ1).1 →
      ((), σ3) ∈ (checkDomainTime (Z := Unit) σ2).1 → SwA σ3)
    (h : ((), τ) ∈ (fl4Schedule (Z := Unit) limit timer σ).1) : FIA τ := by
  unfold Fl4SpecA64.fl4Schedule at h
  obtain ⟨⟨⟨⟩, σ1⟩, h1, h⟩ := mem_bindA.1 h
  have f1 := hAwk σ1 (mem_fl4Awaken.1 h1)
  obtain ⟨⟨⟨⟩, σ2⟩, h2, h⟩ := mem_bindA.1 h
  have f2 := awaken_fia σ1 f1 _ h2
  obtain ⟨⟨⟨⟩, σ3⟩, h3, h⟩ := mem_bindA.1 h
  have f3 := checkDomainTime_fia σ2 f2 _ h3
  have sw := hSw σ1 σ2 σ3 (mem_fl4Awaken.1 h1) h2 h3
  obtain ⟨⟨⟨⟩, σ4⟩, h4, h⟩ := mem_bindA.1 h
  have f4 := selectThread_fia limit σ3 ⟨f3, sw⟩ _ h4
  exact scAndTimer_fia timer σ4 f4 _ h

end

end Fl4ProofsA64.P3.Sched
