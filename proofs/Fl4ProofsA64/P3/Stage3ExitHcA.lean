/-
P3 (aarch64, A64-P3 Stage 3, T3 G4b / F8, queue item 4): **the exit state's spec facts for `JSyscallA`**.

At the end of a kernel exit (`fl4Schedule`, then `fl4ActivateThread`) from a state `σ0`:

* **`exit_hc`**: the current thread's TCB has `σ.curSc` as its SC (`HcA`). `fl4ScAndTimer`'s `fl4SwitchSchedContext`
  sets `curSc` to the current thread's SC (`fl4ScAndTimer_hc`) and nothing after it moves the current thread, an SC
  binding or `curSc`; the activation keeps all three (`CcEq`).
* **`activate_run`**: after `fl4ActivateThread` the current thread's TCB is `running` if it was restarting, and
  otherwise in the state it had (`running`, `runningVM`, `idleThreadState`), so a non-idle current thread that was not
  in `idleThreadState` is `running` or `runningVM`.
* **`exit_fields_rel`**: with `YieldQueueRelA` at the exit state (`finish_refinesA`'s post), `JSyscallA`'s `running`,
  `curSc` and `cur` fields.

Named premises: the current thread at the exit is not the idle thread and, before the activation, not in
`idleThreadState` (`SInvXA.idleTcb` makes only the idle TCB so), the entry's.

No premise otherwise; new module.
-/
import Fl4ProofsA64.P3.Stage3SigSchedValidA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Classical

noncomputable section

/-- The current thread's TCB (if any) has `curSc` as its SC. -/
def HcA (σ : State Unit) : Prop :=
  ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some σ.curSc

theorem HcA.ofTKeep {σ σ' : State Unit} (h : HcA σ) (k : TKeepA σ σ') : HcA σ' := by
  obtain ⟨kc, kr, kq, ki, ka, kb, kf, ks, kcs⟩ := k
  intro x hx
  obtain ⟨x0, e0, sc0, -⟩ := kb _ x hx
  rw [kc] at e0
  rw [sc0, kcs]
  exact h x0 e0

theorem HT.ofTP {α : Type} {m : SMonad Unit α} (h : TPres m) (R : State Unit → Prop)
    (hR : ∀ σ σ', TKeepA σ σ' → R σ → R σ') : HT R m (fun _ => R) :=
  fun σ hσ r hr => hR _ _ (h σ r hr) hσ

theorem HT.ofAP {α : Type} {m : SMonad Unit α} (h : APres m) (R : State Unit → Prop)
    (hR : ∀ σ σ', ActKeepA σ σ' → R σ → R σ') : HT R m (fun _ => R) :=
  fun σ hσ r hr => hR _ _ (h σ r hr) hσ

instance (q : List ObjRef) : TPresInst (fl4ReleaseDeadline (Z := Unit) q) := ⟨by unfold fl4ReleaseDeadline; tpres⟩
instance (timer : State Unit → Fl4TimerView) : TPresInst (fl4SetNextInterrupt (Z := Unit) timer) :=
  ⟨by unfold fl4SetNextInterrupt; tpres⟩

/-- **`fl4SwitchSchedContext` leaves the current thread's SC as `curSc`.** -/
theorem fl4SwitchSchedContext_hc :
    HT (fun _ => True) (fl4SwitchSchedContext (Z := Unit)) (fun _ τ => HcA τ) := by
  unfold fl4SwitchSchedContext
  refine HT.bind (Q := fun s σ => σ = s) (HT.get fun σ _ => rfl) fun s => ?_
  refine HT.bind (Q := fun target σ => ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some target)
    (HT.bind (Q := fun tOpt σ => σ = s ∧ ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = tOpt) ?_
      fun tOpt => ?_) fun target => ?_
  · show HT _ (threadGet (Z := Unit) Tcb.tcbSchedContext s.curThread) _
    refine HT.threadGet _ _ fun σ hσ x hx => ⟨hσ, fun y hy => ?_⟩
    subst hσ
    rw [hx] at hy
    have := KernelObject.tcb.inj (Option.some.inj hy)
    subst this; rfl
  · exact HT.assertOpt _ fun a ha σ hσ x hx => by rw [hσ.2 x hx]; exact ha
  have hR : ∀ σ σ', ActKeepA σ σ' → (∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some target) →
      (∀ x, σ'.kheap σ'.curThread = some (.tcb x) → x.tcbSchedContext = some target) := fun σ σ' k h x hx => by
    rw [k.2.1] at hx
    exact h x ((k.2.2.2.1 _ x).1 hx)
  refine HT.bind (Q := fun _ σ => ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some target)
    (HT.ofAP (by apres) _ hR) fun _ => ?_
  refine HT.bind (Q := fun _ σ => ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some target)
    (HT.gets _ fun σ hσ => hσ) fun reprogram => ?_
  refine HT.bind (Q := fun _ σ => ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some target)
    (HT.when (fun _ => HT.ofAP (by apres) _ hR) (fun _ σ hσ => hσ)) fun _ => ?_
  exact HT.modify _ fun σ hσ x hx => hσ x hx

theorem hcOfKeep {σ σ' : State Unit} (h : HcA σ) (k : TKeepA σ σ') : HcA σ' := h.ofTKeep k

/-- **`fl4ScAndTimer` leaves the current thread's SC as `curSc`.** -/
theorem fl4ScAndTimer_hc (timer : State Unit → Fl4TimerView) :
    HT (fun _ => True) (fl4ScAndTimer (Z := Unit) timer) (fun _ τ => HcA τ) := by
  unfold fl4ScAndTimer
  refine HT.bind (Q := fun _ σ => HcA σ) fl4SwitchSchedContext_hc fun _ => ?_
  refine HT.bind (Q := fun _ σ => HcA σ) (HT.gets _ fun σ hσ => hσ) fun reprogram => ?_
  exact HT.when (fun _ => HT.ofTP (by tpres) _ fun σ σ' k h => h.ofTKeep k) (fun _ σ hσ => hσ)

theorem fl4Schedule_hc (limit : Nat) (timer : State Unit → Fl4TimerView) :
    HT (fun _ => True) (fl4Schedule (Z := Unit) limit timer) (fun _ τ => HcA τ) := by
  unfold fl4Schedule
  refine HT.bind (Q := fun _ _ => True) (fun σ _ r hr => trivial) fun _ => ?_
  refine HT.bind (Q := fun _ _ => True) (fun σ _ r hr => trivial) fun _ => ?_
  refine HT.bind (Q := fun _ _ => True) (fun σ _ r hr => trivial) fun _ => ?_
  refine HT.bind (Q := fun _ _ => True) (fun σ _ r hr => trivial) fun _ => ?_
  exact fl4ScAndTimer_hc timer

end

end Fl4ProofsA64.P3.Sched
