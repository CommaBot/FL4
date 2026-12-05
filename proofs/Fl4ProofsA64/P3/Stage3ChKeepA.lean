/-
P3 (aarch64, A64-P3 Stage-3 integration, line chg): **the frame that keeps the current SC chargeable**.

* `CurScChargeableA` (moved here from `Stage3PreemptChargeA`, statement unchanged).
* `ChKA σ σ'`: no TCB enters the `released_ipc_queues` classes or an IPC queue, and the current SC gains a bound
  thread only if that thread ends outside the classes. It is transitive and keeps `CurScChargeableA`.

It holds of whole operations, not of every primitive: `reply_remove` donates before it unlinks the caller,
`cancel_ipc` clears the fault before it blocks the thread, and `cancel_all_ipc` unlinks a receiver's reply before it
restarts it. Those must be proved as units.

No named premise.
-/
import Fl4ProofsA64.P3.ScSchedA
import Fl4ProofsA64.P3.ScCfgEntryA

namespace Fl4ProofsA64.P3
open Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec

/-- [J] **The current SC is chargeable** (the analogue of l4v's `cur_sc_chargeable`): the thread bound to the current
SC is the current thread and is queued on no IPC object, or is in none of the `released_ipc_queues` classes. Must be
discharged at the integration merge (carried through the deletion loop). -/
def CurScChargeableA (σ : State Unit) : Prop :=
  ∀ y n o x, σ.kheap σ.curSc = some (.schedContext y n) → y.scTcb = some o → σ.kheap o = some (.tcb x) →
    (o = σ.curThread ∧ ipcQueuedThreadState x.tcbState = false) ∨ ¬ inClassRSc x.tcbState x.tcbFault

/-- **The chargeability frame** (module docstring). -/
structure ChKA (σ σ' : State Unit) : Prop where
  cur : σ'.curThread = σ.curThread
  csc : σ'.curSc = σ.curSc
  tcb : ∀ p x', σ'.kheap p = some (.tcb x') → ∃ x, σ.kheap p = some (.tcb x) ∧
    (inClassRSc x'.tcbState x'.tcbFault → inClassRSc x.tcbState x.tcbFault) ∧
    (ipcQueuedThreadState x'.tcbState = true → ipcQueuedThreadState x.tcbState = true)
  bind : ∀ y' n o, σ'.kheap σ.curSc = some (.schedContext y' n) → y'.scTcb = some o →
    (∃ y k, σ.kheap σ.curSc = some (.schedContext y k) ∧ y.scTcb = some o) ∨
      ∀ x', σ'.kheap o = some (.tcb x') → ¬ inClassRSc x'.tcbState x'.tcbFault

theorem ChKA.ofKheap {σ σ' : State Unit} (hc : σ'.curThread = σ.curThread) (hs : σ'.curSc = σ.curSc)
    (hk : σ'.kheap = σ.kheap) : ChKA σ σ' :=
  ⟨hc, hs, fun _ x h => ⟨x, hk ▸ h, id, id⟩, fun y n _ h ho => Or.inl ⟨y, n, hk ▸ h, ho⟩⟩

theorem ChKA.refl (σ : State Unit) : ChKA σ σ := ChKA.ofKheap rfl rfl rfl

theorem ChKA.trans {a b c : State Unit} (h1 : ChKA a b) (h2 : ChKA b c) : ChKA a c := by
  refine ⟨h2.cur.trans h1.cur, h2.csc.trans h1.csc, fun p x' hx' => ?_, fun y' n o hy ho => ?_⟩
  · obtain ⟨x1, hx1, c2, q2⟩ := h2.tcb p x' hx'
    obtain ⟨x0, hx0, c1, q1⟩ := h1.tcb p x1 hx1
    exact ⟨x0, hx0, fun h => c1 (c2 h), fun h => q1 (q2 h)⟩
  · rcases h2.bind y' n o (by rw [h1.csc]; exact hy) ho with ⟨y1, k1, hy1, ho1⟩ | hout
    · rw [h1.csc] at hy1
      rcases h1.bind y1 k1 o hy1 ho1 with h0 | hout
      · exact Or.inl h0
      · refine Or.inr fun x' hx' hcl => ?_
        obtain ⟨x1, hx1, c2, -⟩ := h2.tcb o x' hx'
        exact hout x1 hx1 (c2 hcl)
    · exact Or.inr hout

/-- **Chargeability across the frame.** -/
theorem CurScChargeableA.keep {σ σ' : State Unit} (h : CurScChargeableA σ) (k : ChKA σ σ') :
    CurScChargeableA σ' := by
  intro y n o x hy ho hx
  rw [k.csc] at hy
  rcases k.bind y n o hy ho with ⟨y0, n0, hy0, ho0⟩ | hout
  · obtain ⟨x0, hx0, c, q⟩ := k.tcb o x hx
    rcases h y0 n0 o x0 hy0 ho0 hx0 with ⟨e, hq⟩ | hn
    · refine Or.inl ⟨e.trans k.cur.symm, ?_⟩
      cases hb : ipcQueuedThreadState x.tcbState with
      | false => rfl
      | true => rw [q hb] at hq; cases hq
    · exact Or.inr fun hc => hn (c hc)
  · exact Or.inr (hout x hx)

end Fl4ProofsA64.P3
