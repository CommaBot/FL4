/-
P3 (aarch64, A64-P3 Stage 4, R1): **the multi-core view after an Untyped Retype** (`McGrowA`).

A Retype that creates a TCB gives the new TCB the affinity `some 0` (`utRtMA`), and one that resets drops the affinities of
the dead threads of the region (`dropMA`). The spec's `McState` is a ghost beside `σ`, and `SchedRelA.affT` ties its
`tcbAffinity` entries to the live threads, so the post-state record holds at a *grown* view. `McGrowA m m'` is the
relation between the views the dispatch composes across kernel entries:

* the current core and the idle threads and SCs of every core are kept;
* a well-formed view stays well-formed (any core count).

It is reflexive and transitive and says nothing about `Z.T`, so it composes across entry chains. The affinities of the
live threads are the record's business (`SchedRelA` at `m'`), not this relation's.

Named premises: none. New definitions and theorems only.
-/
import Fl4SpecA64.Ext.MultiCore
import Fl4ProofsA64.P3.UtDropA
import Fl4ProofsA64.P3.UtRtSchedA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4SpecA64

noncomputable section

/-- **The multi-core view grows** (module docstring). -/
structure McGrowA (m m' : McState) : Prop where
  core : m'.curCore = m.curCore
  idle : m'.idleThreadOf = m.idleThreadOf
  idleSc : m'.idleScOf = m.idleScOf
  wf : ∀ n, m.WF n → m'.WF n

theorem McGrowA.refl (m : McState) : McGrowA m m := ⟨rfl, rfl, rfl, fun _ h => h⟩

theorem McGrowA.trans {m1 m2 m3 : McState} (h1 : McGrowA m1 m2) (h2 : McGrowA m2 m3) : McGrowA m1 m3 :=
  ⟨h2.core.trans h1.core, h2.idle.trans h1.idle, h2.idleSc.trans h1.idleSc, fun n h => h2.wf n (h1.wf n h)⟩

/-- A TCB created by Retype joins the view at affinity `0`. -/
theorem utRtMA_growA (m : McState) (Tn : Set U64) : McGrowA m (utRtMA m Tn) := by
  refine ⟨rfl, rfl, rfl, fun n h => ⟨h.curCore_lt, h.idleThread_inj, h.idleSc_inj, fun t c hc => ?_⟩⟩
  change (if ∃ x ∈ Tn, specPtr x = t then some 0 else m.tcbAffinity t) = some c at hc
  split_ifs at hc with h0
  · have : c = 0 := (Option.some.inj hc).symm
    subst this
    exact lt_of_le_of_lt (Nat.zero_le _) h.curCore_lt
  · exact h.affinity_lt t c hc

/-- The reset forgets the affinities of the dropped threads. -/
theorem dropMA_growA (D : Set ObjRef) (m : McState) : McGrowA m (dropMA D m) := by
  refine ⟨rfl, rfl, rfl, fun n h => ⟨h.curCore_lt, h.idleThread_inj, h.idleSc_inj, fun t c hc => ?_⟩⟩
  change (if t ∈ D then none else m.tcbAffinity t) = some c at hc
  split_ifs at hc with h0
  · cases hc
  · exact h.affinity_lt t c hc

end

end Fl4ProofsA64.P3
