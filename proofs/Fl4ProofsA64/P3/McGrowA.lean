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

Named premises: none. New definitions and theorems only. The Retype lemmas are in `P3/McGrowUtA`.
-/
import Fl4SpecA64.Ext.MultiCore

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

end

end Fl4ProofsA64.P3
