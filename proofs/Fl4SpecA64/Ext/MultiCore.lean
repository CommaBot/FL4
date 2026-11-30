/-
FL4 difference (Fl4SpecA64/PORTING.md, "Ext boundary"): **multi-core
state**. FL4 runs one kernel instance per core with per-core scheduler state, a
per-core idle thread and idle scheduling context, and a core affinity per TCB.
The ported l4v core (`Fl4SpecA64/*` outside `Ext/`) is l4v's single-core
specification and is not changed for this: it is read as the view of one core.

This module fixes the shapes the multi-core extension uses, so that nothing in
the port has to assume a single core (no `only_idle`-style "every TCB is on the
current core" fact is part of the port or of these types):

* `CoreId`, the index of a core, and `PerCore α`, one `α` per core;
* `McState`, the multi-core part of FL4's state, kept beside (not inside) the
  ported state: the core whose view the ported state is (`curCore`), each core's
  idle thread and idle SC, and each TCB's affinity (`none` for an object that is
  not a TCB).

The hooks (generation 3), stated beside the ported state, assuming nothing
of a single core:

* `McState.WF n`: the multi-core state of `n` online cores
  (`Fl4A64Platform.numNodes`): the current core is one of them, the idle
  threads of distinct cores are distinct, the idle SCs too, and every
  affinity names an online core. Nothing requires an affinity to be the
  current core (x86's `only_idle`-style fact is not part of it).
* `McView σ m`: the ported state `σ` is the view of core `m.curCore`: its
  `idle_thread` is that core's idle thread. (l4v's idle SC is the constant
  `idle_sc_ptr`, so only one core's idle SC can be that constant; the view of
  another core renames it, which is the refinement's business, not a change
  of the port.)
* `McState.onCore m t`: TCB `t` has affinity `m.curCore`, so the view's
  scheduler may run it (the ported scheduler is not restricted by it: a
  refinement adds it where FL4's per-core queues need it).
* `McState.switchTo m c`: the same multi-core state seen from core `c`.

Operations of the port read none of these; the per-core entry and
migration semantics are not modelled yet.
-/
import Fl4SpecA64.Structures

namespace Fl4SpecA64

/-- FL4: the index of a core. -/
abbrev CoreId := Nat

/-- FL4: one value per core. -/
abbrev PerCore (α : Type) := CoreId → α

/-- FL4: the multi-core part of FL4's state, beside the ported state. -/
structure McState where
  /-- the core whose view the ported (single-core) state is -/
  curCore : CoreId
  /-- each core's idle thread -/
  idleThreadOf : PerCore ObjRef
  /-- each core's idle scheduling context -/
  idleScOf : PerCore ObjRef
  /-- each TCB's core affinity (`none` for an object that is not a TCB) -/
  tcbAffinity : ObjRef → Option CoreId
deriving Inhabited

namespace McState

/-- FL4: a multi-core state of `n` online cores (the module docstring). -/
structure WF (m : McState) (n : Nat) : Prop where
  curCore_lt : m.curCore < n
  idleThread_inj : ∀ c d, c < n → d < n → m.idleThreadOf c = m.idleThreadOf d → c = d
  idleSc_inj : ∀ c d, c < n → d < n → m.idleScOf c = m.idleScOf d → c = d
  affinity_lt : ∀ t c, m.tcbAffinity t = some c → c < n

/-- FL4: TCB `t` belongs to the current core. -/
def onCore (m : McState) (t : ObjRef) : Prop := m.tcbAffinity t = some m.curCore

/-- FL4: the same multi-core state seen from core `c`. -/
def switchTo (m : McState) (c : CoreId) : McState := { m with curCore := c }

theorem switchTo_WF {m : McState} {n c : Nat} (h : m.WF n) (hc : c < n) : (m.switchTo c).WF n :=
  ⟨hc, h.idleThread_inj, h.idleSc_inj, h.affinity_lt⟩

end McState

/-- FL4: the ported state `σ` is the view of core `m.curCore` (the module
docstring). -/
def McView {Z : Type} (σ : State Z) (m : McState) : Prop :=
  σ.idleThread = m.idleThreadOf m.curCore

end Fl4SpecA64
