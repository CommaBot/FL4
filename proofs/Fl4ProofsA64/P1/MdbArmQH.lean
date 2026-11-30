/-
P1 (aarch64, gen 149): **the entry-hypothesis bundle `ArmDecHyps` and the one evolving dispatcher `armQHAt`**
(Architect hygiene note 10:17Z: no numbered dispatcher ladder; the decode hypotheses that the entry layer discharges
from existing [P] facts are one flat structure, and one dispatcher over it is extended in place while `par/a64-next`
is local).

* **`ArmDecHyps st H Pt s cap`** (record, at the decode's state `s`, `cap` the invoked cap): each field is a hypothesis
  of the decode tops that the entry layer discharges from an existing [P] fact of QueueDecTcb:
  - `mcp` (`TcbPlace.mcp`): every TCB's `MCP` word is below 256 (ruled gen 148, SetPriority / SetSchedParams);
  - `cs` (`TcbPlace.curSc`): the current thread's `SC` word is nonzero (ruled gen 148);
  - `fh` (`SspHyps.fh`, at the decode state itself, `s1 := s`): the fault-handler slot (TCB slot 3) of an invoked
    thread holds `Null` or an endpoint cap of the heap (ruled gen 149, SetSchedParams).
  - (gen 158, Architect 14:29Z, option (A): one more binder `Pt`, the `Pt` of `DelIn`) `vs`: QueueVsTy's `VsTy` at
    the decode state over ghost pools `Pp ⊆ Pt` and tables `Tb ⊆ Pt` (S1a's `EntryInvA.vs`);
  - (gen 158) `ptCap`: an invoked `PageTable p …` cap has `p ∈ Pt` (S1a: from an `OS`-wide `PtCap` invariant).
* The dispatcher over it (**`DecArmQH`**, **`syscall.decode_invocation.armQHAt`**) is in MdbArmQHD, downstream of
  the arms that read the bundle.

Named premises: none. The record's fields are hypotheses discharged at the entry layer (above).
-/
import Fl4ProofsA64.P1.MdbArmQZ3
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The decode hypotheses discharged at the entry layer** (module docstring; one field per ruled hypothesis). -/
structure ArmDecHyps (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Pt : Set U64) (s : S)
    (cap : capability.Cap) : Prop where
  /-- Every TCB's `MCP` (offset 3440) is a priority (QueueDecTcb's [P] `TcbPlace.mcp`; ruled gen 148). -/
  mcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256
  /-- The current thread has an SC (QueueDecTcb's [P] `TcbPlace.curSc`; ruled gen 148). -/
  cs : L.mem s (scA (L.curW s)) ≠ 0#u64
  /-- An invoked thread's fault-handler slot holds `Null` or a heap endpoint cap (QueueDecTcb's [P] `SspHyps.fh` at
  `s1 := s`; ruled gen 149). -/
  fh : ∀ t, cap = .Thread t → NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER))
  /-- (gen 158, Architect 14:29Z option (A)) The VSpace typing at the decode state over ghost pools and tables inside
  `Pt` (QueueVsTy's `VsTy`; S1a's `EntryInvA.vs`, `Pt` the one passed to `DelIn`). -/
  vs : ∃ (Pp Tb : Set U64) (Lv : U64 → Nat), Pp ⊆ Pt ∧ Tb ⊆ Pt ∧ VsTy st (L.ksb s) Pp Tb Lv s
  /-- (gen 158, Architect 14:29Z) An invoked `PageTable` cap names a table of `Pt` (S1a discharges it from an
  `OS`-wide `PtCap` invariant at its entry layer). -/
  ptCap : ∀ p m a v, cap = .PageTable p m a v → p ∈ Pt

end ST
end R
end W7

end

end Fl4ProofsA64.P1
