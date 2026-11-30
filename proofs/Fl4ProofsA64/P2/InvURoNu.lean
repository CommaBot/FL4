-- GENERATED from Fl4Proofs/P2/InvURoTr.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line invj, generation 2): ReadOnce of accepted truncated Deletes (`InvURoTrW` discharged)

The uncut CNodeDelete path (`inv_pathsKFU2`, P2/InvJ.lean) had one [W] left, `InvURoTrW`: ReadOnce, over the
user-word read set `InvCMRS`, of accepted runs with `length < 2` (`¬ InvLen`). Here it is proved for the tree
`R.invBodyG number p`:

* **entry walk**: slhuf gen 10's `invCM_entOnce` (P2/InvCMOnce.lean, from `par/slhuf3` via int/j18) copied as
  `invU_entOnce`, its decode-onward premise `InvUDecOnceW` = slhuf's `InvCMDecOnceW` plus the hypothesis that
  `info.length < 2` gives `length < 2` (`len_trunc`: the length is `info.length` when `info.length ≤ 4`);
* **the truncated rest** (`invU_decOnce`, `InvUDecOnceW` at `Pre ∧ ¬ InvLen`), on `guard st (IoRS s) (IoWS s)`
  (no user word, `IoPre.ioWS_nu`):
  - `R.decCNG` reads only the current thread (`decCNG_trunc`: `cnode.decode` stops at `length < 2` on any store);
  - `R.invPostG` → `R.syscall.reply_error … TruncatedMessage` (**`invU_replyOnce`**): the receiver's buffer lookup,
    `BADGE`, `error_mrs` (no access), then, for a set buffer, the **one user read** (word 7,
    `DEBUG_MESSAGE_START + 1`; racy, read from the empty touched set) and its write, then `MSG_INFO`;
  - `after_invocation (Ok ())` (no access) and `finish` (**`invU_tailOnce`**: `syscall.finish.guard_resume` with
    stpost's `FinOK` after the truncated block, `truncFin8`, at the state the reply reached);
* **`invURoTrW_of`**: `Once` at the entry (`invU_entOnce`) carried to every alternative by `once_agreeJ` over the
  accepted run on `guard st (InvCMRS s) (InvCMWS s)` (`InvUAccW`: stpost's `invUAccW_of2` + `invBlkUW2_of8`);
* **`inv_pathsKFU3`**: `inv_pathsKFU2` with `htr := invURoTrW_of`. Premises: `hA`, [P] `hm`, [J] `hIw`, [P] `hlk`.
  **`inv_pathsKFU4`**: `hIw` from iolay's `ioPre_wr_hIw` (P2/E2EVFl4W9.lean). Premises: `hA`, [P] `hm`,
  [P] `hCs` (the core set below 64: P3's `JKern.csLt` at the top, `IoPremW9.hCs`), [P] `hlk`.
  **`inv_pathsKF4`**: `inv_pathsKF3` likewise.

No existing statement changes; no `kernel_entry_reach*` is touched.

AArch64 copy (P2-A64I gen 4, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` / `-- a64: dropped` marks a declaration left out; the
message registers `R10` / `R8` / `R9` / `R15` are `X2` / `X3` / `X4` / `X5`; the CNode labels are AArch64's (x86_64's minus 4);
the prefix writes `NEXT_IP - 4`; the P3 cap-encoding facts are A64 P1 `CapRt`'s; other deltas are marked `-- a64:`.

AArch64 copy (P2-A64I gen 8, `xtask/scripts/port_p2_a64.py`): `IoPre.ioWS_nu` only.
-/
import Fl4ProofsA64.P2.InvCMMidR  -- a64: x86_64 P2.InvCMOnce
import Fl4ProofsA64.P2.InvTruncU  -- a64: `IoPre.user_none`
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout InNode InW fld own region RegionOK GateField TimerField oAFFINITY)
open Fl4ProofsA64.P2.E2E (Once ReadOnce)

/-! ## The decode-onward premise with the length link -/

section prem
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

-- a64: not ported InvUDecOnceW

-- a64: not ported len_trunc

end prem

/-! ## The truncated rest -/

section rest
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayout} {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop}
variable {A : Type} {ar : machine.Arch A}

/-- A word an accepted run may write is no user word (user words are in no region, so the gate's). -/
theorem IoPre.ioWS_nu {T Rp Scs Nt : Set U64} {H : Heap} {Z : U64 → Nat} {s : S}
    (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {q : U64} (hq : IoWS (st := st) K Locks s q) : q ∉ K.user := by
  intro hu
  have hn := P.user_none ⟨hq.1, hu⟩
  have hp := hq.2
  unfold WPerm at hp
  rw [own_none hn] at hp
  exact hp

-- a64: not ported invU_tailOnce

-- a64: not ported invU_replyOnce

-- a64: not ported invU_decOnce

end rest

/-! ## `InvURoTrW` and the paths -/

section ro
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop}
variable {A : Type}

-- a64: not ported invURoTrW_of

end ro

section paths
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop}
variable {A : Type}

-- a64: not ported inv_pathsKF4

end paths

end Fl4ProofsA64.P2.PathObl
