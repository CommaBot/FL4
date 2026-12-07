# P4 confidentiality C3i, Step 0: `reads_respects` of CSpace lookups

Read-only sketch (no Lean). Branch `par/p6-conf-c3a`. Why this stage exists: `doIpcTransfer` with a receive buffer calls
`getReceiveSlots rcv (some rb)`, which reads the buffer words 125..127 (`loadCapTransfer`) and then runs
`lookupCap` → `lookupTargetSlot` → `getCap` (`Fl4SpecA64/CSpace.lean:212`). The same lookups sit in front of every syscall's
cap argument (C4), so they are a shared leaf, not part of the IPC buffer.

## 1. Statement shape

All lookups are `LFMonad`/`SEMonad` (`NonDetE`), i.e. `NonDet` over `Except`. The C1 two-run framework has `bindE` but states
`ReadsRespects` for `SMonad`. C3i needs one definition for the `Except` result:
`ReadsRespectsE aag l P m` := for two related runs, the *results* are related (`Except` constructor and payload equal, state
`ReadsEquiv`/`AffectsEquiv`), since every lookup keeps the state (`ro` lemmas exist: `roLookupSlot`, `roLookupCap`). Because
the lookups are read-only the target form is the **single-outcome equation** used in C3: in the two related states the lookup
returns the *same* `Except` value and leaves the state alone. That is stronger than l4v's `equiv_valid` and needs no relational
bind; the proof is by `ReadsEquiv`-equality of everything the lookup reads.

## 2. Induction (`resolveAddressBits'`, `CSpace.lean:122`)

Structural recursion on `p.2.length` (the spec's own `termination_by`). Per step the lookup reads: the CNode cap `p.1` (a value,
not read), then `getCap (oref, offset)` for the next cap. Claim, by strong induction on the bit list:

> `ResolveRd σ σ' (cap, bits)`: for a cnode cap `cap` whose object `oref` is **readable** (`aag.canRead oref`) and the slot
> contents along the path equal in `σ` and `σ'`, `resolveAddressBits' (cap, bits)` has the same single outcome in both.

Step: guard and depth checks are pure in `(cap, bits)`. `getCap (oref, offset)` is the same in both states because
`oref` is readable (`kheap_eq_of_obs`, then `capOf`/`tcbCnodeMap`/CNode slot). If the next cap is a cnode cap, its `oref'` must be
readable again: it is, by the `Control`/ownership argument below, so the induction hypothesis applies. The failing branch
(`radixBits + guard.length = 0` ⇒ `NonDet.fail`) is outside the relation, as in l4v.

## 3. Readability preconditions

l4v (`resolve_address_bits_reads_respects`) assumes `is_subject aag (obj_ref_of cap)` for the starting cnode and gets it for
every later cnode from `pas_refined` (`cnode_cap_is_subject`: a cnode cap stored in a subject-owned cnode names a subject-owned
cnode, because `cap_auth_conferred (CNodeCap) = {Control}` and `Control` edges stay inside a label).
FL4 already has exactly this: `PasRefined.cnodeCap_owned` and the induction `resolveAddressBits'_owned`
(`AcIpcXfer.lean:668..`, `AcLookupS3b.lean:46 lookupSlotForThread_owned`, `AcCsDecodeInv.lean:90 lookupSlotForCnodeOp_owned'`).
So the preconditions are **`aag.objAbs thread = aag.subject`** (the looking-up thread is the subject's own, `hown`), and
`PasRefined`. Owned ⇒ readable (`SubjectReads.lrefl`). **No new policy fact.**

The one real case split is the receiver in `getReceiveSlots`: it need not be the subject's own thread.
* receiver observed (`canRead rcv ∨ canAffect l rcv`): then its TCB, hence its CSpace root, is equal; l4v assumes `is_subject` here
  and so do we (`hown`); an observed non-subject receiver is not covered (same as l4v).
* receiver unobserved: the slot list only feeds writes to unobserved objects, so no lookup `reads_respects` is needed
  (`write_unobs`). The IPC-buffer stage must therefore split on `hown` / unobserved and not assume `hown` globally.

## 4. Reuse points

* integrity lemmas above (`*_owned`): same induction skeleton, same `bindE_mem` unfolding, the ownership fact is the input;
* `EpCapPre.of_lookup` (E1, wave 2): E1 needs "the looked-up cap and slot are the same in two related states" for `Call`/`Send`
  cap arguments; it consumes the C3i outcome equation, so its statement should be fixed first (ask E1 for the exact form);
* C3 frame leaves: `kheap_eq_of_obs`, `ReadsRespects.of_outcome` (single-outcome interface), `ConfMem` (buffer reads equal when the
  buffer page is readable; page label = `objAbs` of the frame, `lookupIpcBuffer_recv` style lemma for the *read* direction).

## 5. Modules and estimate (raw lines, then ×1.6)

| Module | Content | raw | ×1.6 |
|---|---|---|---|
| `ConfLkpBase` | `ReadsRespectsE` or the equation form, `getCap`/`getsThe`/`getTcb` same in related states | 70 | 112 |
| `ConfResolve` | `resolveAddressBits'` induction | 150 | 240 |
| `ConfLkpThread` | `lookupSlotForThread`, `lookupCap`, `lookupCapAndSlot` | 70 | 112 |
| `ConfLkpCnodeOp` | `lookupSlotForCnodeOp`/`lookupTargetSlot`/source | 60 | 96 |
| `ConfRecvSlots` | `loadCapTransfer` (readable buffer), `getReceiveSlots` outcome | 100 | 160 |
| witnesses | resolve with two states differing in an unread CNode | 100 | 160 |
| **total** | | **550** | **880** |

880 is under the proposed cap 1000 and over the proposed stop 800; I would keep stop at 800 for the five proof modules (792) and
let the witnesses count against the cap only.

## 6. Risks

1. `NonDetE` bind unfolding (`bindE_mem`) has no single-outcome combinator in C3; `ConfLkpBase` must add one (`ofE_outcome`).
2. `resolveAddressBits'` is defined by well-founded recursion: an equation lemma may be needed (`unfold` fails on `termination_by`).
3. The CNode contents live in `kheap` as `.cnode` objects with a slot function; equality of a slot needs the object equal, which
   `kheap_eq_of_obs` gives only for readable CNodes; the ownership induction supplies that, so the ordering of the two inductions
   matters (one combined induction, not two).
