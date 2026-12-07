# C3f Step-0: `reads_respects` of `doFaultTransfer` (and the fault branch of `doIpcTransfer`)

Status: design only, no Lean. Budget approved 500 / stop 400. Starts after the extra-cap witness (Lead, 2026-12-08).

## What the spec does (`Fl4SpecA64/Ipc.lean:doFaultTransfer`)
`threadGet tcbFault snd` (must be `some f`, else `fail`) → `makeFaultMsg f snd` → `setMrs rcv buf msg` → `setMessageInfo rcv ⟨sent,0,0,label⟩`
→ `asUser rcv (setRegister badge_register badge)`.

## Information flow
* Reads: the **sender's TCB** only (`makeFaultMsg` arms: `getRestartPC`, `mapM getRegister syscallMessage/exceptionMessage`, pure
  fault payloads; arch faults: restart PC + payload; VGIC/VPPI/VCPU: payload only). So both runs agree on the message iff the sender TCB
  is equal in both runs: **sender readable** (`canRead snd`; it is a TCB: `kheap_eq_of_obs`). Unlike `lookupExtraCaps` no CSpace walk, so a
  merely readable sender suffices (l4v `do_fault_transfer_reads_respects` assumes `is_subject sender`/`aag_can_read`).
* Writes: the **receiver's TCB** (registers, message info, badge) and, with a receive buffer, up to `msgMaxLength - 4` buffer words
  (`storeWordOffs`: needs `inUserFrame`, `machine` memory). Same shape as `copySt`/`bufStep` (`ConfTransferBuf`) with the message
  coming from `msg` instead of the sender's buffer: written values are equal in both runs, so memory words agree wherever written
  (`storeMem_agree`, `copyBufMemA_agree`-style on a list of `(addr, value)`).
* **Not covered (declared)**: the **timeout** fault (`schedContextUpdateConsumed sc` reads/writes the sender's SC: needs SC frame lemmas,
  `ConfSc`, and `tcbSchedContext` ownership; do with the donation line) — hypothesis `snd` has no SC or the fault is not a timeout.

## Plan (3 modules, ≈ 330 raw ≈ 400 estimated... target ≤ 400)
1. `ConfFaultMsg` (≈ 110): `asUser_read_eq` (an `asUser` of a read-only user monad on a TCB returns its value and leaves the state
   unchanged: `updK σ p (.tcb x) = σ` by `Function.update_eq_self`), then `makeFaultMsg_eq`: outcome of every non-timeout arm as a function
   of the sender TCB (`faultMsgOf f x : Data × List Data`) and `NdSim`-style equality `snd`-TCB equal ⇒ equal message.
2. `ConfSetMrs` (≈ 120): `setMrs_eq` explicit outcome (`setObject` of the receiver with `archTcbSetRegisters`, then `zipWithMx storeWordOffs`
   over the remaining words; reuse `storeWordOffs_eq`/`copyMrs_bufsA`-style rewriting), `setMrsSt`, and `setMrsSt_equiv`
   (`ReadsEquiv`/`AffectsEquiv` preserved: TCB write at owned receiver by `write_same`, memory by `AgreeOn`).
3. `ConfFaultTransfer` (≈ 100): `doFaultTransfer_eq` (single outcome given sender/receiver TCBs, buffer words in user frames) and
   `doFaultTransfer_reads_respects` by `ReadsRespects.of_outcome_unit`; then the `none`-fault/`some`-fault split of `doIpcTransfer` and
   the `reads_respects` of the whole `doIpcTransfer snd ep badge grant rcv` as one theorem by cases on the sender's fault (the
   no-fault branch is `doIpcTransfer_all_reads_respects`).

## Preconditions (named, tagged)
Receiver owned; sender readable; receive buffer facts as `BufRead`'s receiver half (alignment `hpal` [P], non-wrapping, readable —
here the receive buffer is only *written*, so readability is needed for the affects/observe case: the written words are observed when
`canRead a`); buffer words in a user frame (`inUserFrame`: the satisfiability open item, as `BufPre`).

## Risks
* `setMrs` loops over a `List.range'` with `zipWithMx`: needs an explicit-outcome induction like `loop_unwrap_eq`. Mitigation: state it
  for an arbitrary remaining list and index.
* VGIC maintenance with no index (`[-1]`): a payload constant, no flow issue; FL4 differs from seL4 there (see `EpFaultMoreA`); no
  effect here since the spec's value is a function of the sender TCB only.
* Fault arms read registers by `getRegister` (read-only): `asUser_read_eq` must hold for a general read-only `UserMonad`; if the generic
  statement is awkward (monad as `selectF`) do it per arm (5 arms).
