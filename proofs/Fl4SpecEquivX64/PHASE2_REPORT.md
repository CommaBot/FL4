# X64 MCS specification equivalence

The clean verification build compiled all 100 standalone Lean modules against
the pinned FL4 abstract specification. The warning gate passed, and all 1,043
manifest records use only subsets of `propext`, `Classical.choice`, and
`Quot.sound`. The committed exporter and emitter reproduced the 59 reference theories
and `L4vRefX64/Spec.lean` byte for byte from the pinned upstream inputs
and [the checked-in selection lists](tools/).

## Theorem and assumptions

`L4vRefX64/Equiv/Syscall.lean` contains `patched_callKernel_equiv`. It relates the explicitly patched X64 MCS Isabelle reference to the frozen base `Fl4Spec.callKernel` for all 11 syscall routes and all five non-syscall event constructors. `MRelStep` equates the failure indicators and gives both directions of result-set correspondence with related post-states. The proof composes the event handler, preemption, scheduling and activation. The invocation path includes capability and argument lookup, decode, execution, fault and error handling, and reply.

The theorem takes a related input pair and `CallKernelSafe`. The base carriers restrict the heap, capabilities, TCB states and EPT slot, guest mappings, ASID pool tags and CR3 PCID. They include `NoVirtObjects` and are transported between the models by `StateRel.baseCarriers_iff`. Continuation conditions apply to the results of concrete preceding runs. For example, syscall dispatch conditions follow successful timestamp collection and a true budget-restart result on both sides. Invocation guards follow successful capability lookup and argument reads, and performer guards apply after the reached transition to Restart. The patched decoder receives an explicit huge-page flag checked against the FL4 state at the reached decoder read. The postcondition is `StateRel`; admission to a subsequent kernel entry still requires its own `CallKernelSafe`.

`ConfigRel` matches the fixed Lean configuration to the PC99 reference. `OpaqueRel RestRel` relates the opaque time and interrupt oracles, machine operations and time constants. The concrete witnesses take those assumptions where needed and take related initial machine-rest values. Their deterministic state extensions are `Unit` with equality. Separately, `pc99Config_exists` constructs a configuration with 16 domains, reset chunk width 8 and retype fanout 256. This proves the model-level match. The equality for the fixed opaque `Fl4Spec.kernelConfig` remains a premise. The audited target is the per-core base abstract specification. The Rust implementation, the FL4 extension entry points and an end-to-end boot equivalence are outside this theorem’s scope.

## Successful executions

Both kernel-entry witnesses instantiate `patched_callKernel_equiv` directly. Each proves result membership and no failure on both sides and relates the resulting states.

| Witness in `Equiv/Witness.lean` | Checked execution |
| --- | --- |
| `liveOneTickInterruptWitness` | A masked interrupt passes through scheduling and activation, advances both oracle positions to 1, charges one tick, and reduces the domain countdown by one. |
| `liveNbWaitWitness` | A nonblocking wait consumes a notification, writes badge `0x62` and leaves the notification idle. |
| `liveScheduleWitness` | A direct successful scheduler execution from the state reached by the wait. |
| `livePageUnmapWitness`, `liveArchPageUnmapWitness` | The native frame performer and the architecture dispatcher clear a stale mapping cap after an absent ASID lookup. |
| `livePageTableUnmapWitness`, `livePageDirectoryUnmapWitness` | Each native unmap reads a populated cap with no installed mapping and writes back its unmapped form. |
| `liveInvokeIrqControlWitness`, `liveInvokeIrqHandlerWitness` | IRQ issue enters IRQSignal and inserts the cap. The set-handler invocation binds the reached notification. |
| `liveInvokeTcbInstallWitness` | The TCB installs a non-null notification fault-handler cap after concrete deletion and identity checks. |
| `liveMakeAsidPoolWitness` | The architecture dispatcher zeroes the backing page, updates the untyped parent, creates the pool, inserts its cap and sets ASID table slot 0 to `0x6000`. |
| `liveLinkedFaultReplyWitness` | The fault reply consumes the reply-object link, clears the caller’s fault and restarts the caller. |
| `liveSetCapWitness`, `liveCapInsertWitness` | Direct cap write and insertion reach the populated destination and related post-states. |

## Checked reference differences

The authorized X64 MCS Isabelle overlay makes the pinned upstream session
usable. Its typed export supplies the generated `Spec/` definitions. The
left side of `patched_callKernel_equiv` is `call_kernel_p` and its
hand-patched call tree, which propagates the named `Patched.lean` deltas.
There are 129 `_p` definitions in the suite, including 128 across 12
`Equiv/` modules and `free_asid_select_p` in `Patched.lean`. This total
includes factored helpers and specialized entry points. The
[patched-definition inventory](PATCHED_INVENTORY.md) maps each wrapper to
its generated original or containing operation and gives the reason for
the adaptation.

Lean checks the equivalence from this patched tree to frozen FL4 and the
point deltas listed below. Correspondence of the wrapper transcriptions
to the generated originals is checked by inspection and review and is part
of the trusted computing base. Per-wrapper Lean equality across that
boundary is outside the proof.

| Theorem | Checked boundary |
| --- | --- |
| `newContext_selectors_delta` | Initial CS/SS change from `0x2B/0x33` to `0x33/0x2B`. This was an accepted Phase 1 Bucket A finding. |
| `decodeObjectType_codes7to11_delta` | Codes 7–11 have no upstream architecture object and decode to the VCPU and four EPT table types in FL4. This was an accepted Phase 1 Bucket A finding. |
| `notificationBits_delta`, `objBitsApi_ntfn_delta`, `objSize_ntfn_delta` | Notification size changes from 5 to 6 bits, including the retype and CSpace entry points. |
| `asidWidths_delta`, `asidFreeIndex_delta` | The high ASID field widens from 3 to 11 bits and the total width from 12 to 20. If all eight upstream indices are occupied, index eight is free in the embedding and its base lies outside the common range. |
| `cr3Mask_preserved` | The CR3 address mask preserves the 12-bit PCID layout. |
| `tcbEptSlot_delta`, `finaliseTcbZombieSlots_delta` | The extra EPT slot is empty on the base carriers and final TCB cleanup returns six zombie slots instead of five. |
| `lookupIpcBuffer_slot_delta`, `makeArchFaultMsg_delta` | The IPC frame moves from slot four to slot two and the VMFault message label moves from five to six. |
| `ioPortOwner_delta` | The native upstream I/O cap embeds with an empty FL4 owner. |
| `invocationLabel_numbering_delta`, `cnodeRevoke_label_delta` | All 59 shared labels decode at their respective numeric ABIs. For example, CNodeRevoke moves from 18 to 25. |
| `hugePages_delta` | With 1 GiB support disabled, FL4 rejects the mapping before a slot read. Upstream can return a mapping when the PDPT lookup succeeds. |
| `endTimeslice_runningVM_delta` | Under the stated non-round-robin read and handler observations, upstream calls the timeout handler whereas an FL4 running VM takes the requeue or postpone path. |
| `compiledNumDomains_delta`, `maxPeriodUs_delta` | A one-domain configuration is incompatible with the PC99 relation. The reference fixes the period maximum at one hour and FL4 obtains it from its platform constant. |

See the [README](README.md) for the input pins, provenance, and verification commands.
