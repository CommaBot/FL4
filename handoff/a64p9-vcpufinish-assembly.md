# AcVcpuFinish: the assembly left for the L2/E3 executor

Branch `CommaBot/FL4:par/p4-d6-wip` @ `5c60d5b2f` (= `par/p4-int@9883d4022` + delta 6 + `AcVcpuView`, `AcVcpuFinish1..4`; A64
module builds green, 0 sorry). All files are `proofs/Fl4ProofsA64/P4/`.

## What is green (public names)
| file | lemma | statement (short) |
|---|---|---|
| `AcVcpuFinish1` | `completeTail_int` | tail of `fl4CompleteRun` (`setRunVcpu none`, `asUser` regs, `setMessageInfo`, `setThreadState running`) on a `runningVM` TCB of ANY label = one `tcbVcpuComplete` atom: `Integrity ∧ PasRefined` (`hm`, `hact`) |
| `AcVcpuFinish2` | `fl4ReadStateToFrame_memWin`, `runFrameCopy_vmInt` | the run-frame copy writes only `vmWin (p+offset)` ⊆ `vmRunBuffers σ ct`; `Integrity ∧ PasRefined ∧ heap unchanged` for non-subject `ct` (`FrameNoWrapA σ`) |
| `AcVcpuFinish3` | `extUpdate_int` | `fl4VcpuExtUpdate vc (runCaller := none)` of any-label VCPU: `Integrity ∧ PasRefined ∧ OnlyVcpus ∧ other objects unchanged` |
| `AcVcpuFinish4` | `Integrity.of_flushView`, **`fl4CompleteRun_vmInt`** | whole `fl4CompleteRun` of a non-subject `runningVM` thread |
| `AcVcpuView` | `HypView`, `FlushViewOk vc` (E2 proves S1) | `FlushViewOk vc := ∀ σ, σ.archState.armGicvcpuNumlistregs ≤ 2^64 → ∀ x ∈ (fl4VcpuFlush vc σ).1, FlushRel vc σ x.2 ∧ ∀ y, HypView σ x.2 y` |

`fl4CompleteRun_vmInt {σ} {ct vc} {t : Tcb} (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hnsub : aag.objAbs ct ≠ aag.subject)
(hp : PasRefined aag σ) (hk : σ.kheap ct = some (.tcb t)) (hst : t.tcbState = .ext .runningVM) (hr : t.tcbExt.tcbRunVcpu = some vc)
(hvk : ∃ v, σ.kheap vc = some (.archObj (.vcpu v))) (hW : FrameNoWrapA σ) (hn : σ.archState.armGicvcpuNumlistregs ≤ 2 ^ 64)
(FV : FlushViewOk vc) (stop w1 w2 w3) {x} (hx : x ∈ (fl4CompleteRun ct stop w1 w2 w3 σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2`.

## ① `fl4VcpuCheck` wrapper (≈ 80 lines) — new file `AcVcpuFinish5.lean`
```
theorem fl4VcpuCheck_vmInt  -- same parameters as above, minus hr/hvk/stop/…, plus the bound-notification facts
  (hbd : ∀ n, t.tcbBoundNotification = some n → ∃ nt, σ.kheap n = some (.notification nt) ∧ nt.ntfnBoundTcb ≠ none)
  (hrvk : ∀ vc, t.tcbExt.tcbRunVcpu = some vc → ∃ v, σ.kheap vc = some (.archObj (.vcpu v)))  (FV : ∀ vc, FlushViewOk vc)
  (hx : x ∈ (fl4VcpuCheck ct σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2
```
`fl4VcpuCheck t` = `getThreadState`; `when (st = runningVM)` ⇒ `getRunVcpu`; **none**: `asUser t (get ip; set faultRegister)` + `setThreadState t .running` ⇒ one `tcbVcpuComplete`
(copy `completeTail_net`'s `TailForm` chain: `TailForm.asUser` with `URO.getRegister.bind URO.setRegister`, `TailForm.setThreadState`; then the proof of
`completeTail_int` verbatim); **some**: `getTcbObjRef tcbBoundNotification`; `some n`: `getNotification`; `activeNtfn badge`: `setNotification n {ntfn with ntfnObj := .idleNtfn}`
= atom `IntegrityAtomic.ntfnActivateConsume x badge (hbd..) rfl hact` (use `Integrity.of_finObj` as in `AcFinReply.replyDrop_write`; `PasRefined.of_shrink` with
`ObjShrink (notification x) (notification x')`: `ntfnSc` unchanged) then `fl4CompleteRun ct .interrupt badge 0 0` = `fl4CompleteRun_vmInt` after
`Integrity.trans`; `FrameNoWrapA` must be re-proved after the notification write (caps unchanged: `capsOfState_updHeap` / the `cs` step of `PasRefined.of_shrink`;
a notification is neither TCB nor CNode so `HolderOkA` is unchanged). No `Inv0`.

## ② facts from `JStage3EntryA` (≈ 60 lines) — new file `AcVcpuFinishBridge.lean`, 0 new [J]
`FrameNoWrapA σ` (`AcFrameNoWrapS3b` already), `hbd` (bound symmetry: `FinK''`/`BR`/`ntfn` relation — check `AcFinLinks`/`AcInvQA.ofEntry`),
`hrvk` (`RunVcpuInv`/`vcSym2` on `JStage3A`; P3 `runVcpu : RunVcpuInv st Z.T s`), `numListRegs ≤ 2^64` (platform constant of `ArchTieA` / `A64Platform`; if none, a [P] with the E2 note in `AcVcpuView`).
Must be instantiable at `w1`.

## ③ glue (≈ 60 lines)
`fl4FinishAfterSchedule_iv'`: `fl4ActivateThread` part as `AcFinish.fl4ActivateThread_iv` (the yield half is S1b's), then `fl4VcpuCheck ct`: if `aag.objAbs ct = aag.subject` use `VK.check` (`AcVcpuCheck`, FinK world), else `fl4VcpuCheck_vmInt`. Drops `Inv0.runningVM` from `AcFinish.fl4VcpuCheck_iv`.
