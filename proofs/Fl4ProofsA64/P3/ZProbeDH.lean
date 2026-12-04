import Fl4ProofsA64.P3.ReplyHookA
import Fl4ProofsA64.P3.DelRdThA
import Fl4ProofsA64.P3.DelClockA
import Fl4ProofsA64.P3.DelTimeSpecA
import Fl4ProofsA64.P3.DelPpLiftA
import Fl4ProofsA64.P3.DelPpA
import Fl4ProofsA64.P3.Stage3SchedOpsTA
import Fl4ProofsA64.P3.Stage3SchedWrNTA
import Fl4ProofsA64.P3.Stage3PreemptTA
import Fl4ProofsA64.P3.Stage3SchedWrTA
import Fl4ProofsA64.P3.DelStepAsmA
import Fl4ProofsA64.P3.DelBufKeepA
import Fl4ProofsA64.P3.DelCtOffA
import Fl4ProofsA64.P3.DelStepKeepA
import Fl4ProofsA64.P3.DelStepSpecA
import Fl4ProofsA64.P3.DelSwapMdbA
import Fl4ProofsA64.P3.DelRestoreA
import Fl4ProofsA64.P3.DelJ5StepA
import Fl4ProofsA64.P3.DelMdbLeafA
import Fl4ProofsA64.P3.DelCapKeepA
import Fl4ProofsA64.P3.DelPoolKeepA
import Fl4ProofsA64.P3.DelRootA
import Fl4ProofsA64.P3.FinHookRootA
import Fl4ProofsA64.P3.FinHookRootKA
import Fl4ProofsA64.P3.FinHookPoolA
import Fl4ProofsA64.P3.DelVsKeepA
import Fl4ProofsA64.P3.FinHookPtA
import Fl4ProofsA64.P3.FinHookFrameA
import Fl4ProofsA64.P3.DelUnmapSpecA
import Fl4ProofsA64.P3.Stage3VsWriteA
import Fl4ProofsA64.P3.DelRecA
import Fl4ProofsA64.P3.DelAsidSpecA
import Fl4ProofsA64.P3.DelAsidA
import Fl4ProofsA64.P3.DelAsidPoolA
import Fl4ProofsA64.P3.ReplyHookRecvArmA
import Fl4ProofsA64.P3.ReplyRemoveFootQA
open Fl4ProofsA64.P3
#print axioms finHookA_of_kinds
#print axioms delete_asid_jA
#print axioms atOffA
#print axioms VsRelA.of_clearA
#print axioms ExtVsRelA.of_clearA
#print axioms JAtZAX.of_tabClearA
#print axioms delPool_loopA
#print axioms delete_asid_pool_jA
#print axioms Fl4ProofsA64.P3.JStage3A.of_vsWrite
#print axioms Fl4ProofsA64.P3.VsSpecA.of_vmA
#print axioms Fl4ProofsA64.P3.vsW_pageA
#print axioms Fl4ProofsA64.P3.vsW_asidA
#print axioms Fl4ProofsA64.P3.vsW_asid_bufA
#print axioms Fl4ProofsA64.P3.unmapPage_vsA
#print axioms Fl4ProofsA64.P3.unmapPageTable_vsA
#print axioms Fl4ProofsA64.P3.JStage3TA.vsW_osKeepA
#print axioms Fl4ProofsA64.P3.JStage3TA.j5_vsWriteA
#print axioms Fl4ProofsA64.P1.W7.R.ST.SysL.ptW_noSymA
#print axioms Fl4ProofsA64.P3.delVs_zeroKeepA
#print axioms Fl4ProofsA64.P3.unmap_pt_leafA
#print axioms Fl4ProofsA64.P3.fl4FinaliseCap_pt_unpackA
#print axioms Fl4ProofsA64.P3.S1aR2.zeroedKeepA
#print axioms Fl4ProofsA64.P3.finHookPtA
#print axioms Fl4ProofsA64.P3.fl4FinaliseCap_frame_vcA
#print axioms Fl4ProofsA64.P3.unmap_frame_leafA
#print axioms Fl4ProofsA64.P3.s1aWordsKeptA
#print axioms Fl4ProofsA64.P3.finHookFrameA
#print axioms Fl4ProofsA64.P3.delVs_zeroKeepHwA
#print axioms Fl4ProofsA64.P3.JStage3TA.of_hwA
#print axioms Fl4ProofsA64.P3.poolZeroR2A
#print axioms Fl4ProofsA64.P3.VsSpecA.of_poolVmA
#print axioms Fl4ProofsA64.P3.ClrViewA.of_poolVmA
#print axioms Fl4ProofsA64.P3.delete_asid_recA
#print axioms Fl4ProofsA64.P3.poolZeroR2A
#print axioms Fl4ProofsA64.P3.finRoot_runA
#print axioms Fl4ProofsA64.P3.rootSplitA
#print axioms Fl4ProofsA64.P3.rootOrA
#print axioms Fl4ProofsA64.P3.finHookPml4A
#print axioms Fl4ProofsA64.P3.finHookHighA
#print axioms Fl4ProofsA64.P3.finHookEptA
#print axioms Fl4ProofsA64.P3.finHookPoolA
#print axioms Fl4ProofsA64.P3.delete_asid_pool_recA
#print axioms Fl4ProofsA64.P3.delTab_zeroKeepHwA
#print axioms Fl4ProofsA64.P3.J7LA.ofTabZA
#print axioms Fl4ProofsA64.P1.W7.R.ST.S1aR2.poolClearedA
#print axioms Fl4ProofsA64.P3.JStage3TA.mapJ7A
#print axioms Fl4ProofsA64.P3.rdXA_of_J7A
#print axioms Fl4ProofsA64.P3.pnFrameA
#print axioms Fl4ProofsA64.P3.pnPtA
#print axioms Fl4ProofsA64.P3.pnRootA
#print axioms Fl4ProofsA64.P3.J7R2xA.restoreA
#print axioms Fl4ProofsA64.P3.J7LA.restoreA
#print axioms Fl4ProofsA64.P3.JStage3A.toTA
#print axioms Fl4ProofsA64.P3.JStage3TA.toJA
#print axioms Fl4ProofsA64.P3.JEntA.toTA
#print axioms Fl4ProofsA64.P3.JStage3TA.of_vsWrite
#print axioms Fl4ProofsA64.P3.DStateA.ofTA

#print axioms JStage3TA.of_slotW
#print axioms capw_apartA
#print axioms SchedPageA.fromA
#print axioms BufOffA.fromA
#print axioms DeadA.backA
#print axioms SpecFreeA.heapFromA
#print axioms rdThA_of_ne
#print axioms finHookPoolA
#print axioms Fl4ProofsA64.P3.J7LA.swapA
#print axioms Fl4ProofsA64.P3.J7LA.zombieA
#print axioms Fl4ProofsA64.P3.J7LA.emptyA
#print axioms Fl4ProofsA64.P3.J5A.delSwapA
#print axioms Fl4ProofsA64.P3.J5A.emptyA
#print axioms Fl4ProofsA64.P3.J5A.zombieA
#print axioms Fl4ProofsA64.P3.empty_slot_mdbWA

#print axioms Fl4ProofsA64.P3.cdt_swap_mdbWA
#print axioms Fl4ProofsA64.P3.set_zombie_sA
#print axioms Fl4ProofsA64.P3.cap_swap_for_delete_hsA
#print axioms Fl4ProofsA64.P3.empty_slot_sA
#print axioms Fl4ProofsA64.P3.specFree_stepA
#print axioms Fl4ProofsA64.P3.nullOrig_swapA
#print axioms Fl4ProofsA64.P3.nullOrig_emptyA
#print axioms Fl4ProofsA64.P3.nullOrig_zombieA
#print axioms Fl4ProofsA64.P3.emptySlot_provA
#print axioms Fl4ProofsA64.P3.capSwapForDelete_provA
#print axioms Fl4ProofsA64.P3.UnmPtSpecA.stepA
#print axioms Fl4ProofsA64.P3.DeadExtA.stepA
#print axioms Fl4ProofsA64.P3.DeadExtA.emptyA
#print axioms Fl4ProofsA64.P3.zombieNoVcpu_keepA
#print axioms Fl4ProofsA64.P3.zombieNoVcpu_zombieA
#print axioms Fl4ProofsA64.P3.tcbFld_keptA
#print axioms Fl4ProofsA64.P3.bufHold_emptyA
#print axioms Fl4ProofsA64.P3.bufHold_swapA
#print axioms Fl4ProofsA64.P3.bufHold_zombieA
#print axioms Fl4ProofsA64.P3.base_not_bufSA
#print axioms Fl4ProofsA64.P3.BufNativeA.stepA
#print axioms Fl4ProofsA64.P3.BufCover.stepA
#print axioms Fl4ProofsA64.P3.ctOff_sameA
#print axioms Fl4ProofsA64.P3.ctOff_emptyA
#print axioms Fl4ProofsA64.P3.ctOff_swapA
#print axioms Fl4ProofsA64.P3.ctOff_zombieA
#print axioms Fl4ProofsA64.P3.offNode_homeA
#print axioms Fl4ProofsA64.P3.offNode_slotA
#print axioms Fl4ProofsA64.P3.offNode_contA
#print axioms Fl4ProofsA64.P3.sinv_zombieA
#print axioms Fl4ProofsA64.P3.cnode_not_tcbZombieA
#print axioms Fl4ProofsA64.P3.swapHyp_delA
#print axioms Fl4ProofsA64.P3.zombieHyp_delA
#print axioms Fl4ProofsA64.P3.emptyHyp_delA
#print axioms Fl4ProofsA64.P3.emptyDead_delA
#print axioms Fl4ProofsA64.P3.poolEm_ofA
#print axioms Fl4ProofsA64.P3.JStage3TA.of_schedWr
#print axioms Fl4ProofsA64.P3.JStage3TA.workUnitsA
#print axioms Fl4ProofsA64.P3.JStage3TA.timestampA
#print axioms Fl4ProofsA64.P3.JStage3TA.machineA
#print axioms Fl4ProofsA64.P3.JStage3TA.scActiveA
#print axioms Fl4ProofsA64.P3.JStage3TA.sufficientA
#print axioms Fl4ProofsA64.P3.Sched.preemption_point_actA
#print axioms Fl4ProofsA64.P3.DelXA.stepPpA
#print axioms Fl4ProofsA64.P3.delPp_hookA
#print axioms Fl4ProofsA64.P3.swapHyp_timeA
#print axioms Fl4ProofsA64.P3.zombieHyp_timeA
#print axioms Fl4ProofsA64.P3.emptyHyp_timeA
#print axioms Fl4ProofsA64.P3.rdTriv_timeA
#print axioms Fl4ProofsA64.P3.FinHookKA.timeA
#print axioms Fl4ProofsA64.P3.JStage3TA.mapARA
#print axioms Fl4ProofsA64.P3.DelXA.mapARA
#print axioms Fl4ProofsA64.P3.ArchKeepsA.andA
#print axioms Fl4ProofsA64.P3.fl4FinaliseCap_tmA
#print axioms Fl4ProofsA64.P3.finTimeSpec_vsA
#print axioms Fl4ProofsA64.P3.finHookFrameTA
#print axioms Fl4ProofsA64.P3.finHookPtTA
#print axioms Fl4ProofsA64.P3.finHookPml4TA
#print axioms Fl4ProofsA64.P3.finHookHighTA
#print axioms Fl4ProofsA64.P3.finHookEptTA
#print axioms Fl4ProofsA64.P3.finHookPoolTA
#print axioms Fl4ProofsA64.P3.rdThA_of_nonfinalA
#print axioms Fl4ProofsA64.P3.utVsZero_keepA
#print axioms Fl4ProofsA64.P3.utVsOk_zeroA
#print axioms Fl4ProofsA64.P3.JStage3TA.vsr_offPPWA
#print axioms Fl4ProofsA64.P3.JStage3TA.vsr_offCapWA
#print axioms Fl4ProofsA64.P3.DevUtOffA.fromA
#print axioms Fl4ProofsA64.P3.UtZombieA.ofSrcA
#print axioms Fl4ProofsA64.P3.swapHyp_delA
#print axioms Fl4ProofsA64.P3.zombieHyp_delA
#print axioms Fl4ProofsA64.P3.emptyHyp_delA
#print axioms Fl4ProofsA64.P3.JStage3TA.schedOpsA
#print axioms Fl4ProofsA64.P3.JStage3TA.schedOpsEA
#print axioms Fl4ProofsA64.P3.JStage3TA.schedFootEA
#print axioms Fl4ProofsA64.P3.JStage3TA.schedFootNA
#print axioms Fl4ProofsA64.P3.JStage3TA.of_schedWrX
#print axioms Fl4ProofsA64.P3.JStage3TA.of_schedWrN
#print axioms Fl4ProofsA64.P3.JStage3TA.replyCallerA
#print axioms Fl4ProofsA64.P3.Endp.cancel_ipc_recvF
#print axioms Fl4ProofsA64.P3.Endp.cancelRecv_specA
#print axioms Fl4ProofsA64.P3.JStage3TA.cancelRecv_blkA
#print axioms Fl4ProofsA64.P3.JStage3TA.replyRecv_recA
#print axioms Fl4ProofsA64.P3.JStage3TA.reply_offStacksA
#print axioms Fl4ProofsA64.P3.finHookReplyA_recvA
#print axioms Fl4ProofsA64.P3.Endp.reply_remove_footQA
#print axioms Fl4ProofsA64.P3.LoopInvA.heapD
#print axioms Fl4ProofsA64.P3.replyRemove_stepA
#print axioms Fl4ProofsA64.P3.JStage3TA.of_schedWrSX
#print axioms Fl4ProofsA64.P3.JStage3TA.of_schedWrSN
#print axioms Fl4ProofsA64.P3.Endp.reply_remove_relQA_sub
#print axioms Fl4ProofsA64.P3.JStage3TA.replyRemove_recA
#print axioms Fl4ProofsA64.P3.finHookReplyA_removeA
#print axioms Fl4ProofsA64.P3.finHookReplyA
