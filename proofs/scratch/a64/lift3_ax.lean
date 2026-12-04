import Fl4ProofsA64.P3.Stage3DispTopA
import Fl4ProofsA64.P3.Stage3ReplyMidA
import Fl4ProofsA64.P3.Stage3TcbFlagsA
import Fl4ProofsA64.P3.Stage3ScYieldA
import Fl4ProofsA64.P3.Stage3ScYieldRqA
import Fl4ProofsA64.P3.Stage3ScYieldSwA
open Fl4ProofsA64.P3
#print axioms JStage3A.unbindNtfn_stepA
#print axioms JSyscallA.unbindNtfnA
#print axioms setMcp_invokeA
#print axioms JStage3A.setMcp_stepA
#print axioms JSyscallA.setMcpA
#print axioms tlsSpecSelfA
#print axioms JStage3A.setTlsSelf_stepA
#print axioms JSyscallA.setTlsSelfA
#print axioms TcbScopeA.sound
#print axioms JSyscallA.dispatchA
#print axioms Fl4ProofsA64.P3.Endp.EpStateRel.bindBound
#print axioms ntfnObj_frameHTBA
#print axioms JStage3A.bindNtfn_stepA
#print axioms JSyscallA.bindNtfnA
#print axioms JStage3A.of_plainTcbA
#print axioms JStage3A.setTls_stepA
#print axioms JSyscallA.setTlsA
#print axioms JStage3A.pacKeys_stepA
#print axioms JSyscallA.setPacKeysA
#print axioms resumeRunnable_specA
#print axioms JSyscallA.resumeRunnableA
#print axioms scNtfnLink_refKA
#print axioms SchedValidA.refKA
#print axioms JStage3A.scNtfnLink_stepA
#print axioms JSyscallA.scLinkEntryA
#print axioms JSyscallA.scBindNtfnA
#print axioms JSyscallA.scUnbindNtfnA
#print axioms ScScopeA.sound
#print axioms fpuFromFrame_eqA
#print axioms fpuWriteSpecA
#print axioms tcb.copy_words_loop.rfA
#print axioms JStage3A.fpuWrite_stepA
#print axioms JSyscallA.writeFpuA
#print axioms IpcKeepA.transA
#print axioms JStage3A.replyOneMidA
#print axioms scConsumed_refKA
#print axioms JSyscallA.scConsumedA
#print axioms ScScopeA.sound
#print axioms JSyscallA.dispatchA
#print axioms setFlags_specA
#print axioms flagReply_reply1A
#print axioms JSyscallA.setFlagsA
#print axioms JSyscallA.scStallA
#print axioms JSyscallA.restartCurEqA
#print axioms JSyscallA.consumedReplyA
#print axioms scDecodeYield_eqA
#print axioms JSyscallA.scYieldReplyA
#print axioms tlsSpecSelfA
#print axioms JStage3A.setTlsSelf_stepA
#print axioms JSyscallA.setTlsSelfA
#print axioms TcbScopeA.sound

#print axioms Fl4ProofsA64.P3.JSyscallA.scYieldRequeueA
#print axioms Fl4ProofsA64.P3.JSyscallA.consumedMidA
#print axioms Fl4ProofsA64.P3.JSyscallA.scYieldSwitchRecA
#print axioms Fl4ProofsA64.P3.LoopInvA.queueC
