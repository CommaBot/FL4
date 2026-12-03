/-
Selected-cap VM decoder adapters for CNode, TCBSetEPTRoot, Untyped and EPT
ASID assignment. The front facts come from the successful paired reads and
the invocation's actual LookAt.

[J] CNode carries SpecGlob, current-SC readiness, queue exclusion, the
endpoint queue invariant and MRV at the reached state. Untyped uses the
existing retype invariants and the restart footprint at the selected slot.
[P] The existing per-leaf architecture, scheduling, machine and
configuration agreements. [S] The local-target condition for SetEPTRoot
and core zero for Untyped are checked only on their reached routes.
-/
import Fl4Proofs.P3.VmDispX
import Fl4Proofs.P3.VmKEntry
import Fl4Proofs.P3.VmEntryS3Oracle
import Fl4Proofs.P3.VmEntryS3Pool
import Fl4Proofs.P3.VmEntryS3ScCtl
import Fl4Proofs.P3.XTopJointVsCap
import Fl4Proofs.P3.FrontEndLabel
import Fl4Proofs.P1.LocalTimer

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Vs Notif Endp Ipc Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {MR : A → Fl4Spec.MachineState → Prop}
variable {Z : XSets} {H : P1.Heap} {Cs Ac D V X : Set U64} {Lst : U64 → List U64}
variable {XL : U64 → Nat} {s : S} {a : A} {σ : Fl4Spec.State Unit}

private abbrev selectedWords (args : List Fl4Spec.Data) : List U64 := args.map fun x => ⟨x⟩

/-- The selected CNode slot and the decoder reads at the matched prefix.
The spec label is normalized to the bitvector of the concrete label. -/
structure VSelectedDecode (st : machine.Store S) [P1.LawfulStore st] (Z : XSets) (s : S)
    (σ : Fl4Spec.State Unit) (ct cptr len buf : U64) (sl : Fl4Spec.CslotPtr)
    (cap : capability.Cap) (ex : Array obj.Slot 3#usize) (args : List Fl4Spec.Data)
    (exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) : Prop where
  current : sched.cur_thread st s = ok ct
  lookup : LookAt ct cptr σ sl cap
  slot : ∃ p, sl.1 = p.bv ∧ Z.th p = some (.cnode sl.2.length)
  capAt : Fl4Proofs.P3.capAt (P1.LawfulStore.mem st s) (cslotAddr sl) = ok cap
  extra : ExtraOK Z.th (P1.LawfulStore.mem st s) ex exs
  vargs : VArgs st s ct buf len args
  length : len.val = (selectedWords args).length
  words : ∀ (i : U64) x, (selectedWords args)[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x

/-- Project the successful front reads to the selected decoder arguments. -/
theorem JAtZB.selectedDecode
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {ct cptr : U64} (hct : sched.cur_thread st s = ok ct)
    {info : msginfo.MessageInfo} (hinfo : msg.msg_info st s ct = ok info)
    {mi : Fl4Spec.MessageInfo} (hmi : Fl4Spec.getMessageInfo (Z := Unit) ct.bv σ = ({(mi, σ)}, False))
    {buf : U64} (hbuf : msg.lookup_ipc_buffer st s false ct = ok buf)
    {buffer : Option Fl4Spec.ObjRef}
    (hbuffer : Fl4Spec.lookupIpcBuffer (Z := Unit) false ct.bv σ = ({(buffer, σ)}, False))
    {r2 : core.result.Result (Array obj.Slot 3#usize) error.Fault}
    (hr2 : ipc.lookup_extra_caps st s ct buf info = ok r2)
    {er : Except Fl4Spec.Fault (List (Fl4Spec.Cap × Fl4Spec.CslotPtr))}
    (her : (Fl4Spec.lookupExtraCaps (Z := Unit) ct.bv buffer mi).run σ = ({(er, σ)}, False))
    {args : List Fl4Spec.Data} (hmrs : Fl4Spec.getMrs (Z := Unit) ct.bv buffer mi σ = ({(args, σ)}, False))
    {sl : Fl4Spec.CslotPtr} {cap : capability.Cap} {ex : Array obj.Slot 3#usize}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (hslot : ∃ p, sl.1 = p.bv ∧ Z.th p = some (.cnode sl.2.length))
    (hcap : capAt (L.mem s) (cslotAddr sl) = ok cap)
    (hlook : LookAt ct cptr σ sl cap) (hEx : r2 = .Ok ex) (hExs : er = .ok exs) :
    info.label.bv = mi.miLabel ∧ VSelectedDecode st Z s σ ct cptr (msgLen info buf) buf sl cap ex args exs := by
  have hX := J.xferH
  obtain ⟨hlbl, hex⟩ := J.frontJ hX.1 hX.2.1 hct hinfo hmi hbuf hbuffer hr2 her
  have hmrs' : Fl4Spec.getMrs (Z := Unit) ct.bv buffer mi σ =
      ({((selectedWords args).map UScalar.bv, σ)}, False) := by
    rw [show (selectedWords args).map UScalar.bv = args from zv_map_mk args]
    exact hmrs
  obtain ⟨hlen, hwords, -⟩ := J.argsJ hX.1 hX.2.1 hct hinfo hmi hbuf hbuffer hmrs'
  exact ⟨hlbl, hct, hlook, hslot, hcap, hex ex exs hEx hExs, J.vargs hct hinfo hmi hbuf hbuffer hmrs,
    hlen, hwords⟩

/-- The selected slot is a typed CNode slot. -/
theorem VSelectedDecode.absSlot {ct cptr len buf : U64} {sl : Fl4Spec.CslotPtr}
    {c : capability.Cap} {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl c ex args exs) : AbsSlot Z.th sl := by
  obtain ⟨p, hp, hth⟩ := q.slot
  exact ⟨p, hp, Or.inl hth⟩

/-- The inherited core restrictions apply at the actual invoking slot.
[S] K1 is the selected SchedControl core. K4 is core zero for the selected
Untyped cap. `core` is the executing core. A TCB's stall identity uses the
local target from the matched scheduler relation. The cap `c` is the one FL4
decodes from `mem` at the looked-up slot: `LookAt` alone reads only
`absCap c`, which drops a SchedControl cap's core. -/
def SelectedCoreScope (core : U64) (mem : U64 → U64) (σ : Fl4Spec.State Unit) (ct cptr : U64) : Prop :=
  ∀ sl c, LookAt ct cptr σ sl c → capAt mem (cslotAddr sl) = ok c → match c with
    | .SchedControl cpu => cpu = core
    | .Untyped .. => core = 0#u64
    | _ => True

/-- The system calls that invoke a capability. -/
def InvokesCap (n : I64) : Prop :=
  n = fl4_abi.syscall.SysSend ∨ n = fl4_abi.syscall.SysNBSend ∨ n = fl4_abi.syscall.SysCall ∨
    n = fl4_abi.syscall.SysReplyRecv ∨ n = fl4_abi.syscall.SysNBSendRecv ∨ n = fl4_abi.syscall.SysNBSendWait

/-- The capability pointer `dispatch_syscall` invokes for system call `n`: the reply register for ReplyRecv and
NBSendWait, the destination register for NBSendRecv, the cap register otherwise. -/
def invokedCptr (st : machine.Store S) [P1.LawfulStore st] (s : S) (ct : U64) (n : I64) : U64 :=
  if n = fl4_abi.syscall.SysReplyRecv ∨ n = fl4_abi.syscall.SysNBSendWait then
    P1.LawfulStore.mem st s (regA ct layout.reg.REPLY)
  else if n = fl4_abi.syscall.SysNBSendRecv then
    P1.LawfulStore.mem st s (regA ct layout.reg.NBSEND_RECV_DEST)
  else P1.LawfulStore.mem st s (regA ct layout.reg.CAP)

/-- A TCB cap at the selected typed slot names a thread of this core's
scheduler relation. This is the concrete check used for the stall. -/
theorem JAtZB.selectedThreadLocal (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {ct cptr len buf p : U64} {sl : Fl4Spec.CslotPtr} {ex : Array obj.Slot 3#usize}
    {args : List Fl4Spec.Data} {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Thread p) ex args exs) :
    L.mem s (P1.affA p) = L.cpu s := by
  have ht : Z.th p = some .tcb := B.xtop.rel.2.1.2.1.abs q.absSlot q.capAt
  obtain ⟨_, _, hC, -⟩ := B.xtop.fin.1.1.1.lists
  exact (hC.aff p (B.thT p ht)).trans hC.cur.symm

/-- The EPT map label is selected independently of the frame's mapping bits.
An unmapped frame may satisfy `NativeCap` and still reach this decoder. -/
theorem VmEptState.selectedFrameMapEpt [P1.PlainStore st]
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR) (hVA : ZvVirtAgree arI)
    {ct cptr len buf ptr rights asid va : U64} {sz : capability.FrameSize} {dev m ep : Bool}
    {sl : Fl4Spec.CslotPtr} {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Frame ptr sz rights dev m ep asid va) ex args exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a fl4_abi.label.X86PageMapEPT len (cslotAddr sl)
      (.Frame ptr sz rights dev m ep asid va) blk call don fp buf ex ⦃ res =>
        VDispPostVEX (L := L) arI AR MR on rc σ blk call don
          (specDecV fp fl4_abi.label.X86PageMapEPT.bv args (Fl4Spec.toBl cptr.bv) sl
            (.Frame ptr sz rights dev m ep asid va) exs buffer) s res ⦄ := by
  have hB := J.1.1
  have hd := VmEptState.decodeDispX arI (MR := MR) hRef hVA J hni on rc
  have hct : ct = L.curW s := ok_inj (q.current.symm.trans (cur_thread_eq (L := L) s))
  have hV : VArgs st s (L.curW s) buf len args := hct ▸ q.vargs
  obtain ⟨pc, hp, hpc⟩ := q.slot
  rcases sl with ⟨sp, idx⟩
  dsimp only at hp hpc
  subst sp
  exact hd.frameEpt zv_frameEptLbl blk call don fp buf ex hpc rfl q.capAt args hV exs
    (ExtraOK.relS hB.xtop.rel.1 q.extra) fp (Fl4Spec.toBl cptr.bv) buffer

/-- Send through the cap selected by the invocation lookup. The signal
uses the VM-aware handler at the matched post-Restart read point.
[J] The caller is entered. [P] Architecture and minimum budget agreement. -/
theorem VmEptState.selectedNotificationS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hAK : ARKeep arI AR)
    (hmb : ∀ a0, sporadic.min_budget arI a0 ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    {ct cptr len buf lbl n badge : U64} {send recv : Bool} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Notification n badge send recv) ex args exs)
    (buffer : Option Fl4Spec.ObjRef) {on rc : Fl4Spec.ObjRef → Bool}
    (hO : VmOrc st on rc s σ) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl)
      (.Notification n badge send recv) blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Notification n badge send recv) exs buffer) s res ∧
      (res.1 = .Ok () → ∃ s1 σ1,
        sched.set_thread_state st s ct sched.TS_RESTART = ok s1 ∧
        Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
        VmOrc st on rc s1 σ1) ⦄ := by
  rw [syscall.decode_invocation, q.current, bind_ok]
  cases send
  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨Or.inl ⟨_, rfl, rfl, ⟨.invalidCapability 0, ?_, Or.inr ⟨0#u64, rfl, rfl⟩⟩, J.anyX arI⟩,
      fun he => by cases he⟩
    exact run_liftME_err (specDec_notification fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl n badge false recv exs buffer σ)
  simp only [↓reduceIte]
  have B := J.1.1
  have hn := (B.slotN q.absSlot q.capAt).1
  obtain ⟨_, x, hk, hr⟩ := B.curRunnable hni q.current
  obtain ⟨s1, σ1, hst, _, hRestart, _, _, _, B1, F1⟩ := B.restartRunJ q.current hk hr
  rw [hRestart, bind_ok]
  have J1 := J.ofNat (V' := Z.vs) B1 F1
  have hO1 := B.vmOrcAcross B1 hO F1.fk.1.2.2.1
  refine WP.spec_bind (J1.signalVFk hAT hVA hAK hmb hn badge hO1) ?_
  rintro ⟨s2, a2⟩ ⟨σ2, _, _, _, hsig, _, J2, _⟩
  apply (WP.spec_ok _).2
  refine ⟨Or.inr ⟨.base (.invokeNotification n.bv badge.bv), ?_, σ1, hst,
    (.ok [], σ2), ?_, Or.inl ⟨rfl, rfl, J2.anyX arI⟩⟩, fun _ => ⟨s1, σ1, rfl, hst, hO1⟩⟩
  · have hd := specDec_notification fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl n badge true recv exs buffer σ
    exact (DecOut.of_eq hd).liftME
  · apply perfNil_ok
    unfold Fl4Spec.withoutPreemption
    exact mem_liftE (x := ((), σ2)) (by rw [hsig]; exact Set.mem_singleton _)

/-- The selected I/O decoder supports both the unowned and VCPU-owned
forms of an I/O-port cap and preserves its decoder reply. -/
theorem VmEptState.selectedIoPortS3 [P1.PlainStore st]
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR) (hVA : ZvVirtAgree arI)
    (hAT : P0.ArchTotal arI) (hAM : ARMask arI AR) (hVal : PortInValAt arI a σ)
    {ct cptr len buf lbl first last owner : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.IoPort first last owner) ex args exs)
    (hRun : ZvCtRun σ ct) (buffer : Option Fl4Spec.ObjRef)
    (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl)
      (.IoPort first last owner) blk call don fp buf ex ⦃ res =>
      let m := specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.IoPort first last owner) exs buffer
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don m s res ∨
        VDispReplyVEX (L := L) arI (AR := AR) on rc σ blk call don m ct s res ⦄ := by
  have hd := VmEptState.decodeDispX arI (MR := MR) hRef hVA J hni on rc
  rw [← zv_map_mk args]
  exact hd.ioPort hAM hAT q.current hRun hVal (selectedWords args) q.length q.words sl q.absSlot
    (capV_of_capAt q.capAt) blk call don fp ex (Fl4Spec.toBl cptr.bv) exs buffer

/-- Null or zombie caps take the existing state-preserving error. -/
theorem VmEptState.selectedNullZombie
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct cptr len buf lbl : U64} {sl : Fl4Spec.CslotPtr} {c : capability.Cap}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl c ex args exs)
    (hCap : c = .Null ∨ ∃ p zt n, c = .Zombie p zt n)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) c blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl c exs buffer) s res ⦄ := by
  rcases hCap with rfl | ⟨p, zt, n, rfl⟩ <;>
    rw [syscall.decode_invocation, q.current, bind_ok, WP.spec_ok] <;>
    refine Or.inl ⟨_, rfl, rfl, ⟨.invalidCapability 0, ?_, Or.inr ⟨0#u64, rfl, rfl⟩⟩, J.anyX arI⟩ <;>
    unfold specDecV <;>
    rw [Fl4Spec.fl4DecodeInvocationV_base _ _ _ _ _ _ _ _ (by simp [absCap, Fl4Spec.VirtRoute])] <;>
    exact run_liftME_err (run_throwError _ σ)

set_option maxHeartbeats 4000000 in
/-- The selected CNode at labels 25–32, including the first-phase rejection.
The deletion and preemption path is the VM deletion chain.
[J] The exact CNode start invariants. [P] Per-leaf architecture and clock agreement. -/
theorem VmEptState.selectedCNode [P1.PlainStore st] [VxE Z]
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR) (hVA : ZvVirtAgree arI)
    (hAT : P0.ArchTotal arI) (hKDAR : MRKeepD arI AR) (hK : ARKeep arI AR)
    (hticks : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlatC arI MR) (hKD : MRKeepD arI MR)
    (hPA : PPPlatA arI AR) (hAM : ARMask arI AR)
    (hsg : SpecGlob σ) (hmv : MRV MR a σ) (hQ : ∀ e, EpQPre σ e)
    (hRd0 : σ.consumedTime = 0 → ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) →
      Fl4Spec.scActive y = true → Fl4Spec.refillReady σ.curTime (Fl4Spec.refillHd y) = true)
    (hnq : ∀ d prio, σ.curThread ∉ σ.readyQueues d prio)
    {ct cptr len buf lbl p r gs g : U64} (hrd : 25 ≤ lbl.val ∧ lbl.val ≤ 32)
    {sl : Fl4Spec.CslotPtr} {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.CNode p r gs g) ex args exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.CNode p r gs g) blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.CNode p r gs g) exs buffer) s res ⦄ := by
  have B := J.1.1
  have hd := VmEptState.decodeDispX arI (MR := MR) hRef hVA J hni on rc
  rw [← zv_map_mk args]
  exact hd.cnode ⟨L.total, hAT, hKDAR⟩ hK hticks hnd hM hKD hPA hAM hsg
    (B.ppr0_start arI hni hRd0 hnq) hmv hQ lbl hrd lbl.bv (cnode_in lbl hrd.1 hrd.2)
    len buf ct q.current (selectedWords args) q.length q.words sl q.absSlot p r gs g
    (capV_of_capAt q.capAt) ex (exAt ex 0) (exAt ex 1) (exAt_idx0 ex) (exAt_idx1 ex)
    exs (ExtraOK.rel2 B.xtop.rel.1 q.extra) blk call don fp (Fl4Spec.toBl cptr.bv) buffer

/-- Out-of-range CNode labels have a related error and keep the VM epoch.
On the first phase the generic invalid-capability error takes precedence. -/
theorem VmEptState.selectedCNodeOutside
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct cptr len buf lbl p r gs g : U64} (hrd : ¬ (25 ≤ lbl.val ∧ lbl.val ≤ 32))
    {sl : Fl4Spec.CslotPtr} {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.CNode p r gs g) ex args exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.CNode p r gs g) blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.CNode p r gs g) exs buffer) s res ⦄ := by
  unfold syscall.decode_invocation
  rw [q.current]; simp only [bind_ok]
  cases fp
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hdec := cnodeDec_out (cnode_out lbl hrd).1 args (absCap (.CNode p r gs g)) (exs.map Prod.fst)
    have hspec : (specDecV false lbl.bv args (Fl4Spec.toBl cptr.bv) sl
        (.CNode p r gs g) exs buffer).run σ = ({(.error .illegalOperation, σ)}, False) := by
      change (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeCNode
          (Fl4Spec.decodeCnodeInvocation lbl.bv args (absCap (.CNode p r gs g)) (exs.map Prod.fst)))).run σ = _
      rw [hdec]
      exact run_liftME_err (run_liftME_err (run_throwError _ σ))
    unfold cnode.decode
    by_cases hlo : lbl.val < 25
    · have h : lbl < fl4_abi.label.CNodeRevoke := by have := lbl_revoke_val; scalar_tac
      rw [if_pos h]
      simp only [error.illegal, bind_ok, WP.spec_ok]
      exact Or.inl ⟨_, rfl, rfl, ⟨_, hspec, Or.inl trivial⟩, J.anyX arI⟩
    · have hn : ¬ lbl < fl4_abi.label.CNodeRevoke := by have := lbl_revoke_val; scalar_tac
      have hh : lbl > fl4_abi.label.CNodeRotate := by have := lbl_rotate_val; scalar_tac
      rw [if_neg hn, if_pos hh]
      simp only [error.illegal, bind_ok, WP.spec_ok]
      exact Or.inl ⟨_, rfl, rfl, ⟨_, hspec, Or.inl trivial⟩, J.anyX arI⟩
  · simp only [↓reduceIte, WP.spec_ok]
    refine Or.inl ⟨_, rfl, rfl, ⟨.invalidCapability 0, ?_, Or.inr ⟨0#u64, rfl, rfl⟩⟩, J.anyX arI⟩
    change (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
      (Fl4Spec.NonDetE.throwError (Fl4Spec.SyscallError.invalidCapability 0))).run σ = _
    exact run_liftME_err (run_throwError _ σ)

/-- TCBSetEPTRoot in the second phase. [S] Only the selected target must be
local. The existing leaf covers malformed and missing extra caps. -/
theorem VmEptState.selectedSetEpt [P1.PlainStore st]
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR) (hVA : ZvVirtAgree arI)
    {ct cptr len buf p : U64}
    {sl : Fl4Spec.CslotPtr} {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Thread p) ex args exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don : Bool) :
    syscall.decode_invocation st arI s a fl4_abi.label.TCBSetEPTRoot len (cslotAddr sl) (.Thread p)
      blk call don false buf ex ⦃ res =>
        VDispPostVEX (L := L) arI AR MR on rc σ blk call don
          (specDecV false fl4_abi.label.TCBSetEPTRoot.bv args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer) s res ⦄ := by
  have B := J.1.1
  have hPl := B.xtop.rel.1
  have ht : Z.th p = some .tcb := B.xtop.rel.2.1.2.1.abs q.absSlot q.capAt
  have hstall := P1.stall_none (L := L) arI s a p (B.selectedThreadLocal q)
  have hlbl : Fl4Spec.dataToNat fl4_abi.label.TCBSetEPTRoot.bv = Fl4Spec.fl4SetEptRootLabel := by
    rw [dataToNat_bv, lbl_tcbSetEPTRoot_val]
    rfl
  have hd := VmEptState.decodeDispX arI (MR := MR) hRef hVA J hni on rc
  exact hd.setEpt len (cslotAddr sl) p blk call don buf ex hstall (exAt ex 0) (exAt_idx0 ex) exs
    (ExtraOK.relS hPl q.extra) fl4_abi.label.TCBSetEPTRoot.bv hlbl args (Fl4Spec.toBl cptr.bv) sl buffer
    ht q.absSlot.isSlot (capV_of_capAt q.capAt)

/-- A selected Thread cap is rejected in the first phase before the stall. -/
theorem VmEptState.selectedThreadFirst
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct cptr len buf lbl p : U64}
    {sl : Fl4Spec.CslotPtr} {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Thread p) ex args exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Thread p) blk call don true buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV true lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer) s res ⦄ := by
  unfold syscall.decode_invocation
  rw [q.current]
  simp only [bind_ok, ↓reduceIte, WP.spec_ok]
  refine Or.inl ⟨_, rfl, rfl, ⟨.invalidCapability 0, ?_, Or.inr ⟨0#u64, rfl, rfl⟩⟩, J.anyX arI⟩
  unfold specDecV
  rw [Fl4Spec.fl4DecodeInvocationV_base true lbl.bv args (Fl4Spec.toBl cptr.bv) sl
    (absCap (.Thread p)) exs buffer (by simp [absCap, Fl4Spec.VirtRoute])]
  change (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
    (Fl4Spec.NonDetE.throwError (Fl4Spec.SyscallError.invalidCapability 0))).run σ = _
  exact run_liftME_err (run_throwError _ σ)

set_option maxHeartbeats 4000000 in
/-- The selected Untyped decoder, including the non-retype label and error
arms. [S] Core zero is required only for this selected Untyped route.
[J] The region-read inputs refer to its actual cap range and restart state. -/
theorem VmEptState.selectedUntyped [P1.PlainStore st] [VxE Z]
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR) (hVA : ZvVirtAgree arI)
    (hAT : P0.ArchTotal arI) (hag : ∀ r, arI.virtualization a = ok r → r.val = Fl4Spec.virtKind.code)
    (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    {ct cptr lbl len buf p sb fi : U64} {dev : Bool} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Untyped p sb fi dev) ex args exs)
    (hc0 : Z.c = 0#u64) (hfan : Fl4Spec.retypeFanOutLimit = 256#64)
    (hRU : RegionUnrefAt (L := L) H Cs D s)
    (hUZ : dev = false → UtZero (L.mem s) Z.G σ)
    (hUN : dev = false → UtNodesJ (L.mem s) Z.G (L.ksb s))
    (hDF : dev = true → DevFreeT (L.mem s) Z.G σ)
    (hGP : dev = true → DevGpm (L.mem s) Z.G σ)
    (hAK : ARKeep arI AR) (hnd : Fl4Spec.numDomains = 1) (hMP : MachPlat arI MR) (hPA : PPPlatA arI AR)
    (hrcb : Fl4Spec.resetChunkBits = 16)
    (hRd0 : σ.consumedTime = 0 → ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) →
      Fl4Spec.scActive y = true → Fl4Spec.refillReady σ.curTime (Fl4Spec.refillHd y) = true)
    (hnq : ∀ d prio, σ.curThread ∉ σ.readyQueues d prio)
    (hVM : (∀ y, ¬ Mdb.Desc Z.G.par y (cslotAddr sl)) → ∀ s1,
      sched.set_thread_state st s ct sched.TS_RESTART = ok s1 →
      Vs.VsReachMiss p.val (p.val + 2 ^ sb.val) (L.mem s1) (L.ksb s1)
        (Vs.NeedR Z.th (L.mem s1) 5) (Vs.NeedR Z.th (L.mem s1) 4) (Vs.NeedR Z.th (L.mem s1) 3)
        (Vs.NeedR Z.th (L.mem s1) 2) (Vs.NeedR Z.th (L.mem s1) 1))
    (hmv : MRV MR a σ)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Untyped p sb fi dev) blk call don fp
      buf ex ⦃ res => VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Untyped p sb fi dev) exs buffer) s res ⦄ := by
  have B := J.1.1
  have hd := VmEptState.decodeDispX arI (MR := MR) hRef hVA J hni on rc
  obtain ⟨pc, hp, hpc⟩ := q.slot
  rcases sl with ⟨sp, idx⟩
  dsimp only at hp hpc
  subst sp
  rw [← zv_map_mk args]
  exact hd.ut hAT hag hCap lbl lbl.bv (genInvocationType_untyped_iff lbl)
    len buf ct q.current (selectedWords args) q.length q.words hpc rfl q.capAt ex (exAt ex 0) (exAt_idx0 ex)
    exs (ExtraOK.rel1 B.xtop.rel.1 q.extra) hfan hc0 B.carry.bufObj B.carry.archFit hRU hUZ hUN
    (fun _ => B.carry.devApart) hDF hGP hAK hnd hMP hPA hrcb hRd0 hnq hVM hmv.1 hmv.2.1 hmv.2.2
    blk call don fp (Fl4Spec.toBl cptr.bv) buffer

private theorem concreteExtraEptRoot
    {c : capability.Cap} {sl : Fl4Spec.CslotPtr} {rest : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (h : Fl4Spec.startsWithEptRoot ((absCap c, sl) :: rest) = true) :
    ∃ p asid va, c = .Ept p 0#u64 false asid va := by
  cases c <;> try (exact False.elim (Bool.noConfusion h))
  case Ept ptr level mapped asid va =>
    cases hl : level.val with
    | zero =>
      cases mapped
      · have hzero : level = 0#u64 := UScalar.eq_of_val_eq (by simpa using hl)
        exact ⟨ptr, asid, va, by rw [hzero]⟩
      · simp [absCap, Fl4Spec.startsWithEptRoot, hl] at h
    | succ n =>
      cases mapped <;> simp [absCap, Fl4Spec.startsWithEptRoot, hl] at h

/-- EPT assignment on the selected ASID pool. Read the actual first extra
cap through ExtraOK and select the EPT path by the extended spec's test. -/
theorem VmEptState.selectedEptAsidPool [P1.PlainStore st]
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR) (hVA : ZvVirtAgree arI)
    {ct cptr len buf p base : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.AsidPool p base) ex args exs)
    (hRoot : Fl4Spec.startsWithEptRoot exs = true)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a fl4_abi.label.X86ASIDPoolAssign len (cslotAddr sl) (.AsidPool p base)
      blk call don fp buf ex ⦃ res =>
        VDispPostVEX (L := L) arI AR MR on rc σ blk call don
          (specDecV fp fl4_abi.label.X86ASIDPoolAssign.bv args (Fl4Spec.toBl cptr.bv) sl
            (.AsidPool p base) exs buffer) s res ⦄ := by
  have hd := VmEptState.decodeDispX arI (MR := MR) hRef hVA J hni on rc
  rcases ExtraOK.poolExtra J.1.1.xtop.rel.1 q.extra with ⟨_, hex⟩ | ⟨pc, r, idx, cv, sc, rest, hpc, hidx, he, hc, hrel, hex⟩
  · rw [hex] at hRoot
    cases hRoot
  · rw [hex, ← hrel.2] at hRoot ⊢
    obtain ⟨ptr, asid, va, rfl⟩ := concreteExtraEptRoot hRoot
    exact hd.pool p base q.absSlot.isSlot q.capAt rfl len blk call don fp buf ex hpc hidx he hc args fp
      (Fl4Spec.toBl cptr.bv) sl rest buffer


/-- The ported ASID-pool assign accepts a first extra unmapped PML4. -/
def StartsWithPml4Root (exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) : Prop :=
  ∃ p sl rest, exs = (.archObjectCap (.pml4Cap p none), sl) :: rest

private theorem poolBaseDecode
    (lbl : Fl4Spec.Data) (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef)
    (sl : Fl4Spec.CslotPtr) (p base : U64) (exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr))
    (buf : Option Fl4Spec.ObjRef) (fp : Bool)
    (h : ¬ (Fl4Spec.invocationType lbl = .archInvocationLabel .x64ASIDPoolAssign ∧
      Fl4Spec.startsWithEptRoot exs = true)) :
    specDecV fp lbl args ci sl (.AsidPool p base) exs buf =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
          (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4ArchInvocation.spec
            (Fl4Spec.archDecodeInvocation (Z := Unit) lbl args ci sl (.asidPoolCap p.bv base.bv) exs))) := by
  unfold specDecV
  rw [Fl4Spec.fl4DecodeInvocationV_base fp lbl args ci sl
    (absCap (.AsidPool p base)) exs buf h] <;> rfl

/-- A wrong label on the selected ASID-pool cap is rejected before the extra cap read. -/
theorem VmEptState.selectedPoolIllegal
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct cptr lbl len buf p base : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.AsidPool p base) ex args exs)
    (hne : lbl ≠ fl4_abi.label.X86ASIDPoolAssign)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.AsidPool p base) blk call don fp
      buf ex ⦃ res => VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.AsidPool p base) exs buffer) s res ⦄ := by
  have hl := fun h => hne ((pool_label lbl).2 h)
  rw [poolBaseDecode _ _ _ _ _ _ _ _ _ (fun h => hl h.1)]
  unfold syscall.decode_invocation
  rw [q.current]; simp only [bind_ok]
  unfold vspace.decode
  rw [q.current]; simp only [bind_ok]
  have hb : (lbl != fl4_abi.label.X86ASIDPoolAssign) = true := by simpa using hne
  simp only [hb, ↓reduceIte, error.illegal, bind_ok, WP.spec_ok]
  exact Or.inl ⟨_, rfl, rfl, ⟨.illegalOperation,
    run_liftME_err (run_liftME_err (run_liftME_err (decodeAssign_illegal hl _ _ _ _ _ _ σ))),
    Or.inl trivial⟩, J.anyX arI⟩

private theorem badPoolExtra {c : capability.Cap} {x : U64}
    {ct p base len buf slot : U64} {ex : Array obj.Slot 3#usize} (call : Bool)
    (hct : sched.cur_thread st s = ok ct)
    (he : vspace.extra ex 0#usize = ok (some x))
    (hc : capAt (L.mem s) x = ok c)
    (hPml4 : ∀ ptr asid, c ≠ .Pml4 ptr false asid)
    (hEpt : ∀ ptr asid va, c ≠ .Ept ptr 0#u64 false asid va) :
    vspace.decode st arI s a fl4_abi.label.X86ASIDPoolAssign len slot (.AsidPool p base) call buf ex =
      ok (.Err (.Sys (.InvalidCapability 1#u64)), s, a) := by
  unfold vspace.decode
  rw [hct]; simp only [bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [he]; simp only [bind_ok]
  rw [slot_cap_eq, hc]; simp only [bind_ok]
  cases c <;> (try dsimp only) <;>
    try (simp only [error.invalid_cap, bind_ok])
  case Pml4 ptr mapped asid =>
    cases mapped
    · exact False.elim (hPml4 ptr asid rfl)
    · simp only [↓reduceIte, error.invalid_cap, bind_ok]
  case Ept ptr level mapped asid va =>
    by_cases h0 : level = 0#u64
    · subst level
      cases mapped
      · exact False.elim (hEpt ptr asid va rfl)
      · simp only [↓reduceIte]
        split <;> rfl
    · split
      · exact False.elim (h0 rfl)
      · rfl

/-- The selected ASID-pool assignment rejects a missing extra cap and a first
extra cap other than an unmapped PML4 or unmapped level-zero EPT root. -/
theorem VmEptState.selectedPoolBadExtra
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct cptr len buf p base : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.AsidPool p base) ex args exs)
    (hPml4 : ¬ StartsWithPml4Root exs) (hEpt : Fl4Spec.startsWithEptRoot exs = false)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a fl4_abi.label.X86ASIDPoolAssign len (cslotAddr sl) (.AsidPool p base)
      blk call don fp buf ex ⦃ res => VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp fl4_abi.label.X86ASIDPoolAssign.bv args (Fl4Spec.toBl cptr.bv) sl
          (.AsidPool p base) exs buffer) s res ⦄ := by
  have hl := (pool_label fl4_abi.label.X86ASIDPoolAssign).1 rfl
  rw [poolBaseDecode _ _ _ _ _ _ _ _ _ (fun h => by rw [hEpt] at h; cases h.2)]
  unfold syscall.decode_invocation
  rw [q.current]; simp only [bind_ok]
  rcases ExtraOK.poolExtra J.1.1.xtop.rel.1 q.extra with
    ⟨he, rfl⟩ | ⟨pc, r, idx, cv, sc, rest, hpc, hidx, he, hc, hrel, rfl⟩
  · unfold vspace.decode
    rw [q.current]; simp only [bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [he]; simp only [bind_ok, error.truncated, WP.spec_ok]
    exact Or.inl ⟨_, rfl, rfl, ⟨.truncatedMessage,
      run_liftME_err (run_liftME_err (run_liftME_err (decodeAssign_trunc hl _ _ _ _ _ σ))),
      Or.inl trivial⟩, J.anyX arI⟩
  have hbad : ∀ root, sc ≠ .archObjectCap (.pml4Cap root none) := by
    intro root heq
    exact hPml4 ⟨root, (pc.bv, idx), rest, by rw [heq]⟩
  have hPc : ∀ ptr asid, cv ≠ .Pml4 ptr false asid := by
    intro ptr asid h
    apply hbad ptr.bv
    rw [← hrel.2, h]
    rfl
  have hEc : ∀ ptr asid va, cv ≠ .Ept ptr 0#u64 false asid va := by
    intro ptr asid va h
    rw [← hrel.2, h] at hEpt
    cases hEpt
  rw [badPoolExtra call q.current he hc hPc hEc]
  rw [WP.spec_ok]
  exact Or.inl ⟨_, rfl, rfl, ⟨.invalidCapability 1,
    run_liftME_err (run_liftME_err (run_liftME_err (decodeAssign_bad hl _ _ _ _ _ hbad _ _ σ))),
    Or.inr ⟨1#u64, rfl, rfl⟩⟩, J.anyX arI⟩

/-- Native assignment reads the unmapped PML4 from the actual first extra
CNode slot selected by the paired front end. -/
theorem VmEptState.selectedNativeAsidPool
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) {ct cptr len buf p base : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.AsidPool p base) ex args exs)
    (hRoot : StartsWithPml4Root exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a fl4_abi.label.X86ASIDPoolAssign len (cslotAddr sl) (.AsidPool p base)
      blk call don fp buf ex ⦃ res =>
        VDispPostVEX (L := L) arI AR MR on rc σ blk call don
          (specDecV fp fl4_abi.label.X86ASIDPoolAssign.bv args (Fl4Spec.toBl cptr.bv) sl
            (.AsidPool p base) exs buffer) s res ⦄ := by
  rcases ExtraOK.poolExtra J.1.1.xtop.rel.1 q.extra with
    ⟨_, he⟩ | ⟨pc, r, idx, cv, sc, rest, hpc, hidx, he, hc, hrel, hEx⟩
  · rw [he] at hRoot
    obtain ⟨root, src, rest, h⟩ := hRoot
    cases h
  · obtain ⟨root, src, rest', h⟩ := hRoot
    have hhead := congrArg
      (fun l : List (Fl4Spec.Cap × Fl4Spec.CslotPtr) => l.head?.map Prod.fst) (hEx.symm.trans h)
    have hsc : sc = .archObjectCap (.pml4Cap root none) := Option.some.inj hhead
    have hP : ∃ ptr asid, cv = .Pml4 ptr false asid := by
      have e := hrel.2.trans hsc
      cases cv <;> try (simp [absCap] at e)
      case Pml4 ptr mapped asid =>
        cases mapped
        · exact ⟨ptr, asid, rfl⟩
        · simp [absCap] at e
    obtain ⟨ptr1, asid0, rfl⟩ := hP
    rw [hEx, ← hrel.2]
    exact J.nativePoolDecode arI hni p base q.absSlot.isSlot q.capAt len blk call don fp buf ex
      hpc hidx he hc args (Fl4Spec.toBl cptr.bv) sl rest buffer on rc


/-- Every ASID-pool decode at the selected cap, with the native and guest
routes distinguished by the actual first extra cap. -/
theorem VmEptState.selectedAsidPool [P1.PlainStore st]
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR) (hVA : ZvVirtAgree arI)
    {ct cptr lbl len buf p base : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.AsidPool p base) ex args exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.AsidPool p base) blk call don fp
      buf ex ⦃ res => VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.AsidPool p base) exs buffer) s res ⦄ := by
  by_cases hl : lbl = fl4_abi.label.X86ASIDPoolAssign
  · subst lbl
    cases hEpt : Fl4Spec.startsWithEptRoot exs
    · by_cases hPml4 : StartsWithPml4Root exs
      · exact J.selectedNativeAsidPool hni q hPml4 buffer on rc blk call don fp
      · exact J.selectedPoolBadExtra q hPml4 hEpt buffer on rc blk call don fp
    · exact J.selectedEptAsidPool hni hRef hVA q hEpt buffer on rc blk call don fp
  · exact J.selectedPoolIllegal q hl buffer on rc blk call don fp

/-- Configure the selected SchedControl cap using its actual first extra
cap and arguments. [S] K1 is required at this selected route. -/
theorem VmEptState.selectedSchedControl
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hAT : P0.ArchTotal arI) (hAK : ARKeep arI AR) (hT : TimeAgree arI)
    {ct cptr lbl cpu len buf : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.SchedControl cpu) ex args exs)
    (hcpu : cpu = Z.c)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.SchedControl cpu) blk call don fp
      buf ex ⦃ res => VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.SchedControl cpu) exs buffer) s res ⦄ :=
  J.schedControlDecode hni hAT hAK hT lbl cpu len (cslotAddr sl) buf ct hcpu q.current args
    (by simpa using q.length) q.words ex exs (ExtraOK.rel1 J.1.1.xtop.rel.1 q.extra)
    (Fl4Spec.toBl cptr.bv) sl buffer on rc blk call don fp

end

end

end Fl4Proofs.P3
