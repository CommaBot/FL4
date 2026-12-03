import Fl4Proofs.P3.VmEntryS3ThrDisp
import Fl4Proofs.P3.VmEntryS3Dispatch
import Fl4Proofs.P3.VmEntryS3Untyped
import Fl4Proofs.P3.VmEntryS3Tdx
import Fl4Proofs.P3.VmEntryS3Pml4
import Fl4Proofs.P3.VmEntryS3FrameBatch
import Fl4Proofs.P3.VmEntryS3Frame
import Fl4Proofs.P3.VmEntryS3Tables
import Fl4Proofs.P3.VmEntryS3Thread
import Fl4Proofs.P3.VmEntryS3Sc
import Fl4Proofs.P3.VmEntryS3Domain
import Fl4Proofs.P3.VmEntryS3IoControl
import Fl4Proofs.P3.VmEntryS3SendF
import Fl4Proofs.P3.VmEntryS3ReplyArm
import Fl4Proofs.P3.VmEntryS3ReplyRecv
import Fl4Proofs.P3.VmEntryS3Irq
import Fl4Proofs.P3.VmEntryS3IrqCtl
import Fl4Proofs.P3.VmEntryS3AsidControl

/-!
The selected-cap dispatcher for the VM-aware Endpoint, Reply, IrqHandler, CNode, Untyped, Thread
(every label), ASID-pool, Notification, I/O-port and SchedControl routes, and
every PML4 label including FrameBatch on a mapped PML4, the ASID control cap (MakePool, both the clean and the dirty region) and the IRQ control cap
([J] `valid_irq_handlers`, [P] `ArchIrqRel` at the dispatch state).

[J] The existing current-thread, fault and retype premises are at the
reached dispatch state. [S] The K1 and K4 conditions refer to its
successful lookup. [P] The same per-operation platform agreements used
by their VM and native proofs.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open Classical fl4_core Fl4Proofs.P1 Vs Notif Endp Ipc Sched

noncomputable section

variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {MR : A → Fl4Spec.MachineState → Prop}

/-- The selected routes whose decoder uses the shared VM producers. -/
def SelectedVmDecoder (fp : Bool) (lbl : U64) : capability.Cap → Prop
  | .CNode .. | .Untyped .. | .AsidPool .. | .Notification .. | .IoPort ..
  | .SchedControl .. | .SchedContext .. | .TdxControl | .IoPortControl | .Domain
  | .Null | .Zombie .. | .Endpoint .. | .Reply .. | .IrqHandler .. | .IrqControl | .AsidControl => True
  | .Pml4 .. | .PageTable .. | .PageDirectory .. | .Pdpt .. => True
  | .Frame p sz rt d m ep asid va => NativeCap (.Frame p sz rt d m ep asid va)
  | .Thread .. => True
  | _ => False

set_option maxHeartbeats 8000000 in
/-- Compose the selected-cap leaves with the reads from this invocation. -/
theorem VmEptState.dispatchKnownSelected [PlainStore st]
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} [VxE Z] {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    (hRef : ArchRefines arI AR) (hVA : ZvVirtAgree arI)
    (hK : ARKeep arI AR) (hKDAR : MRKeepD arI AR) (hKD : MRKeepD arI MR)
    (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    (hAT : P0.ArchTotal arI) (hAM : ARMask arI AR) (hVal : PortInValAt arI a σ)
    (hM : MachPlat arI MR) (hPA : PPPlatA arI AR) (hT : TimeAgree arI)
    (hnd : Fl4Spec.numDomains = 1) (hmb : ∀ a', sporadic.min_budget arI a' ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hticks : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ a' v, arI.ticks_to_us a' v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hag : ∀ r, arI.virtualization a = ok r → r.val = Fl4Spec.virtKind.code)
    (hfan : Fl4Spec.retypeFanOutLimit = 256#64) (hrcb : Fl4Spec.resetChunkBits = 16)
    (hsg : SpecGlob σ) (hPorts : SpecIoPorts σ) (hVIH : SInvV.ValidIrqHandlers σ)
    (hAR : ArchIrqRel arI a σ) (hmv : MRV MR a σ) (hQ : ∀ e, EpQPre σ e)
    (hRd0 : σ.consumedTime = 0 → ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) →
      Fl4Spec.scActive y = true → Fl4Spec.refillReady σ.curTime (Fl4Spec.refillHd y) = true)
    (hnq : ∀ d prio, σ.curThread ∉ σ.readyQueues d prio)
    (hnf : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none)
    (hUZ : SInvR.G5.SpecUtZ σ) (hDF : SInvDV.DevRangeS σ) (hDP : SInvGp.GpmOutV σ) (hUt : SInvU.UtInv'' σ)
    {on rc : Fl4Spec.ObjRef → Bool} (hO : VmOrc st on rc s σ)
    {ct : U64} (hct : sched.cur_thread st s = ok ct) (hRun : ZvCtRun σ ct)
    (call blk don fp : Bool) (cptr : U64) (hCore : SelectedCoreScope (L.cpu s) (L.mem s) σ ct cptr) :
    VDispReachAtFor (L := L) arI AR MR (SelectedVmDecoder fp) on rc Z s a σ ct call blk don fp cptr := by
  intro info mi buf buffer r2 er args hinfo hmi hbuf hbufS hr2 her hmrs sl c ex exs hsl hc hcs hlook hr he hcRoute
  have B := J.1.1
  obtain ⟨hlbl, q⟩ := B.selectedDecode hct hinfo hmi hbuf hbufS hr2 her hmrs hsl hc hlook hr he
  have hcore : L.cpu s = Z.c := by
    obtain ⟨_, _, hC0, -⟩ := J.1.1.xtop.fin.1.1.1.lists
    exact hC0.cur
  rw [hcore] at hCore
  have hC := hCore sl c hlook hc
  rw [← hlbl]
  cases c <;> try exact hcRoute.elim
  case Null =>
    exact WP.spec_mono (J.selectedNullZombie q (Or.inl rfl) buffer on rc blk call don fp) fun _ h => Or.inl h
  case Zombie p zt n =>
    exact WP.spec_mono (J.selectedNullZombie q (Or.inr ⟨p, zt, n, rfl⟩) buffer on rc blk call don fp) fun _ h => Or.inl h
  case CNode p r gs g =>
    by_cases h : 25 ≤ info.label.val ∧ info.label.val ≤ 32
    · exact WP.spec_mono (J.selectedCNode hni hRef hVA hAT hKDAR hK hticks hnd hM.toC hKD hPA hAM hsg hmv
        hQ hRd0 hnq h q buffer on rc blk call don fp) fun _ post => Or.inl post
    · exact WP.spec_mono (J.selectedCNodeOutside h q buffer on rc blk call don fp) fun _ post => Or.inl post
  case Thread p =>
    cases fp
    · by_cases h : info.label = fl4_abi.label.TCBSetEPTRoot
      · rw [h]
        exact WP.spec_mono (J.selectedSetEpt hni hRef hVA q buffer on rc blk call don) fun _ post => Or.inl post
      · have hmrs' : Fl4Spec.getMrs (Z := Unit) ct.bv buffer mi σ =
            ({((args.map fun x => (⟨x⟩ : U64)).map UScalar.bv, σ)}, False) := by
          rw [show (args.map fun x => (⟨x⟩ : U64)).map UScalar.bv = args from zv_map_mk args]; exact hmrs
        have hA5 := (B.argsJ B.xferH.1 B.xferH.2.1 hct hinfo hmi hbuf hbufS hmrs').2.2
        exact J.selectedThreadS3 hni hRef hVA hK hKDAR hKD hAT hAM hM hPA hT hnd hmb hticks hsg hmv hRd0 hnq q
          hbuf (msgLen_le120 hinfo buf) buffer hA5 h on rc blk call don
    · exact WP.spec_mono (J.selectedThreadFirst q buffer on rc blk call don) fun _ post => Or.inl post
  case AsidPool p base =>
    exact WP.spec_mono (J.selectedAsidPool hni hRef hVA q buffer on rc blk call don fp) fun _ post => Or.inl post
  case Notification n badge send recv =>
    exact WP.spec_mono (J.selectedNotificationS3 hni hAT hVA hK hmb q buffer hO blk call don fp)
      fun _ post => Or.inl post.1
  case IoPort first last owner =>
    exact J.selectedIoPortS3 hni hRef hVA hAT hAM hVal q hRun buffer on rc blk call don fp
  case SchedControl cpu =>
    exact WP.spec_mono (J.selectedSchedControl hni hAT hK hT q hC buffer on rc blk call don fp) fun _ post => Or.inl post
  case SchedContext p sb =>
    exact J.selectedSchedContextS3 hni hAT hK hT hticks.1 (hticks.2 a) q buffer on rc blk call don fp
  case Domain =>
    exact WP.spec_mono (J.selectedDomainS3 hni hnd q buffer on rc blk call don fp) fun _ post => Or.inl post
  case IoPortControl =>
    exact WP.spec_mono (J.selectedIoPortControlS3 hni hsg hPorts q buffer on rc blk call don fp) fun _ post => Or.inl post
  case AsidControl =>
    exact WP.spec_mono (J.selectedAsidControlS3 hni q buffer on rc blk call don fp) fun _ post => Or.inl post
  case IrqControl =>
    exact WP.spec_mono (J.selectedIrqControlS3 hni hAM hsg hVIH hAR q buffer on rc blk call don fp)
      fun _ post => Or.inl post
  case TdxControl =>
    exact WP.spec_mono (J.selectedTdxS3 hni hAT hKDAR q buffer on rc blk call don fp)
      fun _ post => Or.inr post
  case Pml4 p mapped asid =>
    by_cases hb : info.label = fl4_abi.label.X86PML4FrameBatch
    · rw [hb]
      cases mapped
      · exact WP.spec_mono (J.selectedFrameBatchUnmappedS3 q buffer on rc blk call don fp) fun _ post => Or.inl post
      · exact J.selectedFrameBatchMappedS3 hni hRef hAT hKDAR hsg q hbuf hRun (msgLen_le120 hinfo buf)
          buffer on rc blk call don fp
    · exact WP.spec_mono (J.selectedNativePml4NonBatchS3 hni hRef hAT hb q buffer on rc blk call don fp)
        fun _ post => Or.inl post
  case PageTable p mp asid va =>
    exact WP.spec_mono (J.selectedNativePageTableS3 hni hRef q buffer on rc blk call don fp) fun _ post => Or.inl post
  case PageDirectory p mp asid va =>
    exact WP.spec_mono (J.selectedNativePageDirectoryS3 hni hRef q buffer on rc blk call don fp)
      fun _ post => Or.inl post
  case Pdpt p mp asid va =>
    exact WP.spec_mono (J.selectedNativePdptS3 hni hRef q buffer on rc blk call don fp) fun _ post => Or.inl post
  case Frame p sz rt d m ep asid va =>
    exact J.selectedFrameS3 hni hRef hVA q hcRoute hRun buffer on rc blk call don fp
  case Endpoint ep badge send recv g gr =>
    exact WP.spec_mono (J.selectedEndpointS3F hni hnq q buffer on rc blk call don fp hAT hnf) fun _ post => Or.inl post
  case Reply p g =>
    exact WP.spec_mono (J.selectedReplyS3 hni hAT hticks.1 hticks.2 hmb
      (runTmoP_recvV (L := L) (VX := V) (XX := X) (XL := XL) (AR := AR) arI Z hAT hticks.1 hticks.2)
      q buffer on rc blk call don fp) fun _ post => Or.inl post
  case IrqHandler irq =>
    have hN : ExtraNamed Z.th (L.mem s) ex := by
      obtain ⟨hcur, -⟩ := B.curEq hct
      have h := lookup_extra_named Z.th s σ B.xtop.rel.2.1.1 B.xtop.rel.2.1.2.1 (B.xtop.curTcb hcur).1 buf info
      rw [hr2, WP.spec_ok] at h
      exact h _ hr
    exact WP.spec_mono (J.selectedIrqHandlerS3 hni hAT hAM hM.toC hsg hmv hRd0 hnq q hN buffer on rc blk call don fp)
      fun _ post => Or.inl post
  case Untyped p sb fi dev =>
    exact WP.spec_mono (J.selectedUntyped hni hRef hVA hAT hag hCap q hC hfan (B.regionUnrefAt hni)
      (fun _ => B.utZeroOfSpec hUZ) (fun _ => B.utNodesOfJoint) (fun _ => B.devFreeOfSpec hDF)
      (fun _ => B.devGpmOfSpec hDP hUt) hK hnd hM hPA hrcb hRd0 hnq
      (B.vsReachSelected hni q.current q.absSlot q.capAt) hmv buffer on rc blk call don fp) fun _ post => Or.inl post

end

end Fl4Proofs.P3
