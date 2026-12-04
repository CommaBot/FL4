import Fl4Proofs.P3.VmDispX
import Fl4Proofs.P3.VmEntryS3TopS
import Fl4Proofs.P3.VmEntryS3Mid
import Fl4Proofs.P3.VmEntryS3Start
import Fl4Proofs.P3.VmEntryS3Orc
import Fl4Proofs.P3.VmEntryS3Yield
import Fl4Proofs.P3.VmEntryS3RecvEndpoint
import Fl4Proofs.P3.VmRecvLeaves
import Fl4Proofs.P3.VmRecvMidTop
import Fl4Proofs.P3.VmRecvS

/-!
P3 (line mmuAD, Stage 3, 3.5): **`dispatch_syscall` at the dispatch pair of the entry from the start record**
(`StartS3.dispatchS3`): `dispatchVRS` fed by
* `DispFactsS3` = `StartS3.dispFacts` (the spec-only transport of the start record),
* `hO` = `VmEptState.orcPre`,
* `hRecv` = `handleRecvReachedV` with `RecvSenderPrefixes` = `recvSenderPrefixes`,
* `hMid` = `StartS3.midProd` (the `VMidF` producer) then `handleRecvMidV` (resume / choose) or `handleRecvS`
  (pending switch, `VEAnyS` post),
* `hY` = `yieldArmV`.
No new premise.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open Classical fl4_core Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}

variable (arI AR)

variable (MR)

set_option maxHeartbeats 8000000 in
/-- **`dispatch_syscall` at the dispatch pair from the start record** (module docstring). -/
theorem StartS3.dispatchS3 [P1.PlainStore st] (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI)
    (hVA : ZvVirtAgree arI) (hSy : ZvSyncKeep arI AR) (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    (hKDAR : MRKeepD arI AR) (hKD : MRKeepD arI MR) (hRef : ArchRefines arI AR)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlat arI MR) (hMK : MRKeep arI MR)
    (hPA : PPPlatA arI AR) (hIA : IrqPlatA arI AR) (hT : TimeAgree arI)
    (hmrt : ∀ a : A, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hag : ∀ a, ∀ r, arI.virtualization a = ok r → r.val = Fl4Spec.virtKind.code)
    (hfan : Fl4Spec.retypeFanOutLimit = 256#64) (hrcb : Fl4Spec.resetChunkBits = 16)
    {on rc : Fl4Spec.ObjRef → Bool}
    {n : I64} {c : Fl4Spec.Syscall} {s s2 : S} {a a2 : A} {σ σb : Fl4Spec.State Unit}
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64}
    {D : Set U64}
    {Vb Xb : Set U64} {XLb : U64 → Nat} {Zb : XSets} [VxE Zb] {Hb : P1.Heap} {Csb Acb : Set U64}
    {Lstb : U64 → List U64} {Db : Set U64}
    (hon : on = v3OnCore st s) (hrc : rc = v3RemCur st s)
    (St : StartS3 (L := L) (st := st) (arI := arI) n s a σ)
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (Jb : VmEptState (L := L) arI Vb Xb XLb AR Zb Hb Csb Acb Lstb Db s2 a2 σb)
    (hKF : KFrontB (L := L) arI s a s2 a2) (hBA : BudgetAt σ σb true)
    (hMRb : MR a2 σb.machineState) (hVal : PortInValAt arI a2 σb)
    {ct : U64} (hct : sched.cur_thread st s2 = ok ct) (hRun : ZvCtRun σb ct) (hn : NativeSys n c) :
    syscall.dispatch_syscall st arI s2 a2 n ⦃ r => DispPostVES (L := L) arI AR on rc c σb r ⦄ := by
  subst hon hrc
  obtain ⟨x0, hk0, -⟩ := St.X.sb.1.2
  have hni : Entered σ := St.X.entered St.ct
  obtain ⟨-, ek, ect, -, -, eq⟩ := BudgetAt.shape27 hnd hk0 hBA
  have hnib : Entered σb := BudgetAt.entered hnd hk0 hni hBA
  obtain ⟨hvfh, hnf⟩ := SInvAll.sinvB_dispXV (x' := Notif.setReg x0 .faultIP (x0.tcbArch.tcbContext.userRegs .nextIP - 2))
    St.X.sb St.ct hk0 rfl rfl ek ect
  have hnqb : ∀ d p, σb.curThread ∉ σb.readyQueues d p := by rw [ect, eq]; exact St.X.ctQ
  have hvfhb : ∀ x', σb.kheap σb.curThread = some (.tcb x') →
      Fl4Spec.validFaultHandler x'.tcbFaultHandler := hvfh
  have F := St.dispFacts arI AR MR hnd J.1.1 Jb.1.1 hKF hBA hMRb
  refine Jb.dispatchVRS arI AR MR hARI hAT hVA hSy hCap hKDAR hKD hRef hnd hM hMK hPA hIA hT hmrt hmb hmax htu
    hag hfan hrcb hnib hVal F hct hRun hnqb hvfhb hn ?_ ?_ ?_ ?_
  · intro call bl don fp cptr _ y hy hyE s1 a1 hP
    exact Jb.orcPre hARI.toARKeep hAT hnd hM hPA F.orc call bl don fp cptr hy hyE hP
  · intro bl cr _
    refine VEAny_toS (Jb.handleRecvReachedV hAT hnib hct hnqb hvfhb bl cr ?_)
    intro e b sd g gr rc rc' _ _ _ _
    exact recvSenderPrefixes (arI := arI) (AR := AR) hAT hmax htu Hb Csb s2 a2 σb ct e b sd g gr bl rc rc'
  · intro rg sr cr hm cptr y hy hok s1 a1 hV
    obtain ⟨V', X', XL', Z', H', Cs', Ac', Lst', D', hvx, J'⟩ := hV
    haveI := hvx
    have hF := St.midProd hnd J.1.1 Jb.1.1 hBA cptr y hy hok
    obtain ⟨ct1, hct1, -⟩ := spec_exists (sched.cur_thread.spec' (L := L) s1)
    have hSnd : ∀ e b sd g gr rc rc',
        (∃ x, y.2.kheap e.bv = some (.endpoint x)) →
        ((rc = .Null ∧ rc' = .nullCap) ∨
          (CapRel rc rc' ∧ ∃ q g', rc = .Reply q g' ∧ ∃ x, y.2.kheap q.bv = some (.reply x))) →
        JHeld (L := L) Z'.th s1 (.Endpoint e b sd true g gr) →
        (∀ q g', rc = .Reply q g' → JHeld (L := L) Z'.th s1 rc) →
        RecvSenderPrefixes (L := L) arI AR H' Cs' s1 a1 y.2 ct1 e b sd g gr true rc rc' :=
      fun e b sd g gr rc rc' _ _ _ _ =>
        recvSenderPrefixes (arI := arI) (AR := AR) hAT hmax htu H' Cs' s1 a1 y.2 ct1 e b sd g gr true rc rc'
    cases hsa : y.2.schedulerAction with
    | resumeCurThread =>
      exact VEAny_toS (J'.handleRecvMidV hAT hmb hF (Or.inl hsa) hct1 true cr hSnd)
    | chooseNewThread =>
      exact VEAny_toS (J'.handleRecvMidV hAT hmb hF (Or.inr hsa) hct1 true cr hSnd)
    | switchThread u =>
      exact J'.handleRecvS hAT hF ⟨u, hsa⟩ hct1 true cr hSnd
  · intro hy
    exact VEAny_toS (yieldArmV hAT hnd hmrt hmb hni hk0 hBA (Jb.anyX arI))

end

end Fl4Proofs.P3
