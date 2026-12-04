import Fl4Proofs.P3.VmEntryS3TopG

/-!
P3 (line mmuAD, Stage 3, 3.3): `VmEptState.dispatchVR`, `dispatch_syscall` at a dispatch state whose invocation
decode is the reached one (`handleInvocationReached`: the lookup is the real `LookAt` of the invoked slot;
`dispatchReached` + `dispatchKnownSelected` supply the decoder), instead of `KEntryArmsV.disp`.

* `DispFactsS3`: the dispatch-state facts `dispatchKnownSelected` reads, as one [J] record (the 3.4 start record
  transported to the budget state); `core` is the [S] `SelectedCoreScope`.
No existing statement changed. No new premise beyond the record.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open Classical fl4_core Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}

/-- **[J] The dispatch-state facts of the selected-cap dispatcher** (`dispatchKnownSelected`'s state hypotheses). -/
structure DispFactsS3 (arI : machine.Arch A) (MR : A → Fl4Spec.MachineState → Prop) (on rc : Fl4Spec.ObjRef → Bool)
    (n : I64) (s : S) (a : A) (σ : Fl4Spec.State Unit) : Prop where
  sg : SpecGlob σ
  ports : SpecIoPorts σ
  vih : SInvV.ValidIrqHandlers σ
  air : ArchIrqRel arI a σ
  mv : MRV MR a σ
  q : ∀ e, EpQPre σ e
  rd0 : σ.consumedTime = 0 → ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) →
    Fl4Spec.scActive y = true → Fl4Spec.refillReady σ.curTime (Fl4Spec.refillHd y) = true
  nf : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none
  uz : SInvR.G5.SpecUtZ σ
  df : SInvDV.DevRangeS σ
  dp : SInvGp.GpmOutV σ
  ut : SInvU.UtInv'' σ
  orc : VmOrc st on rc s σ
  /-- [S] the inherited core restrictions at the invoked cap: the executing core, the current thread and the
  capability pointer system call `n` invokes. -/
  core : InvokesCap n → ∀ ct, sched.cur_thread st s = ok ct →
    SelectedCoreScope (L.cpu s) (L.mem s) σ ct (invokedCptr st s ct n)

variable (arI AR MR)

set_option maxHeartbeats 8000000 in
/-- **`dispatch_syscall` at `VmEptState` with the reached decode** (module docstring). -/
theorem VmEptState.dispatchVR [P1.PlainStore st] (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI)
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
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} [VxE Z] {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64}
    {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    {n : I64} {c : Fl4Spec.Syscall}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    (hVal : PortInValAt arI a σ) (F : DispFactsS3 (st := st) arI MR on rc n s a σ)
    {ct : U64} (hct : sched.cur_thread st s = ok ct) (hRun : ZvCtRun σ ct)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (hn : NativeSys n c)
    (hO : ∀ (call bl don fp : Bool) (cptr : Fl4Spec.CapRef), InvArgs n c call bl don fp →
      ∀ y ∈ ((Fl4Spec.fl4HandleInvocationVF (Z := Unit) on rc true call bl don fp cptr).run σ).1, y.1 = .error () →
        ∀ (s1 : S) (a1 : A), (∃ (V X : Set U64) (XL : U64 → Nat), VmEptPre (L := L) arI V X XL AR MR s1 a1 y.2) →
          VmOrc st on rc s1 y.2)
    (hRecv : ∀ (bl cr : Bool), RecvSys n bl cr → syscall.handle_recv st arI s a bl cr ⦃ r =>
      ∃ z ∈ (Fl4Spec.handleRecv (Z := Unit) bl cr σ).1, VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄)
    (hMid : ∀ (rg : U64) (sr : Fl4Spec.Register) (cr : Bool), MidSysR n c rg sr cr → ∀ (cptr : Fl4Spec.CapRef),
      ∀ y ∈ ((Fl4Spec.fl4HandleInvocationVF (Z := Unit) on rc true false false true true cptr).run σ).1,
        y.1 = .ok () → ∀ (s1 : S) (a1 : A), VEAnyX (L := L) arI AR s1 a1 y.2 →
          syscall.handle_recv st arI s1 a1 true cr ⦃ r =>
            ∃ z ∈ (Fl4Spec.handleRecv (Z := Unit) true cr y.2).1, VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄)
    (hY : n = fl4_abi.syscall.SysYield → syscall.handle_yield st arI s a ⦃ r =>
      ∃ z ∈ (Fl4Spec.handleYield (Z := Unit) σ).1, VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄) :
    syscall.dispatch_syscall st arI s a n ⦃ r => DispPostVEX (L := L) arI AR on rc c σ r ⦄ := by
  refine J.dispatchVG hARI hAT hVA hnd hM hMK hPA hIA hmrt hmax htu hni hct hnq hvfh hn ?_ hO hRecv hMid hY
  intro call bl don fp cptr _ hic hcp
  refine J.handleInvocationReached hARI.toARKeep hAT hnd hM.toC hPA on rc hni hct hnq hvfh call bl don fp cptr ?_
  refine J.dispatchReached arI AR MR hni hRef hVA hARI.toARKeep hSy hCap hAT hARI.toMask hVal on rc hct hRun
    call bl don fp cptr ?_
  refine VDispReachAtFor.native_of_selected ?_
  exact J.dispatchKnownSelected hni hRef hVA hARI.toARKeep hKDAR hKD hCap hAT hARI.toMask hVal hM hPA hT hnd hmb
    ⟨hmax, htu⟩ (hag a) hfan hrcb F.sg F.ports F.vih F.air F.mv F.q F.rd0 hnq F.nf F.uz F.df F.dp F.ut F.orc hct hRun
    call bl don fp cptr (by rw [hcp]; exact F.core hic ct hct)

end

end Fl4Proofs.P3
