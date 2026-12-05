/-
P3 (AArch64, A64-P3 DelBodyA slice 1): **the spec finaliser's body frame, VCPU** (`finBodySpec_vcpuA`).

`fl4FinaliseCap (vcpuCap)` is `fl4VcpuEndRun` (when final) then `vcpuFinalise`. Every step but one is a `DlA` step
(current thread / SC, time fields, consumed time, release queue, scheduler action, TCB states and SC objects kept). The
exception is `fl4CompleteRun c`'s `setThreadState c Running`, where `c` was read as `runningVM`: `DcA` keeps only the
current thread's state, and `c` is not the current thread when that one is not in `runningVM` (the hook's `Pr`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3DelFinIpcA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64

noncomputable section

/-! ## Machine operations keeping `lastMachineTime` -/

/-- Every outcome of a machine operation keeps `lastMachineTime`. -/
def MlkA {α : Type} (mop : NonDet MachineState α) : Prop :=
  ∀ ms r, r ∈ (mop ms).1 → r.2.lastMachineTime = ms.lastMachineTime

theorem MlkA.ro {α : Type} {m : NonDet MachineState α} (h : ∀ ms r, r ∈ (m ms).1 → r.2 = ms) : MlkA m :=
  fun ms r hr => by rw [h ms r hr]

theorem MlkA.npure {α : Type} (a : α) : MlkA (NonDet.pure a : NonDet MachineState α) :=
  MlkA.ro fun _ _ h => by rw [Set.mem_singleton_iff.1 h]

theorem MlkA.pure {α : Type} (a : α) : MlkA (Pure.pure a : NonDet MachineState α) := MlkA.npure a

theorem MlkA.gets {α : Type} (f : MachineState → α) : MlkA (NonDet.gets f) :=
  MlkA.ro fun _ _ h => by rw [Set.mem_singleton_iff.1 h]

theorem MlkA.assert (P : Prop) : MlkA (NonDet.assert P : NonDet MachineState Unit) :=
  MlkA.ro fun _ _ h => by rw [h.2]

theorem MlkA.bind {α β : Type} {m : NonDet MachineState α} {f : α → NonDet MachineState β} (hm : MlkA m)
    (hf : ∀ a, MlkA (f a)) : MlkA (m >>= f) := fun ms r hr => by
  obtain ⟨x, hx, hr⟩ := hr
  exact (hf x.1 x.2 r hr).trans (hm ms x hx)

theorem MlkA.modify (f : MachineState → MachineState) (h : ∀ ms, (f ms).lastMachineTime = ms.lastMachineTime) :
    MlkA (NonDet.modify f) := fun ms r hr => by rw [Set.mem_singleton_iff.1 hr]; exact h ms

theorem MlkA.restLift {α : Type} (f : MachineRestMonad α) : MlkA (machineRestLift f) := by
  unfold machineRestLift
  refine MlkA.bind (MlkA.gets _) fun mr => MlkA.bind (MlkA.ro fun _ _ h => h.2) fun x => ?_
  obtain ⟨r, mr'⟩ := x
  exact MlkA.bind (MlkA.modify _ fun _ => rfl) fun _ => MlkA.pure _

theorem MlkA.lift (f : MachineRestMonad Unit) : MlkA (machineOpLift f) := MlkA.restLift _

macro "mlk" : tactic => `(tactic| repeat' first
  | exact MlkA.pure _ | exact MlkA.npure _ | exact MlkA.gets _ | exact MlkA.assert _ | exact MlkA.lift _
  | exact MlkA.modify _ (fun _ => rfl)
  | refine MlkA.bind ?_ (fun _ => ?_))

theorem NdDlA.machine {α : Type} {mop : NonDet MachineState α} (h : MlkA mop) :
    NdDlA (doMachineOp (Z := Unit) mop) := by
  intro σ r hr
  unfold doMachineOp at hr
  obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
  obtain rfl : a = (σ.machineState, σ) := ha
  obtain ⟨b, hb, hr⟩ := mem_bindA.1 hr
  obtain ⟨hm, e2⟩ := hb
  obtain ⟨⟨x, ms'⟩, s2⟩ := b
  dsimp only at hm e2 hr
  rw [e2] at hr
  obtain ⟨c, hc, hr⟩ := mem_bindA.1 hr
  obtain rfl : c = ((), { σ with machineState := ms' }) := hc
  have e : r = (x, { σ with machineState := ms' }) := hr
  rw [e]
  exact dlA_eqA rfl rfl (h _ _ hm) rfl rfl rfl rfl rfl rfl

theorem dsb_mlkA : MlkA dsb := MlkA.lift _
theorem isb_mlkA : MlkA isb := MlkA.lift _
theorem readVCPUHardwareReg_mlkA (r : VCPUReg) : MlkA (readVCPUHardwareReg r) := MlkA.gets _
theorem writeVCPUHardwareReg_mlkA (r : VCPUReg) (v : Fl4SpecA64.Word) : MlkA (writeVCPUHardwareReg r v) := by
  unfold writeVCPUHardwareReg; mlk
theorem setGicVcpuCtrlHcr_mlkA (w : Word32) : MlkA (setGicVcpuCtrlHcr w) := by unfold setGicVcpuCtrlHcr; mlk
theorem setSCTLR_mlkA (w : Fl4SpecA64.Word) : MlkA (setSCTLR w) := by unfold setSCTLR; mlk
theorem writeTCR_mlkA (w : Fl4SpecA64.Word) : MlkA (writeTCR w) := by unfold writeTCR; mlk
theorem setHCR_mlkA (w : Fl4SpecA64.Word) : MlkA (setHCR w) := MlkA.lift _
theorem enableFpuEL01_mlkA : MlkA enableFpuEL01 := by unfold enableFpuEL01; mlk
theorem checkExportArchTimer_mlkA : MlkA checkExportArchTimer := by unfold checkExportArchTimer; mlk
theorem maskInterrupt_mlkA (b : Bool) (i : Irq) : MlkA (Fl4SpecA64.maskInterrupt b i) := by
  unfold Fl4SpecA64.maskInterrupt; mlk
theorem getGicHcr_mlkA : MlkA getGicVcpuCtrlHcr := MlkA.gets _
theorem getGicVmcr_mlkA : MlkA getGicVcpuCtrlVmcr := MlkA.gets _
theorem getGicApr_mlkA : MlkA getGicVcpuCtrlApr := MlkA.gets _
theorem getGicLr_mlkA (n : Fl4SpecA64.Word) : MlkA (getGicVcpuCtrlLr n) := by unfold getGicVcpuCtrlLr; mlk
theorem storeWord_mlkA (p w : Fl4SpecA64.Word) : MlkA (storeWord p w) := by unfold storeWord; mlk

/-! ## State operations -/

theorem NdDlA.mapMx {α β : Type} {f : α → NonDet (State Unit) β} (h : ∀ a, NdDlA (f a)) :
    ∀ l : List α, NdDlA (NonDet.mapMx f l)
  | [] => NdDlA.npure _
  | a :: l => NdDlA.nbind (h a) fun _ => NdDlA.mapMx h l

theorem threadGet_dlA {α : Type} (f : Tcb → α) (t : ObjRef) : NdDlA (threadGet (Z := Unit) f t) := by
  unfold threadGet; dl_auto

theorem archThreadGet_dlA {α : Type} (f : ArchTcb → α) (t : ObjRef) : NdDlA (archThreadGet (Z := Unit) f t) := by
  unfold archThreadGet; dl_auto

/-- A TCB replaced by one with the same state. -/
theorem dlA_updTcbA {σ : State Unit} {p : ObjRef} {x x' : Tcb} (hx : σ.kheap p = some (.tcb x))
    (hs : x'.tcbState = x.tcbState) (hsc : x'.tcbSchedContext = x.tcbSchedContext)
    (hfl : x'.tcbFault = x.tcbFault) :
    DlA σ { σ with kheap := Function.update σ.kheap p (some (.tcb x')) } := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun q z hq => ?_, fun q z hq => ?_, fun q y k hq => ?_, fun q y k hq => ?_, id,
    CtScKA.ofUpd (o' := .tcb x') (p := p) rfl (fun z e _ => ⟨x, hx, Or.inl (KernelObject.tcb.inj e ▸ hsc)⟩)⟩
  · dsimp only at hq
    by_cases e : q = p
    · subst e; rw [Function.update_self] at hq
      exact ⟨x, hx, by rw [← KernelObject.tcb.inj (Option.some.inj hq)]; exact hs⟩
    · rw [Function.update_of_ne e] at hq; exact ⟨z, hq, rfl⟩
  · dsimp only at hq
    by_cases e : q = p
    · subst e; rw [Function.update_self] at hq
      exact ⟨x, hx, by rw [← KernelObject.tcb.inj (Option.some.inj hq)]; exact hfl⟩
    · rw [Function.update_of_ne e] at hq; exact ⟨z, hq, rfl⟩
  · dsimp only at hq
    by_cases e : q = p
    · subst e; rw [Function.update_self] at hq; cases hq
    · rw [Function.update_of_ne e] at hq; exact hq
  · dsimp only
    by_cases e : q = p
    · subst e; rw [hx] at hq; cases hq
    · rw [Function.update_of_ne e]; exact hq

theorem threadSet_dlA (f : Tcb → Tcb) (hf : ∀ x, (f x).tcbState = x.tcbState)
    (hsc : ∀ x, (f x).tcbSchedContext = x.tcbSchedContext) (hfl : ∀ x, (f x).tcbFault = x.tcbFault) (t : ObjRef) :
    NdDlA (threadSet (Z := Unit) f t) := fun σ r hr => by
  obtain ⟨x, hx, e⟩ := threadSet_memA f t hr
  rw [e]; exact dlA_updTcbA hx (hf x) (hsc x) (hfl x)

theorem asUser_dlA {α : Type} (t : ObjRef) (f : UserMonad α) : NdDlA (asUser (Z := Unit) t f) := by
  intro σ r hr
  obtain ⟨y1, hy1, hr⟩ := hr
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy1
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1'
    have e1 : y1 = (x, σ) := hy1'
    subst e1
    obtain ⟨y2, hy2, hr⟩ := hr
    have e2 : y2 = (archTcbContextGet x.tcbArch, σ) := hy2
    subst e2
    obtain ⟨⟨⟨a, uc'⟩, s3⟩, hy3, hr⟩ := hr
    have e3 : s3 = σ := hy3.2
    subst e3
    obtain ⟨y4, hy4, hr⟩ := hr
    have e4 : y4 = ({ x with tcbArch := archTcbContextSet uc' x.tcbArch }, s3) := hy4
    subst e4
    obtain ⟨y5, hy5, hr⟩ := hr
    obtain ⟨ko, hko, hr5⟩ := Sched.setObject_memA hy5
    have hx := Sched.getTcb_kheapA hg
    have e6 : r = (a, y5.2) := hr
    rw [e6, hr5]
    exact dlA_updTcbA hx rfl rfl rfl

theorem setMessageInfo_dlA (t : ObjRef) (i : MessageInfo) : NdDlA (setMessageInfo (Z := Unit) t i) := by
  unfold setMessageInfo; exact asUser_dlA _ _

theorem getVcpu_dlA (p : ObjRef) : NdDlA (getVcpu (Z := Unit) p) := by
  unfold getVcpu; exact NdDlA.getsMap _ _

theorem setVcpu_dlA (p : ObjRef) (v : Vcpu) : NdDlA (setVcpu (Z := Unit) p v) := by
  unfold setVcpu; exact setObject_dlA _ _ (fun _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ h => nomatch h)

macro "vc_auto" : tactic => `(tactic| repeat' first
  | exact NdDlA.pure _ | exact NdDlA.npure _ | exact NdDlA.gets _ | exact NdDlA.get | exact NdDlA.assert _
  | exact NdDlA.assertOpt _ | exact NdDlA.getsThe _ | exact NdDlA.getsMap _ _ | exact NdDlA.fail
  | exact getVcpu_dlA _ | exact setVcpu_dlA _ _ | exact threadGet_dlA _ _ | exact archThreadGet_dlA _ _
  | exact asUser_dlA _ _ | exact getCap_dlA _
  | exact NdDlA.machine dsb_mlkA | exact NdDlA.machine isb_mlkA
  | exact NdDlA.machine (readVCPUHardwareReg_mlkA _) | exact NdDlA.machine (writeVCPUHardwareReg_mlkA _ _)
  | exact NdDlA.machine getGicHcr_mlkA | exact NdDlA.machine getGicVmcr_mlkA | exact NdDlA.machine getGicApr_mlkA
  | exact NdDlA.machine (getGicLr_mlkA _) | exact NdDlA.machine checkExportArchTimer_mlkA
  | exact NdDlA.machine (maskInterrupt_mlkA _ _) | exact NdDlA.machine (storeWord_mlkA _ _)
  | exact NdDlA.modify (fun _ => dlA_eqA rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  | refine NdDlA.when ?_ | refine NdDlA.mapMx (fun _ => ?_) _ | refine NdDlA.mapM (fun _ => ?_) _
  | refine NdDlA.bind ?_ (fun _ => ?_) | refine NdDlA.nbind ?_ (fun _ => ?_)
  | dsimp only
  | split)

theorem vcpuUpdate_dlA (p : ObjRef) (f : Vcpu → Vcpu) : NdDlA (vcpuUpdate (Z := Unit) p f) := by
  unfold vcpuUpdate; vc_auto

theorem vgicUpdate_dlA (p : ObjRef) (f : GicVcpuInterface → GicVcpuInterface) :
    NdDlA (vgicUpdate (Z := Unit) p f) := by unfold vgicUpdate; exact vcpuUpdate_dlA _ _

theorem vgicUpdateLr_dlA (p : ObjRef) (i : Nat) (v : Virq) : NdDlA (vgicUpdateLr (Z := Unit) p i v) := by
  unfold vgicUpdateLr; exact vgicUpdate_dlA _ _

theorem vcpuSaveReg_dlA (p : ObjRef) (r : VCPUReg) : NdDlA (vcpuSaveReg (Z := Unit) p r) := by
  unfold vcpuSaveReg
  exact NdDlA.bind (NdDlA.machine (readVCPUHardwareReg_mlkA _)) fun _ => vcpuUpdate_dlA _ _

theorem vcpuSaveRegRange_dlA (p : ObjRef) (a b : VCPUReg) : NdDlA (vcpuSaveRegRange (Z := Unit) p a b) := by
  unfold vcpuSaveRegRange; exact NdDlA.mapMx (fun _ => vcpuSaveReg_dlA _ _) _

theorem disableVirtTimer_dlA (o : Option ObjRef) : NdDlA (disableVirtTimer (Z := Unit) o) := by
  unfold disableVirtTimer
  cases o with
  | none =>
    dsimp only
    vc_auto
  | some p =>
    dsimp only
    repeat' first
      | exact vcpuSaveReg_dlA _ _
      | exact NdDlA.machine (writeVCPUHardwareReg_mlkA _ _)
      | exact NdDlA.machine checkExportArchTimer_mlkA
      | exact NdDlA.pure _
      | refine NdDlA.bind ?_ (fun _ => ?_)

theorem vcpuDisable_dlA (o : Option ObjRef) : NdDlA (vcpuDisable (Z := Unit) o) := by
  have g : MlkA (do
      setGicVcpuCtrlHcr 0
      dsb
      setSCTLR sctlrDefault
      writeTCR tcrEL1Native
      setHCR hcrNative
      isb
      enableFpuEL01) :=
    MlkA.bind (setGicVcpuCtrlHcr_mlkA _) fun _ => MlkA.bind dsb_mlkA fun _ =>
      MlkA.bind (setSCTLR_mlkA _) fun _ => MlkA.bind (writeTCR_mlkA _) fun _ =>
        MlkA.bind (setHCR_mlkA _) fun _ => MlkA.bind isb_mlkA fun _ => enableFpuEL01_mlkA
  unfold vcpuDisable
  repeat' first
    | exact NdDlA.machine g | exact vcpuSaveReg_dlA _ _ | exact vgicUpdate_dlA _ _
    | exact disableVirtTimer_dlA _ | exact NdDlA.machine dsb_mlkA | exact NdDlA.machine getGicHcr_mlkA
    | exact NdDlA.machine (maskInterrupt_mlkA _ _) | exact NdDlA.pure _
    | refine NdDlA.bind ?_ (fun _ => ?_) | dsimp only | split

theorem vcpuInvalidateActive_dlA : NdDlA (vcpuInvalidateActive (Z := Unit)) := by
  unfold vcpuInvalidateActive
  repeat' first
    | exact vcpuDisable_dlA _ | exact NdDlA.gets _ | exact NdDlA.pure _
    | exact NdDlA.modify (fun _ => dlA_eqA rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    | refine NdDlA.bind ?_ (fun _ => ?_) | dsimp only | split

theorem vcpuSave_dlA (vb : Option (ObjRef × Bool)) : NdDlA (vcpuSave (Z := Unit) vb) := by
  unfold vcpuSave
  split
  · repeat' first
      | exact vcpuSaveReg_dlA _ _ | exact vgicUpdate_dlA _ _ | exact vgicUpdateLr_dlA _ _ _
      | exact vcpuSaveRegRange_dlA _ _ _ | exact disableVirtTimer_dlA _
      | exact NdDlA.machine dsb_mlkA | exact NdDlA.machine getGicHcr_mlkA | exact NdDlA.machine getGicVmcr_mlkA
      | exact NdDlA.machine getGicApr_mlkA | exact NdDlA.machine (getGicLr_mlkA _)
      | exact NdDlA.gets _ | exact NdDlA.pure _
      | refine NdDlA.mapM (fun _ => ?_) _ | refine NdDlA.when ?_
      | refine NdDlA.bind ?_ (fun _ => ?_) | dsimp only
  · exact NdDlA.fail

theorem vcpuFlush_dlA : NdDlA (vcpuFlush (Z := Unit)) := by
  unfold vcpuFlush
  exact NdDlA.bind (NdDlA.gets _) fun _ => NdDlA.when (NdDlA.bind (vcpuSave_dlA _) fun _ => vcpuInvalidateActive_dlA)

theorem fl4VcpuFlush_dlA (vc : ObjRef) : NdDlA (fl4VcpuFlush (Z := Unit) vc) := by
  unfold fl4VcpuFlush
  exact NdDlA.bind (NdDlA.gets _) fun _ => NdDlA.when vcpuFlush_dlA

theorem fl4VcpuExtUpdate_dlA (vc : ObjRef) (f : ExtVcpu → ExtVcpu) : NdDlA (fl4VcpuExtUpdate (Z := Unit) vc f) := by
  unfold fl4VcpuExtUpdate; vc_auto

theorem setRunVcpu_dlA (t : ObjRef) (v : Option ObjRef) : NdDlA (setRunVcpu (Z := Unit) t v) := by
  unfold setRunVcpu; exact threadSet_dlA (fun tcb => { tcb with tcbExt := { tcb.tcbExt with tcbRunVcpu := v } }) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) t

theorem getRunVcpu_dlA (t : ObjRef) : NdDlA (getRunVcpu (Z := Unit) t) := by
  unfold getRunVcpu; exact threadGet_dlA _ _

theorem fl4VcpuGet_dlA (vc : ObjRef) (i : Nat) : NdDlA (fl4VcpuGet (Z := Unit) vc i) := by
  unfold fl4VcpuGet; vc_auto

theorem storeWordOffs_dlA (p : ObjRef) (k : Nat) (w : Fl4SpecA64.Word) : NdDlA (storeWordOffs (Z := Unit) p k w) := by
  unfold storeWordOffs; vc_auto

theorem copyRegsToFrame_dlA (vc fr : ObjRef) (rs : List Nat) : NdDlA (copyRegsToFrame (Z := Unit) vc fr rs) := by
  unfold copyRegsToFrame
  exact NdDlA.mapMx (fun _ => NdDlA.bind (fl4VcpuGet_dlA _ _) fun _ => storeWordOffs_dlA _ _ _) _

theorem fl4ReadStateToFrame_dlA (vc fr : ObjRef) (m : Fl4SpecA64.Word) :
    NdDlA (fl4ReadStateToFrame (Z := Unit) vc fr m) := by
  unfold fl4ReadStateToFrame
  repeat' first
    | exact copyRegsToFrame_dlA _ _ _ | exact storeWordOffs_dlA _ _ _ | exact fl4VcpuGet_dlA _ _
    | exact getVcpu_dlA _ | exact asUser_dlA _ _ | exact NdDlA.pure _ | exact NdDlA.npure _
    | refine NdDlA.mapMx (fun _ => ?_) _ | refine NdDlA.when ?_
    | refine NdDlA.bind ?_ (fun _ => ?_) | dsimp only | split

/-! ## The end of a run -/

/-- **The VCPU body frame**: `DlA`, but only the current thread's state is kept. -/
structure DcA (σ σ' : State Unit) : Prop where
  cur : σ'.curThread = σ.curThread
  time : σ'.curTime = σ.curTime
  last : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime
  csc : σ'.curSc = σ.curSc
  cons : σ'.consumedTime = σ.consumedTime
  rel : σ'.releaseQueue = σ.releaseQueue
  act : σ'.schedulerAction = σ.schedulerAction
  ct : ∀ x', σ'.kheap σ.curThread = some (.tcb x') → ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧ x'.tcbState = x.tcbState
  sc : ∀ p y k, σ'.kheap p = some (.schedContext y k) → σ.kheap p = some (.schedContext y k)
  scf : ∀ p y k, σ.kheap p = some (.schedContext y k) → σ'.kheap p = some (.schedContext y k)
  off : CtOffA σ.curThread σ → CtOffA σ.curThread σ'
  ctSc : CtScKA σ.curThread σ σ'
  /-- (chg) no TCB enters the `released_ipc_queues` classes or an IPC queue. -/
  chT : ∀ p x', σ'.kheap p = some (.tcb x') → ∃ x, σ.kheap p = some (.tcb x) ∧
    (Sched.inClassRSc x'.tcbState x'.tcbFault → Sched.inClassRSc x.tcbState x.tcbFault) ∧
    (ipcQueuedThreadState x'.tcbState = true → ipcQueuedThreadState x.tcbState = true)

theorem DlA.toDc {σ σ' : State Unit} (h : DlA σ σ') : DcA σ σ' :=
  ⟨h.cur, h.time, h.last, h.csc, h.cons, h.rel, h.act, fun x hx => h.tcb _ x hx, h.sc, h.scf, h.off, h.ctSc,
    fun p x' hx' => (h.ch.tcb p x' hx')⟩

theorem DcA.trans {a b c : State Unit} (h1 : DcA a b) (h2 : DcA b c) : DcA a c :=
  ⟨h2.cur.trans h1.cur, h2.time.trans h1.time, h2.last.trans h1.last, h2.csc.trans h1.csc, h2.cons.trans h1.cons,
    h2.rel.trans h1.rel, h2.act.trans h1.act, fun x hx => by
      obtain ⟨y, hy, e⟩ := h2.ct x (by rw [h1.cur]; exact hx)
      rw [h1.cur] at hy
      obtain ⟨z, hz, f⟩ := h1.ct y hy
      exact ⟨z, hz, e.trans f⟩, fun p y k h => h1.sc p y k (h2.sc p y k h),
    fun p y k h => h2.scf p y k (h1.scf p y k h), CtOffA.trans h1.cur h1.off h2.off,
    h1.ctSc.trans (h1.cur ▸ h2.ctSc), fun p x hx => by
      obtain ⟨y, hy, c2, q2⟩ := h2.chT p x hx
      obtain ⟨z, hz, c1, q1⟩ := h1.chT p y hy
      exact ⟨z, hz, fun h => c1 (c2 h), fun h => q1 (q2 h)⟩⟩

/-- (chg) A `DcA` step keeps the current SC chargeable. -/
theorem DcA.ch {σ σ' : State Unit} (h : DcA σ σ') : ChKA σ σ' :=
  ⟨h.cur, h.csc, h.chT, fun y' n o hy ho => Or.inl ⟨y', n, h.sc _ _ _ hy, ho⟩⟩

/-- A `DcA` step is a `DelStepA` step. -/
theorem DcA.step {σ σ' : State Unit} (h : DcA σ σ') : DelStepCA σ σ' :=
  ⟨⟨h.cur, h.time, h.last, h.csc, h.cons, fun _ ht => h.rel ▸ ht,
    fun y' k hy => ⟨y', h.sc _ _ _ hy, Or.inl ⟨rfl, rfl, rfl⟩⟩, Or.inl h.act, fun _ x hx => h.ct x hx, h.off, h.ctSc⟩,
    h.ch⟩

/-- A thread not the current one is made `Running`. -/
theorem setRunning_dcA (c : ObjRef) {σ : State Unit} (hc : c ≠ σ.curThread)
    (hrv : ∀ x, σ.kheap c = some (.tcb x) → runnable x.tcbState = true) {r : Unit × State Unit}
    (hr : r ∈ (setThreadState (Z := Unit) c .running σ).1) : DcA σ r.2 := by
  unfold setThreadState at hr
  obtain ⟨a, ha, h2⟩ := mem_bindA.1 hr
  obtain ⟨x, hx, ea⟩ := threadSet_memA _ c ha
  unfold setThreadStateAct at h2
  obtain ⟨d, hd, h2⟩ := mem_bindA.1 h2
  obtain rfl : d = (a.2.curThread, a.2) := hd
  obtain ⟨e, he, h2⟩ := mem_bindA.1 h2
  obtain rfl : e = (a.2.schedulerAction, a.2) := he
  obtain ⟨f, hf, h2⟩ := mem_bindA.1 h2
  obtain rfl : f = (schedulable c a.2, a.2) := hf
  unfold NonDet.when at h2
  split at h2
  · rename_i h
    exact absurd (h.1.trans (by rw [ea])) hc
  · obtain rfl : r = ((), a.2) := h2
    show DcA σ a.2
    rw [ea]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun z hz => ?_, fun p y k hp => ?_, fun p y k hp => ?_, id,
      CtScKA.ofUpd (p := c) rfl (fun _ _ e => absurd e.symm hc), fun p x' hx' => ?_⟩
    · change Function.update σ.kheap c _ σ.curThread = _ at hz
      rw [Function.update_of_ne hc.symm] at hz
      exact ⟨z, hz, rfl⟩
    · change Function.update σ.kheap c _ p = _ at hp
      by_cases e : p = c
      · subst e; rw [Function.update_self] at hp; cases hp
      · rwa [Function.update_of_ne e] at hp
    · change Function.update σ.kheap c _ p = _
      by_cases e : p = c
      · subst e; rw [hx] at hp; cases hp
      · rwa [Function.update_of_ne e]
    · change Function.update σ.kheap c _ p = _ at hx'
      by_cases e : p = c
      · subst e; rw [Function.update_self] at hx'
        obtain rfl := KernelObject.tcb.inj (Option.some.inj hx')
        exact ⟨x, hx, fun _ => Or.inl (hrv x hx), fun q => absurd q (by simp [ipcQueuedThreadState])⟩
      · rw [Function.update_of_ne e] at hx'
        exact ⟨x', hx', id, id⟩

/-- `c` is not the current thread and is runnable. -/
def HcA (c : ObjRef) (σ : State Unit) : Prop :=
  c ≠ σ.curThread ∧ ∀ x, σ.kheap c = some (.tcb x) → runnable x.tcbState = true

theorem HcA.dl {c : ObjRef} {σ σ' : State Unit} (h : HcA c σ) (k : DlA σ σ') : HcA c σ' :=
  ⟨by rw [k.cur]; exact h.1, fun x hx => by
    obtain ⟨x0, hx0, es⟩ := k.tcb c x hx
    rw [es]; exact h.2 x0 hx0⟩

/-- A `DlA` computation before a `DcA` one that needs `c` not to be the current thread. -/
theorem dc_bindA {α β : Type} {c : ObjRef} {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β} (hm : NdDlA m)
    (hf : ∀ a (σ : State Unit), HcA c σ → ∀ r, r ∈ (f a σ).1 → DcA σ r.2)
    (σ : State Unit) (hc : HcA c σ) (r : β × State Unit) (hr : r ∈ ((m >>= f) σ).1) : DcA σ r.2 := by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have k := hm σ x hx
  exact k.toDc.trans (hf x.1 x.2 (hc.dl k) r hr)

theorem fl4CompleteRun_dcA (c : ObjRef) (stop : RunStop) (w1 w2 w3 : Fl4SpecA64.Word) (σ : State Unit)
    (hc : HcA c σ) (r : Unit × State Unit) (hr : r ∈ (fl4CompleteRun (Z := Unit) c stop w1 w2 w3 σ).1) :
    DcA σ r.2 := by
  unfold fl4CompleteRun at hr
  refine dc_bindA (getRunVcpu_dlA _) (fun o σ hc r hr => ?_) σ hc r hr
  cases o with
  | none => exact (NdDlA.pure () σ r hr).toDc
  | some vc =>
    dsimp only at hr
    refine dc_bindA (fl4VcpuFlush_dlA _) (fun _ σ hc r hr => ?_) σ hc r hr
    refine dc_bindA (getVcpu_dlA _) (fun v σ hc r hr => ?_) σ hc r hr
    refine dc_bindA ?_ (fun _ σ hc r hr => ?_) σ hc r hr
    · refine NdDlA.when (NdDlA.bind (getCap_dlA _) fun buf => ?_)
      split
      · exact NdDlA.when (fl4ReadStateToFrame_dlA _ _ _)
      · exact NdDlA.pure _
    refine dc_bindA (fl4VcpuExtUpdate_dlA _ _) (fun _ σ hc r hr => ?_) σ hc r hr
    refine dc_bindA (setRunVcpu_dlA _ _) (fun _ σ hc r hr => ?_) σ hc r hr
    refine dc_bindA (asUser_dlA _ _) (fun _ σ hc r hr => ?_) σ hc r hr
    refine dc_bindA (asUser_dlA _ _) (fun _ σ hc r hr => ?_) σ hc r hr
    refine dc_bindA (setMessageInfo_dlA _ _) (fun _ σ hc r hr => ?_) σ hc r hr
    refine dc_bindA (asUser_dlA _ _) (fun _ σ hc r hr => ?_) σ hc r hr
    exact setRunning_dcA c hc.1 hc.2 hr

/-- The current thread is not in `runningVM` (a deletion's caller is `Restart`). -/
def NotRunVmA (σ : State Unit) : Prop :=
  ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbState ≠ .ext .runningVM

theorem fl4VcpuEndRun_dcA (vc : ObjRef) (σ : State Unit) (hn : NotRunVmA σ) (r : Unit × State Unit)
    (hr : r ∈ (fl4VcpuEndRun (Z := Unit) vc σ).1) : DcA σ r.2 := by
  unfold fl4VcpuEndRun at hr
  obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
  have k := getVcpu_dlA vc σ a ha
  have e1 : a.2 = σ := by
    unfold getVcpu NonDet.getsMap at ha
    obtain ⟨y, hy, ha⟩ := mem_bindA.1 ha
    obtain rfl : y = (vcpusOf σ, σ) := hy
    change a ∈ (NonDet.assertOpt (vcpusOf σ vc) σ).1 at ha
    cases hv : vcpusOf σ vc with
    | none => rw [hv] at ha; exact absurd ha (Set.notMem_empty _)
    | some v => rw [hv] at ha; obtain rfl : a = (v, σ) := ha; rfl
  rw [e1] at hr
  cases hrc : a.1.vcpuExt.runCaller with
  | none => rw [hrc] at hr; exact (NdDlA.pure () σ r hr).toDc
  | some c =>
    rw [hrc] at hr
    dsimp only at hr
    obtain ⟨b, hb, hr⟩ := mem_bindA.1 hr
    unfold getThreadState threadGet at hb
    obtain ⟨y, hy, hb⟩ := mem_bindA.1 hb
    change y ∈ (NonDet.assertOpt (getTcb (Z := Unit) c σ) σ).1 at hy
    cases hg : getTcb (Z := Unit) c σ with
    | none => rw [hg] at hy; exact absurd hy (Set.notMem_empty _)
    | some x =>
      rw [hg] at hy
      obtain rfl : y = (x, σ) := hy
      obtain rfl : b = (x.tcbState, σ) := hb
      dsimp only at hr
      split at hr
      · rename_i hrun
        refine fl4CompleteRun_dcA c _ _ _ _ σ ⟨fun e => ?_, fun x' hx' => ?_⟩ r hr
        · exact hn x (e ▸ Sched.getTcb_kheapA hg) hrun
        · rw [Sched.getTcb_kheapA hg] at hx'
          obtain rfl := KernelObject.tcb.inj (Option.some.inj hx')
          rw [hrun]; rfl
      · exact ((NdDlA.bind (fl4VcpuExtUpdate_dlA _ _) fun _ => setRunVcpu_dlA _ _) σ r hr).toDc

theorem dissociateVcpuTcb_dlA (v t : ObjRef) : NdDlA (dissociateVcpuTcb (Z := Unit) v t) := by
  unfold dissociateVcpuTcb
  refine NdDlA.bind (archThreadGet_dlA _ _) fun _ => NdDlA.bind (getVcpu_dlA _) fun _ =>
    NdDlA.bind (NdDlA.assert _) fun _ => NdDlA.bind (NdDlA.gets _) fun _ =>
      NdDlA.bind (NdDlA.when vcpuInvalidateActive_dlA) fun _ => NdDlA.bind ?_ fun _ =>
        NdDlA.bind (setVcpu_dlA _ _) fun _ => asUser_dlA _ _
  intro σ r hr
  unfold archThreadSet at hr
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  change y ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 at hy
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy; exact absurd hy (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy
    obtain rfl : y = (x, σ) := hy
    obtain ⟨ko, -, e⟩ := Sched.setObject_memA hr
    rw [e]; exact dlA_updTcbA (Sched.getTcb_kheapA hg) rfl rfl rfl

theorem vcpuFinalise_dlA (v : ObjRef) : NdDlA (vcpuFinalise (Z := Unit) v) := by
  unfold vcpuFinalise
  refine NdDlA.bind (getVcpu_dlA _) fun x => ?_
  split
  · exact dissociateVcpuTcb_dlA _ _
  · exact NdDlA.pure _

theorem finaliseCap_vcpu_dlA (v : ObjRef) (d : Bool) :
    NdDlA (finaliseCap (Z := Unit) (.archObjectCap (.vcpuCap v)) d) := by
  unfold finaliseCap
  cases d
  · unfold archFinaliseCap; exact NdDlA.pure _
  · unfold archFinaliseCap; exact NdDlA.bind (vcpuFinalise_dlA _) fun _ => NdDlA.pure _

/-- **`FinBodySpecA` for a VCPU cap** (module docstring). -/
theorem finBodySpec_vcpuA {ct : ObjRef} {m : McState} : FinBodySpecA fl4FinaliseCap .vcpu ct m NotRunVmA := by
  intro c ac d σ x σ' _ hP hk hac hmem
  have ea : ∃ v, ac = .archObjectCap (.vcpuCap v) := by
    rcases hac.eq_or_pt with e | ⟨p', a', v', e⟩
    · cases c <;> simp [finKindA] at hk
      exact ⟨_, e⟩
    · subst e; cases c <;> simp [finKindA] at hk
      simp [CapEqA, absCapA] at hac
  obtain ⟨v, rfl⟩ := ea
  have e : fl4FinaliseCap (Z := Unit) (.archObjectCap (.vcpuCap v)) d =
      (NonDet.when (d = true) (fl4VcpuEndRun v) >>= fun _ => finaliseCap (.archObjectCap (.vcpuCap v)) d) := by
    unfold fl4FinaliseCap; rfl
  rw [e] at hmem
  obtain ⟨y, hy, hmem⟩ := mem_bindA.1 hmem
  have k1 : DcA σ y.2 := by
    unfold NonDet.when at hy
    split at hy
    · exact fl4VcpuEndRun_dcA v σ hP y hy
    · obtain rfl : y = ((), σ) := hy
      exact (dlA_refl σ).toDc
  exact (k1.trans (finaliseCap_vcpu_dlA v d y.2 _ hmem).toDc).step

end

end Fl4ProofsA64.P3
