/-
P3 (aarch64, A64-P3 S4 VCPU): **Shared `JStage3TA` framing core for VCPU deletion/detach**.

Provides (rebased on record edit #6 `b2265caf8`):
- `J7FrA` + instances `j7FrA_j7A` / `j7FrA_j7LA` (Architect ruling C(2): projects `FrameOK`,
  `FrUb`, `UbFr`, `VcW_off_Ub`, `link`, and `keepFr` from `J7A`/`J7LA`, leaving `J7PpA` unchanged).
- `VcpuRec6A`: bundles the #6 per-step facts carried alongside `JStage3TA` (`VcpuStateSnapA`,
  `VcSym1A`, `VcSym2A`, `vcBack`, `runBack`, `vcOS`, `UserFrSpecA`, `bfSpec`).
- `VcHdrWrA` / `VcpuWrNoStA` / `VcpuSpecStepA`: exact write footprint (`v+0`, `v+8`, `v+24`;
  TCB regs `256..3327` and links `3664, 3672`; non-device OS frame words) and spec-step
  characterization covering `vcpu.cancel_run`, `vcpu.read_state_to_frame`, `vcpu.complete_run`
  (links+regs), and `vcpu.unbind` (`dissoc_bind`).
- `JStage3TA.of_vcpuStepA`, `SchedValidA.of_vcpuStepA`, and `VcpuStateSnapA.of_vcpuStepA`:
  one-shot preservation across any `VcpuWrNoStA` step.

No new named premise.
-/
import Fl4ProofsA64.P3.Stage3TA
import Fl4ProofsA64.P3.FrAgDefA
import Fl4ProofsA64.P3.Stage3J5A
import Fl4ProofsA64.P3.Stage3PreemptTA
import Fl4ProofsA64.P3.Stage3SchedValidA
import Fl4ProofsA64.P3.DelJ7LA
import Fl4ProofsA64.P3.VcpuPremisesA
import Fl4ProofsA64.P3.VcpuDelCommA
import Fl4ProofsA64.P3.Stage3MapUnmA
import Fl4ProofsA64.P1.QueueHeapDbg

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST
open Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Section 1: `J7FrA` and `VcpuRec6A` -/

/-- Frame-word placement and preservation projected from `J7A` / `J7LA` for `vcpu.complete_run`'s
`read_state_to_frame` (`out_mask ≠ 0`), leaving `J7PpA` unchanged (Architect ruling C(2)). -/
class J7FrA {S : Type} (st : machine.Store S) [L : LawfulStore st] (J7 : JSlotA S) : Prop where
  fr : ∀ Z H OS s σ m, J7 Z H OS s σ m → ∃ Pt Ub : Set U64,
    VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt ∧
    S1aArmCol st H Z.Cs OS Z.V Ub s ∧
    UbFr st OS Ub s ∧ FrameOK st H OS s ∧
    (∀ p, SchedPageA st Z OS s p → p ∈ Pt) ∧
    FrUb st Ub OS s ∧ (∀ b ∈ Ub, Aligned b) ∧ (∀ b, VcW Z.V b → b ∉ Ub) ∧
    (∀ (Pp Tb : Set U64) (Lv : U64 → Nat), VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s →
      utVsPtA st Pp Tb Lv s ⊆ Pt)
  keepFr : ∀ Z (hw' : HwRootA) H OS s s' σ σ' m, J7 Z H OS s σ m → L.ksb s' = L.ksb s → OSKeep st OS s s' →
    (∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      FrUb st Ub OS s → VsKeep st (L.ksb s) Pt s s') →
    J7 { Z with hw := hw' } H OS s' σ' m

instance j7FrA_j7A {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {A : Type} (ar : machine.Arch A) (nA : U64) : J7FrA st (J7A st (J7R2A st ar nA)) where
  fr := fun _ _ _ s _ _ J => by
    obtain ⟨Pt, Ub, vr, -, arm, capc, -, -, -, link, -, frub, ubal, vcub,
      Pp', Tb', Hr, Te, Kt, Lv', Re, bits, R2, -⟩ := J
    refine ⟨Pt, Ub, vr, arm, capc.uf, capc.fo, link, frub, ubal, vcub, fun Pp Tb Lv hty p hp => ?_⟩
    have hpools : PoolSet st Pp s ⊆ PoolSet st Pp' s := fun q ⟨_, o, h1, h2, h3, h4, h5⟩ => by
      rw [← h4]; exact R2.core.stage1.tbl o h1 h2 h3 (by rw [h4]; exact h5)
    rcases hp with hP | ⟨-, hr⟩
    · exact R2.place.pools (hpools hP)
    · exact R2.place.tables (vsReach_bridgeA hty R2.core.stage1 hpools hr).2.2.1
  keepFr := fun Z _ H OS s s' _ _ _ J kb osk vsk => by
    obtain ⟨Pt, Ub, vr, pn, arm, cc, vcc, dfa, hi, link, vcw, fu, ual, vcu, Pp', Tb', Hr, Te, Kt, Lv', Re, bits, R2, Kut,
      KLv, ktK, hik⟩ := J
    have vsr := vsk Pt Ub vr fu
    have tab : TabKeep st s s' := ⟨kb, fun i => by rw [kb]; exact vsr _ (Or.inr (asW_at _ i))⟩
    refine ⟨Pt, Ub, by rw [kb]; exact vr, PoolNamed.ofTab kb (fun j => tab.2 j) osk pn, S1aArmCol.ofTab tab arm,
      S1aCapCol.ofOSK osk cc, CapInv.keepO vcc osk, CapInv.keepO dfa osk,
      HiCap511.keep hi (fun y hy => osk.capA hy) (fun y hy p m a e => ?_), fun p hp => link p (pp_pageA osk hp),
      by rw [kb]; exact vcw, FrUb.keepO fu osk, ual, vcu, Pp', Tb', Hr, Te, Kt, Lv', Re, bits,
      R2.ofImage kb vsr (S1aSlotImage.ofSame R2.capRefs.refs fun _ hy => Or.inl (osk.capA hy)), Kut.keep osk, KLv, ktK,
      S1aHiK.keep hik ⟨EdgeKeepOn.ofVsKeep R2 vsr, fun y hy R m a c => ⟨y, hy, m, a, by rwa [osk.capA hy] at c⟩⟩⟩
    · have live : p ∈ Hr := by rw [R2.highRoots]; exact ⟨y, hy, m, a, e⟩
      exact vsr _ (Or.inl ⟨p, R2.place.tables (R2.place.high.sub live), 4088#u64, by decide, by decide, rfl⟩)

instance j7FrA_j7LA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {A : Type} (ar : machine.Arch A) (nA : U64) : J7FrA st (J7LA st (J7R2A st ar nA)) where
  fr := fun _ _ _ s _ _ J => by
    obtain ⟨Pt, Ub, vr, -, arm, ⟨uf, fo⟩, -, -, -, link, -, frub, ubal, vcub,
      Pp', Tb', Hr, Te, Kt, Lv', Re, bits, R2, -⟩ := J
    refine ⟨Pt, Ub, vr, arm, uf, fo, link, frub, ubal, vcub, fun Pp Tb Lv hty p hp => ?_⟩
    have hpools : PoolSet st Pp s ⊆ PoolSet st Pp' s := fun q ⟨_, o, h1, h2, h3, h4, h5⟩ => by
      rw [← h4]; exact R2.core.stage1.tbl o h1 h2 h3 (by rw [h4]; exact h5)
    rcases hp with hP | ⟨-, hr⟩
    · exact R2.place.pools (hpools hP)
    · exact R2.place.tables (vsReach_bridgeA hty R2.core.stage1 hpools hr).2.2.1
  keepFr := fun Z _ H OS s s' _ _ _ J kb osk vsk => by
    obtain ⟨Pt, Ub, vr, pn, arm, cc, vcc, dfa, hi, link, vcw, fu, ual, vcu, Pp', Tb', Hr, Te, Kt, Lv', Re, bits, R2, Kut,
      KLv, ktK, hik⟩ := J
    have vsr := vsk Pt Ub vr fu
    have tab : TabKeep st s s' := ⟨kb, fun i => by rw [kb]; exact vsr _ (Or.inr (asW_at _ i))⟩
    have cc' : UbFr st OS Ub s' ∧ FrameOK st H OS s' := by
      refine ⟨fun b hb => ?_, fun y hy ptr size rights x1 x2 x3 x4 hc => ?_⟩
      · obtain ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, h⟩ := cc.1 b hb
        exact ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, (osk.capA hy).trans hc, h⟩
      · exact cc.2 y hy ptr size rights x1 x2 x3 x4 ((osk.capA hy).symm.trans hc)
    refine ⟨Pt, Ub, by rw [kb]; exact vr, PoolNamed.ofTab kb (fun j => tab.2 j) osk pn, S1aArmCol.ofTab tab arm,
      cc', CapInv.keepO vcc osk, CapInv.keepO dfa osk,
      HiCap511.keep hi (fun y hy => osk.capA hy) (fun y hy p m a e => ?_), fun p hp => link p (pp_pageA osk hp),
      by rw [kb]; exact vcw, FrUb.keepO fu osk, ual, vcu, Pp', Tb', Hr, Te, Kt, Lv', Re, bits,
      R2.ofImage kb vsr (S1aSlotImage.ofSame R2.capRefs.refs fun _ hy => Or.inl (osk.capA hy)), Kut.keep osk, KLv, ktK,
      S1aHiK.keep hik ⟨EdgeKeepOn.ofVsKeep R2 vsr, fun y hy R m a c => ⟨y, hy, m, a, by rwa [osk.capA hy] at c⟩⟩⟩
    · have live : p ∈ Hr := by rw [R2.highRoots]; exact ⟨y, hy, m, a, e⟩
      exact vsr _ (Or.inl ⟨p, R2.place.tables (R2.place.high.sub live), 4088#u64, by decide, by decide, rfl⟩)

/-- Record-edit #6 per-step facts carried alongside `JStage3TA` (projected directly from `JStage3A`
and `DelRecA`). -/
structure VcpuRec6A {S : Type} (st : machine.Store S) [L : LawfulStore st]
    (Z : XSetsA) (H : Heap) (OS : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word))
    (s : S) (σ : Fl4SpecA64.State Unit) : Prop where
  snap : VcpuStateSnapA Z.V (L.mem s) σ
  vcSym1 : VcSym1A st Z.T s
  vcSym2 : VcSym2A st Z.V s
  vcBack : ∀ v ∈ Z.V, L.mem s v ≠ 0#u64 → L.mem s (wa (L.mem s v) 3664#u64) = v
  runBack : ∀ t ∈ Z.T, L.mem s (runVcpuA t) ≠ 0#u64 → L.mem s (wa (L.mem s (runVcpuA t)) 24#u64) = t
  vcOS : ∀ b, VcW Z.V b → ¬ InOS OS b
  frOff : FrOff st Z.Cs OS (L.ksb s) s
  userFr : UserFrSpecA st H OS s σ
  frTh : FrThA st Z.th OS s
  bfSpec : ∀ bp ∈ Bf, bp.2 = specPtr bp.1

/-! ## Section 2: Write footprint and disjointness -/

section frame
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The three VCPU header words written by `cancel_run`, `complete_run`, and `unbind`:
`v + 0` (`TCB`), `v + 8` (`OWNER_CPU`), and `v + 24` (`RUN_CALLER`). -/
def VcHdrWrA (V : Set U64) (b : U64) : Prop :=
  ∃ v ∈ V, b = v ∨ b = wa v 8#u64 ∨ b = wa v 24#u64

theorem VcHdrWrA.in_vcW {V : Set U64} {b : U64} (h : VcHdrWrA V b) : VcW V b := by
  rcases h with ⟨v, hv, e | e | e⟩
  · subst b; exact ⟨v, hv, 0#u64, by simp, by simp, (wa_zeroVcA v).symm⟩
  · subst b; exact ⟨v, hv, 8#u64, by simp, by simp, rfl⟩
  · subst b; exact ⟨v, hv, 24#u64, by simp, by simp, rfl⟩

/-- Concrete word footprint written by VCPU link/reg/frame steps (excluding `stA`):
- VCPU header words (`v+0`, `v+8`, `v+24`),
- TCB user register words (`256 ≤ K < 3328`) and VCPU link words (`K = 3664` or `K = 3672`),
- Non-device user frame words from `OS` caps. -/
def VcpuWrFootA (st : machine.Store S) [L : LawfulStore st]
    (regWr : Bool) (Z : XSetsA) (OS : Set U64) (s : S) (b : U64) : Prop :=
  (if regWr then VcW Z.V b else VcHdrWrA Z.V b) ∨
  (∃ t ∈ Z.T, ∃ K : U64, K.val % 8 = 0 ∧
    ((256 ≤ K.val ∧ K.val < 3328) ∨ K = 3664#u64 ∨ K = 3672#u64) ∧
    b = wa t K) ∨
  (∃ y ∈ OS, ∃ ptr size rights mapped ept asid va bits,
    capA st s y = .Frame ptr size rights false mapped ept asid va ∧
    size.bits = ok bits ∧
    Aligned b ∧ ptr.val ≤ b.val ∧ b.val < ptr.val + 2 ^ bits.val)

abbrev VcpuWrNoStA (st : machine.Store S) [L : LawfulStore st]
    (Z : XSetsA) (OS : Set U64) (s : S) (b : U64) : Prop :=
  VcpuWrFootA st false Z OS s b

/-- Non-VCPU, non-context TCB fields kept by any `VcpuSpecStepA` step. -/
structure TcbKeepFieldsA (x x' : Fl4SpecA64.Tcb) : Prop where
  ctable : x'.tcbCtable = x.tcbCtable
  vtable : x'.tcbVtable = x.tcbVtable
  ipcfr : x'.tcbIpcframe = x.tcbIpcframe
  fh : x'.tcbFaultHandler = x.tcbFaultHandler
  th : x'.tcbTimeoutHandler = x.tcbTimeoutHandler
  s2 : x'.tcbExt.tcbStage2 = x.tcbExt.tcbStage2
  hv : x'.tcbExt.tcbHighVSpace = x.tcbExt.tcbHighVSpace
  ibuf : x'.tcbIpcBuffer = x.tcbIpcBuffer
  fault : x'.tcbFault = x.tcbFault
  bnd : x'.tcbBoundNotification = x.tcbBoundNotification
  sc : x'.tcbSchedContext = x.tcbSchedContext
  prio : x'.tcbPriority = x.tcbPriority
  mcp : x'.tcbMcpriority = x.tcbMcpriority
  dom : x'.tcbDomain = x.tcbDomain
  flags : x'.tcbFlags = x.tcbFlags
  state : x'.tcbState = x.tcbState
  yield : x'.tcbYieldTo = x.tcbYieldTo
  /-- (record edit #8b, weakened for SetTCB (60), which binds a VCPU) An idle-state TCB with no VCPU gains none. -/
  vcpuNone : x.tcbState = .idleThreadState → x.tcbArch.tcbVcpu = none → x'.tcbArch.tcbVcpu = none

/-- Spec-side relation for a VCPU link/reg/frame step (does not alter queues, cur/idle/sc,
action, CDT, origCaps, IRQ, domains, ASID table, time, or non-TCB/non-VCPU objects). -/
structure VcpuSpecStepA (H : Heap) (σ σ' : Fl4SpecA64.State Unit) (regWr : Bool := false) : Prop where
  rq : σ'.readyQueues = σ.readyQueues
  rls : σ'.releaseQueue = σ.releaseQueue
  cur : σ'.curThread = σ.curThread
  idle : σ'.idleThread = σ.idleThread
  csc : σ'.curSc = σ.curSc
  act : σ'.schedulerAction = σ.schedulerAction
  cdt : σ'.cdt = σ.cdt
  orig : σ'.isOriginalCap = σ.isOriginalCap
  irqN : σ'.interruptIrqNode = σ.interruptIrqNode
  irqS : σ'.interruptStates = σ.interruptStates
  dom : σ'.curDomain = σ.curDomain
  domT : σ'.domainTime = σ.domainTime
  domI : σ'.domainIndex = σ.domainIndex
  domL : σ'.domainList = σ.domainList
  curT : σ'.curTime = σ.curTime
  consT : σ'.consumedTime = σ.consumedTime
  reprog : σ'.reprogramTimer = σ.reprogramTimer
  asid : σ'.archState.armAsidTable = σ.archState.armAsidTable
  vcur : σ'.archState.armCurrentVcpu = σ.archState.armCurrentVcpu
  timeS : σ'.machineState.timeState = σ.machineState.timeState
  lastT : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime
  /-- (record edit #8b-B1) -/
  domS : σ'.domainStartIndex = σ.domainStartIndex
  /-- (record edit F4) The global user VSpace root is kept. -/
  gvs : σ'.archState.armUsGlobalVspace = σ.archState.armUsGlobalVspace
  kh : ∀ p, σ'.kheap p = σ.kheap p ∨
    (∃ x x', σ.kheap p = some (.tcb x) ∧ σ'.kheap p = some (.tcb x') ∧ TcbKeepFieldsA x x') ∨
    (∃ v v', σ.kheap p = some (.archObj (.vcpu v)) ∧ σ'.kheap p = some (.archObj (.vcpu v')) ∧
      (if regWr then True else
        v'.vcpuRegs = v.vcpuRegs ∧ v'.vcpuVppiMasked = v.vcpuVppiMasked ∧
        v'.vcpuVgic = v.vcpuVgic ∧ v'.vcpuExt.regs = v.vcpuExt.regs ∧
        v'.vcpuExt.runOffset = v.vcpuExt.runOffset ∧
        v'.vcpuExt.runOutMask = v.vcpuExt.runOutMask))
  umOff : ∀ a : Fl4SpecA64.Word,
    σ'.machineState.underlyingMemory a ≠ σ.machineState.underlyingMemory a →
    ∃ p bits, H p = some (.other bits) ∧ p.val ≤ (fl4Ptr a).val ∧ (fl4Ptr a).val < p.val + 2 ^ bits

/-- **The key of `VcpuSpecStepA`**: the kept components as one tuple (record-extension convention, `AGENTS.md`, "Proof
records"): adding a kept component edits this key, `VcpuSpecStepA.ofKey` and the structure. -/
abbrev VcpuKeyA (σ : Fl4SpecA64.State Unit) :=
  (σ.readyQueues, σ.releaseQueue, σ.curThread, σ.idleThread, σ.curSc, σ.schedulerAction, σ.cdt, σ.isOriginalCap,
    σ.interruptIrqNode, σ.interruptStates, σ.curDomain, σ.domainTime, σ.domainIndex, σ.domainList, σ.curTime,
    σ.consumedTime, σ.reprogramTimer, σ.archState.armAsidTable, σ.archState.armCurrentVcpu,
    σ.machineState.timeState, σ.machineState.lastMachineTime, σ.domainStartIndex, σ.archState.armUsGlobalVspace)

/-- The one constructor of `VcpuSpecStepA` to use at call sites: `ofKey rfl kh umOff`. -/
theorem VcpuSpecStepA.ofKey {H : Heap} {σ σ' : Fl4SpecA64.State Unit} {regWr : Bool}
    (h : VcpuKeyA σ' = VcpuKeyA σ)
    (kh : ∀ p, σ'.kheap p = σ.kheap p ∨
      (∃ x x', σ.kheap p = some (.tcb x) ∧ σ'.kheap p = some (.tcb x') ∧ TcbKeepFieldsA x x') ∨
      (∃ v v', σ.kheap p = some (.archObj (.vcpu v)) ∧ σ'.kheap p = some (.archObj (.vcpu v')) ∧
        (if regWr then True else
          v'.vcpuRegs = v.vcpuRegs ∧ v'.vcpuVppiMasked = v.vcpuVppiMasked ∧
          v'.vcpuVgic = v.vcpuVgic ∧ v'.vcpuExt.regs = v.vcpuExt.regs ∧
          v'.vcpuExt.runOffset = v.vcpuExt.runOffset ∧
          v'.vcpuExt.runOutMask = v.vcpuExt.runOutMask)))
    (umOff : ∀ a : Fl4SpecA64.Word,
      σ'.machineState.underlyingMemory a ≠ σ.machineState.underlyingMemory a →
      ∃ p bits, H p = some (.other bits) ∧ p.val ≤ (fl4Ptr a).val ∧ (fl4Ptr a).val < p.val + 2 ^ bits) : VcpuSpecStepA H σ σ' regWr := by
  simp only [VcpuKeyA, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, kh,
    umOff⟩

theorem VcpuSpecStepA.domk {H : Heap} {σ σ' : Fl4SpecA64.State Unit} {regWr : Bool} (HS : VcpuSpecStepA H σ σ' regWr) : DomKeepA σ σ' :=
  DomKeepA.ofKey (by unfold DomKeyA; rw [HS.domI, HS.domS, HS.domL, HS.gvs])

/-- (record edit #8c) A VCPU / TCB-register spec step keeps priorities, the IPC queues, the SCs and the replies. -/
theorem QKeepA.of_vcpuStepA {H : Heap} {σ σ' : Fl4SpecA64.State Unit} {regWr : Bool} (HS : VcpuSpecStepA H σ σ' regWr) : QKeepA σ σ' := by
  refine ⟨fun t y hy => ?_, fun p x' hp => ?_, fun p x' hp => ?_, fun p y k hp => ?_, fun p y hp => ?_, HS.domk⟩
  · rcases HS.kh t with e | ⟨x, x', h1, h2, hkf⟩ | ⟨_, _, _, h2, -⟩
    · exact ⟨y, by rw [← e]; exact hy, rfl⟩
    · rw [hy] at h2; cases h2; exact ⟨x, h1, hkf.prio⟩
    · rw [hy] at h2; cases h2
  · rcases HS.kh p with e | ⟨_, _, _, h2, -⟩ | ⟨_, _, _, h2, -⟩
    · exact ⟨x', by rw [← e]; exact hp, List.Sublist.refl _⟩
    · rw [hp] at h2; cases h2
    · rw [hp] at h2; cases h2
  · rcases HS.kh p with e | ⟨_, _, _, h2, -⟩ | ⟨_, _, _, h2, -⟩
    · exact ⟨x', by rw [← e]; exact hp, List.Sublist.refl _⟩
    · rw [hp] at h2; cases h2
    · rw [hp] at h2; cases h2
  · rcases HS.kh p with e | ⟨_, _, _, h2, -⟩ | ⟨_, _, _, h2, -⟩
    · exact ⟨y, k, by rw [← e]; exact hp, fun r => ⟨r, id⟩⟩
    · rw [hp] at h2; cases h2
    · rw [hp] at h2; cases h2
  · rcases HS.kh p with e | ⟨_, _, _, h2, -⟩ | ⟨_, _, _, h2, -⟩
    · exact ⟨y, by rw [← e]; exact hp, id⟩
    · rw [hp] at h2; cases h2
    · rw [hp] at h2; cases h2

theorem VcpuSpecStepA.refl (H : Heap) (σ : Fl4SpecA64.State Unit) (regWr : Bool := false) : VcpuSpecStepA H σ σ regWr :=
  VcpuSpecStepA.ofKey rfl (fun _ => Or.inl rfl) (fun _ h => absurd rfl h)

theorem VcpuSpecStepA.keepObj {H : Heap} {σ σ' : Fl4SpecA64.State Unit} {regWr : Bool} (HS : VcpuSpecStepA H σ σ' regWr)
    {p : ObjRef} {o : KernelObject} (h : σ.kheap p = some o)
    (hnt : ∀ x, o ≠ .tcb x) (hnv : ∀ v, o ≠ .archObj (.vcpu v)) :
    σ'.kheap p = some o := by
  rcases HS.kh p with e | ⟨x, _, h1, -⟩ | ⟨v, _, h1, -⟩
  · rw [e]; exact h
  · rw [h] at h1; exact absurd (Option.some.inj h1) (hnt x)
  · rw [h] at h1; exact absurd (Option.some.inj h1) (hnv v)

theorem VcpuSpecStepA.backObj {H : Heap} {σ σ' : Fl4SpecA64.State Unit} {regWr : Bool} (HS : VcpuSpecStepA H σ σ' regWr)
    {p : ObjRef} {o : KernelObject} (h : σ'.kheap p = some o)
    (hnt : ∀ x, o ≠ .tcb x) (hnv : ∀ v, o ≠ .archObj (.vcpu v)) :
    σ.kheap p = some o := by
  rcases HS.kh p with e | ⟨_, x', _, h2, -⟩ | ⟨_, v', _, h2, -⟩
  · rw [← e]; exact h
  · rw [h] at h2; exact absurd (Option.some.inj h2) (hnt x')
  · rw [h] at h2; exact absurd (Option.some.inj h2) (hnv v')

/-- (item 11) The three current-SC facts across a VCPU / TCB-register spec step. -/
theorem VcpuSpecStepA.curFacts {H : Heap} {σ σ' : Fl4SpecA64.State Unit} {regWr : Bool} (HS : VcpuSpecStepA H σ σ' regWr)
    (h : ZeroConsA σ ∧ RlsRunA σ ∧ CurRdyA σ) : ZeroConsA σ' ∧ RlsRunA σ' ∧ CurRdyA σ' :=
  CurFactsA.back h (fun t ht => by rw [HS.rls] at ht; exact ht) HS.consT HS.csc HS.curT
    (fun t x' hx => by
      rcases HS.kh t with e | ⟨y, y', h1, h2, hkf⟩ | ⟨v, v', _, h2, -⟩
      · exact ⟨x', by rw [← e]; exact hx, rfl⟩
      · rw [hx] at h2; cases h2; exact ⟨y, h1, hkf.sc.symm⟩
      · rw [hx] at h2; cases h2)
    (fun t x hx hr => by
      rcases HS.kh t with e | ⟨y, y', h1, h2, hkf⟩ | ⟨v, v', h1, -⟩
      · exact ⟨x, by rw [e]; exact hx, id⟩
      · rw [hx] at h1; cases h1; exact ⟨y', h2, fun r => by rw [hkf.state]; exact r⟩
      · rw [hx] at h1; cases h1)
    (fun y k hy => ⟨y, HS.backObj hy (fun _ h => by cases h) (fun _ h => by cases h), fun a => ⟨a, id⟩⟩)

theorem VcpuSpecStepA.specCapAt {H : Heap} {σ σ' : Fl4SpecA64.State Unit} {regWr : Bool} (HS : VcpuSpecStepA H σ σ' regWr)
    (sl : CslotPtr) : specCapAtA σ' sl = specCapAtA σ sl := by
  unfold specCapAtA
  rcases HS.kh sl.1 with e | ⟨x, x', h1, h2, hk⟩ | ⟨v, v', h1, h2, -⟩
  · rw [e]
  · rw [h1, h2]; simp only [tcbCnodeMap, hk.ctable, hk.vtable, hk.ipcfr, hk.fh, hk.th, hk.s2, hk.hv]
  · rw [h1, h2]

theorem VcpuSpecStepA.none_keep {H : Heap} {σ σ' : Fl4SpecA64.State Unit} {regWr : Bool} (HS : VcpuSpecStepA H σ σ' regWr)
    {p : ObjRef} (h : σ.kheap p = none) : σ'.kheap p = none := by
  rcases HS.kh p with e | ⟨_, _, h1, -⟩ | ⟨_, _, h1, -⟩
  · rw [e]; exact h
  · rw [h] at h1; cases h1
  · rw [h] at h1; cases h1

/-- Internal `JStage3TA` core without `sact : SActA σ`, so `of_vcpuStepA` and `vcpu_complete_run`
serve both `JStage3TA` (deletion / normal syscalls) and `JStage3A` (when `curThread` is in
`.ext .runningVM`, where `SActA.f2` does not hold). -/
structure JStage3VcpuCoreA {S A : Type} (st : machine.Store S) [L : LawfulStore st]
    (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64)
    (n : Nat) (J5 J7 : JSlotA S) (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop
    extends JEntTA st AR Z H OS U Ac Pp Tb Lv ia ie s a σ m where
  sr : SchedSRA st Z m κ s σ
  scCov : ScCovA Z.C m σ
  scSize : ∀ c ∈ Z.C, ∀ x n, σ.kheap (scNameA m c) = some (.schedContext x n) →
    n + Fl4SpecA64.minSchedContextBits ≤ H.scBits c ∧
      (Sched.NotIdleScA m (scNameA m c) → n + Fl4SpecA64.minSchedContextBits = H.scBits c)
  ep : EpStateRel Z.T E Rp Bf (L.mem s) σ
  ntfn : NtfnStateRel N Z.T (L.mem s) σ
  reply : ReplyStackRelA (L.mem s) Rp Z.C σ (scNameA m) stack
  bufCover : BufCover st Z.T Bf s σ
  bufNative : BufNativeA Z.T (L.mem s)
  iplaced : IPlacedA N Z.T E Rp Bf
  ipcPlace : IpcSchedPlacementA Z.th N E Rp Bf
  idleNoFault : IdleNoFaultA m σ
  mcp : McpRelA Z.T m (L.mem s) σ
  yieldRel : YieldRelA Z.T Z.C m (L.mem s) σ
  sinv : SInvXA σ m n
  setsInH : SetsInHA Z H
  utIpc : UtIpcHeapA H N E Rp
  ipcTh : IpcThA Z.th N E Rp
  deadExt : DeadExtA st Z OS Rp stack s σ
  specFree : SpecFreeA st OS s σ
  utBlk : UtBlk39A st OS s
  unmPt : UnmPtSpecA st Z m OS s σ
  tabS1 : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q
  tabExt : ExtTabOffA (L := L) Z m s
  specZero : SpecZeroFreeA st OS s σ
  origLive : ∀ sl, σ.isOriginalCap sl = true → AbsSlotA Z.th sl
  nullOrig : ∀ sl, specCapAtA σ sl = some .nullCap → σ.isOriginalCap sl = false
  thPos : ∀ p z, Z.th p = some (.other z) → 0 < z
  frBase : FrBaseApartA st OS s
  devFr : DevFrDisjA st H OS s σ
  finCov : FinCovA Z.th σ
  idleAll : IdleAllA st ia ie Z.Cs m s
  ipcHeapCov : IpcHeapCovA H N E Rp
  zombieNoVcpu : ZombieTcbNoVcpuA st OS s
  zombieTcb : ZombieTcbTA st H OS s
  bufOff : BufOffA st Z OS s Bf
  vsOk : UtVsOkA st H OS Z.V Pp Tb Lv s
  bufAl : UtBufAlA Z.T σ
  zombieBnd : UtZombieA st OS s
  devUtOff : DevUtOffA st Z H OS ia ie s
  sidle : SIdleA σ m n
  capTy : CapTyA st H OS s
  scCpu : ∀ c ∈ Z.C, (κ c).val < Fl4SpecA64.fl4A64Platform.numNodes
  scNZ : ∀ c ∈ Z.C, c ≠ 0#u64
  vcRun : VcRunA st Z.T Z.V s
  runVcpu : RunVcpuInv st Z.T s
  vr : ∀ sc ∈ Z.C, ∀ r ∈ stack sc, RBlk st s r
  blkQ : BlkQueuedA Z.T E N (L.mem s) σ
  ciSc : ∀ u ∈ OS, ∀ p b, capA st s u = .SchedContext p b → specPtr p ≠ m.idleScOf m.curCore
  noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u
  curVcpuNone : σ.archState.armCurrentVcpu = none
  ipcSorted : IpcSortedA (specPtr '' E) (specPtr '' N) σ
  activeReplyScs : ActRepA σ
  bufVs : ∀ b, BufW Bf b → ¬ VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b
  domOK : Sched.NdOKA (st := st) s σ
  ipiZero : Sched.SilentScheduleIpiA (st := st) s
  j5 : J5 Z H OS s σ m
  j7 : J7 Z H OS s σ m

section disj
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S}
  [J7PpA st J7] [J7FrA st J7] {s s' : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

omit [J7PpA st J7] [J7FrA st J7] in
theorem _root_.Fl4ProofsA64.P3.JStage3TA.toVcpuCoreA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m :=
  { toJEntTA := J.toJEntTA, sr := J.sr, scCov := J.scCov, scSize := J.scSize, ep := J.ep,
    ntfn := J.ntfn, reply := J.reply, bufCover := J.bufCover, bufNative := J.bufNative,
    iplaced := J.iplaced, ipcPlace := J.ipcPlace, idleNoFault := J.idleNoFault, mcp := J.mcp,
    yieldRel := J.yieldRel, sinv := J.sinv, setsInH := J.setsInH, utIpc := J.utIpc,
    ipcTh := J.ipcTh, deadExt := J.deadExt, specFree := J.specFree, utBlk := J.utBlk,
    unmPt := J.unmPt, tabS1 := J.tabS1, tabExt := J.tabExt, specZero := J.specZero,
    origLive := J.origLive, nullOrig := J.nullOrig, thPos := J.thPos, frBase := J.frBase,
    devFr := J.devFr, finCov := J.finCov, idleAll := J.idleAll, ipcHeapCov := J.ipcHeapCov,
    zombieNoVcpu := J.zombieNoVcpu, zombieTcb := J.zombieTcb, bufOff := J.bufOff, vsOk := J.vsOk,
    bufAl := J.bufAl, zombieBnd := J.zombieBnd, devUtOff := J.devUtOff, sidle := J.sidle,
    capTy := J.capTy, scCpu := J.scCpu, scNZ := J.scNZ, vcRun := J.vcRun, runVcpu := J.runVcpu,
    vr := J.vr, blkQ := J.blkQ, ciSc := J.ciSc, noSwitch := J.noSwitch,
    curVcpuNone := J.curVcpuNone, ipcSorted := J.ipcSorted, activeReplyScs := J.activeReplyScs,
    bufVs := J.bufVs, domOK := J.domOK, ipiZero := J.ipiZero, j5 := J.j5, j7 := J.j7 }

omit [J7PpA st J7] [J7FrA st J7] in
private theorem stackBlkVcA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    ∀ sc ∈ Z.C, ∀ r ∈ stack sc, RBlk st s r := by
  intro sc hc r hr
  obtain ⟨x, k, hk, hrel⟩ := J.sr.scr.sc sc hc
  obtain ⟨⟨y, k', hy, eq⟩, hm, -, hw⟩ := J.reply.stackRel sc hc
  rw [hk] at hy; cases hy
  have PE := J.iplaced.e
  have head : ∀ r0 l, stack sc = r0 :: l → RBlk st s r0 := by
    intro r0 l e
    have he := hrel.reply
    rw [← Sched.scReplyA_eqS, eq, e] at he
    have hne : L.mem s (scReplyA sc) ≠ 0#u64 := fun h => by
      rw [h, Sched.optRefS_zero] at he; cases he
    rw [Sched.optRefS_ne hne] at he
    have e0 : L.mem s (scReplyA sc) = r0 := (specPtr_inj (Option.some.inj he)).symm
    have := J.sys.sysl.vr.screp sc (by rw [J.scs]; exact hc) hne
    rwa [e0] at this
  have all : ∀ i, ∀ hi : i < (stack sc).length, RBlk st s (stack sc)[i] := by
    intro i
    induction i with
    | zero =>
      intro hi
      obtain ⟨r0, l, e⟩ : ∃ r0 l, stack sc = r0 :: l := by
        revert hi; generalize stack sc = rs; intro hi
        cases rs with
        | nil => exact absurd hi (Nat.not_lt_zero _)
        | cons r0 l => exact ⟨r0, l, rfl⟩
      have h0 : (stack sc)[0] = r0 := by simp [e]
      exact h0 ▸ head r0 l e
    | succ i ih =>
      intro hi
      have hi' : i < (stack sc).length := Nat.lt_of_succ_lt hi
      have hp := (hw i hi').1
      have hq : (stack sc).getD (i + 1) 0#u64 = (stack sc)[i + 1] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      rw [hq] at hp
      have mR : (stack sc)[i + 1] ∈ Rp := hm _ (List.getElem_mem hi)
      have rep := PE.rep _ mR
      have mask : (stack sc)[i + 1] &&& ~~~1#u64 = (stack sc)[i + 1] :=
        mask1_of_even (by have := rep.1; omega)
      have ne0 : (stack sc)[i + 1] ≠ 0#u64 := fun e => rep.2.1 (by rw [e]; rfl)
      have h := J.sys.sysl.vr.rprev (stack sc)[i] (J.utIpc.reply _ (hm _ (List.getElem_mem hi')))
        (by rw [hp, mask]; exact ne0)
      rwa [hp, mask] at h
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hr
  exact e ▸ all i hi

omit [J7PpA st J7] [J7FrA st J7] in
private theorem ciScVcA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    ∀ u ∈ OS, ∀ p b, capA st s u = .SchedContext p b → specPtr p ≠ m.idleScOf m.curCore := by
  intro u hu p b hc hp
  obtain ⟨x, y, k, hx, hsc, -, -⟩ := J.sinv.idleSc
  have hid : σ.idleThread = specPtr (L.idleW s) := J.sr.sch.idle
  have htZ : L.idleW s ∈ Z.T := J.j.1.idleT _ J.sr.sch.cpuCs
  obtain ⟨x', hx', hs⟩ := J.sr.sch.tcb _ htZ
  rw [← hid, hx] at hx'
  have ex := Fl4SpecA64.KernelObject.tcb.inj (Option.some.inj hx')
  rw [← ex, hsc] at hs
  have hw0 : L.mem s (scA (L.idleW s)) ≠ 0#u64 := fun h => by
    rw [h] at hs; unfold optScA at hs; simp at hs
  unfold optScA at hs
  rw [if_neg hw0] at hs
  have hC := J.sr.rest.scMem _ htZ hw0
  have hI : specPtr (L.mem s (scA (L.idleW s))) = m.idleScOf m.curCore := by
    by_contra hne
    refine J.sr.sch.scOff _ hC hne ?_
    have h2 := Option.some.inj hs
    unfold scRenA at h2
    rw [if_neg hne] at h2
    exact h2.symm
  have e : p = L.mem s (scA (L.idleW s)) := specPtr_inj (hp.trans hI.symm)
  exact (J.sys.sysl.ci u hu).2.1 b (e ▸ hc)

omit [J7PpA st J7] [J7FrA st J7] in
theorem _root_.Fl4ProofsA64.P3.JStage3A.toVcpuCoreA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) :
    JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m :=
  { toJEntTA := J.toJEntA.toTA, sr := J.sr, scCov := J.scCov, scSize := J.scSize, ep := J.ep,
    ntfn := J.ntfn, reply := J.reply, bufCover := J.bufCover, bufNative := J.bufNative,
    iplaced := J.iplaced, ipcPlace := J.ipcPlace, idleNoFault := J.idleNoFault, mcp := J.mcp,
    yieldRel := J.yieldRel, sinv := J.sinv, setsInH := J.setsInH, utIpc := J.utIpc,
    ipcTh := J.ipcTh, deadExt := J.deadExt, specFree := J.specFree, utBlk := J.utBlk,
    unmPt := J.unmPt, tabS1 := J.tabS1, tabExt := J.tabExt, specZero := J.specZero,
    origLive := J.origLive, nullOrig := J.nullOrig, thPos := J.thPos, frBase := J.frBase,
    devFr := J.devFr, finCov := J.finCov, idleAll := J.idleAll, ipcHeapCov := J.ipcHeapCov,
    zombieNoVcpu := J.zombieNoVcpu, zombieTcb := J.zombieTcb, bufOff := J.bufOff, vsOk := J.vsOk,
    bufAl := J.bufAl, zombieBnd := J.zombieBnd, devUtOff := J.devUtOff, sidle := J.sidle,
    capTy := J.capTy, scCpu := J.scCpu, scNZ := J.scNZ, vcRun := J.vcRun, runVcpu := J.runVcpu,
    vr := stackBlkVcA J, blkQ := J.blkQ, ciSc := ciScVcA J, noSwitch := noSwitch,
    curVcpuNone := J.curVcpuNone, ipcSorted := J.ipcSorted, activeReplyScs := J.activeReplyScs,
    bufVs := J.bufVs, domOK := J.domOK, ipiZero := J.ipiZero, j5 := J.j5, j7 := J.j7 }

omit [J7PpA st J7] [J7FrA st J7] in
theorem JStage3VcpuCoreA.toTA
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (sact : SActA σ) :
    JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m :=
  { toJEntTA := J.toJEntTA, sr := J.sr, scCov := J.scCov, scSize := J.scSize, ep := J.ep,
    ntfn := J.ntfn, reply := J.reply, bufCover := J.bufCover, bufNative := J.bufNative,
    iplaced := J.iplaced, ipcPlace := J.ipcPlace, idleNoFault := J.idleNoFault, mcp := J.mcp,
    yieldRel := J.yieldRel, sinv := J.sinv, setsInH := J.setsInH, utIpc := J.utIpc,
    ipcTh := J.ipcTh, deadExt := J.deadExt, specFree := J.specFree, utBlk := J.utBlk,
    unmPt := J.unmPt, tabS1 := J.tabS1, tabExt := J.tabExt, specZero := J.specZero,
    origLive := J.origLive, nullOrig := J.nullOrig, thPos := J.thPos, frBase := J.frBase,
    devFr := J.devFr, finCov := J.finCov, idleAll := J.idleAll, ipcHeapCov := J.ipcHeapCov,
    zombieNoVcpu := J.zombieNoVcpu, zombieTcb := J.zombieTcb, bufOff := J.bufOff, vsOk := J.vsOk,
    bufAl := J.bufAl, zombieBnd := J.zombieBnd, devUtOff := J.devUtOff, sidle := J.sidle,
    capTy := J.capTy, scCpu := J.scCpu, scNZ := J.scNZ, vcRun := J.vcRun, runVcpu := J.runVcpu,
    vr := J.vr, blkQ := J.blkQ, ciSc := J.ciSc, noSwitch := J.noSwitch, sact := sact,
    curVcpuNone := J.curVcpuNone, ipcSorted := J.ipcSorted, activeReplyScs := J.activeReplyScs,
    bufVs := J.bufVs, domOK := J.domOK, ipiZero := J.ipiZero, j5 := J.j5, j7 := J.j7 }

omit [J7PpA st J7] [J7FrA st J7] in
theorem JStage3VcpuCoreA.toJA
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (sysl : SysL st H Z.Cs OS ia ie s) (vcSym1 : VcSym1A st Z.T s) (vcSym2 : VcSym2A st Z.V s)
    (heapWin : ∀ p k, H p = some k → layout.PPTR_BASE.val ≤ p.val ∧ p.val + 2 ^ k.bits ≤ layout.PPTR_BASE.val + 2 ^ 44)
    (coresAll : ∀ k < Fl4SpecA64.fl4A64Platform.numNodes, ∃ c ∈ Z.Cs, c.val = k)
    (ptCapIn : PtCapInA Z (L.mem s)) (symL : SymL st H Z.Cs s)
    (fhOK : ∀ t ∈ Z.T, NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (vfh : VfhA st Z.T s)
    (zwf : DelInvA st Z.th s) (schedValid : SchedValidA σ)
    (utWin : UtWinCapA st OS s) (devWin : DevWinCapA st OS s)
    (vcBack : ∀ v ∈ Z.V, L.mem s v ≠ 0#u64 → L.mem s (wa (L.mem s v) 3664#u64) = v)
    (runBack : ∀ t ∈ Z.T, L.mem s (runVcpuA t) ≠ 0#u64 → L.mem s (wa (L.mem s (runVcpuA t)) 24#u64) = t)
    (vcSnap : VcpuStateSnapA Z.V (L.mem s) σ) (vcOS : ∀ b, VcW Z.V b → ¬ InOS OS b)
    (userFr : UserFrSpecA st H OS s σ) (frTh : FrThA st Z.th OS s) (bfSpec : ∀ bp ∈ Bf, bp.2 = specPtr bp.1) :
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m :=
  { toJEntA := ⟨⟨J.ent, sysl⟩, J.j, J.tcbs, J.scs, J.sq, J.ap, J.pp, J.s1, J.ko, J.ptH, J.tabInj,
      J.poolOff, J.objAlloc, J.idleAnchor, J.vsVc⟩
    sr := J.sr, scCov := J.scCov, scSize := J.scSize, ep := J.ep, ntfn := J.ntfn, reply := J.reply,
    bufCover := J.bufCover, bufNative := J.bufNative, iplaced := J.iplaced, ipcPlace := J.ipcPlace,
    idleNoFault := J.idleNoFault, mcp := J.mcp, yieldRel := J.yieldRel, sinv := J.sinv,
    setsInH := J.setsInH, utIpc := J.utIpc, ipcTh := J.ipcTh, deadExt := J.deadExt,
    specFree := J.specFree, utBlk := J.utBlk, unmPt := J.unmPt, tabS1 := J.tabS1,
    tabExt := J.tabExt, specZero := J.specZero, origLive := J.origLive, nullOrig := J.nullOrig,
    thPos := J.thPos, frBase := J.frBase, devFr := J.devFr, finCov := J.finCov,
    idleAll := J.idleAll, ipcHeapCov := J.ipcHeapCov, zombieNoVcpu := J.zombieNoVcpu,
    zombieTcb := J.zombieTcb, bufOff := J.bufOff, vsOk := J.vsOk, bufAl := J.bufAl,
    zombieBnd := J.zombieBnd, devUtOff := J.devUtOff, sidle := J.sidle, capTy := J.capTy,
    scCpu := J.scCpu, scNZ := J.scNZ, vcRun := J.vcRun, vcSym1 := vcSym1, runVcpu := J.runVcpu,
    vcSym2 := vcSym2, blkQ := J.blkQ, heapWin := heapWin, coresAll := coresAll,
    ptCapIn := ptCapIn, symL := symL, fhOK := fhOK, vfh := vfh, zwf := zwf, schedValid := schedValid,
    utWin := utWin, devWin := devWin, vcBack := vcBack, runBack := runBack, vcSnap := vcSnap,
    vcOS := vcOS, userFr := userFr, frTh := frTh, bfSpec := bfSpec, curVcpuNone := J.curVcpuNone,
    ipcSorted := J.ipcSorted, activeReplyScs := J.activeReplyScs, bufVs := J.bufVs,
    domOK := J.domOK, ipiZero := J.ipiZero, j5 := J.j5, j7 := J.j7 }

omit [J7PpA st J7] [J7FrA st J7] in
theorem JStage3VcpuCoreA.toJA_vcpuA {hw' : HwRootA} {a' : A} {σ' : Fl4SpecA64.State Unit}
    (J0 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (J' : JStage3VcpuCoreA st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a' σ' m)
    (hSV' : SchedValidA σ') (R6' : VcpuRec6A st { Z with hw := hw' } H OS Bf s' σ')
    (osk : OSKeep st OS s s') (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s') :
    JStage3A st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a' σ' m :=
  have capE : ∀ y ∈ OS, capA st s' y = capA st s y := fun y hy => osk.capA hy
  J'.toJA sysl R6'.vcSym1 R6'.vcSym2 J0.heapWin J0.coresAll
    (fun y hy => by have := J0.ptCapIn y hy; rwa [capAtA_eq, capE y (J0.j5.2.1 y hy), ← capAtA_eq])
    symL
    (fun t ht => by rw [capE _ (J0.j5.2.1 _ (isSlot_fhA ((J0.sr.thT t).2 ht)))]; exact J0.fhOK t ht)
    (J0.vfh.keepW (th := Z.th) (fun t ht => (J0.sr.thT t).2 ht) (fun y hy => capE y (J0.j5.2.1 y hy)))
    (fun y hy p zt n hc => J0.zwf y hy p zt n ((capE y (J0.j5.2.1 y hy)).symm.trans hc))
    hSV' (J0.utWin.keepA capE) (J0.devWin.keepA capE)
    R6'.vcBack R6'.runBack R6'.snap R6'.vcOS R6'.userFr R6'.frTh R6'.bfSpec

omit [J7PpA st J7] [J7FrA st J7] in
theorem JStage3VcpuCoreA.scFoot_heapPA
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {b : U64} (h : ScFootA Z.C m σ b) :
    ∃ c ∈ Z.C, ∃ z, H c = some (.sc z) ∧ InSC c (H.scBits c) b := by
  obtain ⟨c, hc, x, k, hk, h1, h2⟩ := h
  have hcH : c ∈ H.scs := by rw [J.scs]; exact hc
  obtain ⟨z, hz⟩ := hcH
  refine ⟨c, hc, z, hz, h1, lt_of_lt_of_le h2 ?_⟩
  have := (J.scSize c hc x k hk).1
  exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) this) _

omit [J7PpA st J7] [J7FrA st J7] in
theorem JStage3VcpuCoreA.vr_keepA
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hr : ∀ r ∈ Rp, L.mem s' (Fl4ProofsA64.P1.rTcbA r) = L.mem s (Fl4ProofsA64.P1.rTcbA r))
    (hs : ∀ t ∈ Z.T, L.mem s' (stA t) = L.mem s (stA t)) : ∀ sc ∈ Z.C, ∀ r ∈ stack sc, RBlk st s' r := by
  intro sc hc r h
  have mR : r ∈ Rp := (J.reply.stackRel sc hc).2.1 r h
  have old := J.vr sc hc r h
  have mt : L.mem s (Fl4ProofsA64.P1.rTcbA r) ∈ Z.T := by
    rw [← J.tcbs]
    exact (J.ent.bxi.2.2.1.2.1.back r (J.utIpc.reply r mR) old.tcb).2.1
  exact ⟨by rw [hr r mR]; exact old.tcb, by rw [hr r mR, hs _ mt]; exact old.blk⟩

omit [J7PpA st J7] in
private theorem vcpuWr_inHeapA
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {regWr : Bool} {b : U64} (hb : VcpuWrFootA st regWr Z OS s b) :
    (∃ v ∈ Z.V, H v = some (.other 12) ∧ v.val ≤ b.val ∧ b.val < v.val + 4096) ∨
    (∃ t ∈ Z.T, H t = some .tcb ∧ ∃ K : U64,
      ((256 ≤ K.val ∧ K.val < 3328) ∨ K.val = 3664 ∨ K.val = 3672) ∧
      b.val = t.val + K.val) ∨
    (∃ ptr bits, H ptr = some (.other bits) ∧ ptr.val ≤ b.val ∧ b.val < ptr.val + 2 ^ bits) := by
  obtain ⟨_, _, -, arm, -, fo, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
  rcases hb with hvc | ⟨t, ht, K, -, hK, rfl⟩ | ⟨y, hy, ptr, sz, r, mp, ept, asid, va, bits, hc, hbits, -, h1, h2⟩
  · have hvcW : VcW Z.V b := by cases regWr <;> [exact hvc.in_vcW; exact hvc]
    obtain ⟨v, hv, o, ho, -, rfl⟩ := hvcW
    have hH := arm.vh v hv
    have hfit := J.ent.heap.fits v _ hH
    simp only [HKind.bits, Nat.reducePow] at hfit
    have ev : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact Or.inl ⟨v, hv, hH, by omega, by omega⟩
  · have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    have hfit := J.ent.heap.fits t .tcb htH
    simp only [HKind.bits, Nat.reducePow] at hfit
    have hKv : (256 ≤ K.val ∧ K.val < 3328) ∨ K.val = 3664 ∨ K.val = 3672 := by
      rcases hK with h | rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have ev : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact Or.inr (Or.inl ⟨t, ht, htH, K, hKv, ev⟩)
  · obtain ⟨q, z, hq, hbz, hq1, hq2⟩ := (fo y hy ptr sz r mp ept asid va hc bits hbits).obj
    exact Or.inr (Or.inr ⟨q, z, hq, by omega, by omega⟩)

omit [J7PpA st J7] in
/-- No `OS` slot word lies in `VcpuWrNoStA` (core). -/
theorem os_off_vcpuWrCoreA
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hVcOS : ∀ b, VcW Z.V b → ¬ InOS OS b)
    (hFrOff : FrOff st Z.Cs OS (L.ksb s) s)
    {regWr : Bool} {y b : U64} (hy : y ∈ OS) (h1 : y.val ≤ b.val) (h2 : b.val < y.val + 32) :
    ¬ VcpuWrFootA st regWr Z OS s b := by
  intro hw
  obtain ⟨_, _, -, arm, -, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
  rcases hw with hvc | ⟨t, ht, K, -, hK, rfl⟩ | ⟨u, hu, ptr, sz, r, mp, ept, asid, va, bits, hc, hbits, -, hb1, hb2⟩
  · exact hVcOS b (by cases regWr <;> [exact hvc.in_vcW; exact hvc]) ⟨y, hy, h1, h2⟩
  · have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    have hfit := J.ent.heap.fits t .tcb htH
    simp only [HKind.bits, Nat.reducePow] at hfit
    have hKv : (256 ≤ K.val ∧ K.val < 3328) ∨ K.val = 3664 ∨ K.val = 3672 := by
      rcases hK with h | rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have ev : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨-, q, k, hq, hqy, hqhi, hqt, -⟩ := arm.case.slot y hy
    by_cases hqt' : q = t
    · subst hqt'; rw [htH] at hq; cases hq; have := hqt rfl; omega
    · have hd := J.ent.heap.disj q k t .tcb hq htH hqt'
      change q.val + 2 ^ k.bits ≤ t.val ∨ t.val + 4096 ≤ q.val at hd
      have hK4 : K.val < 4096 := by omega
      rcases hd with hd | hd <;> omega
  · have hfo := (hFrOff u hu ptr sz r mp ept asid va hc bits hbits).1 y hy
    omega

omit [J7PpA st J7] in
/-- No `OS` slot word lies in `VcpuWrNoStA`. -/
theorem os_off_vcpuWrA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hVcOS : ∀ b, VcW Z.V b → ¬ InOS OS b)
    (hFrOff : FrOff st Z.Cs OS (L.ksb s) s)
    {regWr : Bool} {y b : U64} (hy : y ∈ OS) (h1 : y.val ≤ b.val) (h2 : b.val < y.val + 32) :
    ¬ VcpuWrFootA st regWr Z OS s b :=
  os_off_vcpuWrCoreA J.toVcpuCoreA hVcOS hFrOff hy h1 h2

omit [J7PpA st J7] in
/-- `WritesIn st s s' (VcpuWrNoStA st Z OS s)` preserves `OSKeep` (core). -/
theorem osKeep_of_vcpuWrCoreA
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hVcOS : ∀ b, VcW Z.V b → ¬ InOS OS b)
    (hFrOff : FrOff st Z.Cs OS (L.ksb s) s)
    {regWr : Bool} (w : WritesIn st s s' (VcpuWrFootA st regWr Z OS s)) : OSKeep st OS s s' := by
  obtain ⟨_, _, -, arm, -, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
  intro y hy
  have hal := (arm.case.slot y hy).1
  have hfit := J.ent.os.fit y hy
  have step : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa y o) = L.mem s (wa y o) := fun o ho h8 => by
    have ev : (wa y o).val = y.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    refine w.mem_eq (by show (wa y o).val % 8 = 0; rw [ev]; omega) ?_
    exact os_off_vcpuWrCoreA J hVcOS hFrOff hy (by omega) (by omega)
  refine ⟨?_, step 8#u64 (by simp) (by simp), step 16#u64 (by simp) (by simp), step 24#u64 (by simp) (by simp)⟩
  have h0 := step 0#u64 (by simp) (by simp)
  rwa [wa_zeroVcA] at h0

omit [J7PpA st J7] in
/-- `WritesIn st s s' (VcpuWrNoStA st Z OS s)` preserves `OSKeep`. -/
theorem osKeep_of_vcpuWrA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hVcOS : ∀ b, VcW Z.V b → ¬ InOS OS b)
    (hFrOff : FrOff st Z.Cs OS (L.ksb s) s)
    {regWr : Bool} (w : WritesIn st s s' (VcpuWrFootA st regWr Z OS s)) : OSKeep st OS s s' :=
  osKeep_of_vcpuWrCoreA J.toVcpuCoreA hVcOS hFrOff w

omit [J7PpA st J7] in
/-- Any word in a non-TCB, non-`.other` heap object (`ep`, `ntfn`, `reply`, `sc`) is off `VcpuWrNoStA` (core). -/
theorem heapObj_off_vcpuWrCoreA
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {regWr : Bool} {p b : U64} {k : HKind} (hp : H p = some k)
    (hnt : k ≠ .tcb) (hno : ∀ bits, k ≠ .other bits)
    (h1 : p.val ≤ b.val) (h2 : b.val < p.val + 2 ^ k.bits) :
    ¬ VcpuWrFootA st regWr Z OS s b := by
  intro hw
  rcases vcpuWr_inHeapA J hw with ⟨v, -, hvH, hv1, hv2⟩ | ⟨t, -, htH, K, hK, ev⟩ | ⟨ptr, bits, hpH, hp1, hp2⟩
  · have hne : p ≠ v := fun e => by rw [e, hvH] at hp; exact hno 12 (Option.some.inj hp).symm
    have hd := J.ent.heap.disj p k v (.other 12) hp hvH hne
    change p.val + 2 ^ k.bits ≤ v.val ∨ v.val + 4096 ≤ p.val at hd
    rcases hd with hd | hd <;> omega
  · have hne : p ≠ t := fun e => by rw [e, htH] at hp; exact hnt (Option.some.inj hp).symm
    have hd := J.ent.heap.disj p k t .tcb hp htH hne
    change p.val + 2 ^ k.bits ≤ t.val ∨ t.val + 4096 ≤ p.val at hd
    have hK4 : K.val < 4096 := by omega
    rcases hd with hd | hd <;> omega
  · have hne : p ≠ ptr := fun e => by rw [e, hpH] at hp; exact hno bits (Option.some.inj hp).symm
    have hd := J.ent.heap.disj p k ptr (.other bits) hp hpH hne
    change p.val + 2 ^ k.bits ≤ ptr.val ∨ ptr.val + 2 ^ bits ≤ p.val at hd
    rcases hd with hd | hd <;> omega

omit [J7PpA st J7] in
/-- Any word in a non-TCB, non-`.other` heap object (`ep`, `ntfn`, `reply`, `sc`) is off `VcpuWrNoStA`. -/
theorem heapObj_off_vcpuWrA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {regWr : Bool} {p b : U64} {k : HKind} (hp : H p = some k)
    (hnt : k ≠ .tcb) (hno : ∀ bits, k ≠ .other bits)
    (h1 : p.val ≤ b.val) (h2 : b.val < p.val + 2 ^ k.bits) :
    ¬ VcpuWrFootA st regWr Z OS s b :=
  heapObj_off_vcpuWrCoreA J.toVcpuCoreA hp hnt hno h1 h2

omit [J7PpA st J7] in
/-- Any TCB scheduler word (`3328 ≤ K < 3664`) is off `VcpuWrNoStA` (core). -/
theorem tcbSched_off_vcpuWrCoreA
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {regWr : Bool} {t K : U64} (ht : t ∈ Z.T) (h1 : 3328 ≤ K.val) (h2 : K.val < 3664) :
    ¬ VcpuWrFootA st regWr Z OS s (wa t K) := by
  intro hw
  have htH : H t = some .tcb := show t ∈ H.tcbs by rw [J.tcbs]; exact ht
  have hfit := J.ent.heap.fits t .tcb htH
  change t.val + 4096 ≤ 2 ^ 64 at hfit
  have ev0 : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  rcases vcpuWr_inHeapA J hw with ⟨v, -, hvH, hv1, hv2⟩ | ⟨t', -, ht'H, K', hK', ev'⟩ | ⟨ptr, bits, hpH, hp1, hp2⟩
  · have hne : t ≠ v := fun e => by rw [e, hvH] at htH; cases htH
    have hd := J.ent.heap.disj t .tcb v (.other 12) htH hvH hne
    change t.val + 4096 ≤ v.val ∨ v.val + 4096 ≤ t.val at hd
    rcases hd with hd | hd <;> omega
  · by_cases he : t = t'
    · subst he; omega
    · have hd := J.ent.heap.disj t .tcb t' .tcb htH ht'H he
      change t.val + 4096 ≤ t'.val ∨ t'.val + 4096 ≤ t.val at hd
      have hK4 : K'.val < 4096 := by omega
      rcases hd with hd | hd <;> omega
  · have hne : t ≠ ptr := fun e => by rw [e, hpH] at htH; cases htH
    have hd := J.ent.heap.disj t .tcb ptr (.other bits) htH hpH hne
    change t.val + 4096 ≤ ptr.val ∨ ptr.val + 2 ^ bits ≤ t.val at hd
    rcases hd with hd | hd <;> omega

omit [J7PpA st J7] in
/-- Any TCB scheduler word (`3328 ≤ K < 3664`) is off `VcpuWrNoStA`. -/
theorem tcbSched_off_vcpuWrA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {regWr : Bool} {t K : U64} (ht : t ∈ Z.T) (h1 : 3328 ≤ K.val) (h2 : K.val < 3664) :
    ¬ VcpuWrFootA st regWr Z OS s (wa t K) :=
  tcbSched_off_vcpuWrCoreA J.toVcpuCoreA ht h1 h2

/-- Every `VcpuWrNoStA` word is completely off the kernel-state block `[ksb, ksb + 788736)` (core). -/
theorem ks_off_vcpuWrCoreA
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {regWr : Bool} {b : U64} (h1 : (L.ksb s).val ≤ b.val) (h2 : b.val < (L.ksb s).val + 788736) :
    ¬ VcpuWrFootA st regWr Z OS s b := by
  intro hw
  obtain ⟨_, _, -, -, -, apart⟩ := J7PpA.core (st := st) _ _ _ _ _ _ J.j7
  obtain ⟨_, Ub, -, arm, -, -, -, frub, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
  have hksw := J.ent.ksw
  rcases hw with hvc | ⟨t, ht, K, -, hK, rfl⟩ | ⟨u, hu, ptr, sz, r, mp, ept, asid, va, bits, hc, hbits, hal, hb1, hb2⟩
  · have hvcW : VcW Z.V b := by cases regWr <;> [exact hvc.in_vcW; exact hvc]
    obtain ⟨v, hv, o, ho, -, rfl⟩ := hvcW
    have hH := arm.vh v hv
    have hfit := J.ent.heap.fits v _ hH
    change v.val + 4096 ≤ 2 ^ 64 at hfit
    have ev : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    rcases arm.kb.ksIn v 12 hH with g | g | ⟨g1, g2⟩ | ⟨g1, g2⟩
    · omega
    · omega
    · let d : U64 := ⟨BitVec.ofNat 64 (v.val - (L.ksb s).val)⟩
      have hd : d.val = v.val - (L.ksb s).val := by
        show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have heq : wa (L.ksb s) d = v := by
        apply UScalar.eq_of_val_eq; rw [wa_valm, hd]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hvw : VcW Z.V v := ⟨v, hv, 0#u64, by simp, by simp, (wa_zeroVcA v).symm⟩
      exact apart v hvw d (by omega) heq
    · omega
  · have htH : H t = some .tcb := show t ∈ H.tcbs by rw [J.tcbs]; exact ht
    have hfit := J.ent.heap.fits t .tcb htH
    change t.val + 4096 ≤ 2 ^ 64 at hfit
    have hKv : K.val < 4096 := by
      rcases hK with h | rfl | rfl
      · omega
      · decide
      · decide
    have ev : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    rcases arm.kb.ks t .tcb htH (fun _ e => by cases e) with g | g
    · change t.val + 4096 ≤ (L.ksb s).val at g; omega
    · omega
  · have hbUb : b ∈ Ub := frub u hu ptr sz r mp ept asid va hc bits hbits b hal hb1 hb2
    rcases arm.kb.ksU b hbUb with g | g <;> omega

/-- Every `VcpuWrNoStA` word is completely off the kernel-state block `[ksb, ksb + 788736)`. -/
theorem ks_off_vcpuWrA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {regWr : Bool} {b : U64} (h1 : (L.ksb s).val ≤ b.val) (h2 : b.val < (L.ksb s).val + 788736) :
    ¬ VcpuWrFootA st regWr Z OS s b :=
  ks_off_vcpuWrCoreA J.toVcpuCoreA h1 h2

omit [J7PpA st J7] [J7FrA st J7] in
/-- Every `VsR (L.ksb s) Pt` word (under any `VrOK` with `FrUb st Ub' OS s`) is off `VcpuWrNoStA` (core). -/
theorem vsr_off_vcpuWrCoreA
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {Pt Ub' : Set U64}
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub' (L.ksb s) Pt)
    (hFrUb : FrUb st Ub' OS s)
    {regWr : Bool} {b : U64} (hb : VsR (L.ksb s) Pt b) :
    ¬ VcpuWrFootA st regWr Z OS s b := by
  intro hw
  rcases hw with hvc | ⟨t, ht, K, -, hK, rfl⟩ | ⟨u, hu, ptr, sz, r, mp, ept, asid, va, bits, hc, hbits, hal, hb1, hb2⟩
  · exact vr.vc b hb (by cases regWr <;> [exact hvc.in_vcW; exact hvc])
  · have htH : H t = some .tcb := show t ∈ H.tcbs by rw [J.tcbs]; exact ht
    have hfit := J.ent.heap.fits t .tcb htH
    change t.val + 4096 ≤ 2 ^ 64 at hfit
    have hKv : K.val < 4096 := by
      rcases hK with h | rfl | rfl
      · omega
      · decide
      · decide
    have ev : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨-, p, k, hp, hk, hin⟩ := vr.om (wa t K) hb
    have hne : p ≠ t := fun e => by
      rw [e, htH] at hp
      rcases hk with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, -⟩ <;> cases hp
    have hd := J.ent.heap.disj p k t .tcb hp htH hne
    unfold InObj at hin; change p.val + 2 ^ k.bits ≤ t.val ∨ t.val + 4096 ≤ p.val at hd
    rcases hd with hd | hd <;> omega
  · exact vr.ub b hb (hFrUb u hu ptr sz r mp ept asid va hc bits hbits b hal hb1 hb2)

omit [J7PpA st J7] [J7FrA st J7] in
/-- Every `VsR (L.ksb s) Pt` word (under any `VrOK` with `FrUb st Ub' OS s`) is off `VcpuWrNoStA`. -/
theorem vsr_off_vcpuWrA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {Pt Ub' : Set U64}
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub' (L.ksb s) Pt)
    (hFrUb : FrUb st Ub' OS s)
    {regWr : Bool} {b : U64} (hb : VsR (L.ksb s) Pt b) :
    ¬ VcpuWrFootA st regWr Z OS s b :=
  vsr_off_vcpuWrCoreA J.toVcpuCoreA vr hFrUb hb

omit [J7PpA st J7] in
/-- Every `VsR (L.ksb s) (utVsPtA st Pp Tb Lv s)` word is off `VcpuWrNoStA` (core). -/
theorem utVs_off_vcpuWrCoreA
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {regWr : Bool} {b : U64} (hb : VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b) :
    ¬ VcpuWrFootA st regWr Z OS s b := by
  obtain ⟨Pt, Ub, vr, -, -, -, -, frub, -, -, hut⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
  have hsub := hut Pp Tb Lv J.ent.vs
  have hbPt : VsR (L.ksb s) Pt b := by
    rcases hb with ⟨p, hp, o, ho1, ho2, rfl⟩ | has
    · exact Or.inl ⟨p, hsub hp, o, ho1, ho2, rfl⟩
    · exact Or.inr has
  exact vsr_off_vcpuWrCoreA J vr frub hbPt

omit [J7PpA st J7] in
/-- Every `VsR (L.ksb s) (utVsPtA st Pp Tb Lv s)` word is off `VcpuWrNoStA` (via `J7FrA.fr`). -/
theorem utVs_off_vcpuWrA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {regWr : Bool} {b : U64} (hb : VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b) :
    ¬ VcpuWrFootA st regWr Z OS s b :=
  utVs_off_vcpuWrCoreA J.toVcpuCoreA hb

omit [J7PpA st J7] in
/-- Every `VcpuStateSnapA` word (`v + 16`, `v + 32`, `v + 40`, `v + 64 + 8*i` for `i < 64`)
is off `VcpuWrNoStA` (core). -/
theorem vcpuSnap_off_vcpuWrCoreA
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {v o : U64} (hv : v ∈ Z.V) (ho1 : 16 ≤ o.val) (ho2 : o.val < 4096) (ho24 : o.val ≠ 24) :
    ¬ VcpuWrNoStA st Z OS s (wa v o) := by
  intro hw
  obtain ⟨_, Ub, -, arm, -, fo, -, frub, -, vcub⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
  have hH := arm.vh v hv
  have hfit := J.ent.heap.fits v _ hH
  simp only [HKind.bits] at hfit
  have ev0 : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  rcases hw with hvc | ⟨t, ht, K, -, hK, e⟩ | ⟨u, hu, ptr, sz, r, mp, ept, asid, va, bits, hc, hbits, hal, hb1, hb2⟩
  · rcases hvc with ⟨v', hv', e | e | e⟩
    · have hv'H := arm.vh v' hv'
      by_cases he : v = v'
      · subst he; have := congrArg UScalar.val e; omega
      · have hd := J.ent.heap.disj v (.other 12) v' (.other 12) hH hv'H he
        simp only [HKind.bits] at hd; have := congrArg UScalar.val e; omega
    · have hv'H := arm.vh v' hv'
      have hfit' := J.ent.heap.fits v' _ hv'H; change v'.val + 4096 ≤ 2 ^ 64 at hfit'
      have h8 : (8#u64).val = 8 := rfl
      have ev' : (wa v' 8#u64).val = v'.val + 8 := by rw [wa_valm, h8]; exact Nat.mod_eq_of_lt (by omega)
      by_cases he : v = v'
      · subst he; have := congrArg UScalar.val e; omega
      · have hd := J.ent.heap.disj v (.other 12) v' (.other 12) hH hv'H he
        change v.val + 4096 ≤ v'.val ∨ v'.val + 4096 ≤ v.val at hd; have := congrArg UScalar.val e; omega
    · have hv'H := arm.vh v' hv'
      have hfit' := J.ent.heap.fits v' _ hv'H; change v'.val + 4096 ≤ 2 ^ 64 at hfit'
      have h24 : (24#u64).val = 24 := rfl
      have ev' : (wa v' 24#u64).val = v'.val + 24 := by rw [wa_valm, h24]; exact Nat.mod_eq_of_lt (by omega)
      by_cases he : v = v'
      · subst he; have := congrArg UScalar.val e; omega
      · have hd := J.ent.heap.disj v (.other 12) v' (.other 12) hH hv'H he
        change v.val + 4096 ≤ v'.val ∨ v'.val + 4096 ≤ v.val at hd; have := congrArg UScalar.val e; omega
  · have htH : H t = some .tcb := show t ∈ H.tcbs by rw [J.tcbs]; exact ht
    have hfit_t := J.ent.heap.fits t .tcb htH; change t.val + 4096 ≤ 2 ^ 64 at hfit_t
    have hKv : K.val < 4096 := by
      rcases hK with h | rfl | rfl
      · omega
      · decide
      · decide
    have ev' : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have hne : v ≠ t := fun h => by rw [h, htH] at hH; cases hH
    have hd := J.ent.heap.disj v (.other 12) t .tcb hH htH hne
    change v.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ v.val at hd; have := congrArg UScalar.val e; omega
  · have hFr := fo u hu ptr sz r mp ept asid va hc bits hbits
    have h12 : 12 ≤ bits.val := by
      cases sz <;> simp only [capability.FrameSize.bits] at hbits <;> rw [← okinj hbits] <;> simp
    by_cases he : v = ptr
    · subst he
      obtain ⟨b0, k0, hb0, hbk, g1, g2⟩ := hFr.obj
      have h1 : 1 ≤ 2 ^ bits.val := Nat.one_le_two_pow
      have b0v : b0 = v := by
        by_contra hne
        have := J.ent.heap.disj b0 _ v _ hb0 hH hne
        simp only [HKind.bits] at this
        omega
      subst b0v
      rw [hH] at hb0
      have hk0 : k0 = 12 := HKind.other.inj (Option.some.inj hb0).symm
      have hbits12 : bits.val = 12 := by omega
      have hv_al : Aligned b0 := by
        have := J.ent.heap.align b0 _ hH; change b0.val % 4096 = 0 at this; show b0.val % 8 = 0; omega
      have hv_ub : b0 ∈ Ub := frub u hu b0 sz r mp ept asid va hc bits hbits b0 hv_al (le_refl _) (by rw [hbits12]; omega)
      exact vcub.1 b0 ⟨b0, hv, 0#u64, by simp, by simp, (wa_zeroVcA b0).symm⟩ hv_ub
    · have hd := hFr.off12 J.ent.heap h12 hH (Ne.symm he)
      omega

omit [J7PpA st J7] in
/-- Every `VcpuStateSnapA` word (`v + 16`, `v + 32`, `v + 40`, `v + 64 + 8*i` for `i < 64`)
is off `VcpuWrNoStA`. -/
theorem vcpuSnap_off_vcpuWrA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {v o : U64} (hv : v ∈ Z.V) (ho1 : 16 ≤ o.val) (ho2 : o.val < 4096) (ho24 : o.val ≠ 24) :
    ¬ VcpuWrNoStA st Z OS s (wa v o) :=
  vcpuSnap_off_vcpuWrCoreA J.toVcpuCoreA hv ho1 ho2 ho24

end disj

/-! ## Section 3: `BlkOK`, `SchedValidA`, `VcpuStateSnapA`, and `JStage3TA` transport across `VcpuWrNoStA` -/

section transport
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
  [J7PpA st J7] [J7FrA st J7]
  {s s' : S} {a a' : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

private theorem blkOK_of_vcpuWrNoStA
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {regWr : Bool} (w : WritesIn st s s' (VcpuWrFootA st regWr Z OS s)) :
    SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R ∧
    BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' := by
  have hsq := J.sq
  have hT := hsq.tcbs
  have hk := w.1
  have hc := w.2.1
  have fld : ∀ y ∈ H.tcbs, ∀ K : U64, 3328 ≤ K.val → K.val < 3664 → K.val % 8 = 0 →
      L.mem s' (wa y K) = L.mem s (wa y K) := fun y hy K h1 h2 h8 =>
    w.mem_eq (field_aligned (hT y hy) (by omega) h8) (tcbSched_off_vcpuWrCoreA J (J.tcbs ▸ hy) h1 h2)
  have nod : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o) := fun c hc' o ho h8 => by
    have hN := hsq.nodes c hc'
    refine w.mem_eq (nodeAt_aligned hN ho h8) ?_
    obtain ⟨nn, -, hkn, pcs⟩ := J.sr.toSchedSRN.csN
    have hcv : c.val < 128 := by have := (pcs c).1 hc'; omega
    have hv := nodeAt_valSc J.sr.ksFit hcv ho
    exact ks_off_vcpuWrCoreA J (by omega) (by omega)
  have curN : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s' (L.nodeAt s' (L.cpu s') o) = L.mem s (L.nodeAt s (L.cpu s) o) := fun o ho h8 => by
    rw [hc, nodeAt_of_ksb hk]; exact nod _ hsq.cur o ho h8
  have sig : ∀ b ∈ H.frame, L.mem s' b = L.mem s b := fun b hb => by
    obtain ⟨hal, p, k, hp, hkind, hin⟩ := hb
    refine w.mem_eq hal (heapObj_off_vcpuWrCoreA J hp ?_ ?_ hin.1 hin.2)
    · rcases hkind with rfl | ⟨_, rfl⟩ | ⟨rfl, -⟩ <;> intro e <;> cases e
    · intro bits; rcases hkind with rfl | ⟨_, rfl⟩ | ⟨rfl, -⟩ <;> intro e <;> cases e
  have epw : ∀ e, (H e = some .ep ∨ H e = some .ntfn) →
      L.mem s' (epHeadA e) = L.mem s (epHeadA e) ∧ L.mem s' (epTSA e) = L.mem s (epTSA e) := fun e he => by
    have step : ∀ (o : U64), o.val < 16 → o.val % 8 = 0 → L.mem s' (wa e o) = L.mem s (wa e o) := fun o ho h8 => by
      rcases he with hep | hnt
      · have hfit := J.ent.heap.fits e .ep hep; have hal := J.ent.heap.align e .ep hep
        change e.val + 16 ≤ 2 ^ 64 at hfit; change e.val % 16 = 0 at hal
        have ev : (wa e o).val = e.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        exact w.mem_eq (by show (wa e o).val % 8 = 0; rw [ev]; omega)
          (heapObj_off_vcpuWrCoreA J hep (by intro h; cases h) (fun _ h => by cases h) (by omega) (by change (wa e o).val < e.val + 16; omega))
      · have hfit := J.ent.heap.fits e .ntfn hnt; have hal := J.ent.heap.align e .ntfn hnt
        change e.val + 64 ≤ 2 ^ 64 at hfit; change e.val % 64 = 0 at hal
        have ev : (wa e o).val = e.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        exact w.mem_eq (by show (wa e o).val % 8 = 0; rw [ev]; omega)
          (heapObj_off_vcpuWrCoreA J hnt (by intro h; cases h) (fun _ h => by cases h) (by omega) (by change (wa e o).val < e.val + 64; omega))
    exact ⟨by unfold epHeadA layout.ep.HEAD; exact step 0#u64 (by decide) (by decide),
           by unfold epTSA layout.ep.TAIL_STATE; exact step 8#u64 (by decide) (by decide)⟩
  have hsb : ∀ y ∈ H.tcbs, L.mem s' (stA y) = L.mem s (stA y) ∧ L.mem s' (blockA y) = L.mem s (blockA y) :=
    fun y hy => ⟨by rw [stA_eq]; exact fld y hy _ (by simp) (by simp) (by simp),
      by rw [blockA_eq]; exact fld y hy _ (by simp) (by simp) (by simp)⟩
  have hact : L.actionW s' = L.actionW s := by
    unfold LawfulStore.actionW; exact curN _ (by rw [act_val]; omega) (by rw [act_val])
  have hnb : ∀ c, L.nodeBase s' c = L.nodeBase s c := fun c => by simp [LawfulStore.nodeBase, hk]
  obtain ⟨E0, EQ, w1, w2, w5, w3, w4, w6⟩ := hsq.eps
  have k3 := w6.2.2.1
  have ew : ∀ e ∈ E0, L.mem s' (epHeadA e) = L.mem s (epHeadA e) ∧ L.mem s' (epTSA e) = L.mem s (epTSA e) :=
    fun e he => epw e ((k3 e).1 he)
  have sq' : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R := by
    refine inv_of_agree hsq hk hc (fun y hy => ⟨?_, ?_⟩)
      (fun c hc' o h1 h2 _ => nod c hc' o h1 h2)
      (fun y hy => by rw [inqA_eq]; exact fld y hy _ (by simp) (by simp) (by simp))
      (fun y hy => by unfold affA; exact fld y hy _ (by simp) (by simp) (by simp))
      (fun y hy => Or.inl (by unfold prioA; exact fld y hy _ (by simp) (by simp) (by simp)))
      (by rw [hact]; exact hsq.action) hsb
      (by rw [hact]; intro haT; rw [(hsb _ haT).1]; exact hsq.actOK haT) ?_
      (by rw [curN _ (by rw [curth0]; omega) (by rw [curth0])]; exact hsq.curT)
      (by rw [curN _ (by rw [idle8]; omega) (by rw [idle8])]; exact hsq.idleT)
    · rw [nextA_eq']; exact fld y hy _ (by simp [nextOff]) (by simp [nextOff]) (by simp [nextOff])
    · rw [prevA_eq']; exact fld y hy _ (by simp [prevOff]) (by simp [prevOff]) (by simp [prevOff])
    refine ⟨E0, EQ, fun e he => ?_, w2, w5, fun e he y hy => ?_, fun y hy hyX hb => ?_,
      w6.agree (fun y hy => Or.inl hy) (fun y hy _ _ => hsb y hy) (fun _ _ _ hy => hy)
        (fun e he y hy => (hsb y ((w1 e he).2.2.mem y hy)).1)
        (fun e he _ => by simp only [LawfulStore.epState, (ew e he).2])
        (fun e he h0 => Or.inl ⟨h0, by simp only [LawfulStore.epState, (ew e he).2]⟩)⟩
    · obtain ⟨hE, hEN, hq⟩ := w1 e he
      have eq : L.epQ s' e = L.epQ s e := by simp only [LawfulStore.epQ, (ew e he).1, (ew e he).2]
      refine ⟨hE, ⟨fun c hc' => by rw [hnb]; exact hEN.1 c hc', by rw [hk]; exact hEN.2⟩, ?_⟩
      rw [eq]
      exact ⟨hq.nodup, hq.mem, hq.head, hq.last, hq.seg.congr fun y hy =>
        ⟨by rw [prevA_eq']; exact fld y (hq.mem y hy) _ (by simp [prevOff]) (by simp [prevOff]) (by simp [prevOff]),
         by rw [nextA_eq']; exact fld y (hq.mem y hy) _ (by simp [nextOff]) (by simp [nextOff]) (by simp [nextOff])⟩⟩
    · have hyT := (w1 e he).2.2.mem y hy; rw [(hsb y hyT).1, (hsb y hyT).2]; exact w3 e he y hy
    · rw [(hsb y hy).1] at hb; rw [(hsb y hy).2]; exact w4 y hy hyX hb
  obtain ⟨-, hB, hX, hSg, hS⟩ := J.ent.bxi
  have hsc : ∀ y ∈ H.tcbs, L.mem s' (scA y) = L.mem s (scA y) := fun y hy => by
    rw [scA_eq]; exact fld y hy _ (by simp) (by simp) (by simp)
  have hst : ∀ y ∈ H.tcbs, L.mem s' (stA y) = L.mem s (stA y) := fun y hy => (hsb y hy).1
  have hinq : ∀ y ∈ H.tcbs, L.mem s' (inqA y) = L.mem s (inqA y) := fun y hy => by
    rw [inqA_eq]; exact fld y hy _ (by simp) (by simp) (by simp)
  have ec : L.curW s' = L.curW s := by
    unfold LawfulStore.curW; exact curN _ (by rw [curth0]; omega) (by rw [curth0])
  have ei : L.idleW s' = L.idleW s := by
    unfold LawfulStore.idleW; exact curN _ (by rw [idle8]; omega) (by rw [idle8])
  have ecs : L.cscW s' = L.cscW s := by
    unfold LawfulStore.cscW LawfulStore.nodeA
    exact curN _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
  have hB' : BoundInv st H.tcbs Ac s' :=
    hB.mk' hsc (fun y hy hf => Or.inl (by rw [← hinq y hy]; exact hf))
      (fun y hy hf => Or.inr (Or.inl (by rw [← hinq y hy]; exact hf)))
      (fun haT => by rw [hact] at haT ⊢; exact ⟨haT, hB.act haT⟩)
      (by rw [ei]; exact ⟨hsq.idleT, hB.idle⟩)
      (fun h0' => by rw [hact] at h0'; rw [ec]; exact ⟨hsq.curT, hB.resume h0'⟩)
      (hB.nb ei (hst _ hsq.idleT))
      (fun y hy hS0 _ => Or.inl (Sch.of_eq (fun hf => by rwa [hinq y hy] at hf)
        (fun hf => by rwa [hinq y hy] at hf) hact ei ec (hst y hy) hS0))
  have tm := hX.2.2.tm
  have tmo : TimerOK st H.tcbs Z.Cs s' := by
    refine ⟨fun c hc' => (tm.npl c hc').ksb hk, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_,
      fun c hc' => ?_, fun c hc' => ?_, fun y hy hd c hcv => ?_, fun y hy => ?_, fun y hy => ?_, fun c hc' => ?_⟩
    · rw [show tlA y = wa y 3544#u64 from rfl, fld y hy _ (by simp) (by simp) (by simp)]; exact tm.lt y hy
    · rw [show trA y = wa y 3552#u64 from rfl, fld y hy _ (by simp) (by simp) (by simp)]; exact tm.rt y hy
    · rw [show tpA y = wa y 3560#u64 from rfl, fld y hy _ (by simp) (by simp) (by simp)]; exact tm.pt y hy
    · rw [nodeAt_of_ksb hk, nod c hc' _ (by rw [timer_root_val]; omega) (by rw [timer_root_val])]; exact tm.root c hc'
    · rw [nodeAt_of_ksb hk, nod c hc' _ (by rw [timer_min_val]; omega) (by rw [timer_min_val])]; exact tm.min c hc'
    · rw [show tdA y = wa y 3528#u64 from rfl, fld y hy _ (by simp) (by simp) (by simp)] at hd
      rw [show thA y = wa y 3568#u64 from rfl, fld y hy _ (by simp) (by simp) (by simp)] at hcv
      exact tm.core y hy hd c hcv
    · rw [show dnA y = wa y 3576#u64 from rfl, fld y hy _ (by simp) (by simp) (by simp)]; exact tm.dn y hy
    · rw [show dpA y = wa y 3584#u64 from rfl, fld y hy _ (by simp) (by simp) (by simp)]; exact tm.dp y hy
    · rw [nodeAt_of_ksb hk, nod c hc' _ (by simp [layout.node.DEBUG_TCBS]) (by simp [layout.node.DEBUG_TCBS])]
      exact tm.dh c hc'
  have ntb : NtbOK st H.tcbs H.ntfns s' := fun n hn => by rw [sig _ (hX.1.ntB n hn).2]; exact hX.2.2.ntb n hn
  have rb : TimerRB st H.tcbs Z.Cs s' := hX.2.2.rb.congr
    ⟨fun y hy => fld y hy 3528#u64 (by simp) (by simp) (by simp),
     fun y hy => fld y hy 3544#u64 (by simp) (by simp) (by simp),
     fun y hy => fld y hy 3552#u64 (by simp) (by simp) (by simp),
     fun y hy => fld y hy 3560#u64 (by simp) (by simp) (by simp),
     fun y hy => fld y hy 3568#u64 (by simp) (by simp) (by simp),
     fun c hc' => by rw [nodeAt_of_ksb hk, nod c hc' _ (by rw [timer_root_val]; omega) (by rw [timer_root_val])],
     fun c hc' => by rw [nodeAt_of_ksb hk, nod c hc' _ (by rw [timer_min_val]; omega) (by rw [timer_min_val])]⟩
  have hX' : XInv st H.tcbs Z.Cs H.omega H.frame H.replies H.scs H.ntfns H.scBits s' :=
    hX.keep (fun r hr => ⟨sig _ (hX.1.tcbW hr), sig _ (hX.1.prevW hr), sig _ (hX.1.nextW hr)⟩)
      (fun c hc' => ⟨sig _ (hX.1.fixW c hc').1, sig _ (hX.1.fixW c hc').2⟩) hsc
      (fun y hy => by unfold replyA; exact fld y hy _ (by simp) (by simp) (by simp)) hst
      (by rw [ecs]; exact hX.2.2.cur) (fun c hc' => sig _ (hX.1.repW c hc'))
      (fun y hy => by unfold boundA; exact fld y hy _ (by simp) (by simp) (by simp))
      (fun n hn => sig _ (hX.1.ntW n hn)) ⟨tmo, ntb, rb, fun n hn => sig _ (hX.1.ntB n hn).2⟩
      (fun c hc' => sig _ (hX.1.snW c hc'))
      (fun y hy => by unfold yieldA; exact fld y hy _ (by simp) (by simp) (by simp))
      (fun c hc' => sig _ (hX.1.syW c hc'))
      (fun c hc' => sig _ (hX.1.mxW c hc')) ei
      (fun y hy => by unfold affA; exact fld y hy _ (by simp) (by simp) (by simp))
  have hS' : SCsOK st H.tcbs H.omega H.frame H.scs H.scBits Ac s' := by
    refine ⟨hS.sub, fun b hb => by rw [hk]; exact hS.ks b hb, fun o h1 h2 => by rw [hk]; exact hS.ksΩ o h1 h2,
      fun t ht hb hne => ?_, fun c hc' => (hS.all c hc').agree sig,
      fun c hc' => by rw [show L.rmax s' c = L.rmax s c from sig _ (hS.all c hc').2.1]; exact hS.act c hc',
      fun c hc' h1 => hS.spor c hc' (by rw [← sig _ (hS.spSg c hc')]; exact h1), hS.spSg,
      fun c hc' h1 => hS.rep c hc' (by rw [← sig _ (hS.repSg c hc')]; exact h1), hS.repSg,
      fun c hc' => by rw [hk]; exact hS.scKs c hc'⟩
    rw [hsc t ht] at hb hne ⊢; rw [ecs] at hne ⊢; exact hS.disj t ht hb hne
  have hSg' : SgOK st H.omega H.frame s' :=
    ⟨hSg.sub, fun b hb => by rw [hk]; exact hSg.ks b hb, fun o h1 h2 => by rw [hk]; exact hSg.ksΩ o h1 h2⟩
  exact ⟨sq', ⟨Z.Q, Z.R, sq'⟩, hB', hX', hSg', hS'⟩

/-- `SchedValidA` is preserved by any `VcpuSpecStepA` step. -/
theorem SchedValidA.of_vcpuStepA {σ σ' : Fl4SpecA64.State Unit} {regWr : Bool}
    (hSV : SchedValidA σ) (HS : VcpuSpecStepA H σ σ' regWr) : SchedValidA σ' := by
  refine hSV.congr HS.rq HS.rls HS.act HS.cur HS.idle HS.csc
    (fun p y k h => HS.keepObj h (fun _ e => by cases e) (fun _ e => by cases e))
    (fun t x h => ?_) (fun t x' h => ?_)
  · rcases HS.kh t with e | ⟨y, y', h1, h2, hk⟩ | ⟨_, _, h1, -⟩
    · exact ⟨x, by rw [e]; exact h, rfl⟩
    · rw [h] at h1; cases h1; exact ⟨y', h2, hk.sc⟩
    · rw [h] at h1; cases h1
  · rcases HS.kh t with e | ⟨y, y', h1, h2, hk⟩ | ⟨_, _, _, h2, -⟩
    · exact ⟨x', by rw [← e]; exact h, rfl, rfl⟩
    · rw [h] at h2; cases h2; exact ⟨y, h1, hk.state, hk.sc⟩
    · rw [h] at h2; cases h2

/-- (record edit #8b-C, item 17) A bound VCPU's `OWNER_CPU` word is `≤ 128`, from the snapshot at the state. -/
theorem JStage3TA.ownLeA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSnap : VcpuStateSnapA Z.V (L.mem s) σ) : ∀ v ∈ Z.V, (L.mem s (wa v 8#u64)).val ≤ 128 := fun v hv => by
  obtain ⟨x, hx, -⟩ := J.j.2.1.obj v hv
  exact (hSnap.snap v hv x hx).2.2.2.2

omit [J7PpA st J7] in
/-- `VcpuStateSnapA` is preserved across any `VcpuWrNoStA` + `VcpuSpecStepA` step (core). -/
theorem VcpuStateSnapA.of_vcpuStepCoreA
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSnap : VcpuStateSnapA Z.V (L.mem s) σ)
    (w : WritesIn st s s' (VcpuWrNoStA st Z OS s))
    (HS : VcpuSpecStepA H σ σ')
    (hOwn : ∀ v ∈ Z.V, (L.mem s' (wa v 8#u64)).val ≤ 128) :
    VcpuStateSnapA Z.V (L.mem s') σ' := by
  obtain ⟨_, _, -, arm, -, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
  refine ⟨fun v hv x' hkx' => ?_, fun v hv x' hkx' => ?_⟩
  · have hH := arm.vh v hv
    have hfit := J.ent.heap.fits v _ hH; have hal := J.ent.heap.align v _ hH
    simp only [HKind.bits] at hfit hal
    have keepO : ∀ o : U64, 16 ≤ o.val → o.val < 4096 → o.val % 8 = 0 → o.val ≠ 24 →
        L.mem s' (wa v o) = L.mem s (wa v o) := fun o h1 h2 h8 h24 => by
      have ev : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact w.mem_eq (by show (wa v o).val % 8 = 0; rw [ev]; omega) (vcpuSnap_off_vcpuWrCoreA J hv h1 h2 h24)
    rcases HS.kh (specPtr v) with e | ⟨_, _, _, h2, -⟩ | ⟨x0, x1, h1, h2, hreg, hvppi, hvgic, her, hoff, hout⟩
    · have h0 := hSnap.snap v hv x' (by rw [← e]; exact hkx')
      refine ⟨fun i hi => ?_, ?_, ?_, ?_, hOwn v hv⟩
      · have ho : (⟨BitVec.ofNat 64 (64 + 8 * i)⟩ : U64).val = 64 + 8 * i := by
          show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [keepO _ (by omega) (by omega) (by omega) (by omega)]; exact h0.1 i hi
      · rw [keepO 16#u64 (by simp) (by simp) (by simp) (by simp)]; exact h0.2.1
      · rw [keepO 32#u64 (by simp) (by simp) (by simp) (by simp)]; exact h0.2.2.1
      · rw [keepO 40#u64 (by simp) (by simp) (by simp) (by simp)]; exact h0.2.2.2.1
    · rw [hkx'] at h2; cases h2
    · rw [hkx'] at h2; cases h2
      have h0 := hSnap.snap v hv x0 h1
      refine ⟨fun i hi => ?_, ?_, ?_, ?_, hOwn v hv⟩
      · have ho : (⟨BitVec.ofNat 64 (64 + 8 * i)⟩ : U64).val = 64 + 8 * i := by
          show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [keepO _ (by omega) (by omega) (by omega) (by omega), h0.1 i hi]
        unfold fl4VcpuRegGet; rw [hreg, hvgic, her]
      · rw [keepO 16#u64 (by simp) (by simp) (by simp) (by simp), hvppi]; exact h0.2.1
      · rw [keepO 32#u64 (by simp) (by simp) (by simp) (by simp), hoff]; exact h0.2.2.1
      · rw [keepO 40#u64 (by simp) (by simp) (by simp) (by simp), hout]; exact h0.2.2.2.1
  · rcases HS.kh (specPtr v) with e | ⟨_, _, _, h2, -⟩ | ⟨x0, x1, h1, h2, -, -, -, -, -, hout⟩
    · exact hSnap.mask v hv x' (by rw [← e]; exact hkx')
    · rw [hkx'] at h2; cases h2
    · rw [hkx'] at h2; cases h2; rw [hout]; exact hSnap.mask v hv x0 h1

omit [J7PpA st J7] in
/-- `VcpuStateSnapA` is preserved across any `VcpuWrNoStA` + `VcpuSpecStepA` step. -/
theorem VcpuStateSnapA.of_vcpuStepA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSnap : VcpuStateSnapA Z.V (L.mem s) σ)
    (w : WritesIn st s s' (VcpuWrNoStA st Z OS s))
    (HS : VcpuSpecStepA H σ σ')
    (hOwn : ∀ v ∈ Z.V, (L.mem s' (wa v 8#u64)).val ≤ 128) :
    VcpuStateSnapA Z.V (L.mem s') σ' :=
  VcpuStateSnapA.of_vcpuStepCoreA J.toVcpuCoreA hSnap w HS hOwn

set_option maxHeartbeats 1600000 in
/-- **Master `JStage3VcpuCoreA` transport across any `VcpuWrFootA` + `VcpuSpecStepA` step**
(serves both `JStage3TA.of_vcpuStepA` and `JStage3A.of_vcpuStepA` without requiring `SActA σ`). -/
theorem JStage3VcpuCoreA.of_vcpuStepA
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (R6 : VcpuRec6A st Z H OS Bf s σ)
    {hw' : HwRootA} {regWr : Bool}
    (w : WritesIn st s s' (VcpuWrFootA st regWr Z OS s))
    (HS : VcpuSpecStepA H σ σ' regWr)
    (har : AR a' hw')
    (hUtVs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s' b = L.mem s b)
    (hVcCore : VcpuCoreA (L := L) { Z with hw := hw' } s' σ')
    (hVcRun : VcRunA st Z.T Z.V s')
    (hRunVcpu : RunVcpuInv st Z.T s')
    (hEpTcb : ∀ t ∈ Z.T, ∃ x, σ'.kheap (specPtr t) = some (.tcb x) ∧ TcbRelE Rp (L.mem s') t x)
    (hEpBuf : ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
      (L.mem s' (bufW bp.1 k)).bv = loadWordAt σ'.machineState.underlyingMemory (bufAddr bp.2 k.val) ∧
      (bufAddr bp.2 k.val).toNat % 8 = 0)
    (hDeadVcpu : ∀ v ∈ Z.V, DeadA st OS .vcpu s' v → ∀ x, σ'.kheap (specPtr v) = some (.archObj (.vcpu x)) →
      x.vcpuTcb = none)
    (hDeadTvcpu : ∀ t ∈ Z.T, DeadA st OS .tcb s' t → L.mem s' (wa t 3664#u64) = 0#u64)
    (hDeadVcRun : ∀ v ∈ Z.V, DeadA st OS .vcpu s' v → L.mem s' (wa v 24#u64) = 0#u64)
    (hZombNoVc : ZombieTcbNoVcpuA st OS s') :
    JStage3VcpuCoreA st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a' σ' m := by
  have hk := w.1
  have hc := w.2.1
  have osk := osKeep_of_vcpuWrCoreA J R6.vcOS R6.frOff w
  have capE : ∀ u ∈ OS, capA st s' u = capA st s u := fun u hu => by
    unfold capA; rw [(osk u hu).1, (osk u hu).2.1]
  obtain ⟨sq', bxi'⟩ := blkOK_of_vcpuWrNoStA J w
  have hT := J.sq.tcbs
  have tcbS : ∀ t ∈ Z.T, ∀ K : U64, 3328 ≤ K.val → K.val < 3664 → K.val % 8 = 0 →
      L.mem s' (wa t K) = L.mem s (wa t K) := fun t ht K h1 h2 h8 =>
    w.mem_eq (field_aligned (hT t (J.tcbs ▸ ht)) (by omega) h8) (tcbSched_off_vcpuWrCoreA J ht h1 h2)
  have ksK : ∀ o : U64, o.val < 788736 → o.val % 8 = 0 →
      L.mem s' (wa (L.ksb s) o) = L.mem s (wa (L.ksb s) o) := fun o ho h8 => by
    have hksw := J.ent.ksw; have hka := J.j.1.ksbAl
    have ev : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact w.mem_eq (by show (wa (L.ksb s) o).val % 8 = 0; rw [ev]; omega) (ks_off_vcpuWrCoreA J (by omega) (by omega))
  have nodK : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o) := fun c hc' o ho h8 => by
    have hN := J.sq.nodes c hc'
    obtain ⟨nn, -, hkn, pcs⟩ := J.sr.toSchedSRN.csN
    have hcv : c.val < 128 := by have := (pcs c).1 hc'; omega
    have hv := nodeAt_valSc J.sr.ksFit hcv ho
    exact w.mem_eq (nodeAt_aligned hN ho h8) (ks_off_vcpuWrCoreA J (by omega) (by omega))
  have slotK : ∀ y, SlotWA Z.th y → ∀ x, (x = y ∨ x = wa y 8#u64 ∨ x = wa y 16#u64 ∨ x = wa y 24#u64) →
      L.mem s' x = L.mem s x := by
    intro y hy x hx
    have hIs : IsSlotA Z.th y := by
      rcases hy with h | ⟨p, r, hp, idx, hl, rfl⟩
      · exact h
      · obtain ⟨e, hb, -⟩ := cn_slotV J.sr.place hp hl
        exact ⟨p, Or.inl ⟨r, hp, blvA idx, hb, e⟩⟩
    have hyOS : y ∈ OS := J.j5.2.1 y hIs
    rcases hx with hx | hx | hx | hx
    · rw [hx]; exact (osk y hyOS).1
    · rw [hx]; exact (osk y hyOS).2.1
    · rw [hx]; exact (osk y hyOS).2.2.1
    · rw [hx]; exact (osk y hyOS).2.2.2
  have scK : ∀ c ∈ Z.C, ∀ o : U64, o.val < 128 → o.val % 8 = 0 → L.mem s' (wa c o) = L.mem s (wa c o) := by
    intro c hc' o ho h8
    have hcH : c ∈ H.scs := by rw [J.scs]; exact hc'
    obtain ⟨z, hz⟩ := hcH
    have hmin := J.ent.heap.scmin c z hz
    have hfit := J.ent.heap.fits c (.sc z) hz; have hal := J.ent.heap.align c (.sc z) hz
    change c.val + 2 ^ z ≤ 2 ^ 64 at hfit; change c.val % 2 ^ z = 0 at hal
    have hpow : 128 ≤ 2 ^ z := by
      have : 2 ^ 7 ≤ 2 ^ z := Nat.pow_le_pow_right (by omega) hmin; simpa using this
    have h8div : 8 ∣ 2 ^ z := ⟨2 ^ (z - 3), by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; omega⟩
    have hc8 : c.val % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans h8div (Nat.dvd_iff_mod_eq_zero.mpr hal))
    have ev : (wa c o).val = c.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact w.mem_eq (by show (wa c o).val % 8 = 0; rw [ev]; omega)
      (heapObj_off_vcpuWrCoreA J hz (by intro e; cases e) (fun _ e => by cases e) (by omega) (by change (wa c o).val < c.val + 2 ^ z; omega))
  -- VSpace / page table preservation via `J7FrA`
  obtain ⟨Pt0, Ub0, vr0, -, -, -, link0, frub0, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
  have vsr0 : ∀ b, VsR (L.ksb s) Pt0 b → L.mem s' b = L.mem s b := fun b hb =>
    w.mem_eq (vr0.al b hb) (vsr_off_vcpuWrCoreA J vr0 frub0 hb)
  have vsfoot : ∀ b, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b → L.mem s' b = L.mem s b := fun b hb => by
    refine vsr0 b ?_
    rcases hb.vsR with ⟨p, hp, h⟩ | h
    · refine Or.inl ⟨p, link0 p ?_, h⟩
      rcases hp with hp | hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
    · exact Or.inr h
  have word : ∀ p, SchedPageA st Z OS s p → ∀ i : U64, i.val < 512 → L.mem s' (peAF p i) = L.mem s (peAF p i) :=
    fun p hp i hi => by
      refine vsr0 _ (Or.inl ⟨p, link0 p hp, core.num.U64.wrapping_mul i 8#u64, ?_, ?_, rfl⟩)
      · rw [wm8_valA hi]; omega
      · rw [wm8_valA hi]; omega
  have extfoot : ∀ b, ExtFootE Z.X Z.Y Z.T2 b → L.mem s' b = L.mem s b := fun b hb => by
    cases hb with
    | s2lo r i hr hi => exact word r (Or.inr (Or.inr (Or.inr (Or.inl hr)))) i hi
    | s2hi r i hr hi => exact word _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))))) i hi
    | s2pt t i ht hi => exact word t (Or.inr (Or.inr (Or.inl ht))) i hi
    | wl0 y hy => exact word y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy)))))) _ (by simp)
    | wlo y i hy hi => exact word y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy)))))) i (by omega)
  have j7' : J7 { Z with hw := hw' } H OS s' σ' m :=
    J7FrA.keepFr (st := st) Z hw' H OS s s' σ σ' m J.j7 hk osk
      (fun Pt Ub vr hfu b hb => w.mem_eq (vr.al b hb) (vsr_off_vcpuWrCoreA J vr hfu hb))
  have utVsK : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s' b = L.mem s b := fun b hb =>
    hUtVs b hb
  have ⟨vsTy', utVsEq⟩ := utVsPt_keepA J.ent.vs hk utVsK
  have ent' : EntryInvA3 st H Z.Cs OS U Ac Pp Tb Lv s' :=
    ⟨J.ent.heap, bxi', J.ent.os, J.ent.user.ksb hk, vsTy', by rw [hk]; exact J.ent.ksw⟩
  have vsOk' : UtVsOkA st H OS Z.V Pp Tb Lv s' := by
    unfold UtVsOkA; rw [hk, utVsEq]; exact J.vsOk
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have j5' : J5A st { Z with hw := hw' } H OS s' σ' m := by
    refine ⟨⟨MdbInvA.keepO hTr.lk hTr.tree J.j5.1.1 osk, IrqRunA.keepO hTr.lk J.j5.1.2.1 osk,
      HandlersActiveA.keepO hTr.lk J.j5.1.2.2 osk hk ?_⟩, J.j5.2.1,
      fun y hy hn => by rw [capE y hy]; exact J.j5.2.2 y hy hn⟩
    intro i hi
    have eI : irqStAddrA (L.ksb s) i = irqWordA (L.ksb s) i := rfl
    have hv := irqWordA_val J.sr.ksFit hi
    have hka := J.j.1.ksbAl
    rw [eI]
    exact w.mem_eq (by show (irqWordA (L.ksb s) i).val % 8 = 0; omega) (ks_off_vcpuWrCoreA J (by omega) (by omega))
  -- `StateRelA`, `CdtRelA`, `SchedRelA`, `IrqRelA`, `SchedRestA`, `VsRelA`, `ExtVsRelA`
  have stRel' : StateRelA Z.th (L.mem s') σ' := by
    refine ⟨fun p r hp => ?_, fun t ht => ?_⟩
    · obtain ⟨cs, hcs, hwf, hsl⟩ := J.j.1.st.cnode p r hp
      refine ⟨cs, HS.keepObj hcs (fun _ e => by cases e) (fun _ e => by cases e), hwf, fun idx hlen => ?_⟩
      have hsw : SlotWA Z.th (slotAddrA (specPtr p) (ofBl idx)) := Or.inr ⟨p, r, hp, idx, hlen, rfl⟩
      have hsr := hsl idx hlen
      unfold SlotRelA at hsr ⊢; unfold capAtA at hsr ⊢
      rw [slotK _ hsw _ (Or.inl rfl), slotK _ hsw _ (Or.inr (Or.inl rfl))]
      exact hsr
    · obtain ⟨x, hx, hsl⟩ := J.j.1.st.tcb t ht
      have ⟨x', hx', hk⟩ : ∃ x', σ'.kheap (specPtr t) = some (.tcb x') ∧ TcbKeepFieldsA x x' := by
        rcases HS.kh (specPtr t) with e | ⟨y, y', h1, h2, hk⟩ | ⟨_, _, h1, -⟩
        · exact ⟨x, by rw [e]; exact hx, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => id⟩⟩
        · rw [hx] at h1; cases h1; exact ⟨y', h2, hk⟩
        · rw [hx] at h1; cases h1
      refine ⟨x', hx', fun i hi => ?_⟩
      have hsw : SlotWA Z.th (slotAddrA (specPtr t) (BitVec.ofNat 64 i)) :=
        Or.inl ⟨t, Or.inr ⟨ht, i, hi, rfl⟩⟩
      have hsr := hsl i hi
      unfold SlotRelA at hsr ⊢; unfold capAtA at hsr ⊢
      rw [slotK _ hsw _ (Or.inl rfl), slotK _ hsw _ (Or.inr (Or.inl rfl))]
      simp only [tcbCnodeMap, hk.ctable, hk.vtable, hk.ipcfr, hk.fh, hk.th, hk.s2, hk.hv]; exact hsr
  have cdt' : CdtRelA st Z.th s' σ' Z.G := by
    have h0 := J.j.1.cdt
    have oskIs : OSKeep st {a | IsSlotA Z.th a} s s' := fun y hy => osk y (J.j5.2.1 y hy)
    have absIs : ∀ sl, AbsSlotA Z.th sl → IsSlotA Z.th (cslotAddrA sl) := fun sl hsl => by
      obtain ⟨p, hp1, hp2⟩ := hsl
      unfold cslotAddrA; rw [hp1]
      rcases hp2 with hcn | ⟨ht, i, hi, hidx⟩
      · obtain ⟨e, hb, -⟩ := cn_slotV J.sr.place hcn rfl
        exact ⟨p, Or.inl ⟨sl.2.length, hcn, blvA sl.2, hb, e⟩⟩
      · rw [hidx, ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega)]
        exact ⟨p, Or.inr ⟨ht, i, hi, rfl⟩⟩
    refine ⟨h0.tree.keepO oskIs, fun sl hsl => by rw [HS.cdt]; exact h0.cdt sl hsl,
      fun sl q hq => h0.cdt_slot sl q (by rw [← HS.cdt]; exact hq),
      fun sl hsl => by
        have hsw : IsSlotA Z.th (cslotAddrA sl) := absIs sl hsl
        rw [HS.orig]; unfold revA; rw [(oskIs _ hsw).2.2.2]; exact h0.orig sl hsl,
      h0.par_slot,
      fun a p hp => by
        obtain ⟨sl, hsl, ha⟩ := h0.par_slot a p hp
        have hcd := h0.cdt sl hsl
        rw [ha, hp] at hcd
        cases hcsl : σ.cdt sl with
        | none => rw [hcsl] at hcd; cases hcd
        | some q =>
          rw [hcsl] at hcd; simp at hcd
          have hqIs : IsSlotA Z.th p := hcd ▸ absIs q (h0.cdt_slot sl q hcsl).2
          unfold revA; rw [(oskIs p hqIs).2.2.2]; exact h0.prev a p hp⟩
  have irq' : IrqRelA (L.mem s') (L.ksb s') σ' := by
    have h0 := J.j.1.irq
    have hI : ∀ i : U64, i.val < 5376 → L.mem s' (irqWordA (L.ksb s') i) = L.mem s (irqWordA (L.ksb s) i) := fun i hi => by
      rw [hk]; have hv := irqWordA_val J.sr.ksFit hi; have hka := J.j.1.ksbAl
      exact w.mem_eq (by show (irqWordA (L.ksb s) i).val % 8 = 0; omega) (ks_off_vcpuWrCoreA J (by omega) (by omega))
    refine ⟨fun i hi => by rw [HS.irqS, hI i hi]; exact h0.st i hi,
      fun i hi => by rw [HS.irqN, hk]; exact h0.node i hi,
      fun i hi => by rw [HS.irqN, hk]; exact h0.nodeHi i hi⟩
  have hcore' : SchedCoreA st Z.T Z.Cs s' Z.Q Z.R := by
    have h0 := J.sr.core
    have haff : ∀ t ∈ Z.T, L.mem s' (affA t) = L.mem s (affA t) := fun t ht => by
      unfold affA; exact tcbS t ht _ (by decide) (by decide) (by decide)
    have hprio : ∀ t ∈ Z.T, L.mem s' (prioA t) = L.mem s (prioA t) := fun t ht => by
      unfold prioA; exact tcbS t ht _ (by decide) (by decide) (by decide)
    have hinq : ∀ t ∈ Z.T, L.mem s' (inqA t) = L.mem s (inqA t) := fun t ht => by
      unfold inqA; exact tcbS t ht _ (by decide) (by decide) (by decide)
    refine ⟨J.tcbs ▸ sq'.tcbs, fun c hc' => J.tcbs ▸ sq'.nodes c hc',
      fun t ht => by rw [haff t ht]; exact h0.aff t ht,
      fun t ht => by rw [hprio t ht]; exact h0.prio t ht,
      fun c hc' => J.tcbs ▸ sq'.ready c hc',
      fun c hc' => J.tcbs ▸ sq'.release c hc',
      fun c hc' p hp t ht => by
        have htT : t ∈ Z.T := ((h0.ready c hc').1.rel p hp).mem t ht
        rw [haff t htT, hprio t htT]; exact h0.inQ c hc' p hp t ht,
      fun c hc' t ht => by
        have htT : t ∈ Z.T := (h0.release c hc').mem t ht
        rw [haff t htT]; exact h0.inR c hc' t ht,
      fun t ht => by rw [hinq t ht, haff t ht, hprio t ht]; exact h0.queued t ht,
      fun t ht => by rw [hinq t ht, haff t ht]; exact h0.released t ht,
      fun t ht => by rw [haff t ht, hprio t ht]; exact h0.excl t ht⟩
  have hScInv' : ScInvA m σ' := by
    have h0 := J.sr.inv
    have hkhSc : ∀ p sc n', σ'.kheap p = some (.schedContext sc n') ↔ σ.kheap p = some (.schedContext sc n') := fun p sc n' =>
      ⟨fun h => HS.backObj h (fun _ e => by cases e) (fun _ e => by cases e),
       fun h => HS.keepObj h (fun _ e => by cases e) (fun _ e => by cases e)⟩
    have hkhTcb : ∀ p x, σ'.kheap p = some (.tcb x) → ∃ x0, σ.kheap p = some (.tcb x0) ∧
        x.tcbState = x0.tcbState ∧ x.tcbSchedContext = x0.tcbSchedContext ∧
        x.tcbDomain = x0.tcbDomain ∧ x.tcbPriority = x0.tcbPriority := fun p x hx => by
      rcases HS.kh p with e | ⟨x0, x1, h1, h2, hkf⟩ | ⟨_, _, _, h2, -⟩
      · exact ⟨x, by rw [← e]; exact hx, rfl, rfl, rfl, rfl⟩
      · rw [hx] at h2; cases h2; exact ⟨x0, h1, hkf.state, hkf.sc, hkf.dom, hkf.prio⟩
      · rw [hx] at h2; cases h2
    have hkhTcbF : ∀ p x0, σ.kheap p = some (.tcb x0) → ∃ x, σ'.kheap p = some (.tcb x) ∧
        x.tcbState = x0.tcbState ∧ x.tcbSchedContext = x0.tcbSchedContext ∧
        x.tcbDomain = x0.tcbDomain ∧ x.tcbPriority = x0.tcbPriority := fun p x0 hx0 => by
      rcases HS.kh p with e | ⟨y0, y1, h1, h2, hkf⟩ | ⟨_, _, h1, -⟩
      · exact ⟨x0, by rw [e]; exact hx0, rfl, rfl, rfl, rfl⟩
      · rw [hx0] at h1; cases h1; exact ⟨y1, h2, hkf.state, hkf.sc, hkf.dom, hkf.prio⟩
      · rw [hx0] at h1; cases h1
    have hrt_eq : ∀ u ∈ σ.releaseQueue, specRtA σ' u = specRtA σ u := fun u hu => by
      obtain ⟨x0, p, y, n', hx0, hsc0, hkp, hact⟩ := h0.relSc u hu
      have hne := J.sinv.rpos p y n' hkp hact
      obtain ⟨x, hx, -, hsc, -⟩ := hkhTcbF u x0 hx0
      rw [specRtA_of hx (hsc.trans hsc0) ((hkhSc p y n').mpr hkp) hne,
          specRtA_of hx0 hsc0 hkp hne]
    refine ⟨fun p y n' h => h0.refills p y n' ((hkhSc p y n').mp h),
      fun p y n' h => h0.rr p y n' ((hkhSc p y n').mp h),
      fun q x h => h0.ntfnIdle q x (HS.backObj h (fun _ e => by cases e) (fun _ e => by cases e)),
      fun q x h => h0.ntfnIdleOf q x (HS.backObj h (fun _ e => by cases e) (fun _ e => by cases e)),
      fun u hu => by
        rw [HS.rls] at hu
        obtain ⟨x0, p, y, n', hx0, hsc0, hkp, hact⟩ := h0.relSc u hu
        obtain ⟨x, hx, -, hsc, -⟩ := hkhTcbF u x0 hx0
        exact ⟨x, p, y, n', hx, hsc.trans hsc0, (hkhSc p y n').mpr hkp, hact⟩,
      by rw [HS.rls]; exact h0.sorted.imp_of_mem fun {a b} ha hb h => by rw [hrt_eq a ha, hrt_eq b hb]; exact h,
      fun u x p hx hsc => by
        obtain ⟨x0, hx0, -, hsc0, -⟩ := hkhTcb u x hx
        obtain ⟨y, n', h1, h2⟩ := h0.back u x0 p hx0 (hsc0.symm.trans hsc)
        exact ⟨y, n', (hkhSc p y n').mpr h1, h2⟩,
      fun u x p hx hsc hidle => by
        obtain ⟨x0, hx0, -, hsc0, -⟩ := hkhTcb u x hx
        exact h0.tcbScNotIdle u x0 p hx0 (hsc0.symm.trans hsc) hidle⟩
  have hRunQ' : RunQA σ' := by
    have h0 := J.sr.run
    refine ⟨fun d p t ht => ?_, fun t ht => ?_⟩
    · rw [HS.rq] at ht
      obtain ⟨x0, hx0, hrun0⟩ := h0.1 d p t ht
      rcases HS.kh t with e | ⟨y0, y1, h1, h2, hkf⟩ | ⟨_, _, h1, -⟩
      · exact ⟨x0, by rw [e]; exact hx0, hrun0⟩
      · rw [hx0] at h1; cases h1; exact ⟨y1, h2, by rw [hkf.state]; exact hrun0⟩
      · rw [hx0] at h1; cases h1
    · rw [HS.rls] at ht
      obtain ⟨x0, hx0, hrun0⟩ := h0.2 t ht
      rcases HS.kh t with e | ⟨y0, y1, h1, h2, hkf⟩ | ⟨_, _, h1, -⟩
      · exact ⟨x0, by rw [e]; exact hx0, hrun0⟩
      · rw [hx0] at h1; cases h1; exact ⟨y1, h2, by rw [hkf.state]; exact hrun0⟩
      · rw [hx0] at h1; cases h1
  have hRd' : RdA σ' := fun u x hx hin => by
    have ⟨x0, hx0, hst, hsc, hflt⟩ : ∃ x0, σ.kheap u = some (.tcb x0) ∧
        x.tcbState = x0.tcbState ∧ x.tcbSchedContext = x0.tcbSchedContext ∧ x.tcbFault = x0.tcbFault := by
      rcases HS.kh u with e | ⟨y0, y1, h1, h2, hkf⟩ | ⟨_, _, _, h2, -⟩
      · exact ⟨x, by rw [← e]; exact hx, rfl, rfl, rfl⟩
      · rw [hx] at h2; cases h2; exact ⟨y0, h1, hkf.state, hkf.sc, hkf.fault⟩
      · rw [hx] at h2; cases h2
    have hr0 := J.sr.rd u x0 hx0 (by rwa [← hst, ← hflt])
    intro x' scp y n' hx' hsc' hkp hact hnrel
    rw [hx] at hx'; cases hx'
    have hkp0 := HS.backObj hkp (fun _ e => by cases e) (fun _ e => by cases e)
    have hrel0 := hr0 x0 scp y n' hx0 (hsc.symm.trans hsc') hkp0 hact (by rwa [← HS.rls])
    unfold releasedSc at hrel0 ⊢; rw [HS.curT]; exact hrel0
  have sr0 : SchedSRA st Z m κ s' σ' :=
    J.sr.rebuild (Q' := Z.Q) hk hc
      (fun c hc' o ho h8 _ => nodK c hc' o (by omega) h8)
      (fun K hK => ksK K (by rcases hK with rfl | rfl <;> decide) (by rcases hK with rfl | rfl <;> decide))
      (fun t ht K hK => tcbS t ht K (by rcases hK with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hK with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hK with rfl | rfl | rfl | rfl <;> decide))
      (fun a hal ha => by
        obtain ⟨c, hc', z, hz, h1, h2⟩ := J.scFoot_heapPA ha
        have hbits : H.scBits c = z := by unfold Heap.scBits; rw [hz]
        rw [hbits] at h2
        exact w.mem_eq hal (heapObj_off_vcpuWrCoreA J hz (by intro e; cases e) (fun _ e => by cases e) h1 (by change a.val < c.val + 2 ^ z; exact h2)))
      (fun c hc' => by
        obtain ⟨x, k, hx, -⟩ := J.sr.scr.sc c hc'
        rw [HS.keepObj hx (fun _ e => by cases e) (fun _ e => by cases e), hx])
      (fun t ht x hx => by
        rcases HS.kh (specPtr t) with e | ⟨y0, y1, h1, h2, hkf⟩ | ⟨_, _, h1, -⟩
        · exact ⟨x, by rw [e]; exact hx, rfl, rfl, rfl⟩
        · rw [hx] at h1; cases h1; exact ⟨y1, h2, hkf.sc, hkf.dom, hkf.prio⟩
        · rw [hx] at h1; cases h1)
      ⟨HS.cur, HS.csc, HS.idle, HS.curT, HS.consT, HS.reprog, HS.dom, HS.domT⟩
      (by rw [HS.act, nodK _ J.j.1.sch.cpuCs _ (by rw [act_val]; omega) (by rw [act_val])]; exact J.sr.sch.act)
      (fun u hu => J.sr.actOn u (by rw [← HS.act]; exact hu))
      hRd' hScInv' hcore'
      (fun p hp => by rw [HS.rq]; exact J.sr.rest.rq p hp)
      (fun d p hd => by rw [HS.rq]; exact J.sr.rest.rqDom d p hd)
      HS.rls hRunQ'
  have sr' : SchedSRA st { Z with hw := hw' } m κ s' σ' :=
    { toSchedSRN := { sr0.toSchedSRN with rest := { sr0.rest with } }, rd := sr0.rd }
  have vsRel' : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s') (L.ksb s') σ' := by
    have h0 := J.j.1.vs
    rw [hk]
    have hvs_mem : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s') (L.ksb s) σ :=
      h0.of_mem (fun b hb => vsfoot b hb)
    exact hvs_mem.of_spec HS.asid fun p hp => by
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨f, hf, -⟩ := h0.pool q hq
        rw [HS.keepObj hf (fun _ e => by cases e) (fun _ e => by cases e), hf]
      · obtain ⟨t, ht, -⟩ := h0.pt q hq
        rw [HS.keepObj ht (fun _ e => by cases e) (fun _ e => by cases e), ht]
      · obtain ⟨l1, hl1, -⟩ := h0.high q hq
        rw [HS.keepObj hl1 (fun _ e => by cases e) (fun _ e => by cases e), hl1]
  have extRel' : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') σ' := by
    have h0 := J.j.1.ext
    have hext_mem : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') σ :=
      h0.of_mem (fun b hb => extfoot b hb)
    exact hext_mem.of_spec HS.asid fun q hq => by
      rcases hq with hq | hq | hq
      · obtain ⟨f, hf, -⟩ := J.j.1.vs.pool q hq
        rw [HS.keepObj hf (fun _ e => by cases e) (fun _ e => by cases e), hf]
      · obtain ⟨es, hes, -⟩ := h0.s2root q hq
        rw [HS.keepObj hes (fun _ e => by cases e) (fun _ e => by cases e), hes]
      · obtain ⟨pt, hpt, -⟩ := h0.s2pt q hq
        rw [HS.keepObj hpt (fun _ e => by cases e) (fun _ e => by cases e), hpt]
  have hStEq' : StEqA Z.T (L.mem s') σ' := fun t ht x hx => by
    have hst0 := Sched.SchedRelA.stEq J.j.1.sch t ht
    rw [stA_eq, tcbS t ht _ (by decide) (by decide) (by decide), ← stA_eq]
    rcases HS.kh (specPtr t) with e | ⟨y0, y1, h1, h2, hkf⟩ | ⟨_, _, _, h2, -⟩
    · exact hst0 x (by rw [← e]; exact hx)
    · rw [hx] at h2; cases h2; rw [hkf.state]; exact hst0 y0 h1
    · rw [hx] at h2; cases h2
  have jAt' : JAtZA (L := L) AR { Z with hw := hw' } s' a' σ' m :=
    { st := stRel', cdt := cdt', sch := sr'.sch.withSt hStEq', irq := irq', rest := sr'.rest, ar := har,
      place := by rw [hk]; exact J.j.1.place, thT := J.j.1.thT, csN := J.j.1.csN,
      idleT := fun c hc' => by rw [nodeAt_of_ksb hk, nodK c hc' _ (by rw [idle8]; omega) (by rw [idle8])]; exact J.j.1.idleT c hc',
      idleC := fun c hc' => by rw [nodeAt_of_ksb hk, nodK c hc' _ (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC])]; exact J.j.1.idleC c hc',
      curT := fun c hc' => by rw [nodeAt_of_ksb hk, nodK c hc' _ (by rw [curth0]; omega) (by rw [curth0])]; exact J.j.1.curT c hc',
      cscC := fun c hc' => by rw [nodeAt_of_ksb hk, nodK c hc' _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])]; exact J.j.1.cscC c hc',
      ksFit := by rw [hk]; exact J.j.1.ksFit, scOffD := J.j.1.scOffD,
      cv := fun y hy => by
        have hyOS : y ∈ OS := J.j5.2.1 y hy
        unfold capAtA; rw [(osk y hyOS).1, (osk y hyOS).2.1]; exact J.j.1.cv y hy,
      pml := fun y hy p mp asid h => by
        have hyOS : y ∈ OS := J.j5.2.1 y hy
        unfold capAtA at h; rw [(osk y hyOS).1, (osk y hyOS).2.1] at h; exact J.j.1.pml y hy p mp asid h,
      vs := vsRel', ext := extRel'
      vsu := by
        rw [hk]
        exact J.j.1.vsu.of_frame J.j.1.ext.xal (fun b hb => hb.elim (extfoot b) (vsfoot b))
          ⟨HS.asid, fun p hp => by
            obtain ⟨f, hf, -⟩ := J.j.1.vs.pool p hp
            rw [HS.keepObj hf (fun _ e => by cases e) (fun _ e => by cases e), hf]⟩
          (PtClosedA.of_cap fun y hy => Or.inl (by
            unfold capAtA; rw [(osk y (J.j5.2.1 y hy)).1, (osk y (J.j5.2.1 y hy)).2.1])) }
  have s2Core' : Stage2CoreA (L := L) { Z with hw := hw' } s' σ' :=
    ⟨fun r hr => let ⟨es, hes⟩ := J.j.2.2.1.obj r hr; ⟨es, HS.keepObj hes (fun _ e => by cases e) (fun _ e => by cases e)⟩,
     fun p es hp => J.j.2.2.1.back p es (HS.backObj hp (fun _ e => by cases e) (fun _ e => by cases e)),
     fun y hy p l mp asid va hc => by
       have hyOS : y ∈ OS := J.j5.2.1 y hy
       unfold capAtA at hc; rw [(osk y hyOS).1, (osk y hyOS).2.1] at hc
       exact J.j.2.2.1.cap y hy p l mp asid va hc⟩
  have hvCore' : HighVSpaceCoreA (L := L) { Z with hw := hw' } s' σ' :=
    ⟨fun r hr => let ⟨l1, hl1⟩ := J.j.2.2.2.obj r hr; ⟨l1, HS.keepObj hl1 (fun _ e => by cases e) (fun _ e => by cases e)⟩,
     fun p l1 hp => J.j.2.2.2.back p l1 (HS.backObj hp (fun _ e => by cases e) (fun _ e => by cases e)),
     fun y hy p mp asid hc => by
       have hyOS : y ∈ OS := J.j5.2.1 y hy
       unfold capAtA at hc; rw [(osk y hyOS).1, (osk y hyOS).2.1] at hc
       exact J.j.2.2.2.cap y hy p mp asid hc⟩
  -- `EpStateRel`, `NtfnStateRel`, `ReplyStackRelA`, `BufCover`, `McpRelA`, `YieldRelA`
  have ep' : EpStateRel Z.T E Rp Bf (L.mem s') σ' := by
    refine ⟨fun e he => ?_, fun r hr => ?_, hEpTcb, hEpBuf⟩
    · obtain ⟨x, hx, hrel⟩ := J.ep.ep e he
      have hepH : H e = some .ep := J.utIpc.ep e he
      have hfit := J.ent.heap.fits e .ep hepH; have hal := J.ent.heap.align e .ep hepH
      change e.val + 16 ≤ 2 ^ 64 at hfit; change e.val % 16 = 0 at hal
      have h0 : L.mem s' e = L.mem s e := w.mem_eq (by show e.val % 8 = 0; omega)
        (heapObj_off_vcpuWrCoreA J hepH (by intro h; cases h) (fun _ h => by cases h) (le_refl _) (by change e.val < e.val + 16; omega))
      have h8 : L.mem s' (wa e 8#u64) = L.mem s (wa e 8#u64) := by
        have h8v : (8#u64).val = 8 := rfl
        have ev : (wa e 8#u64).val = e.val + 8 := by rw [wa_valm, h8v]; exact Nat.mod_eq_of_lt (by omega)
        exact w.mem_eq (by show (wa e 8#u64).val % 8 = 0; rw [ev]; omega)
          (heapObj_off_vcpuWrCoreA J hepH (by intro h; cases h) (fun _ h => by cases h) (by omega) (by change (wa e 8#u64).val < e.val + 16; omega))
      refine ⟨x, HS.keepObj hx (fun _ h => by cases h) (fun _ h => by cases h), ?_⟩
      exact hrel.frame (by unfold epHeadA layout.ep.HEAD; rwa [wa_zeroVcA]) (by unfold epTSA layout.ep.TAIL_STATE; exact h8) fun y hy _ =>
        ⟨by rw [stA_eq]; exact tcbS y hy _ (by decide) (by decide) (by decide),
         by unfold tBlockA; exact tcbS y hy _ (by decide) (by decide) (by decide),
         ⟨by rw [prevA_eq']; exact tcbS y hy _ (by decide) (by decide) (by decide),
          by rw [nextA_eq']; exact tcbS y hy _ (by decide) (by decide) (by decide)⟩⟩
    · obtain ⟨x, hx, hrt⟩ := J.ep.reply r hr
      have hrH : H r = some .reply := J.utIpc.reply r hr
      have hal := J.ent.heap.align r .reply hrH; change r.val % 32 = 0 at hal
      have h0 : L.mem s' (Endp.rTcbA r) = L.mem s (Endp.rTcbA r) := by
        unfold Endp.rTcbA layout.reply.TCB
        rw [wa_zeroVcA]
        exact w.mem_eq (by show r.val % 8 = 0; omega)
          (heapObj_off_vcpuWrCoreA J hrH (by intro h; cases h) (fun _ h => by cases h) (le_refl _) (by change r.val < r.val + 32; omega))
      exact ⟨x, HS.keepObj hx (fun _ h => by cases h) (fun _ h => by cases h), by rw [h0]; exact hrt⟩
  have ntfn' : NtfnStateRel N Z.T (L.mem s') σ' := by
    refine ⟨fun nu hnu => ?_, fun t ht => ?_⟩
    · obtain ⟨x, hx, hrel⟩ := J.ntfn.ntfn nu hnu
      have hnH : H nu = some .ntfn := J.utIpc.ntfn nu hnu
      have hfit := J.ent.heap.fits nu .ntfn hnH; have hal := J.ent.heap.align nu .ntfn hnH
      change nu.val + 64 ≤ 2 ^ 64 at hfit; change nu.val % 64 = 0 at hal
      have hW : ∀ o : U64, o.val < 64 → o.val % 8 = 0 → L.mem s' (wa nu o) = L.mem s (wa nu o) := fun o ho h8 => by
        have ev : (wa nu o).val = nu.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        exact w.mem_eq (by show (wa nu o).val % 8 = 0; rw [ev]; omega)
          (heapObj_off_vcpuWrCoreA J hnH (by intro h; cases h) (fun _ h => by cases h) (by omega) (by change (wa nu o).val < nu.val + 64; omega))
      refine ⟨x, HS.keepObj hx (fun _ h => by cases h) (fun _ h => by cases h), ?_⟩
      exact hrel.frame
        ⟨by unfold epHeadA layout.ep.HEAD; exact hW 0#u64 (by decide) (by decide),
         by unfold epTSA layout.ep.TAIL_STATE; exact hW 8#u64 (by decide) (by decide),
         by unfold Notif.nBadgeA layout.ntfn.BADGE; exact hW 16#u64 (by decide) (by decide),
         by unfold Notif.nBoundA layout.ntfn.BOUND_TCB; exact hW 24#u64 (by decide) (by decide),
         by unfold Notif.nScA layout.ntfn.SC; exact hW 32#u64 (by decide) (by decide)⟩
        fun y hy _ =>
          ⟨by rw [stA_eq]; exact tcbS y hy _ (by decide) (by decide) (by decide),
           by unfold tBlockA; exact tcbS y hy _ (by decide) (by decide) (by decide),
           ⟨by rw [prevA_eq']; exact tcbS y hy _ (by decide) (by decide) (by decide),
            by rw [nextA_eq']; exact tcbS y hy _ (by decide) (by decide) (by decide)⟩⟩
    · obtain ⟨x, hx, hrel⟩ := J.ntfn.tcb t ht
      obtain ⟨xE, hxE, hrelE⟩ := hEpTcb t ht
      have hst : L.mem s' (stA t) = L.mem s (stA t) := by rw [stA_eq]; exact tcbS t ht _ (by decide) (by decide) (by decide)
      have hblk : L.mem s' (tBlockA t) = L.mem s (tBlockA t) := by unfold tBlockA; exact tcbS t ht _ (by decide) (by decide) (by decide)
      have hprio : L.mem s' (prioA t) = L.mem s (prioA t) := by unfold prioA; exact tcbS t ht _ (by decide) (by decide) (by decide)
      have hbdg : (L.mem s' (Notif.badgeRegA t)).bv = Notif.badgeOf xE := by
        have hreg := hrelE.regs badge_register
        unfold Notif.badgeRegA Notif.badgeOf
        have h1 : wa (wa t layout.tcb.REGS) (core.num.U64.wrapping_mul layout.reg.BADGE 8#u64) =
            Endp.regA t (Endp.regIdxA badge_register) := by
          unfold Endp.regA Endp.regIdxA badge_register badgeRegister layout.tcb.REGS layout.reg.BADGE layout.reg.X0
          rfl
        rw [h1]; exact hreg
      rcases HS.kh (specPtr t) with e | ⟨y, y1, h1, h2, hkf⟩ | ⟨_, _, h1, -⟩
      · rw [e, hx] at hxE; cases hxE
        exact ⟨x, by rw [e]; exact hx, ⟨hst ▸ hrel.st, fun n hn => hblk ▸ hrel.blk n hn, hbdg, hprio ▸ hrel.prio⟩⟩
      · rw [hx] at h1; cases h1; rw [h2] at hxE; cases hxE
        exact ⟨xE, h2, ⟨hkf.state ▸ hst ▸ hrel.st, fun n hn => hblk ▸ hrel.blk n (hkf.state ▸ hn),
          hbdg, hkf.prio ▸ hprio ▸ hrel.prio⟩⟩
      · rw [hx] at h1; cases h1
  have hRepW : ∀ r ∈ Rp, L.mem s' (rPrevA r) = L.mem s (rPrevA r) ∧ L.mem s' (rNextA r) = L.mem s (rNextA r) := fun r hr => by
    have hrH : H r = some .reply := J.utIpc.reply r hr
    have hfit := J.ent.heap.fits r .reply hrH; have hal := J.ent.heap.align r .reply hrH
    change r.val + 32 ≤ 2 ^ 64 at hfit; change r.val % 32 = 0 at hal
    have hR : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa r o) = L.mem s (wa r o) := fun o ho h8 => by
      have ev : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact w.mem_eq (by show (wa r o).val % 8 = 0; rw [ev]; omega)
        (heapObj_off_vcpuWrCoreA J hrH (by intro h; cases h) (fun _ h => by cases h) (by omega) (by change (wa r o).val < r.val + 32; omega))
    exact ⟨by unfold rPrevA layout.reply.PREV; exact hR 8#u64 (by decide) (by decide),
           by unfold rNextA layout.reply.NEXT; exact hR 16#u64 (by decide) (by decide)⟩
  have reply' : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
    refine ⟨fun c hc' => ?_, J.reply.unique,
      fun r hr x hx => J.reply.owner r hr x (HS.backObj hx (fun _ h => by cases h) (fun _ h => by cases h)),
      fun r hr hdet => ?_⟩
    · obtain ⟨⟨y, k, hy, eq⟩, hmem, hnd, hw⟩ := J.reply.stackRel c hc'
      refine ⟨⟨y, k, HS.keepObj hy (fun _ h => by cases h) (fun _ h => by cases h), eq⟩, hmem, hnd,
        fun i hi => ?_⟩
      have hri : (stack c)[i] ∈ Rp := hmem _ (List.getElem_mem hi)
      rw [(hRepW _ hri).1, (hRepW _ hri).2]; exact hw i hi
    · obtain ⟨hb, hn, hp⟩ := J.reply.detached r hr hdet
      rw [(hRepW r hr).1, (hRepW r hr).2]
      refine ⟨hb, fun hne => ?_, fun hne => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hn hne
        exact ⟨h1, h2, by rw [(hRepW _ h1).1]; exact h3⟩
      · obtain ⟨h1, h2, h3⟩ := hp hne
        exact ⟨h1, h2, by rw [(hRepW _ h1).2]; exact h3⟩
  have bufCover' : BufCover st Z.T Bf s' σ' := by
    intro t ht x' b sb w0 hx' hib hlu
    have ⟨x, hx, hbuf, hbf⟩ : ∃ x, σ.kheap (specPtr t) = some (.tcb x) ∧
        x'.tcbIpcBuffer = x.tcbIpcBuffer ∧ x'.tcbIpcframe = x.tcbIpcframe := by
      rcases HS.kh (specPtr t) with e | ⟨y, y', h1, h2, hkf⟩ | ⟨_, _, _, h2, -⟩
      · exact ⟨x', by rw [← e]; exact hx', rfl, rfl⟩
      · rw [hx'] at h2; cases h2; exact ⟨y, h1, hkf.ibuf, hkf.ipcfr⟩
      · rw [hx'] at h2; cases h2
    have hib0 : ipcBufOfA b x = some sb := by
      unfold ipcBufOfA at hib ⊢; rw [← hbuf, ← hbf]; exact hib
    have hsl : sbWordA t ∈ OS := by
      have h1 : sbWordA t = slotAddrA (specPtr t) (BitVec.ofNat 64 2) := by
        rw [slotAddrA_sp]
        unfold sbWordA layout.tcb.SLOT_BUFFER layout.cte.SIZE
        apply UScalar.eq_of_val_eq
        rw [wa_valm]
        have h64 : (core.num.U64.wrapping_mul 2#u64 32#u64).val = 64 := by
          unfold core.num.U64.wrapping_mul UScalar.wrapping_mul; simp [UScalar.val]
        have hb : ((BitVec.ofNat 64 2) * 32#64).toNat = 64 := by
          rw [BitVec.toNat_mul]; simp
        change (t.val + (core.num.U64.wrapping_mul 2#u64 32#u64).val) % 2 ^ 64 =
          (t.bv + (BitVec.ofNat 64 2) * 32#64).toNat
        rw [h64, BitVec.toNat_add, hb]; rfl
      rw [h1]
      exact J.j5.2.1 _ ⟨t, Or.inr ⟨(J.sr.thT t).2 ht, 2, by unfold tcbSlotsA; omega, rfl⟩⟩
    have hlu0 : msg.lookup_ipc_buffer st s b t = ok w0 := by
      unfold msg.lookup_ipc_buffer at hlu ⊢
      have hcap : obj.Slot.cap st (wa t (core.num.U64.wrapping_mul 2#u64 layout.cte.SIZE)) s' =
          obj.Slot.cap st (wa t (core.num.U64.wrapping_mul 2#u64 layout.cte.SIZE)) s := by
        have hsb : wa t (core.num.U64.wrapping_mul 2#u64 layout.cte.SIZE) = sbWordA t := by
          unfold sbWordA layout.tcb.SLOT_BUFFER layout.cte.SIZE; rfl
        rw [hsb]
        unfold obj.Slot.cap
        rw [L.read_pair_eq, L.read_pair_eq, (osk _ hsl).1, (osk _ hsl).2.1]
      have hipc : L.mem s' (wa t 3512#u64) = L.mem s (wa t 3512#u64) :=
        tcbS t ht 3512#u64 (by decide) (by decide) (by decide)
      have h184 : layout.tcb.F + 184#u64 = ok 3512#u64 := by
        unfold layout.tcb.F; rfl
      simpa only [obj.Tcb.slot, layout.tcb.SLOT_BUFFER, obj.Tcb.ipc_buffer, layout.tcb.IPC_BUFFER,
        lift, bind_ok, L.read_eq, h184, hipc, hcap] using hlu
    exact J.bufCover t ht x b sb w0 hx hib0 hlu0
  -- `SInvXA`, `SIdleA`, `SActA`, `IdleNoFaultA`, `McpRelA`, `YieldRelA`, `BlkQueuedA`, `RBlk`
  have sinv' : SInvXA σ' m n := by
    have h0 := J.sinv
    have hIrqN' : SpecIrqA σ' :=
      ⟨⟨⟨fun i j hi hj h => h0.irqN.node.1.1 i j hi hj (by rw [← HS.irqN]; exact h),
         fun irq hi => by
           rw [HS.irqN]
           obtain ⟨cs, hcs, hwf⟩ := h0.irqN.node.1.2 irq hi
           exact ⟨cs, HS.keepObj hcs (fun _ e => by cases e) (fun _ e => by cases e), hwf⟩⟩,
        fun irq hi nc ⟨cs, hcs, hwf⟩ => by
          rw [HS.irqN] at hcs
          exact h0.irqN.node.2 irq hi nc ⟨cs, HS.backObj hcs (fun _ e => by cases e) (fun _ e => by cases e), hwf⟩⟩,
       fun irq hi o b a ho hcap => by
         rw [HS.irqN] at ho
         rcases HS.kh (σ.interruptIrqNode irq) with e | ⟨y, y1, h1, h2, hkf⟩ | ⟨_, _, _, h2, -⟩
         · exact h0.irqN.slot irq hi o b a (by rw [← e]; exact ho) hcap
         · rw [ho] at h2; cases h2
           have hc0 : capOf (.tcb y) b = some a := by
             unfold capOf tcbCnodeMap at hcap ⊢; dsimp only at hcap ⊢
             rw [← hkf.ctable, ← hkf.vtable, ← hkf.ipcfr, ← hkf.fh, ← hkf.th, ← hkf.s2, ← hkf.hv]
             exact hcap
           exact h0.irqN.slot irq hi (.tcb y) b a h1 hc0
         · rw [ho] at h2; cases h2; simp [capOf] at hcap,
       fun p o b a ho hcap => by
         rw [HS.irqN]
         rcases HS.kh p with e | ⟨y, y1, h1, h2, hkf⟩ | ⟨_, _, _, h2, -⟩
         · exact h0.irqN.ref p o b a (by rw [← e]; exact ho) hcap
         · rw [ho] at h2; cases h2
           have hc0 : capOf (.tcb y) b = some a := by
             unfold capOf tcbCnodeMap at hcap ⊢; dsimp only at hcap ⊢
             rw [← hkf.ctable, ← hkf.vtable, ← hkf.ipcfr, ← hkf.fh, ← hkf.th, ← hkf.s2, ← hkf.hv]
             exact hcap
           exact h0.irqN.ref p (.tcb y) b a h1 hc0
         · rw [ho] at h2; cases h2; simp [capOf] at hcap⟩
    refine ⟨h0.mc, by unfold Fl4SpecA64.McView; rw [HS.idle]; exact h0.view,
      ?_, ?_, ?_, ?_, ?_,
      by rw [HS.cur, HS.rq, HS.act]; exact h0.ctQ, by rw [HS.rq]; exact h0.idleQ,
      ?_, ?_, ?_, hIrqN', (HS.curFacts ⟨h0.zc, h0.rlsRun, h0.curScReady⟩).1,
      (HS.curFacts ⟨h0.zc, h0.rlsRun, h0.curScReady⟩).2.1, (HS.curFacts ⟨h0.zc, h0.rlsRun, h0.curScReady⟩).2.2,
      fun p y hy hf => by
        rcases HS.kh p with e | ⟨x, x', h1, h2, hkf⟩ | ⟨v, v', _, h2, -⟩
        · rw [e] at hy; exact h0.faultSt p y hy hf
        · rw [hy] at h2; cases h2
          have := h0.faultSt p x h1 (fun e => hf (by rw [hkf.fault]; exact e))
          rw [hkf.state]; exact this
        · rw [hy] at h2; cases h2⟩
    · obtain ⟨x, hx⟩ := h0.curTcb
      rw [HS.cur]
      rcases HS.kh σ.curThread with e | ⟨y, y', h1, h2, -⟩ | ⟨_, _, h1, -⟩
      · exact ⟨x, by rw [e]; exact hx⟩
      · rw [hx] at h1; cases h1; exact ⟨y', h2⟩
      · rw [hx] at h1; cases h1
    · obtain ⟨x, hx, hs⟩ := h0.idleTcb
      rw [HS.idle]
      rcases HS.kh σ.idleThread with e | ⟨y, y', h1, h2, hkf⟩ | ⟨_, _, h1, -⟩
      · exact ⟨x, by rw [e]; exact hx, hs⟩
      · rw [hx] at h1; cases h1; exact ⟨y', h2, hkf.state.trans hs⟩
      · rw [hx] at h1; cases h1
    · intro t x' hx' hst
      rcases HS.kh t with e | ⟨y, y', h1, h2, hkf⟩ | ⟨_, _, _, h2, -⟩
      · exact h0.onlyIdle t x' (by rw [← e]; exact hx') hst
      · rw [hx'] at h2; cases h2; exact h0.onlyIdle t y h1 (hkf.state.symm.trans hst)
      · rw [hx'] at h2; cases h2
    · obtain ⟨x, y, k, hx, hsc, hksc, hst⟩ := h0.idleSc
      rw [HS.idle]
      rcases HS.kh σ.idleThread with e | ⟨z, z', h1, h2, hkf⟩ | ⟨_, _, h1, -⟩
      · exact ⟨x, y, k, by rw [e]; exact hx, hsc, HS.keepObj hksc (fun _ h => by cases h) (fun _ h => by cases h), hst⟩
      · rw [hx] at h1; cases h1
        exact ⟨z', y, k, h2, hkf.sc.trans hsc, HS.keepObj hksc (fun _ h => by cases h) (fun _ h => by cases h), hst⟩
      · rw [hx] at h1; cases h1
    · obtain ⟨y, k, hy⟩ := h0.curSc
      rw [HS.csc]; exact ⟨y, k, HS.keepObj hy (fun _ h => by cases h) (fun _ h => by cases h)⟩
    · intro d p t hm; rw [HS.rq] at hm
      obtain ⟨x, hx, hr⟩ := h0.rq d p t hm
      rcases HS.kh t with e | ⟨y, y', h1, h2, hkf⟩ | ⟨_, _, h1, -⟩
      · exact ⟨x, by rw [e]; exact hx, hr⟩
      · rw [hx] at h1; cases h1; exact ⟨y', h2, by rw [hkf.state]; exact hr⟩
      · rw [hx] at h1; cases h1
    · intro t hm; rw [HS.rls] at hm
      obtain ⟨x, hx⟩ := h0.rls t hm
      rcases HS.kh t with e | ⟨y, y', h1, h2, -⟩ | ⟨_, _, h1, -⟩
      · exact ⟨x, by rw [e]; exact hx⟩
      · rw [hx] at h1; cases h1; exact ⟨y', h2⟩
      · rw [hx] at h1; cases h1
    · intro p y k hy ha
      exact h0.rpos p y k (HS.backObj hy (fun _ h => by cases h) (fun _ h => by cases h)) ha
  have sidle' : SIdleA σ' m n := by
    have idleVt : ∀ c < n, vtCapA σ' (m.idleThreadOf c) = some .nullCap ∧ vcpuOfA σ' (m.idleThreadOf c) = none := by
      intro c hc'
      obtain ⟨x, hx, -⟩ := J.sidle.f3 c hc'
      have a := J.sidle.idleSlot c hc'
      have b := J.sidle.idleBound c hc'
      rcases HS.kh (m.idleThreadOf c) with e | ⟨y, y', h1, h2, hkf⟩ | ⟨_, _, h1, -⟩
      · exact idleVtSameA e a b
      · obtain ⟨xi, hxi, hst_i⟩ := J.sidle.f3 c hc'
        rw [h1] at hxi; cases hxi
        rw [vtCapA_tcbI h1] at a; rw [vcpuOfA_tcbI h1] at b
        rw [vtCapA_tcbI h2, vcpuOfA_tcbI h2, hkf.vtable]
        exact ⟨a, hkf.vcpuNone hst_i b⟩
      · rw [hx] at h1; cases h1
    refine ⟨fun c hc' => ?_, fun y k hy => J.sidle.f4 y k (HS.backObj hy (fun _ h => by cases h) (fun _ h => by cases h)),
      fun p y k hy hsc => J.sidle.f5 p y k (HS.backObj hy (fun _ h => by cases h) (fun _ h => by cases h)) (by rw [← HS.idle]; exact hsc),
      J.sidle.f6.of_eq HS.specCapAt,
      fun y k hy => by
        rw [HS.curT]; exact J.sidle.f7 y k (HS.backObj hy (fun _ h => by cases h) (fun _ h => by cases h)),
      fun c hc' => (idleVt c hc').1, fun c hc' => (idleVt c hc').2⟩
    obtain ⟨x, hx, hs⟩ := J.sidle.f3 c hc'
    rcases HS.kh (m.idleThreadOf c) with e | ⟨y, y', h1, h2, hkf⟩ | ⟨_, _, h1, -⟩
    · exact ⟨x, by rw [e]; exact hx, hs⟩
    · rw [hx] at h1; cases h1; exact ⟨y', h2, hkf.state.trans hs⟩
    · rw [hx] at h1; cases h1
  have free : ∀ dev x, UtFreeA st OS s' dev x → UtFreeA st OS s dev x := by
    rintro dev x ⟨u, hu, q, b, fi, d, hcap, h⟩
    exact ⟨u, hu, q, b, fi, d, (capE u hu).symm.trans hcap, h⟩
  have dead : ∀ k p, DeadA st OS k s' p → DeadA st OS k s p := fun k p h u hu hp => by
    have := h u hu; rw [capE u hu] at this; exact this hp
  have specZero' : SpecZeroFreeA st OS s' σ' := by
    intro a ha
    have hf0 := free _ _ ha
    have hzero := J.specZero a hf0
    by_cases heq : σ'.machineState.underlyingMemory a = σ.machineState.underlyingMemory a
    · rw [heq]; exact hzero
    · obtain ⟨p, bits, hp, h1, h2⟩ := HS.umOff a heq
      obtain ⟨u, hu, q, b, fi, d, hcap, -, f1, f2⟩ := hf0
      have hO := J.objAlloc p (2 ^ bits) (Or.inr (Or.inr (Or.inr ⟨.other bits, hp, rfl⟩))) u hu q b fi d hcap
      omega
  have keepE : ∀ {q : ObjRef} {e : ExtArchObj PTE},
      σ.kheap q = some (.archObj (.ext e)) → σ'.kheap q = some (.archObj (.ext e)) := fun h1 =>
    HS.keepObj h1 (fun _ h => by cases h) (fun _ h => by cases h)
  have unmS2 : ∀ u ∈ OS, ∀ p a v, capA st s u = .Ept p 0#u64 false a v → UnmS2RootA st s σ p →
      UnmS2RootA st s' σ' p := by
    intro u hu p a v hc U
    obtain ⟨es, h1, h2⟩ := U.spec
    refine { inv := fun i hi => ?_, spec := ⟨es, keepE h1, h2⟩ }
    by_cases hlo : i.val < 512
    · rw [word p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, Or.inr (Or.inr (Or.inl ⟨a, v, hc⟩))⟩))))))) i hlo]
      exact U.inv i hi
    · obtain ⟨j, hj, e⟩ := peAF_hiA p i (by omega) hi
      rw [e, word _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inl ⟨p, a, v, hc, rfl⟩)))⟩))))))) j hj, ← e]
      exact U.inv i hi
  have unmHv : ∀ u ∈ OS, ∀ y a, capA st s u = .HighVSpace y false a → UnmHiRootA st s σ y →
      UnmHiRootA st s' σ' y := by
    intro u hu y a hc U
    obtain ⟨l1, h1, h2⟩ := U.spec
    exact { inv := fun i hi => by
              rw [word _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inr ⟨y, a, hc, rfl⟩)))⟩))))))) i hi]
              exact U.inv i hi
            spec := ⟨l1, keepE h1, h2⟩ }
  have hFootHw : ∀ (Z0 : XSetsA) (q : U64), FootA (L := L) { Z0 with hw := hw' } s' q → FootA (L := L) Z0 s q := by
    intro Z0 q h
    have hn := fun c o => nodeAt_ksb (L := L) hk c o
    cases h with
    | slot y _ hy hw => exact .slot y _ hy hw
    | nslot _ h =>
      refine .nslot _ ?_
      cases h with
      | node c _ hcm ho => simp only [hn] at ho; exact .node c _ hcm ho
      | cur _ ho => simp only [hc, hn] at ho; exact .cur _ ho
      | tcb t _ ht ho => exact .tcb t _ ht ho
      | sc c hcm => exact .sc c hcm
      | vcpu v _ hv hw => exact .vcpu v _ hv hw
      | irq i hi => rw [hk]; exact .irq i hi
      | cur2 _ ho => simp only [hc, hn] at ho; exact .cur2 _ ho
      | glob _ ho => rw [hk] at ho; exact .glob _ ho
      | tcb2 t _ ht ho => exact .tcb2 t _ ht ho
      | sc2 c hcm => exact .sc2 c hcm
      | vs _ hb => rw [hk] at hb; exact .vs _ hb
      | ext _ hb => exact .ext _ hb
  have unm : ∀ ty p, SchedPageA st Z OS s p → UnmTabA st Z m s σ ty p →
      UnmTabA st { Z with hw := hw' } m s' σ' ty p := by
    intro ty p hp U1
    obtain ⟨tb, h1, h2, h3⟩ := U1.spec
    exact { inv := fun i hi => by rw [word p hp i hi]; exact U1.inv i hi
            spec := ⟨tb, HS.keepObj h1 (fun _ h => by cases h) (fun _ h => by cases h), h2, h3⟩
            off := ⟨fun i hi h => U1.off.mem i hi (hFootHw { Z with S1 := ∅ } (peAF p i) h), U1.off.obj⟩ }
  exact
    { ent := ent'
      j := ⟨jAt', hVcCore, s2Core', hvCore'⟩
      tcbs := J.tcbs, scs := J.scs, sq := sq'
      ap := by rw [hk]; exact { J.ap with }
      pp := J.pp, s1 := J.s1, ko := by rw [hk]; exact J.ko, ptH := J.ptH
      tabInj := by rw [HS.asid]; exact J.tabInj
      poolOff := poolOff_keepTableA (Z := Z) J.poolOff hk fun i =>
        let hv := AtOff.v i; ksK (AtOff i) (by have := hv.2.1; omega) hv.2.2
      objAlloc := ObjAllocA.keep (Z := Z) J.objAlloc osk
      idleAnchor := IdleAnchorOffA.keep J.idleAnchor osk
      vsVc := by rw [hk]; exact J.vsVc
      sr := sr'
      scCov := fun p x k hp => J.scCov p x k (HS.backObj hp (fun _ h => by cases h) (fun _ h => by cases h))
      scSize := fun c hc' x k hx => J.scSize c hc' x k (HS.backObj hx (fun _ h => by cases h) (fun _ h => by cases h))
      ep := ep', ntfn := ntfn', reply := reply', bufCover := bufCover'
      bufNative := fun t ht => by
        have hsl : slotAddrA (specPtr t) (BitVec.ofNat 64 2) ∈ OS :=
          J.j5.2.1 _ ⟨t, Or.inr ⟨(J.sr.thT t).2 ht, 2, by unfold tcbSlotsA; omega, rfl⟩⟩
        have e : capAtA (L.mem s') (slotAddrA (specPtr t) (BitVec.ofNat 64 2)) =
            capAtA (L.mem s) (slotAddrA (specPtr t) (BitVec.ofNat 64 2)) := by
          unfold capAtA; rw [(osk _ hsl).1, (osk _ hsl).2.1]
        rw [e]; exact J.bufNative t ht
      iplaced := J.iplaced, ipcPlace := J.ipcPlace
      idleNoFault := fun c hc' => by
        obtain ⟨x, hx, hf⟩ := J.idleNoFault c hc'
        rcases HS.kh (m.idleThreadOf c) with e | ⟨y, y1, h1, h2, hkf⟩ | ⟨_, _, h1, -⟩
        · exact ⟨x, by rw [e]; exact hx, hf⟩
        · rw [hx] at h1; cases h1; exact ⟨y1, h2, hkf.fault.trans hf⟩
        · rw [hx] at h1; cases h1
      mcp := J.mcp.congrA (fun t ht => ⟨by unfold mcpA; exact tcbS t ht _ (by decide) (by decide) (by decide),
          by unfold flagsA; exact tcbS t ht _ (by decide) (by decide) (by decide)⟩) (fun t ht x hx => by
        rcases HS.kh (specPtr t) with e | ⟨y, y1, h1, h2, hkf⟩ | ⟨_, _, h1, -⟩
        · exact ⟨x, by rw [e]; exact hx, rfl, rfl⟩
        · rw [hx] at h1; cases h1; exact ⟨y1, h2, hkf.mcp, hkf.flags⟩
        · rw [hx] at h1; cases h1)
      yieldRel := by
        have hy : ∀ t ∈ Z.T, L.mem s' (yieldA t) = L.mem s (yieldA t) := fun t ht => by
          unfold yieldA; exact tcbS t ht _ (by decide) (by decide) (by decide)
        refine ⟨fun t ht => ?_, fun t ht hne => ?_, fun c hc' y k hyk p hp => ?_⟩
        · obtain ⟨x, hx, heq⟩ := J.yieldRel.tcb t ht
          rw [hy t ht]
          rcases HS.kh (specPtr t) with e | ⟨y0, y1, h1, h2, hkf⟩ | ⟨_, _, h1, -⟩
          · exact ⟨x, by rw [e]; exact hx, heq⟩
          · rw [hx] at h1; cases h1; exact ⟨y1, h2, hkf.yield.trans heq⟩
          · rw [hx] at h1; cases h1
        · rw [hy t ht] at hne ⊢
          obtain ⟨hc', y, k, hyk, hfr⟩ := J.yieldRel.toSc t ht hne
          exact ⟨hc', y, k, HS.keepObj hyk (fun _ h => by cases h) (fun _ h => by cases h), hfr⟩
        · obtain ⟨t, ht, hsp, hyt⟩ := J.yieldRel.frm c hc' y k (HS.backObj hyk (fun _ h => by cases h) (fun _ h => by cases h)) p hp
          exact ⟨t, ht, hsp, (hy t ht).trans hyt⟩
      sinv := sinv', setsInH := { J.setsInH with }, utIpc := J.utIpc, ipcTh := J.ipcTh
      deadExt :=
        { vcpu := hDeadVcpu
          reply := fun r hr hd => J.deadExt.reply r hr (dead _ r hd)
          asid := fun i p h hd => J.deadExt.asid i p (by rw [HS.asid] at h; exact h) (dead _ p hd)
          tvcpu := hDeadTvcpu
          vcDeadRun := hDeadVcRun
          replyTcb := fun r hr hd x hx => by
            obtain ⟨y, hy, k⟩ := (QKeepA.of_vcpuStepA HS).rt _ x hx
            exact k (J.deadExt.replyTcb r hr (dead _ r hd) y hy) }
      specFree :=
        { heap := fun p h => HS.none_keep (J.specFree.heap p (free _ _ h))
          cdt := fun x y h p hf => J.specFree.cdt x y (by rw [HS.cdt] at h; exact h) p (free _ _ hf)
          orig := fun x h p hf => J.specFree.orig x (by rw [HS.orig] at h; exact h) p (free _ _ hf) }
      utBlk := fun u hu q b fi d h => J.utBlk u hu q b fi d ((capE u hu).symm.trans h)
      unmPt :=
        { pt := fun u hu p asid va h => by
            have h0 := (capE u hu).symm.trans h
            exact unm _ p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, Or.inl ⟨_, _, _, h0⟩⟩))))))) (J.unmPt.pt u hu p asid va h0)
          vs := fun u hu p asid h => by
            have h0 := (capE u hu).symm.trans h
            exact unm _ p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, Or.inr (Or.inl ⟨_, _, h0⟩)⟩))))))) (J.unmPt.vs u hu p asid h0)
          s2 := fun u hu p asid va h => by
            have h0 := (capE u hu).symm.trans h; exact unmS2 u hu p asid va h0 (J.unmPt.s2 u hu p asid va h0)
          hv := fun u hu p asid h => by
            have h0 := (capE u hu).symm.trans h; exact unmHv u hu p asid h0 (J.unmPt.hv u hu p asid h0) }
      tabS1 := fun q hq => ⟨fun i hi h => (J.tabS1 q hq).mem i hi (hFootHw { Z with S1 := ∅ } (peAF q i) h), (J.tabS1 q hq).obj⟩
      tabExt := ⟨fun q hq i hi h => J.tabExt.mem q hq i hi (hFootHw (extZA Z) (peAF q i) h), J.tabExt.obj⟩
      specZero := specZero'
      origLive := fun x h => J.origLive x (by rw [HS.orig] at h; exact h)
      nullOrig := fun sl h => by rw [HS.orig]; exact J.nullOrig sl (by rw [← HS.specCapAt sl]; exact h)
      thPos := J.thPos
      frBase := J.frBase.keepOS osk
      devFr := J.devFr.keepA capE fun p dev pg h => HS.keepObj h (fun _ e => by cases e) (fun _ e => by cases e)
      finCov := J.finCov.keepA
        (fun q r cs h => HS.backObj h (fun _ e => by cases e) (fun _ e => by cases e))
        (fun q x' h => by
          rcases HS.kh q with e | ⟨y, _, h1, h2, -⟩ | ⟨_, _, _, h2, -⟩
          · exact ⟨x', by rw [← e]; exact h⟩
          · rw [h] at h2; cases h2; exact ⟨y, h1⟩
          · rw [h] at h2; cases h2)
      idleAll := J.idleAll.keepA
        (fun c hc' => by rw [nodeAt_of_ksb hk, nodK c hc' _ (by rw [idle8]; omega) (by rw [idle8])])
        (fun c hc' => by rw [nodeAt_of_ksb hk, nodK c hc' _ (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC])])
      ipcHeapCov := J.ipcHeapCov
      zombieNoVcpu := hZombNoVc
      zombieTcb := J.zombieTcb.keepA capE
      bufOff := J.bufOff.keepA (Z := Z) (Z' := { Z with hw := hw' }) hk rfl rfl rfl rfl rfl rfl rfl capE
      vsOk := vsOk'
      ipcSorted := J.ipcSorted.of_q (QKeepA.of_vcpuStepA HS)
      activeReplyScs := J.activeReplyScs.of_q (QKeepA.of_vcpuStepA HS)
      domOK := J.domOK.keepS J.sr.toSchedSRN HS.domk hk hc (fun b hal hd => by
        obtain ⟨o, ho, eo⟩ := hd.wa_exists J.sr.ksFit
        have h8 : o.val % 8 = 0 := by
          have hka := J.j.1.ksbAl
          have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
          have ev : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by
            rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
          have hb : b.val % 8 = 0 := hal
          rw [← eo, ev] at hb; omega
        rw [← eo]; exact ksK o (by omega) h8)
      ipiZero := J.ipiZero.keepW hk hc fun o ho => by
        obtain ⟨hv, hcl⟩ := J.sr.toSchedSRN.ipi_val ho
        have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
        exact w.mem_eq (nodeAt_aligned (J.sr.core.nodes _ J.sr.sch.cpuCs) (by omega) (by omega))
          (ks_off_vcpuWrCoreA J (by omega) (by omega))
      bufVs := by rw [hk, utVsEq]; exact J.bufVs
      bufAl := fun t ht y hy => by
        rcases HS.kh (specPtr t) with e | ⟨x0, x1, h1, h2, hkf⟩ | ⟨_, _, _, h2, -⟩
        · exact J.bufAl t ht y (by rw [← e]; exact hy)
        · rw [hy] at h2; cases h2; rw [hkf.ibuf]; exact J.bufAl t ht x0 h1
        · rw [hy] at h2; cases h2
      zombieBnd := J.zombieBnd.keepA capE
      devUtOff := J.devUtOff.keepA (Z := Z) capE hk (fun _ _ h => h) rfl
      sidle := sidle'
      capTy := J.capTy.keepA capE
      scCpu := J.scCpu, scNZ := J.scNZ
      vcRun := hVcRun, runVcpu := hRunVcpu
      vr := J.vr_keepA
        (fun r hr => by
          have hrH : H r = some .reply := J.utIpc.reply r hr
          have hal := J.ent.heap.align r .reply hrH; change r.val % 32 = 0 at hal
          unfold P1.rTcbA layout.reply.TCB; rw [wa_zeroVcA]
          exact w.mem_eq (by show r.val % 8 = 0; omega)
            (heapObj_off_vcpuWrCoreA J hrH (by intro h; cases h) (fun _ h => by cases h) (le_refl _) (by change r.val < r.val + 32; omega)))
        (fun t ht => by rw [stA_eq]; exact tcbS t ht _ (by decide) (by decide) (by decide))
      blkQ := J.blkQ.keepA (fun t ht => tcbS t ht 3336#u64 (by decide) (by decide) (by decide))
        (fun t ht x' hx' => by
          rcases HS.kh (specPtr t) with e | ⟨x0, x1, h1, h2, hkf⟩ | ⟨_, _, _, h2, -⟩
          · exact Or.inr ⟨x', by rw [← e]; exact hx', rfl⟩
          · rw [hx'] at h2; cases h2; exact Or.inr ⟨x0, h1, hkf.state.symm⟩
          · rw [hx'] at h2; cases h2)
        (fun p y h => HS.keepObj h (fun _ e => by cases e) (fun _ e => by cases e))
        (fun p y h => HS.keepObj h (fun _ e => by cases e) (fun _ e => by cases e))
      ciSc := fun u hu p b h => J.ciSc u hu p b ((capE u hu).symm.trans h)
      noSwitch := fun u => by rw [HS.act]; exact J.noSwitch u
      curVcpuNone := HS.vcur.trans J.curVcpuNone
      j5 := j5', j7 := j7' }

/-- `SActA` is preserved across any `VcpuSpecStepA` step. -/
theorem _root_.Fl4ProofsA64.P3.SActA.of_vcpuStepA {H : Heap} {σ σ' : Fl4SpecA64.State Unit} {regWr : Bool}
    (hsact : SActA σ) (HS : VcpuSpecStepA H σ σ' regWr) : SActA σ' := by
  refine ⟨fun u hu => by rw [HS.act] at hu; rw [HS.cur, HS.idle]; exact hsact.f1 u hu, ?_⟩
  obtain ⟨x, hx, hs⟩ := hsact.f2
  rw [HS.cur]
  rcases HS.kh σ.curThread with e | ⟨y, y', h1, h2, hkf⟩ | ⟨_, _, h1, -⟩
  · exact ⟨x, by rw [e]; exact hx, hs⟩
  · rw [hx] at h1; cases h1; exact ⟨y', h2, by rw [hkf.state]; exact hs⟩
  · rw [hx] at h1; cases h1

/-- **Master `JStage3TA` transport across any `VcpuWrFootA` + `VcpuSpecStepA` step**
(wrapper over `JStage3VcpuCoreA.of_vcpuStepA`). -/
theorem JStage3TA.of_vcpuStepA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (R6 : VcpuRec6A st Z H OS Bf s σ)
    {hw' : HwRootA} {regWr : Bool}
    (w : WritesIn st s s' (VcpuWrFootA st regWr Z OS s))
    (HS : VcpuSpecStepA H σ σ' regWr)
    (har : AR a' hw')
    (hUtVs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s' b = L.mem s b)
    (hVcCore : VcpuCoreA (L := L) { Z with hw := hw' } s' σ')
    (hVcRun : VcRunA st Z.T Z.V s')
    (hRunVcpu : RunVcpuInv st Z.T s')
    (hEpTcb : ∀ t ∈ Z.T, ∃ x, σ'.kheap (specPtr t) = some (.tcb x) ∧ TcbRelE Rp (L.mem s') t x)
    (hEpBuf : ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
      (L.mem s' (bufW bp.1 k)).bv = loadWordAt σ'.machineState.underlyingMemory (bufAddr bp.2 k.val) ∧
      (bufAddr bp.2 k.val).toNat % 8 = 0)
    (hDeadVcpu : ∀ v ∈ Z.V, DeadA st OS .vcpu s' v → ∀ x, σ'.kheap (specPtr v) = some (.archObj (.vcpu x)) →
      x.vcpuTcb = none)
    (hDeadTvcpu : ∀ t ∈ Z.T, DeadA st OS .tcb s' t → L.mem s' (wa t 3664#u64) = 0#u64)
    (hDeadVcRun : ∀ v ∈ Z.V, DeadA st OS .vcpu s' v → L.mem s' (wa v 24#u64) = 0#u64)
    (hZombNoVc : ZombieTcbNoVcpuA st OS s') :
    JStage3TA st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a' σ' m :=
  (JStage3VcpuCoreA.of_vcpuStepA J.toVcpuCoreA R6 w HS har hUtVs hVcCore hVcRun hRunVcpu
    hEpTcb hEpBuf hDeadVcpu hDeadTvcpu hDeadVcRun hZombNoVc).toTA (J.sact.of_vcpuStepA HS)

/-- **Master `JStage3A` transport across any `VcpuWrFootA` + `VcpuSpecStepA` step**
(requires NO `SActA σ`, so valid when `curThread` is in `.ext .runningVM`). -/
theorem _root_.Fl4ProofsA64.P3.JStage3A.of_vcpuStepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (R6 : VcpuRec6A st Z H OS Bf s σ)
    {hw' : HwRootA} {regWr : Bool}
    (w : WritesIn st s s' (VcpuWrFootA st regWr Z OS s))
    (HS : VcpuSpecStepA H σ σ' regWr)
    (har : AR a' hw')
    (hUtVs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s' b = L.mem s b)
    (hVcCore : VcpuCoreA (L := L) { Z with hw := hw' } s' σ')
    (hVcRun : VcRunA st Z.T Z.V s')
    (hRunVcpu : RunVcpuInv st Z.T s')
    (hEpTcb : ∀ t ∈ Z.T, ∃ x, σ'.kheap (specPtr t) = some (.tcb x) ∧ TcbRelE Rp (L.mem s') t x)
    (hEpBuf : ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
      (L.mem s' (bufW bp.1 k)).bv = loadWordAt σ'.machineState.underlyingMemory (bufAddr bp.2 k.val) ∧
      (bufAddr bp.2 k.val).toNat % 8 = 0)
    (hDeadVcpu : ∀ v ∈ Z.V, DeadA st OS .vcpu s' v → ∀ x, σ'.kheap (specPtr v) = some (.archObj (.vcpu x)) →
      x.vcpuTcb = none)
    (hDeadTvcpu : ∀ t ∈ Z.T, DeadA st OS .tcb s' t → L.mem s' (wa t 3664#u64) = 0#u64)
    (hDeadVcRun : ∀ v ∈ Z.V, DeadA st OS .vcpu s' v → L.mem s' (wa v 24#u64) = 0#u64)
    (hZombNoVc : ZombieTcbNoVcpuA st OS s')
    (hSV' : SchedValidA σ') (R6' : VcpuRec6A st { Z with hw := hw' } H OS Bf s' σ')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s') :
    JStage3A st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a' σ' m :=
  (JStage3VcpuCoreA.of_vcpuStepA (J.toVcpuCoreA hNoSw) R6 w HS har hUtVs hVcCore hVcRun hRunVcpu
    hEpTcb hEpBuf hDeadVcpu hDeadTvcpu hDeadVcRun hZombNoVc).toJA_vcpuA
    J hSV' R6' (osKeep_of_vcpuWrCoreA (J.toVcpuCoreA hNoSw) R6.vcOS R6.frOff w) sysl symL

end transport
end frame
end
/-! ## Live frame words are off the VCPU steps' kernel words -/

section frlive
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S} [J7FrA st J7]
  {s s' : S} {a : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- A live frame word is no VCPU word and no TCB word, and lies in a non-TCB heap object. -/
theorem _root_.Fl4ProofsA64.P3.JStage3TA.liveOffKerA (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {b : U64} (al : Aligned b) (lv : FrameWordLive st OS s b) :
    ¬ VcW Z.V b ∧ (∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → b ≠ core.num.U64.wrapping_add t o) ∧
    ∃ p k, H p = some k ∧ p.val ≤ b.val ∧ b.val < p.val + 2 ^ k.bits := by
  obtain ⟨u, hu, ptr, size, rights, x1, x2, x3, x4, bits, hc, hb, lo, hi⟩ := lv
  obtain ⟨_, Ub, -, -, -, fo, -, frub, -, vcub, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
  have hpH : FrAt H ptr bits := fo u hu ptr size rights x1 x2 x3 x4 hc bits hb
  obtain ⟨q, k, hq, hbk, hq1, hq2⟩ := hpH.obj
  refine ⟨fun h => vcub b h (frub u hu ptr size rights x1 x2 x3 x4 hc bits hb b al lo hi),
    fun t ht o ho e => ?_, q, .other k, hq, by omega, by show b.val < q.val + 2 ^ k; omega⟩
  have htH : H t = some .tcb := show t ∈ H.tcbs by rw [J.tcbs]; exact ht
  have hft := J.ent.heap.fits t .tcb htH; change t.val + 4096 ≤ 2 ^ 64 at hft
  have hd := hpH.disjK J.ent.heap htH (fun z => by simp)
  change t.val + 4096 ≤ ptr.val ∨ ptr.val + 2 ^ bits.val ≤ t.val at hd
  have ev : (core.num.U64.wrapping_add t o).val = t.val + o.val := by
    rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have := congrArg UScalar.val e; omega

/-- A step writing only VCPU / TCB words, keeping the `OS` slots and the spec's user memory. -/
theorem _root_.Fl4ProofsA64.P3.FrKeepA.kerA (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (osk : OSKeep st OS s s') (um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory)
    (fm : ∀ b, Aligned b → ¬ VcW Z.V b → (∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → b ≠ core.num.U64.wrapping_add t o) →
      L.mem s' b = L.mem s b) : FrKeepA st OS s σ s' σ' :=
  FrKeepA.of_off (fun u hu => by unfold capA; rw [(osk u hu).1, (osk u hu).2.1])
    (fun b al lv => fm b al (J.liveOffKerA al lv).1 (J.liveOffKerA al lv).2.1) um

/-- A live frame word is no VCPU word and no TCB word, and lies in a non-TCB heap object. -/
theorem JStage3VcpuCoreA.liveOffKerCoreA (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {b : U64} (al : Aligned b) (lv : FrameWordLive st OS s b) :
    ¬ VcW Z.V b ∧ (∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → b ≠ core.num.U64.wrapping_add t o) ∧
    ∃ p k, H p = some k ∧ p.val ≤ b.val ∧ b.val < p.val + 2 ^ k.bits := by
  obtain ⟨u, hu, ptr, size, rights, x1, x2, x3, x4, bits, hc, hb, lo, hi⟩ := lv
  obtain ⟨_, Ub, -, -, -, fo, -, frub, -, vcub, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
  have hpH : FrAt H ptr bits := fo u hu ptr size rights x1 x2 x3 x4 hc bits hb
  obtain ⟨q, k, hq, hbk, hq1, hq2⟩ := hpH.obj
  refine ⟨fun h => vcub b h (frub u hu ptr size rights x1 x2 x3 x4 hc bits hb b al lo hi),
    fun t ht o ho e => ?_, q, .other k, hq, by omega, by show b.val < q.val + 2 ^ k; omega⟩
  have htH : H t = some .tcb := show t ∈ H.tcbs by rw [J.tcbs]; exact ht
  have hft := J.ent.heap.fits t .tcb htH; change t.val + 4096 ≤ 2 ^ 64 at hft
  have hd := hpH.disjK J.ent.heap htH (fun z => by simp)
  change t.val + 4096 ≤ ptr.val ∨ ptr.val + 2 ^ bits.val ≤ t.val at hd
  have ev : (core.num.U64.wrapping_add t o).val = t.val + o.val := by
    rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have := congrArg UScalar.val e; omega

/-- A step writing only VCPU / TCB words, keeping the `OS` slots and the spec's user memory. -/
theorem _root_.Fl4ProofsA64.P3.FrKeepA.kerCoreA (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (osk : OSKeep st OS s s') (um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory)
    (fm : ∀ b, Aligned b → ¬ VcW Z.V b → (∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → b ≠ core.num.U64.wrapping_add t o) →
      L.mem s' b = L.mem s b) : FrKeepA st OS s σ s' σ' :=
  FrKeepA.of_off (fun u hu => by unfold capA; rw [(osk u hu).1, (osk u hu).2.1])
    (fun b al lv => fm b al (J.liveOffKerCoreA al lv).1 (J.liveOffKerCoreA al lv).2.1) um

end frlive

end Fl4ProofsA64.P3.Vcpu
