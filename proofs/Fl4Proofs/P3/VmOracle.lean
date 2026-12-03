/-
P3 (line mmuAD, gen 42b72, the Architect's ruling 16:16Z, (c3) part 1): **the oracles of `sendSignalVF` for a whole
kernel entry**, and the IRQ handler at `VmEptState`.

The extended spec's `fl4HandleEventVF` / `preemptionPathVF` / `fl4AwakenVF` read one pair of oracles `onCore`,
`remoteCur` for the whole entry, while FL4's `vcpu::signal_completes` reads the thread's `AFFINITY` and its core's
`CUR_THREAD` at each signal (P3/JAtZV3SigComp's `v3OnCore st s` / `v3RemCur st s` at the signal point `s`).

* `isRunVMF st s t`: FL4's state word of `t` is `TS_RUNNING_VM` (8). **`onCoreEff st s0 s1`** (the ruling's oracle):
  at a thread `runningVM` at `s1` (the state after the invocation) the reading at `s1`, at any other the reading at the
  entry state `s0`. **`remCurEff st s0 s1`**: the same for `remoteCur` (finding of gen 42b72, see `# gen 42b72` of the
  handoff: the ruling's `v3RemCur st s0` is false after a `SchedControl_ConfigureFlags` migrating a `runningVM` thread
  that is current on its old core).
* `OrcAg on rc on' rc' σ`: two oracle pairs agree on every `runningVM` thread of `σ` (`remoteCur` only where `onCore` is
  false: `vmSignalCompletes` reads it only there). `vmSC_congr`, **`sendSignalVF_congr`**: `sendSignalVF` reads its
  oracles only there. **`VmOrc st on rc s σ`**: `OrcAg` against the reading at `s`.
* **`JAtZB.vmOrcEff`**: at the post-invocation state `s1`, `onCoreEff` / `remCurEff` are `VmOrc` (each `runningVM`
  thread of the spec has state word 8, `JAtZB.specTcb`). **`VmOrc.keep`**: `VmOrc` is kept by a step that makes no
  thread `runningVM`, keeps the executing core, the `AFFINITY` of every thread `runningVM` after and the `CUR_THREAD`
  word of every other core such a thread has.
* **`VmEptState.signalVFo`**: P3/VmSignal's `VmEptState.signalVF` against any `VmOrc` oracles.
* `handleInterruptVF_hiS`: the extended handler is XTopJointIrq's `hiS` at `sendSignalVF`. **`VmEptState.handleIrqVF`**:
  FL4's `handle_interrupt` from `VmEptState` against `handleInterruptVF on rc` (XTopJointIrqZR's `JAtZB.handleIrqJG` at
  `Q := VmEptState`: native arms by `VmEptState.ofNat`, the signal by `signalVFo`; the handler reads its line before
  signalling, so `VmOrc` at the start is all it needs).

(gen 42b73, ruling 17:14Z option (i): a per-step `AffK`, no [J] premise)
* **`VmEptState.signalVFk`**: `send_signal` keeps `VmOrc` (`VmOrc.keep`'s four conditions): FL4 writes the `AFFINITY`
  of the woken thread only and no other core's `CUR_THREAD` (P2/FootN8's `send_signal.ffG` at `Kp := ∅`, `Ks := ∅`,
  `Il` = every thread `send_signal` does not wake; `FFoot.affK`, `FFoot.curK`), the spec makes no thread `runningVM`
  (P3/VmSignal's `VmEptState.signalVFK`, `RvmSub`); a woken thread is blocked at the start, or is the bound thread
  `signal_completes` accepts, which is `runningVM` after only if FL4's read refused it.
* `VmOrc.tmw` (timer-word and `REPROGRAM` writes keep `VmOrc`), `fireG_sendSignalVF` (`FireG (sendSignalVF on rc)` is
  `fl4TimerFireVF on rc`), `VmFireP`, **`VmEptState.fire_loopVF`**: FL4's TCB timers at `VmEptState` against
  `fl4TimerFireVF` (ScFireJ's `fire_loopG`; the timer words by P3/XTopJointFinThread's `JAtZB.tmwN`).

(gen 42b75, ruling 19:49Z item 1)
* **`mfk_sendSignalVF`**: the extended signal keeps the machine fields (P3/MachFieldFam's `MFK`);
  **`msig_sendSignalVF`**: with P3/MachKeep's `MRKeep` and `MachPlat`, the `MR` fact of the signal (`hMsig`) is no longer a given fact.
* `FootN.vmOrc` (moved here from P3/VmPreempt, statement unchanged), **`footN_tmArm`**: the timer line's `REPROGRAM` /
  `ARMED` writes are a `FootN ∅ True` step. **`VmEptState.handleIrqVFk`**: `handleIrqVF` with `VmOrc` after (native
  arms by `FootN.vmOrc` from XTopJointIrqZR's `hNQ` writes, the signal by `signalVFk`); `handleIrqVF` its corollary.

Premises: those `VmEptState.signalVF` takes (`P0.ArchTotal`, [P] `ZvVirtAgree`, `ARKeep`, the platform's
`MIN_BUDGET`) and those `JAtZB.handleIrqJB` takes (`ARIface`, the acknowledgement's `AR` fact, the `MR` facts); the
platform records `MachPlat` / `MRKeep` [P] for `msig_sendSignalVF`. No named premise; no existing statement changed.
-/
import Fl4Proofs.P3.VmSignal
import Fl4Proofs.P2.FootN8
import Fl4Proofs.P3.XTopJointIrqZR
import Fl4Spec.Ext.VirtKernelF
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
variable {S : Type}

/-- FL4's state word of `t` is `TS_RUNNING_VM`. -/
def isRunVMF (st : machine.Store S) [L : P1.LawfulStore st] (s : S) (t : Fl4Spec.ObjRef) : Bool :=
  decide (L.mem s (P1.stA ({ bv := t } : U64)) = 8#u64)

/-- **The entry's `onCore`** (module docstring): the reading after the invocation (`s1`) at a thread `runningVM`
there, the entry's (`s0`) at any other. -/
def onCoreEff (st : machine.Store S) [L : P1.LawfulStore st] (s0 s1 : S) (t : Fl4Spec.ObjRef) : Bool :=
  if isRunVMF st s1 t then v3OnCore st s1 t else v3OnCore st s0 t

/-- **The entry's `remoteCur`** (module docstring), as `onCoreEff`. -/
def remCurEff (st : machine.Store S) [L : P1.LawfulStore st] (s0 s1 : S) (t : Fl4Spec.ObjRef) : Bool :=
  if isRunVMF st s1 t then v3RemCur st s1 t else v3RemCur st s0 t

end

section
open Fl4Spec Classical Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp

/-- Two oracle pairs agree on every `runningVM` thread of `σ` (`remoteCur` where `onCore` is false). -/
def OrcAg (on rc on' rc' : ObjRef → Bool) (σ : State Unit) : Prop :=
  ∀ t y, σ.kheap t = some (.tcb y) → y.tcbState = .runningVM → on t = on' t ∧ (on t = false → rc t = rc' t)

/-- `vmSignalCompletes` reads `remoteCur` only where `onCore` is false. -/
theorem vmSC_congr {on rc on' rc' : ObjRef → Bool} {t : ObjRef} (h1 : on t = on' t)
    (h2 : on t = false → rc t = rc' t) :
    vmSignalCompletes (Z := Unit) on rc t = vmSignalCompletes on' rc' t := by
  unfold vmSignalCompletes
  cases hon : on t
  · rw [← h1, hon, h2 hon]
  · rw [← h1, hon]
    simp only [true_or, and_true]

/-- **`sendSignalVF` reads its oracles only on `runningVM` threads** (module docstring). -/
theorem sendSignalVF_congr {on rc on' rc' : ObjRef → Bool} {σ : State Unit} {n : ObjRef} {x : Notification}
    (hk : σ.kheap n = some (.notification x)) (b : Badge)
    (hbt : ∀ t, x.ntfnBoundTcb = some t → ∃ y, σ.kheap t = some (.tcb y))
    (h : OrcAg on rc on' rc' σ) :
    sendSignalVF (Z := Unit) on rc n b σ = sendSignalVF on' rc' n b σ := by
  by_cases hvm : x.ntfnObj = .idleNtfn ∧ ∃ t y, x.ntfnBoundTcb = some t ∧ σ.kheap t = some (.tcb y) ∧
      y.tcbState = .runningVM
  · obtain ⟨hidle, t, y, hb, hkt, hrs⟩ := hvm
    obtain ⟨h1, h2⟩ := h t y hkt hrs
    have e := vmSC_congr (rc := rc) (rc' := rc') h1 h2
    unfold sendSignalVF
    rw [nd_bind_one (getNotification_eq hk), nd_bind_one (getNotification_eq hk), hidle, hb]
    dsimp only
    rw [e]
  · have hn : x.ntfnObj = .idleNtfn → ∀ t, x.ntfnBoundTcb = some t →
        ∃ y, σ.kheap t = some (.tcb y) ∧ y.tcbState ≠ .runningVM := fun ho t hb => by
      obtain ⟨y, hkt⟩ := hbt t hb
      exact ⟨y, hkt, fun hr => hvm ⟨ho, t, y, hb, hkt, hr⟩⟩
    rw [v3_ssVF_nvm on rc b hk hn, v3_ssVF_nvm on' rc' b hk hn]

/-- The extended handler is `hiS` at `sendSignalVF`. -/
theorem handleInterruptVF_hiS (on rc : ObjRef → Bool) (i : Irq) :
    handleInterruptVF (Z := Unit) on rc i = hiS (sendSignalVF on rc) i := rfl

/-- (gen 42b75, ruling 19:49Z item 1) **The extended signal keeps the machine fields** (P3/MachFieldFam's `MFK`: the
IRQ masks, the IRQ and clock oracles, the last machine time and the interrupt table): its VMEnter report, donation,
switch and refill check are `MFK` leaves; the rest is the ported `sendSignal` (`mfk_sendSignal'`). -/
theorem mfk_sendSignalVF (on rc : ObjRef → Bool) (n : ObjRef) (b : Badge) :
    MachF.MFK (sendSignalVF (Z := Unit) on rc n b) := by
  unfold sendSignalVF vmSignalCompletes vmReportF vcpuUpdate setVcpu getTcbVcpu vmFullReply vmFaultIpNext getVcpu
  mfk_auto

end

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st]

/-- **The oracles agree with FL4's reading at `s`** on every `runningVM` thread of `σ` (module docstring). -/
def VmOrc (st : machine.Store S) [L : P1.LawfulStore st] (on rc : Fl4Spec.ObjRef → Bool) (s : S)
    (σ : Fl4Spec.State Unit) : Prop :=
  OrcAg on rc (v3OnCore st s) (v3RemCur st s) σ

/-- **`VmOrc` across a step** (module docstring): no thread becomes `runningVM`, the executing core is kept, and so
are the `AFFINITY` of every thread `runningVM` after and the `CUR_THREAD` word of its core when that core is another. -/
theorem VmOrc.keep {on rc : Fl4Spec.ObjRef → Bool} {s s' : S} {σ σ' : Fl4Spec.State Unit}
    (hO : VmOrc st on rc s σ)
    (hvm : ∀ t y', σ'.kheap t = some (.tcb y') → y'.tcbState = .runningVM →
      ∃ y, σ.kheap t = some (.tcb y) ∧ y.tcbState = .runningVM)
    (hcpu : L.cpu s' = L.cpu s)
    (haf : ∀ t y', σ'.kheap t = some (.tcb y') → y'.tcbState = .runningVM →
      L.mem s' (P1.affA ({ bv := t } : U64)) = L.mem s (P1.affA ({ bv := t } : U64)))
    (hcur : ∀ t y', σ'.kheap t = some (.tcb y') → y'.tcbState = .runningVM →
      L.mem s (P1.affA ({ bv := t } : U64)) ≠ L.cpu s →
      L.mem s' (L.nodeAt s' (L.mem s (P1.affA ({ bv := t } : U64))) layout.node.CUR_THREAD) =
        L.mem s (L.nodeAt s (L.mem s (P1.affA ({ bv := t } : U64))) layout.node.CUR_THREAD)) :
    VmOrc st on rc s' σ' := by
  intro t y' hk' hr'
  obtain ⟨y, hk, hr⟩ := hvm t y' hk' hr'
  obtain ⟨h1, h2⟩ := hO t y hk hr
  have eon : v3OnCore st s' t = v3OnCore st s t := by
    unfold v3OnCore; rw [haf t y' hk' hr', hcpu]
  refine ⟨h1.trans eon.symm, fun hf => ?_⟩
  have hne : L.mem s (P1.affA ({ bv := t } : U64)) ≠ L.cpu s := by
    have h0 : v3OnCore st s t = false := h1 ▸ hf
    unfold v3OnCore at h0
    simpa using h0
  rw [h2 hf]
  unfold v3RemCur
  rw [haf t y' hk' hr', hcur t y' hk' hr' hne]

end

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {H : P1.Heap} {Cs : Set U64}

/-- **A `FootN ∅ True` step keeps `VmOrc`** (P3/VmPreempt's module docstring; moved here in gen 42b75; (gen 42b77)
over any `IpcFootN ∅ True` step, `FootN.vmOrc` its corollary): the spec heap moves under `RvmSub`, every TCB of the spec after is one of `H`'s; FL4's `AFFINITY` words,
core and other cores' `CUR_THREAD` are protected words. -/
theorem IpcFootN.vmOrc {Q : U64 → U64 → List U64} {R : U64 → List U64} {s s' : S} {σ σ' : Fl4Spec.State Unit}
    (h0 : P1.SchedQueuesInv st (P1.Heap.tcbs H) Cs (P1.Heap.omega H) H s Q R) {on rc : Fl4Spec.ObjRef → Bool}
    (hO : VmOrc st on rc s σ) {Ω U : Set U64}
    (F : P1.IpcFootN st ∅ True (P1.Heap.tcbs H) Cs Ω (P1.Heap.frame H) (P1.Heap.scs H) (P1.Heap.scBits H) (P1.EH H) U
      s s')
    (hR : RvmSub σ σ') (hT : ∀ t y', σ'.kheap t = some (.tcb y') → ∃ u ∈ P1.Heap.tcbs H, t = u.bv) :
    VmOrc st on rc s' σ' := by
  refine hO.keep hR F.2.1 (fun t y' hk' _ => ?_) (fun t y' hk' _ hne => ?_)
  · obtain ⟨u, hu, rfl⟩ := hT t y' hk'
    exact F.idKeep (P1.field_aligned (h0.tcbs u hu) (by simp) (by simp))
      (Or.inr (Or.inr ⟨trivial, Or.inl ⟨u, hu, h0.tcbs u hu, Or.inr rfl⟩⟩))
  · obtain ⟨u, hu, rfl⟩ := hT t y' hk'
    have hcs : L.mem s (P1.affA u) ∈ Cs := h0.aff u hu
    have h0v : layout.node.CUR_THREAD.val = 0 := by simp [layout.node.CUR_THREAD]
    show L.mem s' (L.nodeAt s' (L.mem s (P1.affA u)) layout.node.CUR_THREAD) =
      L.mem s (L.nodeAt s (L.mem s (P1.affA u)) layout.node.CUR_THREAD)
    rw [P1.nodeAt_of_ksb F.1]
    exact F.idKeep (P1.nodeAt_aligned (h0.nodes _ hcs) (by omega) (by omega))
      (Or.inl ⟨_, hcs, layout.node.CUR_THREAD, Or.inr (Or.inr (Or.inl ⟨hne, Or.inl h0v⟩)), rfl⟩)


/-- `IpcFootN.vmOrc` at a `FootN ∅ True` step (statement before gen 42b77). -/
theorem FootN.vmOrc {Q : U64 → U64 → List U64} {R : U64 → List U64} {s s' : S} {σ σ' : Fl4Spec.State Unit}
    (h0 : P1.SchedQueuesInv st (P1.Heap.tcbs H) Cs (P1.Heap.omega H) H s Q R) {on rc : Fl4Spec.ObjRef → Bool}
    (hO : VmOrc st on rc s σ)
    (F : P1.FootN st ∅ True (P1.Heap.tcbs H) Cs (P1.Heap.frame H) (P1.Heap.scs H) (P1.Heap.scBits H) (P1.EH H) s s')
    (hR : RvmSub σ σ') (hT : ∀ t y', σ'.kheap t = some (.tcb y') → ∃ u ∈ P1.Heap.tcbs H, t = u.bv) :
    VmOrc st on rc s' σ' :=
  IpcFootN.vmOrc h0 hO (P1.FootN.ipc (Ω := ∅) (U := ∅) F) hR hT

/-- (gen 42b75) **The timer line's writes are a `FootN ∅ True` step**: `REPROGRAM` (56) and `ARMED` (80) of the
executing core's node are `KW` node words and no node identity word. -/
theorem footN_tmArm {s s1 : S} {T Sg Scs : Set U64} {Zb : U64 → Nat} {Es : Set U64}
    (NP : ∀ c ∈ Cs, P1.NodePlaced st T s c) (hcpu : L.cpu s ∈ Cs)
    (hw : P1.WritesIn st s s1 (fun b => b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM ∨
      b = L.nodeAt s (L.cpu s) layout.node.ARMED)) :
    P1.FootN st ∅ True T Cs Sg Scs Zb Es s s1 := by
  refine P1.FootN.of' hw (fun b _ hb => ?_) (fun _ h => ((Set.mem_empty_iff_false _).1 h).elim)
  rcases hb with rfl | rfl
  · exact ⟨P1.kw_node hcpu (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM]),
      P1.notIdW_node NP hcpu (by simp [layout.node.REPROGRAM])
        (P1.idOff_cur (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])
          (fun _ => by simp [layout.node.REPROGRAM]))⟩
  · exact ⟨P1.kw_node hcpu (by simp [layout.node.ARMED]) (by simp [layout.node.ARMED]),
      P1.notIdW_node NP hcpu (by simp [layout.node.ARMED])
        (P1.idOff_cur (by simp [layout.node.ARMED]) (by simp [layout.node.ARMED])
          (fun _ => by simp [layout.node.ARMED]))⟩

end

section
open Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

/-- **`onCoreEff` / `remCurEff` are `VmOrc` at the state after the invocation** (module docstring). -/
theorem JAtZB.vmOrcEff (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (s0 : S) :
    VmOrc st (onCoreEff st s0 s) (remCurEff st s0 s) s σ := by
  intro t y hk hr
  obtain ⟨u, hu, rfl⟩ := J.obj.tcb t y hk
  obtain ⟨x, hk', hw⟩ := J.specTcb (J.thTcb hu)
  have e : x = y := by rw [hk] at hk'; simpa using hk'.symm
  subst e
  have h8 : L.mem s (P1.stA u) = 8#u64 := UScalar.eq_of_val_eq (by rw [hw, hr]; simp [Notif.tsCode])
  have hrv : isRunVMF st s u.bv = true := by
    show decide (L.mem s (P1.stA u) = 8#u64) = true
    exact decide_eq_true h8
  refine ⟨?_, fun _ => ?_⟩ <;> simp only [onCoreEff, remCurEff, hrv, ↓reduceIte]

set_option maxHeartbeats 4000000 in
/-- **`send_signal` at `VmEptState` against `sendSignalVF` at any `VmOrc` oracles** (module docstring). -/
theorem VmEptState.signalVFo (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {n : U64} (hn : n ∈ Z.N) (badge : U64)
    {on rc : Fl4Spec.ObjRef → Bool} (hO : VmOrc st on rc s σ) :
    notification.send_signal st arI s a n badge ⦃ r =>
      ∃ (σ' : Fl4Spec.State Unit) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        Fl4Spec.sendSignalVF (Z := Unit) on rc n.bv badge.bv σ = ({((), σ')}, False) ∧
        σ'.domainTime = σ.domainTime ∧ VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D' r.1 r.2 σ' ⦄ := by
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨x, hk, hx⟩ := B.xtop.ipc.toN.ntfn n hn
  have heq : Fl4Spec.sendSignalVF (Z := Unit) on rc n.bv badge.bv σ =
      Fl4Spec.sendSignalVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) n.bv badge.bv σ :=
    sendSignalVF_congr hk _ (fun t hb => by
      obtain ⟨hb0, hbt⟩ := Notif.optRef_some (hx.bound ▸ hb)
      obtain ⟨tcb, hkt, -⟩ := hI.1.tcb _ (hx.bound_mem hb0)
      rw [hbt] at hkt
      exact ⟨tcb, hkt⟩) hO
  exact WP.spec_mono (J.signalVF hAT hVA hK hmb hn badge) fun _ ⟨σ', Ac', Lst', D', h1, h2, J'⟩ =>
    ⟨σ', Ac', Lst', D', heq.trans h1, h2, J'⟩

set_option maxHeartbeats 4000000 in
/-- (gen 42b73, ruling 17:14Z option (i)) **`send_signal` keeps `VmOrc`** (module docstring): FL4's side writes the
`AFFINITY` of the thread it wakes only (P2/FootN8's `send_signal.ffG` at `Kp := ∅`, `Ks := ∅` and `Il` every thread
but the woken one: `FFoot.affK`), no other core's `CUR_THREAD` (`FFoot.curK`), keeps the core; the spec side makes no
thread `runningVM` (`VmEptState.signalVFK`'s `RvmSub`); a woken thread blocked at the start is no `runningVM` thread,
and the bound thread `signal_completes` accepts is `runningVM` after only if FL4's read refused it. -/
theorem VmEptState.signalVFk (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {n : U64} (hn : n ∈ Z.N) (badge : U64)
    {on rc : Fl4Spec.ObjRef → Bool} (hO : VmOrc st on rc s σ) :
    notification.send_signal st arI s a n badge ⦃ r =>
      ∃ (σ' : Fl4Spec.State Unit) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        Fl4Spec.sendSignalVF (Z := Unit) on rc n.bv badge.bv σ = ({((), σ')}, False) ∧
        σ'.domainTime = σ.domainTime ∧ VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D' r.1 r.2 σ' ∧
        VmOrc st on rc r.1 σ' ⦄ := by
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨x, hk, hx⟩ := B.xtop.ipc.toN.ntfn n hn
  have heq : Fl4Spec.sendSignalVF (Z := Unit) on rc n.bv badge.bv σ =
      Fl4Spec.sendSignalVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) n.bv badge.bv σ :=
    sendSignalVF_congr hk _ (fun t hb => by
      obtain ⟨hb0, hbt⟩ := Notif.optRef_some (hx.bound ▸ hb)
      obtain ⟨tcb, hkt, -⟩ := hI.1.tcb _ (hx.bound_mem hb0)
      rw [hbt] at hkt
      exact ⟨tcb, hkt⟩) hO
  have hnH : n ∈ P1.Heap.ntfns H := B.zH.2.2.2 n hn
  have hB0 := B.blk
  obtain ⟨⟨Q, R, h0⟩, -, hX, -, -⟩ := hB0
  have hT := h0.tcbs
  -- the threads `send_signal` may wake
  let W0 : U64 → Prop := fun y =>
    (L.epState s n = obj.NTFN_IDLE ∧ L.mem s (P1.ntfnBtA n) = y ∧
      (L.mem s (P1.stA y) = sched.TS_BLOCKED_ON_RECV ∨ vcpu.signal_completes st s y = ok true)) ∨
    (L.epState s n = 1#u64 ∧ (L.epQ s n).head = y)
  have hF := Fl4Proofs.P2.Stall.notification.send_signal.ffG (Kp := ∅) (Il := {y | ¬ W0 y}) (Ks := ∅) hAT s a n
    badge B.blk hnH hnH B.bufAtJ.1 B.bufAtJ.2 (fun _ h => ((Set.mem_empty_iff_false _).1 h).elim)
    (fun _ h => ((Set.mem_empty_iff_false _).1 h).elim) (fun _ h => ((Set.mem_empty_iff_false _).1 h).elim)
    (fun i hi hb hst => ⟨(Set.mem_empty_iff_false _).1, fun h => h (Or.inl ⟨hi, hb, Or.inl hst⟩)⟩)
    (fun i hi hb _ => WP.spec_mono (spec_self (P1.vcpu.signal_completes.blk s i)) fun v e hv =>
      ⟨(Set.mem_empty_iff_false _).1, fun h => h (Or.inl ⟨hi, hb, Or.inr (hv ▸ e)⟩)⟩)
    (fun hw => ⟨(Set.mem_empty_iff_false _).1, fun h => h (Or.inr ⟨hw, rfl⟩)⟩)
  refine WP.spec_mono (WP.spec_and (J.signalVFK hAT hVA hK hmb hn badge) hF) ?_
  rintro ⟨s', a'⟩ ⟨⟨σ', Ac', Lst', D', h1, h2, J', R', BT⟩, F⟩
  refine ⟨σ', Ac', Lst', D', heq.trans h1, h2, J', hO.keep R' F.2.1 (fun t y' hk' hr' => ?_) (fun t y' hk' hr' hne => ?_)⟩
  · obtain ⟨u, hu, rfl⟩ := J'.1.1.obj.tcb t y' hk'
    have huT : u ∈ P1.Heap.tcbs H := B.zH.1 u hu
    obtain ⟨y0, hy0, hr0⟩ := R' _ y' hk' hr'
    obtain ⟨x0, hk0, hw0⟩ := B.specTcb (B.thTcb hu)
    rw [hy0] at hk0; cases hk0
    have h8 : (L.mem s (P1.stA u)).val = 8 := by rw [hw0, hr0]; rfl
    show L.mem s' (P1.affA u) = L.mem s (P1.affA u)
    by_cases hW : W0 u
    · exfalso
      rcases hW with ⟨hid, hbu, hrv | hcv⟩ | ⟨hw1, hhd⟩
      · rw [hrv] at h8; simp [sched.TS_BLOCKED_ON_RECV] at h8
      · have hidle : x.ntfnObj = .idleNtfn := by
          have ho := hx.obj
          rw [Notif.epState_eq] at hid
          cases e : x.ntfnObj with
          | idleNtfn => rfl
          | activeNtfn b =>
            rw [e] at ho; exact absurd (hid.symm.trans ho.1) (by unfold obj.NTFN_IDLE; decide)
          | waitingNtfn q =>
            rw [e] at ho; exact absurd (hid.symm.trans ho.1) (by unfold obj.NTFN_IDLE; decide)
        have hu0 : u ≠ 0#u64 := fun e => (hT u huT).ne0 (by rw [e]; rfl)
        have e2 : L.mem s (nBoundA n) = u := hbu
        have hbnd : x.ntfnBoundTcb = some u.bv := by rw [hx.bound, e2]; simp [Notif.optRef, hu0]
        have hf := BT x u hk hidle hbnd ⟨y', hk', hr'⟩
        rw [hcv] at hf; simp at hf
      · obtain ⟨-, -, hds⟩ := P1.ntfn_head h0 hnH hw1
        rw [hhd] at hds; rw [hds] at h8; simp [sched.TS_BLOCKED_ON_NTFN] at h8
    · exact Fl4Proofs.P2.Stall.FFoot.affK h0 hX.1 F huT (Or.inr hW)
  · obtain ⟨u, hu, rfl⟩ := J'.1.1.obj.tcb t y' hk'
    exact Fl4Proofs.P2.Stall.FFoot.curK h0 hX.1 F (h0.aff u (B.zH.1 u hu)) hne

/-- (gen 42b75, ruling 19:49Z item 1) **`hMsig` from `MachPlat` / `MRKeep`**: FL4's `send_signal` keeps `MR` at
the arch state (P3/MachKeep's `MRKeep`), the extended spec signal keeps the machine fields (`mfk_sendSignalVF`), so
`MR` holds after (XTopJointMRPath2's `msF_mr`), as XTopJointKEntryEv2's `JAtZB.handleIrqJBM` does for `sendSignal`. -/
theorem msig_sendSignalVF {MR : A → Fl4Spec.MachineState → Prop} (hAT : P0.ArchTotal arI) (hM : MachPlat arI MR)
    (hMK : MRKeep arI MR) (on rc : Fl4Spec.ObjRef → Bool) :
    ∀ (s1 : S) (a1 : A) (σ1 : Fl4Spec.State Unit) (n b : U64), MR a1 σ1.machineState →
      notification.send_signal st arI s1 a1 n b ⦃ r => ∀ σ', ((), σ') ∈ (Fl4Spec.sendSignalVF (Z := Unit) on rc n.bv b.bv σ1).1 →
        MR r.2 σ'.machineState ⦄ :=
  fun _ _ σ1 n b h1 => WP.spec_mono (MK.notification_send_signal L.total hAT hMK h1) fun _ hm2 σ' hmem =>
    msF_mr hM hm2 (mfk_sendSignalVF on rc n.bv b.bv σ1 _ hmem)

set_option maxHeartbeats 4000000 in
/-- (gen 42b75, ruling 19:49Z item 1) **`handle_interrupt` at `VmEptState` against `handleInterruptVF`, `VmOrc`
kept** (module docstring): XTopJointIrqZR's `JAtZB.handleIrqJG` at `Q := VmEptState ∧ VmOrc`; the native arms write
nothing or the timer line's `REPROGRAM` / `ARMED` (`footN_tmArm`, `FootN.vmOrc`, the spec heap kept), the machine-state
arms keep the heap, the signal is `VmEptState.signalVFk`. -/
theorem VmEptState.handleIrqVFk {MR : A → Fl4Spec.MachineState → Prop} (hARI : ARIface arI AR)
    (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {on rc : Fl4Spec.ObjRef → Bool}
    (hO : VmOrc st on rc s σ) (hR : MR a σ.machineState)
    (w : U64) (i : Fl4Spec.Irq) (hwi : w.val = i.toNat) (h126 : w.val ≠ 126) (h127 : w.val ≠ 127)
    (hackAR : ∀ (a1 : A) (c : Fl4Spec.Cr3), AR a1 c → arI.ack_irq a1 w ⦃ a2 => AR a2 c ⦄)
    (hMmask : ∀ (a0 a1 : A) (σ0 : Fl4Spec.State Unit), MR a0 σ0.machineState → arI.mask_irq a0 w true = ok a1 →
      MR a1 (maskMs σ0 i true).machineState)
    (hMack : ∀ (a1 : A) (ms : Fl4Spec.MachineState), MR a1 ms → arI.ack_irq a1 w ⦃ a2 => MR a2 ms ⦄)
    (hMsig : ∀ (s1 : S) (a1 : A) (σ1 : Fl4Spec.State Unit) (n b : U64), MR a1 σ1.machineState →
      notification.send_signal st arI s1 a1 n b ⦃ r => ∀ σ', ((), σ') ∈ (Fl4Spec.sendSignalVF (Z := Unit) on rc n.bv b.bv σ1).1 →
        MR r.2 σ'.machineState ⦄) :
    interrupt.handle_interrupt st arI s a w ⦃ r =>
      (σ.interruptStates i = .irqInactive ∧ (Fl4Spec.handleInterruptVF (Z := Unit) on rc i σ).2) ∨
        ∃ z ∈ (Fl4Spec.handleInterruptVF (Z := Unit) on rc i σ).1,
          ((∃ (V' : XVs) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
            VmEptState (L := L) arI V X XL AR (Z.mv Z.G V') H Cs Ac' Lst' D' r.1 r.2 z.2) ∧
            VmOrc st on rc r.1 z.2) ∧
          MR r.2 z.2.machineState ⦄ := by
  rw [handleInterruptVF_hiS]
  have B := J.1.1
  obtain ⟨⟨Q0, R0, h0⟩, -⟩ := B.blk
  exact B.handleIrqJG
    (Q := fun s1 a1 σ1 => (∃ (V' : XVs) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
      VmEptState (L := L) arI V X XL AR (Z.mv Z.G V') H Cs Ac' Lst' D' s1 a1 σ1) ∧ VmOrc st on rc s1 σ1)
    hARI hAT hR
    (fun ⟨V1, Ac1, Lst1, D1, B1, F1⟩ hw hk => ⟨⟨V1, Ac1, Lst1, D1, J.ofNat B1 F1⟩,
      FootN.vmOrc h0 hO (footN_tmArm h0.nodes h0.cur hw) (fun t y' h hr => ⟨y', by rw [← hk]; exact h, hr⟩)
        (fun t y' h => by
          rw [hk] at h
          obtain ⟨u, hu, rfl⟩ := B.obj.tcb t y' h
          exact ⟨u, B.zH.1 u hu, rfl⟩)⟩)
    (fun ms ⟨⟨V1, Ac1, Lst1, D1, J1⟩, O1⟩ hum hA => by
      obtain ⟨Lst2, B2, F2⟩ := J1.1.1.msArJ ms _ hum (fun _ => hA)
      exact ⟨⟨V1, Ac1, Lst2, D1, J1.ofNat (V' := V1) B2 F2⟩, O1⟩)
    (fun ⟨⟨_, _, _, _, J1⟩, _⟩ => J1.1.1.xtop.fin.1.1.2.2.2.2.2.2)
    (fun p b hp => WP.spec_mono (J.signalVFk hAT hVA hK hmb hp b hO) fun _ ⟨σ', Ac', Lst', D', h1, _, J', O'⟩ =>
      ⟨σ', h1, ⟨Z.vs, Ac', Lst', D', J'⟩, O'⟩)
    w i hwi h126 h127 hackAR hMmask hMack hMsig

set_option maxHeartbeats 4000000 in
/-- **`handle_interrupt` at `VmEptState` against `handleInterruptVF`** (module docstring): every branch ends at
`VmEptState` (fresh VSpace sets), a machine-state predicate `MR` carried as in `JAtZB.handleIrqJB`. (gen 42b75)
`VmEptState.handleIrqVFk`'s corollary, statement unchanged. -/
theorem VmEptState.handleIrqVF {MR : A → Fl4Spec.MachineState → Prop} (hARI : ARIface arI AR)
    (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {on rc : Fl4Spec.ObjRef → Bool}
    (hO : VmOrc st on rc s σ) (hR : MR a σ.machineState)
    (w : U64) (i : Fl4Spec.Irq) (hwi : w.val = i.toNat) (h126 : w.val ≠ 126) (h127 : w.val ≠ 127)
    (hackAR : ∀ (a1 : A) (c : Fl4Spec.Cr3), AR a1 c → arI.ack_irq a1 w ⦃ a2 => AR a2 c ⦄)
    (hMmask : ∀ (a0 a1 : A) (σ0 : Fl4Spec.State Unit), MR a0 σ0.machineState → arI.mask_irq a0 w true = ok a1 →
      MR a1 (maskMs σ0 i true).machineState)
    (hMack : ∀ (a1 : A) (ms : Fl4Spec.MachineState), MR a1 ms → arI.ack_irq a1 w ⦃ a2 => MR a2 ms ⦄)
    (hMsig : ∀ (s1 : S) (a1 : A) (σ1 : Fl4Spec.State Unit) (n b : U64), MR a1 σ1.machineState →
      notification.send_signal st arI s1 a1 n b ⦃ r => ∀ σ', ((), σ') ∈ (Fl4Spec.sendSignalVF (Z := Unit) on rc n.bv b.bv σ1).1 →
        MR r.2 σ'.machineState ⦄) :
    interrupt.handle_interrupt st arI s a w ⦃ r =>
      (σ.interruptStates i = .irqInactive ∧ (Fl4Spec.handleInterruptVF (Z := Unit) on rc i σ).2) ∨
        ∃ z ∈ (Fl4Spec.handleInterruptVF (Z := Unit) on rc i σ).1,
          (∃ (V' : XVs) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
            VmEptState (L := L) arI V X XL AR (Z.mv Z.G V') H Cs Ac' Lst' D' r.1 r.2 z.2) ∧
          MR r.2 z.2.machineState ⦄ :=
  WP.spec_mono (J.handleIrqVFk hARI hAT hVA hK hmb hO hR w i hwi h126 h127 hackAR hMmask hMack hMsig)
    fun _ h => h.imp id fun ⟨z, hz, ⟨hJ, _⟩, hm⟩ => ⟨z, hz, hJ, hm⟩

/-- (gen 42b73) **`VmOrc` across timer-word writes** (`TmW`: the TCBs' timer fields, every core's timer heads, this
core's `REPROGRAM`) with the spec heap kept: no `AFFINITY` word and no other core's `CUR_THREAD` is a timer word. -/
theorem VmOrc.tmw (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {on rc : Fl4Spec.ObjRef → Bool}
    (hO : VmOrc st on rc s σ) {s' : S} {σ' : Fl4Spec.State Unit}
    (hw : P1.WritesIn st s s' (TmW (L := L) Z.T Cs Z.c s)) (hk : σ'.kheap = σ.kheap) : VmOrc st on rc s' σ' := by
  obtain ⟨⟨Q, R, h0⟩, -⟩ := J.blk
  refine hO.keep (fun t y' h hr => ⟨y', by rw [← hk]; exact h, hr⟩) hw.2.1 (fun t y' h hr => ?_)
    (fun t y' h hr hne => ?_)
  · rw [hk] at h
    obtain ⟨u, hu, rfl⟩ := J.obj.tcb t y' h
    have hta := h0.tcbs u (J.zH.1 u hu)
    have hv : (P1.affA u).val = u.val + 3520 := by
      rw [show P1.affA u = core.num.U64.wrapping_add u 3520#u64 from rfl, P1.field_val hta (by simp)]; simp
    exact hw.mem_eq (P1.field_aligned hta (by simp) (by simp)) fun hb => J.tmw_ne_tcb hb hu hv (Or.inl (by omega)) rfl
  · rw [hk] at h
    obtain ⟨u, hu, rfl⟩ := J.obj.tcb t y' h
    have hc : L.mem s (P1.affA u) ∈ Cs := h0.aff u (J.zH.1 u hu)
    have hN : P1.NodePlaced st Z.T s (L.mem s (P1.affA u)) := by rw [J.tcbs_eq.1]; exact h0.nodes _ hc
    have h0v : layout.node.CUR_THREAD.val = 0 := by simp [layout.node.CUR_THREAD]
    show L.mem s' (L.nodeAt s' (L.mem s (P1.affA u)) layout.node.CUR_THREAD) =
      L.mem s (L.nodeAt s (L.mem s (P1.affA u)) layout.node.CUR_THREAD)
    rw [P1.nodeAt_of_ksb hw.1]
    exact hw.mem_eq (P1.nodeAt_aligned hN (by omega) (by omega)) fun hb =>
      J.tmw_ne_node hb hc (by omega) (by omega) (by omega) (by omega) rfl

/-- (gen 42b73) One fired timer of the extended spec is `FireG` at `sendSignalVF`. -/
theorem fireG_sendSignalVF (on rc : Fl4Spec.ObjRef → Bool) :
    FireG (Fl4Spec.sendSignalVF (Z := Unit) on rc) = Fl4Spec.fl4TimerFireVF (Z := Unit) on rc := rfl

/-- (gen 42b73) The fire loop's record at `VmEptState` (fresh VSpace sets) with `VmOrc`. -/
abbrev VmFireP (V X : Set U64) (XL : U64 → Nat) (Z : XSets) (H : P1.Heap) (Cs : Set U64) (on rc : Fl4Spec.ObjRef → Bool)
    (s1 : S) (a1 : A) (σ1 : Fl4Spec.State Unit) : Prop :=
  ∃ (V1 : XVs) (Ac1 : Set U64) (Lst1 : U64 → List U64) (D1 : Set U64),
    VmEptState (L := L) arI V X XL AR (Z.mv Z.G V1) H Cs Ac1 Lst1 D1 s1 a1 σ1 ∧ VmOrc st on rc s1 σ1

set_option maxHeartbeats 4000000 in
/-- (gen 42b73, ruling 17:14Z item 2) **FL4's TCB timers at `VmEptState` against the extended spec's
`fl4TimerFireVF`** (ScFireJ's `fire_loopG` at `P := VmFireP`, `sig := sendSignalVF on rc`): the timer-word and
`REPROGRAM` writes are native steps (`JAtZB.tmwN`, `JAtZB.reprogramN`) keeping `VmOrc` (`VmOrc.tmw`), each signal is
`VmEptState.signalVFk`. -/
theorem VmEptState.fire_loopVF (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄) {on rc : Fl4Spec.ObjRef → Bool}
    (s : S) (a : A) (now i : U64)
    (h : FireInvG (VmFireP (st := st) (arI := arI) (AR := AR) V X XL Z H Cs on rc) (Fl4Spec.sendSignalVF (Z := Unit) on rc) σ s a) :
    timer.fire_loop st arI s a now i ⦃ r =>
      FireInvG (VmFireP (st := st) (arI := arI) (AR := AR) V X XL Z H Cs on rc) (Fl4Spec.sendSignalVF (Z := Unit) on rc) σ r.1 r.2 ⦄ :=
  fire_loopG (Z := Z) (H := H) (Cs := Cs) (AR := AR)
    (fun ⟨V1, Ac1, Lst1, D1, J1, _⟩ => ⟨V1, Ac1, Lst1, D1, J1.1.1⟩)
    (@fun _ _ _ _ V1 Ac1 Lst1 D1 ⟨_, _, _, _, J0, O0⟩ B2 hw =>
      ⟨V1, Ac1, Lst1, D1, J0.ofNat (V' := V1) B2 (J0.1.1.tmwN hw), VmOrc.tmw J0.1.1 O0 hw rfl⟩)
    (fun ⟨V1, Ac1, Lst1, D1, J1, O1⟩ => ⟨V1, Ac1, Lst1, D1,
      J1.ofNat (V' := V1) J1.1.1.reprogramJ J1.1.1.reprogramN, VmOrc.tmw J1.1.1 O1 J1.1.1.reprogram_w rfl⟩)
    (fun n b ⟨V1, _, _, _, J1, O1⟩ hn => WP.spec_mono (J1.signalVFk hAT hVA hK hmb hn b O1)
      fun _ ⟨σ', Ac', Lst', D', h1, h2, J', O'⟩ => ⟨σ', h1, h2, V1, Ac', Lst', D', J', O'⟩)
    s a now i h

end

end

end Fl4Proofs.P3
