/-
P3 (line mmuAD, gen 42b74, the Architect's ruling 18:47Z, (c3) part 3): **the MCS preemption point keeps `VmOrc`, the
preemption path at `VmEptState`, and the TCB timers against `fl4AwakenVF`**.

* **`handle_timeout_blkN`**: a timeout fault whose handler cap names an endpoint idle or sending after the fault words
  are written (`set_fault_timeout_eq`) blocks the thread: P1's `BXI` after and a `FootN Kp Nd` step (P1's
  `send_ipc.block`, P2/FootN4's `send_ipc.blockFootN`; no transfer, so none of P2's transfer premises).
* **`JHole.mcsFootN`** (the ruling's `AffK` of the preemption point, items 1(a) and 1(b)): at a hole under
  `PPCov ∨ PPCovT`, FL4's `mcs_preemption_point` is a `FootN ∅ True` step from the hole (P3JPreSt's
  `syscall.mcs_preemption_point.tmoN`), so it keeps every TCB's `AFFINITY`, the core and every other core's
  `CUR_THREAD`. `TmoKCv` is vacuous under `PPCov` (no endpoint timeout handler: `valid_timeout_handler` is the
  hole's, `valid_timeout_handler_rel`; or a round-robin SC: the period word is the hole's, `ScRel1.period`), and
  under `PPCovT` it is `handle_timeout_blkN` at the state `ChgW` writes reach: the handler slot and the endpoint's
  state word are no SC word, no node word and no fault word of the thread (P1's `HeapOK.disj`, `JKern.hnd`,
  `EPlaced.et`).
* **`FootN.vmOrc`**: a `FootN ∅ True` step with the spec heap moving under `RvmSub` keeps `VmOrc` (`VmOrc.keep`;
  moved to P3/VmOracle in gen 42b75).
* `preemptionPathVF_ppG` (spec, `rfl`): the extended path is XTopJointPreempt's `ppG` at `maybeHandleInterruptVF`;
  `mem_maybeHandleVF_none` / `mem_maybeHandleVF_some`.
* **`VmEptPre.preemptPathVF`** (item 2): from P3/RetVmReset's `VmEptPre` (the preempted state at `VmEptState`) under
  `PPCov ∨ PPCovT`, with `VmOrc` at the preempted state, FL4's `after_invocation (Err _)` ends at an outcome of
  `preemptionPathVF on rc` with `VmEptState` (fresh VSpace sets) and `MR`: the hole by XTopJointMRPP's
  `JAtZB.ppJHM`, the MCS part by XTopJointMRPath2's `JHole.mcsPPJZMG` at the tail `maybeHandleInterruptVF` with
  `JHole.mcsFootN` beside it (`VmOrc` after, `FootN.vmOrc`), `VmEptState.ofNat` along the composed native
  footprint, the IRQ take (`MachPlat.takeAt`) and P3/VmOracle's `VmEptState.handleIrqVF` (an inactive line excluded
  by `ValidIrqMasks`, `gai_active`).
* **`VmEptState.fireVF`** (item 3): FL4's `timer.fire` from `VmEptState` with `VmOrc` against `fl4AwakenVF on rc`
  (P3/VmOracle's `VmEptState.fire_loopVF`).

(gen 42b75, ruling 19:49Z items 1–2: every preemption hole but `PPRest`, zero new premises)
* `TmoBlk` (the current thread's endpoint timeout handler names an idle or sending endpoint) and **`PPRest`** (the holes
  left: `CurInv`, schedulable, insufficient budget, a raisable timeout fault (`¬ NoTmoSend`) to a receiving endpoint
  (`¬ TmoBlk`) or from a `runningVM` current thread — 42b76).
* `JHole.sched_of_F` (FL4's `is_schedulable` facts give the spec's `schedulable`, `schedulable_eq`);
  **`JHole.mcsFootNG`**: the preemption point from any hole is a `FootN ∅ True` step under `CtOK`-style SC linkage, no
  switch to the current thread and, where it is schedulable, `NoTmoSend` or `TmoBlk` (P3JPreSt's `tmoN`, whose
  `htmo` is now asked only in the schedulable arm); `JHole.mcsFootN` its corollary.
* **`JHole.mcsPPVF`**: the MCS part from every hole outside `PPRest` (the cases of XTopJointMRHole's `hPre_ofZQIMN`,
  each by its `ppG` form `mcsPPJZMG` / `mcsPPJIMG` / `mcsPPJSMG` / `mcsPPJAMG` / `mcsPPJCMG` / `mcsPPJUMG`) with its
  footprint. **`VmEptPre.preemptPathVFk`**: the preemption path at `VmEptState` from every hole outside `PPRest`,
  `VmOrc` after, no `hMsig` (P3/VmOracle's `handleIrqVFk`, `msig_sendSignalVF`); `VmEptPre.preemptPathVF` its
  corollary (statement unchanged).

(gen 42b78, ruling 23:24Z item 1: the receiving-endpoint holes, zero new premises)
* **`handle_timeout_ipcN`**: a timeout fault on any endpoint is P1's `BlkOK` after and an `IpcFootN ∅ True` step at
  any word set `Ω` and user words `U` with `UserOK` / `BufAt` (P1's `send_ipc.ipcT` beside P2/FootN5's
  `send_ipc.footPNT`, the transfer from the faulting thread by `xferOKAt_fault`, its guard after the dequeue from the
  dequeue's TCB-word frame and the fault word written by `set_fault`).
* `OmegaB H Z σ` (the hole's word set without the IPC-buffer words `BufU`). **`JHole.mcsTmoG`**: `mcsFootNG`'s
  prefix over any property `G` kept by `FootN ∅ True` steps (P3JPreSt's `tmoNG`), the endpoint handler read off the
  hole; `JHole.mcsFootNG` (statement unchanged) and **`JHole.mcsIpcN`** (no `TmoBlk`: the fault at `OmegaB` with
  `U := BufU Z σ0`, `BufAt` from the base's `JAtZB.bufAtJ` along `KFoot` and `ChgW` (`KFoot.ne_tcbw`), `BXI.reΩ` there
  and back as `JAtZ.bxiU`) are its instances.
* `PPRest` narrowed to the `runningVM` case; **`PPRecv`** the receiving-endpoint holes. `JHole.mcsPPVF` takes them
  by XTopJointMRPath4's `mcsPPJRMG` beside `mcsIpcN`, its footprint now `IpcFootN ∅ True` at `OmegaB` / `BufU`
  (`IpcFootN.vmOrc` in `VmEptPre.preemptPathVFk`); both ask the platform's `ticks_to_us` / `maxTicksToUs` [P]
  (existing, as P3/VmDisp / VmDelCap) only on `PPRecv` holes (`hTU`); `VmEptPre.preemptPathVF` unchanged.

(gen 42b79, ruling 00:11Z item 2, route (B): every preemption hole, zero new premises) **`PPRest` is gone**: its
`runningVM` case is excluded by `hnv : ¬ NoTmoSend σ → ¬ RunningVM σ` (P3/VmPerfRvm's `RunningVM`), which
`JHole.mcsPPVF` and `VmEptPre.preemptPathVFk` take in place of `¬ PPRest σ` (statements changed); at a preempted
invocation it is P3/VmPerfRvm's `perfCtNVmVF` (the extended dispatcher makes no thread `runningVM`) from the
invocation's entry. `VmEptPre.preemptPathVF` unchanged (`PPCov` gives `NoTmoSend`, `PPCovT` a running or restarting
current thread).

Premises: no named premise. The platform records are the existing [P] ones (`ARIface`, `ARKeep`, `ArchTotal`,
`MachPlat`, `MRKeep`, `PPPlatA`, `IrqPlatA`, `max_release_time`, `numDomains = 1`, [P] `ZvVirtAgree`, the platform's
`MIN_BUDGET`); `VmEptPre.preemptPathVF` takes `VmEptState.handleIrqVF`'s `hMsig` (the spec signal keeps `MR`) as given.
New file.
-/
import Fl4Proofs.P3.VmOracle
import Fl4Proofs.P3.P3JPreSt
import Fl4Proofs.P3.RetVmReset
import Fl4Proofs.P3.VmPerfRvm
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section Spec
open Fl4Spec

/-- The extended preemption path is `ppG` at the extended handler (module docstring). -/
theorem preemptionPathVF_ppG (on rc : ObjRef → Bool) :
    preemptionPathVF (Z := Unit) on rc = ppG (maybeHandleInterruptVF on rc true) := rfl

/-- (gen 42b75) **The current thread's endpoint timeout handler, if any, names an endpoint idle or sending** (a
timeout fault to it blocks the thread: P1's `send_ipc.block`). -/
def TmoBlk (σ : State Unit) : Prop :=
  ∀ xt p bd r, σ.kheap σ.curThread = some (.tcb xt) → xt.tcbTimeoutHandler = .endpointCap p bd r →
    ∀ xe, σ.kheap p = some (.endpoint xe) → Endp.CanBlock false xe

/-- (gen 42b78) **The receiving-endpoint preemption holes**: the current thread `CurInv`, schedulable, with
insufficient budget, a timeout fault it may raise (`¬ NoTmoSend`), not `runningVM`, and its timeout fault going to a receiving endpoint (`¬ TmoBlk`), the only holes whose
spec side (ScChargeTR's `checkBudgetTR`) reads the platform's `ticks_to_us` and `maxTicksToUs`. -/
def PPRecv (σ : State Unit) : Prop :=
  Sched.CurInv σ ∧ schedulable σ.curThread σ = true ∧
    ¬ (∀ y n, σ.kheap σ.curSc = some (.schedContext y n) →
      refillSufficient σ.consumedTime (refillHd y) = true) ∧
    ¬ Sched.NoTmoSend σ ∧
    ∃ xt, σ.kheap σ.curThread = some (.tcb xt) ∧ xt.tcbState ≠ .runningVM ∧ ¬ TmoBlk σ

/-- `maybe_handle_interrupt` (extended) with no pending line. -/
theorem mem_maybeHandleVF_none {on rc : ObjRef → Bool} {σ σ' : State Unit}
    (h : doMachineOp (Z := Unit) (getActiveIRQ true) σ = ({(none, σ')}, False)) :
    ((), σ') ∈ (maybeHandleInterruptVF (Z := Unit) on rc true σ).1 := by
  unfold maybeHandleInterruptVF
  exact mem_bind_nd (x := (none, σ')) (by rw [h]; rfl) rfl

/-- `maybe_handle_interrupt` (extended) with a pending line. -/
theorem mem_maybeHandleVF_some {on rc : ObjRef → Bool} {σ σ' : State Unit} {i : Irq} {z : Unit × State Unit}
    (h : doMachineOp (Z := Unit) (getActiveIRQ true) σ = ({(some i, σ')}, False))
    (hz : z ∈ (handleInterruptVF (Z := Unit) on rc i σ').1) :
    z ∈ (maybeHandleInterruptVF (Z := Unit) on rc true σ).1 := by
  unfold maybeHandleInterruptVF
  exact mem_bind_nd (x := (some i, σ')) (by rw [h]; rfl) hz

end Spec

section
open Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- **A timeout fault on an idle or sending endpoint is a `FootN` step** (module docstring). -/
theorem handle_timeout_blkN {T Cs Ω : Set U64} {H : P1.Heap} {Sg Rp Scs Nt : Set U64} {Zb : U64 → Nat}
    {Ac Kp : Set U64} {Nd : Prop} (s : S) (a : A) (t f : U64) {cv : capability.Cap}
    (h : P1.BlkOK st T Cs Ω H Sg Rp Scs Nt Zb Ac s) (hc : P1.CanBlock st T Ac s t) (hKt : t ∉ Kp)
    (hHΩ : P1.HdrΩ Nd Ω Scs) (hcv : capAt (L.mem s) (slotOf t 4) = ok cv)
    (hep : ∀ p b x y g gr, cv = .Endpoint p b x y g gr → H p = some .ep ∧
      ∀ s1 : S, P1.WritesIn st s s1 (fun w => ((w = tFaultA t ∨ w = tFw0A t) ∨ w = tFw1A t) ∨ w = tFw2A t) →
        L.epState s1 p = 0#u64 ∨ L.epState s1 p = 1#u64) :
    faults.handle_timeout st arI s a t (error.Fault.Timeout f) ⦃ s' _ =>
      P1.BXI st T Cs Ω H Sg Rp Scs Nt Zb Ac s' ∧ P1.FootN st Kp Nd T Cs Sg Scs Zb (P1.EH H) s s' ⦄ := by
  have ht := hc.mem
  obtain ⟨⟨Q, R, q0⟩, -, -, -, -⟩ := id h
  have hta := q0.tcbs t ht
  unfold faults.handle_timeout
  rw [tcb_slot_timeout]
  apply ok_bind_spec
  rw [slot_cap_eq, hcv]
  apply ok_bind_spec
  refine WP.spec_bind (Pₘ := fun r : Bool × S × A => P1.BXI st T Cs Ω H Sg Rp Scs Nt Zb Ac r.2.1 ∧
      P1.FootN st Kp Nd T Cs Sg Scs Zb (P1.EH H) s r.2.1) ?_ ?_
  · unfold faults.send_fault_ipc
    cases cv
    all_goals first | exact (WP.spec_ok _).2 ⟨P1.BlkOK.bxi h, P1.FootN.refl s⟩ | skip
    rename_i p b x y g gr
    obtain ⟨hpH, hst⟩ := hep p b x y g gr rfl
    dsimp only
    refine WP.spec_bind (WP.spec_and (WP.spec_and (P1.faults.set_fault.blk (U := ∅) s t (error.Fault.Timeout f) h ht
        (fun _ h => by simp at h) hc) (P1.faults.set_fault.kwN (Kp := Kp) (Nd := Nd) (Cs := Cs) (Sg := Sg) (Scs := Scs)
          (Z := Zb) (Es := P1.EH H) s t _ q0.tcbs q0.nodes q0.cur ht))
      (set_fault_timeout_eq s t f)) ?_
    rintro s1 ⟨⟨⟨h1, -, hc1⟩, F1⟩, e1⟩
    have w1 : P1.WritesIn st s s1 (fun w => ((w = tFaultA t ∨ w = tFw0A t) ∨ w = tFw1A t) ∨ w = tFw2A t) := by
      rw [e1]
      exact (((P1.writesIn_wr (a_fault hta).1).trans (P1.writesIn_wr (a_fw0 hta).1)).trans
        (P1.writesIn_wr (a_fw1 hta).1)).trans (P1.writesIn_wr (a_fw2 hta).1)
    obtain ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hSg1⟩ := h1
    refine WP.spec_bind (WP.spec_and (P1.endpoint.send_ipc.block arI s1 a true false b g gr false t p Q1 R1 q1 hB1 hX1
        hS1 hSg1 (fun _ => hc1) hpH (hst s1 w1))
      (P1.endpoint.send_ipc.blockFootN (Kp := Kp) (Nd := Nd) (Sg := Sg) (Scs := Scs) (Z := Zb) arI s1 a true false b g gr
        false t p q1 (fun _ => hc1) hpH (hst s1 w1) hKt hHΩ)) ?_
    rintro ⟨s2, a1⟩ hh
    simp only [WP.uncurry'_pair] at hh
    obtain ⟨⟨q2, hB2, hX2, hS2, hSg2⟩, F2⟩ := hh
    exact (WP.spec_ok _).2 ⟨⟨⟨Q1, R1, q2⟩, hB2, hX2, hSg2, hS2⟩, F1.trans F2⟩
  · rintro ⟨x, s2, a2⟩ h2
    exact (WP.spec_ok _).2 h2

/-- (gen 42b78) **The hole's word set without the IPC-buffer words** (`BufU`): where the timeout fault's message
transfer runs (`JHole.mcsIpcN`; XTopJointKEntryFF's `OmegaU` without the VSpace words). -/
def OmegaB (H : P1.Heap) (Z : XSets) (σ : Fl4Spec.State Unit) : Set U64 :=
  {b | b ∈ P1.Heap.omega H ∧ b ∉ BufU Z σ}

set_option maxHeartbeats 4000000 in
/-- (gen 42b78, ruling 23:24Z item 1) **A timeout fault on any endpoint is an `IpcFootN` step** (module docstring):
`set_fault` (`set_fault_timeout_eq`, a `FootN` step), then P1's `send_ipc.ipcT` beside P2/FootN5's
`send_ipc.footPNT`, the transfer asked only from the faulting thread (`xferOKAt_fault`: its guard, the buffer
placement `BufAt` and the fault word `Timeout`, holds after the receiver's dequeue by its TCB-word frame), the
transfer's own footprint `do_fault_transfer.xsfc` / `XferWC.ipcN`. -/
theorem handle_timeout_ipcN {T Cs Ω U : Set U64} {H : P1.Heap} {Sg Rp Scs Nt : Set U64} {Zb : U64 → Nat}
    {Ac : Set U64} (hA : P0.ArchTotal arI) (s : S) (a : A) (t f : U64) {cv : capability.Cap}
    (h : P1.BlkOK st T Cs Ω H Sg Rp Scs Nt Zb Ac s) (hU : P1.UserOK st T Cs Ω H U s)
    (hBA : P1.BufAt st T Cs H Sg Scs Zb U s) (hc : P1.CanBlock st T Ac s t)
    (hcv : capAt (L.mem s) (slotOf t 4) = ok cv)
    (hep : ∀ p b x y g gr, cv = .Endpoint p b x y g gr → H p = some .ep) :
    faults.handle_timeout st arI s a t (error.Fault.Timeout f) ⦃ s' _ =>
      P1.BlkOK st T Cs Ω H Sg Rp Scs Nt Zb Ac s' ∧ P1.IpcFootN st ∅ True T Cs Ω Sg Scs Zb (P1.EH H) U s s' ⦄ := by
  have ht := hc.mem
  obtain ⟨⟨Q, R, q0⟩, -, -, -, -⟩ := id h
  have hta := q0.tcbs t ht
  unfold faults.handle_timeout
  rw [tcb_slot_timeout]
  apply ok_bind_spec
  rw [slot_cap_eq, hcv]
  apply ok_bind_spec
  refine WP.spec_bind (Pₘ := fun r : Bool × S × A => P1.BlkOK st T Cs Ω H Sg Rp Scs Nt Zb Ac r.2.1 ∧
      P1.IpcFootN st ∅ True T Cs Ω Sg Scs Zb (P1.EH H) U s r.2.1) ?_ ?_
  · unfold faults.send_fault_ipc
    cases cv
    all_goals first | exact (WP.spec_ok _).2 ⟨h, P1.IpcFootN.refl s⟩ | skip
    rename_i p b x y g gr
    have hpH := hep p b x y g gr rfl
    dsimp only
    refine WP.spec_bind (WP.spec_and (WP.spec_and (P1.faults.set_fault.blk s t (error.Fault.Timeout f) h ht hU hc)
        (P1.faults.set_fault.kwN (Kp := ∅) (Nd := True) (Cs := Cs) (Sg := Sg) (Scs := Scs) (Z := Zb) (Es := P1.EH H)
          s t _ q0.tcbs q0.nodes q0.cur ht))
      (set_fault_timeout_eq s t f)) ?_
    rintro s1 ⟨⟨⟨h1, hU1, hc1⟩, F1⟩, e1⟩
    have w1 : P1.WritesIn st s s1 (fun w => ((w = tFaultA t ∨ w = tFw0A t) ∨ w = tFw1A t) ∨ w = tFw2A t) := by
      rw [e1]
      exact (((P1.writesIn_wr (a_fault hta).1).trans (P1.writesIn_wr (a_fw0 hta).1)).trans
        (P1.writesIn_wr (a_fw1 hta).1)).trans (P1.writesIn_wr (a_fw2 hta).1)
    -- `set_fault` writes only the four fault words of `t`
    have k01 : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val < 3376 ∨ 3400 < K.val) →
        L.mem s1 (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K) := by
      intro y hy K hK hK8 hKo
      have hn : ∀ K2 : U64, K2.val < 4096 → 3376 ≤ K2.val → K2.val ≤ 3400 →
          core.num.U64.wrapping_add y K ≠ core.num.U64.wrapping_add t K2 :=
        fun K2 h2 h3 h4 => P1.field_ne (q0.tcbs y hy) hta hK h2 (fun _ => by omega)
      refine w1.mem_eq (P1.field_aligned (q0.tcbs y hy) hK hK8) ?_
      unfold tFaultA tFw0A tFw1A tFw2A
      rintro (((e | e) | e) | e)
      · exact hn _ (by simp) (by simp) (by simp) e
      · exact hn _ (by simp) (by simp) (by simp) e
      · exact hn _ (by simp) (by simp) (by simp) e
      · exact hn _ (by simp) (by simp) (by simp) e
    -- the fault word reads `Timeout`
    have ft1 : L.mem s1 (tFaultA t) = fl4_abi.consts.fault.Timeout := by
      have hfv : ∀ K : U64, K.val < 4096 → K.val ≠ 3376 →
          (core.num.U64.wrapping_add t K).val ≠ (tFaultA t).val := fun K hK hne e =>
        P1.field_ne hta hta hK (by simp) (fun _ => by simpa using hne) (UScalar.eq_of_val_eq e)
      rw [e1, L.mem_wr_ne (a_fw2 hta).1 (a_fault hta).1 (hfv 3400#u64 (by simp) (by simp)),
        L.mem_wr_ne (a_fw1 hta).1 (a_fault hta).1 (hfv 3392#u64 (by simp) (by simp)),
        L.mem_wr_ne (a_fw0 hta).1 (a_fault hta).1 (hfv 3384#u64 (by simp) (by simp)),
        L.mem_wr_same (a_fault hta).1]
    -- the transfer's guard after the receiver's dequeue, from its TCB-word frame
    have hGd : ∀ s2 : S, (∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 →
          L.mem s2 (core.num.U64.wrapping_add y K) = L.mem s1 (core.num.U64.wrapping_add y K)) →
        L.ksb s2 = L.ksb s1 →
        P1.BufAt st T Cs H Sg Scs Zb U s2 ∧
          obj.Tcb.fault_type st t s2 ⦃ i => i ≠ fl4_abi.consts.fault.NullFault ⦄ := by
      intro s2 fr hk
      have k02 : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 →
          (K.val < 3376 ∨ 3400 < K.val) →
          L.mem s2 (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K) :=
        fun y hy K h1 h2 h3 h4 h5 => (fr y hy K h1 h2 h3 h4).trans (k01 y hy K h1 h2 h5)
      refine ⟨hBA.of_fr ⟨hk.trans (by rw [e1]; simp), fun y hy => ⟨?_, ?_, ?_⟩⟩, ?_⟩
      · exact k02 y hy 3512#u64 (by simp) (by simp) (by simp) (by simp) (by simp)
      · rw [P1.sbWordA_eq]; exact k02 y hy 64#u64 (by simp) (by simp) (by simp) (by simp) (by simp)
      · rw [P1.sbWordA8_eq]; exact k02 y hy 72#u64 (by simp) (by simp) (by simp) (by simp) (by simp)
      · refine WP.spec_mono (Fl4Proofs.P3.Endp.obj.Tcb.fault_type.spec s2 t) fun v hv => ?_
        have e3 : L.mem s2 (tFaultA t) = L.mem s1 (tFaultA t) :=
          fr t ht 3376#u64 (by simp) (by simp) (by simp) (by simp)
        rw [hv, e3, ft1]
        simp [fl4_abi.consts.fault.Timeout, fl4_abi.consts.fault.NullFault]
    obtain ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hSg1⟩ := h1
    have hK1 : P1.IpcFootN st ∅ True T Cs Ω Sg Scs Zb (P1.EH H) U s s1 := P1.FootN.ipc F1
    refine WP.spec_bind (WP.spec_and (P1.endpoint.send_ipc.ipcT hA s1 a true false b g gr false t p
        (P1.xferOKAt_fault hA ht) Q1 R1 (fun s2 _ _ _ fr hk => hGd s2 fr hk) q1 hB1 hX1 hS1 hSg1 hU1 hc1
        (fun e => by cases e) hpH)
      (P1.endpoint.send_ipc.footPNT hA s1 a true false b g gr false t p Q1 R1 q1 hB1 hX1 hS1 hSg1 hU1 hc1
        (fun e => by cases e) hpH (fun h => h) (fun _ h => (h : False).elim) (fun e => by cases e)
        (fun _ h => h) (P1.xferOKAt_fault hA ht) (fun s2 F2 fr => hGd s2 fr F2.1)
        (fun s2 => P1.IpcFootN st ∅ True T Cs Ω Sg Scs Zb (P1.EH H) U s s2)
        (fun _ _ h1 h2 => P1.IpcFootN.trans h1 (P1.FootDN.ipc h2)) hK1 ?_)) ?_
    · intro Ac' X Q' R' s2 a2 ep badge grant rcv hr hq hB2 hX2 hS2 hSg2 hU2 F2 hG2
      obtain ⟨hBA2, hft⟩ := hG2
      have h0 : P1.XSFC st T Cs Ω H Sg Rp Scs Nt Zb U (fun _ _ => True) Ac' X Q' R' s2 s2 :=
        P1.XSFC.start ⟨hq, hB2, hX2, hS2, hSg2, hU2⟩ trivial fun _ _ _ _ => trivial
      unfold ipc.do_ipc_transfer
      refine WP.spec_bind (hBA2.2 rcv hr) fun rb hb => ?_
      refine WP.spec_bind hft fun ft hft' => ?_
      split
      · exact absurd (by assumption) hft'
      · refine WP.spec_mono (P1.ipc.do_fault_transfer.xsfc hA h0 ht hr hb) fun s3 h3 => ?_
        exact P1.IpcFootN.trans (P1.IpcFootN.trans hK1 (P1.FootN.ipc F2))
          (P1.XferWC.ipcN hq hX2 hU2 hSg2.sub h3.2.2.1)
    · rintro ⟨s2, a1⟩ hh
      simp only [WP.uncurry'_pair] at hh
      exact (WP.spec_ok _).2 hh
  · rintro ⟨x, s2, a2⟩ h2
    exact (WP.spec_ok _).2 h2

end

section
open Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {MR : A → Fl4Spec.MachineState → Prop}

/-- (gen 42b75) **FL4's `is_schedulable` of the current thread at a hole is the spec's `schedulable`** (P3/SchedTcb's
`schedulable_eq`), in the form P1's `is_schedulable.spec'` gives it. -/
theorem JHole.sched_of_F {s0 : S} {a0 : A} {σ0 : Fl4Spec.State Unit} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (Hh : JHole (L := L) arI AR Z H Cs Ac Lst D s0 a0 σ0 s a σ)
    (h : P1.Runnable (L.mem s (P1.stA (L.curW s))) ∧ L.mem s (P1.scA (L.curW s)) ≠ 0#u64 ∧
      (L.mem s (P1.inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.rmax s (L.mem s (P1.scA (L.curW s))) ≠ 0#u64) :
    Fl4Spec.schedulable σ.curThread σ = true := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hS := Hh.xtop.fin.1.1.1
  have hR := Hh.xtop.fin.1.1.2.2.1
  obtain ⟨Qs, Rs, hc, hs⟩ := hS.lists
  have ecur : L.curW s = nodeW st s Z.c layout.node.CUR_THREAD := by
    unfold P1.LawfulStore.curW nodeW; rw [hc.cur]
  rw [ecur] at h1 h2 h3 h4
  have h4' : L.rmax s (L.mem s (P1.scA (nodeW st s Z.c layout.node.CUR_THREAD))) > 0#u64 := by
    generalize L.rmax s (L.mem s (P1.scA (nodeW st s Z.c layout.node.CUR_THREAD))) = x at h4 ⊢
    have hx : x.val ≠ 0 := fun e => h4 (UScalar.eq_of_val_eq (by simp [e]))
    show (0#u64 : U64).val < x.val
    simp; omega
  rw [hs.curThread, ← schedulable_eq hR hS hc.curT]
  exact decide_eq_true ⟨h1, h2, h4', h3⟩

set_option maxHeartbeats 4000000 in
/-- (gen 42b78, ruling 23:24Z item 1) **The MCS preemption point from any hole keeps a property `G` of the states
`FootN ∅ True` steps keep, given the timeout fault keeps it where it may be raised** (module docstring; the shared
prefix of `JHole.mcsFootNG` and `JHole.mcsIpcN`): the current thread's SC word is the current SC or none (`hcs`),
no switch to it pending (`hsw`), and, when the spec schedules it (P3JPreSt's `tmoNG`), `NoTmoSend` or `Pa`; under
`Pa` the fault (`harm`) is asked at the state `ChgW` writes reach, with the current thread's endpoint handler read
off the hole (its endpoint one of `Z.E`, the cap kept), every TCB field kept from the hole and the thread able to
block when it is neither idle nor queued. -/
theorem JHole.mcsTmoG {s0 : S} {a0 : A} {σ0 : Fl4Spec.State Unit} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (Hh : JHole (L := L) arI AR Z H Cs Ac Lst D s0 a0 σ0 s a σ) (hAT : P0.ArchTotal arI)
    (hcs : ∀ xt, σ.kheap σ.curThread = some (.tcb xt) →
      xt.tcbSchedContext = some σ.curSc ∨ xt.tcbSchedContext = none)
    (hsw : σ.schedulerAction ≠ .switchThread σ.curThread) {G : S → Prop}
    (hGF : ∀ s1 s2 : S, G s1 → P1.FootN st ∅ True (P1.Heap.tcbs H) Cs (P1.Heap.frame H) (P1.Heap.scs H)
      (P1.Heap.scBits H) (P1.EH H) s1 s2 → G s2) (hG0 : G s) {Pa : Prop}
    (htm : Fl4Spec.schedulable σ.curThread σ = true → NoTmoSend σ ∨ Pa)
    (harm : Pa → ∀ (s' : S) (a' : A) (f : U64), P1.BXI st (P1.Heap.tcbs H) Cs (P1.Heap.omega H) H (P1.Heap.frame H)
        (P1.Heap.replies H) (P1.Heap.scs H) (P1.Heap.ntfns H) (P1.Heap.scBits H) Ac s' →
      P1.WritesIn st s s' (ChgW st (P1.Heap.scs H) (P1.Heap.scBits H) s) → G s' →
      (∀ y ∈ P1.Heap.tcbs H, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
        L.mem s' (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K)) →
      ∀ (xt : Fl4Spec.Tcb) (p bd : Fl4Spec.Word) (r : Fl4Spec.CapRights) (ptr : U64) (cv : capability.Cap),
      σ.kheap σ.curThread = some (.tcb xt) → xt.tcbTimeoutHandler = .endpointCap p bd r → ptr.bv = p → ptr ∈ Z.E →
      capAt (L.mem s') (slotOf (L.curW s') 4) = ok cv →
      (∃ bdg sd rv g gr, cv = .Endpoint ptr bdg sd rv g gr) → L.curW s' = L.curW s →
      (σ.curThread ≠ σ.idleThread → (∀ d p, σ.curThread ∉ σ.readyQueues d p) →
        P1.CanBlock st (P1.Heap.tcbs H) Ac s' (L.curW s')) →
      faults.handle_timeout st arI s' a' (L.curW s') (error.Fault.Timeout f) ⦃ s'' _ =>
        P1.BXI st (P1.Heap.tcbs H) Cs (P1.Heap.omega H) H (P1.Heap.frame H) (P1.Heap.replies H) (P1.Heap.scs H)
          (P1.Heap.ntfns H) (P1.Heap.scBits H) Ac s'' ∧ G s'' ⦄) :
    syscall.mcs_preemption_point st arI s a ⦃ s' _ => G s' ⦄ := by
  have J := Hh.j0
  have hS := Hh.xtop.fin.1.1.1
  obtain ⟨Qs, Rs, hc, hs⟩ := hS.lists
  obtain ⟨⟨Q1, R1, q⟩, hB, hX, hSc, hSg⟩ := id Hh.blk
  have ecur : L.curW s = nodeW st s Z.c layout.node.CUR_THREAD := by
    unfold P1.LawfulStore.curW nodeW; rw [hc.cur]
  have ecsc : L.cscW s = nodeW st s Z.c layout.node.CUR_SC := by
    unfold P1.LawfulStore.cscW P1.LawfulStore.nodeA nodeW; rw [hc.cur]
  have hct : σ.curThread = (L.curW s).bv := by rw [ecur]; exact hs.curThread
  have hcT : L.curW s ∈ Z.T := by rw [ecur]; exact hc.curT
  have hpc : (nodeW st s Z.c layout.node.CUR_SC).bv = σ.curSc := hs.curSc.symm
  have hcsc : L.mem s (P1.scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (P1.scA (L.curW s)) := fun h0 => by
    obtain ⟨xt, hkt, -, -, hsct, -⟩ := hs.tcb _ hc.curT
    rw [ecur] at h0 ⊢; rw [ecsc]
    have hl := hcs xt (by rw [hs.curThread]; exact hkt)
    rw [hsct, Notif.optRef_ne h0] at hl
    rcases hl with hl | hl
    · exact P1.eq_of_bv (hpc.trans (Option.some.inj hl).symm)
    · cases hl
  have hna : L.actionW s ≠ L.curW s := actionW_ne_of hS hcT (by rw [← hct]; exact hsw)
  refine Fl4Proofs.P2.Stall.syscall.mcs_preemption_point.tmoNG (Nd := True) hAT s a Q1 R1 q hB hX hSg hSc hcsc hna
    hGF hG0 ?_
  intro hsF s' a' f Q' R' q' hB' hX' hSg' hS' hw hper hok hG hp hv
  -- the words `ChgW` writes are free words: the current thread and every TCB field kept
  have wF : P1.WritesIn st s s' (L.Free s (P1.Heap.omega H) Cs) := hw.mono' fun b hb hh => by
    rcases hh with ⟨c, hc', hin⟩ | e
    · exact Or.inl (hX.1.scW c hc' b hb hin)
    · exact e ▸ free_cur_node q.cur (by simp [layout.node.CONSUMED, LowFree])
  obtain ⟨-, kc, ki, -⟩ := free_keys q wF
  have hT := q.tcbs
  have hcTH : L.curW s ∈ P1.Heap.tcbs H := J.zH.1 _ hcT
  have fldY : ∀ y ∈ P1.Heap.tcbs H, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      L.mem s' (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K) := by
    intro y hy K hK hK8
    refine wF.mem_eq (field_aligned (hT _ hy) hK hK8) ?_
    rintro (hm | ⟨c, hc', o, ho, e⟩)
    · exact out_ne_field (q.omega _ hm) hy (hT _ hy) hK rfl
    · exact node_ne_field (q.nodes c hc') (by simp only [LowFree] at ho; omega) hy (hT _ hy) hK e.symm
  have fld := fldY _ hcTH
  -- the timeout-handler slot of the current thread kept
  have hta := hT _ hcTH
  have hsl0 : slotOf (L.curW s) 4 = core.num.U64.wrapping_add (L.curW s) 128#u64 := by
    apply UScalar.eq_of_val_eq
    rw [slotOf_val (by have := hta.fits; norm_num at this ⊢; omega), field_val hta (by simp)]; simp
  have hsl8 : core.num.U64.wrapping_add (slotOf (L.curW s) 4) 8#u64 = core.num.U64.wrapping_add (L.curW s) 136#u64 := by
    apply UScalar.eq_of_val_eq
    rw [hsl0, core.num.U64.wrapping_add_val_eq, field_val hta (by simp), field_val hta (by simp)]
    have := hta.fits; simp [U64.size_def, U64.numBits] at this ⊢; omega
  have hcapK : capAt (L.mem s') (slotOf (L.curW s') 4) = capAt (L.mem s) (slotOf (L.curW s) 4) := by
    rw [kc]; unfold capAt; rw [hsl8, hsl0, fld _ (by simp) (by simp), fld _ (by simp) (by simp)]
  have hval : faults.valid_timeout_handler st s' (L.curW s') = faults.valid_timeout_handler st s (L.curW s) := by
    unfold faults.valid_timeout_handler
    rw [tcb_slot_timeout, tcb_slot_timeout, bind_ok, bind_ok, slot_cap_eq, slot_cap_eq, hcapK]
  have hthT : Z.th (L.curW s) = some .tcb := by
    obtain ⟨xt, hkt, -⟩ := Hh.xtop.ipc.tcb _ hcT
    exact Hh.xtop.rel.tcbT hkt
  rw [hval] at hv
  obtain ⟨-, xt, hkt, hvt⟩ := spec_at (valid_timeout_handler_rel s σ Hh.xtop.rel.2.1.1 hthT) hv
  have hkt' : σ.kheap σ.curThread = some (.tcb xt) := by rw [hct]; exact hkt
  obtain ⟨p, bd, r, hth⟩ : ∃ p bd r, xt.tcbTimeoutHandler = .endpointCap p bd r := by
    revert hvt; cases xt.tcbTimeoutHandler <;> simp [Fl4Spec.isEpCap]
  rcases htm (Hh.sched_of_F hsF) with (hnt | hnt) | hpa
  · -- no endpoint timeout handler: `valid_timeout_handler` is false
    have h1 := hnt xt hkt'
    rw [hth] at h1
    simp [Fl4Spec.isEpCap] at h1
  · -- a round-robin current SC: its period word is `0`
    exfalso
    have hscC : nodeW st s Z.c layout.node.CUR_SC ∈ Z.C := Hh.curSc_in
    obtain ⟨x, n, hkx, hx⟩ := hs.scs _ hscC
    have hp0 : L.rperiod s (L.cscW s) = 0#u64 := by
      rw [ecsc]; exact P1.eq_of_bv (by rw [← hx.period, hnt x n (by rw [hs.curSc]; exact hkx)]; rfl)
    exact hp (hper.trans hp0)
  · -- an endpoint timeout handler: its endpoint is one of `Z.E` (the base's slot, `JAtZB.slotE`)
    have hkh0 : σ0.kheap (L.curW s).bv = some (.tcb xt) := by rw [← Hh.sfacts.2.2.2.2.1]; exact hkt
    obtain ⟨x0, c0, hk0, hc0, hca0⟩ := J.xtop.rel.2.1.1.timeoutCap hthT
    rw [hkh0] at hk0; cases hk0
    have habs0 := hca0.2
    rw [hth] at habs0
    obtain ⟨ptr0, b0, sd0, rv0, g0, gr0, rfl⟩ : ∃ ptr bdg sd rv g gr, c0 = .Endpoint ptr bdg sd rv g gr := by
      cases c0 <;> simp [absCap] at habs0; exact ⟨_, _, _, _, _, _, rfl⟩
    simp only [absCap, Fl4Spec.Cap.endpointCap.injEq] at habs0
    have hAS : AbsSlot Z.th ((L.curW s).bv, Fl4Spec.tcbCnodeIndex 4) := ⟨L.curW s, rfl, Or.inr ⟨hthT, 4, by decide, rfl⟩⟩
    have hpE : ptr0 ∈ Z.E := J.slotE hAS (by rw [tcbSlot4_eq]; exact hc0)
    -- the cap at the hole
    obtain ⟨xh, cv, hkh, hcv, hca⟩ := Hh.xtop.rel.2.1.1.timeoutCap hthT
    rw [hkt] at hkh; cases hkh
    have habs := hca.2
    rw [hth] at habs
    obtain ⟨ptr, bdg, sd, rv, g, gr, rfl⟩ : ∃ ptr bdg sd rv g gr, cv = .Endpoint ptr bdg sd rv g gr := by
      cases cv <;> simp [absCap] at habs; exact ⟨_, _, _, _, _, _, rfl⟩
    simp only [absCap, Fl4Spec.Cap.endpointCap.injEq] at habs
    obtain rfl : ptr = ptr0 := P1.eq_of_bv (habs.1.trans habs0.1.symm)
    -- the thread can block at the state `ChgW` writes reach, when neither idle nor queued
    have hcb' : σ.curThread ≠ σ.idleThread → (∀ d p, σ.curThread ∉ σ.readyQueues d p) →
        P1.CanBlock st (P1.Heap.tcbs H) Ac s' (L.curW s') := fun hni hnq => by
      have kq : L.mem s' (P1.inqA (L.curW s)) = L.mem s (P1.inqA (L.curW s)) := by
        rw [P1.inqA_eq]; exact fld _ (by simp) (by simp)
      have hnq0 : (L.mem s (P1.inqA (L.curW s)) &&& sched.Q_QUEUED) = 0#u64 := by
        by_contra hq'
        have hm := (hc.queued _ hcT).1 hq'
        exact hnq 0 _ (by rw [hct, hs.rq _ (hc.prio _ hcT), mem_map_bv]; exact hm)
      have ei : L.idleW s = nodeW st s Z.c layout.node.IDLE_THREAD := by
        unfold P1.LawfulStore.idleW nodeW; rw [hc.cur]
      have hni0 : L.idleW s ≠ L.curW s := fun e => hni (by rw [hct, hs.idleTh, ← ei, e])
      exact ⟨q'.curT, fun hb => blocked_not_runnable hb hok.run, runnable_ne_reply hok.run, by rw [kc, kq]; exact hnq0,
        hok.rel, hok.act, by rw [ki, kc]; exact hni0, fun _ => (hS'.act _ (hX'.2.2.bound _ q'.curT hok.bnd).1).2 hok.rmx⟩
    exact harm hpa s' a' f ⟨⟨Q', R', q'⟩, hB', hX', hSg', hS'⟩ hw hG fldY xt p bd r ptr _ hkt' hth habs.1 hpE
      (by rw [hcapK]; exact hcv) ⟨_, _, _, _, _, rfl⟩ kc hcb'

set_option maxHeartbeats 4000000 in
/-- (gen 42b75, ruling 19:49Z item 2) **The MCS preemption point from any hole is a `FootN ∅ True` step where its
timeout fault cannot reach a receiving endpoint** (module docstring): the current thread's SC word is the current SC
or none (`hcs`, P3/ScPPR's `CtOK`), no switch to it pending (`hsw`), and, when the spec schedules it (the only arm
calling `check_budget`, P3JPreSt's `tmoN`), no endpoint timeout handler or a round-robin SC (`NoTmoSend`), or an
endpoint handler on an idle or sending endpoint (`TmoBlk`, with the thread not idle and not queued). 42b74's
`JHole.mcsFootN` is its `PPCov ∨ PPCovT` corollary. (gen 42b78) Through `JHole.mcsTmoG` at `G := FootN`. -/
theorem JHole.mcsFootNG {s0 : S} {a0 : A} {σ0 : Fl4Spec.State Unit} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (Hh : JHole (L := L) arI AR Z H Cs Ac Lst D s0 a0 σ0 s a σ) (hAT : P0.ArchTotal arI)
    (hcs : ∀ xt, σ.kheap σ.curThread = some (.tcb xt) →
      xt.tcbSchedContext = some σ.curSc ∨ xt.tcbSchedContext = none)
    (hsw : σ.schedulerAction ≠ .switchThread σ.curThread)
    (htm : Fl4Spec.schedulable σ.curThread σ = true → NoTmoSend σ ∨
      (σ.curThread ≠ σ.idleThread ∧ (∀ d p, σ.curThread ∉ σ.readyQueues d p) ∧ TmoBlk σ)) :
    syscall.mcs_preemption_point st arI s a ⦃ s' _ => P1.FootN st ∅ True (P1.Heap.tcbs H) Cs (P1.Heap.frame H)
      (P1.Heap.scs H) (P1.Heap.scBits H) (P1.EH H) s s' ⦄ := by
  have J := Hh.j0
  refine Hh.mcsTmoG hAT hcs hsw (G := fun s' => P1.FootN st ∅ True (P1.Heap.tcbs H) Cs (P1.Heap.frame H)
    (P1.Heap.scs H) (P1.Heap.scBits H) (P1.EH H) s s') (fun _ _ h1 h2 => P1.FootN.trans h1 h2) (P1.FootN.refl s) htm ?_
  rintro ⟨hni, hnq, htb⟩ s' a' f hB' hw hG - xt p bd r ptr cv hkt hth hpb hpE hcv ⟨bdg, sd, rv, g, gr, rfl⟩ kc hcb
  obtain ⟨⟨Q1, R1, q⟩, -, -, -, -⟩ := id Hh.blk
  have hS := Hh.xtop.fin.1.1.1
  obtain ⟨Qs, Rs, hc, hs⟩ := hS.lists
  have hcT : L.curW s ∈ Z.T := by
    have ecur : L.curW s = nodeW st s Z.c layout.node.CUR_THREAD := by
      unfold P1.LawfulStore.curW nodeW; rw [hc.cur]
    rw [ecur]; exact hc.curT
  have hta := q.tcbs _ (J.zH.1 _ hcT)
  -- the endpoint idle or sending at the hole
  have hHe : H ptr = some .ep := J.zH.2.1 ptr hpE
  obtain ⟨xe, hke, hxe⟩ := Hh.xtop.ipc.ep ptr hpE
  have hcbe : Endp.CanBlock false xe := htb xt p bd r hkt hth xe (by rw [← hpb]; exact hke)
  have hst2 : stOf (L.mem s) ptr = 0#u64 ∨ stOf (L.mem s) ptr = 1#u64 := by
    cases xe with
    | idleEP => exact Or.inl hxe.1
    | sendEP q => exact Or.inr hxe.1
    | recvEP q => simp [Endp.CanBlock] at hcbe
  -- its state word: no SC word, no node word, no fault word of the thread
  have hpl := J.ip.e.ep ptr hpE
  have hev : (epTSA ptr).val = ptr.val + 8 := by
    unfold epTSA
    rw [core.num.U64.wrapping_add_val_eq]
    have e8 : layout.ep.TAIL_STATE.val = 8 := by unfold layout.ep.TAIL_STATE; rfl
    rw [e8]
    have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
    rw [hsz]
    exact Nat.mod_eq_of_lt (by omega)
  have hal1 : Aligned (epTSA ptr) := by
    show (epTSA ptr).val % 8 = 0
    rw [hev]; omega
  have hnc : ¬ ChgW st (P1.Heap.scs H) (P1.Heap.scBits H) s (epTSA ptr) := by
    rintro (⟨c, ⟨z, hz⟩, hin⟩ | e)
    · have hne : ptr ≠ c := fun e => by rw [e, hz] at hHe; cases hHe
      have hd := J.kern.heap.disj ptr .ep c (.sc z) hHe hz hne
      have hzb : P1.Heap.scBits H c = z := by unfold P1.Heap.scBits; rw [hz]
      rw [hzb] at hin
      obtain ⟨h1, h2⟩ := hin
      simp only [P1.HKind.bits, show (2 : ℕ) ^ 4 = 16 from rfl] at hd
      rw [hev] at h1 h2
      omega
    · have hN := q.nodes _ q.cur
      have hv := P1.nodeAt_val hN (off := layout.node.CONSUMED) (by simp [layout.node.CONSUMED])
      have hd := J.kern.hnd ptr .ep hHe (L.cpu s) q.cur
      simp only [P1.HKind.bits, show (2 : ℕ) ^ 4 = 16 from rfl] at hd
      have hnb : L.nodeBase s (L.cpu s) = L.nodeBase s0 (L.cpu s) := by
        show (L.ksb s).val + 13568 + (L.cpu s).val * 4288 = (L.ksb s0).val + 13568 + (L.cpu s).val * 4288
        rw [Hh.ws.1]
      have h40 : layout.node.CONSUMED.val = 40 := by simp [layout.node.CONSUMED]
      have := congrArg UScalar.val e
      rw [hev, hv, hnb, h40] at this
      omega
  have het := J.ip.e.et ptr hpE _ hcT
  have hfv : ∀ K : U64, K.val < 4096 → (epTSA ptr).val ≠ (core.num.U64.wrapping_add (L.curW s) K).val := by
    intro K hK
    rw [hev, field_val hta hK]
    omega
  have hnf : ¬ (((epTSA ptr = tFaultA (L.curW s') ∨ epTSA ptr = tFw0A (L.curW s')) ∨
      epTSA ptr = tFw1A (L.curW s')) ∨ epTSA ptr = tFw2A (L.curW s')) := by
    rw [kc]
    rintro (((e | e) | e) | e)
    · exact hfv 3376#u64 (by simp) (congrArg UScalar.val e)
    · exact hfv 3384#u64 (by simp) (congrArg UScalar.val e)
    · exact hfv 3392#u64 (by simp) (congrArg UScalar.val e)
    · exact hfv 3400#u64 (by simp) (congrArg UScalar.val e)
  refine WP.spec_mono (handle_timeout_blkN (Kp := ∅) (Nd := True) s' a' (L.curW s') f
    ⟨hB'.1, hB'.2.1, hB'.2.2.1, hB'.2.2.2.2, hB'.2.2.2.1⟩ (hcb hni hnq) (fun h => h)
    (hdrΩ_of hB'.2.2.1 hB'.2.2.2.2.sub) hcv ?_) ?_
  · intro p' b' x' y' g' gr' e
    cases e
    refine ⟨hHe, fun s1 w1 => ?_⟩
    have m1 : L.mem s1 (epTSA ptr) = L.mem s (epTSA ptr) := (w1.mem_eq hal1 hnf).trans (hw.mem_eq hal1 hnc)
    show L.mem s1 (epTSA ptr) &&& 3#u64 = 0#u64 ∨ L.mem s1 (epTSA ptr) &&& 3#u64 = 1#u64
    rw [m1]; exact hst2
  · rintro ⟨s2, a2⟩ hh
    simp only [WP.uncurry'_pair] at hh ⊢
    exact ⟨hh.1, P1.FootN.trans hG hh.2⟩

set_option maxHeartbeats 4000000 in
/-- (gen 42b78, ruling 23:24Z item 1) **The MCS preemption point from any hole is an `IpcFootN ∅ True` step at
`OmegaB` and the IPC-buffer words, on any endpoint state** (module docstring): `JHole.mcsTmoG` at
`G := IpcFootN … (OmegaB H Z σ0) … (BufU Z σ0)`, the fault by `handle_timeout_ipcN` at `OmegaB` (`BXI.reΩ` there
and back, as XTopJointKEntryFF's `JAtZ.bxiU`); no `TmoBlk`. -/
theorem JHole.mcsIpcN {s0 : S} {a0 : A} {σ0 : Fl4Spec.State Unit} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (Hh : JHole (L := L) arI AR Z H Cs Ac Lst D s0 a0 σ0 s a σ) (hAT : P0.ArchTotal arI)
    (hcs : ∀ xt, σ.kheap σ.curThread = some (.tcb xt) →
      xt.tcbSchedContext = some σ.curSc ∨ xt.tcbSchedContext = none)
    (hsw : σ.schedulerAction ≠ .switchThread σ.curThread)
    (htm : Fl4Spec.schedulable σ.curThread σ = true → NoTmoSend σ ∨
      (σ.curThread ≠ σ.idleThread ∧ (∀ d p, σ.curThread ∉ σ.readyQueues d p))) :
    syscall.mcs_preemption_point st arI s a ⦃ s' _ => P1.IpcFootN st ∅ True (P1.Heap.tcbs H) Cs (OmegaB H Z σ0)
      (P1.Heap.frame H) (P1.Heap.scs H) (P1.Heap.scBits H) (P1.EH H) (BufU Z σ0) s s' ⦄ := by
  have J := Hh.j0
  refine Hh.mcsTmoG hAT hcs hsw (G := fun s' => P1.IpcFootN st ∅ True (P1.Heap.tcbs H) Cs (OmegaB H Z σ0)
    (P1.Heap.frame H) (P1.Heap.scs H) (P1.Heap.scBits H) (P1.EH H) (BufU Z σ0) s s')
    (fun _ _ h1 h2 => P1.IpcFootN.trans h1 (P1.FootN.ipc h2)) (P1.IpcFootN.refl s) htm ?_
  rintro ⟨hni, hnq⟩ s' a' f hB' hw hG fldY xt p bd r ptr cv hkt hth hpb hpE hcv ⟨bdg, sd, rv, g, gr, rfl⟩ kc hcb
  have hHe : H ptr = some .ep := J.zH.2.1 ptr hpE
  have k1 : L.ksb s' = L.ksb s0 := hw.1.trans Hh.ws.1
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  have hTZ : ∀ y ∈ P1.Heap.tcbs H, y ∈ Z.T := fun y hy => J.thT y ((hJ.tcb y).2 hy)
  -- the base's IPC-buffer facts at `s'`: the base's `KFoot` and `ChgW` keep every buffer-lookup word
  have hS0 := J.xtop.fin.1.1.1
  have hfr : P1.IbFr (L := L) (P1.Heap.tcbs H) s0 s' := by
    refine ⟨k1, fun y hy => ?_⟩
    obtain ⟨⟨Q0, R0, q0⟩, -⟩ := id Hh.blk
    have hya := q0.tcbs y hy
    have kw : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → ¬ SOff K →
        L.mem s' (core.num.U64.wrapping_add y K) = L.mem s0 (core.num.U64.wrapping_add y K) := fun K hK hK8 hKs =>
      (fldY y hy K hK hK8).trans (Hh.ws.mem_eq (P1.field_aligned hya hK hK8)
        fun hb => KFoot.ne_tcbw hS0 hb (hTZ y hy) hK hKs rfl)
    refine ⟨kw 3512#u64 (by simp) (by simp) (by simp [SOff]), ?_, ?_⟩
    · rw [P1.sbWordA_eq]; exact kw 64#u64 (by simp) (by simp) (by simp [SOff])
    · rw [P1.sbWordA8_eq]; exact kw 72#u64 (by simp) (by simp) (by simp [SOff])
  have hBA : P1.BufAt st (P1.Heap.tcbs H) Cs H (P1.Heap.frame H) (P1.Heap.scs H) (P1.Heap.scBits H) (BufU Z σ0) s' :=
    J.bufAtJ.of_fr hfr
  -- the key-space block is no buffer word (`KsApart.buf`, as `JAtZ.bxiU`)
  have hksU : ∀ {s1 : S}, L.ksb s1 = L.ksb s0 → ∀ o : U64, o.val < 13568 →
      core.num.U64.wrapping_add (L.ksb s1) o ∉ BufU Z σ0 := fun {s1} e o h1 hu => by
    obtain ⟨wp, hwp, e'⟩ := J.bufU_B hu
    have h0 := J.ks.buf wp hwp
    have hv : (core.num.U64.wrapping_add (L.ksb s1) o).val = (L.ksb s0).val + o.val := by
      have := J.kern.ksbFit
      rw [e]; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
    rw [e', hv] at h0; omega
  -- `BXI` and `UserOK` at `OmegaB`
  have hB1 := P1.BXI.reΩ hB' (Ω' := OmegaB H Z σ0) (V := ∅) (fun _ ha => Or.inl ha.1) (fun _ ha => ha.elim)
    (fun b hb => ⟨P1.Heap.frame_omega hb, fun hu => (J.bufU_rbuf hu).2.2 hb⟩)
    (fun o h1 h2 => ⟨hB'.2.2.2.1.ksΩ o h1 h2, hksU k1 o h1⟩)
  have hU1 : P1.UserOK st (P1.Heap.tcbs H) Cs (OmegaB H Z σ0) H (BufU Z σ0) s' := fun b hb =>
    ⟨(J.bufU_rbuf hb).1.ksb k1, fun h => h.2 hb, (J.bufU_rbuf hb).2.1⟩
  refine WP.spec_mono (handle_timeout_ipcN hAT s' a' (L.curW s') f ⟨hB1.1, hB1.2.1, hB1.2.2.1, hB1.2.2.2.2, hB1.2.2.2.1⟩
    hU1 hBA (hcb hni hnq) hcv fun p' b' x' y' g' gr' e => by cases e; exact hHe) ?_
  rintro ⟨s2, a2⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨h2, F2⟩ := hh
  have k2 : L.ksb s2 = L.ksb s' := F2.1
  -- `BXI` back at the hole's word set
  refine ⟨P1.BXI.reΩ ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.2, h2.2.2.2.1⟩ (V := BufU Z σ0)
    (fun b hb => by by_cases hu : b ∈ BufU Z σ0; exacts [Or.inr hu, Or.inl ⟨hb, hu⟩])
    (fun b hb => ⟨(J.bufU_rbuf hb).1.ksb (k2.trans k1), (J.bufU_rbuf hb).2.1⟩)
    (fun b hb => P1.Heap.frame_omega hb) (fun o h1 h3 => by rw [k2]; exact hB'.2.2.2.1.ksΩ o h1 h3),
    P1.IpcFootN.trans hG F2⟩

/-- (ruling 18:47Z item 1) **The MCS preemption point from a hole under `PPCov ∨ PPCovT` is a `FootN ∅ True`
step** (module docstring). (gen 42b75) `JHole.mcsFootNG`'s corollary, statement unchanged. -/
theorem JHole.mcsFootN {s0 : S} {a0 : A} {σ0 : Fl4Spec.State Unit} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (Hh : JHole (L := L) arI AR Z H Cs Ac Lst D s0 a0 σ0 s a σ) (hAT : P0.ArchTotal arI)
    (hcov : PPCov σ ∨ PPCovT σ) :
    syscall.mcs_preemption_point st arI s a ⦃ s' _ => P1.FootN st ∅ True (P1.Heap.tcbs H) Cs (P1.Heap.frame H)
      (P1.Heap.scs H) (P1.Heap.scBits H) (P1.EH H) s s' ⦄ := by
  have hC : CurInv σ := by rcases hcov with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  have hcs : ∀ xt, σ.kheap σ.curThread = some (.tcb xt) →
      xt.tcbSchedContext = some σ.curSc ∨ xt.tcbSchedContext = none := fun xt hk => by
    obtain ⟨x, hkx, hxs, -⟩ := hC.tcb
    rw [hk] at hkx; cases hkx; exact Or.inl hxs
  rcases hcov with ⟨-, -, hsw, hnt⟩ | ⟨-, hni, hres, hnq, -, xt', p', bd', r', hkt', -, hth', hcb'⟩
  · exact Hh.mcsFootNG hAT hcs hsw fun _ => Or.inl hnt
  · refine Hh.mcsFootNG hAT hcs (by rw [hres]; exact fun h => by cases h) fun _ => Or.inr ⟨hni, hnq, ?_⟩
    intro xt p bd r hk hth xe hke
    rw [hkt'] at hk; cases hk
    rw [hth'] at hth; cases hth
    exact hcb' xe hke

set_option maxHeartbeats 4000000 in
/-- (gen 42b75, ruling 19:49Z item 2) **The MCS part of the preemption path from any hole, with its footprint**
(gen 42b79: the current thread not `runningVM` where a timeout fault is raisable, `hnv`, in place of `¬ PPRest`) (module docstring): the hole cases of P3/XTopJointMRHole's `hPre_ofZQIMN` (`PPCov ∨ PPCovT`,
`PPCovI`, schedulable with sufficient budget, schedulable with insufficient budget and a blocking timeout fault, not
schedulable under `CurInv`, no `CurInv`), each through its `ppG` form (XTopJointMRPath2/3/4's `…MG`) over any last
step, beside the `FootN ∅ True` footprint (`JHole.mcsFootNG`; FL4's state kept for sufficient budget). (gen 42b78,
ruling 23:24Z item 1) Also from the receiving-endpoint holes (`PPRecv`: XTopJointMRPath4's `mcsPPJRMG` beside
`JHole.mcsIpcN`, with the platform's `ticks_to_us` / `maxTicksToUs` asked there only, `hTU`); the footprint is
`IpcFootN ∅ True` at `OmegaB` and the IPC-buffer words (`FootN.ipc` on the other cases). -/
theorem JHole.mcsPPVF {s0 : S} {a0 : A} {σ0 : Fl4Spec.State Unit} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (Hh : JHole (L := L) arI AR Z H Cs Ac Lst D s0 a0 σ0 s a σ) (hT : TShift σ0 σ) (hAT : P0.ArchTotal arI)
    (hnd : Fl4Spec.numDomains = 1)
    (hmrt : sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hM : MachPlat arI MR) (hK : MRKeep arI MR) (hR : MR a σ.machineState) (hV : ValidIrqMasks σ)
    (hni : σ.curThread ≠ σ.idleThread) (hns : Vs.NoSwitch σ) (hfr : CurScFree σ) (hct : CtOK σ) (hcg : Chg σ)
    (hnq : CtNQ σ) (hnv : ¬ Sched.NoTmoSend σ → ¬ RunningVM σ)
    (hTU : PPRecv σ → Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ (a : A) v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄) :
    syscall.mcs_preemption_point st arI s a ⦃ r => (∃ σ',
      (∀ tl : Fl4Spec.SMonad Unit Unit, (∀ y, y ∈ (tl σ').1 → y ∈ (ppG tl σ).1) ∧ ((tl σ').2 → (ppG tl σ).2)) ∧
      JAtN (L := L) arI AR Z H Cs s0 σ0 r.1 r.2 σ' ∧ MR r.2 σ'.machineState ∧ ValidIrqMasks σ' ∧
      (NativeScope σ → NativeScope σ')) ∧
      P1.IpcFootN st ∅ True (P1.Heap.tcbs H) Cs (OmegaB H Z σ0) (P1.Heap.frame H) (P1.Heap.scs H)
        (P1.Heap.scBits H) (P1.EH H) (BufU Z σ0) s r.1 ⦄ := by
  have hcs : ∀ xt, σ.kheap σ.curThread = some (.tcb xt) →
      xt.tcbSchedContext = some σ.curSc ∨ xt.tcbSchedContext = none := fun xt hk => (hct xt hk).1
  have hsw : σ.schedulerAction ≠ .switchThread σ.curThread := hns σ.curThread
  -- the cases whose timeout fault is not asked: FL4's footprint by `mcsFootNG` with `htm` vacuous
  have hnsF : Fl4Spec.schedulable σ.curThread σ = false →
      syscall.mcs_preemption_point st arI s a ⦃ s' _ => P1.FootN st ∅ True (P1.Heap.tcbs H) Cs (P1.Heap.frame H)
        (P1.Heap.scs H) (P1.Heap.scBits H) (P1.EH H) s s' ⦄ := fun hf =>
    Hh.mcsFootNG hAT hcs hsw fun ht => absurd (hf.symm.trans ht) (by simp)
  by_cases hc : PPCov σ ∨ PPCovT σ
  · refine WP.spec_mono (WP.spec_and (Hh.mcsPPJZMG hT hAT hnd hmrt hmb hc hM hK hR hV) (Hh.mcsFootN hAT hc)) ?_
    rintro ⟨s2, a2⟩ ⟨h1, h2⟩
    try simp only [WP.uncurry'_pair] at h2
    exact ⟨h1, P1.FootN.ipc h2⟩
  by_cases hi : PPCovI σ
  · refine WP.spec_mono (WP.spec_and (Hh.mcsPPJIMG hi hAT hM hK hR hV) (hnsF hi.1)) ?_
    rintro ⟨s2, a2⟩ ⟨h1, h2⟩
    try simp only [WP.uncurry'_pair] at h2
    exact ⟨h1, P1.FootN.ipc h2⟩
  by_cases hC : CurInv σ
  · cases hsc : Fl4Spec.schedulable σ.curThread σ with
    | true =>
      by_cases hsuf : ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) →
          Fl4Spec.refillSufficient σ.consumedTime (Fl4Spec.refillHd y) = true
      · refine WP.spec_mono (Hh.mcsPPJSMG hT hAT hnd hmb hC hni hsc hsuf hM hK hR hV) ?_
        rintro ⟨s2, a2⟩ ⟨σ', h1, hJ, hR', hV', hN, he⟩
        simp only at he
        subst he
        exact ⟨⟨σ', h1, hJ, hR', hV', hN⟩, P1.IpcFootN.refl _⟩
      · -- insufficient budget: a timeout fault to an endpoint (`runningVM` excluded: `hnv`)
        have hnt0 : ¬ NoTmoSend σ := fun h => hc (Or.inl ⟨hC, hni, hsw, h⟩)
        have hnt := hnt0
        unfold NoTmoSend at hnt
        simp only [not_or, not_forall] at hnt
        obtain ⟨⟨xt, hkt, hep⟩, ⟨x0, n0, hk0, hp0⟩⟩ := hnt
        have hper : ∀ x n, σ.kheap σ.curSc = some (.schedContext x n) → x.scPeriod ≠ 0 := by
          intro x n hk; rw [hk0] at hk; cases hk; exact hp0
        obtain ⟨p, bd, r, hth⟩ : ∃ p bd r, xt.tcbTimeoutHandler = .endpointCap p bd r := by
          revert hep; cases xt.tcbTimeoutHandler <;> simp [Fl4Spec.isEpCap]
        have hrr : xt.tcbState = .running ∨ xt.tcbState = .restart := by
          obtain ⟨x1, -, -, -, hk1, -, hr1, -, -, -⟩ := schedulable_inv hsc
          rw [hkt] at hk1; cases hk1
          by_cases hvm : xt.tcbState = .runningVM
          · exact absurd ⟨xt, hkt, hvm⟩ (hnv hnt0)
          · revert hr1 hvm; cases xt.tcbState <;> simp [Fl4Spec.runnable]
        have hres : σ.schedulerAction = .resumeCurThread ∨ σ.schedulerAction = .chooseNewThread := by
          rcases e : σ.schedulerAction with _ | u | _
          · exact Or.inl rfl
          · exact absurd e (hns u)
          · exact Or.inr rfl
        have hvm : xt.tcbState ≠ .runningVM := by rcases hrr with e | e <;> rw [e] <;> exact fun h => by cases h
        by_cases htb : TmoBlk σ
        swap
        · -- a receiving endpoint (`PPRecv`)
          obtain ⟨hmax, htu⟩ := hTU ⟨hC, hsc, hsuf, hnt0, xt, hkt, hvm, htb⟩
          have hkl : ∃ l, σ.kheap p = some (.endpoint (.recvEP l)) := by
            unfold TmoBlk at htb
            simp only [not_forall] at htb
            obtain ⟨xt', p', bd', r', hk', hth', xe, hke, hcbe⟩ := htb
            rw [hkt] at hk'; cases hk'
            rw [hth] at hth'; cases hth'
            cases xe with
            | recvEP l => exact ⟨l, hke⟩
            | _ => exact absurd (by simp [Endp.CanBlock]) hcbe
          refine WP.spec_mono (WP.spec_and (Hh.mcsPPJRMG hAT hmax htu hmrt hmb hC hni hres hnq hsc hsuf hkt hrr hth
            hper hkl hM hK hR hV) (Hh.mcsIpcN hAT hcs hsw fun _ => Or.inr ⟨hni, hnq⟩)) ?_
          rintro ⟨s2, a2⟩ ⟨h1, h2⟩
          try simp only [WP.uncurry'_pair] at h2
          exact ⟨h1, h2⟩
        have hcb : ∀ xe, σ.kheap p = some (.endpoint xe) → Endp.CanBlock false xe := htb xt p bd r hkt hth
        refine WP.spec_mono (WP.spec_and (Hh.mcsPPJAMG hAT hmrt hmb hC hni hres hnq hsc hsuf hkt hrr hth hper hcb
          hM hK hR hV) (Hh.mcsFootNG hAT hcs hsw fun _ => Or.inr ⟨hni, hnq, htb⟩)) ?_
        rintro ⟨s2, a2⟩ ⟨h1, h2⟩
        try simp only [WP.uncurry'_pair] at h2
        exact ⟨h1, P1.FootN.ipc h2⟩
    | false =>
      refine WP.spec_mono (WP.spec_and (Hh.mcsPPJCMG hAT hmrt hmb hC hni hns hsc hM hK hR hV) (hnsF hsc)) ?_
      rintro ⟨s2, a2⟩ ⟨h1, h2⟩
      try simp only [WP.uncurry'_pair] at h2
      exact ⟨h1, P1.FootN.ipc h2⟩
  · have hsch : Fl4Spec.schedulable σ.curThread σ = false := by
      cases e : Fl4Spec.schedulable σ.curThread σ with
      | false => rfl
      | true => exact absurd (curInv_of_sched hct e) hC
    refine WP.spec_mono (WP.spec_and (Hh.mcsPPJUMG hAT hmrt hmb hC hct hfr hcg hsch hi hM hK hR hV) (hnsF hsch)) ?_
    rintro ⟨s2, a2⟩ ⟨h1, h2⟩
    try simp only [WP.uncurry'_pair] at h2
    exact ⟨h1, P1.FootN.ipc h2⟩

set_option maxHeartbeats 4000000 in
/-- (gen 42b75, ruling 19:49Z items 1–2) **The preemption path at `VmEptState` against `preemptionPathVF`, `VmOrc`
kept, from every hole** (module docstring; gen 42b79: `hnv` in place of `¬ PPRest`, P3/VmPerfRvm's `perfCtNVmVF`): the hole by XTopJointMRPP's `JAtZB.ppJHM` (its spec facts
from `VmEptPre`'s `PPR0` / `NoSwitch`, as XTopJointMRHole's `jAtPreMV_holeQ`), the MCS part by `JHole.mcsPPVF`,
`VmEptState.ofNat` along the native footprint, `VmOrc` by `FootN.vmOrc`, the IRQ take and P3/VmOracle's
`VmEptState.handleIrqVFk` with its signal's `MR` fact from `MachPlat` / `MRKeep` (`msig_sendSignalVF`). -/
theorem VmEptPre.preemptPathVFk (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hAK : ARKeep arI AR) (hnd : Fl4Spec.numDomains = 1) (hM : MachPlat arI MR) (hMK : MRKeep arI MR)
    (hPA : PPPlatA arI AR) (hIA : IrqPlatA arI AR)
    (hmrt : ∀ a : A, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    {V X : Set U64} {XL : U64 → Nat} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (h : VmEptPre (L := L) arI V X XL AR MR s a σ) (hnv : ¬ Sched.NoTmoSend σ → ¬ RunningVM σ)
    (hTU : PPRecv σ → Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ (a : A) v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {on rc : Fl4Spec.ObjRef → Bool} (hO : VmOrc st on rc s σ) (e : error.Exc) :
    syscall.after_invocation st arI s a (.Err e) ⦃ r => r.1 = false ∧
      ∃ z ∈ (Fl4Spec.preemptionPathVF (Z := Unit) on rc σ).1,
        (∃ (Z' : XSets) (H' : P1.Heap) (Cs' Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
          VmEptState (L := L) arI V X XL AR Z' H' Cs' Ac' Lst' D' r.2.1 r.2.2 z.2) ∧
        VmOrc st on rc r.2.1 z.2 ∧ MR r.2.2 z.2.machineState ⦄ := by
  obtain ⟨Z, H, Cs, Ac, Lst, D, s0, a0, σ0, ⟨J, -, hns0, hp00, hR0, hV0, hI0⟩, hpp, hσ⟩ := h
  have hw := J.1.1.ppJHM hAK hAT hnd hM hPA hR0 hV0
  rw [hpp, WP.spec_ok] at hw
  obtain ⟨s1, Ac1, Lst1, Hh, -, F01, hR, -⟩ := hw rfl σ hσ
  have hE := Sched.updateTimeStamp_eq' hnd (doMachineOp_single (getCurrentTime_eq σ0.machineState))
  have eσ : σ = _ := pp_err_eq hE (doMachineOp_single (getActiveIRQ_eq true _)) _ hσ rfl
  have hTs : TShift σ0 σ := by rw [eσ]; exact ⟨vmt_le_gct hV0, rfl⟩
  have hVI : ValidIrqMasks σ := by rw [eσ]; exact fun i hi => hI0 i hi
  -- the hole's spec facts (`jAtPreMV_holeQ`)
  have hfr0 : CurScFree σ0 := curScFree_of J.1.1.inv J.1.1.own hp00
  have hni : σ.curThread ≠ σ.idleThread := by rw [eσ]; exact hp00.1.1
  have hns : Vs.NoSwitch σ := by rw [eσ]; exact hns0
  have hfr : CurScFree σ := by rw [eσ]; exact fun u xt hu hs => hfr0 u xt hu hs
  have hct : CtOK σ := by rw [eσ]; exact hp00.1.2.2.1
  have hcg : Chg σ := by rw [eσ]; exact hp00.1.2.2.2.1
  have hnq : CtNQ σ := by rw [eσ]; exact hp00.1.2.2.2.2
  obtain ⟨⟨Qh, Rh, h0⟩, -⟩ := Hh.blk
  unfold syscall.after_invocation
  refine WP.spec_bind (Hh.mcsPPVF hTs hAT hnd (hmrt a) (hPA.minBudget a) hM hMK hR hVI hni hns hfr hct hcg hnq
    hnv hTU) ?_
  rintro ⟨s2, a2⟩ ⟨⟨σ', hpp', ⟨V1, Ac2, Lst2, D2, B2, F12⟩, hR2, hVI2, -⟩, F⟩
  have J2 := J.ofNat B2 (J.1.1.natTrans F01 F12)
  have hO2 : VmOrc st on rc s2 σ' := IpcFootN.vmOrc h0 hO F
    (fun t y' hk' hr' => by
      obtain ⟨y, hy, hry⟩ := ZvK.rvm F12.fk.1 t y' hk' hr'
      exact ⟨y, by rw [Hh.sfacts.2.2.2.2.1]; exact hy, hry⟩)
    (fun t y' hk' => by
      obtain ⟨u, hu, rfl⟩ := B2.obj.tcb t y' hk'
      exact ⟨u, J.1.1.zH.1 u hu, rfl⟩)
  have hm : ∀ y, y ∈ (Fl4Spec.maybeHandleInterruptVF (Z := Unit) on rc true σ').1 →
      y ∈ (Fl4Spec.preemptionPathVF (Z := Unit) on rc σ).1 := by
    rw [preemptionPathVF_ppG]; exact (hpp' _).1
  -- the IRQ take and the handler (P3/XTopJointMRPath's `JAtZB.irqTailB` at `VmEptState`)
  have hAR2 : AR a2 σ'.archState.x64CurrentCr3 := B2.xtop.fin.1.1.2.2.2.2.2.2
  refine WP.spec_bind (WP.spec_and (WP.spec_and (hM.takeAt hR2) (hIA.takeAR a2 _ hAR2)) (hM.noIpi a2 _ hR2)) ?_
  rintro ⟨w, a3⟩ ⟨⟨⟨irq, ms, hIq, hnone, hsome, hum, hR3⟩, hAR3⟩, h126, h127⟩
  obtain ⟨Lst3, B3, F3⟩ := B2.msArJ ms a3 hum (fun _ => hAR3)
  have J3 := J2.ofNat (V' := V1) B3 F3
  unfold syscall.check_interrupt
  by_cases hw : w = syscall.NO_IRQ
  · have hirq : irq = none := hnone.1 hw
    subst hirq
    have e : (w != syscall.NO_IRQ) = false := by simp [hw]
    show (do
      let (s4, a4) ← (if (w != syscall.NO_IRQ) = true then interrupt.handle_interrupt st arI s2 a3 w else ok (s2, a3))
      ok (false, s4, a4)) ⦃ _ ⦄
    rw [e]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    exact (WP.spec_ok _).2 ⟨rfl, ((), { σ' with machineState := ms }), hm _ (mem_maybeHandleVF_none hIq),
      ⟨_, _, _, _, _, _, J3⟩, hO2, hR3⟩
  · obtain ⟨i, rfl⟩ : ∃ i, irq = some i := by
      cases irq with
      | none => exact absurd (hnone.2 rfl) hw
      | some i => exact ⟨i, rfl⟩
    obtain ⟨hwi, -⟩ := hsome i rfl
    have e : (w != syscall.NO_IRQ) = true := by simpa using hw
    show (do
      let (s4, a4) ← (if (w != syscall.NO_IRQ) = true then interrupt.handle_interrupt st arI s2 a3 w else ok (s2, a3))
      ok (false, s4, a4)) ⦃ _ ⦄
    rw [e]
    simp only [↓reduceIte]
    have hw256 : w.val < 256 := by rw [hwi]; exact i.isLt
    have hwb : w.bv.setWidth 8 = i := setWidth8_eq hwi
    refine WP.spec_bind (J3.handleIrqVFk hARI hAT hVA hAK hPA.minBudget (on := on) (rc := rc) hO2 hR3 w i hwi h126
      h127 (fun a1 c h => hIA.ackAR a1 w c h) (fun a0 a1 σ0 h0 he => ?_) (fun a1 ms h => hM.ack a1 w ms h)
      (msig_sendSignalVF hAT hM hMK on rc)) ?_
    · have hmk := hM.mask a0 w true σ0.machineState h0 hw256
      rw [he, WP.spec_ok, hwb] at hmk
      exact hmk
    rintro ⟨s4, a4⟩ (⟨hin, -⟩ | ⟨z, hz, ⟨⟨V', Ac', Lst', D', J4⟩, O4⟩, hR4⟩)
    · exact absurd hin (gai_active hVI2 hIq i rfl)
    · exact (WP.spec_ok _).2 ⟨rfl, z, hm _ (mem_maybeHandleVF_some hIq hz), ⟨_, _, _, _, _, _, J4⟩, O4, hR4⟩

/-- (ruling 18:47Z item 2) **The preemption path at `VmEptState` against `preemptionPathVF`** (module docstring).
(gen 42b75) `VmEptPre.preemptPathVFk`'s corollary (`PPCov ∨ PPCovT` give `hnv`; `hMsig` no longer
read), statement unchanged. -/
theorem VmEptPre.preemptPathVF (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hAK : ARKeep arI AR) (hnd : Fl4Spec.numDomains = 1) (hM : MachPlat arI MR) (hMK : MRKeep arI MR)
    (hPA : PPPlatA arI AR) (hIA : IrqPlatA arI AR)
    (hmrt : ∀ a : A, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    {V X : Set U64} {XL : U64 → Nat} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (h : VmEptPre (L := L) arI V X XL AR MR s a σ) (hcov : PPCov σ ∨ PPCovT σ)
    {on rc : Fl4Spec.ObjRef → Bool} (hO : VmOrc st on rc s σ)
    (hMsig : ∀ (s1 : S) (a1 : A) (σ1 : Fl4Spec.State Unit) (n b : U64), MR a1 σ1.machineState →
      notification.send_signal st arI s1 a1 n b ⦃ r => ∀ σ', ((), σ') ∈ (Fl4Spec.sendSignalVF (Z := Unit) on rc n.bv b.bv σ1).1 →
        MR r.2 σ'.machineState ⦄)
    (e : error.Exc) :
    syscall.after_invocation st arI s a (.Err e) ⦃ r => r.1 = false ∧
      ∃ z ∈ (Fl4Spec.preemptionPathVF (Z := Unit) on rc σ).1,
        (∃ (Z' : XSets) (H' : P1.Heap) (Cs' Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
          VmEptState (L := L) arI V X XL AR Z' H' Cs' Ac' Lst' D' r.2.1 r.2.2 z.2) ∧ MR r.2.2 z.2.machineState ⦄ := by
  have hnv : ¬ Sched.NoTmoSend σ → ¬ RunningVM σ := by
    rintro hnt ⟨xt, hk, hx⟩
    rcases hcov with ⟨-, -, -, h⟩ | ⟨-, -, -, -, -, xt', p', bd', r', hkt', hrr, hth', hcb'⟩
    · exact hnt h
    · rw [hkt'] at hk; cases hk
      rcases hrr with e | e <;> rw [e] at hx <;> cases hx
  have hnr : ¬ PPRecv σ := by
    rintro ⟨-, -, -, hnt, xt, hk, -, hx⟩
    rcases hcov with ⟨-, -, -, h⟩ | ⟨-, -, -, -, -, xt', p', bd', r', hkt', hrr, hth', hcb'⟩
    · exact hnt h
    · refine hx fun xt p bd r hk hth xe hke => ?_
      rw [hkt'] at hk; cases hk
      rw [hth'] at hth; cases hth
      exact hcb' xe hke
  exact WP.spec_mono (h.preemptPathVFk hARI hAT hVA hAK hnd hM hMK hPA hIA hmrt hnv (fun h => (hnr h).elim) hO e)
    fun _ ⟨h1, z, hz, hJ, _, hm⟩ => ⟨h1, z, hz, hJ, hm⟩

end

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {V X : Set U64} {XL : U64 → Nat}

set_option maxHeartbeats 4000000 in
/-- (ruling 18:47Z item 3) **FL4's TCB timers at `VmEptState` against `fl4AwakenVF`** (module docstring): the
outcome is `fl4AwakenVF on rc`'s, `VmEptState` (fresh VSpace sets) and `VmOrc` after. -/
theorem VmEptState.fireVF (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄) {on rc : Fl4Spec.ObjRef → Bool}
    {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hO : VmOrc st on rc s σ) :
    timer.fire st arI s a ⦃ r => ∃ σ1 : Fl4Spec.State Unit, ((), σ1) ∈ (Fl4Spec.fl4AwakenVF (Z := Unit) on rc σ).1 ∧
      σ1.domainTime = σ.domainTime ∧ VmFireP (st := st) (arI := arI) (AR := AR) V X XL Z H Cs on rc r.1 r.2 σ1 ⦄ := by
  unfold timer.fire
  refine WP.spec_bind (L.cur_cpu_spec s) fun c _ => ?_
  refine WP.spec_bind (P1.obj.node_get.spec s c _) fun now _ => ?_
  exact WP.spec_mono (VmEptState.fire_loopVF (V := V) (X := X) (XL := XL) (Z := Z) (H := H) (Cs := Cs) (AR := AR)
      hAT hVA hK hmb s a now 0#u64 ⟨σ, Relation.ReflTransGen.refl, rfl, Z.vs, Ac, Lst, D, J, hO⟩)
    fun _ ⟨σ1, h1, h2, hP⟩ => ⟨σ1, h1, h2, hP⟩

end

end

end Fl4Proofs.P3
