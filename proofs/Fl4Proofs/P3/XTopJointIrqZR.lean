/-
P3 (DESIGN.md §9), kernel entry (KENTRY-PLAN.md sch10 (2)): **`handle_interrupt`
from a `JAt` state ends in `JAt`** (l4v `handle_interrupt_invs`), and the
covered preemption path with `JAt` after in every branch.

XTopJointIrq's `JHole.handleIrqJ` ends in a bare `XTopAt`; XTopJointPreemptZ's
`jIrqHypZ_of` applies it to a `JAt` state. From a `JAtZ` state every branch of
FL4's `handle_interrupt` keeps `JAtZ` (copies; XTopJointIrq / XTopJointPreempt*
untouched):

* a line above FL4's maximum: mask and acknowledgement, arch operations and the
  spec's machine-state mask (`JAtZ.msArJ`);
* the signal line: `signalJHyp_of` already ends in `JAtZ`, then the mask;
* the timer line: `REPROGRAM := 1` (`JAtZ.reprogramJ`, ScFireJ) and
  `ARMED := 0`, a scheduler step with the spec unchanged (`armed_schedStep`:
  `SchedRel.set_armed`, the node word is in `SFootI`, P1's `nodew_bxc` for
  `BlkOK`; `JAtZ.armedJ` by `JAtZ.schedJ`);
* reserved/IPI lines: nothing; an inactive line: the spec fails.

(mmuAD gen 42b71, ruling (c2) item 1) **`JAtZB.handleIrqJB`**: the handler from a `JAtZB` state (no `JExt`) in the
native scope, every branch a native step from the start (post `JAtN`, XTopJointNoFault): the signal by ScSignalJN's
`JAtZB.signal_atN`, the masks / acknowledgements by XTopJointPreemptZ's `JAtZB.msArJ`, the timer's two node words by
ScFireJ's `JAtZB.reprogramJ` / `reprogramN` and **`JAtZB.armedJ`** / **`armedN`**; a machine-state predicate `MR` is
carried by the facts given for the mask, the acknowledgement and the signal. `JAtZB.handleIrqJBT` is it at
`MR := True`. The six `JAtZ` handlers (`handleIrqJJN` here, `handleIrqJIN`, `handleIrqJIAN`, `handleIrqJIM`,
`handleIrqJIMSt`, `handleIrqJIANM`) were ~200-line copies of one proof; they are now its corollaries (`JAtN.toJAt` /
`JAtN.toJStab`), statements unchanged. No premise added.

`JIrqHypJ` / `jIrqHypJ_of` (no premise beyond `jIrqHypZ_of`'s);
`JHole.afterInvJZJ` / `afterInv_of_mcsJ`: XTopJointPreemptZ/I's
`afterInvJZ` / `afterInv_of_mcs` with `PPQJ` after (spec failure or `JAt`, no
`XTopAt` disjunct); `RestE`: the holes `JPreemptRestHypE` [W] (kp14) covers;
`PPQC`: `PPQJ`, or `PPQ` at a `RestE` hole; `hPre_ofZEC`,
`dispatch_invokeJEPZEC`: XTopJointPreemptE's `hPre_ofZE` / `dispatch_invokeJEPZE`
ending in `PPQC` (every covered branch through `afterInvJZJ` / `afterInv_of_mcsJ`).
-/
import Fl4Proofs.P3.XTopJointKEntry4
import Fl4Proofs.P3.XTopJointPreemptE
import Fl4Proofs.P3.SchedArmed
import Fl4Proofs.P1.QueueEntry
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64}

set_option maxHeartbeats 4000000 in
/-- **The node's `ARMED` word written, the spec unchanged, is a scheduler
step** (module docstring). -/
theorem armed_schedStep {th : TypedHeap} {s : S} {σ : Fl4Spec.State Unit} {c : U64} (hc : L.cpu s = c)
    (v : U64) : SchedStep (L := L) th s σ (L.wr s (L.nodeAt s c layout.node.ARMED) v) σ := by
  subst hc
  refine ⟨by constructor <;> rfl, fun N T C c _ hS _ => ?_, SchedQOK.refl σ, ?_⟩
  · obtain ⟨Q, R0, hcc, -⟩ := hS.lists
    have hN := hcc.node
    rw [hcc.cur]
    have hA : P1.Aligned (L.nodeAt s c layout.node.ARMED) :=
      P1.nodeAt_aligned hN (by simp [layout.node.ARMED]) (by simp [layout.node.ARMED])
    have hv := P1.nodeAt_val hN (off := layout.node.ARMED) (by simp [layout.node.ARMED])
    have h80 : layout.node.ARMED.val = 80 := by simp [layout.node.ARMED]
    have hw' : P1.WritesIn st s (L.wr s (L.nodeAt s c layout.node.ARMED) v) (Sched.SFootI st T c s) :=
      (P1.writesIn_wr hA).mono fun b hb => by
        subst hb
        refine Or.inr ⟨?_, ?_, ?_⟩ <;> rw [hv, h80] <;> omega
    exact ⟨(hS.set_armed v).1, hw'.mono fun b hb => hb.elim Or.inl fun h => Or.inr (Or.inl h),
      fun hD => domRel_iff.1 ((domRel_iff.2 hD).of_same (domSame_of_sfootI hS hw') rfl rfl)⟩
  · intro T Cs Ω H Sg Rp Scs Nt Z Ac _ h
    exact (P1.nodew_bxc (o := layout.node.ARMED) (v := v) h.bxi (by simp [layout.node.ARMED, P1.LowFree])
      (by simp [layout.node.ARMED]) (by simp [layout.node.ARMED])).1.1.blk

/-- **The `ARMED` write at `J`** (module docstring). -/
theorem JAtZ.armedJ {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {c : U64} (hc : L.cpu s = c) (v : U64) :
    ∃ (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
      JAtZ (L := L) arI AR Z H Cs Ac' Lst' D' (L.wr s (L.nodeAt s c layout.node.ARMED) v) a σ :=
  J.schedJ (armed_schedStep hc v)

/-- (mmuAD gen 42b71) **The `ARMED` write is a native step** (a word of the current core's node, `SFoot`; the spec's
heap kept): `JAtZB.armedJ`'s footprint. -/
theorem JAtZB.armedN {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {c : U64} (hc : L.cpu s = c) (v : U64) :
    NatFoot (L := L) Z s σ (L.wr s (L.nodeAt s c layout.node.ARMED) v) σ := by
  subst hc
  obtain ⟨Q, R0, hcc, -⟩ := J.xtop.fin.1.1.1.lists
  rw [hcc.cur]
  exact NatFoot.ofT J.xtop (WritesIn.tfoot_of_kfoot (WritesIn.kfoot_of_sfoot
    (sfoot_wr_node hcc.node (o := layout.node.ARMED) (by simp [layout.node.ARMED]) (by simp [layout.node.ARMED]) v)))
    (fun _ h => J.tfoot_nh h) (NatK.of_kheap rfl)

/-- (mmuAD gen 42b71) **The `ARMED` write at `JAtZB`** (`JAtZB.schedJ`; `JAtZ.armedJ`'s `JAtZB` form). -/
theorem JAtZB.armedJ {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {c : U64} (hc : L.cpu s = c) (v : U64) :
    ∃ (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
      JAtZB (L := L) arI AR Z H Cs Ac' Lst' D' (L.wr s (L.nodeAt s c layout.node.ARMED) v) a σ :=
  J.schedJ (armed_schedStep hc v)

/-- (mmuAD gen 42b75) **The timer line's two writes**: `REPROGRAM := 1` and `ARMED := 0` of the executing core's
node, the only words `handle_interrupt`'s timer arm writes. -/
theorem JAtZB.tmArm_w {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) :
    P1.WritesIn st s (L.wr (L.wr s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) 1#u64)
      (L.nodeAt (L.wr s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) 1#u64) (L.cpu s) layout.node.ARMED) 0#u64)
      (fun b => b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM ∨ b = L.nodeAt s (L.cpu s) layout.node.ARMED) := by
  obtain ⟨Q, R0, hc, -⟩ := J.xtop.fin.1.1.1.lists
  have hN := hc.node
  rw [hc.cur]
  have hA1 : P1.Aligned (L.nodeAt s Z.c layout.node.REPROGRAM) :=
    P1.nodeAt_aligned hN (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])
  have hA2 : P1.Aligned (L.nodeAt s Z.c layout.node.ARMED) :=
    P1.nodeAt_aligned hN (by simp [layout.node.ARMED]) (by simp [layout.node.ARMED])
  rw [P1.nodeAt_of_ksb (L.ksb_wr _ _ _)]
  exact (P1.writesIn_wr (s := s) hA1).trans
    (P1.writesIn_wr (s := L.wr s (L.nodeAt s Z.c layout.node.REPROGRAM) 1#u64) hA2)

set_option maxHeartbeats 16000000 in
/-- (mmuAD gen 42b72) **`handle_interrupt` from a `JAtZB` state, over any spec signal `sig` and any post `Q`**: the
proof of gen 42b71's `JAtZB.handleIrqJB` with the signal arm given (`hSigQ`: FL4's `send_signal` at the start against
`sig`, deterministic, `Q` after) and the native arms closed into `Q` (`hNQ`: a native run `JAtN` from the start;
`hQms`: a machine-state change of the same memory and an `AR` arch state; `hQAR`: `Q` reads `AR`). The spec handler is
`hiS sig` (XTopJointIrq). `JAtZB.handleIrqJB` is it at `sig := sendSignal`, `Q := JAtN …` (P3/VmOracle's
`VmEptState.handleIrqVF` at `sendSignalVF`, `Q := VmEptState`). (gen 42b75) `hNQ` also gets the native arm's writes
(none, or the timer line's `REPROGRAM` / `ARMED`, `JAtZB.tmArm_w`) and the spec heap kept (P3/VmOracle's
`VmEptState.handleIrqVFk` keeps `VmOrc` with them). -/
theorem JAtZB.handleIrqJG {MR : A → Fl4Spec.MachineState → Prop}
    {sig : Fl4Spec.ObjRef → Fl4Spec.Badge → Fl4Spec.SMonad Unit Unit} {Q : S → A → Fl4Spec.State Unit → Prop}
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI)
    {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (hR : MR a σ.machineState)
    (hNQ : ∀ {s1 : S} {a1 : A} {σ1 : Fl4Spec.State Unit}, JAtN (L := L) arI AR Z H Cs s σ s1 a1 σ1 →
      P1.WritesIn st s s1 (fun b => b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM ∨
        b = L.nodeAt s (L.cpu s) layout.node.ARMED) → σ1.kheap = σ.kheap → Q s1 a1 σ1)
    (hQms : ∀ {s1 : S} {a1 a2 : A} {σ1 : Fl4Spec.State Unit} (ms : Fl4Spec.MachineState), Q s1 a1 σ1 →
      ms.underlyingMemory = σ1.machineState.underlyingMemory → AR a2 σ1.archState.x64CurrentCr3 →
      Q s1 a2 { σ1 with machineState := ms })
    (hQAR : ∀ {s1 : S} {a1 : A} {σ1 : Fl4Spec.State Unit}, Q s1 a1 σ1 → AR a1 σ1.archState.x64CurrentCr3)
    (hSigQ : ∀ p b : U64, p ∈ Z.N → notification.send_signal st arI s a p b ⦃ r =>
      ∃ σ' : Fl4Spec.State Unit, sig p.bv b.bv σ = ({((), σ')}, False) ∧ Q r.1 r.2 σ' ⦄)
    (w : U64) (i : Fl4Spec.Irq) (hwi : w.val = i.toNat) (h126 : w.val ≠ 126) (h127 : w.val ≠ 127)
    (hackAR : ∀ (a1 : A) (c : Fl4Spec.Cr3), AR a1 c → arI.ack_irq a1 w ⦃ a2 => AR a2 c ⦄)
    (hMmask : ∀ (a0 a1 : A) (σ0 : Fl4Spec.State Unit), MR a0 σ0.machineState → arI.mask_irq a0 w true = ok a1 →
      MR a1 (maskMs σ0 i true).machineState)
    (hMack : ∀ (a1 : A) (ms : Fl4Spec.MachineState), MR a1 ms → arI.ack_irq a1 w ⦃ a2 => MR a2 ms ⦄)
    (hMsig : ∀ (s1 : S) (a1 : A) (σ1 : Fl4Spec.State Unit) (n b : U64), MR a1 σ1.machineState →
      notification.send_signal st arI s1 a1 n b ⦃ r => ∀ σ', ((), σ') ∈ (sig n.bv b.bv σ1).1 →
        MR r.2 σ'.machineState ⦄) :
    interrupt.handle_interrupt st arI s a w ⦃ r =>
      (σ.interruptStates i = .irqInactive ∧ (hiS sig i σ).2) ∨
        ∃ z ∈ (hiS sig i σ).1, Q r.1 r.2 z.2 ∧ MR r.2 z.2.machineState ⦄ := by
  have hX := J.xtop
  have hIR : IrqRel (L.mem s) (L.ksb s) σ := hX.fin.1.1.2.2.2.1
  have hARa : AR a σ.archState.x64CurrentCr3 := hX.fin.1.1.2.2.2.2.2.2
  have hiw : (BitVec.ofNat 8 w.val : Fl4Spec.Irq) = i := by
    apply BitVec.eq_of_toNat_eq; simp [hwi]
  -- the acknowledgement keeps `JAtN` and `MR`
  have hack : ∀ (s1 : S) (a1 : A) (z : Unit × Fl4Spec.State Unit),
      z ∈ (hiS sig i σ).1 → Q s1 a1 z.2 →
      MR a1 z.2.machineState →
      (do let a2 ← arI.ack_irq a1 w; ok (s1, a2)) ⦃ r =>
        (σ.interruptStates i = .irqInactive ∧ (hiS sig i σ).2) ∨
          ∃ z ∈ (hiS sig i σ).1, Q r.1 r.2 z.2 ∧
            MR r.2 z.2.machineState ⦄ := by
    intro s1 a1 z hz hJ1 hm1
    refine WP.spec_bind (WP.spec_and (hackAR a1 _ (hQAR hJ1)) (hMack a1 _ hm1)) ?_
    rintro a2 ⟨hA2, hM2⟩
    exact (WP.spec_ok _).2 (Or.inr ⟨z, hz, hQms z.2.machineState hJ1 rfl hA2, hM2⟩)
  have J0 : Q s a σ := hNQ (JAtN.of J (NatFoot.refl Z s σ)) (P1.WritesIn.refl s _) rfl
  unfold interrupt.handle_interrupt
  rw [irq_max_eq]
  simp only [bind_ok]
  by_cases hbig : w > 127#u64
  · -- above FL4's maximum
    rw [if_pos hbig]
    have hgt : i > Fl4Spec.maxIRQ := by
      have : 127 < w.val := hbig
      show (125 : BitVec 8) < i
      rw [BitVec.lt_def]; simp; omega
    obtain ⟨a1, ha1⟩ := maskIrq_total arI hAT a w true
    rw [ha1]
    simp only [bind_ok]
    have hA1 : AR a1 σ.archState.x64CurrentCr3 := hARI.mask _ _ _ hARa (Or.inr (Or.inl ⟨w, true, ha1⟩))
    exact hack s a1 _ (mem_hiS_big sig hgt σ) (hQms _ J0 rfl hA1) (hMmask a a1 σ hR ha1)
  · rw [if_neg hbig]
    have hw : w.val ≤ 125 := by
      have : ¬ 127 < w.val := hbig
      omega
    have hw128 : w.val < 128 := by omega
    have hle : ¬ i > Fl4Spec.maxIRQ := by
      show ¬ (125 : BitVec 8) < i
      rw [BitVec.lt_def]; simp; omega
    have hst : σ.interruptStates i = irqSt (L.mem s (irqStA (L.ksb s) w)) := by
      rw [← hiw]; exact hIR.st w hw128
    rw [irq_state_eq']
    simp only [bind_ok, irqSig_eq, irqTimer_eq, irqIpi_eq, irqInactive_eq]
    set v := L.mem s (irqStA (L.ksb s) w) with hv
    -- the branches before the acknowledgement
    have key : ∀ m : Result (S × A), m ⦃ r =>
        (σ.interruptStates i = .irqInactive ∧ (hiS sig i σ).2) ∨
          ∃ z ∈ (hiS sig i σ).1, Q r.1 r.2 z.2 ∧
            MR r.2 z.2.machineState ⦄ →
        (do let (s1, a1) ← m; let a2 ← arI.ack_irq a1 w; ok (s1, a2)) ⦃ r =>
          (σ.interruptStates i = .irqInactive ∧ (hiS sig i σ).2) ∨
            ∃ z ∈ (hiS sig i σ).1, Q r.1 r.2 z.2 ∧
              MR r.2 z.2.machineState ⦄ := by
      intro m hm
      refine WP.spec_bind hm ?_
      rintro ⟨s1, a1⟩ (hf | ⟨z, hz, hJ1, hm1⟩)
      · refine WP.spec_bind (hAT.ack_irq a1 w) ?_
        intro a2 _
        exact (WP.spec_ok _).2 (Or.inl hf)
      · exact hack s1 a1 z hz hJ1 hm1
    refine key _ ?_
    by_cases h1 : v = 1#u64
    · -- a signal line
      rw [if_pos h1]
      have hsig : σ.interruptStates i = .irqSignal := by rw [hst, h1]; rfl
      have hL : IntLayout Z.th (L.ksb s) := J.intL
      have hnode := hL.node w hw128
      obtain ⟨cs, hkc, hwf, hsl⟩ := hX.rel.2.1.1.cnode _ 0 hnode
      obtain ⟨c, ac, hcap, hcs, hCR⟩ := hsl [] rfl
      rw [show slotAddr (nodeA (L.ksb s) w).bv (Fl4Spec.ofBl []) = nodeA (L.ksb s) w from
        cslotAddr_nil _] at hcap
      have hgc : Fl4Spec.getCap (Z := Unit) (σ.interruptIrqNode i, []) σ = ({(ac, σ)}, False) := by
        rw [← hiw, hIR.node w hw128]; exact getCap_cnode hkc hwf hcs
      have hac : ac = absCap c := hCR.abs
      rw [irq_slot_eq]
      simp only [bind_ok]
      rw [slot_cap_eq, hcap]
      simp only [bind_ok]
      -- the mask after the cap's case
      have hmask : ∀ (s3 : S) (a2 : A) (σ1 : Fl4Spec.State Unit),
          ((), σ1) ∈ (Fl4Spec.NonDet.when (Fl4Spec.isNtfnCap ac ∧ Fl4Spec.AllowSend ∈ Fl4Spec.capRights ac)
            (sig (Fl4Spec.objRefOf ac) (Fl4Spec.capEpBadge ac)) σ).1 →
          Q s3 a2 σ1 → MR a2 σ1.machineState →
          (do let a3 ← arI.mask_irq a2 w true; ok (s3, a3)) ⦃ r =>
            (σ.interruptStates i = .irqInactive ∧ (hiS sig i σ).2) ∨
              ∃ z ∈ (hiS sig i σ).1, Q r.1 r.2 z.2 ∧
                MR r.2 z.2.machineState ⦄ := by
        intro s3 a2 σ1 h1' hJ1 hm2
        obtain ⟨a3, ha3⟩ := maskIrq_total arI hAT a2 w true
        rw [ha3]
        simp only [bind_ok, WP.spec_ok]
        have hA3 := hARI.mask _ _ _ (hQAR hJ1) (Or.inr (Or.inl ⟨w, true, ha3⟩))
        exact Or.inr ⟨((), maskMs σ1 i true), mem_hiS_signal sig hle hsig hgc h1',
          hQms _ hJ1 rfl hA3, hMmask a2 a3 σ1 hm2 ha3⟩
      have hnone : ∀ (hP : ¬ (Fl4Spec.isNtfnCap ac ∧ Fl4Spec.AllowSend ∈ Fl4Spec.capRights ac)),
          (do let a3 ← arI.mask_irq a w true; ok (s, a3)) ⦃ r =>
            (σ.interruptStates i = .irqInactive ∧ (hiS sig i σ).2) ∨
              ∃ z ∈ (hiS sig i σ).1, Q r.1 r.2 z.2 ∧
                MR r.2 z.2.machineState ⦄ :=
        fun hP => hmask s a σ (mem_when_false hP _ σ) J0 hR
      cases c with
      | Notification p b sd rv =>
        cases sd with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          exact hnone (by rw [hac]; simp [absCap, Fl4Spec.isNtfnCap, Fl4Spec.capRights, Fl4Spec.AllowSend, rightsOf])
        | true =>
          simp only [↓reduceIte]
          have hP : Fl4Spec.isNtfnCap ac ∧ Fl4Spec.AllowSend ∈ Fl4Spec.capRights ac := by
            rw [hac]; exact ⟨rfl, rfl⟩
          have hobj : Fl4Spec.objRefOf ac = p.bv := by rw [hac]; rfl
          have hbd : Fl4Spec.capEpBadge ac = b.bv := by rw [hac]; rfl
          have hwhen : ∀ σ1, ((), σ1) ∈ (sig p.bv b.bv σ).1 →
              ((), σ1) ∈ (Fl4Spec.NonDet.when (Fl4Spec.isNtfnCap ac ∧ Fl4Spec.AllowSend ∈ Fl4Spec.capRights ac)
                (sig (Fl4Spec.objRefOf ac) (Fl4Spec.capEpBadge ac)) σ).1 := by
            intro σ1 h; unfold Fl4Spec.NonDet.when; rw [if_pos hP, hobj, hbd]; exact h
          have hA : AbsSlot Z.th ((nodeA (L.ksb s) w).bv, []) := ⟨_, rfl, Or.inl hnode⟩
          have hpN := (J.slotN hA (by rw [cslotAddr_nil]; exact hcap)).1
          refine WP.spec_bind (WP.spec_and (hSigQ p b hpN) (hMsig s a σ p b hR)) ?_
          rintro ⟨s2, a2⟩ ⟨⟨σ', hsp, hQ'⟩, hm2⟩
          have hmem : ((), σ') ∈ (sig p.bv b.bv σ).1 := by rw [hsp]; rfl
          exact hmask s2 a2 σ' (hwhen σ' hmem) hQ' (hm2 σ' hmem)
      | _ =>
        simp only [bind_ok]
        exact hnone (by rw [hac]; simp [absCap, Fl4Spec.isNtfnCap])
    rw [if_neg h1]
    by_cases h2 : v = 2#u64
    · -- the timer line
      rw [if_pos h2]
      have htm : σ.interruptStates i = .irqTimer := by rw [hst, h2]; rfl
      step with P1.LawfulStore.cur_cpu_spec as ⟨cc, ecc⟩
      step with P1.obj.node_set.spec as ⟨s2, es2⟩
      step with P1.obj.node_set.spec as ⟨s3, es3⟩
      subst es2 es3 ecc
      have J2 := J.reprogramJ
      obtain ⟨Ac3, Lst3, D3, J3⟩ := J2.armedJ (L.cpu_wr _ _ _) 0#u64
      try simp only [WP.spec_ok]
      exact Or.inr ⟨_, mem_hiS_timer sig hle htm,
        hNQ (JAtN.of J3 (J.natTrans J.reprogramN (J2.armedN (L.cpu_wr _ _ _) 0#u64))) J.tmArm_w rfl, hR⟩
    rw [if_neg h2]
    by_cases h3 : v = 3#u64
    · -- an IPI state on a line other than the IPI lines: reserved, nothing
      rw [if_pos h3]
      have hres : σ.interruptStates i = .irqReserved := by rw [hst, h3]; rfl
      unfold smp.handle_ipi
      rw [irq_resched_eq]
      have hne : ¬ w = 127#u64 := fun e => h127 (by rw [e]; rfl)
      simp only [bind_ok, hne, ↓reduceIte, WP.spec_ok]
      exact Or.inr ⟨_, mem_hiS_reserved sig hle hres, J0, hR⟩
    rw [if_neg h3]
    by_cases h0 : v = 0#u64
    · -- an inactive line: the spec fails
      have hin : σ.interruptStates i = .irqInactive := by rw [hst, h0]; rfl
      obtain ⟨a1, ha1⟩ := maskIrq_total arI hAT a w true
      simp only [h0, ↓reduceIte, ha1, bind_ok, WP.spec_ok]
      exact Or.inl ⟨hin, fail_hiS_inactive sig hle hin⟩
    · have hres : σ.interruptStates i = .irqReserved := by
        rw [hst]; unfold irqSt; simp [h0, h1, h2]
      simp only [h0, ↓reduceIte, bind_ok, WP.spec_ok]
      exact Or.inr ⟨_, mem_hiS_reserved sig hle hres, J0, hR⟩

/-- (mmuAD gen 42b71, ruling (c2) item 1) **`handle_interrupt` from a `JAtZB` state in the native scope, every branch
a native step** (module docstring): the post `JAtN` from the start (no `JExt`), with a machine-state predicate `MR`
carried by the given facts of the mask (`hMmask`), the acknowledgement (`hMack`) and the signal (`hMsig`); the
`AR` fact of the acknowledgement is `hackAR` (`IrqPlat.ackAR` / `IrqPlatA.ackAR`). The `JAtZ` handlers
`handleIrqJJN`, `handleIrqJIN` (XTopJointIrqZI), `handleIrqJIAN` (XTopJointMRPath), `handleIrqJIM`
(XTopJointKEntryEv2), `handleIrqJIMSt` (StPostIrqLeaf) and `handleIrqJIANM` (XTopJointKEntry38) are its corollaries.
(gen 42b72) `JAtZB.handleIrqJG` at `sig := sendSignal`, `Q := JAtN …` (the signal by `JAtZB.signal_atN`). -/
theorem JAtZB.handleIrqJB {MR : A → Fl4Spec.MachineState → Prop} (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (hN : NativeScope σ) (hR : MR a σ.machineState)
    (w : U64) (i : Fl4Spec.Irq) (hwi : w.val = i.toNat) (h126 : w.val ≠ 126) (h127 : w.val ≠ 127)
    (hackAR : ∀ (a1 : A) (c : Fl4Spec.Cr3), AR a1 c → arI.ack_irq a1 w ⦃ a2 => AR a2 c ⦄)
    (hMmask : ∀ (a0 a1 : A) (σ0 : Fl4Spec.State Unit), MR a0 σ0.machineState → arI.mask_irq a0 w true = ok a1 →
      MR a1 (maskMs σ0 i true).machineState)
    (hMack : ∀ (a1 : A) (ms : Fl4Spec.MachineState), MR a1 ms → arI.ack_irq a1 w ⦃ a2 => MR a2 ms ⦄)
    (hMsig : ∀ (s1 : S) (a1 : A) (σ1 : Fl4Spec.State Unit) (n b : U64), MR a1 σ1.machineState →
      notification.send_signal st arI s1 a1 n b ⦃ r => ∀ σ', ((), σ') ∈ (Fl4Spec.sendSignal (Z := Unit) n.bv b.bv σ1).1 →
        MR r.2 σ'.machineState ⦄) :
    interrupt.handle_interrupt st arI s a w ⦃ r =>
      (σ.interruptStates i = .irqInactive ∧ (Fl4Spec.handleInterrupt (Z := Unit) i σ).2) ∨
        ∃ z ∈ (Fl4Spec.handleInterrupt (Z := Unit) i σ).1, JAtN (L := L) arI AR Z H Cs s σ r.1 r.2 z.2 ∧
          MR r.2 z.2.machineState ⦄ :=
  J.handleIrqJG (sig := Fl4Spec.sendSignal) (Q := JAtN (L := L) arI AR Z H Cs s σ) hARI hAT hR (fun h _ _ => h)
    (fun ms ⟨V, Ac1, Lst1, D1, B1, F1⟩ hum hA => by
      obtain ⟨Lst2, B2, F2⟩ := B1.msArJ ms _ hum (fun _ => hA)
      exact ⟨V, Ac1, Lst2, D1, B2, J.natTrans F1 F2.cast⟩)
    (fun ⟨_, _, _, _, B1, _⟩ => B1.xtop.fin.1.1.2.2.2.2.2.2)
    (fun p b hp => WP.spec_mono (J.signal_atN hAT hmb hN p b hp) fun _ ⟨σ', _, _, _, hsp, _, J', F'⟩ =>
      ⟨σ', hsp, JAtN.of J' F'⟩)
    w i hwi h126 h127 hackAR hMmask hMack hMsig

/-- (mmuAD gen 42b71) **`JAtN` composed**: a native run from a `JAtZB` base `(s0, σ0)` to `(s1, σ1)`, then a native
run at `Z.mv Z.G V` from `(s1, σ1)` (`JAtZB.natTrans`, `NatFoot.cast`). -/
theorem JAtN.trans {s0 : S} {a0 : A} {σ0 : Fl4Spec.State Unit} (J0 : JAtZB (L := L) arI AR Z H Cs Ac Lst D s0 a0 σ0)
    {V : XVs} {s1 : S} {σ1 : Fl4Spec.State Unit} (F1 : NatFoot (L := L) Z s0 σ0 s1 σ1) {s2 : S} {a2 : A}
    {σ2 : Fl4Spec.State Unit} (h : JAtN (L := L) arI AR (Z.mv Z.G V) H Cs s1 σ1 s2 a2 σ2) :
    JAtN (L := L) arI AR Z H Cs s0 σ0 s2 a2 σ2 :=
  match h with
  | ⟨V', Ac', Lst', D', B', F2⟩ => ⟨V', Ac', Lst', D', B', J0.natTrans F1 F2.cast⟩

/-- (mmuAD gen 42b71) `JAtZB.handleIrqJB` without a machine-state predicate (`MR := True`). -/
theorem JAtZB.handleIrqJBT (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (hN : NativeScope σ)
    (w : U64) (i : Fl4Spec.Irq) (hwi : w.val = i.toNat) (h126 : w.val ≠ 126) (h127 : w.val ≠ 127)
    (hackAR : ∀ (a1 : A) (c : Fl4Spec.Cr3), AR a1 c → arI.ack_irq a1 w ⦃ a2 => AR a2 c ⦄) :
    interrupt.handle_interrupt st arI s a w ⦃ r =>
      (σ.interruptStates i = .irqInactive ∧ (Fl4Spec.handleInterrupt (Z := Unit) i σ).2) ∨
        ∃ z ∈ (Fl4Spec.handleInterrupt (Z := Unit) i σ).1, JAtN (L := L) arI AR Z H Cs s σ r.1 r.2 z.2 ⦄ :=
  WP.spec_mono (J.handleIrqJB (MR := fun _ _ => True) hARI hAT hmb hN trivial w i hwi h126 h127 hackAR
      (fun _ _ _ _ _ => trivial) (fun a1 _ _ => WP.spec_mono (hAT.ack_irq a1 w) fun _ _ => trivial)
      (fun s1 a1 _ n b _ => WP.spec_mono (Fl4Proofs.P0.notification.send_signal.p0 st arI s1 a1 n b L.total hAT)
        fun _ _ _ _ => trivial))
    fun _ h => h.imp id fun ⟨z, hz, hN', _⟩ => ⟨z, hz, hN'⟩

/-- **`handle_interrupt` from a `JAtZ` state** (module docstring; the
branches of XTopJointIrq's `JHole.handleIrqJ` at `JAtZ`). (mmuAD gen 42b71) `JAtZB.handleIrqJBT`'s corollary
(`JAtN.toJAt`), statement unchanged. -/
theorem JAtZ.handleIrqJJN (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hIP : IrqPlat arI AR)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ) [VxE Z]
    (hN : NativeScope σ)
    (w : U64) (i : Fl4Spec.Irq) (hwi : w.val = i.toNat) (h126 : w.val ≠ 126) (h127 : w.val ≠ 127) :
    interrupt.handle_interrupt st arI s a w ⦃ r =>
      (Fl4Spec.handleInterrupt (Z := Unit) i σ).2 ∨
        ∃ z ∈ (Fl4Spec.handleInterrupt (Z := Unit) i σ).1, JAt (L := L) arI AR r.1 r.2 z.2 ⦄ :=
  WP.spec_mono (J.toB.handleIrqJBT hARI hAT hmb hN w i hwi h126 h127 fun a1 c h => hIP.ackAR a1 w c h)
    fun _ h => h.imp And.right fun ⟨z, hz, hN'⟩ => ⟨z, hz, hN'.toJAt J⟩

/-- **`JIrqHypJ` per state** (g3e): at every `JAt` state with `NativeScope`
there, no ∀-form `hNS`. -/
theorem jIrqHypJ_ofN (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hIP : IrqPlat arI AR)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄) :
    ∀ (s : S) (a : A) (σ : Fl4Spec.State Unit) (w : U64) (i : Fl4Spec.Irq),
    JAt (L := L) arI AR s a σ → NativeScope σ → w.val = i.toNat → σ.machineState.irqMasks i = false →
    w.val ≠ 126 → w.val ≠ 127 →
    interrupt.handle_interrupt st arI s a w ⦃ r =>
      (Fl4Spec.handleInterrupt (Z := Unit) i σ).2 ∨
        ∃ z ∈ (Fl4Spec.handleInterrupt (Z := Unit) i σ).1, JAt (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  intro s a σ w i hJ hN hwi _ h126 h127
  obtain ⟨Z, H, Cs, Ac, Lst, D, J, _⟩ := hJ
  exact J.handleIrqJJN hARI hAT hIP hmb hN w i hwi h126 h127

variable (arI) in
/-- What the covered preemption path ends in, `JAt` in every branch: a spec
failure or an outcome of `preemption_path` from `σ1` with `JAt` after. -/
def PPQJ (AR : A → Fl4Spec.Cr3 → Prop) (σ1 : Fl4Spec.State Unit) (r : S × A) : Prop :=
  (Fl4Spec.preemptionPath (Z := Unit) σ1).2 ∨ ∃ z ∈ (Fl4Spec.preemptionPath (Z := Unit) σ1).1,
    JAt (L := L) arI AR r.1 r.2 z.2

theorem PPQJ.toPPQ {σ1 : Fl4Spec.State Unit} {r : S × A} (h : PPQJ (L := L) arI AR σ1 r) :
    PPQ (L := L) arI AR σ1 r := by
  rcases h with h | ⟨z, hz, ⟨Z, H, Cs, Ac, Lst, D, J, _⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨z, hz, Or.inl ⟨Z, H, Cs, Ac, Lst, D, _, _, _, J.toHole, J.ext, inferInstance⟩⟩

/-- **The holes `JPreemptRestHypE` covers** (kp14): outside `PPCov ∨ PPCovT ∨
PPCovI`, `CurInv`, a schedulable current thread, an insufficient head. -/
def RestE (σ : Fl4Spec.State Unit) : Prop :=
  ¬ (PPCov σ ∨ PPCovT σ ∨ PPCovI σ) ∧ CurInv σ ∧ Fl4Spec.schedulable σ.curThread σ = true ∧
    ¬ (∀ y n, σ.kheap σ.curSc = some (.schedContext y n) →
      Fl4Spec.refillSufficient σ.consumedTime (Fl4Spec.refillHd y) = true)

variable (arI) in
/-- **What the preemption path ends in, the covered cases at `JAt`**: `PPQJ`,
or (only at a hole of `RestE`, `JPreemptRestHypE`'s domain) `PPQ`. -/
def PPQC (AR : A → Fl4Spec.Cr3 → Prop) (σ1 : Fl4Spec.State Unit) (r : S × A) : Prop :=
  PPQJ (L := L) arI AR σ1 r ∨ (RestE σ1 ∧ PPQ (L := L) arI AR σ1 r)

theorem PPQC.toPPQ {σ1 : Fl4Spec.State Unit} {r : S × A} (h : PPQC (L := L) arI AR σ1 r) :
    PPQ (L := L) arI AR σ1 r :=
  h.elim PPQJ.toPPQ And.right

end

end

end Fl4Proofs.P3
