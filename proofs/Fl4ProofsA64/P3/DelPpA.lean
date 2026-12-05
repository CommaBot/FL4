/-
P3 (AArch64, delete hooks, contract §36/§37 item 4): **the deletion loop's preemption point** (`PPHypDA`) from the
shared closure `P3/Stage3PreemptTA`.

* **`DelPpTimeA`** (§36 ruling; Task 0, Architect 12:42Z): what the loop carries beside `DelXA` for the preemption
  point: the spec's current time is at most the last machine time (`ValidMachineTimeA`), the clock relation, the
  counter step (`CounterStepA`) and the entry facts at a timestamp (`CurEntryGA`, guarded by an active current SC).
  These are the `update_timestamp` facts `JStage3TA.timestampA` reads; the last two were over-quantified premises
  (`∀ σ, ValidMachineTimeA σ → …`) before Task 0. **`DelPpTimeA.of_entryA`**: they hold at kernel entry
  (`JStage3EntryA`'s `validTime` / `curInv` / `offReady` and `ScInvA.back`; the counter step is the entry's).
* **`DelXA.stepPpA`**: `DStateA` and `DelXA` across a step that gives back the per-step record `JStage3TA` and keeps
  every `OS` slot word and the kernel-state base (`ParentAdjA`, `BufHold`, `CtOff` by their keep lemmas;
  `ZombieTcbNoVcpuA` from the record).
* **`delPp_hookA`**: `PPHypDA` at `W = Wp = DelJWQA s0 (DelXA6 …) ∧ DelPpTimeA`, through `preemption_point_actA`
  (`hSuf` only at an active current SC, §36 ruling).

Named premises (the shared preemption-platform set with the Untyped line's `utPp_hookA`):
* No [J] `hvp`: no reachable VSpace word, and no ASID-table word, is a preemption-point word
  (`JStage3TA.vsr_offPPWA`, from `vsOk` over the narrowed `ent.vs`).
* [P] `P` (`NowAgreeA`), `hC` (Task 0: the raw counter oracle is monotone, so the counter step holds again after
  the timestamp's read), `hNow`, `hAr` (the arch relation after the timestamp), `hirq` (`irq_pending` is an outcome
  of `getActiveIRQ true` keeping the spec memory, the last machine time, the time-oracle position, the clock and the
  arch relation), `hmb` (the minimum budget), `hnd` (one domain). `hAr` / `hirq` are stated at every hardware
  root: `DelXA`'s `hw` is existential (the finalisers move it).

New module.
-/
import Fl4ProofsA64.P3.Stage3PreemptTA
import Fl4ProofsA64.P3.DelZeroKeepA
import Fl4ProofsA64.P3.DelCtOffA
import Fl4ProofsA64.P3.CnodeDelHookA
import Fl4ProofsA64.P3.DelRec6A

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **What the deletion loop carries beside `DelXA` for the preemption point** (module docstring). -/
def DelPpTimeA {A : Type} (Clock : A → MachineState → Prop) (a : A) (σ : State Unit) : Prop :=
  ValidMachineTimeA σ ∧ Clock a σ.machineState ∧ CounterStepA σ ∧ CurEntryGA σ

/-- (Task 0) **`DelPpTimeA` at kernel entry** (module docstring). -/
theorem DelPpTimeA.of_entryA {S A : Type} {st : machine.Store S} [L : LawfulStore st] {AR : A → HwRootA → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S}
    {s : S} {a : A} {σ : State Unit} {m : McState} {Clock : A → MachineState → Prop}
    (J : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hCl : Clock a σ.machineState) (C : CounterStepA σ) : DelPpTimeA Clock a σ :=
  ⟨J.validTime, hCl, C, CurEntryGA.of_cur J.curInv J.offReady J.sr.inv⟩

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S}

/-- **`DStateA` and `DelXA` across a step that returns the per-step record and keeps the `OS` slot words**
(module docstring). -/
theorem DelXA.stepPpA {s s' : S} {a' : A} {σ σ' : State Unit} {G : MdbGhostA} {Q : U64 → U64 → List U64}
    {R : U64 → List U64} {hw : HwRootA} {Ac : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {m : McState}
    (J' : JStage3TA st AR { Z with G := G, Q := Q, R := R, hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
      J5 J7 s' a' σ' m)
    (D : DStateA st Z.th OS s σ G) (osk : OSKeep st OS s s') (kb : L.ksb s' = L.ksb s)
    (hPA : ParentAdjA st G.chains G.par s) (hBH : BufHold st H OS s) (hCt : CtOff st (L.ksb s) OS s)
    (hFx : DelCapFxA st Z H s) :
    DStateA st Z.th OS s' σ' G ∧ DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7 s' a' σ' G := by
  have capE : ∀ y ∈ OS, capA st s' y = capA st s y := fun y hy => osk.capA hy
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s' y = .Null := fun y hy hn => (capE y hy).trans (D.nul y hy hn)
  have site : DelSiteA st Z.th OS s' σ' G.chains :=
    { cov := J'.finCov
      fr := ⟨fun y hy z hz h1 h2 => by
        rw [capE y hy] at h1; rw [capE z hz] at h2; rw [capE y hy, capE z hz]
        exact D.fr.1 y hy z hz h1 h2,
        fun y hy z hz h1 h2 => by
        rw [capE y hy] at h1; rw [capE z hz] at h2; rw [capE y hy, capE z hz]
        exact D.fr.2 y hy z hz h1 h2⟩
      irq := Fl4ProofsA64.P3.IrqRunA.keepIrq D.irq fun y hy _ => by rw [capE y ((D.lk.members y).1 hy).1]
      zw := fun y hy q zt k hc => by
        rw [capE y (D.sub y hy)] at hc
        exact D.zw y hy q zt k hc }
  have D' : DStateA st Z.th OS s' σ' G :=
    DStateA.ofTA (Z := { Z with G := G, Q := Q, R := R, hw := hw }) J'.toJEntTA (D.mdbS.keep osk)
      (ZombiesFinal.recap D.zf fun y hy => Or.inl (capE y hy)) (D.tree.keepO osk) D.sub hnul site
  exact ⟨D', ⟨Q, R, hw, Ac, Bf, stack, J'⟩, ParentAdjA.keepOS D.lk osk hPA, J'.zombieNoVcpu,
    bufHold_sameA st hBH capE, ctOff_sameA st hCt kb capE,
    hFx.keepA st D.sub capE⟩

/-- **No reachable VSpace word is a preemption-point word** (`WORK_UNITS`, the current core's `CUR_TIME` and
`CONSUMED`): `VrOK` puts the word in an `other` heap object off the kernel globals, and the node words lie in the
state block. Discharges Untyped's `hvp` from the narrowed `ent.vs`. -/
theorem JStage3TA.vsr_offPPWA [J7PpA st J7] {Ac : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {s : S}
    {a : A} {σ : State Unit} {m : McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {Pt Ub : Set U64}
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt) {b : U64} (h : VsR (L.ksb s) Pt b) :
    ¬ PPW st s b := by
  have hc0 := J.sq.cur
  have nd := J.sq.nodes _ hc0
  have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
  have hcpu128 : (L.cpu s).val < 128 := by
    obtain ⟨k, -, hk, h⟩ := J.j.1.csN
    have := (h _).1 hc0
    omega
  obtain ⟨-, p, k, hp, -, hin⟩ := vr.om b h
  have offN := J.heap_offNodesPA hp hin.1 hin.2
  have d48 : layout.node.CUR_TIME.val < 4288 := by simp [layout.node.CUR_TIME]
  have d40 : layout.node.CONSUMED.val < 4288 := by simp [layout.node.CONSUMED]
  have v48 : layout.node.CUR_TIME.val = 48 := by unfold layout.node.CUR_TIME; rfl
  have v40 : layout.node.CONSUMED.val = 40 := by unfold layout.node.CONSUMED; rfl
  have hnb : L.nodeBase s (L.cpu s) = (L.ksb s).val + 223488 + (L.cpu s).val * 4288 := rfl
  have vw : layout.ks.WORK_UNITS.val = 40 := by unfold layout.ks.WORK_UNITS; rfl
  rintro (e | e | e)
  · exact vr.ks b h _ (by omega) e.symm
  · apply offN
    rw [e]; unfold LawfulStore.nodeA
    rw [nodeAt_val nd d48, v48, hnb]
    omega
  · apply offN
    rw [e]; unfold LawfulStore.nodeA
    rw [nodeAt_val nd d40, v40, hnb]
    omega

variable (st) in
/-- **What the loop's preemption point and IRQ cleanup must keep of a further clause `Φ`** of the loop record
(`DelXPA`): a step writing only the state block below the ASID table and keeping the spec kernel heap. -/
def KsKeepPA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (κ : U64 → U64) (n : Nat) (J7 : JSlotA S)
    (Φ : Set (U64 × Fl4SpecA64.Word) → S → State Unit → Prop) : Prop :=
  ∀ {G : MdbGhostA} {Q : U64 → U64 → List U64} {R : U64 → List U64} {hw : HwRootA} {Ac : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {m : McState} {s s' : S} {a : A} {σ σ' : State Unit},
    JStage3TA st AR { Z with G := G, Q := Q, R := R, hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
      (J5A st) J7 s a σ m → Φ Bf s σ → (∀ y, IsSlotA Z.th y → y ∈ OS) → OSKeep st OS s s' → L.ksb s' = L.ksb s →
    (∀ b : U64, Aligned b → ¬ ((L.ksb s).val ≤ b.val ∧ b.val < (L.ksb s).val + 772352) → L.mem s' b = L.mem s b) →
    σ'.kheap = σ.kheap → σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory → Φ Bf s' σ'

/-- `Std6A` is kept by the loop's preemption point and IRQ cleanup. -/
theorem ksKeep_std6A {R7 : Set U64 → JSlotA S} [J7PpA st (J7LA st R7)] :
    KsKeepPA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J7LA st R7) (Std6GA st Ag Z H OS) :=
  fun J h sub k kb mem kh um =>
    have h' := Std6GA.ksStepA J (h.ghostA _ _ _ _) sub k kb mem kh um
    ⟨h'.utWin, h'.devWin, h'.vcBack, h'.runBack, h'.vcSnap, h'.vcOS, h'.userFr, h'.frTh, h'.bfSpec, h'.vcSym1, h'.vcSym2, h'.heapWin,
      h'.coresAll, h'.zwf, h'.frOff, h'.frAg⟩

/-- `DelXA.stepPpA` with the further clause at the post-state. -/
theorem DelXA.stepPpPA {Φ : Set (U64 × Fl4SpecA64.Word) → S → State Unit → Prop} {s s' : S} {a' : A}
    {σ σ' : State Unit} {G : MdbGhostA} {Q : U64 → U64 → List U64}
    {R : U64 → List U64} {hw : HwRootA} {Ac : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {m : McState}
    (J' : JStage3TA st AR { Z with G := G, Q := Q, R := R, hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
      J5 J7 s' a' σ' m)
    (X' : Φ Bf s' σ')
    (D : DStateA st Z.th OS s σ G) (osk : OSKeep st OS s s') (kb : L.ksb s' = L.ksb s)
    (hPA : ParentAdjA st G.chains G.par s) (hBH : BufHold st H OS s) (hCt : CtOff st (L.ksb s) OS s)
    (hFx : DelCapFxA st Z H s) :
    DStateA st Z.th OS s' σ' G ∧ DelXPA st Φ AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7 s' a' σ' G := by
  obtain ⟨D1, X1⟩ := DelXA.stepPpA J' D osk kb hPA hBH hCt hFx
  exact ⟨D1, ⟨⟨Q, R, hw, Ac, Bf, stack, J', X'⟩, X1.2⟩⟩

/-- **`PPHypDA` for the deletion loop** (module docstring), with `Φ`. -/
theorem delPp_hookPA [J7PpA st J7] [J7PpKA st J7] {Φ : Set (U64 × Fl4SpecA64.Word) → S → State Unit → Prop}
    (hΦ : KsKeepPA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n J7 Φ) (ar : machine.Arch A) (hnd : numDomains = 1)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (s0 : S)
    (hC : ∀ i, fl4RawCounterOracle i ≤ fl4RawCounterOracle (i + 1))
    (hNow : ∀ σ : State Unit, fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : ∀ (s : S) (a : A) (hw : HwRootA), AR a hw → sched.update_timestamp st ar s a ⦃ r => AR r.2 hw ⦄)
    (hirq : ∀ (a : A) (σ : State Unit) (hw : HwRootA), AR a hw → Clock a σ.machineState →
      ar.irq_pending a ⦃ r => ∃ o ms, (o, { σ with machineState := ms }) ∈
        (doMachineOp (getActiveIRQ true) σ).1 ∧ (r.1 = true ↔ ¬ o = none) ∧
        ms.underlyingMemory = σ.machineState.underlyingMemory ∧
        ms.lastMachineTime = σ.machineState.lastMachineTime ∧ ms.timeState = σ.machineState.timeState ∧
        Clock r.2 ms ∧ AR r.2 hw ⦄)
    (hmb : ∀ a : A, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) :
    PPHypDA st ar Z.th OS
      (fun s a σ G => DelJWQA st s0 (DelXPA st Φ AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) J7) s a σ G ∧
        DelPpTimeA Clock a σ)
      (fun s a σ G => DelJWQA st s0 (DelXPA st Φ AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) J7) s a σ G ∧
        DelPpTimeA Clock a σ) := by
  intro s a σ G D W
  refine WP.spec_mono (preemption_point_actA (st := st) (ar := ar) OS
    (fun s a σ => DStateA st Z.th OS s σ G ∧
      (DelJWQA st s0 (DelXPA st Φ AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) J7) s a σ G ∧
        DelPpTimeA Clock a σ)) hnd ?_ ?_ ?_ ?_ ?_ s a σ ⟨D, W⟩) ?_
  · rintro s a σ v s1 ⟨D, ⟨sc, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, hPA, -, hBH, hCt, hFx⟩, T⟩ h
    have e1 : s1 = L.wr s (wa (L.ksb s) layout.ks.WORK_UNITS) v := by
      have g := eq_of_spec_fd (obj.ks_set.spec (st := st) s layout.ks.WORK_UNITS v)
      exact okinj (h.symm.trans g)
    have hv : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ wa (L.ksb s) layout.ks.WORK_UNITS :=
      fun b hb => ⟨J.vsOk.al b hb, fun e => J.vsr_offPPWA J.vsOk hb (Or.inl e)⟩
    obtain ⟨J1, osk⟩ := J.workUnitsA hv v
    rw [← e1] at J1 osk
    have kb : L.ksb s1 = L.ksb s := by rw [e1]; exact L.ksb_wr _ _ _
    have cpu : L.cpu s1 = L.cpu s := by rw [e1]; exact L.cpu_wr _ _ _
    have X' : Φ Bf s1 σ := hΦ J X D.sub osk kb (fun b hb off => by
      have e : layout.ks.WORK_UNITS.val = 40 := by unfold layout.ks.WORK_UNITS; rfl
      have f := J.sr.ksFit
      have ksz : ksSizeA = 788736 := rfl
      have ev : (wa (L.ksb s) layout.ks.WORK_UNITS).val = (L.ksb s).val + 40 := by
        rw [wa_valm, e]; exact Nat.mod_eq_of_lt (by omega)
      have al : Aligned (wa (L.ksb s) layout.ks.WORK_UNITS) := by
        have k8 : (L.ksb s).val % 8 = 0 := J.sr.toSchedSRN.ksb_al
        show _ % 8 = 0
        rw [ev]; omega
      rw [e1]
      exact L.mem_wr_ne al hb (fun h => off (by rw [← h, ev]; omega))) rfl rfl
    obtain ⟨D1, X1⟩ := DelXA.stepPpPA J1 X' D osk kb hPA hBH hCt hFx
    exact ⟨⟨D1, ⟨⟨kb.trans sc.1, cpu.trans sc.2⟩, X1⟩, T⟩, fun y hy => osk.capA hy⟩
  · rintro s a σ ⟨D, ⟨sc, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, hPA, -, hBH, hCt, hFx⟩, V, Cl, C, hE⟩
    have har : AR a hw := J.j.1.ar
    refine WP.spec_mono (WP.spec_and
      (J.timestampA (fun b hb => ⟨J.vsOk.al b hb, J.vsr_offPPWA J.vsOk hb⟩) P Cl hnd V C (hNow σ) hE
        (hAr s a hw har))
      (update_timestamp_wordsA J.sr.toSchedSRN a P Cl)) ?_
    rintro ⟨s', a'⟩ ⟨⟨σ1, h1, J1, k, V1, Cl1, osk, kb, cpu, E1, ems⟩, now, -, -, es⟩
    dsimp only at es
    have kh : σ1.kheap = σ.kheap := by
      have h2 := h1
      rw [← fl4UpdateTimestamp_eq_l4vA σ hnd (hNow σ)] at h2
      obtain ⟨τ, hτ⟩ : ∃ τ, τ = σ1 := ⟨_, rfl⟩
      rw [fl4UpdateTimestamp_eqA σ] at h2
      have e := congrArg Prod.snd (Set.mem_singleton_iff.1 h2)
      dsimp only at e
      rw [e]; rfl
    have um : σ1.machineState.underlyingMemory = σ.machineState.underlyingMemory := by
      have h2 := h1
      rw [← fl4UpdateTimestamp_eq_l4vA σ hnd (hNow σ)] at h2
      rw [fl4UpdateTimestamp_eqA σ] at h2
      have e := congrArg Prod.snd (Set.mem_singleton_iff.1 h2)
      dsimp only at e
      rw [e]; rfl
    have X' : Φ Bf s' σ1 := hΦ J X D.sub osk kb (fun b hb off => by
      have hc0 := J.sq.cur
      have nd := J.sq.nodes _ hc0
      have d48 : layout.node.CUR_TIME.val < 4288 := by simp [layout.node.CUR_TIME]
      have d40 : layout.node.CONSUMED.val < 4288 := by simp [layout.node.CONSUMED]
      have hcpu128 : (L.cpu s).val < 128 := by
        obtain ⟨k, -, hk, h⟩ := J.j.1.csN
        have := (h _).1 hc0
        omega
      have hnb : L.nodeBase s (L.cpu s) = (L.ksb s).val + 223488 + (L.cpu s).val * 4288 := rfl
      have off' : ∀ d : U64, d.val < 4288 → b ≠ L.nodeA s d := fun d hd h => off (by
        have e : (L.nodeA s d).val = L.nodeBase s (L.cpu s) + d.val := nodeAt_val nd hd
        rw [h, e, hnb]; omega)
      have alT : Aligned (L.nodeA s layout.node.CUR_TIME) :=
        nodeAt_aligned nd d48 (by unfold layout.node.CUR_TIME; rfl)
      have alC : Aligned (L.nodeA s layout.node.CONSUMED) :=
        nodeAt_aligned nd d40 (by unfold layout.node.CONSUMED; rfl)
      rw [es]
      exact (L.mem_wr_ne alC hb (fun h => off' _ d40 (UScalar.eq_of_val_eq h).symm)).trans
        (L.mem_wr_ne alT hb (fun h => off' _ d48 (UScalar.eq_of_val_eq h).symm))) kh um
    obtain ⟨D1, X1⟩ := DelXA.stepPpPA J1 X' D osk kb hPA hBH hCt hFx
    have C1 : CounterStepA σ1 := by
      unfold CounterStepA rawNextA
      rw [ems]
      exact hC _
    exact ⟨σ1, h1, ⟨D1, ⟨⟨kb.trans sc.1, cpu.trans sc.2⟩, X1⟩, V1, Cl1, C1, E1⟩, k⟩
  · rintro s a σ ⟨D, ⟨sc, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, hPA, -, hBH, hCt, hFx⟩, V, Cl, C, hE⟩
    have har : AR a hw := J.j.1.ar
    refine WP.spec_mono (hirq a σ hw har Cl) ?_
    rintro r ⟨o, ms, h1, h2, h3, h4, h4t, h5, h6⟩
    have osk : OSKeep st OS s s := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
    have X' : Φ Bf s { σ with machineState := ms } := hΦ J X D.sub osk rfl (fun _ _ _ => rfl) rfl h3
    obtain ⟨D1, X1⟩ := DelXA.stepPpPA (J.machineA h3 h6) X' D osk rfl hPA hBH hCt hFx
    refine ⟨o, _, h1, h2, D1, ⟨sc, X1⟩, ?_, h5, ?_, hE⟩
    · show σ.curTime ≤ ms.lastMachineTime
      rw [h4]
      exact V
    · show ms.lastMachineTime ≤ fl4RawCounterOracle (ms.timeState + 1)
      rw [h4, h4t]
      exact C
  · rintro s a σ ⟨-, ⟨-, ⟨Q, R, hw, Ac, Bf, stack, J, -⟩, -⟩, -⟩
    exact J.scActiveA
  · rintro s a σ ⟨-, ⟨-, ⟨Q, R, hw, Ac, Bf, stack, J, -⟩, -⟩, -⟩ hact
    exact J.sufficientA (hmb a) hact
  · rintro r ⟨k, σ', h | h⟩
    · exact ⟨k, σ', h.2.2.1, Or.inl ⟨h.1, h.2.1, h.2.2.2⟩⟩
    · exact ⟨k, σ', h.2.2.1, Or.inr ⟨h.1, h.2.1, h.2.2.2⟩⟩

/-- **`PPHypDA` for the deletion loop** (module docstring). -/
theorem delPp_hookA {R7 : Set U64 → JSlotA S} [J7PpA st (J7LA st R7)] [J7PpKA st (J7LA st R7)] (ar : machine.Arch A) (hnd : numDomains = 1)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (s0 : S)
    (hC : ∀ i, fl4RawCounterOracle i ≤ fl4RawCounterOracle (i + 1))
    (hNow : ∀ σ : State Unit, fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : ∀ (s : S) (a : A) (hw : HwRootA), AR a hw → sched.update_timestamp st ar s a ⦃ r => AR r.2 hw ⦄)
    (hirq : ∀ (a : A) (σ : State Unit) (hw : HwRootA), AR a hw → Clock a σ.machineState →
      ar.irq_pending a ⦃ r => ∃ o ms, (o, { σ with machineState := ms }) ∈
        (doMachineOp (getActiveIRQ true) σ).1 ∧ (r.1 = true ↔ ¬ o = none) ∧
        ms.underlyingMemory = σ.machineState.underlyingMemory ∧
        ms.lastMachineTime = σ.machineState.lastMachineTime ∧ ms.timeState = σ.machineState.timeState ∧
        Clock r.2 ms ∧ AR r.2 hw ⦄)
    (hmb : ∀ a : A, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) :
    PPHypDA st ar Z.th OS
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st R7)) s a σ G ∧
        DelPpTimeA Clock a σ)
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st R7)) s a σ G ∧
        DelPpTimeA Clock a σ) :=
  delPp_hookPA ksKeep_std6A ar hnd P s0 hC hNow hAr hirq hmb

end

end

end Fl4ProofsA64.P3
