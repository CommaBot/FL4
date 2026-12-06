/-
P3 (aarch64, A64-P3 Lift 1b): **`IRQControl` issue at record level**, the Restart, an optional machine/arch step, then
`interrupt::invoke_irq_control` (`set_irq_state(IRQ_SIGNAL)`, `cdt::insert` of `IrqHandler irq` from the control slot).

* `DelXA6.machA`: the deletion loop's record across a step changing only the arch state and the spec's machine state
  (`JStage3TA.machineA`), the issue's `configure_irq` / `msi_map`.
* `JSyscallA.irqIssueStepA`: the restart (`decDel_restartA`, as Clear / Set), the machine step, the IRQ-state write
  (`DelXA6.irqSignalA`), `DelXA6G.toStage3A` with `SysL` / `SymL` from A64 P1's `interrupt.set_irq_state.sysL`, and the
  insertion by `JStage3A.capInsertA` (the new cap derives from the control cap by `DerivA.irqH`; `J5A.insGenA`'s fresh
  handler of an inactive IRQ). The final-state `SysL` / `SymL` / J7 are the arm's (`F`, from `decodeFinA` on its label).
* `JSyscallA.irqIssuePlainA`, `irqTriggerA`, `irqTriggerCoreA`, `irqMsiA`: the labels.

Named premises: [P] `mask_irq` keeps `AR` (`VcpuArchKeepsA`), and for the labels `configure_irq` / `msi_map` keep `AR`
(`IrqCfgKeepA`, `MsiKeepA`) and the spec's machine operations exist (`IrqCfgKeepA`); [J] as `irqSetA` (`hCsS`-style
`ss` / `sd` slots, `hpdn`: the handler slot's CNode is not an IRQ node); `hact` the decoder's `is_irq_active` false. New
module.
-/
import Fl4ProofsA64.P3.Stage3LiftIrqSetA
import Fl4ProofsA64.P3.Stage3LiftIrqSigA
import Fl4ProofsA64.P3.MachKeepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {m : Fl4SpecA64.McState} {ipa : U64}

theorem handlerFromControlIA (irq : U64) : UA (.IrqHandler irq) .IrqControl := by
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · apply okinj
    exact (physA_eq (.IrqHandler irq)).symm.trans (physA_eq .IrqControl)
  · apply okinj
    exact (ptrA_eq (.IrqHandler irq)).symm.trans (ptrA_eq .IrqControl)
  · apply okinj
    exact (sizeA_eq (.IrqHandler irq)).symm.trans (sizeA_eq .IrqControl)
  · intro p b i e h
    cases h

theorem sraA_ctlA (irq : U64) : sraA .IrqControl (.IrqHandler irq) = true := by
  apply sraA_of_eq; simp [objects.same_region_as]

theorem isPFA_ctlA (rv : Bool) (irq : U64) :
    isPFA rv .IrqControl (.IrqHandler irq) (revFA (.IrqHandler irq) .IrqControl) = rv := by
  unfold isPFA; simp [sraA_ctlA, isBadgedA]

theorem sbp_ctlA (io : Bool) (irq : U64) :
    decide (Fl4SpecA64.shouldBeParentOf (absCapA .IrqControl) io (absCapA (.IrqHandler irq))
      (decide (Fl4SpecA64.isCapRevocable (absCapA (.IrqHandler irq)) (absCapA .IrqControl)))) = io := by
  cases io
  · simp [Fl4SpecA64.shouldBeParentOf]
  · exact decide_eq_true ⟨rfl, Or.inr (Or.inl ⟨_, rfl⟩), trivial⟩

set_option maxHeartbeats 2000000 in
/-- **J5 across `insert_with_cap` of a fresh `IrqHandler irq` from the control cap** (`J5A.insGenA`'s twin on A64 P1's
`CtlCtxA`): the IRQ is active at `s` and no `OS` slot holds its handler. -/
theorem J5A.insCtlA {s : S} {σ σ' : State Unit} {m m' : McState}
    (hO : OSOK H.tcbs H.omega H.frame OS) (J : J5A st Z H OS s σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s) {src dest irq : U64} (hsrc : src ∈ OS) (hd : dest ∈ OS)
    (hSs : IsSlotA Z.th src) (hSd : IsSlotA Z.th dest) (hcs : capA st s src = .IrqControl)
    (hdn : capA st s dest = .Null) (hdc : obj.sext48 dest = ok dest)
    (hfr : ∀ y ∈ Z.G.chains.flatten, capA st s y ≠ .IrqHandler irq) (hi : irq.val < 5376)
    (hact : L.mem s (irqStAddrA (L.ksb s) irq) ≠ 0#u64)
    (hst : ∀ s', WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) →
      ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i)) :
    cdt.insert_with_cap st s (.IrqHandler irq) (capA st s src) src dest ⦃ s' =>
      WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) ∧ capA st s' dest = .IrqHandler irq ∧
      FullA (capA st s' src) (capA st s src) ∧ (∀ y ∈ OS, y ≠ src → y ≠ dest → capA st s' y = capA st s y) ∧
      J5A st { Z with G := ⟨insG src dest Z.G.chains, insParA Z.G.par src dest
        (isPFA (Fl4ProofsA64.P1.W7.R.ST.revA st s src) (capA st s src) (.IrqHandler irq)
          (revFA (.IrqHandler irq) (capA st s src)))⟩ } H OS s' σ' m' ⦄ := by
  have hsn : capA st s src ≠ .Null := by rw [hcs]; simp
  have hw : CapRt.EncWf (capability.Cap.IrqHandler irq) := trivial
  have F := hT.lk.lkF hO.nz
  have inOS : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  have hsG : src ∈ Z.G.chains.flatten := (hT.lk.members _).2 ⟨hsrc, hsn⟩
  have hdG : dest ∉ Z.G.chains.flatten := fun h => ((hT.lk.members _).1 h).2 hdn
  have hsd : src ≠ dest := fun e => hdG (e ▸ hsG)
  have hnN : NxA st s src ≠ 0#u64 → NxA st s src ∈ OS := fun h => inOS _ (F.nxm _ hsG h)
  refine WP.spec_mono (WP.spec_and (WP.spec_and
    (cdt.insert_with_cap.lrF (osokA hO) (LR.self s) hsrc hd hsd hdc rfl hsn hw hnN)
    (cdt.insert_with_cap.srcF hO hsrc hd hsd rfl hw hnN))
    (insWC_bitsA hO hsrc hd hsd rfl hw hnN)) ?_
  rintro s' ⟨⟨⟨w, hL, ed, -, -, ek, -⟩, hfull⟩, hbk, hrd, hfd⟩
  have hcs' : capA st s' src = .IrqControl := by
    rcases hfull with e | ⟨p, b, i, d, i1, h1, -⟩
    · rw [e, hcs]
    · rw [hcs] at h1; cases h1
  have aOS : ∀ a, (a = dest ∨ a ∈ Z.G.chains.flatten) → a ∈ OS := fun a ha => ha.elim (fun e => e ▸ hd) (inOS a)
  have C : CtlCtxA st OS Z.G.chains Z.G.par s s' src dest irq := by
    refine ⟨hT.lk, hT.tree, J.1.1, hsG, hdG, hcs, hfr, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · have e := (hL a (aOS a ha)).2
      rw [e]
      by_cases e1 : a = dest <;> by_cases e2 : a = src <;> simp [e1, e2, hsd, Ne.symm hsd]
    · by_cases e1 : a = dest
      · rw [if_pos e1, e1]; exact ed
      · rw [if_neg e1]
        by_cases e2 : a = src
        · rw [e2, hcs', hcs]
        · exact ek a (aOS a ha) e2 e1
    · by_cases e1 : a = dest
      · rw [if_pos e1, e1]; exact hrd.trans (by rw [hcs]; rfl)
      · rw [if_neg e1]; exact (hbk a (aOS a ha) e1).1
    · by_cases e1 : a = dest
      · rw [if_pos e1, e1]; exact hfd.trans (by rw [hcs]; rfl)
      · rw [if_neg e1]; exact (hbk a (aOS a ha) e1).2
  have hk : ∀ y ∈ Z.G.chains.flatten, ∀ i, capA st s' y = .IrqHandler i ↔ capA st s y = .IrqHandler i :=
    fun y hy i => by
      by_cases e2 : y = src
      · rw [e2, hcs', hcs]
      · rw [ek y (inOS y hy) e2 (fun e => hdG (e ▸ hy))]
  have hdi : ∀ i, capA st s' dest = .IrqHandler i → i = irq := fun i h =>
    capability.Cap.IrqHandler.inj (h.symm.trans ed)
  refine ⟨w, ed, hfull, ek, ⟨?_, ?_, ?_⟩, J.2.1, fun y hy hns => ?_⟩
  · rw [hcs, show revFA (.IrqHandler irq) .IrqControl = revFA (.IrqHandler irq) .IrqControl from rfl, isPFA_ctlA]
    exact C.inv
  · exact Fl4ProofsA64.P1.W7.R.ST.IrqRunA.ins J.1.2.1 hT.lk.nodup hsG hdG hk
      (fun i h => Or.inr (by rw [hdi i h]; exact hfr)) (fun i h => by rw [hcs] at h; cases h)
  · exact HandlersActiveA.insGenA J.1.2.2 hsG (fun y hy i h => (hk y hy i).1 h)
      (fun i h => Or.inr ⟨by rw [hdi i h]; exact hi, by rw [hdi i h]; exact hact⟩) w.1 (hst s' w)
  · have f1 : y ≠ src := fun e => hns (e ▸ hSs)
    have f2 : y ≠ dest := fun e => hns (e ▸ hSd)
    rw [ek y hy f1 f2]; exact J.2.2 y hy hns

set_option maxHeartbeats 2000000 in
/-- **The loop record across a step changing only the arch state and the spec's machine state** (module docstring). -/
theorem DelXA6.machA {s : S} {a a2 : A} {σ : State Unit} {G : MdbGhostA} {ms : MachineState}
    (hm : ms.underlyingMemory = σ.machineState.underlyingMemory) (har : ∀ hw, AR a hw → AR a2 hw)
    (D : DStateA st Z.th OS s σ G)
    (X : DelXA6 st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa)) s a σ G) :
    DStateA st Z.th OS s { σ with machineState := ms } G ∧
    DelXA6 st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa)) s a2
      { σ with machineState := ms } G := by
  obtain ⟨⟨Q, R, hw, Ac, Bf, stack, J, Y⟩, hPA, hZT, hBH, hCT, hFx⟩ := X
  have J' := J.machineA hm (har hw J.j.1.ar)
  have osk : OSKeep st OS s s := fun y hy => ⟨rfl, rfl, rfl, rfl⟩
  have X' : Std6A st Z H OS Bf s { σ with machineState := ms } :=
    ksKeep_std6A J Y D.sub osk rfl (fun _ _ _ => rfl) rfl hm
  exact DelXA.stepPpPA J' X' D osk rfl hPA hBH hCT hFx

set_option maxHeartbeats 4000000 in
/-- **The issue's restart, machine step, IRQ-state write and insertion** (module docstring). -/
theorem JSyscallA.irqIssueStepA [PlainStore st] (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hCnt : CounterStepA σ)
    {slot irq dest : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hmask : ∀ a hw, AR a hw → ar.mask_irq a irq false ⦃ a' => AR a' hw ⦄)
    (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .IrqControl)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ core.num.U64.wrapping_add v 24#u64)
    (site : DelSiteA st Z.th OS s σ Z.G.chains)
    (hi : irq.val < 5376) (hact : L.mem s (irqWordA (L.ksb s) irq) = 0#u64)
    (ss sd : Fl4SpecA64.CslotPtr) {ps pd : U64} (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length))
    (hss : cslotAddrA ss = slot) (hsd : cslotAddrA sd = dest) (hdn : capA st s dest = .Null)
    (hpdn : ¬ IrqNodeA (L.ksb s) pd)
    {a1 : A} {ms0 : MachineState} (hm0 : ms0.underlyingMemory = σ.machineState.underlyingMemory)
    (hl0 : ms0.lastMachineTime = σ.machineState.lastMachineTime)
    (ha1 : ∀ hw, AR a hw → AR a1 hw)
    (F : ∀ s3 a3, interrupt.invoke_irq_control st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a1 irq dest slot =
        ok (s3, a3) → ∀ (σX : State Unit) (mX : McState), ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧
          SymL st H Z.Cs s3 ∧ BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
          Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧ J7A st (J7R2A st ar hPl.ipa) Z H OS s3 σX mX) :
    ∃ s3 a3 xt σ3,
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      interrupt.invoke_irq_control st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a1 irq dest slot = ok (s3, a3) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread xt .restart)}, False) ∧
      ((), σ3) ∈ ((setIrqState (Z := Unit) .irqSignal (BitVec.ofNat 13 irq.val) >>= fun _ =>
        capInsert (absCapA (.IrqHandler irq)) ss sd) { stUpdA σ σ.curThread xt .restart with machineState := ms0 }).1 ∧
      σ3.curThread = σ.curThread ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs s3 a3 σ3 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hsl hcov J.actW J.running J.cur
  have hT : TreeA st OS Z.G.chains Z.G.par s := J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  obtain ⟨xt, heq, hset, D1, W1⟩ := decDel_restartA J.toJEntA (J.toJStage3A.sysPlace hext hsl hcov) J.symL J.running
    RS.cur hvs hvc hT J.j5.2.1 J.j5.2.2 site
    (X := DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa (fun _ _ => True) s)
    (fun x hkx => J.delRestartWA hPl hsl hcov hext trivial hCnt x hkx)
  obtain ⟨xr, -, -, -, E1, Y1, hOK, -, -⟩ := J.toJEntA.restartA (J.toJStage3A.sysPlace hext hsl hcov) J.symL
    J.running RS.cur hvs hvc
  have X6 := W1.2.2.1.2.1
  have sv := W1.2.2.1.2.2
  obtain ⟨D2, X7⟩ := DelXA6.machA (ms := ms0) (σ := stUpdA σ σ.curThread xt .restart) hm0 ha1 D1 X6
  have hno := irqInactive_noHandlerA J.toJStage3A hact
  have hno1 : ∀ y ∈ OS, capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) y ≠ .IrqHandler irq :=
    fun y hy h => hno y hy ((hOK.capA hy).symm.trans h)
  obtain ⟨⟨s1, a1'⟩, e1, hr1, hk1, osk1, D3, X8⟩ := spec_existsA (DelXA6.irqSignalA hi hmask hno1 D2 X7)
  -- `SysL` / `SymL` after the IRQ-state write
  obtain ⟨-, -, sysl1, symL1⟩ := post_of_okA (interrupt.set_irq_state.sysL hA E1.sys.ent.heap E1.sys.ent.os a1
    interrupt.IRQ_SIGNAL irq (BXI.blk E1.sys.ent.bxi) E1.ap.irqSt hi E1.sys.sysl Y1) e1
  obtain ⟨Q2, R2, hw2, Ac2, Bf2, stack2, J2⟩ := X8.toStage3A sysl1 symL1
    (sv.congr rfl rfl rfl rfl rfl rfl (fun _ _ _ h => h) (fun _ x h => ⟨x, h, rfl⟩)
      (fun _ x h => ⟨x, h, rfl, rfl⟩))
  have hAs : AbsSlotA Z.th ss := ⟨ps, hCs.1, Or.inl hCs.2⟩
  have hAd : AbsSlotA Z.th sd := ⟨pd, hCd.1, Or.inl hCd.2⟩
  have hdO : dest ∈ OS := hsd ▸ J2.j5.2.1 _ (hAd.isSlot J2.j.1.place)
  have hcs1 : capA st s1 (cslotAddrA ss) = .IrqControl := by
    rw [hss]; exact (osk1.capA hsl).trans ((hOK.capA hsl).trans hcap)
  have hdn1 : capA st s1 (cslotAddrA sd) = .Null := by
    rw [hsd]; exact (osk1.capA hdO).trans ((hOK.capA hdO).trans hdn)
  have hksb : L.ksb s1 = L.ksb s := hk1.trans (L.ksb_wr _ _ _)
  have hTr2 : TreeA st OS Z.G.chains Z.G.par s1 := J2.j.1.cdt.tree.grow J2.j5.2.1 (fun x hx hn => J2.j5.2.2 x hx hn)
  have hinv : ∀ s3, cdt.insert st s1 (.IrqHandler irq) (cslotAddrA ss) (cslotAddrA sd) = ok s3 →
      interrupt.invoke_irq_control st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a1 irq dest slot = ok (s3, a1') :=
    fun s3 hs3 => by
    rw [hss, hsd] at hs3
    unfold interrupt.invoke_irq_control
    rw [e1, bind_ok]
    change (do
      let s2' ← cdt.insert st s1 (capability.Cap.IrqHandler irq) slot dest
      ok (s2', a1')) = _
    rw [hs3]
    exact bind_ok _ _
  have hirq := J2.j.1.irq
  have hactive : L.mem s1 (irqStAddrA (L.ksb s1) irq) ≠ 0#u64 := fun h0 => by
    have e : (irqSigPostA ({ stUpdA σ σ.curThread xt .restart with machineState := ms0 }) irq).interruptStates
        (BitVec.ofNat 13 irq.val) = irqStOfA (L.mem s1 (irqWordA (L.ksb s1) irq)) := hirq.st irq hi
    have e2 : (irqSigPostA ({ stUpdA σ σ.curThread xt .restart with machineState := ms0 }) irq).interruptStates
        (BitVec.ofNat 13 irq.val) = .irqSignal := Function.update_self ..
    have h0' : L.mem s1 (irqWordA (L.ksb s1) irq) = 0#u64 := h0
    rw [e2, h0'] at e
    exact absurd e (by simp [irqStOfA])
  have hpar : Fl4SpecA64.shouldBeParentOf .irqControlCap true (.irqHandlerCap (BitVec.ofNat 13 irq.val))
      (decide (Fl4SpecA64.isCapRevocable (.irqHandlerCap (BitVec.ofNat 13 irq.val)) .irqControlCap)) :=
    ⟨rfl, Or.inr (Or.inl ⟨_, rfl⟩), trivial⟩
  have hfr1 : ∀ y ∈ Z.G.chains.flatten, capA st s1 y ≠ .IrqHandler irq := fun y hy hc => by
    have hyO := ((hTr2.lk.members y).1 hy).1
    exact hno1 y hyO ((osk1.capA hyO).symm.trans hc)
  have Hder_ := JStage3A.capInsertGenA (J := J2) (nc := .IrqHandler irq)
    (anc := absCapA (.IrqHandler irq)) ss sd (hCs := hCs) (hCd := hCd) (hsn := by rw [hcs1]; simp) (hdn := hdn1)
    (hdc := OSOK.canon J2.sys.ent.os J2.winOK (hsd ▸ hdO)) (hwf := hi) (hanc := CapEqA.of_abs rfl)
    (hw := trivial) (hn := by simp) (hD := by rw [hcs1]; exact DerivA.irqH irq)
    (hal := Or.inl (by rw [hcs1]; exact handlerFromControlIA irq)) (hk := by rw [hcs1]; trivial)
    (hut := fun h => by rw [hcs1] at h; simp [isUtA] at h)
    (hdo := Or.inl (by rw [hCd.1, fl4Ptr_specPtr, hksb]; exact hpdn))
    (hsci := ⟨fun c _ => by simp [absCapA], fun b => by simp [absCapA], fun _ _ _ h => by simp [absCapA] at h⟩)
    (hno := ⟨(fun _ h => by cases h), (fun _ _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h),
      (fun _ _ _ h => by cases h), trivial⟩)
    (hoffN := fun p r g b e => by cases e)
    (hub := fun h => by rw [hcs1] at h; simp [isUtA] at h)
    (hsib := by rw [hcs1]; exact hsib_ofA J2.j.1.cdt hAs hpar)
    (hbeq := by
      rw [hcs1]
      unfold insBA
      rw [J2.j.1.cdt.orig ss hAs]
      exact (sbp_ctlA _ irq).trans (isPFA_ctlA _ irq).symm)
    (hJ5 := fun hst σ' => by
      have hsS := hAs.isSlot J2.j.1.place
      have hdS := hAd.isSlot J2.j.1.place
      have e := J5A.insCtlA (σ' := σ') (m := m) (m' := m) J2.sys.ent.os J2.j5 hTr2 (J2.j5.2.1 _ hsS)
        (J2.j5.2.1 _ hdS) hsS hdS hcs1 hdn1 (OSOK.canon J2.sys.ent.os J2.winOK (hsd ▸ hdO)) hfr1 hi hactive hst
      rw [hcs1] at e ⊢
      exact e)
    (symL := fun s3 hs3 => (F s3 a1' (hinv s3 hs3) σ m).choose_spec.2.1)
    (sysl := fun s3 hs3 => (F s3 a1' (hinv s3 hs3) σ m).choose_spec.1)
    (j7 := fun s3 σ3 hs3 _ => (F s3 a1' (hinv s3 hs3) σ3 m).choose_spec.2.2.2.2)
  obtain ⟨s3, σ3, hs3, hm3, hbk3, -, J3⟩ := Hder_ (RootDerivA.of_no (NoRootKindA.of_ne (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) (NoPtKindA.of_ne (fun _ _ _ _ h => by cases h)))
  obtain ⟨x, hx, -, hset', -⟩ := J.restartMachA hsl hcov hext
  have e1 : stUpdA σ σ.curThread xt .restart = stUpdA σ σ.curThread x .restart := by
    have := Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hset.symm.trans hset'))
    exact (Prod.mk.inj this).2
  have K : Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
    rw [← e1]
    exact (Sched.BodyKeepA.ofMach (stUpdA σ σ.curThread xt .restart) ms0 hl0).trans
      ((show Sched.BodyKeepA { stUpdA σ σ.curThread xt .restart with machineState := ms0 } (irqSigPostA { stUpdA σ σ.curThread xt .restart with machineState := ms0 } irq) from
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ h => h, fun _ x h => ⟨x, h, rfl⟩⟩).trans hbk3)
  refine ⟨s3, a1', xt, σ3, heq, hinv s3 hs3, hset, ?_, K.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hx K)⟩
  exact mem_bind_ndD (setIrqSignal_specA { stUpdA σ σ.curThread xt .restart with machineState := ms0 } irq) hm3

theorem decArmIrqCtlA (lbl : U64) : DecArmS1aEnt .IrqControl lbl := by
  simp [DecArmS1aEnt, DecArmQH, DecArmQHK, DecArmDelQ]

set_option maxHeartbeats 4000000 in
/-- **An `IRQControl` issue arm** (module docstring): `irqIssueStepA` with its final-state facts from `decodeFinA` on the
arm's label; `hprog`: the decode's program ends in `invoke_irq_control` at the restarted state. -/
theorem JSyscallA.irqIssueArmA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hCnt : Sched.CounterStepA σ)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    {slot irq dest len buf : U64} {blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize} {lbl : U64}
    (hmask : ∀ a hw, AR a hw → ar.mask_irq a irq false ⦃ a' => AR a' hw ⦄)
    (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .IrqControl)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ core.num.U64.wrapping_add v 24#u64)
    (site : DelSiteA st Z.th OS s σ Z.G.chains)
    (hi : irq.val < 5376) (hact : L.mem s (irqWordA (L.ksb s) irq) = 0#u64)
    (ss sd : Fl4SpecA64.CslotPtr) {ps pd : U64} (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length))
    (hss : cslotAddrA ss = slot) (hsd : cslotAddrA sd = dest) (hdn : capA st s dest = .Null)
    (hpdn : ¬ IrqNodeA (L.ksb s) pd)
    {a1 : A} {ms0 : MachineState} (hm0 : ms0.underlyingMemory = σ.machineState.underlyingMemory)
    (hl0 : ms0.lastMachineTime = σ.machineState.lastMachineTime)
    (ha1 : ∀ hw, AR a hw → AR a1 hw)
    (hprog : ∀ s3 a3, interrupt.invoke_irq_control st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a1 irq dest slot =
        ok (s3, a3) →
      syscall.decode_invocation st ar s a lbl len slot .IrqControl blk call don fp buf extra = ok (.Ok (), s3, a3)) :
    ∃ s3 a3 xt σ3,
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s3, a3) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread xt .restart)}, False) ∧
      ((), σ3) ∈ ((setIrqState (Z := Unit) .irqSignal (BitVec.ofNat 13 irq.val) >>= fun _ =>
        capInsert (absCapA (.IrqHandler irq)) ss sd) { stUpdA σ σ.curThread xt .restart with machineState := ms0 }).1 ∧
      σ3.curThread = σ.curThread ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs s3 a3 σ3 m := by
  obtain ⟨s3, a3, xt, σ3, -, hinv, hset, hmem, hcur, hR⟩ := J.irqIssueStepA (hCnt := hCnt) hA hPl hmask hsl hcov hcap hext hvs hvc site hi
    hact ss sd hCs hCd hss hsd hdn hpdn hm0 hl0 ha1 (fun s3 a3 hinv σX mX =>
      (J.decodeFinA hA hM hPl hfm hsl hcov hcap hext hSC (lbl := lbl) (decArmIrqCtlA lbl)
        (fun _ h _ => by cases h) (fun _ h => by cases h) (len := len) (blk := blk) (call := call) (don := don)
        (fp := fp) (buf := buf) (r := .Ok ()) (s3 := s3) (a3 := a3) (hprog s3 a3 hinv) σX mX).2)
  exact ⟨s3, a3, xt, σ3, by rw [hcap]; exact hprog s3 a3 hinv, hset, hmem, hcur, hR⟩

set_option maxHeartbeats 4000000 in
/-- **`IRQIssueIRQHandler`** (label 29) at a syscall entry. -/
theorem JSyscallA.irqIssuePlainA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hCnt : Sched.CounterStepA σ)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    {slot irq dest len buf : U64} {blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hmask : ∀ a hw, AR a hw → ar.mask_irq a irq false ⦃ a' => AR a' hw ⦄)
    (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .IrqControl)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ core.num.U64.wrapping_add v 24#u64)
    (site : DelSiteA st Z.th OS s σ Z.G.chains)
    (hi : irq.val < 5376) (hact : L.mem s (irqWordA (L.ksb s) irq) = 0#u64)
    (ss sd : Fl4SpecA64.CslotPtr) {ps pd : U64} (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length))
    (hss : cslotAddrA ss = slot) (hsd : cslotAddrA sd = dest) (hdn : capA st s dest = .Null)
    (hpdn : ¬ IrqNodeA (L.ksb s) pd)
    (hdec : interrupt.decode_irq_control st ar s a fl4_abi.label.IRQIssueIRQHandler len slot buf extra =
      irqIssuePlainProgramA st ar s a (L.curW s) irq dest slot) :
    ∃ s3 a3 σ1 σ3,
      syscall.decode_invocation st ar s a fl4_abi.label.IRQIssueIRQHandler len slot (capA st s slot) blk call don fp
        buf extra = ok (.Ok (), s3, a3) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok (), σ3) ∈ ((invokeFl4IrqControl (Z := Unit)
        (.spec (.irqControl (BitVec.ofNat 13 irq.val) sd ss))).run σ1).1 ∧
      σ3.curThread = σ.curThread ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs s3 a3 σ3 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hsl hcov J.actW J.running J.cur
  obtain ⟨-, -, heq0, -, -, -, -, -, -⟩ := J.toJEntA.restartA (J.toJStage3A.sysPlace hext hsl hcov) J.symL
    J.running RS.cur hvs hvc
  obtain ⟨s3, a3, xt, σ3, hd, hset, hmem, hcur, hR⟩ := J.irqIssueArmA (hCnt := hCnt) hA hM hPl hfm (lbl := fl4_abi.label.IRQIssueIRQHandler)
    (len := len) (buf := buf) (blk := blk) (call := call) (don := don) (fp := fp) hmask hsl hcov hcap hext hSC hvs hvc
    site hi hact ss sd hCs hCd hss hsd hdn hpdn (a1 := a) (ms0 := σ.machineState) rfl rfl (fun _ h => h)
    (fun s3 a3 hinv => by
      rw [decodeIrqControl_programA, hdec]
      unfold irqIssuePlainProgramA
      rw [heq0, bind_ok, hinv]
      exact bind_ok _ _)
  exact ⟨s3, a3, _, σ3, hd, hset, mem_liftED hmem, hcur, hR⟩

/-- **[P] `configure_irq` keeps `AR`** (the routed issues' arch step; `msi_map`'s is `MsiKeepA`). -/
structure IrqCfgKeepA {A C : Type} (arI : machine.Arch A) (AR : A → C → Prop) : Prop where
  configure_irq : ∀ a irq trig cpu c, AR a c → arI.configure_irq a irq trig cpu ⦃ a' => AR a' c ⦄

set_option maxHeartbeats 4000000 in
/-- **`ARMIRQIssueIRQHandlerTrigger` / `TriggerCore`** (labels 65, 66) at a syscall entry: `configure_irq`, then the
issue. -/
theorem JSyscallA.irqIssueRoutedA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hCnt : Sched.CounterStepA σ)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    {slot irq dest len buf : U64} {blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hmask : ∀ a hw, AR a hw → ar.mask_irq a irq false ⦃ a' => AR a' hw ⦄)
    (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .IrqControl)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ core.num.U64.wrapping_add v 24#u64)
    (site : DelSiteA st Z.th OS s σ Z.G.chains)
    (hi : irq.val < 5376) (hact : L.mem s (irqWordA (L.ksb s) irq) = 0#u64)
    (ss sd : Fl4SpecA64.CslotPtr) {ps pd : U64} (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length))
    (hss : cslotAddrA ss = slot) (hsd : cslotAddrA sd = dest) (hdn : capA st s dest = .Null)
    (hpdn : ¬ IrqNodeA (L.ksb s) pd)
    {lbl : U64} {edge : Bool} {cpu : U64} (hK : IrqCfgKeepA ar AR) {a1 : A}
    (hcfg : ar.configure_irq a irq edge cpu = ok a1)
    (hdec : interrupt.decode_irq_control st ar s a lbl len slot buf extra =
      irqIssueProgramA st ar s a (L.curW s) irq dest slot edge cpu) :
    ∃ s3 a3 σ1 σ3,
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s3, a3) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok (), σ3) ∈ ((invokeFl4IrqControl (Z := Unit)
        (.triggerCore (BitVec.ofNat 13 irq.val) sd ss edge cpu.bv)).run σ1).1 ∧
      σ3.curThread = σ.curThread ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs s3 a3 σ3 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hsl hcov J.actW J.running J.cur
  obtain ⟨-, -, heq0, -, -, -, -, -, -⟩ := J.toJEntA.restartA (J.toJStage3A.sysPlace hext hsl hcov) J.symL
    J.running RS.cur hvs hvc
  obtain ⟨⟨u, ms0⟩, hms⟩ := (machineOpLift_restA (setIRQTriggerCoreImpl (BitVec.ofNat 13 irq.val) edge cpu.bv)
    σ.machineState).2.1
  obtain ⟨mr, e0⟩ := (machineOpLift_restA (setIRQTriggerCoreImpl (BitVec.ofNat 13 irq.val) edge cpu.bv)
    σ.machineState).2.2 _ hms
  have hm0 : ms0.underlyingMemory = σ.machineState.underlyingMemory := by
    have e0' : ms0 = { σ.machineState with machineStateRest := mr } := e0
    rw [e0']
  have hl0 : ms0.lastMachineTime = σ.machineState.lastMachineTime := by
    have e0' : ms0 = { σ.machineState with machineStateRest := mr } := e0
    rw [e0']
  obtain ⟨s3, a3, xt, σ3, hd, hset, hmem, hcur, hR⟩ := J.irqIssueArmA (hCnt := hCnt) hA hM hPl hfm (lbl := lbl) (len := len) (buf := buf)
    (blk := blk) (call := call) (don := don) (fp := fp) hmask hsl hcov hcap hext hSC hvs hvc site hi hact ss sd hCs hCd
    hss hsd hdn hpdn (a1 := a1) (ms0 := ms0) hm0 hl0 (fun hw h => post_of_okA (P := fun a' => AR a' hw) (hK.configure_irq a irq edge cpu hw h) hcfg)
    (fun s3 a3 hinv => by
      rw [decodeIrqControl_programA, hdec]
      unfold irqIssueProgramA
      rw [heq0, bind_ok, hcfg, bind_ok, hinv]
      exact bind_ok _ _)
  refine ⟨s3, a3, _, σ3, hd, hset, ?_, hcur, hR⟩
  apply mem_liftED
  exact mem_bind_ndD (irqMachine_memA (setIRQTriggerCore (BitVec.ofNat 13 irq.val) edge cpu.bv) (stUpdA σ σ.curThread xt .restart) hms) hmem

set_option maxHeartbeats 4000000 in
/-- **`ARMIRQIssueIRQHandlerMSI`** (label 67) at a syscall entry: `msi_map` (before the Restart), then the issue. -/
theorem JSyscallA.irqIssueMsiA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hCnt : Sched.CounterStepA σ)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    {slot irq dest len buf : U64} {blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hmask : ∀ a hw, AR a hw → ar.mask_irq a irq false ⦃ a' => AR a' hw ⦄)
    (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .IrqControl)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ core.num.U64.wrapping_add v 24#u64)
    (site : DelSiteA st Z.th OS s σ Z.G.chains)
    (hi : irq.val < 5376) (hact : L.mem s (irqWordA (L.ksb s) irq) = 0#u64)
    (ss sd : Fl4SpecA64.CslotPtr) {ps pd : U64} (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length))
    (hss : cslotAddrA ss = slot) (hsd : cslotAddrA sd = dest) (hdn : capA st s dest = .Null)
    (hpdn : ¬ IrqNodeA (L.ksb s) pd)
    {device event cpu : U64} (hK : MsiKeepA ar AR) {a1 : A} {code : U64}
    (hmsi : ar.msi_map a irq device event cpu = ok (code, a1))
    (hdec : interrupt.decode_irq_control st ar s a fl4_abi.label.ARMIRQIssueIRQHandlerMSI len slot buf extra =
      (do
        let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
        let (s2, a2) ← interrupt.invoke_irq_control st ar s1 a1 irq dest slot
        ok (.Ok (), s2, a2))) :
    ∃ s3 a3 σ1 σ3,
      syscall.decode_invocation st ar s a fl4_abi.label.ARMIRQIssueIRQHandlerMSI len slot (capA st s slot) blk call
        don fp buf extra = ok (.Ok (), s3, a3) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok (), σ3) ∈ ((invokeFl4IrqControl (Z := Unit)
        (.msi (BitVec.ofNat 13 irq.val) sd ss device.bv event.bv cpu.bv)).run σ1).1 ∧
      σ3.curThread = σ.curThread ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs s3 a3 σ3 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hsl hcov J.actW J.running J.cur
  obtain ⟨-, -, heq0, -, -, -, -, -, -⟩ := J.toJEntA.restartA (J.toJStage3A.sysPlace hext hsl hcov) J.symL
    J.running RS.cur hvs hvc
  obtain ⟨⟨u, ms0⟩, hms⟩ := (machineOpLift_restA (msiMapImpl (BitVec.ofNat 13 irq.val) device.bv event.bv cpu.bv)
    σ.machineState).2.1
  obtain ⟨mr, e0⟩ := (machineOpLift_restA (msiMapImpl (BitVec.ofNat 13 irq.val) device.bv event.bv cpu.bv)
    σ.machineState).2.2 _ hms
  have hm0 : ms0.underlyingMemory = σ.machineState.underlyingMemory := by
    have e0' : ms0 = { σ.machineState with machineStateRest := mr } := e0
    rw [e0']
  have hl0 : ms0.lastMachineTime = σ.machineState.lastMachineTime := by
    have e0' : ms0 = { σ.machineState with machineStateRest := mr } := e0
    rw [e0']
  obtain ⟨s3, a3, xt, σ3, hd, hset, hmem, hcur, hR⟩ := J.irqIssueArmA (hCnt := hCnt) hA hM hPl hfm
    (lbl := fl4_abi.label.ARMIRQIssueIRQHandlerMSI) (len := len) (buf := buf) (blk := blk) (call := call) (don := don)
    (fp := fp) hmask hsl hcov hcap hext hSC hvs hvc site hi hact ss sd hCs hCd hss hsd hdn hpdn (a1 := a1)
    (ms0 := ms0) hm0 hl0 (fun hw h => post_of_okA (P := fun r => AR r.2 hw) (hK.msi_map a irq device event cpu hw h) hmsi)
    (fun s3 a3 hinv => by
      rw [decodeIrqControl_programA, hdec, heq0, bind_ok, hinv]
      exact bind_ok _ _)
  refine ⟨s3, a3, _, σ3, hd, hset, ?_, hcur, hR⟩
  apply mem_liftED
  exact mem_bind_ndD (irqMachine_memA (msiMap (BitVec.ofNat 13 irq.val) device.bv event.bv cpu.bv) (stUpdA σ σ.curThread xt .restart) hms) hmem

end

end

end Fl4ProofsA64.P3
