import Fl4Proofs.P3.VmDispX
import Fl4Proofs.P3.VmEntryS3Finish
import Fl4Proofs.P3.SpecInvDomE
import Fl4Proofs.P3.SpecInvFoG6
import Fl4Proofs.P3.SpecInvSgI6
import Fl4Proofs.P3.VmEntryS3Oracle

/-!
x86 VM user exceptions, VM faults, traps and ordinary unknown syscalls
with the finish facts carried from the actual fault and budget outcomes.
The abstract finish invariants are the native domain list, FPU owner
and idle vtable. The concrete oracles are read at the entry.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open Classical fl4_core Fl4Spec Fl4Proofs.P1 Vs Notif Endp Ipc Sched SInvDom

noncomputable section

variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {MR : A → MachineState → Prop}
variable {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
variable {Cs Ac D : Set U64} {Lst : U64 → List U64} {s : S} {a : A} {σ : State Unit}

/-- The finish facts carried by the matched event prefix. -/
abbrev FinishFactsS3 (on rc : ObjRef → Bool) (s' : S) (σ' : State Unit) : Prop :=
  VmOrc st on rc s' σ' ∧ DomListOK σ' ∧ FpuOwnOK σ' ∧ IdleVt σ'

/-- Fault delivery carries its matched scheduler and slot footprints to
the finish. [J] The entry/fault and finish invariants at the starting pair.
[P] The existing architecture totality. -/
theorem VmEptState.handleFaultFinishS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hAT : P0.ArchTotal arI) (hni : Entered σ)
    {ct : U64} (hct : sched.cur_thread st s = ok ct)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → validFaultHandler x.tcbFaultHandler)
    {f : error.Fault} {f' : Fault} (hf : FaultCorrG f f') {on rc : ObjRef → Bool}
    (hI : FinishFactsS3 (st := st) on rc s σ) :
    faults.handle_fault st arI s a ct f ⦃ r => ∃ z ∈ (handleFault (Z := Unit) ct.bv f' σ).1,
      VEAnyX (L := L) arI AR r.1 r.2 z.2 ∧ FinishFactsS3 (st := st) on rc r.1 z.2 ⦄ := by
  obtain ⟨hO, hDom, hFpu, hIdle⟩ := hI
  have B := J.1.1
  refine WP.spec_mono (B.faultHypJZG hAT hni hct hnq hvfh hf) ?_
  rintro ⟨s', a'⟩ ⟨z, hz, _, V', Ac', Lst', D', B', F⟩
  have hDom' := domListOK_of_dlV (dl_handleFault ct.bv f' σ z hz) hDom
  obtain ⟨hOwn, hFpu'⟩ := SInvF.oi_handleFault ct.bv f' σ ⟨rfl, hFpu⟩ z hz
  have hIdle' := idleVt_ofSlots B.xtop B.jpl B.zH.1 B'.xtop F.ss
    (SInvG.idk_handleFault ct.bv f' σ rfl z hz) hIdle
  exact ⟨z, hz, (J.ofNat (V' := V') B' F).anyX arI,
    B.vmOrcAcross B' hO F.fk.1.2.2.1, hDom', fun o ho => hFpu' o (hOwn.symm.trans ho), hIdle'⟩

private theorem budgetTrueS3 (hnd : Fl4Spec.numDomains = 1) {σ σb : Fl4Spec.State Unit}
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (hb : (true, σb) ∈ (specBudget σ).1) :
    Entered σb ∧ (∀ d p, σb.curThread ∉ σb.readyQueues d p) ∧
      (∀ x, σb.kheap σb.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler) ∧
      σb.kheap σb.curThread = σ.kheap σ.curThread ∧ σb.curThread = σ.curThread ∧
      σb.machineState = gctState σ.machineState := by
  obtain ⟨ek, ect, eid, erq, esa, ems⟩ := specBudget_true_shape hnd hb
  refine ⟨⟨by rw [ect, eid]; exact hni.1, by rw [esa]; exact hni.2⟩, by rw [ect, erq]; exact hnq,
    by rw [ek, ect]; exact hvfh, by rw [ek, ect], ect, ems⟩


private theorem userFaultArmS3
    (hAT : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    {on rc : ObjRef → Bool} {σ : State Unit} (hni : Entered σ)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (n c : U64) (hU : UserHw n c)
    {s' : S} {a' : A} {σb : Fl4Spec.State Unit} (hb : (true, σb) ∈ (specBudget σ).1)
    (hV : VEAnyX (L := L) arI AR s' a' σb) (hI : FinishFactsS3 (st := st) on rc s' σb) :
    brU (st := st) arI n c s' a' ⦃ r => ∃ z ∈ (brUS n c σb).1,
      VEAnyX (L := L) arI AR r.1 r.2 z.2 ∧ FinishFactsS3 (st := st) on rc r.1 z.2 ⦄ := by
  obtain ⟨hni1, hnq1, hvfh1, -, -, -⟩ := budgetTrueS3 hnd hni hnq hvfh hb
  obtain ⟨V, X, XL, Z, H, Cs, Ac, Lst, D, _, J⟩ := hV
  obtain ⟨ct, hct, -⟩ := spec_exists (sched.cur_thread.spec' (L := L) s')
  have hcur := (J.1.1.curEq hct).1
  have hf : FaultCorrG (.UserException n c) (.userException n.bv c.bv) :=
    Or.inr (Or.inr (Or.inl ⟨n, c, rfl, rfl⟩))
  unfold brU
  rw [hct, bind_ok]
  refine WP.spec_mono (J.handleFaultFinishS3 hAT hni1 hct hnq1 hvfh1 hf hI) ?_
  rintro r ⟨z, hz, hV'⟩
  have en : n.bv &&& (Fl4Spec.mask 32 : BitVec 64) = n.bv := and_mask_lt n.bv (by decide) hU.1
  have ec : c.bv &&& (Fl4Spec.mask 28 : BitVec 64) = c.bv := and_mask_lt c.bv (by decide) hU.2
  refine ⟨z, mem_bind_nd (x := (σb.curThread, σb)) rfl ?_, hV'⟩
  rw [hcur, en, ec]
  exact hz

private theorem vmFaultArmS3
    (hAT : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    {on rc : ObjRef → Bool} {σ : State Unit} (hni : Entered σ)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (ad c : U64) (ft : Fl4Spec.VMFaultType) (hV : VmfHw ad c ft σ)
    {s' : S} {a' : A} {σb : Fl4Spec.State Unit} (hb : (true, σb) ∈ (specBudget σ).1)
    (hJ : VEAnyX (L := L) arI AR s' a' σb) (hI : FinishFactsS3 (st := st) on rc s' σb) :
    brV (st := st) arI ad c s' a' ⦃ r => ∃ z ∈ (brVS ft σb).1,
      VEAnyX (L := L) arI AR r.1 r.2 z.2 ∧ FinishFactsS3 (st := st) on rc r.1 z.2 ⦄ := by
  obtain ⟨hni1, hnq1, hvfh1, ek, _, ems⟩ := budgetTrueS3 hnd hni hnq hvfh hb
  obtain ⟨V, X, XL, Z, H, Cs, Ac, Lst, D, _, J⟩ := hJ
  obtain ⟨ct, hct, -⟩ := spec_exists (sched.cur_thread.spec' (L := L) s')
  obtain ⟨hcur, x0, hx0⟩ := J.1.1.curEq hct
  have hkb : σb.kheap σb.curThread = some (.tcb x0) := by rwa [hcur]
  have hk : σ.kheap σ.curThread = some (.tcb x0) := ek ▸ hkb
  unfold brV
  rw [hct, bind_ok, shr_eq c 4#i32 (by decide) (by decide), bind_ok]
  simp only [lift, bind_ok, vspace.vm_fault]
  generalize hins : (((⟨c.bv >>> (4#i32 : I32).toNat⟩ : U64) &&& 1#u64) != 0#u64) = ins
  have hii := (ins_iff c).trans hV.kind.symm
  rw [hins] at hii
  have hf : FaultCorrG (.VmFault ad c ins) (.archFault (.vmFault ad.bv [(if ins then 1#u64 else 0#u64).bv, c.bv])) :=
    Or.inr (Or.inr (Or.inr ⟨ad, c, ins, rfl, rfl⟩))
  refine WP.spec_mono (J.handleFaultFinishS3 hAT hni1 hct hnq1 hvfh1 hf hI) ?_
  rintro r ⟨z, hz, hV'⟩
  have hb0 : (if ins then 1#u64 else 0#u64).bv = ftBit ft := by
    cases ft <;> cases ins
    · rfl
    · exact absurd (hii.1 rfl) (by intro h; cases h)
    · exact absurd (hii.2 rfl) (by intro h; cases h)
    · rfl
  have he := handleVmFault_err hkb ft hb0
  have e5 : x0.tcbArch.tcbContext.userRegs .errorRegister &&& (Fl4Spec.mask 5 : BitVec 64) = c.bv := by
    rw [hV.err x0 hk]
    exact and_mask_lt c.bv (by decide) hV.lt
  rw [e5, ems, hV.addr] at he
  refine ⟨z, mem_bind_nd (x := (σb.curThread, σb)) rfl ?_, hV'⟩
  exact mem_catch_err he (by rw [hcur]; exact hz)


set_option maxHeartbeats 4000000 in
/-- Compose the exact budget outcome, guarded fault and VM-aware finish. -/
private theorem VmEptState.finishFaultS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hnd : numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR)
    (hDL : SetDlDet) (hFpu : FpuImplDet) (hFW : FpuWriteDet)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hM : MachPlat arI MR) (hMR : MR a σ.machineState) (hVM : ValidMachineTime σ) (hOff : OffReady σ)
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hIdle : IdleVt σ)
    {on rc : ObjRef → Bool} (hEntryOrc : VmOrc st on rc s σ)
    {ev : Event} {B : S → A → Result (S × A)} {G : SMonad Unit Unit}
    (hEv : (fl4HandleEventVF (Z := Unit) on rc true ev).run σ =
      (withoutPreemption (do
        updateTimeStamp
        let run ← checkBudgetRestart
        NonDet.when run G)).run σ)
    (hArm : ∀ s' a' σb, (true, σb) ∈ (specBudget σ).1 →
      VEAnyX (L := L) arI AR s' a' σb →
      FinishFactsS3 (st := st) on rc s' σb →
      B s' a' ⦃ r => ∃ z ∈ (G σb).1, VEAnyX (L := L) arI AR r.1 r.2 z.2 ∧
        FinishFactsS3 (st := st) on rc r.1 z.2 ⦄) :
    (do
      let (run, s', a') ← syscall.budget_ok st arI s a
      let (s2, a2) ← if run then B s' a' else ok (s', a')
      syscall.finish st arI s2 a2) ⦃ r => ∃ σ',
      ((), σ') ∈ (fl4CallKernelVF (Z := Unit) on rc true ev σ).1 ∧
        VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ := by
  refine WP.spec_bind (J.budgetFramesV hni hnq hM hMR hVM hOff hARI.toARKeep hAT hnd hmrt hmb hmax htu) ?_
  rintro ⟨run, sb, ab⟩ ⟨σb, hb, _, _, _, _, Jb, Fb⟩
  have J0 := J.1.1
  have B' := Jb.1.1
  obtain ⟨hDom', hFo', hIdleEq⟩ := specBudgetFinishInvariants hb hDom hFo
  have hIdle' := idleVt_ofSlots J0.xtop J0.jpl J0.zH.1 B'.xtop Fb.ss hIdleEq hIdle
  have hO := J0.vmOrcAcross B' hEntryOrc Fb.fk.1.2.2.1
  have hFacts : FinishFactsS3 (st := st) on rc sb σb :=
    ⟨hO, hDom', hFo', hIdle'⟩
  have hPrefix : (if run then B sb ab else ok (sb, ab)) ⦃ r =>
      ∃ z ∈ (NonDet.when run G σb).1, VEAnyX (L := L) arI AR r.1 r.2 z.2 ∧
        FinishFactsS3 (st := st) on rc r.1 z.2 ⦄ := by
    cases run
    · exact (WP.spec_ok _).2 ⟨((), σb), Set.mem_singleton _, Jb.anyX arI, hFacts⟩
    · exact hArm sb ab σb hb (Jb.anyX arI) hFacts
  refine WP.spec_bind hPrefix ?_
  rintro ⟨sf, af⟩ ⟨z, hz, ⟨Vf, Xf, XLf, Zf, Hf, Csf, Acf, Lstf, Df, _, Jf⟩, hOf, hDf, hFf, hIf⟩
  have F := Jf.1.1.kfinVE_ofFacts hAT hFpu hFW hDf hFf hIf hOf
  refine WP.spec_mono (Jf.finishVF hAT hVA hARI.toARKeep hmb F.orc F.hd hnd
    (sniHyp_of hAT hDL) (sendHyp_of hAT) hT hRef F.arch F.archNd F.fo F.idle hmax htu) ?_
  rintro r ⟨σ', hmem, _, _, _, _, J'⟩
  refine ⟨σ', ?_, J'.anyX arI⟩
  obtain ⟨u, hu, hb⟩ := mem_bind_elim hb
  have hz' : ((), z.2) ∈ (NonDet.when run G σb).1 := by obtain ⟨⟨⟩, _⟩ := z; exact hz
  have he : ((.ok (), z.2) : Except Unit Unit × State Unit) ∈
      ((fl4HandleEventVF (Z := Unit) on rc true ev).run σ).1 := by
    rw [hEv]
    exact mem_liftE (mem_bind_nd hu (mem_bind_nd hb hz'))
  unfold fl4CallKernelVF
  exact mem_bind_nd (mem_handleE_ok he) hmem

private theorem VmEptState.userExceptionAtOracle
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hFpu : FpuImplDet) (hFW : FpuWriteDet)
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hIdle : IdleVt σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (hM : MachPlat arI MR) (hMR : MR a σ.machineState) (hVM : ValidMachineTime σ) (hOff : OffReady σ)
    {on rc : ObjRef → Bool} (hEntryOrc : VmOrc st on rc s σ)
    (n c : U64) (hw : UserHw n c) :
    syscall.handle_user_exception st arI s a n c ⦃ r => ∃ σ',
      ((), σ') ∈ (Fl4Spec.fl4CallKernelVF (Z := Unit) on rc true (.userLevelFault n.bv c.bv) σ).1 ∧
      VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ :=
  J.finishFaultS3 hARI hAT hVA hnd hT hRef hDL hFpu hFW hmrt hmb hmax htu hni hnq
    hM hMR hVM hOff hDom hFo hIdle hEntryOrc (B := brU (st := st) arI n c) (G := brUS n c) rfl
    (fun _ _ _ hb hV hI => userFaultArmS3 hAT hnd hni hnq hvfh n c hw hb hV hI)

/-- The user exception with the finish at its paired prefix outcome.
[J] Native time, refill, fault-handler, queue and finish invariants.
[P] The existing event, hardware and platform agreements. -/
theorem VmEptState.userExceptionEntryS3
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hFpu : FpuImplDet) (hFW : FpuWriteDet)
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hIdle : IdleVt σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (hM : MachPlat arI MR) (hMR : MR a σ.machineState) (hVM : ValidMachineTime σ) (hOff : OffReady σ)
    (n c : U64) (hw : UserHw n c) :
    syscall.handle_user_exception st arI s a n c ⦃ r => ∃ σ',
      ((), σ') ∈ (Fl4Spec.fl4CallKernelVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) true (.userLevelFault n.bv c.bv) σ).1 ∧
      VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ :=
  J.userExceptionAtOracle hARI hAT hVA hnd hT hRef hDL hmrt hmb hmax htu hFpu hFW hDom hFo hIdle
    hni hnq hvfh hM hMR hVM hOff (fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩) n c hw

/-- The VM fault with the finish at its paired prefix outcome.
[J] Native time, refill, fault-handler, queue and finish invariants.
[P] The existing event, hardware and platform agreements. -/
theorem VmEptState.vmFaultEntryS3
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hFpu : FpuImplDet) (hFW : FpuWriteDet)
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hIdle : IdleVt σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (hM : MachPlat arI MR) (hMR : MR a σ.machineState) (hVM : ValidMachineTime σ) (hOff : OffReady σ)
    (ad c : U64) (ft : Fl4Spec.VMFaultType) (hw : VmfHw ad c ft σ) :
    syscall.handle_vm_fault st arI s a ad c ⦃ r => ∃ σ',
      ((), σ') ∈ (Fl4Spec.fl4CallKernelVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) true (.vmFaultEvent ft) σ).1 ∧
      VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ :=
  J.finishFaultS3 hARI hAT hVA hnd hT hRef hDL hFpu hFW hmrt hmb hmax htu hni hnq
    hM hMR hVM hOff hDom hFo hIdle (fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩) (B := brV (st := st) arI ad c) (G := brVS ft) rfl
    (fun _ _ _ hb hV hI => vmFaultArmS3 hAT hnd hni hnq hvfh ad c ft hw hb hV hI)

private theorem unknownFaultArmS3
    (hAT : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    {on rc : ObjRef → Bool} {σ : State Unit} (hni : Entered σ)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (num : U64) {s' : S} {a' : A} {σb : Fl4Spec.State Unit}
    (hb : (true, σb) ∈ (specBudget σ).1) (hV : VEAnyX (L := L) arI AR s' a' σb)
    (hI : FinishFactsS3 (st := st) on rc s' σb) :
    brK (st := st) (arI := arI) num s' a' ⦃ r => ∃ z ∈ (brKS num.val σb).1,
      VEAnyX (L := L) arI AR r.1 r.2 z.2 ∧ FinishFactsS3 (st := st) on rc r.1 z.2 ⦄ := by
  obtain ⟨hni', hnq', hvfh', -, -, -⟩ := budgetTrueS3 hnd hni hnq hvfh hb
  obtain ⟨V, X, XL, Z, H, Cs, Ac, Lst, D, _, J⟩ := hV
  obtain ⟨ct, hct, -⟩ := spec_exists (sched.cur_thread.spec' (L := L) s')
  have hcur := (J.1.1.curEq hct).1
  have hf : FaultCorrG (.UnknownSyscall num) (.unknownSyscallException num.bv) :=
    Or.inr (Or.inl ⟨num, rfl, rfl⟩)
  unfold brK
  rw [hct, bind_ok]
  refine WP.spec_mono (J.handleFaultFinishS3 hAT hni' hct hnq' hvfh' hf hI) ?_
  rintro r ⟨z, hz, hV'⟩
  have hnum : (BitVec.ofNat 64 num.val : BitVec 64) = num.bv := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt num.bv.isLt
  refine ⟨z, mem_bind_nd (x := (σb.curThread, σb)) rfl ?_, hV'⟩
  rw [hnum, hcur]
  exact hz

set_option maxHeartbeats 4000000 in
/-- The native unknown-syscall fault after the FaultIP write. The
extended event must select its ordinary fault branch. -/
private theorem VmEptState.unknownFaultAtOracle
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {on rc : Fl4Spec.ObjRef → Bool} {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (hM : MachPlat arI MR) (hMR : MR a σ.machineState) (hVM : ValidMachineTime σ) (hOff : OffReady σ)
    (num : U64) (hNotEnter : Fl4Spec.isVmEnterCall num.val σ = false)
    (hFpu : FpuImplDet) (hFW : FpuWriteDet)
    (hFacts : FinishFactsS3 (st := st) on rc s σ) :
    syscall.unknown_syscall_fault st arI s a num false ⦃ r => ∃ σ',
      ((), σ') ∈ (Fl4Spec.fl4CallKernelVF (Z := Unit) on rc true (.unknownSyscall num.val) σ).1 ∧
      VEAnyX (L := L) arI AR r.2.1 r.2.2 σ' ⦄ := by
  have hguard (z : Fl4Spec.State Unit) (hz : Fl4Spec.isVmEnterCall num.val z = false) :
      (Fl4Spec.fl4HandleEventVF (Z := Unit) on rc true (.unknownSyscall num.val)).run z =
        (Fl4Spec.handleEvent (Z := Unit) (.unknownSyscall num.val)).run z := by
    unfold Fl4Spec.fl4HandleEventVF
    rw [ExceptT.run_bind]
    have hread : (Fl4Spec.NonDetE.liftE (ε := Unit)
        (Fl4Spec.NonDet.gets (Fl4Spec.isVmEnterCall (Z := Unit) num.val))).run z =
          ({(.ok false, z)}, False) := by
      refine run_liftE ?_
      show ({(Fl4Spec.isVmEnterCall num.val z, z)}, False) = _
      rw [hz]
    rw [nd_bind_single hread]
    rfl
  -- The VM branch discriminator is read only at the event's entry.
  have hEv :
      (Fl4Spec.fl4HandleEventVF (Z := Unit) on rc true (.unknownSyscall num.val)).run σ =
        (Fl4Spec.withoutPreemption (do
          Fl4Spec.updateTimeStamp
          let run ← Fl4Spec.checkBudgetRestart
          Fl4Spec.NonDet.when run (brKS num.val))).run σ :=
    hguard σ hNotEnter
  obtain ⟨hO, hDom, hFo, hIdle⟩ := hFacts
  refine usf_spec (st := st) (arI := arI) s a num (P := fun r => ∃ σ',
    ((), σ') ∈ (Fl4Spec.fl4CallKernelVF (Z := Unit) on rc true (.unknownSyscall num.val) σ).1 ∧
      VEAnyX (L := L) arI AR r.1 r.2 σ') ?_
  exact J.finishFaultS3 hARI hAT hVA hnd hT hRef hDL hFpu hFW hmrt hmb hmax htu hni hnq
    hM hMR hVM hOff hDom hFo hIdle hO (B := brK (st := st) (arI := arI) num) (G := brKS num.val) hEv
    (fun _ _ _ hb hv hI => unknownFaultArmS3 hAT hnd hni hnq hvfh num hb hv hI)

private theorem validFHAtFaultIP {σ : Fl4Spec.State Unit} {x : Fl4Spec.Tcb}
    (hk : σ.kheap σ.curThread = some (.tcb x))
    (hv : ∀ y, σ.kheap σ.curThread = some (.tcb y) → Fl4Spec.validFaultHandler y.tcbFaultHandler) :
    ∀ y, (faultIPSt σ σ.curThread x).kheap σ.curThread = some (.tcb y) →
      Fl4Spec.validFaultHandler y.tcbFaultHandler := by
  intro y hy
  simp only [faultIPSt, Notif.updK, Function.update_self, Option.some.injEq,
    Fl4Spec.KernelObject.tcb.injEq] at hy
  subst y
  exact hv x hk

/-- FaultIP changes only the current thread's saved register image. -/
private theorem faultIPFinishS3
    {s0 : S} {x : Tcb} {W : XVs}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (J0 : VmEptState (L := L) arI V X XL AR (Z.mv Z.G W) H Cs Ac Lst D s0 a (faultIPSt σ σ.curThread x))
    (hk : σ.kheap σ.curThread = some (.tcb x)) (hni : Entered σ)
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hIdle : IdleVt σ) :
    FinishFactsS3 (st := st) (v3OnCore st s) (v3RemCur st s) s0 (faultIPSt σ σ.curThread x) := by
  refine ⟨J.1.1.vmOrcOfEntry J0.1.1 ?_, domListOK_of_dlV (σ := σ) (σ' := faultIPSt σ σ.curThread x) rfl hDom, ?_, ?_⟩
  · intro t y hy _
    by_cases e : t = σ.curThread
    · subst t
      exact ⟨x, hk⟩
    · exact ⟨y, by simpa only [faultIPSt, Notif.updK, Function.update_of_ne e] using hy⟩
  · intro o ho
    obtain ⟨y, hy⟩ := hFo o ho
    by_cases e : o = σ.curThread
    · subst o
      exact ⟨Notif.setReg x .faultIP (x.tcbArch.tcbContext.userRegs .nextIP - 2),
        by simp only [faultIPSt, Notif.updK, Function.update_self]⟩
    · exact ⟨y, by simpa only [faultIPSt, Notif.updK, Function.update_of_ne e] using hy⟩
  · obtain ⟨y, hy, hv⟩ := hIdle
    exact ⟨y, by simpa only [faultIPSt, Notif.updK, Function.update_of_ne hni.1.symm] using hy, hv⟩

set_option maxHeartbeats 4000000 in
/-- The trapped syscall uses the oracle at the concrete entry and
carries the actual post-FaultIP and budget states through the fault finish.
[J] The current thread, fault handler, time, queues and finish invariants.
[P] The existing entry and machine agreements. [S] The Stage 2 event guards. -/
theorem VmEptState.trapSyscallEntryS3
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hFpu : FpuImplDet) (hFW : FpuWriteDet)
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hIdle : IdleVt σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (hM : MachPlat arI MR) (hMR : MR a σ.machineState) (hVM : ValidMachineTime σ) (hOff : OffReady σ)
    (v : U64) (hv : v.val < 256):
    syscall.handle_trap_syscall st arI s a v ⦃ r => ∃ ev σ',
      KEvSpec (.trap v) true ev ∧ FaultIpOutVF (v3OnCore st s) (v3RemCur st s) ev σ σ' ∧ VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ := by
  have hct := cur_thread_eq (L := L) s
  generalize L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) = ct at hct
  obtain ⟨x, hk, -, V', J0⟩ := J.faultIPEntry hct
  generalize hs : L.wr s (Endp.regA ct layout.reg.FAULT_IP)
    (core.num.U64.wrapping_sub (L.mem s (Endp.regA ct layout.reg.NEXT_IP)) 2#u64) = s0 at J0
  let σ0 := faultIPSt σ σ.curThread x
  have hF : ((), σ0) ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1 := by
    rw [fl4SyscallFaultIP_eq hk]
    exact Set.mem_singleton _
  have hf0 := validFHAtFaultIP hk hvfh
  obtain ⟨hO0, hDom0, hFo0, hIdle0⟩ := faultIPFinishS3 J J0 hk hni hDom hFo hIdle
  have hoff := SInvR.G4.offReady_faultIPSt (t := σ.curThread) (x := x) hOff
  unfold syscall.handle_trap_syscall
  rw [hct, bind_ok]
  refine WP.spec_bind (Endp.obj.Tcb.reg.spec s ct layout.reg.NEXT_IP) ?_
  rintro nx rfl
  simp only [lift, bind_ok]
  refine WP.spec_bind (Endp.obj.Tcb.set_reg.spec s ct layout.reg.FAULT_IP _) ?_
  rintro s1 rfl
  rw [hs]
  obtain ⟨fl, hfl, -⟩ := spec_exists (Fl4Proofs.P0.obj.Tcb.flags.p0 st ct s0 L.total)
  rw [hfl, bind_ok]
  by_cases htr : (fl &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true
  · rw [if_pos htr, shl_eq v 3#i32 (by decide) (by decide), bind_ok]
    try simp only [lift, bind_ok]
    generalize hcd : ((⟨v.bv <<< (3#i32 : I32).toNat⟩ : U64) ||| 2#u64) = code
    have hcode : code.val < 2 ^ 28 := by
      rw [← hcd, UScalar.val_or]
      exact Nat.or_lt_two_pow (shl3_lt v hv) (by decide)
    have hU : UserHw 13#u64 code := ⟨by decide, hcode⟩
    have hev : KEvSpec (.trap v) true (.userLevelFault (13#u64 : U64).bv code.bv) := KEvSpec.trapF _ _ _
    refine WP.spec_mono (J0.userExceptionAtOracle hARI hAT hVA hnd hT hRef hDL hmrt hmb hmax htu
      hFpu hFW hDom0 hFo0 hIdle0 hni hnq hf0 hM hMR hVM hoff hO0 _ _ hU) ?_
    rintro r ⟨σ', hmem, hV⟩
    exact ⟨_, σ', hev, ⟨((), σ0), hF, hmem⟩, hV⟩
  · rw [if_neg htr]
    refine WP.spec_bind (Endp.obj.Tcb.reg.spec s0 ct layout.reg.RAX) ?_
    rintro eax -
    rw [shl_eq v 24#i32 (by decide) (by decide), bind_ok]
    try simp only [lift, bind_ok]
    generalize hnm : ((⟨v.bv <<< (24#i32 : I32).toNat⟩ : U64) ||| (eax &&& 16777215#u64)) = num
    have hnum : num.val < 2 ^ 32 := by
      rw [← hnm, UScalar.val_or]
      refine Nat.or_lt_two_pow (shl24_lt v hv) ?_
      rw [UScalar.val_and]
      exact lt_of_le_of_lt Nat.and_le_right (by decide)
    have hne : num.val ≠ Fl4Spec.fl4SysVMEnterNum := by
      unfold Fl4Spec.fl4SysVMEnterNum
      omega
    have hnx : Fl4Spec.isVmEnterCall num.val σ0 = false := by
      unfold Fl4Spec.isVmEnterCall
      simp [hne]
    have hev : KEvSpec (.trap v) true (.unknownSyscall num.val) := KEvSpec.trapU _ _
    rw [handle_unknown_syscall_pos s0 a num hnum]
    refine WP.spec_bind (J0.unknownFaultAtOracle hARI hAT hVA hnd hT hRef hDL hmrt hmb hmax htu
      hni hnq hf0 hM hMR hVM hoff num hnx hFpu hFW ⟨hO0, hDom0, hFo0, hIdle0⟩) ?_
    rintro ⟨b, sf, af⟩ ⟨σ', hmem, hV⟩
    exact (WP.spec_ok _).2 ⟨_, σ', hev, ⟨((), σ0), hF, hmem⟩, hV⟩

set_option maxHeartbeats 4000000 in
/-- The ordinary unknown syscall uses the oracle at the concrete entry and
carries the actual post-FaultIP and budget states through the fault finish.
[J] The current thread, fault handler, time, queues and finish invariants.
[P] The existing entry and machine agreements. [S] The Stage 2 event guards. -/
theorem VmEptState.unknownSyscallEntryS3
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hFpu : FpuImplDet) (hFW : FpuWriteDet)
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hIdle : IdleVt σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (hM : MachPlat arI MR) (hMR : MR a σ.machineState) (hVM : ValidMachineTime σ) (hOff : OffReady σ)
    (n : I64) (hU : UnkSys (L := L) n s) (hD : NoDbgSys (L := L) arI n s a)
    (hSX : P1.StoreExt st) (hFF : P1.FastFaultOK (L := L) arI s a n)
    (hNotEnter : ∀ x ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1,
      Fl4Spec.isVmEnterCall (IScalar.hcast .U64 n).val x.2 = false):
    syscall.handle_syscall st arI s a n ⦃ r => ∃ ev σ',
      KEvSpec (.sysU n) true ev ∧ FaultIpOutVF (v3OnCore st s) (v3RemCur st s) ev σ σ' ∧ VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ := by
  rw [handle_syscall_unk_eq hAT hSX hFF hU]
  have hct := cur_thread_eq (L := L) s
  generalize L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) = ct at hct
  obtain ⟨x, hk, hcur, V', J0⟩ := J.faultIPEntry hct
  let val := core.num.U64.wrapping_sub (L.mem s (Endp.regA ct layout.reg.NEXT_IP)) 2#u64
  generalize hs : L.wr s (Endp.regA ct layout.reg.FAULT_IP) val = s0 at J0
  let σ0 := faultIPSt σ σ.curThread x
  have hF : ((), σ0) ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1 := by
    rw [fl4SyscallFaultIP_eq hk]
    exact Set.mem_singleton _
  have hf0 := validFHAtFaultIP hk hvfh
  obtain ⟨hO0, hDom0, hFo0, hIdle0⟩ := faultIPFinishS3 J J0 hk hni hDom hFo hIdle
  have hoff := SInvR.G4.offReady_faultIPSt (t := σ.curThread) (x := x) hOff
  let num := IScalar.hcast .U64 n
  have hev : KEvSpec (.sysU n) true (.unknownSyscall num.val) := KEvSpec.sysU _ _
  have hNot : Fl4Spec.isVmEnterCall num.val σ0 = false := hNotEnter ((), σ0) hF
  have hUnknown := J0.unknownFaultAtOracle hARI hAT hVA hnd hT hRef hDL hmrt hmb hmax htu
    hni hnq hf0 hM hMR hVM hoff num hNot hFpu hFW ⟨hO0, hDom0, hFo0, hIdle0⟩
  unfold syscall.handle_syscall_general
  refine WP.spec_bind (Pₘ := fun r : Bool × S × A => ∃ σ', FaultIpOutVF (v3OnCore st s) (v3RemCur st s) (.unknownSyscall num.val) σ σ' ∧
    VEAnyX (L := L) arI AR r.2.1 r.2.2 σ') ?_ ?_
  · have hUSF : syscall.unknown_syscall_fault st arI s0 a num false ⦃ r => ∃ σ',
        FaultIpOutVF (v3OnCore st s) (v3RemCur st s) (.unknownSyscall num.val) σ σ' ∧ VEAnyX (L := L) arI AR r.2.1 r.2.2 σ' ⦄ :=
      WP.spec_mono hUnknown fun _ ⟨σ', hmem, hVE⟩ => ⟨σ', ⟨((), σ0), hF, hmem⟩, hVE⟩
    unfold syscall.syscall
    rw [hct, bind_ok]
    refine WP.spec_bind (Endp.obj.Tcb.reg.spec s ct layout.reg.NEXT_IP) ?_
    rintro nx rfl
    simp only [lift, bind_ok]
    refine WP.spec_bind (Endp.obj.Tcb.set_reg.spec s ct layout.reg.FAULT_IP _) ?_
    rintro s1 rfl
    rw [hs]
    obtain ⟨fl, hfl, -⟩ := spec_exists (Fl4Proofs.P0.obj.Tcb.flags.p0 st ct s0 L.total)
    rw [hfl, bind_ok]
    try simp only [lift, bind_ok]
    by_cases htr : (fl &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true
    · rw [if_pos htr]
      exact hUSF
    rw [if_neg htr]
    have hrange : n < fl4_abi.syscall.SYSCALL_MIN ∨ n > fl4_abi.syscall.SYSCALL_MAX := by
      rcases hU with hu | hu | hu
      · exact Or.inl hu
      · exact Or.inr hu
      · exfalso
        have h0 := hu ct val hct
        rw [hs, hfl, WP.spec_ok] at h0
        exact h0 (by by_contra hne; exact htr (bne_iff_ne.2 hne))
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, dv⟩ := hD
    have hv : n = fl4_abi.syscall.SysVMEnter → arI.virtualization a = ok 0#u64 ∨
        ∀ t, sched.cur_thread st s0 = ok t → vcpu.bound st s0 t = ok 0#u64 := fun hn => by
      rcases dv hn with e | e
      · exact Or.inl e
      · refine Or.inr fun t ht => ?_
        have e' : σ0.curThread = t.bv := (J0.1.1.curEq ht).1
        have ect : t = ct := VirtSanEq.u64_ext (e'.symm.trans hcur)
        subst t
        simpa only [hs] using e ct val hct
    have hNd := handle_unknown_syscall_nd arI hAT s0 a n false d1 d2 d3 d4 d5 d6 d7 d8 d9 hv
    rcases hrange with hlo | hhi
    · rw [if_pos hlo, hNd]
      exact hUSF
    · by_cases hlo : n < fl4_abi.syscall.SYSCALL_MIN
      · rw [if_pos hlo, hNd]
        exact hUSF
      · rw [if_neg hlo, if_pos hhi, hNd]
        exact hUSF
  · rintro ⟨b, sf, af⟩ ⟨σ', hmem, hVE⟩
    exact (WP.spec_ok _).2 ⟨_, σ', hev, hmem, hVE⟩


end

end Fl4Proofs.P3
