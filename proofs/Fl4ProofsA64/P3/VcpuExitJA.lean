import Fl4ProofsA64.P3.VcpuTimestampA

/-! # AArch64 P3 VCPU Guest Exits (`vcpu_run_exit_jA`, `vcpu_run_vppi_jA`) -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched
open Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

private theorem runVcpuA_eq (t : U64) : runVcpuA t = wa t 3672#u64 := rfl

private theorem fl4HandleVcpuRunExit_nonvppiA {σ σ1 σ2 : State Unit} {ct : ObjRef}
    {stopSpec : RunStop} {w1 w2 w3 : Word}
    (hne_vppi : stopSpec ≠ .vppi)
    (hsp_ts : updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False))
    (hct1 : σ1.curThread = ct)
    (hsp_cr : fl4CompleteRun (Z := Unit) ct stopSpec w1 w2 w3 σ1 = ({((), σ2)}, False))
    (hcb_sp : checkBudget (Z := Unit) σ2 = ({(true, σ2)}, False)) :
    fl4HandleVcpuRunExit (Z := Unit) ⟨stopSpec, w1, w2, w3⟩ σ = ({((), σ2)}, False) := by
  unfold fl4HandleVcpuRunExit
  rw [nd_bind_oneSc hsp_ts, nd_bind_oneSc (m := NonDet.gets _) rfl, hct1]
  rw [nd_bind_oneSc (by unfold NonDet.when; rw [if_neg hne_vppi]; rfl)]
  rw [nd_bind_oneSc hsp_cr, nd_bind_oneSc hcb_sp]; rfl

private theorem spec_let_triple_okA {α β γ δ : Type} {a : α} {b : β} {c : γ}
    {f : β → γ → δ} {P : δ → Prop} (h : P (f b c)) :
    (let (_, x, y) := (a, b, c); ok (f x y)) ⦃ P ⦄ := (WP.spec_ok (f b c)).2 h

private theorem vppi_when_eqA (ct : ObjRef) (irq : Word) (σ1 : State Unit) :
    (do let vcOpt ← getRunVcpu (Z := Unit) ct
        match vcOpt with
        | some vc => NonDet.when (irq = 27) do
            let v ← getVcpu vc
            let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true
            setVcpu vc { v with vcpuVppiMasked := mk }
        | none => pure ()
        doMachineOp (maskInterrupt true (ucast irqLen irq))) σ1 =
    ((do let vcOpt ← getRunVcpu (Z := Unit) ct
         match vcOpt with
         | some vc => NonDet.when (irq = 27) do
             let v ← getVcpu vc
             let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true
             setVcpu vc { v with vcpuVppiMasked := mk }
         | none => pure ()) >>= fun _ => doMachineOp (maskInterrupt true (ucast irqLen irq))) σ1 := by
  rw [nd_bind_assocSc]
  apply congrFun; apply congrArg (Bind.bind (getRunVcpu ct)); funext vcOpt
  cases vcOpt with
  | some vc => rfl
  | none => funext s; rw [nd_bind_oneSc (m := pure ()) rfl]

private theorem fl4HandleVcpuRunExit_vppiA {σ σ1 σ2 σ3 : State Unit} {ct : ObjRef}
    {irq : Word}
    (hsp_ts : updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False))
    (hct1 : σ1.curThread = ct)
    (hsp_vp : (do let vcOpt ← getRunVcpu (Z := Unit) ct
                  match vcOpt with
                  | some vc => NonDet.when (irq = 27) do
                      let v ← getVcpu vc
                      let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true
                      setVcpu vc { v with vcpuVppiMasked := mk }
                  | none => pure ()) σ1 = ({((), σ2)}, False))
    (hsp_cr : fl4CompleteRun (Z := Unit) ct .vppi irq 0 0
        { σ2 with machineState := { σ2.machineState with
            irqMasks := Function.update σ2.machineState.irqMasks (ucast irqLen irq) true } } = ({((), σ3)}, False))
    (hcb_sp : checkBudget (Z := Unit) σ3 = ({(true, σ3)}, False)) :
    fl4HandleVcpuRunExit (Z := Unit) ⟨.vppi, irq, 0, 0⟩ σ = ({((), σ3)}, False) := by
  unfold fl4HandleVcpuRunExit
  rw [nd_bind_oneSc hsp_ts, nd_bind_oneSc (m := NonDet.gets _) rfl, hct1]
  rw [nd_bind_oneSc (by
    rw [NonDet.when, if_pos rfl]
    exact (vppi_when_eqA ct irq σ1).trans (by rw [nd_bind_oneSc hsp_vp, maskInterrupt_stateA]))]
  rw [nd_bind_oneSc hsp_cr, nd_bind_oneSc hcb_sp]; rfl

section run_exits
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

set_option maxHeartbeats 200000 in
/-- **Guest-exit refinement (non-VPPI, pre-`syscall.finish`)**: the pre-`syscall.finish` body of
`syscall.handle_vcpu_run_exit` refines `fl4HandleVcpuRunExit ⟨stopSpec, w1.bv, w2.bv, w3.bv⟩`
for any `stopSpec ≠ .vppi`. -/
theorem vcpu_run_exit_jA {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    {Clock : A → MachineState → Prop}
    (hNow : NowAgreeA ar Clock) (hNowAR : ∀ a0 h, AR a0 h → ar.now a0 ⦃ r => AR r.2 h ⦄)
    (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1)
    (hNowEq : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hU : UbFootDisjA Z OS Ub) (hLD : TcbLinkDisjA Z (L.ksb s))
    (hUbUser : ∀ q ∈ Ub, inUserFrame (specPtr q) σ)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hExt : ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b)
    (hSw : ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
      b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hksTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ o : U64, o.val < ksSizeA → wa t K ≠ wa (L.ksb s) o)
    (hSlotTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ y, SlotWA Z.th y → wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    (hOS_tcb : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) → ∀ y ∈ OS,
      wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    (hClkDisj : ∀ q, (q = L.nodeA s layout.node.CUR_TIME ∨ q = L.nodeA s layout.node.CONSUMED) →
      (∀ y, SlotWA Z.th y → q ≠ y ∧ q ≠ wa y 8#u64 ∧ q ≠ wa y 16#u64 ∧ q ≠ wa y 24#u64) ∧
      (∀ y ∈ OS, q ≠ y ∧ q ≠ wa y 8#u64 ∧ q ≠ wa y 16#u64 ∧ q ≠ wa y 24#u64) ∧
      (∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → q ≠ wa t o) ∧
      (∀ c ∈ Z.C, ∀ o : U64, o.val < 4096 → q ≠ wa c o) ∧
      (¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) q) ∧
      (¬ ExtFootE Z.X Z.Y Z.T2 q) ∧
      (q ≠ wa (L.ksb s) 8#u64 ∧ q ≠ wa (L.ksb s) 16#u64) ∧
      (∀ i : U64, i.val < 5376 → q ≠ irqWordA (L.ksb s) i))
    (hBufNotS2 : ∀ p sz r d mp asid va,
      capAtA (L.mem s) (sbWordA (L.curW s)) ≠ .Frame p sz r d mp true asid va)
    (hRunSched : L.mem s (runVcpuA (L.curW s)) ≠ 0#u64 →
      L.mem s (scA (L.curW s)) ≠ 0#u64 ∧ L.rmax s (L.mem s (scA (L.curW s))) ≠ 0#u64 ∧
      (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧
      specPtr (L.curW s) ∉ σ.releaseQueue ∧
      Aligned (maxA (L.mem s (scA (L.curW s)))) ∧ stA (L.curW s) ≠ maxA (L.mem s (scA (L.curW s))))
    (hNotRel : specPtr (L.curW s) ∉ σ.releaseQueue)
    (hSlotSt : ∀ y, SlotWA Z.th y → stA (L.curW s) ≠ y ∧ stA (L.curW s) ≠ wa y 8#u64 ∧
      stA (L.curW s) ≠ wa y 16#u64 ∧ stA (L.curW s) ≠ wa y 24#u64)
    (hOS_st : ∀ y ∈ OS, stA (L.curW s) ≠ y ∧ stA (L.curW s) ≠ wa y 8#u64 ∧
      stA (L.curW s) ≠ wa y 16#u64 ∧ stA (L.curW s) ≠ wa y 24#u64)
    (hKs_st : ∀ o : U64, o.val < ksSizeA → stA (L.curW s) ≠ wa (L.ksb s) o)
    (hSc_st : ∀ c ∈ Z.C, stA (L.curW s) ≠ wa c 24#u64 ∧ stA (L.curW s) ≠ wa c 72#u64)
    (hVs_st : ¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) (stA (L.curW s)))
    (hExt_st : ¬ ExtFootE Z.X Z.Y Z.T2 (stA (L.curW s)))
    -- Budget check assumptions (for `check_budget_sufficientJ` after `complete_run`)
    (hScPost : ∀ (s2 : S) (a2 : A) (hw2 : HwRootA) (σ2 : State Unit),
      VcpuXferStateA (L := L) AR { Z with hw := hw2 } OS Ub m a2 s2 σ2 →
      ScStateRelA st Z.C m s2 σ2 ∧
      (∃ x n, σ2.kheap (scNameA m (L.cscW s2)) = some (.schedContext x n) ∧ scActive x = true) ∧
      sporadic.min_budget ar a2 ⦃ mb => mb.bv = MIN_BUDGET ⦄ ∧
      getScRefillSufficient (Z := Unit) σ2.curSc σ2.consumedTime σ2 = ({(true, σ2)}, False))
    {stop : U64} {stopSpec : RunStop} (hstop : stop.bv = stopSpec.word) (hne_vppi : stopSpec ≠ .vppi)
    (w1 w2 w3 : U64) :
    (do
      let (s1, a1) ← sched.update_timestamp st ar s a
      let ct ← sched.cur_thread st s1
      let (s2, a2) ← vcpu.complete_run st ar s1 a1 ct stop w1 w2 w3
      let (_, s3, a3) ← sched.check_budget st ar s2 a2
      ok (s3, a3)) ⦃ res =>
      ∃ hw' σ',
        fl4HandleVcpuRunExit (Z := Unit) ⟨stopSpec, w1.bv, w2.bv, w3.bv⟩ σ = ({((), σ')}, False) ∧
        VcpuXferStateA (L := L) AR { Z with hw := hw' } OS Ub m res.2 res.1 σ' ⦄ := by
  refine WP.spec_bind (X.update_timestamp hNow hNowAR hClock hnd hNowEq hCs hcpu hfa hsub hClkDisj) ?_
  rintro ⟨s1, a1⟩ ⟨σ1, hsp_ts, hσ1_eq, X1, -, hksb1, hcpu1, hpres1, hmem1⟩
  have hcur_eq : L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_THREAD) = L.curW s := by
    rw [hcpu1, nodeAt_ksb hksb1]
    have hal_ct : Aligned (L.nodeA s layout.node.CUR_THREAD) := X.vcpu.place.node_al (L.cpu s) layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide)
    have hfit := X.j.1.ksFit
    have hct0 : layout.node.CUR_THREAD.val = 0 := by unfold layout.node.CUR_THREAD; rfl
    have hne_c : ∀ k : U64, k.val < 128 → k ≠ layout.node.CUR_THREAD → L.nodeA s layout.node.CUR_THREAD ≠ L.nodeA s k := fun k hk hne e => by
      have hv := congrArg UScalar.val e; unfold LawfulStore.nodeA at hv
      rw [nodeAt_valA, nodeAt_valA, hct0, Nat.mod_eq_of_lt (by unfold ksSizeA at hfit; omega),
          Nat.mod_eq_of_lt (by unfold ksSizeA at hfit; omega)] at hv
      exact hne (UScalar.eq_of_val_eq (by rw [hct0]; omega))
    exact hmem1 _ hal_ct (hne_c layout.node.CUR_TIME (by unfold layout.node.CUR_TIME; decide) (by unfold layout.node.CUR_TIME layout.node.CUR_THREAD; decide))
      (hne_c layout.node.CONSUMED (by unfold layout.node.CONSUMED; decide) (by unfold layout.node.CONSUMED layout.node.CUR_THREAD; decide))
  refine WP.spec_bind (sched.cur_thread.spec s1) ?_
  rintro _ rfl; rw [hcur_eq]
  set ct := L.curW s
  have hct : ct ∈ Z.T := X.j.1.curT (L.cpu s) X.j.1.sch.cpuCs
  have hfa1 : ∀ q, FootA (L := L) Z s1 q → Aligned q := fun q hq => hfa q (footA_of_ksb_cpuA hksb1 hcpu1 hq)
  have hsb_os : sbWordA ct ∈ OS :=
    hsub _ ⟨ct, Or.inr ⟨(X.j.1.thT ct).2 hct, 2, by unfold tcbSlotsA; decide, (bufSlot_eqA ct).symm⟩⟩
  have hBuf1 : ∀ p sz r d mp asid va, capAtA (L.mem s1) (sbWordA ct) ≠ .Frame p sz r d mp true asid va := by
    have he : capAtA (L.mem s1) (sbWordA ct) = capAtA (L.mem s) (sbWordA ct) := by
      unfold capAtA; rw [(hpres1.os _ hsb_os).1, (hpres1.os _ hsb_os).2.1]
    rw [he]; exact hBufNotS2
  have hRun1 : L.mem s1 (runVcpuA ct) ≠ 0#u64 →
      L.mem s1 (scA ct) ≠ 0#u64 ∧ L.rmax s1 (L.mem s1 (scA ct)) ≠ 0#u64 ∧
      (L.mem s1 (inqA ct) &&& sched.Q_RELEASE) = 0#u64 ∧
      specPtr ct ∉ σ1.releaseQueue ∧
      Aligned (maxA (L.mem s1 (scA ct))) ∧ stA ct ≠ maxA (L.mem s1 (scA ct)) := fun hnz => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hRunSched (hpres1.run_mon ct hct hnz)
    rw [(hpres1.tcb_meta ct hct).2, (hpres1.tcb_meta ct hct).1]
    have hscC := X.j.1.rest.scMem ct hct h1
    refine ⟨h1, ?_, h3, by rw [hσ1_eq]; exact h4, h5, h6⟩
    show L.mem s1 (maxA (L.mem s (scA ct))) ≠ 0#u64; rw [hpres1.sc_max _ hscC]; exact h2
  refine WP.spec_bind (complete_run_refinesA X1 hP hAK hVR hU (by rw [hksb1]; exact hLD)
    (fun q hq => hpres1.user_frame _ (hUbUser q hq)) hCs (hcpu1 ▸ hcpu) hExt hSw hfa1 hsub
    (fun c hc => X1.j.1.idleT c hc) (by rw [hksb1]; exact hksTcb) hSlotTcb hOS_tcb hct hBuf1 hRun1
    (by rw [hσ1_eq]; exact hNotRel) hSlotSt hOS_st (by rw [hksb1]; exact hKs_st) hSc_st
    (by rw [hksb1]; exact hVs_st) hExt_st hstop w1 w2 w3) ?_
  rintro ⟨s2, a2⟩ ⟨hw2, σ2, hsp_cr, X2, -, -, -, -, -, -, -⟩
  obtain ⟨hSc2, ⟨xsc, nsc, hks2, hact2⟩, hmb2, hsuf2⟩ := hScPost s2 a2 hw2 σ2 X2
  refine WP.spec_bind (check_budget_sufficientJ (AR := AR) a2 X2.j.1 hSc2 hks2 hact2 hmb2 hnd hsuf2) ?_
  rintro ⟨b, s3, a3⟩ ⟨heq3, hcb_sp⟩
  have hs3 : s3 = s2 := congrArg (fun t => t.2.1) heq3
  have ha3 : a3 = a2 := congrArg (fun t => t.2.2) heq3
  rw [hs3, ha3]
  exact spec_let_triple_okA (a := b) (f := Prod.mk) ⟨hw2, σ2, fl4HandleVcpuRunExit_nonvppiA hne_vppi hsp_ts
    (by rw [hσ1_eq]; exact X.j.1.sch.cur.symm.trans (by rw [X.j.1.sch.core]; exact X.j.1.sch.curOfW _ X.j.1.sch.cpuCs)) hsp_cr hcb_sp, X2⟩

set_option maxHeartbeats 200000 in
/-- **Guest-exit refinement (VPPI, pre-`syscall.finish`)**: the pre-`syscall.finish` body of
`syscall.handle_vcpu_run_vppi` refines `fl4HandleVcpuRunExit ⟨.vppi, irq_id.bv, 0, 0⟩`. -/
theorem vcpu_run_vppi_jA {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    {Clock : A → MachineState → Prop}
    (hNow : NowAgreeA ar Clock) (hNowAR : ∀ a0 h, AR a0 h → ar.now a0 ⦃ r => AR r.2 h ⦄)
    (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1)
    (hNowEq : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hU : UbFootDisjA Z OS Ub) (hLD : TcbLinkDisjA Z (L.ksb s))
    (hUbUser : ∀ q ∈ Ub, inUserFrame (specPtr q) σ)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hExt : ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b)
    (hSw : ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
      b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hksTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ o : U64, o.val < ksSizeA → wa t K ≠ wa (L.ksb s) o)
    (hSlotTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ y, SlotWA Z.th y → wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    (hOS_tcb : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) → ∀ y ∈ OS,
      wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    (hClkDisj : ∀ q, (q = L.nodeA s layout.node.CUR_TIME ∨ q = L.nodeA s layout.node.CONSUMED) →
      (∀ y, SlotWA Z.th y → q ≠ y ∧ q ≠ wa y 8#u64 ∧ q ≠ wa y 16#u64 ∧ q ≠ wa y 24#u64) ∧
      (∀ y ∈ OS, q ≠ y ∧ q ≠ wa y 8#u64 ∧ q ≠ wa y 16#u64 ∧ q ≠ wa y 24#u64) ∧
      (∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → q ≠ wa t o) ∧
      (∀ c ∈ Z.C, ∀ o : U64, o.val < 4096 → q ≠ wa c o) ∧
      (¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) q) ∧
      (¬ ExtFootE Z.X Z.Y Z.T2 q) ∧
      (q ≠ wa (L.ksb s) 8#u64 ∧ q ≠ wa (L.ksb s) 16#u64) ∧
      (∀ i : U64, i.val < 5376 → q ≠ irqWordA (L.ksb s) i))
    (hBufNotS2 : ∀ p sz r d mp asid va,
      capAtA (L.mem s) (sbWordA (L.curW s)) ≠ .Frame p sz r d mp true asid va)
    (hRunSched : L.mem s (runVcpuA (L.curW s)) ≠ 0#u64 →
      L.mem s (scA (L.curW s)) ≠ 0#u64 ∧ L.rmax s (L.mem s (scA (L.curW s))) ≠ 0#u64 ∧
      (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧
      specPtr (L.curW s) ∉ σ.releaseQueue ∧
      Aligned (maxA (L.mem s (scA (L.curW s)))) ∧ stA (L.curW s) ≠ maxA (L.mem s (scA (L.curW s))))
    (hNotRel : specPtr (L.curW s) ∉ σ.releaseQueue)
    (hSlotSt : ∀ y, SlotWA Z.th y → stA (L.curW s) ≠ y ∧ stA (L.curW s) ≠ wa y 8#u64 ∧
      stA (L.curW s) ≠ wa y 16#u64 ∧ stA (L.curW s) ≠ wa y 24#u64)
    (hOS_st : ∀ y ∈ OS, stA (L.curW s) ≠ y ∧ stA (L.curW s) ≠ wa y 8#u64 ∧
      stA (L.curW s) ≠ wa y 16#u64 ∧ stA (L.curW s) ≠ wa y 24#u64)
    (hKs_st : ∀ o : U64, o.val < ksSizeA → stA (L.curW s) ≠ wa (L.ksb s) o)
    (hSc_st : ∀ c ∈ Z.C, stA (L.curW s) ≠ wa c 24#u64 ∧ stA (L.curW s) ≠ wa c 72#u64)
    (hVs_st : ¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) (stA (L.curW s)))
    (hExt_st : ¬ ExtFootE Z.X Z.Y Z.T2 (stA (L.curW s)))
    (hScPost : ∀ (s3 : S) (a3 : A) (hw3 : HwRootA) (σ3 : State Unit),
      VcpuXferStateA (L := L) AR { Z with hw := hw3 } OS Ub m a3 s3 σ3 →
      ScStateRelA st Z.C m s3 σ3 ∧
      (∃ x n, σ3.kheap (scNameA m (L.cscW s3)) = some (.schedContext x n) ∧ scActive x = true) ∧
      sporadic.min_budget ar a3 ⦃ mb => mb.bv = MIN_BUDGET ⦄ ∧
      getScRefillSufficient (Z := Unit) σ3.curSc σ3.consumedTime σ3 = ({(true, σ3)}, False))
    (irq_id : U64) :
    (do
      let (s1, a1) ← sched.update_timestamp st ar s a
      let ct ← sched.cur_thread st s1
      let i ← layout.tcb.RUN_VCPU
      let i1 ← lift (wa ct i)
      let v ← st.read s1 i1
      let s2 ← if v != 0#u64 then
        if irq_id = layout.irq.TIMER_ID then do
          let i2 ← lift (wa v vcpu.VPPI_MASKED)
          let masked ← st.read s1 i2
          let i3 ← lift (wa v vcpu.VPPI_MASKED)
          let i4 ← lift (masked ||| 1#u64)
          st.write s1 i3 i4
        else ok s1
      else ok s1
      let i2 ← st.cur_cpu s2
      let i3 ← layout.irq.of irq_id i2
      let a2 ← ar.mask_irq a1 i3 true
      let (s3, a3) ← vcpu.complete_run st ar s2 a2 ct fl4_abi.consts.vcpu_run_stop.VPPI irq_id 0#u64 0#u64
      let (_, s4, a4) ← sched.check_budget st ar s3 a3
      ok (s4, a4)) ⦃ res =>
      ∃ hw' σ',
        fl4HandleVcpuRunExit (Z := Unit) ⟨.vppi, irq_id.bv, 0, 0⟩ σ = ({((), σ')}, False) ∧
        VcpuXferStateA (L := L) AR { Z with hw := hw' } OS Ub m res.2 res.1 σ' ⦄ := by
  refine WP.spec_bind (X.update_timestamp hNow hNowAR hClock hnd hNowEq hCs hcpu hfa hsub hClkDisj) ?_
  rintro ⟨s1, a1⟩ ⟨σ1, hsp_ts, hσ1_eq, X1, -, hksb1, hcpu1, hpres1, hmem1⟩
  have hcur_eq : L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_THREAD) = L.curW s := by
    rw [hcpu1, nodeAt_ksb hksb1]
    have hal_ct : Aligned (L.nodeA s layout.node.CUR_THREAD) := X.vcpu.place.node_al (L.cpu s) layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide)
    have hfit := X.j.1.ksFit
    have hct0 : layout.node.CUR_THREAD.val = 0 := by unfold layout.node.CUR_THREAD; rfl
    have hne_c : ∀ k : U64, k.val < 128 → k ≠ layout.node.CUR_THREAD → L.nodeA s layout.node.CUR_THREAD ≠ L.nodeA s k := fun k hk hne e => by
      have hv := congrArg UScalar.val e; unfold LawfulStore.nodeA at hv
      rw [nodeAt_valA, nodeAt_valA, hct0, Nat.mod_eq_of_lt (by unfold ksSizeA at hfit; omega),
          Nat.mod_eq_of_lt (by unfold ksSizeA at hfit; omega)] at hv
      exact hne (UScalar.eq_of_val_eq (by rw [hct0]; omega))
    exact hmem1 _ hal_ct (hne_c layout.node.CUR_TIME (by unfold layout.node.CUR_TIME; decide) (by unfold layout.node.CUR_TIME layout.node.CUR_THREAD; decide))
      (hne_c layout.node.CONSUMED (by unfold layout.node.CONSUMED; decide) (by unfold layout.node.CONSUMED layout.node.CUR_THREAD; decide))
  refine WP.spec_bind (sched.cur_thread.spec s1) ?_
  rintro _ rfl
  rw [hcur_eq, layout_tcb_run_vcpu_eqA, bind_ok, lift_ok, bind_ok, ← runVcpuA_eq, L.read_eq, bind_ok]
  set ct := L.curW s
  have hct : ct ∈ Z.T := X.j.1.curT (L.cpu s) X.j.1.sch.cpuCs
  have hfa1 : ∀ q, FootA (L := L) Z s1 q → Aligned q := fun q hq => hfa q (footA_of_ksb_cpuA hksb1 hcpu1 hq)
  obtain ⟨xct1, hkc1, -, hrv1_c⟩ := X1.vcpu.core.tcb ct hct
  -- Optional VPPI_MASKED |= 1 step
  have hVppiStep : (if L.mem s1 (runVcpuA ct) != 0#u64 then
        if irq_id = layout.irq.TIMER_ID then do
          let i2 ← lift (wa (L.mem s1 (runVcpuA ct)) vcpu.VPPI_MASKED)
          let masked ← st.read s1 i2
          let i3 ← lift (wa (L.mem s1 (runVcpuA ct)) vcpu.VPPI_MASKED)
          let i4 ← lift (masked ||| 1#u64)
          st.write s1 i3 i4
        else ok s1
      else ok s1) ⦃ s2 =>
      ∃ σ2,
        (do let vcOpt ← getRunVcpu (Z := Unit) (specPtr ct)
            match vcOpt with
            | some vc => NonDet.when (irq_id.bv = 27) do
                let v ← getVcpu vc
                let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true
                setVcpu vc { v with vcpuVppiMasked := mk }
            | none => pure ()) σ1 = ({((), σ2)}, False) ∧
        VcpuXferStateA (L := L) AR Z OS Ub m a1 s2 σ2 ∧
        L.ksb s2 = L.ksb s ∧ L.cpu s2 = L.cpu s ∧
        σ2.releaseQueue = σ.releaseQueue ∧
        VcpuRunPresA L Z OS s s2 σ σ2 ⦄ := by
    by_cases hrv_nz : (L.mem s1 (runVcpuA ct) != 0#u64) = true
    · have hrv_ne0 : L.mem s1 (runVcpuA ct) ≠ 0#u64 := bne_iff_ne.1 hrv_nz
      rw [if_pos hrv_nz]
      set vc := L.mem s1 (runVcpuA ct)
      obtain ⟨hvcV, -⟩ := X1.vcpu.run_c2v ct hct vc rfl hrv_ne0
      have hrv_some : xct1.tcbExt.tcbRunVcpu = some (specPtr vc) := by rw [hrv1_c]; unfold optRefA; rw [if_neg hrv_ne0]
      by_cases htm : irq_id = layout.irq.TIMER_ID
      · have htm_bv : irq_id.bv = 27 := by rw [htm]; unfold layout.irq.TIMER_ID; rfl
        rw [if_pos htm]
        have hvp_off : vcpu.VPPI_MASKED = 16#u64 := by unfold vcpu.VPPI_MASKED; rfl
        rw [hvp_off, lift_ok, bind_ok, L.read_eq, bind_ok, bind_ok, lift_ok, bind_ok, L.write_eq, WP.spec_ok]
        obtain ⟨v1, hkv1, -, -⟩ := X1.vcpu.core.obj vc hvcV
        obtain ⟨X2, hpres2⟩ := X1.write_vppi_masked_bit0 hCs (hcpu1 ▸ hcpu) hExt hSw hfa1 hsub (fun c hc => X1.j.1.idleT c hc) hvcV hkv1
        refine ⟨_, ?_, X2, (L.ksb_wr _ _ _).trans hksb1, (L.cpu_wr _ _ _).trans hcpu1, by rw [hσ1_eq]; rfl, hpres1.trans hpres2⟩
        rw [nd_bind_oneSc (getRunVcpu_eqA hkc1), hrv_some]; dsimp only; unfold NonDet.when; rw [if_pos htm_bv]
        rw [nd_bind_oneSc (getVcpu_eqA hkv1), setVcpu_eqA hkv1]
      · have htm_nbv : ¬ (irq_id.bv = 27) := fun e => htm (u64_eq_of_bv_eq (by rw [e]; unfold layout.irq.TIMER_ID; rfl))
        rw [if_neg htm, WP.spec_ok]
        refine ⟨σ1, ?_, X1, hksb1, hcpu1, by rw [hσ1_eq]; rfl, hpres1⟩
        rw [nd_bind_oneSc (getRunVcpu_eqA hkc1), hrv_some]; dsimp only; unfold NonDet.when; rw [if_neg htm_nbv]; rfl
    · have hrv_eq0 : L.mem s1 (runVcpuA ct) = 0#u64 := by by_contra hne; exact hrv_nz (bne_iff_ne.2 hne)
      rw [if_neg hrv_nz, WP.spec_ok]
      have hrv_none : xct1.tcbExt.tcbRunVcpu = none := by rw [hrv1_c, hrv_eq0]; rfl
      refine ⟨σ1, ?_, X1, hksb1, hcpu1, by rw [hσ1_eq]; rfl, hpres1⟩
      rw [nd_bind_oneSc (getRunVcpu_eqA hkc1), hrv_none]; rfl
  refine WP.spec_bind hVppiStep ?_
  rintro s2 ⟨σ2, hsp_vp, X2, hksb2, hcpu2, hrel2, hpres12⟩
  rw [L.cur_cpu_eq, bind_ok]
  refine WP.spec_bind (layout_irq_of_totalA irq_id (L.cpu s2)) ?_
  intro irq_hw _
  refine WP.spec_bind (hAK.mask_irq a1 Z.hw irq_hw true X2.j.1.ar) ?_
  intro a2 hAR2
  set σ2m := { σ2 with machineState := { σ2.machineState with
    irqMasks := Function.update σ2.machineState.irqMasks (ucast irqLen irq_id.bv) true } }
  have X2m : VcpuXferStateA (L := L) AR Z OS Ub m a2 s2 σ2m :=
    vcpuXferStateA_of_maskInterruptA X2 hAR2 true (ucast irqLen irq_id.bv)
  have hfa2 : ∀ q, FootA (L := L) Z s2 q → Aligned q := fun q hq => hfa q (footA_of_ksb_cpuA hksb2 hcpu2 hq)
  have hsb_os : sbWordA ct ∈ OS :=
    hsub _ ⟨ct, Or.inr ⟨(X.j.1.thT ct).2 hct, 2, by unfold tcbSlotsA; decide, (bufSlot_eqA ct).symm⟩⟩
  have hBuf2 : ∀ p sz r d mp asid va, capAtA (L.mem s2) (sbWordA ct) ≠ .Frame p sz r d mp true asid va := by
    have he : capAtA (L.mem s2) (sbWordA ct) = capAtA (L.mem s) (sbWordA ct) := by
      unfold capAtA; rw [(hpres12.os _ hsb_os).1, (hpres12.os _ hsb_os).2.1]
    rw [he]; exact hBufNotS2
  have hRun2 : L.mem s2 (runVcpuA ct) ≠ 0#u64 →
      L.mem s2 (scA ct) ≠ 0#u64 ∧ L.rmax s2 (L.mem s2 (scA ct)) ≠ 0#u64 ∧
      (L.mem s2 (inqA ct) &&& sched.Q_RELEASE) = 0#u64 ∧
      specPtr ct ∉ σ2m.releaseQueue ∧
      Aligned (maxA (L.mem s2 (scA ct))) ∧ stA ct ≠ maxA (L.mem s2 (scA ct)) := fun hnz => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hRunSched (hpres12.run_mon ct hct hnz)
    rw [(hpres12.tcb_meta ct hct).2, (hpres12.tcb_meta ct hct).1]
    have hscC := X.j.1.rest.scMem ct hct h1
    refine ⟨h1, ?_, h3, by change specPtr ct ∉ σ2.releaseQueue; rw [hrel2]; exact h4, h5, h6⟩
    show L.mem s2 (maxA (L.mem s (scA ct))) ≠ 0#u64; rw [hpres12.sc_max _ hscC]; exact h2
  have hvppi_bv : fl4_abi.consts.vcpu_run_stop.VPPI.bv = RunStop.vppi.word := by
    unfold fl4_abi.consts.vcpu_run_stop.VPPI RunStop.word; rfl
  refine WP.spec_bind (complete_run_refinesA X2m hP hAK hVR hU (by rw [hksb2]; exact hLD)
    (fun q hq => hpres12.user_frame _ (hUbUser q hq)) hCs (hcpu2 ▸ hcpu) hExt hSw hfa2 hsub
    (fun c hc => X2m.j.1.idleT c hc) (by rw [hksb2]; exact hksTcb) hSlotTcb hOS_tcb hct hBuf2 hRun2
    (by change specPtr ct ∉ σ2.releaseQueue; rw [hrel2]; exact hNotRel) hSlotSt hOS_st
    (by rw [hksb2]; exact hKs_st) hSc_st (by rw [hksb2]; exact hVs_st) hExt_st hvppi_bv irq_id 0#u64 0#u64) ?_
  rintro ⟨s3, a3⟩ ⟨hw3, σ3, hsp_cr, X3, -, -, -, -, -, -, -⟩
  obtain ⟨hSc3, ⟨xsc, nsc, hks3, hact3⟩, hmb3, hsuf3⟩ := hScPost s3 a3 hw3 σ3 X3
  refine WP.spec_bind (check_budget_sufficientJ (AR := AR) a3 X3.j.1 hSc3 hks3 hact3 hmb3 hnd hsuf3) ?_
  rintro ⟨b, s4, a4⟩ ⟨heq4, hcb_sp⟩
  have hs4 : s4 = s3 := congrArg (fun t => t.2.1) heq4
  have ha4 : a4 = a3 := congrArg (fun t => t.2.2) heq4
  rw [hs4, ha4]
  exact spec_let_triple_okA (a := b) (f := Prod.mk) ⟨hw3, σ3, fl4HandleVcpuRunExit_vppiA hsp_ts
    (by rw [hσ1_eq]; exact X.j.1.sch.cur.symm.trans (by rw [X.j.1.sch.core]; exact X.j.1.sch.curOfW _ X.j.1.sch.cpuCs)) hsp_vp hsp_cr hcb_sp, X3⟩

end run_exits

end
end Fl4ProofsA64.P3.Vcpu
