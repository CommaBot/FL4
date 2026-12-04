/-
P3 (aarch64, A64-P3 S4 Phase 2F): **§3 VM-exit refinement (`vcpuRunExitA`, `vcpuRunVppiA`) on
`JStage3A`** (pre-`syscall.finish` bodies of `syscall.handle_vcpu_run_exit` and
`syscall.handle_vcpu_run_vppi`).

Composes existing `JStage3TA` building blocks with zero hand-rebuilt records and zero global
`FrameMemRelA`:
- `JStage3TA.timestampA` (`Stage3PreemptTA.lean`)
- optional 1-word VPPI mask update (`wa vc 16#u64 := masked ||| 1#u64`) via `JStage3TA.of_vcpuStepA`
- `ar.mask_irq` via `JStage3TA.of_schedWr` (`WritesIn.refl`)
- `VcpuDelHookA.vcpu_complete_run_stage3TA` (zero `FrameMemRelA`)
- `check_budget_sufficientJ` (`ScCheckA.lean`)
- `JStage3TA.toJA_vcpuA`
-/
import Fl4ProofsA64.P3.VcpuDelHookA
import Fl4ProofsA64.P3.VcpuExitJA
import Fl4ProofsA64.P3.Stage3T3ArmsVcpu2A

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Vcpu

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section exitHelpers

variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
  {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

private theorem lift_okE {α : Type} (x : α) : lift x = ok x := rfl

private theorem wa_zeroE (x : U64) : wa x 0#u64 = x :=
  UScalar.eq_of_val_eq (by rw [wa_valP]; change (x.val + 0) % 2 ^ 64 = x.val; simp [Nat.mod_eq_of_lt x.bv.isLt])

private theorem u64_eq_of_bv_eqE {a b : U64} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

private theorem fl4HandleVcpuRunExit_nonvppi_stage3A {σ σ1 σ2 : Fl4SpecA64.State Unit} {ct : ObjRef}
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

private theorem vppi_when_eqE (ct : ObjRef) (irq : Word) (σ1 : Fl4SpecA64.State Unit) :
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

private theorem fl4HandleVcpuRunExit_vppi_stage3A {σ σ1 σ2 σ3 : Fl4SpecA64.State Unit} {ct : ObjRef}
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
    exact (vppi_when_eqE ct irq σ1).trans (by rw [nd_bind_oneSc hsp_vp, maskInterrupt_stateA]))]
  rw [nd_bind_oneSc hsp_cr, nd_bind_oneSc hcb_sp]; rfl

/-- Preserve `VcpuRec6A` across `sched.update_timestamp` (which writes only `CUR_TIME`/`CONSUMED`
inside `KsW (L.ksb s)` and leaves `σ.kheap` unchanged). -/
private theorem vcpuRec6A_of_timestampA {Ub : Set U64} {s1 : S} {σ1 : Fl4SpecA64.State Unit}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (R6 : VcpuRec6A st Z OS Bf s σ)
    (hVcP : VcPlacedA Z OS Ub (L.ksb s))
    (hw : WritesIn st s s1 (fun b => b = L.nodeA s layout.node.CUR_TIME ∨ b = L.nodeA s layout.node.CONSUMED))
    (hkh : σ1.kheap = σ.kheap) (osk : OSKeep st OS s s1) :
    VcpuRec6A st Z OS Bf s1 σ1 := by
  have hcpu128 : (L.cpu s).val < 128 := by
    obtain ⟨nn, -, hkn, pcs⟩ := J.sr.core.csN; have := (pcs _).1 J.sr.core.cpuCs; omega
  have hks_in : ∀ b, (b = L.nodeA s layout.node.CUR_TIME ∨ b = L.nodeA s layout.node.CONSUMED) →
      (L.ksb s).val ≤ b.val ∧ b.val < (L.ksb s).val + ksSizeA := fun b hb => by
    have hfit := J.ent.ksw
    rcases hb with rfl | rfl
    · have h48 : layout.node.CUR_TIME.val = 48 := by unfold layout.node.CUR_TIME; rfl
      have hv := nodeAt_valSc J.sr.core.ksFit hcpu128 (by rw [h48]; decide : layout.node.CUR_TIME.val < 4288)
      change (L.ksb s).val ≤ (L.nodeAt s (L.cpu s) layout.node.CUR_TIME).val ∧ _
      rw [hv, h48]; unfold ksSizeA; omega
    · have h40 : layout.node.CONSUMED.val = 40 := by unfold layout.node.CONSUMED; rfl
      have hv := nodeAt_valSc J.sr.core.ksFit hcpu128 (by rw [h40]; decide : layout.node.CONSUMED.val < 4288)
      change (L.ksb s).val ≤ (L.nodeAt s (L.cpu s) layout.node.CONSUMED).val ∧ _
      rw [hv, h40]; unfold ksSizeA; omega
  have hvcEq : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s1 (wa v o) = L.mem s (wa v o) := fun v hv o ho ho8 =>
    hw.mem_eq (aligned_wa (hVcP.vc_al hv) o ho8) (fun hb => hVcP.disj_ks _ ⟨v, hv, o, ho, ho8, rfl⟩ (hks_in _ hb))
  have htEq : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s1 (wa t o) = L.mem s (wa t o) := fun t ht o ho ho8 =>
    hw.mem_eq (aligned_wa (hVcP.al_t t ht) o ho8) (fun hb => by
      have hin := hks_in _ hb
      have htH : H t = some .tcb := J.tcbs.symm ▸ ht
      have hft := J.ent.heap.fits t .tcb htH
      have hev : (wa t o).val = t.val + o.val := by rw [wa_valP, Nat.mod_eq_of_lt (by change t.val + 4096 ≤ 2 ^ 64 at hft; omega)]
      have hdisj := J.ent.ksDisj t .tcb htH
      change (L.ksb s).val + ksSizeA ≤ t.val ∨ t.val + 4096 ≤ (L.ksb s).val at hdisj
      omega)
  refine
    { snap :=
        ⟨fun v hv x hkx => by
           rw [hkh] at hkx
           obtain ⟨hr, hvp, hro, hrm, how⟩ := R6.snap.snap v hv x hkx
           refine ⟨fun i hi => by
               rw [hvcEq v hv _ (by change (BitVec.ofNat 64 _).toNat < 4096; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
                 (by change (BitVec.ofNat 64 _).toNat % 8 = 0; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
               exact hr i hi,
             by rw [hvcEq v hv 16#u64 (by decide) (by decide)]; exact hvp,
             by rw [hvcEq v hv 32#u64 (by decide) (by decide)]; exact hro,
             by rw [hvcEq v hv 40#u64 (by decide) (by decide)]; exact hrm,
             by rw [hvcEq v hv 8#u64 (by decide) (by decide)]; exact how⟩,
         fun v hv x hkx => by rw [hkh] at hkx; exact R6.snap.mask v hv x hkx⟩
      vcSym1 := fun t ht hnz => by
        rw [htEq t ht 3664#u64 (by decide) (by decide)] at hnz ⊢
        have hv_m := (J.vcRun.tcb t ht).resolve_left hnz
        rw [show L.mem s1 (L.mem s (wa t 3664#u64)) = L.mem s (L.mem s (wa t 3664#u64)) from by
          simpa [wa_zeroE] using hvcEq _ hv_m 0#u64 (by decide) (by decide)]
        exact R6.vcSym1 t ht hnz
      vcSym2 := fun v hv hnz => by
        rw [hvcEq v hv 24#u64 (by decide) (by decide)] at hnz ⊢
        have ht_m := (J.vcRun.vcpu v hv).resolve_left hnz
        unfold runVcpuA; rw [htEq _ ht_m 3672#u64 (by decide) (by decide)]
        exact R6.vcSym2 v hv hnz
      vcBack := fun v hv hnz => by
        have hv0 : L.mem s1 v = L.mem s v := by simpa [wa_zeroE] using hvcEq v hv 0#u64 (by decide) (by decide)
        rw [hv0] at hnz ⊢
        have ht_m := (J.vcRun.vtcb v hv).resolve_left hnz
        rw [htEq _ ht_m 3664#u64 (by decide) (by decide)]
        exact R6.vcBack v hv hnz
      runBack := fun t ht hnz => by
        unfold runVcpuA at hnz ⊢; rw [htEq t ht 3672#u64 (by decide) (by decide)] at hnz ⊢
        have hv_m := (J.vcRun.run t ht).resolve_left hnz
        rw [hvcEq _ hv_m 24#u64 (by decide) (by decide)]
        exact R6.runBack t ht hnz
      vcOS := R6.vcOS
      frOff := fun y hy p sz r d mp ept asid va hcap => by
        rw [hw.1]; exact R6.frOff y hy p sz r d mp ept asid va (by rwa [osk.capA hy] at hcap)
      userFr := fun y hy p sz r d mp ept asid va hcap q hq => by
        obtain ⟨b, hb, h1, h2⟩ := R6.userFr y hy p sz r d mp ept asid va (by rwa [osk.capA hy] at hcap) q hq
        exact ⟨b, by rw [hkh]; exact hb, h1, h2⟩
      bfSpec := R6.bfSpec }

/-- Set bit 0 of `vc.VPPI_MASKED` (`wa vc 16#u64`) on `JStage3TA` via `JStage3TA.of_vcpuStepA`. -/
private theorem vcpu_mask_vppi_stage3TA {Ub : Set U64} [J7PpA st J7] [J7FrA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ) (R6 : VcpuRec6A st Z OS Bf s σ)
    (hVcP : VcPlacedA Z OS Ub (L.ksb s))
    {vc : U64} (hvc : vc ∈ Z.V) {v0 : Fl4SpecA64.Vcpu}
    (hkv0 : σ.kheap (specPtr vc) = some (.archObj (.vcpu v0))) :
    let s1 := L.wr s (wa vc 16#u64) (L.mem s (wa vc 16#u64) ||| 1#u64)
    let mk := Function.update v0.vcpuVppiMasked .vppiEventIRQ_VTimer true
    let σ1 := updKSc σ (specPtr vc) (.archObj (.vcpu { v0 with vcpuVppiMasked := mk }))
    JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s1 a σ1 m ∧
    SchedValidA σ1 ∧
    VcpuRec6A st Z OS Bf s1 σ1 := by
  intro s1 mk σ1
  have hal16 : Aligned (wa vc 16#u64) := aligned_wa (hVcP.vc_al hvc) 16#u64 (by decide)
  have hw : WritesIn st s s1 (VcpuWrNoStA st Z OS s) :=
    ⟨L.ksb_wr _ _ _, L.cpu_wr _ _ _, fun q hqa hnf =>
      mem_wr_neA hal16 hqa (fun e => hnf (Or.inl ⟨vc, hvc, Or.inr (Or.inr (Or.inl e.symm))⟩))⟩
  have hHS : VcpuSpecStepA H σ σ1 := VcpuSpecStepA.vcpu_upd (J.vcpus.symm ▸ hvc) hkv0 rfl rfl rfl
  have osk : OSKeep st OS s s1 := osKeep_of_vcpuWrA J R6.vcOS R6.frOff hw
  have hne_vc : ∀ v ∈ Z.V, ∀ o : U64, o.val < 64 → (v = vc → o.val ≠ 16) → wa vc 16#u64 ≠ wa v o := fun v hv o ho hne => by
    by_cases hvv : v = vc
    · subst hvv; exact hVcP.same_vcpu_ne hv (by decide) (by omega)
        (fun e => hne rfl (by have := congrArg UScalar.val e; change 16 = o.val at this; omega))
    · exact hVcP.disj_vcpu hvc hv (Ne.symm hvv) (by decide) (by omega)
  have ht_eq : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s1 (wa t o) = L.mem s (wa t o) := fun t ht o ho ho8 =>
    mem_wr_neA hal16 (aligned_wa (hVcP.al_t t ht) o ho8) (hVcP.disj_tcb vc hvc t ht 16#u64 o (by decide) ho)
  have hvc_eq : ∀ v ∈ Z.V, L.mem s1 v = L.mem s v ∧ L.mem s1 (wa v 24#u64) = L.mem s (wa v 24#u64) := fun v hv =>
    ⟨mem_wr_neA hal16 (hVcP.vc_al hv) (by simpa [wa_zeroE] using hne_vc v hv 0#u64 (by decide) (fun _ => by decide)),
     mem_wr_neA hal16 (aligned_wa (hVcP.vc_al hv) 24#u64 (by decide)) (hne_vc v hv 24#u64 (by decide) (fun _ => by decide))⟩
  have hcore : VcpuCoreA (L := L) Z s1 σ1 :=
    ⟨fun v hv => by
       obtain ⟨x, hx, h1, h2⟩ := J.j.2.1.obj v hv
       rw [(hvc_eq v hv).1, (hvc_eq v hv).2]
       by_cases hvv : v = vc
       · subst hvv; rw [hkv0] at hx; cases hx; exact ⟨_, updKSc_same _ _ _, h1, h2⟩
       · exact ⟨x, by rw [updKSc_other _ (fun e => hvv (specPtr_inj e))]; exact hx, h1, h2⟩,
     fun p x hx => by
       by_cases hp : p = specPtr vc
       · subst hp; exact ⟨vc, hvc, rfl⟩
       · exact J.j.2.1.back p x (by rwa [updKSc_other _ hp] at hx),
     fun t ht => by
       obtain ⟨x, hx, h1, h2⟩ := J.j.2.1.tcb t ht
       have hne : specPtr t ≠ specPtr vc := fun e => by rw [e, hkv0] at hx; cases hx
       refine ⟨x, by rw [updKSc_other _ hne]; exact hx,
         by rw [ht_eq t ht 3664#u64 (by decide) (by decide)]; exact h1,
         by unfold runVcpuA at h2 ⊢; rw [ht_eq t ht 3672#u64 (by decide) (by decide)]; exact h2⟩,
     fun y hy => by rw [capAtA_eq, osk.capA (J.j5.2.1 y hy), ← capAtA_eq]; exact J.j.2.1.cap y hy⟩
  have hvcRun : VcRunA st Z.T Z.V s1 :=
    ⟨fun t ht => by rw [ht_eq t ht 3664#u64 (by decide) (by decide)]; exact J.vcRun.tcb t ht,
     fun v hv => by rw [(hvc_eq v hv).2]; exact J.vcRun.vcpu v hv,
     fun v hv => by rw [(hvc_eq v hv).1]; exact J.vcRun.vtcb v hv,
     fun t ht => by unfold runVcpuA; rw [ht_eq t ht 3672#u64 (by decide) (by decide)]; exact J.vcRun.run t ht,
     fun t ht hnz => by
       rw [ht_eq t ht 3664#u64 (by decide) (by decide)] at hnz
       unfold runVcpuA; rw [ht_eq t ht 3672#u64 (by decide) (by decide)]; exact J.vcRun.disj t ht hnz⟩
  have hrunVcpu : RunVcpuInv st Z.T s1 := fun t ht hne => by
    unfold runVcpuA at hne; rw [ht_eq t ht 3672#u64 (by decide) (by decide)] at hne
    rw [stA_eq_wa, ht_eq t ht 3328#u64 (by decide) (by decide), ← stA_eq_wa]; exact J.runVcpu t ht hne
  have hEpTcb : ∀ t ∈ Z.T, ∃ x, σ1.kheap (specPtr t) = some (.tcb x) ∧ TcbRelE Rp (L.mem s1) t x := fun t ht => by
    obtain ⟨x, hx, hr⟩ := J.ep.tcb t ht
    have hne : specPtr t ≠ specPtr vc := fun e => by rw [e, hkv0] at hx; cases hx
    refine ⟨x, by rw [updKSc_other _ hne]; exact hx, hr.frame (J.iplaced.e.tcb t ht) (fun b hb htf => ?_)⟩
    obtain ⟨o, ho, ho8, rfl⟩ : ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ b = wa t o := by
      have hfit := (J.iplaced.e.tcb t ht).fits; have hal_t := (J.iplaced.e.tcb t ht).align
      refine ⟨⟨BitVec.ofNat 64 (b.val - t.val)⟩, ?_, ?_, UScalar.eq_of_val_eq ?_⟩
      · change (BitVec.ofNat 64 _).toNat < 4096; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact htf.2
      · change (BitVec.ofNat 64 _).toNat % 8 = 0; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; have := hb; omega
      · rw [wa_valP]; change b.val = (t.val + (BitVec.ofNat 64 _).toNat) % 2 ^ 64
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    exact ht_eq t ht o ho ho8
  have hEpBuf : ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
      (L.mem s1 (bufW bp.1 k)).bv = loadWordAt σ1.machineState.underlyingMemory (bufAddr bp.2 k.val) ∧
      (bufAddr bp.2 k.val).toNat % 8 = 0 := fun bp hbp k hk => by
    have hbw : BufW Bf (bufW bp.1 k) := ⟨bp, hbp, k, hk, rfl⟩
    rw [mem_wr_neA hal16 (J.iplaced.e.balign _ hbw) (fun e => J.bufOff.vcw _ hbw vc hvc 16#u64 (by decide) (by decide) e.symm)]
    exact J.ep.buf bp hbp k hk
  have hSnap : VcpuStateSnapA Z.V (L.mem s1) σ1 := by
    refine ⟨fun v hv x hkx => ?_, fun v hv x hkx => ?_⟩
    · have halv := hVcP.vc_al hv
      have hne_r : ∀ i < 64, wa vc 16#u64 ≠ vcpuRegWA v i := fun i hi => by
        by_cases hvv : v = vc
        · subst hvv; exact hVcP.same_vcpu_ne hv (by decide) (by rw [vcpuRegOffA_val hi]; omega)
            (fun e => by have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi] at this; change 16 = _ at this; omega)
        · exact hVcP.disj_vcpu hvc hv (Ne.symm hvv) (by decide) (by rw [vcpuRegOffA_val hi]; omega)
      rw [mem_wr_neA hal16 (aligned_wa halv 32#u64 (by decide)) (hne_vc v hv 32#u64 (by decide) (fun _ => by decide)),
          mem_wr_neA hal16 (aligned_wa halv 40#u64 (by decide)) (hne_vc v hv 40#u64 (by decide) (fun _ => by decide)),
          mem_wr_neA hal16 (aligned_wa halv 8#u64 (by decide)) (hne_vc v hv 8#u64 (by decide) (fun _ => by decide))]
      by_cases hvv : v = vc
      · subst hvv; rw [updKSc_same] at hkx; cases hkx
        obtain ⟨hr0, hvp0, hro0, hrm0, how0⟩ := R6.snap.snap v hv v0 hkv0
        refine ⟨fun i hi => by
            rw [show wa v ⟨BitVec.ofNat 64 (64 + 8 * i)⟩ = vcpuRegWA v i from rfl,
                mem_wr_neA hal16 (hVcP.vcPage_al (vcpuRegWA_in_vcPage hv hi)) (hne_r i hi)]
            exact hr0 i hi,
          by rw [L.mem_wr_same hal16, hvp0]; simp only [mk, Function.update_self, ↓reduceIte]
             cases v0.vcpuVppiMasked .vppiEventIRQ_VTimer <;> decide,
          hro0, hrm0, how0⟩
      · rw [updKSc_other _ (fun e => hvv (specPtr_inj e))] at hkx
        obtain ⟨hr0, hvp0, hro0, hrm0, how0⟩ := R6.snap.snap v hv x hkx
        refine ⟨fun i hi => by
            rw [show wa v ⟨BitVec.ofNat 64 (64 + 8 * i)⟩ = vcpuRegWA v i from rfl,
                mem_wr_neA hal16 (hVcP.vcPage_al (vcpuRegWA_in_vcPage hv hi)) (hne_r i hi)]
            exact hr0 i hi,
          by rw [mem_wr_neA hal16 (aligned_wa halv 16#u64 (by decide)) (hne_vc v hv 16#u64 (by decide) (fun e => absurd e hvv))]; exact hvp0,
          hro0, hrm0, how0⟩
    · by_cases hvv : v = vc
      · subst hvv; rw [updKSc_same] at hkx; cases hkx; exact R6.snap.mask v hv v0 hkv0
      · rw [updKSc_other _ (fun e => hvv (specPtr_inj e))] at hkx; exact R6.snap.mask v hv x hkx
  have J1 := JStage3TA.of_vcpuStepA J R6.vcOS R6.frOff hw hHS J.j.1.ar hcore hvcRun hrunVcpu hEpTcb hEpBuf
  have R6_1 : VcpuRec6A st Z OS Bf s1 σ1 :=
    { snap := hSnap
      vcSym1 := fun t ht hnz => by
        rw [ht_eq t ht 3664#u64 (by decide) (by decide)] at hnz ⊢
        have hv_m := (J.vcRun.tcb t ht).resolve_left hnz
        rw [(hvc_eq _ hv_m).1]; exact R6.vcSym1 t ht hnz
      vcSym2 := fun v hv hnz => by
        rw [(hvc_eq v hv).2] at hnz ⊢
        have ht_m := (J.vcRun.vcpu v hv).resolve_left hnz
        unfold runVcpuA; rw [ht_eq _ ht_m 3672#u64 (by decide) (by decide)]; exact R6.vcSym2 v hv hnz
      vcBack := fun v hv hnz => by
        rw [(hvc_eq v hv).1] at hnz ⊢
        have ht_m := (J.vcRun.vtcb v hv).resolve_left hnz
        rw [ht_eq _ ht_m 3664#u64 (by decide) (by decide)]; exact R6.vcBack v hv hnz
      runBack := fun t ht hnz => by
        unfold runVcpuA at hnz ⊢; rw [ht_eq t ht 3672#u64 (by decide) (by decide)] at hnz ⊢
        have hv_m := (J.vcRun.run t ht).resolve_left hnz
        rw [(hvc_eq _ hv_m).2]; exact R6.runBack t ht hnz
      vcOS := R6.vcOS
      frOff := fun y hy p sz r d mp ept asid va hcap => by
        rw [L.ksb_wr]; exact R6.frOff y hy p sz r d mp ept asid va (by rwa [osk.capA hy] at hcap)
      userFr := fun y hy p sz r d mp ept asid va hcap q hq => by
        obtain ⟨b, hb, h1, h2⟩ := R6.userFr y hy p sz r d mp ept asid va (by rwa [osk.capA hy] at hcap) q hq
        have hne : b ≠ specPtr vc := fun e => by rw [e, hkv0] at hb; cases hb
        exact ⟨b, by rw [updKSc_other _ hne]; exact hb, h1, h2⟩
      bfSpec := R6.bfSpec }
  exact ⟨J1, SchedValidA.of_vcpuStepA hSV hHS, R6_1⟩

/-- Lift `JStage3TA` across a pure `ar.mask_irq` update to `σ.machineState.irqMasks`. -/
private theorem jstage3TA_of_maskInterruptA [J7PpA st J7] [J7FrA st J7] {a2 : A}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hAR2 : AR a2 Z.hw) (b : Bool) (irq : IRQ) :
    let σm := { σ with machineState := { σ.machineState with
      irqMasks := Function.update σ.machineState.irqMasks irq b } }
    JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a2 σm m := by
  intro σm
  have hw : WritesIn st s s (VcpuWrNoStA st Z OS s) := ⟨rfl, rfl, fun _ _ _ => rfl⟩
  have hHS : VcpuSpecStepA H σ σm :=
    { kh := fun _ => Or.inl rfl, um := rfl, irqS := rfl, irqN := rfl, asid := rfl, vcur := rfl,
      cdt := rfl, orig := rfl, curT := rfl, curSc := rfl, relQ := rfl, rdyQ := rfl, sact := rfl,
      idleT := rfl, curTime := rfl, consTime := rfl, repr := rfl, domIdx := rfl, domTbl := rfl,
      domTime := rfl, curDom := rfl }
  -- Note: `JStage3TA.of_vcpuStepA` uses `J.vcpuRec6A` only for `vcOS`/`frOff` when `hw` is non-trivial;
  -- here `s' = s` and `σm` has identical `kheap` / `underlyingMemory` / scheduler fields, so `of_schedWr` is even simpler!
  have hwS : WritesIn st s s (SchedStepWA (st := st) Z m σ s) := ⟨rfl, rfl, fun _ _ _ => rfl⟩
  exact JStage3TA.of_schedWr (blkQ := J.blkQ) J (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf)
    (s' := s) (a' := a2) (σ' := σm) hwS
    ⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (SSzA.of_kheap rfl) (QKeepA.of_kheap rfl (DomKeepA.refl σ))
    rfl hAR2 (fun _ _ => rfl) J.bufAl J.ent J.sq J.poolOff J.sr J.scCov J.ep J.ntfn J.reply J.bufCover
    J.idleNoFault J.mcp J.yieldRel J.sinv J.sidle J.runVcpu J.hvr J.noSwitch J.sact
    (J.j57_stepWA hwS σm).1 (J.j57_stepWA hwS σm).2

end exitHelpers

section vcpuExit

variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
  {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **§3 VM-exit refinement (non-VPPI, pre-`syscall.finish`) on `JStage3A`**:
the pre-`syscall.finish` body of `syscall.handle_vcpu_run_exit` refines
`fl4HandleVcpuRunExit ⟨stopSpec, w1.bv, w2.bv, w3.bv⟩` for any `stopSpec ≠ .vppi`.
Zero global `FrameMemRelA`; zero hand-rebuilt records. -/
set_option maxHeartbeats 800000 in
theorem JStage3A.vcpuRunExitA {ar : machine.Arch A} (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hSAct : SActA σ) (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    {Clock : A → Fl4SpecA64.MachineState → Prop}
    (hNow : NowAgreeA ar Clock) (hNowAR : ∀ a0 h, AR a0 h → ar.now a0 ⦃ r => AR r.2 h ⦄)
    (hClock : Clock a σ.machineState)
    (hClVm : ∀ s' a' ms (u : U64), Clock a' ms → vspace.set_vm_root st ar s' a' u ⦃ r => Clock r.2 ms ⦄)
    (hClFlushState : ∀ a' ms (vc om : U64), Clock a' ms → ar.vcpu_flush_state a' vc om ⦃ a'' => Clock a'' ms ⦄)
    (hClFr : ∀ a' ms ms', Clock a' ms → ms'.timeState = ms.timeState →
      ms'.lastMachineTime = ms.lastMachineTime → Clock a' ms')
    (hnd : numDomains = 1) (hVMT : ValidMachineTimeA σ) (hCS : CounterStepA σ)
    (hNowEq : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hScPost : ∀ (s2 : S) (a2 : A) (hw2 : HwRootA) (σ2 : Fl4SpecA64.State Unit),
      JStage3TA st AR { Z with hw := hw2 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a2 σ2 m →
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
        JStage3A st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar hPl.ipa)) res.1 res.2 σ' m ⦄ := by
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits7, KLv, W⟩ := J7A.unp J.j7
  have hpl := J.vcPlacedA W
  have JT := J.toJStage3TA hSAct hNoSw
  have hSV0 := J.schedValidA
  have R6_0 := J.vcpuRec6A W
  have hArTs : sched.update_timestamp st ar s a ⦃ r => AR r.2 Z.hw ⦄ := by
    unfold sched.update_timestamp
    refine WP.spec_bind (hNowAR a Z.hw JT.j.1.ar) ?_
    rintro ⟨now, a1⟩ hAR1
    rw [eq_of_spec_fd (sched.cur_time.spec s), bind_ok, lift_okE, bind_ok,
        eq_of_spec_fd (sched.consumed.specA s), bind_ok, lift_okE, bind_ok,
        eq_of_spec_fd (sched.set_cur_time.spec s now), bind_ok,
        eq_of_spec_fd (sched.set_consumed.specA _ _), WP.spec_ok]
    exact hAR1
  have hts_both := WP.spec_and
    (JT.timestampA JT.vsOffPpA hNow hClock hnd hVMT hCS hNowEq hArTs)
    (update_timestamp_wordsA JT.sr.toSchedSRN a hNow hClock)
  refine WP.spec_bind hts_both ?_
  rintro ⟨s1, a1⟩ ⟨⟨σ1, hσ1_mem, JT1, -, -, hCl1, osk1, hksb1, hcpu1⟩, ⟨now, -, -, hs1_eq⟩⟩
  have hsp_ts : updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False) := by
    have heq := fl4UpdateTimestamp_eq_l4vA σ hnd hNowEq
    have hdet := fl4UpdateTimestamp_eqA σ
    rw [← heq, hdet] at hσ1_mem ⊢
    have h1 := (Prod.mk.inj (Set.mem_singleton_iff.1 hσ1_mem)).2
    subst h1; rfl
  have hσ1_kh : σ1.kheap = σ.kheap := by
    have heq := fl4UpdateTimestamp_eq_l4vA σ hnd hNowEq
    have hdet := fl4UpdateTimestamp_eqA σ
    rw [← heq, hdet] at hσ1_mem
    have h1 := (Prod.mk.inj (Set.mem_singleton_iff.1 hσ1_mem)).2
    rw [h1]; rfl
  have hσ1_ct : σ1.curThread = specPtr (L.curW s1) := by
    rw [JT1.sr.core.cur, JT1.sr.core.core]; exact JT1.sr.core.curOfW _ JT1.sr.core.cpuCs
  have hSV1 : SchedValidA σ1 := by
    have heq := fl4UpdateTimestamp_eq_l4vA σ hnd hNowEq
    have hdet := fl4UpdateTimestamp_eqA σ
    rw [← heq, hdet] at hσ1_mem
    have h1 := (Prod.mk.inj (Set.mem_singleton_iff.1 hσ1_mem)).2
    rw [h1]; exact hSV0
  have hw_ts : WritesIn st s s1 (fun b => b = L.nodeA s layout.node.CUR_TIME ∨ b = L.nodeA s layout.node.CONSUMED) := by
    rw [hs1_eq]
    have hcpu128 : (L.cpu s).val < 128 := by
      obtain ⟨nn, -, hkn, pcs⟩ := JT.sr.core.csN; have := (pcs _).1 JT.sr.core.cpuCs; omega
    have halT : Aligned (L.nodeA s layout.node.CUR_TIME) := hpl.node_al (L.cpu s) layout.node.CUR_TIME (by unfold layout.node.CUR_TIME; decide)
    have halC : Aligned (L.nodeA s layout.node.CONSUMED) := hpl.node_al (L.cpu s) layout.node.CONSUMED (by unfold layout.node.CONSUMED; decide)
    exact (writesIn_wr (st := st) (s := s) halT).trans (writesIn_wr (st := st) halC)
  have R6_1 := vcpuRec6A_of_timestampA JT R6_0 hpl hw_ts hσ1_kh osk1
  rw [show sched.cur_thread st s1 = ok (L.curW s1) from eq_of_spec_fd (sched.cur_thread.spec s1), bind_ok]
  have hct1 : L.curW s1 ∈ Z.T := JT1.sr.curT
  refine WP.spec_bind (vcpu_complete_run_stage3TA (Clock := Clock) JT1 hSV1 R6_1 hCl1 hClVm hClFlushState hClFr
    hP hAK hVR hct1 hstop w1 w2 w3) ?_
  rintro ⟨s2, a2⟩ ⟨hw2, σ2, hsp_cr, JT2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩
  obtain ⟨hmb2, hsuf2⟩ := hScPost s2 a2 hw2 σ2 JT2
  obtain ⟨xsc, nsc, hks2, hact2⟩ := JT2.sinv.curSc_act
  have hks2' : σ2.kheap (scNameA m (L.cscW s2)) = some (.schedContext xsc nsc) := by
    rw [← JT2.sr.core.curSc, ← JT2.sr.core.core, JT2.sr.core.curScOfW _ JT2.sr.core.cpuCs]; exact hks2
  refine WP.spec_bind (check_budget_sufficientJ (AR := AR) a2 JT2.j.1 JT2.sr.core.scr hks2' hact2 hmb2 hnd hsuf2) ?_
  rintro ⟨b, s3, a3⟩ ⟨heq3, hcb_sp⟩
  have hs3 : s3 = s2 := congrArg (fun t => t.2.1) heq3
  have ha3 : a3 = a2 := congrArg (fun t => t.2.2) heq3
  rw [hs3, ha3]
  exact (WP.spec_ok (s2, a2)).2 ⟨hw2, σ2,
    fl4HandleVcpuRunExit_nonvppi_stage3A hne_vppi hsp_ts hσ1_ct hsp_cr hcb_sp, JT2.toJA_vcpuA⟩

/-- **§3 VM-exit refinement (VPPI, pre-`syscall.finish`) on `JStage3A`**:
the pre-`syscall.finish` body of `syscall.handle_vcpu_run_vppi` refines
`fl4HandleVcpuRunExit ⟨.vppi, irq_id.bv, 0, 0⟩`.
Zero global `FrameMemRelA`; zero hand-rebuilt records. -/
set_option maxHeartbeats 1000000 in
theorem JStage3A.vcpuRunVppiA {ar : machine.Arch A} (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hSAct : SActA σ) (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    {Clock : A → Fl4SpecA64.MachineState → Prop}
    (hNow : NowAgreeA ar Clock) (hNowAR : ∀ a0 h, AR a0 h → ar.now a0 ⦃ r => AR r.2 h ⦄)
    (hClock : Clock a σ.machineState)
    (hClMask : ∀ a' ms (irq : U64) (b : Bool), Clock a' ms → ar.mask_irq a' irq b ⦃ a'' => Clock a'' ms ⦄)
    (hClVm : ∀ s' a' ms (u : U64), Clock a' ms → vspace.set_vm_root st ar s' a' u ⦃ r => Clock r.2 ms ⦄)
    (hClFlushState : ∀ a' ms (vc om : U64), Clock a' ms → ar.vcpu_flush_state a' vc om ⦃ a'' => Clock a'' ms ⦄)
    (hClFr : ∀ a' ms ms', Clock a' ms → ms'.timeState = ms.timeState →
      ms'.lastMachineTime = ms.lastMachineTime → Clock a' ms')
    (hnd : numDomains = 1) (hVMT : ValidMachineTimeA σ) (hCS : CounterStepA σ)
    (hNowEq : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hScPost : ∀ (s3 : S) (a3 : A) (hw3 : HwRootA) (σ3 : Fl4SpecA64.State Unit),
      JStage3TA st AR { Z with hw := hw3 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m →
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
        JStage3A st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar hPl.ipa)) res.1 res.2 σ' m ⦄ := by
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits7, KLv, W⟩ := J7A.unp J.j7
  have hpl := J.vcPlacedA W
  have JT := J.toJStage3TA hSAct hNoSw
  have hSV0 := J.schedValidA
  have R6_0 := J.vcpuRec6A W
  have hArTs : sched.update_timestamp st ar s a ⦃ r => AR r.2 Z.hw ⦄ := by
    unfold sched.update_timestamp
    refine WP.spec_bind (hNowAR a Z.hw JT.j.1.ar) ?_
    rintro ⟨now, a1⟩ hAR1
    rw [eq_of_spec_fd (sched.cur_time.spec s), bind_ok, lift_okE, bind_ok,
        eq_of_spec_fd (sched.consumed.specA s), bind_ok, lift_okE, bind_ok,
        eq_of_spec_fd (sched.set_cur_time.spec s now), bind_ok,
        eq_of_spec_fd (sched.set_consumed.specA _ _), WP.spec_ok]
    exact hAR1
  have hts_both := WP.spec_and
    (JT.timestampA JT.vsOffPpA hNow hClock hnd hVMT hCS hNowEq hArTs)
    (update_timestamp_wordsA JT.sr.toSchedSRN a hNow hClock)
  refine WP.spec_bind hts_both ?_
  rintro ⟨s1, a1⟩ ⟨⟨σ1, hσ1_mem, JT1, -, -, hCl1, osk1, hksb1, hcpu1⟩, ⟨now, -, -, hs1_eq⟩⟩
  have hsp_ts : updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False) := by
    have heq := fl4UpdateTimestamp_eq_l4vA σ hnd hNowEq
    have hdet := fl4UpdateTimestamp_eqA σ
    rw [← heq, hdet] at hσ1_mem ⊢
    have h1 := (Prod.mk.inj (Set.mem_singleton_iff.1 hσ1_mem)).2
    subst h1; rfl
  have hσ1_kh : σ1.kheap = σ.kheap := by
    have heq := fl4UpdateTimestamp_eq_l4vA σ hnd hNowEq
    have hdet := fl4UpdateTimestamp_eqA σ
    rw [← heq, hdet] at hσ1_mem
    have h1 := (Prod.mk.inj (Set.mem_singleton_iff.1 hσ1_mem)).2
    rw [h1]; rfl
  have hσ1_ct : σ1.curThread = specPtr (L.curW s1) := by
    rw [JT1.sr.core.cur, JT1.sr.core.core]; exact JT1.sr.core.curOfW _ JT1.sr.core.cpuCs
  have hSV1 : SchedValidA σ1 := by
    have heq := fl4UpdateTimestamp_eq_l4vA σ hnd hNowEq
    have hdet := fl4UpdateTimestamp_eqA σ
    rw [← heq, hdet] at hσ1_mem
    have h1 := (Prod.mk.inj (Set.mem_singleton_iff.1 hσ1_mem)).2
    rw [h1]; exact hSV0
  have hw_ts : WritesIn st s s1 (fun b => b = L.nodeA s layout.node.CUR_TIME ∨ b = L.nodeA s layout.node.CONSUMED) := by
    rw [hs1_eq]
    have halT : Aligned (L.nodeA s layout.node.CUR_TIME) := hpl.node_al (L.cpu s) layout.node.CUR_TIME (by unfold layout.node.CUR_TIME; decide)
    have halC : Aligned (L.nodeA s layout.node.CONSUMED) := hpl.node_al (L.cpu s) layout.node.CONSUMED (by unfold layout.node.CONSUMED; decide)
    exact (writesIn_wr (st := st) (s := s) halT).trans (writesIn_wr (st := st) halC)
  have R6_1 := vcpuRec6A_of_timestampA JT R6_0 hpl hw_ts hσ1_kh osk1
  rw [show sched.cur_thread st s1 = ok (L.curW s1) from eq_of_spec_fd (sched.cur_thread.spec s1), bind_ok,
      eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec, bind_ok, lift_okE, bind_ok,
      show wa (L.curW s1) 3672#u64 = runVcpuA (L.curW s1) from rfl, L.read_eq, bind_ok]
  set ct := L.curW s1
  have hct1 : ct ∈ Z.T := JT1.sr.curT
  obtain ⟨xct1, hkc1, -, hrv1_c⟩ := JT1.j.2.1.tcb ct hct1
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
        JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar hPl.ipa)) s2 a1 σ2 m ∧
        SchedValidA σ2 ∧
        VcpuRec6A st Z OS Bf s2 σ2 ∧
        σ2.machineState = σ1.machineState ⦄ := by
    by_cases hrv_nz : (L.mem s1 (runVcpuA ct) != 0#u64) = true
    · have hrv_ne0 : L.mem s1 (runVcpuA ct) ≠ 0#u64 := bne_iff_ne.1 hrv_nz
      rw [if_pos hrv_nz]
      set vc := L.mem s1 (runVcpuA ct)
      have hvcV : vc ∈ Z.V := (JT1.vcRun.run ct hct1).resolve_left hrv_ne0
      have hrv_some : xct1.tcbExt.tcbRunVcpu = some (specPtr vc) := by rw [hrv1_c]; unfold optRefA; rw [if_neg hrv_ne0]
      by_cases htm : irq_id = layout.irq.TIMER_ID
      · have htm_bv : irq_id.bv = 27 := by rw [htm]; unfold layout.irq.TIMER_ID; rfl
        rw [if_pos htm, show vcpu.VPPI_MASKED = 16#u64 from rfl, lift_okE, bind_ok, L.read_eq, bind_ok,
            lift_okE, bind_ok, lift_okE, bind_ok, L.write_eq, WP.spec_ok]
        obtain ⟨v1, hkv1, -, -⟩ := JT1.j.2.1.obj vc hvcV
        obtain ⟨JT2, hSV2, R6_2⟩ := vcpu_mask_vppi_stage3TA JT1 hSV1 R6_1 (hksb1 ▸ hpl) hvcV hkv1
        refine ⟨_, ?_, JT2, hSV2, R6_2, rfl⟩
        rw [nd_bind_oneSc (getRunVcpu_eqA hkc1), hrv_some]; dsimp only; unfold NonDet.when; rw [if_pos htm_bv]
        rw [nd_bind_oneSc (getVcpu_eqA hkv1), setVcpu_eqA hkv1]
      · have htm_nbv : ¬ (irq_id.bv = 27) := fun e => htm (u64_eq_of_bv_eqE (by rw [e]; unfold layout.irq.TIMER_ID; rfl))
        rw [if_neg htm, WP.spec_ok]
        refine ⟨σ1, ?_, JT1, hSV1, R6_1, rfl⟩
        rw [nd_bind_oneSc (getRunVcpu_eqA hkc1), hrv_some]; dsimp only; unfold NonDet.when; rw [if_neg htm_nbv]; rfl
    · have hrv_eq0 : L.mem s1 (runVcpuA ct) = 0#u64 := by by_contra hne; exact hrv_nz (bne_iff_ne.2 hne)
      rw [if_neg hrv_nz, WP.spec_ok]
      have hrv_none : xct1.tcbExt.tcbRunVcpu = none := by rw [hrv1_c, hrv_eq0]; rfl
      refine ⟨σ1, ?_, JT1, hSV1, R6_1, rfl⟩
      rw [nd_bind_oneSc (getRunVcpu_eqA hkc1), hrv_none]; rfl
  refine WP.spec_bind hVppiStep ?_
  rintro s2 ⟨σ2, hsp_vp, JT2, hSV2, R6_2, hms2⟩
  rw [L.cur_cpu_eq, bind_ok]
  refine WP.spec_bind (layout_irq_of_totalA irq_id (L.cpu s2)) ?_
  intro irq_hw _
  refine WP.spec_bind (WP.spec_and (hAK.mask_irq a1 Z.hw irq_hw true JT2.j.1.ar) (hClMask a1 σ1.machineState irq_hw true hCl1)) ?_
  rintro a2 ⟨hAR2, hCl2⟩
  set σ2m := { σ2 with machineState := { σ2.machineState with
    irqMasks := Function.update σ2.machineState.irqMasks (ucast irqLen irq_id.bv) true } }
  have JT2m := jstage3TA_of_maskInterruptA JT2 hAR2 true (ucast irqLen irq_id.bv)
  have hSV2m : SchedValidA σ2m := hSV2
  have R6_2m : VcpuRec6A st Z OS Bf s2 σ2m := R6_2
  have hCl2m : Clock a2 σ2m.machineState := hClFr a2 σ1.machineState σ2m.machineState hCl2 (by rw [hms2]) (by rw [hms2])
  have hvppi_bv : fl4_abi.consts.vcpu_run_stop.VPPI.bv = RunStop.vppi.word := by
    unfold fl4_abi.consts.vcpu_run_stop.VPPI RunStop.word; rfl
  refine WP.spec_bind (vcpu_complete_run_stage3TA (Clock := Clock) JT2m hSV2m R6_2m hCl2m hClVm hClFlushState hClFr
    hP hAK hVR hct1 hvppi_bv irq_id 0#u64 0#u64) ?_
  rintro ⟨s3, a3⟩ ⟨hw3, σ3, hsp_cr, JT3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩
  obtain ⟨hmb3, hsuf3⟩ := hScPost s3 a3 hw3 σ3 JT3
  obtain ⟨xsc, nsc, hks3, hact3⟩ := JT3.sinv.curSc_act
  have hks3' : σ3.kheap (scNameA m (L.cscW s3)) = some (.schedContext xsc nsc) := by
    rw [← JT3.sr.core.curSc, ← JT3.sr.core.core, JT3.sr.core.curScOfW _ JT3.sr.core.cpuCs]; exact hks3
  refine WP.spec_bind (check_budget_sufficientJ (AR := AR) a3 JT3.j.1 JT3.sr.core.scr hks3' hact3 hmb3 hnd hsuf3) ?_
  rintro ⟨b, s4, a4⟩ ⟨heq4, hcb_sp⟩
  have hs4 : s4 = s3 := congrArg (fun t => t.2.1) heq4
  have ha4 : a4 = a3 := congrArg (fun t => t.2.2) heq4
  rw [hs4, ha4]
  exact (WP.spec_ok (s3, a3)).2 ⟨hw3, σ3,
    fl4HandleVcpuRunExit_vppi_stage3A hsp_ts hσ1_ct hsp_vp hsp_cr hcb_sp, JT3.toJA_vcpuA⟩

end vcpuExit

end
end Fl4ProofsA64.P3
