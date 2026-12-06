import Fl4ProofsA64.P3.VcpuRunBaseA

/-! # AArch64 P3 VCPU Timestamp & IRQ Mask Helpers (`VcpuXferStateA.update_timestamp`) -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched
open Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

private theorem runVcpuA_eq (t : U64) : runVcpuA t = wa t 3672#u64 := rfl

private theorem wa_zeroA (x : U64) : wa x 0#u64 = x := by
  apply UScalar.eq_of_val_eq; rw [wa_valP]; have := x.bv.isLt; simp [Nat.mod_eq_of_lt this]

private theorem aligned_of_wa24A {c : U64} (h : Aligned (wa c 24#u64)) : Aligned c := by
  unfold Aligned at h ⊢; rw [wa_valP] at h
  have h24 : (24#u64).val = 24 := rfl; rw [h24] at h; omega

/-! ## Section 5: Guest exits (`handle_vcpu_run_exit` / `handle_vcpu_run_vppi` before `syscall.finish`) -/

section run_exits
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

theorem layout_irq_of_totalA (id cpu : U64) : layout.irq.of id cpu ⦃ _ => True ⦄ := by
  unfold layout.irq.of
  by_cases h1 : id >= layout.irq.LPI_ID_BASE
  · rw [ite_eq_left h1, u64_sub_ok h1, bind_ok, lift_ok, bind_ok]
    have hlb : layout.irq.LPI_BASE = ok 5120#u64 := by
      unfold layout.irq.LPI_BASE layout.irq.BANKED_BASE layout.irq.BANKED_CORES layout.irq.NUM_BANKED
      rw [u64_mul_ok (by decide), bind_ok, u64_add_ok (by decide)]; rfl
    rw [hlb, bind_ok, WP.spec_ok]; trivial
  · rw [ite_eq_right h1]
    by_cases h2 : id < layout.irq.NUM_BANKED
    · rw [ite_eq_left h2]
      have hnz : layout.irq.BANKED_CORES ≠ 0#u64 := by unfold layout.irq.BANKED_CORES; decide
      refine WP.spec_bind (U64.rem_spec (x := cpu) (y := layout.irq.BANKED_CORES) (by intro e; exact hnz (UScalar.eq_of_val_eq e))) ?_
      intro _ _; rw [lift_ok, bind_ok, lift_ok, bind_ok, WP.spec_ok]; trivial
    · rw [ite_eq_right h2, WP.spec_ok]; trivial

theorem maskInterrupt_stateA (m : Bool) (irq : Irq) (σ : State Unit) :
    doMachineOp (Z := Unit) (maskInterrupt m irq) σ =
      ({((), { σ with machineState := { σ.machineState with irqMasks := Function.update σ.machineState.irqMasks irq m } })}, False) := by
  unfold doMachineOp maskInterrupt
  rw [nd_gets_bindSc]
  have hs : NonDet.selectF (NonDet.modify (fun s : MachineState => { s with irqMasks := Function.update s.irqMasks irq m }) σ.machineState) σ =
      ({(((), { σ.machineState with irqMasks := Function.update σ.machineState.irqMasks irq m }), σ)}, False) :=
    selectF_oneA _ _
  rw [nd_bind_oneSc hs]; dsimp only; rw [nd_modify_bindA]; rfl

theorem vcpuXferStateA_of_maskInterruptA {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a a' : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ) (hAR' : AR a' Z.hw)
    (b : Bool) (irq : Irq) :
    VcpuXferStateA (L := L) AR Z OS Ub m a' s
      { σ with machineState := { σ.machineState with irqMasks := Function.update σ.machineState.irqMasks irq b } } := by
  have X' := X.of_hw hAR'
  exact ⟨⟨{ X'.j.1 with
      st := ⟨X'.j.1.st.cnode, X'.j.1.st.tcb⟩
      cdt := ⟨X'.j.1.cdt.tree, X'.j.1.cdt.cdt, X'.j.1.cdt.cdt_slot, X'.j.1.cdt.orig, X'.j.1.cdt.par_slot, X'.j.1.cdt.prev⟩
      vsu := X'.j.1.vsu.of_frame X'.j.1.ext.xal (fun _ _ => rfl) ⟨rfl, fun _ _ => rfl⟩ (PtClosedA.refl _ _ _ _)
      sch := { core := X'.j.1.sch.core, cpuCs := X'.j.1.sch.cpuCs, curOfW := X'.j.1.sch.curOfW,
               curScOfW := X'.j.1.sch.curScOfW, cur := X'.j.1.sch.cur, csc := X'.j.1.sch.csc,
               idle := X'.j.1.sch.idle, idleOf := X'.j.1.sch.idleOf, idleScOf := X'.j.1.sch.idleScOf,
               act := X'.j.1.sch.act, time := X'.j.1.sch.time, aff := X'.j.1.sch.aff, affT := X'.j.1.sch.affT,
               tcb := X'.j.1.sch.tcb, sc := X'.j.1.sch.sc, scOff := X'.j.1.sch.scOff }
      irq := ⟨X'.j.1.irq.st, X'.j.1.irq.node, X'.j.1.irq.nodeHi⟩
      rest := { prio := X'.j.1.rest.prio, rq := X'.j.1.rest.rq, rqDom := X'.j.1.rest.rqDom,
                rel := X'.j.1.rest.rel, curDom := X'.j.1.rest.curDom, domTime := X'.j.1.rest.domTime,
                consumed := X'.j.1.rest.consumed, repr := X'.j.1.rest.repr,
                scMem := X'.j.1.rest.scMem, refillMax := X'.j.1.rest.refillMax }
      vs := X'.j.1.vs.of_spec rfl (fun _ _ => rfl)
      ext := X'.j.1.ext.of_spec rfl (fun _ _ => rfl) },
      ⟨⟨X'.j.2.1.obj, X'.j.2.1.back, X'.j.2.1.tcb, X'.j.2.1.cap⟩,
       ⟨X'.j.2.2.1.obj, X'.j.2.2.1.back, X'.j.2.2.1.cap⟩,
       ⟨X'.j.2.2.2.obj, X'.j.2.2.2.back, X'.j.2.2.2.cap⟩⟩⟩,
    X'.tr,
    ⟨X'.car.1.of_capsA rfl (fun _ h => h) (fun _ h => h) (fun _ _ => Or.inl rfl),
     X'.car.2.of_keepA (fun _ _ _ h => ⟨_, h⟩) (fun _ _ h => ⟨_, h⟩) (fun _ _ => CapFinEqA.refl _)⟩,
    ⟨⟨X'.vcpu.core.obj, X'.vcpu.core.back, X'.vcpu.core.tcb, X'.vcpu.core.cap⟩,
     X'.vcpu.owner, X'.vcpu.vppi, X'.vcpu.runOff, X'.vcpu.runOut, X'.vcpu.regs,
     X'.vcpu.bind_v2t, X'.vcpu.bind_t2v, X'.vcpu.run_v2c, X'.vcpu.run_c2v,
     X'.vcpu.run_state, X'.vcpu.bind_run_disj, X'.vcpu.idle_no_vcpu, X'.vcpu.live,
     X'.vcpu.arch, X'.vcpu.place⟩,
    X'.fmem, X'.regs⟩

set_option maxHeartbeats 800000 in
/-- **`sched.update_timestamp` refines `updateTimeStamp`** on `VcpuXferStateA` (single-domain),
preserving `VcpuXferStateA`, `Clock`, `VcpuRunPresA`, and `ScStateRelA`. -/
theorem VcpuXferStateA.update_timestamp {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    {Clock : A → MachineState → Prop}
    (hNow : NowAgreeA ar Clock) (hNowAR : ∀ a0 h, AR a0 h → ar.now a0 ⦃ r => AR r.2 h ⦄)
    (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1)
    (hNowEq : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hClkDisj : ∀ q, (q = L.nodeA s layout.node.CUR_TIME ∨ q = L.nodeA s layout.node.CONSUMED) →
      (∀ y, SlotWA Z.th y → q ≠ y ∧ q ≠ wa y 8#u64 ∧ q ≠ wa y 16#u64 ∧ q ≠ wa y 24#u64) ∧
      (∀ y ∈ OS, q ≠ y ∧ q ≠ wa y 8#u64 ∧ q ≠ wa y 16#u64 ∧ q ≠ wa y 24#u64) ∧
      (∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → q ≠ wa t o) ∧
      (∀ c ∈ Z.C, ∀ o : U64, o.val < 4096 → q ≠ wa c o) ∧
      (¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) q) ∧
      (¬ ExtFootE Z.X Z.Y Z.T2 q) ∧
      (q ≠ wa (L.ksb s) 8#u64 ∧ q ≠ wa (L.ksb s) 16#u64) ∧
      (∀ i : U64, i.val < 5376 → q ≠ irqWordA (L.ksb s) i)) :
    sched.update_timestamp st ar s a ⦃ res =>
      ∃ σ1,
        updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False) ∧
        σ1 = fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState } ∧
        VcpuXferStateA (L := L) AR Z OS Ub m res.2 res.1 σ1 ∧
        Clock res.2 σ1.machineState ∧
        L.ksb res.1 = L.ksb s ∧ L.cpu res.1 = L.cpu s ∧
        VcpuRunPresA L Z OS s res.1 σ σ1 ∧
        (∀ q, Aligned q → q ≠ L.nodeA s layout.node.CUR_TIME → q ≠ L.nodeA s layout.node.CONSUMED →
          L.mem res.1 q = L.mem s q) ⦄ := by
  have halT : Aligned (L.nodeA s layout.node.CUR_TIME) :=
    X.vcpu.place.node_al (L.cpu s) layout.node.CUR_TIME (by unfold layout.node.CUR_TIME; decide)
  have halC : Aligned (L.nodeA s layout.node.CONSUMED) :=
    X.vcpu.place.node_al (L.cpu s) layout.node.CONSUMED (by unfold layout.node.CONSUMED; decide)
  have hne_tc : L.nodeA s layout.node.CUR_TIME ≠ L.nodeA s layout.node.CONSUMED := by
    intro e
    have h1 := nodeAt_valA (L := L) s (L.cpu s) layout.node.CUR_TIME
    have h2 := nodeAt_valA (L := L) s (L.cpu s) layout.node.CONSUMED
    have hfit := X.j.1.ksFit
    have hct : layout.node.CUR_TIME.val = 48 := by unfold layout.node.CUR_TIME; rfl
    have hco : layout.node.CONSUMED.val = 40 := by unfold layout.node.CONSUMED; rfl
    have hv := congrArg UScalar.val e
    unfold LawfulStore.nodeA at hv
    rw [h1, h2, hct, hco, Nat.mod_eq_of_lt (by unfold ksSizeA at hfit; omega),
        Nat.mod_eq_of_lt (by unfold ksSizeA at hfit; omega)] at hv
    omega
  have ep : sched.cur_time st s = ok (L.curTime s) := by
    unfold sched.cur_time LawfulStore.curTime LawfulStore.nodeA
    rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_get.spec s _ _)]
  unfold sched.update_timestamp
  rw [ep, bind_ok]
  refine WP.spec_bind (WP.spec_and (hNow a σ.machineState hClock) (hNowAR a Z.hw X.j.1.ar)) ?_
  rintro ⟨now, a1⟩ ⟨⟨hnow_bv, hcl1⟩, hAR1⟩
  simp only [uncurry_apply_pair]
  rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_set.spec s _ _ _)]
  simp only [bind_ok, lift]
  set s1 := L.wr s (L.nodeA s layout.node.CUR_TIME) now
  have haddrC : L.nodeA s1 layout.node.CONSUMED = L.nodeA s layout.node.CONSUMED := by
    unfold LawfulStore.nodeA s1; rw [L.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
  have hc_ok : sched.consumed st s1 = ok (L.mem s (L.nodeA s layout.node.CONSUMED)) := by
    rw [eq_of_spec_fd (sched.consumed.specA s1), haddrC, mem_wr_neA halT halC hne_tc]
  change sched.consumed st (L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) now) = _ at hc_ok
  rw [hc_ok, bind_ok]
  change (sched.set_consumed st s1 _ >>= _) ⦃ _ ⦄
  refine WP.spec_bind (sched.set_consumed.spec s1 _) ?_
  rintro s2 rfl
  simp only [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS,
    show ¬ ((1#u64 : U64) > 1#u64) from by decide, ↓reduceIte, bind_ok, WP.spec_ok]
  rw [haddrC]
  set newCons := wa (L.mem s (L.nodeA s layout.node.CONSUMED)) (core.num.U64.wrapping_sub now (L.curTime s))
  set s' := L.wr s1 (L.nodeA s layout.node.CONSUMED) newCons
  set σ1 := fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState }
  have hsp : updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False) := by
    rw [← fl4UpdateTimestamp_eq_l4vA σ hnd hNowEq, fl4UpdateTimestamp_eqA]
  have hksb' : L.ksb s' = L.ksb s := by simp [s', s1, L.ksb_wr]
  have hcpu' : L.cpu s' = L.cpu s := by simp [s', s1, L.cpu_wr]
  have hmem_other : ∀ q, Aligned q → q ≠ L.nodeA s layout.node.CUR_TIME → q ≠ L.nodeA s layout.node.CONSUMED →
      L.mem s' q = L.mem s q := fun q hq h1 h2 => by
    simp only [s', s1]; rw [mem_wr_neA halC hq h2.symm, mem_wr_neA halT hq h1.symm]
  have hnode_other : ∀ c o, c.val < 128 → o.val < 128 → o.val % 8 = 0 →
      (c = L.cpu s → o ≠ layout.node.CUR_TIME ∧ o ≠ layout.node.CONSUMED) →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o) := fun c o hc ho ho8 hne => by
    have hfit := X.j.1.ksFit
    have hne_addr : ∀ k : U64, k.val < 128 → (c = L.cpu s → o ≠ k) → L.nodeAt s c o ≠ L.nodeA s k := fun k hk hok e => by
      have hv := congrArg UScalar.val e
      unfold LawfulStore.nodeA at hv
      rw [nodeAt_valA, nodeAt_valA, Nat.mod_eq_of_lt (by unfold ksSizeA at hfit; omega),
          Nat.mod_eq_of_lt (by unfold ksSizeA at hfit; omega)] at hv
      by_cases hceq : c = L.cpu s
      · subst hceq; exact hok rfl (UScalar.eq_of_val_eq (by omega))
      · have hcv : c.val ≠ (L.cpu s).val := fun ev => hceq (UScalar.eq_of_val_eq ev)
        omega
    exact hmem_other _ (X.vcpu.place.node_al c o ho8)
      (hne_addr layout.node.CUR_TIME (by unfold layout.node.CUR_TIME; decide) (fun e => (hne e).1))
      (hne_addr layout.node.CONSUMED (by unfold layout.node.CONSUMED; decide) (fun e => (hne e).2))
  have hvc_eq : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa v o) = L.mem s (wa v o) := fun v hv o ho ho8 => by
    have hfit := X.j.1.ksFit
    have hne_clk : ∀ k : U64, k.val < 128 → wa v o ≠ L.nodeA s k := fun k hk e => by
      obtain ⟨ko, hko, hkeq⟩ := nodeAt_eq_wa_ksbA (L := L) s (L.cpu s) k hcpu (by omega)
      have hv_val : (wa (L.ksb s) ko).val = (L.ksb s).val + ko.val := by rw [wa_valP, Nat.mod_eq_of_lt (by omega)]
      exact X.vcpu.place.disj_ks _ ⟨v, hv, o, ho, ho8, rfl⟩ (by rw [e]; unfold LawfulStore.nodeA; rw [hkeq, hv_val]; omega)
    exact hmem_other _ (aligned_wa (X.vcpu.place.vc_al hv) o ho8)
      (hne_clk layout.node.CUR_TIME (by unfold layout.node.CUR_TIME; decide))
      (hne_clk layout.node.CONSUMED (by unfold layout.node.CONSUMED; decide))
  have htcb_eq : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa t o) = L.mem s (wa t o) := fun t ht o ho ho8 =>
    hmem_other _ (aligned_wa (X.vcpu.place.al_t t ht) o ho8)
      ((hClkDisj _ (Or.inl rfl)).2.2.1 t ht o ho).symm ((hClkDisj _ (Or.inr rfl)).2.2.1 t ht o ho).symm
  have hsc_eq : ∀ c ∈ Z.C, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa c o) = L.mem s (wa c o) := fun c hc o ho ho8 =>
    hmem_other _ (aligned_wa (aligned_of_wa24A (hfa _ (FootA.nslot _ (FootNA.sc c hc)))) o ho8)
      ((hClkDisj _ (Or.inl rfl)).2.2.2.1 c hc o ho).symm ((hClkDisj _ (Or.inr rfl)).2.2.2.1 c hc o ho).symm
  have hos' : OSKeep st OS s s' := fun y hy => by
    have hal_y := X.vcpu.place.al_os y hy
    have h1 := (hClkDisj _ (Or.inl rfl)).2.1 y hy
    have h2 := (hClkDisj _ (Or.inr rfl)).2.1 y hy
    exact ⟨hmem_other _ hal_y h1.1.symm h2.1.symm,
           hmem_other _ (aligned_wa hal_y 8#u64 (by decide)) h1.2.1.symm h2.2.1.symm,
           hmem_other _ (aligned_wa hal_y 16#u64 (by decide)) h1.2.2.1.symm h2.2.2.1.symm,
           hmem_other _ (aligned_wa hal_y 24#u64 (by decide)) h1.2.2.2.symm h2.2.2.2.symm⟩
  have hcap_os : ∀ y ∈ OS, capAtA (L.mem s') y = capAtA (L.mem s) y := fun y hy => by
    unfold capAtA; rw [(hos' y hy).1, (hos' y hy).2.1]
  have hslot' : ∀ y, SlotWA Z.th y →
      L.mem s' y = L.mem s y ∧ L.mem s' (wa y 8#u64) = L.mem s (wa y 8#u64) ∧
      L.mem s' (wa y 16#u64) = L.mem s (wa y 16#u64) ∧ L.mem s' (wa y 24#u64) = L.mem s (wa y 24#u64) := fun y hy => by
    have h1 := (hClkDisj _ (Or.inl rfl)).1 y hy
    have h2 := (hClkDisj _ (Or.inr rfl)).1 y hy
    exact ⟨hmem_other _ (hfa _ (.slot y _ hy (Or.inl rfl))) h1.1.symm h2.1.symm,
           hmem_other _ (hfa _ (.slot y _ hy (Or.inr (Or.inl rfl)))) h1.2.1.symm h2.2.1.symm,
           hmem_other _ (hfa _ (.slot y _ hy (Or.inr (Or.inr (Or.inl rfl))))) h1.2.2.1.symm h2.2.2.1.symm,
           hmem_other _ (hfa _ (.slot y _ hy (Or.inr (Or.inr (Or.inr rfl))))) h1.2.2.2.symm h2.2.2.2.symm⟩
  have hcurTime' : σ1.curTime = (L.curTime s').bv := by
    unfold LawfulStore.curTime LawfulStore.nodeA; rw [hcpu', nodeAt_ksb hksb']
    change rawNextA σ.machineState = (L.mem s' (L.nodeA s layout.node.CUR_TIME)).bv
    rw [mem_wr_neA halC halT hne_tc.symm, L.mem_wr_same halT]; exact hnow_bv.symm
  have hcons' : σ1.consumedTime = (L.mem s' (L.nodeAt s' (L.cpu s') layout.node.CONSUMED)).bv := by
    rw [hcpu', nodeAt_ksb hksb']
    change σ.consumedTime + (rawNextA σ.machineState - σ.curTime) = (L.mem s' (L.nodeA s layout.node.CONSUMED)).bv
    rw [L.mem_wr_same halC]
    simp only [newCons, core.num.U64.wrapping_add_bv_eq, core.num.U64.wrapping_sub_bv_eq, hnow_bv]
    have hc0 : σ.consumedTime = (L.mem s (L.nodeA s layout.node.CONSUMED)).bv := X.j.1.rest.consumed
    have ht0 : σ.curTime = (L.curTime s).bv := X.j.1.sch.time
    rw [hc0, ht0, hnow_bv]
  have hSt' : StateRelA Z.th (L.mem s') σ1 := by
    refine ⟨fun p r hp => ?_, fun t ht => ?_⟩
    · obtain ⟨cs, hk, hwf, hsl⟩ := X.j.1.st.cnode p r hp
      refine ⟨cs, hk, hwf, fun idx hidx => ?_⟩
      have hsr := hsl idx hidx; unfold SlotRelA at hsr ⊢
      have he := hslot' _ (Or.inr ⟨p, r, hp, idx, hidx, rfl⟩)
      unfold capAtA; rw [he.1, he.2.1]; exact hsr
    · obtain ⟨xt, hk, hsl⟩ := X.j.1.st.tcb t ht
      refine ⟨xt, hk, fun i hi => ?_⟩
      have hsr := hsl i hi; unfold SlotRelA at hsr ⊢
      have he := hslot' _ (Or.inl ⟨t, Or.inr ⟨ht, i, hi, rfl⟩⟩)
      unfold capAtA; rw [he.1, he.2.1]; exact hsr
  have hCdt' : CdtRelA st Z.th s' σ1 Z.G :=
    ⟨X.j.1.cdt.tree.keepO (fun y hy => hslot' y (Or.inl hy)), X.j.1.cdt.cdt, X.j.1.cdt.cdt_slot,
     fun sl hsl => by unfold revA; rw [(hslot' _ (absSlot_w hsl)).2.2.2]; exact X.j.1.cdt.orig sl hsl,
     X.j.1.cdt.par_slot, fun a' p' hp' => by
       have hp_sl : SlotWA Z.th p' := by
         obtain ⟨sl, hsl, hsl_a⟩ := X.j.1.cdt.par_slot a' p' hp'
         have hcdt := X.j.1.cdt.cdt sl hsl; rw [hsl_a, hp'] at hcdt
         cases hq : σ.cdt sl with
         | none => rw [hq] at hcdt; cases hcdt
         | some q => rw [hq] at hcdt; simp only [Option.map_some, Option.some.injEq] at hcdt; rw [← hcdt]; exact absSlot_w (X.j.1.cdt.cdt_slot sl q hq).2
       unfold revA; rw [(hslot' p' hp_sl).2.2.2]; exact X.j.1.cdt.prev a' p' hp'⟩
  have hSch' : SchedRelA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s' σ1 m := {
    core := by rw [hcpu']; exact X.j.1.sch.core
    cpuCs := by rw [hcpu']; exact X.j.1.sch.cpuCs
    curOfW := fun c hc => by rw [nodeAt_ksb hksb', hnode_other c _ (hCs c hc) (by unfold layout.node.CUR_THREAD; decide) (by unfold layout.node.CUR_THREAD; decide) (fun _ => ⟨by unfold layout.node.CUR_THREAD layout.node.CUR_TIME; decide, by unfold layout.node.CUR_THREAD layout.node.CONSUMED; decide⟩)]; exact X.j.1.sch.curOfW c hc
    curScOfW := fun c hc => by rw [nodeAt_ksb hksb', hnode_other c _ (hCs c hc) (by unfold layout.node.CUR_SC; decide) (by unfold layout.node.CUR_SC; decide) (fun _ => ⟨by unfold layout.node.CUR_SC layout.node.CUR_TIME; decide, by unfold layout.node.CUR_SC layout.node.CONSUMED; decide⟩)]; exact X.j.1.sch.curScOfW c hc
    cur := X.j.1.sch.cur
    csc := X.j.1.sch.csc
    idle := by unfold LawfulStore.idleW; rw [hcpu', nodeAt_ksb hksb', hnode_other _ _ hcpu (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide) (fun _ => ⟨by unfold layout.node.IDLE_THREAD layout.node.CUR_TIME; decide, by unfold layout.node.IDLE_THREAD layout.node.CONSUMED; decide⟩)]; exact X.j.1.sch.idle
    idleOf := fun c hc => by rw [nodeAt_ksb hksb', hnode_other c _ (hCs c hc) (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide) (fun _ => ⟨by unfold layout.node.IDLE_THREAD layout.node.CUR_TIME; decide, by unfold layout.node.IDLE_THREAD layout.node.CONSUMED; decide⟩)]; exact X.j.1.sch.idleOf c hc
    idleScOf := fun c hc => by rw [nodeAt_ksb hksb', hnode_other c _ (hCs c hc) (by unfold layout.node.IDLE_SC; decide) (by unfold layout.node.IDLE_SC; decide) (fun _ => ⟨by unfold layout.node.IDLE_SC layout.node.CUR_TIME; decide, by unfold layout.node.IDLE_SC layout.node.CONSUMED; decide⟩)]; exact X.j.1.sch.idleScOf c hc
    act := by unfold LawfulStore.actionW; rw [hcpu', nodeAt_ksb hksb', hnode_other _ _ hcpu (by unfold layout.node.SCHED_ACTION; decide) (by unfold layout.node.SCHED_ACTION; decide) (fun _ => ⟨by unfold layout.node.SCHED_ACTION layout.node.CUR_TIME; decide, by unfold layout.node.SCHED_ACTION layout.node.CONSUMED; decide⟩)]; exact X.j.1.sch.act
    time := hcurTime'
    aff := fun t ht => by unfold affA; rw [htcb_eq t ht 3520#u64 (by decide) (by decide)]; exact X.j.1.sch.aff t ht
    affT := X.j.1.sch.affT
    tcb := fun t ht => by
      obtain ⟨xt, hk, hst, hsc⟩ := X.j.1.sch.tcb t ht
      exact ⟨xt, hk, by rw [stA_eq, htcb_eq t ht 3328#u64 (by decide) (by decide), ← stA_eq]; exact hst,
             by rw [scA_eq, htcb_eq t ht 3464#u64 (by decide) (by decide), ← scA_eq]; exact hsc⟩
    sc := fun c hc => by rw [hsc_eq c hc 24#u64 (by decide) (by decide)]; exact X.j.1.sch.sc c hc
    scOff := X.j.1.sch.scOff }
  have hIrq' : IrqRelA (L.mem s') (L.ksb s') σ1 :=
    ⟨fun i hi => by rw [hksb', hmem_other _ (hfa _ (.nslot _ (.irq i hi))) ((hClkDisj _ (Or.inl rfl)).2.2.2.2.2.2.2 i hi).symm ((hClkDisj _ (Or.inr rfl)).2.2.2.2.2.2.2 i hi).symm]; exact X.j.1.irq.st i hi,
     by rw [hksb']; exact X.j.1.irq.node, by rw [hksb']; exact X.j.1.irq.nodeHi⟩
  have hRest' : SchedRestA (L := L) Z s' σ1 m := {
    rq := fun p hp => by rw [hcpu']; exact X.j.1.rest.rq p hp
    rqDom := X.j.1.rest.rqDom
    rel := by rw [hcpu']; exact X.j.1.rest.rel
    consumed := hcons'
    repr := by rw [hcpu', nodeAt_ksb hksb', hnode_other _ _ hcpu (by unfold layout.node.REPROGRAM; decide) (by unfold layout.node.REPROGRAM; decide) (fun _ => ⟨by unfold layout.node.REPROGRAM layout.node.CUR_TIME; decide, by unfold layout.node.REPROGRAM layout.node.CONSUMED; decide⟩)]; exact X.j.1.rest.repr
    curDom := by rw [hksb', hmem_other _ (hfa _ (.nslot _ (.glob _ (Or.inl rfl)))) (hClkDisj _ (Or.inl rfl)).2.2.2.2.2.2.1.1.symm (hClkDisj _ (Or.inr rfl)).2.2.2.2.2.2.1.1.symm]; exact X.j.1.rest.curDom
    domTime := by
      simp only [σ1, fl4TimestampState, hnd, ↓reduceIte]
      rw [hksb', hmem_other _ (hfa _ (.nslot _ (.glob _ (Or.inr rfl)))) (hClkDisj _ (Or.inl rfl)).2.2.2.2.2.2.1.2.symm (hClkDisj _ (Or.inr rfl)).2.2.2.2.2.2.1.2.symm]
      exact X.j.1.rest.domTime
    prio := fun t ht => by
      obtain ⟨xt, hk, h1, h2, h3⟩ := X.j.1.rest.prio t ht
      exact ⟨xt, hk, h1,
             by unfold domA at h2 ⊢; rw [htcb_eq t ht 3432#u64 (by decide) (by decide)]; exact h2,
             by unfold prioA at h3 ⊢; rw [htcb_eq t ht 3448#u64 (by decide) (by decide)]; exact h3⟩
    scMem := fun t ht hne => by rw [scA_eq, htcb_eq t ht 3464#u64 (by decide) (by decide), ← scA_eq] at hne ⊢; exact X.j.1.rest.scMem t ht hne
    refillMax := fun c hc => by
      obtain ⟨y, n, hk, hrm⟩ := X.j.1.rest.refillMax c hc
      exact ⟨y, n, hk, by rw [hsc_eq c hc 72#u64 (by decide) (by decide)]; exact hrm⟩ }
  have hJ' : JAtZA (L := L) AR Z s' a1 σ1 m := {
    st := hSt', cdt := hCdt', sch := hSch', irq := hIrq', rest := hRest', ar := hAR1,
    place := by rw [hksb']; exact X.j.1.place,
    thT := X.j.1.thT, csN := X.j.1.csN,
    idleT := fun c hc => by rw [nodeAt_ksb hksb', hnode_other c _ (hCs c hc) (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide) (fun _ => ⟨by unfold layout.node.IDLE_THREAD layout.node.CUR_TIME; decide, by unfold layout.node.IDLE_THREAD layout.node.CONSUMED; decide⟩)]; exact X.j.1.idleT c hc
    idleC := fun c hc => by rw [nodeAt_ksb hksb', hnode_other c _ (hCs c hc) (by unfold layout.node.IDLE_SC; decide) (by unfold layout.node.IDLE_SC; decide) (fun _ => ⟨by unfold layout.node.IDLE_SC layout.node.CUR_TIME; decide, by unfold layout.node.IDLE_SC layout.node.CONSUMED; decide⟩)]; exact X.j.1.idleC c hc
    curT := fun c hc => by rw [nodeAt_ksb hksb', hnode_other c _ (hCs c hc) (by unfold layout.node.CUR_THREAD; decide) (by unfold layout.node.CUR_THREAD; decide) (fun _ => ⟨by unfold layout.node.CUR_THREAD layout.node.CUR_TIME; decide, by unfold layout.node.CUR_THREAD layout.node.CONSUMED; decide⟩)]; exact X.j.1.curT c hc
    cscC := fun c hc => by rw [nodeAt_ksb hksb', hnode_other c _ (hCs c hc) (by unfold layout.node.CUR_SC; decide) (by unfold layout.node.CUR_SC; decide) (fun _ => ⟨by unfold layout.node.CUR_SC layout.node.CUR_TIME; decide, by unfold layout.node.CUR_SC layout.node.CONSUMED; decide⟩)]; exact X.j.1.cscC c hc
    ksFit := by rw [hksb']; exact X.j.1.ksFit
    scOffD := X.j.1.scOffD
    cv := fun o ho => by unfold capAtA; rw [(hslot' o (Or.inl ho)).1, (hslot' o (Or.inl ho)).2.1]; exact X.j.1.cv o ho
    pml := fun y hy p mp asid hc => by unfold capAtA at hc; rw [(hslot' y (Or.inl hy)).1, (hslot' y (Or.inl hy)).2.1] at hc; exact X.j.1.pml y hy p mp asid hc
    vs := by
      rw [hksb']
      exact (X.j.1.vs.of_spec (σ' := σ1) rfl (fun _ _ => rfl)).of_mem
        (fun b hb => hmem_other b (hfa b (.nslot b (.vs b hb)))
          (fun e => (hClkDisj _ (Or.inl rfl)).2.2.2.2.1 (e ▸ hb))
          (fun e => (hClkDisj _ (Or.inr rfl)).2.2.2.2.1 (e ▸ hb)))
    ext :=
      (X.j.1.ext.of_spec (σ' := σ1) rfl (fun _ _ => rfl)).of_mem
        (fun b hb => hmem_other b (hfa b (.nslot b (.ext b hb)))
          (fun e => (hClkDisj _ (Or.inl rfl)).2.2.2.2.2.1 (e ▸ hb))
          (fun e => (hClkDisj _ (Or.inr rfl)).2.2.2.2.2.1 (e ▸ hb)))
    vsu := by
      rw [hksb']
      exact X.j.1.vsu.of_frame X.j.1.ext.xal (fun b hb => hb.elim
        (fun hb => hmem_other b (hfa b (.nslot b (.ext b hb)))
          (fun e => (hClkDisj _ (Or.inl rfl)).2.2.2.2.2.1 (e ▸ hb))
          (fun e => (hClkDisj _ (Or.inr rfl)).2.2.2.2.2.1 (e ▸ hb)))
        (fun hb => hmem_other b (hfa b (.nslot b (.vs b hb)))
          (fun e => (hClkDisj _ (Or.inl rfl)).2.2.2.2.1 (e ▸ hb))
          (fun e => (hClkDisj _ (Or.inr rfl)).2.2.2.2.1 (e ▸ hb))))
        ⟨rfl, fun _ _ => rfl⟩
        (PtClosedA.of_cap fun y hy => Or.inl (by
          unfold capAtA; rw [(hslot' y (Or.inl hy)).1, (hslot' y (Or.inl hy)).2.1])) }
  have hVcCore' : VcpuCoreA (L := L) Z s' σ1 :=
    ⟨fun v hv => let ⟨xv, hk, h1, h2⟩ := X.vcpu.core.obj v hv; ⟨xv, hk, by rw [← wa_zeroA v, hvc_eq v hv 0#u64 (by decide) (by decide), wa_zeroA]; exact h1, by rw [hvc_eq v hv 24#u64 (by decide) (by decide)]; exact h2⟩,
     X.vcpu.core.back,
     fun t ht => let ⟨xt, hk, h1, h2⟩ := X.vcpu.core.tcb t ht; ⟨xt, hk, by rw [htcb_eq t ht 3664#u64 (by decide) (by decide)]; exact h1, by rw [runVcpuA_eq, htcb_eq t ht 3672#u64 (by decide) (by decide), ← runVcpuA_eq]; exact h2⟩,
     fun y hy p hc => by have he := hslot' y (Or.inl hy); unfold capAtA at hc; rw [he.1, he.2.1] at hc; exact X.vcpu.core.cap y hy p hc⟩
  have hS2' : Stage2CoreA (L := L) Z s' σ1 :=
    ⟨X.j.2.2.1.obj, X.j.2.2.1.back, fun y hy p l mp asid va hc => by
      have he := hslot' y (Or.inl hy); unfold capAtA at hc; rw [he.1, he.2.1] at hc; exact X.j.2.2.1.cap y hy p l mp asid va hc⟩
  have hHV' : HighVSpaceCoreA (L := L) Z s' σ1 :=
    ⟨X.j.2.2.2.obj, X.j.2.2.2.back, fun y hy p mp asid hc => by
      have he := hslot' y (Or.inl hy); unfold capAtA at hc; rw [he.1, he.2.1] at hc; exact X.j.2.2.2.cap y hy p mp asid hc⟩
  have hTr' : TreeA st OS Z.G.chains Z.G.par s' := X.tr.keepO hos'
  have hCar' : CarryA Z (L.mem s') σ1 :=
    ⟨X.car.1.of_capsA rfl (fun _ h => h) (fun _ h => h) (fun y hy => Or.inl (hcap_os y (hsub y hy))),
     X.car.2.of_keepA (fun _ _ _ h => ⟨_, h⟩) (fun _ _ h => ⟨_, h⟩) fun y hy => by rw [hcap_os y ((X.tr.lk.members y).1 hy).1]; exact CapFinEqA.refl _⟩
  have hV' : VcpuRelA (L := L) Z OS Ub s' σ1 :=
    ⟨hVcCore',
     fun v hv => by rw [hvc_eq v hv 8#u64 (by decide) (by decide)]; exact X.vcpu.owner v hv,
     fun v hv x hkx => by rw [hvc_eq v hv 16#u64 (by decide) (by decide)]; exact X.vcpu.vppi v hv x hkx,
     fun v hv x hkx => by rw [hvc_eq v hv 32#u64 (by decide) (by decide)]; exact X.vcpu.runOff v hv x hkx,
     fun v hv x hkx => by rw [hvc_eq v hv 40#u64 (by decide) (by decide)]; exact X.vcpu.runOut v hv x hkx,
     fun v hv x hkx i hi => by rw [vcpuRegWA, hvc_eq v hv (vcpuRegOffA i) (by rw [vcpuRegOffA_val hi]; omega) (by rw [vcpuRegOffA_val hi]; omega)]; exact X.vcpu.regs v hv x hkx i hi,
     fun v hv t ht hne => by rw [← wa_zeroA v, hvc_eq v hv 0#u64 (by decide) (by decide), wa_zeroA] at ht; obtain ⟨h1, h2⟩ := X.vcpu.bind_v2t v hv t ht hne; exact ⟨h1, by rw [htcb_eq t h1 3664#u64 (by decide) (by decide)]; exact h2⟩,
     fun t ht v hv hne => by rw [htcb_eq t ht 3664#u64 (by decide) (by decide)] at hv; obtain ⟨h1, h2⟩ := X.vcpu.bind_t2v t ht v hv hne; exact ⟨h1, by rw [← wa_zeroA v, hvc_eq v h1 0#u64 (by decide) (by decide), wa_zeroA]; exact h2⟩,
     fun v hv c hc hne => by rw [hvc_eq v hv 24#u64 (by decide) (by decide)] at hc; obtain ⟨h1, h2⟩ := X.vcpu.run_v2c v hv c hc hne; exact ⟨h1, by rw [runVcpuA_eq, htcb_eq c h1 3672#u64 (by decide) (by decide), ← runVcpuA_eq]; exact h2⟩,
     fun c hc v hv hne => by rw [runVcpuA_eq, htcb_eq c hc 3672#u64 (by decide) (by decide), ← runVcpuA_eq] at hv; obtain ⟨h1, h2⟩ := X.vcpu.run_c2v c hc v hv hne; exact ⟨h1, by rw [hvc_eq v h1 24#u64 (by decide) (by decide)]; exact h2⟩,
     fun c hc hne => by rw [runVcpuA_eq, htcb_eq c hc 3672#u64 (by decide) (by decide), ← runVcpuA_eq] at hne; rw [stA_eq, htcb_eq c hc 3328#u64 (by decide) (by decide), ← stA_eq]; exact X.vcpu.run_state c hc hne,
     fun t ht hne => by rw [htcb_eq t ht 3664#u64 (by decide) (by decide)] at hne; rw [runVcpuA_eq, htcb_eq t ht 3672#u64 (by decide) (by decide), ← runVcpuA_eq]; exact X.vcpu.bind_run_disj t ht hne,
     fun c hc => by
       have hid : L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) := by
         rw [nodeAt_ksb hksb']; exact hnode_other c _ (hCs c hc) (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide) (fun _ => ⟨by unfold layout.node.IDLE_THREAD layout.node.CUR_TIME; decide, by unfold layout.node.IDLE_THREAD layout.node.CONSUMED; decide⟩)
       rw [hid, htcb_eq _ (X.j.1.idleT c hc) 3664#u64 (by decide) (by decide), runVcpuA_eq, htcb_eq _ (X.j.1.idleT c hc) 3672#u64 (by decide) (by decide), ← runVcpuA_eq]
       exact X.vcpu.idle_no_vcpu c hc,
     fun v hv hact => by
       rw [← wa_zeroA v, hvc_eq v hv 0#u64 (by decide) (by decide), wa_zeroA, hvc_eq v hv 24#u64 (by decide) (by decide)] at hact
       obtain ⟨y, hy, hc⟩ := X.vcpu.live v hv hact
       exact ⟨y, hy, by rw [hcap_os y hy]; exact hc⟩,
     X.vcpu.arch, by rw [hksb']; exact X.vcpu.place⟩
  have hF' : FrameMemRelA Z OS Ub (L.ksb s') (L.mem s') σ1.machineState.underlyingMemory :=
    ⟨X.fmem.aligned,
     fun b hb => by
       have hfit := X.j.1.ksFit
       have hne_clk : ∀ k : U64, k.val < 128 → b ≠ L.nodeA s k := fun k hk e => by
         obtain ⟨ko, hko, hkeq⟩ := nodeAt_eq_wa_ksbA (L := L) s (L.cpu s) k hcpu (by omega)
         have hv_val : (wa (L.ksb s) ko).val = (L.ksb s).val + ko.val := by rw [wa_valP, Nat.mod_eq_of_lt (by omega)]
         exact X.fmem.disj_ks b hb (by rw [e]; unfold LawfulStore.nodeA; rw [hkeq, hv_val]; omega)
       rw [hmem_other b (X.fmem.aligned b hb) (hne_clk layout.node.CUR_TIME (by unfold layout.node.CUR_TIME; decide)) (hne_clk layout.node.CONSUMED (by unfold layout.node.CONSUMED; decide))]
       exact X.fmem.agree b hb,
     fun y hy ptr sz r mp s2 asid va hcap => by rw [hcap_os y hy] at hcap; exact X.fmem.frames y hy ptr sz r mp s2 asid va hcap,
     X.fmem.disj_os, X.fmem.disj_slots, X.fmem.disj_tcb, X.fmem.disj_sc, by rw [hksb']; exact X.fmem.disj_ks⟩
  have hR' : TcbRegsRelA (L.mem s') σ1 Z.T := fun t ht x hkx r => by
    obtain ⟨hK, hreg⟩ := regA_eq_wa_KA t r
    rw [hreg, htcb_eq t ht _ (by have := regIdxA_lt r; omega) (by omega), ← hreg]; exact X.regs t ht x hkx r
  refine ⟨σ1, hsp, rfl, ⟨⟨hJ', ⟨hVcCore', hS2', hHV'⟩⟩, hTr', hCar', hV', hF', hR'⟩, hcl1, hksb', hcpu',
    ⟨hos',
     fun t ht => ⟨by rw [inqA_eq, htcb_eq t ht 3592#u64 (by decide) (by decide), ← inqA_eq],
                  by rw [scA_eq, htcb_eq t ht 3464#u64 (by decide) (by decide), ← scA_eq]⟩,
     fun c hc => by rw [maxA_eqA, hsc_eq c hc 72#u64 (by decide) (by decide), ← maxA_eqA],
     fun c hc => by rw [nodeAt_ksb hksb']; exact hnode_other c _ (hCs c hc) (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide) (fun _ => ⟨by unfold layout.node.IDLE_THREAD layout.node.CUR_TIME; decide, by unfold layout.node.IDLE_THREAD layout.node.CONSUMED; decide⟩),
     fun _ h => h,
     fun u hu h => by rwa [runVcpuA_eq, htcb_eq u hu 3672#u64 (by decide) (by decide), ← runVcpuA_eq] at h⟩,
    hmem_other⟩


end run_exits

end
end Fl4ProofsA64.P3.Vcpu
