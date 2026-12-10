/-
P1 (aarch64, A64-P1 entry composition, Wave-12 slot 4): **the VPPI run-exit entry into `syscall.finish.chain`** (prefix `rpwvh_`).

`syscall.handle_vcpu_run_vppi.chain`: `update_timestamp.chainD`, `cur_thread`, the run VCPU's `VPPI_MASKED` word (written only when the run VCPU is
set and `irq = TIMER_ID`: the chain survives it by the `handle_vppi_event.chainD` argument, `blk_of_capw` + `VcTy.wrMasked`), `mask_irq`,
`complete_run.chainD`, `check_budget` (`BudgetSuff`), `finish.chain`.
Per-run premises as `S1aEntryTop`: facts about the states this very run reaches, here at the one state after the write, which is the state
before it or its `VPPI_MASKED` write (`hre`: the rest of the run up to and including `complete_run`, in the same nested `⦃ ⦄` form). No new `[S]`. New file only.
Wave 21 (rule R): also hosts `handle_vcpu_run_vppi.chainK` (from `S1aEntryEntKA2`); `handle_vcpu_run_vppi.chain` is its corollary.
-/
import Fl4ProofsA64.P1.S1aEntryRpWVE

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s

set_option maxHeartbeats 16000000 in
/-- **A `VPPI_MASKED` write of a run VCPU keeps the chain state and the facts `complete_run` reads** (the write of `handle_vppi_event.chainD`). -/
theorem rpwvh_write {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} {v : U64} (val : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hvc : v ∈ Vc)
    (hrn : Runnable (L.mem s (stA (L.curW s)))) (hRV : RunVcpuInv st H.tcbs s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s))) (hna : ∀ y ∈ H.tcbs, L.actionW s ≠ y)
    (hnb : ¬ BlockedR (L.mem s (stA (L.curW s)))) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty (L.wr s (wa v vcpu.VPPI_MASKED) val) ∧
      L.curW (L.wr s (wa v vcpu.VPPI_MASKED) val) = L.curW s ∧
      (L.mem (L.wr s (wa v vcpu.VPPI_MASKED) val) (scA (L.curW s)) ≠ 0#u64 →
        L.cscW (L.wr s (wa v vcpu.VPPI_MASKED) val) = L.mem (L.wr s (wa v vcpu.VPPI_MASKED) val) (scA (L.curW s))) ∧
      (∀ y ∈ H.tcbs, L.actionW (L.wr s (wa v vcpu.VPPI_MASKED) val) ≠ y) ∧
      ¬ BlockedR (L.mem (L.wr s (wa v vcpu.VPPI_MASKED) val) (stA (L.curW s))) ∧
      RunVcpuInv st H.tcbs (L.wr s (wa v vcpu.VPPI_MASKED) val) := by
  have I := D.I
  have B := D.ch.sys
  have Y := D.ch.sym
  have h := D.ch.blk
  have hks := D.ch.hks
  have q := h.1.choose_spec.choose_spec
  have hct : L.curW s ∈ H.tcbs := q.curT
  have hw : VcWords H.omega H.frame v := (I.vty.obj v hvc).1
  have hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => ⟨(I.vty.w hb).2.1, (I.vty.w hb).2.2⟩
  have hx := hw vcpu.VPPI_MASKED (by simp [vcpu.VPPI_MASKED]) (by simp [vcpu.VPPI_MASKED])
  have w := writesIn_wr (st := st) (s := s) (v := val) hx.1
  obtain ⟨b1, -, ecw, ec1, ea1, fl1, -, -⟩ :=
    Fl4ProofsA64.P1.blk_of_capw h w fun b e => by subst e; exact Or.inr ⟨hx.2.1, hx.2.2⟩
  have d : DFB st H Cs (L.curW s) ∅ (VcW Vc) s (L.wr s (wa v vcpu.VPPI_MASKED) val) :=
    DFB.ofBw (LvC.of_blk h) (w.mono fun b e => by
      rw [e]; exact vcw_of hvc (by simp [vcpu.VPPI_MASKED]) (by simp [vcpu.VPPI_MASKED])) hWv
  have hS := SysL.dfB Pz (BlkOK.bxi h) hrn (fun _ h => absurd h (Set.notMem_empty _))
    (fun b hb => (I.vty.w hb).2) (fun x hx b h1 h2 hv => I.del.vc.os b hv ⟨x, hx, h1, h2⟩) B Y d
  have f : WritesIn st s (L.wr s (wa v vcpu.VPPI_MASKED) val) (RunW st H Cs Vc OS s s) :=
    d.w.mono fun b hb => dfbv_runW hb
  obtain ⟨-, tk, ak⟩ := ArmQIAt.ofRunW0 I B hks Pz.core0 h f hS b1
  have k := RunW.osk I h f
  have st1 : ∀ y ∈ H.tcbs, L.mem (L.wr s (wa v vcpu.VPPI_MASKED) val) (stA y) = L.mem s (stA y) :=
    fun y hy => by rw [stA_eq]; exact fl1 y hy _ (by simp) (by simp) (by simp)
  have sc1 : L.mem (L.wr s (wa v vcpu.VPPI_MASKED) val) (scA (L.curW s)) = L.mem s (scA (L.curW s)) := by
    rw [scA_eq]; exact fl1 _ hct _ (by simp) (by simp) (by simp)
  have R1 : RpW st H Cs OS Vc ia ie Ac s (L.wr s (wa v vcpu.VPPI_MASKED) val) :=
    ⟨hS.1, hS.2, b1, XC.keep k tk, XV.keep ak k, (RpW.start (Vc := Vc) (Ac := Ac) B Y h).xs.keep fun z hz => k.capA hz⟩
  have hv1 := VcTy.wrMasked I.del.vc I.vty q hvc (val := val)
  have ir1 : IrqN st (L.ksb (L.wr s (wa v vcpu.VPPI_MASKED) val)) (L.wr s (wa v vcpu.VPPI_MASKED) val) := by
    rw [L.ksb_wr]; exact I.irq.oka I.del.irq (OKA.of_osk k)
  obtain ⟨Ubm, hsm, Cm⟩ := D.ch.ofRpPost R1.post
  exact ⟨Ubm, hsm, ⟨Cm, DelIn.ofCarryTy I R1.xc R1.xv hv1 ir1⟩, ecw,
    fun hne => by rw [ec1, sc1]; exact hcsc (by rwa [sc1] at hne), fun y hy => by rw [ea1]; exact hna y hy,
    by rw [st1 _ hct]; exact hnb, hRV.keep st1 fun y hy => fl1 y hy 3672#u64 (by simp) (by simp) (by simp)⟩

set_option maxHeartbeats 16000000 in
/-- **The VPPI run-exit entry maps a chain state with `DelIn` to a chain state, the kernel base kept** (`rpwvh_write` is one `L.wr`:
`L.ksb_wr`). -/
theorem syscall.handle_vcpu_run_vppi.chainK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq_id : U64) (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 =>
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ Runnable (L.mem s1 (stA (L.curW s1))) ∧
      (L.mem s1 (scA (L.curW s1)) ≠ 0#u64 → L.cscW s1 = L.mem s1 (scA (L.curW s1))) ∧
      (∀ y ∈ H.tcbs, L.actionW s1 ≠ y) ∧ ¬ BlockedR (L.mem s1 (stA (L.curW s1))) ∧ RunVcpuInv st H.tcbs s1 ∧
      ∀ s2, (s2 = s1 ∨ ∃ v val, s2 = L.wr s1 (wa v vcpu.VPPI_MASKED) val) →
        machine.Store.cur_cpu st s2 ⦃ c => layout.irq.of irq_id c ⦃ i3 => machine.Arch.mask_irq ar a1 i3 true ⦃ a2 =>
          vcpu.complete_run st ar s2 a2 (L.curW s1) fl4_abi.consts.vcpu_run_stop.VPPI irq_id 0#u64 0#u64 ⦃ s3 a3 =>
            BudgetSuff st ar s3 a3 ∧ RunVcpuInv st H.tcbs s3 ⦄ ⦄ ⦄ ⦄ ⦄) :
    syscall.handle_vcpu_run_vppi st ar s a irq_id ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ := by
  unfold syscall.handle_vcpu_run_vppi
  refine WP.spec_bind (WP.spec_and (sched.update_timestamp.chainDK hA a D) hpre) ?_
  rintro ⟨s1, a1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨⟨Ub1, hs1, D1, k1⟩, Pz, hrn, hcsc, hna, hnb, hRV1, hre⟩ := h1
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have ect' : ct = L.curW s1 := ect
  subst ect'
  have I := D1.I
  have hct : L.curW s1 ∈ H.tcbs := D1.ch.blk.1.choose_spec.choose_spec.curT
  rw [eq_of_spec_fd layout.tcb.RUN_VCPU.spec]
  simp only [lift, bind_ok, L.read_eq]
  refine WP.spec_bind (Pₘ := fun s2 => (s2 = s1 ∨ ∃ v val, s2 = L.wr s1 (wa v vcpu.VPPI_MASKED) val) ∧ L.ksb s2 = L.ksb s1 ∧
    ∃ Ub2, Ub2 ⊆ Ub1 ∧ CD Ub2 s2 ∧
      L.curW s2 = L.curW s1 ∧ (L.mem s2 (scA (L.curW s1)) ≠ 0#u64 → L.cscW s2 = L.mem s2 (scA (L.curW s1))) ∧
      (∀ y ∈ H.tcbs, L.actionW s2 ≠ y) ∧ ¬ BlockedR (L.mem s2 (stA (L.curW s1))) ∧ RunVcpuInv st H.tcbs s2) ?_ ?_
  · have ok1 : (ok s1 : Result S) ⦃ s2 => (s2 = s1 ∨ ∃ v val, s2 = L.wr s1 (wa v vcpu.VPPI_MASKED) val) ∧ L.ksb s2 = L.ksb s1 ∧
        ∃ Ub2, Ub2 ⊆ Ub1 ∧ CD Ub2 s2 ∧
          L.curW s2 = L.curW s1 ∧ (L.mem s2 (scA (L.curW s1)) ≠ 0#u64 → L.cscW s2 = L.mem s2 (scA (L.curW s1))) ∧
          (∀ y ∈ H.tcbs, L.actionW s2 ≠ y) ∧ ¬ BlockedR (L.mem s2 (stA (L.curW s1))) ∧ RunVcpuInv st H.tcbs s2 ⦄ :=
      (WP.spec_ok _).2 ⟨Or.inl rfl, rfl, Ub1, subset_rfl, D1, rfl, hcsc, hna, hnb, hRV1⟩
    split
    · rename_i hv0
      split
      · rename_i hirq
        have hvc : L.mem s1 (wa (L.curW s1) 3672#u64) ∈ Vc :=
          (I.vty.run _ hct).resolve_left (bne_iff_ne.mp hv0)
        simp only [lift, bind_ok, L.read_eq, L.write_eq]
        obtain ⟨Ub2, hs2, D2, e2⟩ := rpwvh_write (v := L.mem s1 (wa (L.curW s1) 3672#u64)) _ D1 Pz hvc hrn hRV1 hcsc hna hnb
        exact (WP.spec_ok _).2 ⟨Or.inr ⟨_, _, rfl⟩, L.ksb_wr _ _ _, Ub2, hs2, D2, e2⟩
      · exact ok1
    · exact ok1
  · rintro s2 ⟨hcase, k2, Ub2, hs2, D2, hcur, hcsc2, hna2, hnb2, hRV2⟩
    refine WP.spec_bind (hre s2 hcase) fun c hc => ?_
    refine WP.spec_bind hc fun i3 hi3 => ?_
    refine WP.spec_bind hi3 fun a2 ha2 => ?_
    have key := eek_completeRun_chainDK hA a2 fl4_abi.consts.vcpu_run_stop.VPPI irq_id 0#u64 0#u64 D2
      (by rw [hcur]; exact hcsc2) hna2 (by rw [hcur]; exact hnb2) hRV2
    rw [hcur] at key
    refine WP.spec_bind (WP.spec_and key ha2) ?_
    rintro ⟨s3, a3⟩ h3
    simp only [WP.uncurry'_pair] at h3
    obtain ⟨⟨Ac3, Ub3, hs3, D3, k3⟩, hsuf, hRV3⟩ := h3
    refine WP.spec_bind (sched.check_budget.suff hsuf) ?_
    rintro ⟨b, s4, a4⟩ ⟨e1, e2⟩
    simp only at e1 e2
    subst e1 e2
    refine WP.spec_mono (syscall.finish.chainK hA a4 D3 hRV3) fun r hr => ?_
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at hr ⊢
    obtain ⟨Ac', Ub', hs, c, k⟩ := hr
    exact ⟨Ac', Ub', fun x hx => hs1 (hs2 (hs3 (hs hx))), c, k.trans (k3.trans (k2.trans k1))⟩

set_option maxHeartbeats 16000000 in
/-- **The VPPI run-exit entry maps a chain state with `DelIn` to a chain state.** -/
theorem syscall.handle_vcpu_run_vppi.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq_id : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 =>
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ Runnable (L.mem s1 (stA (L.curW s1))) ∧
      (L.mem s1 (scA (L.curW s1)) ≠ 0#u64 → L.cscW s1 = L.mem s1 (scA (L.curW s1))) ∧
      (∀ y ∈ H.tcbs, L.actionW s1 ≠ y) ∧ ¬ BlockedR (L.mem s1 (stA (L.curW s1))) ∧ RunVcpuInv st H.tcbs s1 ∧
      ∀ s2, (s2 = s1 ∨ ∃ v val, s2 = L.wr s1 (wa v vcpu.VPPI_MASKED) val) →
        machine.Store.cur_cpu st s2 ⦃ c => layout.irq.of irq_id c ⦃ i3 => machine.Arch.mask_irq ar a1 i3 true ⦃ a2 =>
          vcpu.complete_run st ar s2 a2 (L.curW s1) fl4_abi.consts.vcpu_run_stop.VPPI irq_id 0#u64 0#u64 ⦃ s3 a3 =>
            BudgetSuff st ar s3 a3 ∧ RunVcpuInv st H.tcbs s3 ⦄ ⦄ ⦄ ⦄ ⦄) :
    syscall.handle_vcpu_run_vppi st ar s a irq_id ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  refine WP.spec_mono (syscall.handle_vcpu_run_vppi.chainK hA a irq_id D hpre) ?_
  rintro ⟨s', a'⟩ ⟨Ac', Ub', hs, c, -⟩
  exact ⟨Ac', Ub', hs, c⟩

end Fl4ProofsA64.P1.W7.R.ST
