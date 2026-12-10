import Fl4ProofsA64.P1.S1aActVppiW31
import Fl4ProofsA64.P1.S1aActRunExh

/-!
P1 (aarch64, Wave 32 slot 1): **the VPPI run-exit entry with an insufficient budget.** `handle_vcpu_run_vppi` is `update_timestamp; [mask the run VCPU's
`VPPI_MASKED` word]; mask_irq; complete_run; check_budget; finish`. The budget check follows `complete_run`, so the exhausted branch is
`syscall.handle_vcpu_run_exit.exh.entD`'s over the state after the optional `VPPI_MASKED` write:

* **`syscall.handle_vcpu_run_vppi.exh.entD` / `.exit`**: the `VPPI_MASKED` write keeps the `OS` words (`RunW.osk`: a VCPU word, `VcW`) and `CurKeep`
  (S1aActVppiW31's `curKeep_vcwr`), `complete_run.curRun` (S1aActRunExh) gives `CurRun` and the `OS` words after `complete_run`, `check_budget.exh`
  (S1aActExh) charges the budget (timeout fault included), `finish.entDK`. Per-run premise: `S1aActVppiW31`'s `hpre` with `¬ BudgetSuff` in place of `BudgetSuff`
  (`RunVcpuInv`, `SysPlace` after `update_timestamp`). **[V?]** (no witness).

Premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv`. No [S] / [W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

set_option maxHeartbeats 16000000 in
/-- **The VPPI run-exit entry with an insufficient budget, with the exit chain** (module docstring). -/
theorem syscall.handle_vcpu_run_vppi.exh.entD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq_id : U64) (D : CD Ub s) (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s)
    (ni : L.idleW s ≠ L.curW s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => RunVcpuInv st H.tcbs s1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
      ∀ s2, (s2 = s1 ∨ s2 = L.wr s1 (wa (L.mem s1 (wa (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED)
          (L.mem s1 (wa (L.mem s1 (wa (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED) ||| 1#u64)) →
        machine.Store.cur_cpu st s2 ⦃ c => layout.irq.of irq_id c ⦃ i3 => machine.Arch.mask_irq ar a1 i3 true ⦃ a2 =>
          vcpu.complete_run st ar s2 a2 (L.curW s1) fl4_abi.consts.vcpu_run_stop.VPPI irq_id 0#u64 0#u64 ⦃ s3 a3 =>
            ¬ BudgetSuff st ar s3 a3 ⦄ ⦄ ⦄ ⦄ ⦄) :
    syscall.handle_vcpu_run_vppi st ar s a irq_id ⦃ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  unfold syscall.handle_vcpu_run_vppi
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.update_timestamp.chainDK hA a D) hpre)
    (sched.update_timestamp.curKeep hA a D)) ?_
  rintro ⟨s1, a1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨⟨⟨Ub1, hs1, D1, k1⟩, hRV1, Pz, hre⟩, ck⟩ := h1
  have C1 : CurRun st s1 := hC.of_keep ck
  have ni1 : L.idleW s1 ≠ L.curW s1 := by rw [ck.1, ck.2.1]; exact ni
  have f := C1 ni1
  have hna : ∀ y ∈ H.tcbs, L.actionW s1 ≠ y := fun y hy e =>
    ne0_of_heap D1.ch.sys.ly.h0 hy (by rw [← e]; exact f.1)
  have hnb : ¬ BlockedR (L.mem s1 (stA (L.curW s1))) := fun h => h.elim f.2.2.1 f.2.2.2.1
  have hsA1 : SchedAct st s1 := SchedAct.ofCurKeep (SchedAct.ofCurRun hC) ck
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have ect' : ct = L.curW s1 := ect
  subst ect'
  have I := D1.I
  have hct : L.curW s1 ∈ H.tcbs := D1.ch.blk.1.choose_spec.choose_spec.curT
  rw [eq_of_spec_fd layout.tcb.RUN_VCPU.spec]
  simp only [lift, bind_ok, L.read_eq]
  refine WP.spec_bind (Pₘ := fun s2 =>
    (s2 = s1 ∨ s2 = L.wr s1 (wa (L.mem s1 (wa (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED)
        (L.mem s1 (wa (L.mem s1 (wa (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED) ||| 1#u64)) ∧
      L.ksb s2 = L.ksb s1 ∧ CurKeep st s1 s2 ∧ OSKeep st OS s1 s2 ∧ ∃ Ub2, Ub2 ⊆ Ub1 ∧ CD Ub2 s2 ∧ RunVcpuInv st H.tcbs s2) ?_ ?_
  · have ok1 : (ok s1 : Result S) ⦃ s2 =>
        (s2 = s1 ∨ s2 = L.wr s1 (wa (L.mem s1 (wa (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED)
            (L.mem s1 (wa (L.mem s1 (wa (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED) ||| 1#u64)) ∧
          L.ksb s2 = L.ksb s1 ∧ CurKeep st s1 s2 ∧ OSKeep st OS s1 s2 ∧ ∃ Ub2, Ub2 ⊆ Ub1 ∧ CD Ub2 s2 ∧ RunVcpuInv st H.tcbs s2 ⦄ :=
      (WP.spec_ok _).2 ⟨Or.inl rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, OSKeep.rfl' s1, Ub1, subset_rfl, D1, hRV1⟩
    split
    · rename_i hv0
      split
      · have hvc : L.mem s1 (wa (L.curW s1) 3672#u64) ∈ Vc :=
          (I.vty.run _ hct).resolve_left (bne_iff_ne.mp hv0)
        simp only [lift, bind_ok, L.read_eq, L.write_eq]
        obtain ⟨Ub2, hs2, D2, -, -, -, -, hRV2⟩ := rpwvh_write (v := L.mem s1 (wa (L.curW s1) 3672#u64))
          (L.mem s1 (wa (L.mem s1 (wa (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED) ||| 1#u64) D1 Pz hvc f.2.1 hRV1
          f.2.2.2.2.2.2 hna hnb
        have hx := ((I.vty.obj _ hvc).1) vcpu.VPPI_MASKED (by simp [vcpu.VPPI_MASKED]) (by simp [vcpu.VPPI_MASKED])
        have w := writesIn_wr (st := st) (s := s1)
          (v := L.mem s1 (wa (L.mem s1 (wa (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED) ||| 1#u64) hx.1
        have osk : OSKeep st OS s1 (L.wr s1 (wa (L.mem s1 (wa (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED)
            (L.mem s1 (wa (L.mem s1 (wa (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED) ||| 1#u64)) :=
          RunW.osk (sd := s1) (Vc := Vc) I D1.ch.blk (w.mono fun b e => Or.inl (Or.inl (Or.inr (Or.inr
            (by rw [e]; exact vcw_of hvc (by simp [vcpu.VPPI_MASKED]) (by simp [vcpu.VPPI_MASKED]))))))
        exact (WP.spec_ok _).2 ⟨Or.inr rfl, L.ksb_wr _ _ _, curKeep_vcwr D1 hvc _, osk, Ub2, hs2, D2, hRV2⟩
      · exact ok1
    · exact ok1
  · rintro s2 ⟨hcase, k2, ck2, osk12, Ub2, hs2, D2, hRV2⟩
    have C2 : CurRun st s2 := C1.of_keep ck2
    have ni2 : L.idleW s2 ≠ L.curW s2 := by rw [ck2.1, ck2.2.1]; exact ni1
    have g := C2 ni2
    have hcur : L.curW s2 = L.curW s1 := ck2.1
    have hna2 : ∀ y ∈ H.tcbs, L.actionW s2 ≠ y := fun y hy e =>
      ne0_of_heap D2.ch.sys.ly.h0 hy (by rw [← e]; exact g.1)
    have hnb2 : ¬ BlockedR (L.mem s2 (stA (L.curW s2))) := fun h => h.elim g.2.2.1 g.2.2.2.1
    have hsA2 : SchedAct st s2 := SchedAct.ofCurKeep hsA1 ck2
    refine WP.spec_bind (hre s2 hcase) fun c hc => ?_
    refine WP.spec_bind hc fun i3 hi3 => ?_
    refine WP.spec_bind hi3 fun a2 ha2 => ?_
    have key := WP.spec_and (WP.spec_and
      (eek_completeRun_chainDK hA a2 fl4_abi.consts.vcpu_run_stop.VPPI irq_id 0#u64 0#u64 D2 g.2.2.2.2.2.2 hna2 hnb2 hRV2)
      (vcpu.complete_run.curRun hA a2 fl4_abi.consts.vcpu_run_stop.VPPI irq_id 0#u64 0#u64 D2 g.2.2.2.2.2.2 hna2 hnb2 hRV2 C2 ni2))
      (vcpu.complete_run.schedRv hA a2 fl4_abi.consts.vcpu_run_stop.VPPI irq_id 0#u64 0#u64 D2 g.2.2.2.2.2.2 hna2 hnb2 hRV2 hsA2)
    rw [hcur] at key
    refine WP.spec_bind (WP.spec_and key ha2) ?_
    rintro ⟨s3, a3⟩ h3
    simp only [WP.uncurry'_pair] at h3
    obtain ⟨⟨⟨⟨Ac3, Ub3, hs3, D3, k3⟩, C3, osk23, ec3, ei3⟩, hsA3, hRV3⟩, hx3⟩ := h3
    have ni3 : L.idleW s3 ≠ L.curW s3 := by rw [ec3, ei3, ← hcur]; exact ni2
    have g3 := C3 ni3
    have hB := D3.ch.blk
    have Pz3 := Pz.keepO (osk12.trans' osk23) (k3.trans k2)
    refine WP.spec_bind (sched.check_budget.exh hA a3 D3.I D3.ch.sys D3.ch.sym hB D3.ch.hks Pz3 g3.2.2.2.2.2.2
      (na_of_act D3.ch.sys hB g3.1) (cur_ac hB.2.1 (BlkOK.curMem hB) g3.1 g3.2.2.2.2.2.2).2
      (CanBlock.ofCur D3.ch.sys hB C3 ni3) hRV3 hsA3 D3.ch.hc0 hx3) ?_
    rintro ⟨b, s4, a4⟩ h4
    simp only [WP.uncurry'_pair] at h4
    obtain ⟨-, P4, hsA4, hRV4, -⟩ := h4
    obtain ⟨Ub4, hs4, D4⟩ := S1aChainD.ofRpPI D3 P4
    exact WP.spec_mono (finish.entDK hA a4 D4 hRV4 hsA4 hU ((RpPI.ksb P4).trans (k3.trans (k2.trans k1)))) fun r hr => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at hr ⊢
      obtain ⟨h1, Ac', Ub', hsub, c⟩ := hr
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, Ac', Ub', fun x hx => hs1 (hs2 (hs3 (hs4 (hsub hx)))), c⟩

/-- **The VPPI run-exit entry with an insufficient budget, from an entry state, ends in an exit state** (module docstring). -/
theorem syscall.handle_vcpu_run_vppi.exh.exit (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq_id : U64)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => RunVcpuInv st H.tcbs s1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
      ∀ s2, (s2 = s1 ∨ s2 = L.wr s1 (wa (L.mem s1 (wa (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED)
          (L.mem s1 (wa (L.mem s1 (wa (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED) ||| 1#u64)) →
        machine.Store.cur_cpu st s2 ⦃ c => layout.irq.of irq_id c ⦃ i3 => machine.Arch.mask_irq ar a1 i3 true ⦃ a2 =>
          vcpu.complete_run st ar s2 a2 (L.curW s1) fl4_abi.consts.vcpu_run_stop.VPPI irq_id 0#u64 0#u64 ⦃ s3 a3 =>
            ¬ BudgetSuff st ar s3 a3 ⦄ ⦄ ⦄ ⦄ ⦄) :
    syscall.handle_vcpu_run_vppi st ar s a irq_id ⦃ s' _ =>
      S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, -, hU, hC, ni, -⟩ := E
  refine WP.spec_mono (syscall.handle_vcpu_run_vppi.exh.entD hA a irq_id D hU hC ni hpre) fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact S1aExitState.ofEntD h

end Fl4ProofsA64.P1.W7.R.ST
