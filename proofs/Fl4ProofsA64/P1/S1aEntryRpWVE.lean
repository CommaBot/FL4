/-
P1 (aarch64, A64-P1 entry composition, Wave-11 slot 2, Stage (iii-b)): **the entry tops through `complete_run` / `handle_vgic_maintenance` /
`handle_vppi_event` into `syscall.finish.chain`** (prefix `rpwve_`).

* **`syscall.handle_vgic_maintenance_entry.chain`**: `update_timestamp.chainD`, `check_budget` (the sufficient-budget path `BudgetSuff`),
  S1aEntryRpWVB's `handle_vgic_maintenance.chainD`, `finish.chain`.
* **`syscall.handle_vcpu_run_exit.chain`**: `update_timestamp.chainD`, `cur_thread`, S1aEntryRpWVB's `complete_run.chainD`, `check_budget`, `finish.chain`.
* the `handle_vppi_event` chain and its entry: see the end of the module.

Per-run premises as `S1aEntryTop` (`⦃ ⦄` facts about the states this very run reaches, never over all states). No new `[S]`. New file only.
Wave 21 (rule R): also hosts `handle_vgic_maintenance_entry.chainK`, `handle_vcpu_run_exit.chainK` (from `S1aEntryEntKA2`), `eek_vppi_chainDK`, `handle_vppi_event_entry.chainK` (from `S1aEntryEntKA3`); the originals are their corollaries.
-/
import Fl4ProofsA64.P1.S1aEntryRpWVB
import Fl4ProofsA64.P1.S1aBudgetSuff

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
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **`DelIn` after a step from its carry, the VCPU typing given at its end** (`DelIn.ofCarry` with `VcTy` directly). -/
theorem DelIn.ofCarryTy {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (xc : XC st OS Vc s0 s)
    (xv : XV st H OS Vc s0 s) (hv : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Uq s)
    (hirq : IrqN st (L.ksb s) s) : DelIn st ar H Cs OS Vc Uq Pt K Ty s := by
  have hk : L.ksb s = L.ksb s0 := xv.1.1
  have vs : VsKeep st (L.ksb s0) Pt s0 s := xv.1.2 Uq Pt I.del.vr I.fu
  refine
    { del := ?_
      fin := ?_
      tyk := ?_
      kl := I.kl
      kv := I.kv
      s2 := I.s2
      ts := I.ts
      vty := hv
      ty := I.tyk s0 s I.ty vs
      irq := hirq
      vcc := xc.2.1.1 I.vcc
      fu := xv.2 Uq I.fu }
  · rw [hk]; exact I.del
  · rw [hk]; exact I.fin
  · rw [hk]; exact I.tyk

/-- A word `v + o` of a VCPU `v` is not the word `v' + o'` of another (or the same, at another offset). -/
theorem vcw_ne {T Scs : Set U64} {Z : U64 → Nat} {OS Vc Ub : Set U64} (hV : VcOK T Scs Z OS Vc Ub) {v v' o o' : U64}
    (hv : v ∈ Vc) (hv' : v' ∈ Vc) (ho : o.val < 4096) (ho' : o'.val < 4096) (hne : v = v' → o.val ≠ o'.val) :
    (wa v o).val ≠ (wa v' o').val := by
  intro ev
  have h1 := hV.fit v hv
  have h2 := hV.fit v' hv'
  have e1 : (wa v o).val = v.val + o.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have e2 : (wa v' o').val = v'.val + o'.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have ev' : v.val + o.val = v'.val + o'.val := by rw [← e1, ← e2]; exact ev
  by_cases hvv : v = v'
  · subst hvv; exact hne rfl (by omega)
  · have hd := hV.disj v hv v' hv' hvv
    omega

/-- **A write of the `VPPI_MASKED` word of a VCPU keeps `VcTy`** (`VcTy` reads the VCPU's `TCB`, `RUN_CALLER` and `RUN_OFFSET` words, never that one). -/
theorem VcTy.wrMasked {Ub OS : Set U64} {s : S} {v val : U64}
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (h : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s)
    {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R) (hv : v ∈ Vc) :
    VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub (L.wr s (wa v vcpu.VPPI_MASKED) val) := by
  have hbw := vcw_of (Vc := Vc) (o := vcpu.VPPI_MASKED) hv (by simp [vcpu.VPPI_MASKED]) (by simp [vcpu.VPPI_MASKED])
  obtain ⟨hba, hbΩ, -⟩ := h.w hbw
  have ho := q.omega _ hbΩ
  have rd : ∀ v' ∈ Vc, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → o.val ≠ vcpu.VPPI_MASKED.val →
      L.mem (L.wr s (wa v vcpu.VPPI_MASKED) val) (wa v' o) = L.mem s (wa v' o) := fun v' hv' o h1 h2 h3 =>
    L.mem_wr_ne hba (h.w (vcw_of hv' h1 h2)).1 (vcw_ne hV hv hv' (by simp [vcpu.VPPI_MASKED]) h1 fun _ e => h3 e.symm)
  have tf : ∀ t ∈ H.tcbs, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      L.mem (L.wr s (wa v vcpu.VPPI_MASKED) val) (wa t K) = L.mem s (wa t K) := fun t ht K k1 k2 =>
    L.mem_wr_ne hba (field_aligned (q.tcbs t ht) k1 k2) (out_ne_field ho ht (q.tcbs t ht) k1).symm
  refine ⟨fun v' hv' => ?_, fun t ht => ?_, fun t ht => ?_, fun b hb => (h.usr b hb).ksb (L.ksb_wr _ _ _),
    fun t ht hne => ?_, fun b hb o hoo => by rw [L.ksb_wr]; exact h.ks b hb o hoo⟩
  · have o := h.obj v' hv'
    unfold VcObj at o ⊢
    rw [rd v' hv' vcpu.TCB (by simp [vcpu.TCB]) (by simp [vcpu.TCB]) (by simp [vcpu.TCB, vcpu.VPPI_MASKED]),
      rd v' hv' vcpu.RUN_CALLER (by simp [vcpu.RUN_CALLER]) (by simp [vcpu.RUN_CALLER])
        (by simp [vcpu.RUN_CALLER, vcpu.VPPI_MASKED])]
    exact o
  · rw [tf t ht 3664#u64 (by simp) (by simp)]; exact h.bnd t ht
  · show L.mem _ (wa t 3672#u64) = 0#u64 ∨ L.mem _ (wa t 3672#u64) ∈ Vc
    rw [tf t ht 3672#u64 (by simp) (by simp)]; exact h.run t ht
  · have e : L.mem (L.wr s (wa v vcpu.VPPI_MASKED) val) (runVcpuA t) = L.mem s (runVcpuA t) :=
      tf t ht 3672#u64 (by simp) (by simp)
    have hne0 : L.mem s (runVcpuA t) ≠ 0#u64 := by rwa [e] at hne
    have hvc : L.mem s (runVcpuA t) ∈ Vc := (h.run t ht).resolve_left hne0
    have hoff := rd _ hvc vcpu.RUN_OFFSET (by simp [vcpu.RUN_OFFSET]) (by simp [vcpu.RUN_OFFSET])
      (by simp [vcpu.RUN_OFFSET, vcpu.VPPI_MASKED])
    have hta := q.tcbs t ht
    have n0 := out_ne_field ho ht hta (K := 64#u64) (by simp)
    have n8 := out_ne_field ho ht hta (K := 72#u64) (by simp)
    have hc : obj.Slot.cap st (sbWordA t) (L.wr s (wa v vcpu.VPPI_MASKED) val) = obj.Slot.cap st (sbWordA t) s := by
      refine cap_wr _ hba ⟨?_, fun e => n0 ?_⟩ ⟨?_, fun e => n8 ?_⟩
      · rw [sbWordA_eq]; exact field_aligned hta (by simp) (by simp)
      · rw [← sbWordA_eq, ← e]
      · rw [sbWordA8_eq]; exact field_aligned hta (by simp) (by simp)
      · rw [← sbWordA8_eq, ← e]
    exact RunBuf.of_eq (h.buf t ht hne0) hc e hoff


set_option maxHeartbeats 16000000 in
/-- **The VGIC maintenance entry maps a chain state with `DelIn` to a chain state, the kernel base kept.** -/
theorem syscall.handle_vgic_maintenance_entry.chainK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (eisr : U64) (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      vcpu.handle_vgic_maintenance st ar s1 a1 eisr ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄) :
    syscall.handle_vgic_maintenance_entry st ar s a eisr ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ := by
  unfold syscall.handle_vgic_maintenance_entry
  refine WP.spec_bind (WP.spec_and (sched.update_timestamp.chainDK hA a D) hpre) ?_
  rintro ⟨s1, a1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨⟨Ub1, hs1, D1, k1⟩, hsuf, Pz, hc, hrun, hRV1, hhi⟩ := h1
  refine WP.spec_bind (sched.check_budget.suff hsuf) ?_
  rintro ⟨b, s2, a2⟩ ⟨e1, e2⟩
  simp only at e1 e2
  subst e1 e2
  refine WP.spec_bind (WP.spec_and (eek_vgic_chainDK hA a2 eisr D1 Pz hc hrun hRV1) hhi) ?_
  rintro ⟨s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3
  obtain ⟨⟨Ub3, hs3, D3, k3⟩, hRV3⟩ := h3
  refine WP.spec_mono (syscall.finish.chainK hA a3 D3 hRV3) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨Ac', Ub', hs, c, k⟩ := hr
  exact ⟨Ac', Ub', fun x hx => hs1 (hs3 (hs hx)), c, k.trans (k3.trans k1)⟩

set_option maxHeartbeats 16000000 in
/-- **The VGIC maintenance entry maps a chain state with `DelIn` to a chain state.** -/
theorem syscall.handle_vgic_maintenance_entry.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (eisr : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      vcpu.handle_vgic_maintenance st ar s1 a1 eisr ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄) :
    syscall.handle_vgic_maintenance_entry st ar s a eisr ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  refine WP.spec_mono (syscall.handle_vgic_maintenance_entry.chainK hA a eisr D hpre) ?_
  rintro ⟨s', a'⟩ ⟨Ac', Ub', hs, c, -⟩
  exact ⟨Ac', Ub', hs, c⟩

set_option maxHeartbeats 16000000 in
/-- **The VCPU run's guest-exit completion maps a chain state with `DelIn` to a chain state, the kernel base kept.** -/
theorem syscall.handle_vcpu_run_exit.chainK (hA : P0.ArchTotal ar) {s : S} (a : A) (stop w1 w2 w3 : U64) (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 =>
      (L.mem s1 (scA (L.curW s1)) ≠ 0#u64 → L.cscW s1 = L.mem s1 (scA (L.curW s1))) ∧
      (∀ y ∈ H.tcbs, L.actionW s1 ≠ y) ∧ ¬ BlockedR (L.mem s1 (stA (L.curW s1))) ∧ RunVcpuInv st H.tcbs s1 ∧
      vcpu.complete_run st ar s1 a1 (L.curW s1) stop w1 w2 w3 ⦃ s2 a2 =>
        BudgetSuff st ar s2 a2 ∧ RunVcpuInv st H.tcbs s2 ⦄ ⦄) :
    syscall.handle_vcpu_run_exit st ar s a stop w1 w2 w3 ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ := by
  unfold syscall.handle_vcpu_run_exit
  refine WP.spec_bind (WP.spec_and (sched.update_timestamp.chainDK hA a D) hpre) ?_
  rintro ⟨s1, a1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨⟨Ub1, hs1, D1, k1⟩, hcsc, hna, hnb, hRV1, hcr⟩ := h1
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have ect' : ct = L.curW s1 := ect
  subst ect'
  refine WP.spec_bind (WP.spec_and (eek_completeRun_chainDK hA a1 stop w1 w2 w3 D1 hcsc hna hnb hRV1) hcr) ?_
  rintro ⟨s2, a2⟩ h2
  simp only [WP.uncurry'_pair] at h2
  obtain ⟨⟨Ac2, Ub2, hs2, D2, k2⟩, hsuf, hRV2⟩ := h2
  refine WP.spec_bind (sched.check_budget.suff hsuf) ?_
  rintro ⟨b, s3, a3⟩ ⟨e1, e2⟩
  simp only at e1 e2
  subst e1 e2
  refine WP.spec_mono (syscall.finish.chainK hA a3 D2 hRV2) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨Ac', Ub', hs, c, k⟩ := hr
  exact ⟨Ac', Ub', fun x hx => hs1 (hs2 (hs hx)), c, k.trans (k2.trans k1)⟩

set_option maxHeartbeats 16000000 in
/-- **The VCPU run's guest-exit completion maps a chain state with `DelIn` to a chain state.** -/
theorem syscall.handle_vcpu_run_exit.chain (hA : P0.ArchTotal ar) {s : S} (a : A) (stop w1 w2 w3 : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 =>
      (L.mem s1 (scA (L.curW s1)) ≠ 0#u64 → L.cscW s1 = L.mem s1 (scA (L.curW s1))) ∧
      (∀ y ∈ H.tcbs, L.actionW s1 ≠ y) ∧ ¬ BlockedR (L.mem s1 (stA (L.curW s1))) ∧ RunVcpuInv st H.tcbs s1 ∧
      vcpu.complete_run st ar s1 a1 (L.curW s1) stop w1 w2 w3 ⦃ s2 a2 =>
        BudgetSuff st ar s2 a2 ∧ RunVcpuInv st H.tcbs s2 ⦄ ⦄) :
    syscall.handle_vcpu_run_exit st ar s a stop w1 w2 w3 ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  refine WP.spec_mono (syscall.handle_vcpu_run_exit.chainK hA a stop w1 w2 w3 D hpre) ?_
  rintro ⟨s', a'⟩ ⟨Ac', Ub', hs, c, -⟩
  exact ⟨Ac', Ub', hs, c⟩

set_option maxHeartbeats 16000000 in
/-- **The `VPPI_MASKED` write of a bound or running VCPU keeps the chain state's step facts**: `RpW`, `VcTy`, `IrqN`, the current thread's
`CanBlock`, `stA cur ≠ TS_INACTIVE` and `RunVcpuInv` (moved out of `eek_vppi_chainDK`). -/
theorem eek_vppi_wr {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrn : Runnable (L.mem s (stA (L.curW s))))
    (hRV : RunVcpuInv st H.tcbs s) {v : U64} (hvc : v ∈ Vc) (val : U64) :
    RpW st H Cs OS Vc ia ie Ac s (L.wr s (wa v vcpu.VPPI_MASKED) val) ∧
      VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Uq (L.wr s (wa v vcpu.VPPI_MASKED) val) ∧
      IrqN st (L.ksb (L.wr s (wa v vcpu.VPPI_MASKED) val)) (L.wr s (wa v vcpu.VPPI_MASKED) val) ∧
      CanBlock st H.tcbs Ac (L.wr s (wa v vcpu.VPPI_MASKED) val) (L.curW s) ∧
      L.mem (L.wr s (wa v vcpu.VPPI_MASKED) val) (stA (L.curW s)) ≠ sched.TS_INACTIVE ∧
      RunVcpuInv st H.tcbs (L.wr s (wa v vcpu.VPPI_MASKED) val) := by
  have Dc := D.ch
  have I := D.I
  have B := Dc.sys
  have Y := Dc.sym
  have h := Dc.blk
  have hks := Dc.hks
  have q := h.1.choose_spec.choose_spec
  have hct := hc.mem
  have hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE := fun e => by
    rw [e] at hrn; exact not_runnable_inactive hrn
  have hw : VcWords H.omega H.frame v := (I.vty.obj v hvc).1
  have hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => ⟨(I.vty.w hb).2.1, (I.vty.w hb).2.2⟩
  have hx := hw vcpu.VPPI_MASKED (by simp [vcpu.VPPI_MASKED]) (by simp [vcpu.VPPI_MASKED])
  have w := writesIn_wr (st := st) (s := s) (v := val) hx.1
  obtain ⟨b1, -, -, -, ea1, fl1, nd1, -⟩ :=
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
  have ii1 : L.idleW (L.wr s (wa v vcpu.VPPI_MASKED) val) = L.idleW s := by
    unfold LawfulStore.idleW; rw [LawfulStore.cpu_wr, nodeAt_wr]
    exact nd1 _ q.cur _ (by rw [idle8]; omega) (by rw [idle8])
  refine ⟨⟨hS.1, hS.2, b1, XC.keep k tk, XV.keep ak k,
    (RpW.start (Vc := Vc) (Ac := Ac) B Y h).xs.keep fun z hz => k.capA hz⟩,
    VcTy.wrMasked I.del.vc I.vty q hvc, by rw [L.ksb_wr]; exact I.irq.oka I.del.irq (OKA.of_osk k), ?_, ?_, ?_⟩
  · exact hc.mrsc (by rw [inqA_eq]; exact fl1 _ hct _ (by simp) (by simp) (by simp)) (st1 _ hct)
      (by rw [ea1]; exact hc.na) ii1 (Or.inl (by rw [scA_eq]; exact fl1 _ hct _ (by simp) (by simp) (by simp)))
  · rw [st1 _ hct]; exact hrun
  · exact hRV.keep st1 fun y hy => fl1 y hy 3672#u64 (by simp) (by simp) (by simp)

set_option maxHeartbeats 16000000 in
/-- **`handle_vppi_event` with the kernel base kept** (`vcpu.handle_vppi_event.chainD`'s proof; `handle_fault.chainDK` at the rebuilt chain state,
the `VPPI_MASKED` write's `RpW.ksb`). -/
theorem eek_vppi_chainDK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq_id : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrn : Runnable (L.mem s (stA (L.curW s))))
    (hRV : RunVcpuInv st H.tcbs s) :
    vcpu.handle_vppi_event st ar s a irq_id ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ∧
      L.ksb s' = L.ksb s ⦄ := by
  have Dc := D.ch
  have I := D.I
  have B := Dc.sys
  have Y := Dc.sym
  have h := Dc.blk
  have hc0 := Dc.hc0
  have hks := Dc.hks
  have hST : P0.StoreTotal st := L.total
  have q := h.1.choose_spec.choose_spec
  have hct := hc.mem
  have hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE := fun e => by
    rw [e] at hrn; exact not_runnable_inactive hrn
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ∧
      L.ksb s' = L.ksb s ⦄ :=
    (WP.spec_ok _).2 (let ⟨Ub', hs', D'⟩ := S1aChainD.ofRpWV D (RpWV.start B Y h) I.irq; ⟨Ac, Ub', hs', D', rfl⟩)
  have HF1 : ∀ (s1 : S) (a1 : A), RpW st H Cs OS Vc ia ie Ac s s1 →
      VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Uq s1 → IrqN st (L.ksb s1) s1 →
      CanBlock st H.tcbs Ac s1 (L.curW s) → L.mem s1 (stA (L.curW s)) ≠ sched.TS_INACTIVE → RunVcpuInv st H.tcbs s1 →
      faults.handle_fault st ar s1 a1 (L.curW s) (.VppiEvent irq_id) ⦃ s' _ =>
        ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ∧
      L.ksb s' = L.ksb s ⦄ :=
    fun s1 a1 R1 hv1 ir1 hc1 hr1 hRV1 => by
      obtain ⟨Ubm, hsm, Cm⟩ := Dc.ofRpPost R1.post
      have D1 : S1aChainD st ar H Cs OS Vc Uq Ubm Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s1 :=
        ⟨Cm, DelIn.ofCarryTy I R1.xc R1.xv hv1 ir1⟩
      refine WP.spec_mono (faults.handle_fault.chainDK hA a1 _ _ D1
        (SysPlace.ofXfer Pz R1.sys.sys.stz.1.1.mdbS R1.xs R1.ksb) hc1 hr1 hRV1) fun r P => ?_
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at P ⊢
      obtain ⟨Ub'', hs'', c, k⟩ := P
      exact ⟨Ac, Ub'', fun x hx => hsm (hs'' hx), c, k.trans R1.ksb⟩
  unfold vcpu.handle_vppi_event
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have ect' : ct = L.curW s := ect
  subst ect'
  step with vcpu.bound.spec as ⟨v, ev⟩
  split
  · exact ok0
  rename_i hv0
  step with P0.sched.is_schedulable.p0 st s _ hST as ⟨b⟩
  split
  · step with P0.obj.Tcb.in_queues.p0 st _ s hST as ⟨i1⟩
    split
    · exact ok0
    have hvc : v ∈ Vc := by
      rcases I.vty.bnd _ hct with e0 | e0
      · exact absurd (ev.trans e0) hv0
      · rw [ev]; exact e0
    have VW := eek_vppi_wr D Pz hc hrn hRV hvc
    refine WP.spec_bind (Pₘ := fun s1 => RpW st H Cs OS Vc ia ie Ac s s1 ∧
      VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Uq s1 ∧ IrqN st (L.ksb s1) s1 ∧
      CanBlock st H.tcbs Ac s1 (L.curW s) ∧ L.mem s1 (stA (L.curW s)) ≠ sched.TS_INACTIVE ∧
      RunVcpuInv st H.tcbs s1) ?_ fun s1 hh => ?_
    · split
      · simp only [lift, bind_ok, L.read_eq, L.write_eq]
        exact (WP.spec_ok _).2 (VW _)
      · exact (WP.spec_ok _).2 ⟨RpW.start B Y h, I.vty, I.irq, hc, hrun, hRV⟩
    · step with LawfulStore.cur_cpu_spec as ⟨c1, _⟩
      step with P0.layout.irq.of.p0 as ⟨i2⟩
      refine WP.spec_bind (hA.mask_irq a i2 true) fun a1 _ => ?_
      exact HF1 s1 a1 hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2
  · exact ok0

set_option maxHeartbeats 16000000 in
/-- **`handle_vppi_event` maps a chain state with `DelIn` to one** (the `VPPI_MASKED` write keeps `VcTy`: `VcTy.wrMasked`; `handle_fault.chainD` at the rebuilt chain state). -/
theorem vcpu.handle_vppi_event.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq_id : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrn : Runnable (L.mem s (stA (L.curW s))))
    (hRV : RunVcpuInv st H.tcbs s) :
    vcpu.handle_vppi_event st ar s a irq_id ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  refine WP.spec_mono (eek_vppi_chainDK hA a irq_id D Pz hc hrn hRV) ?_
  rintro ⟨s', a'⟩ ⟨Ac', Ub', hs, D', -⟩
  exact ⟨Ac', Ub', hs, D'⟩

set_option maxHeartbeats 16000000 in
/-- **The vPPI event entry maps a chain state with `DelIn` to a chain state, the kernel base kept.** -/
theorem syscall.handle_vppi_event_entry.chainK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq_id : U64) (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      Runnable (L.mem s1 (stA (L.curW s1))) ∧ RunVcpuInv st H.tcbs s1 ∧
      vcpu.handle_vppi_event st ar s1 a1 irq_id ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄) :
    syscall.handle_vppi_event_entry st ar s a irq_id ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ := by
  unfold syscall.handle_vppi_event_entry
  refine WP.spec_bind (WP.spec_and (sched.update_timestamp.chainDK hA a D) hpre) ?_
  rintro ⟨s1, a1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨⟨Ub1, hs1, D1, k1⟩, hsuf, Pz, hc, hrn, hRV1, hhi⟩ := h1
  refine WP.spec_bind (sched.check_budget.suff hsuf) ?_
  rintro ⟨b, s2, a2⟩ ⟨e1, e2⟩
  simp only at e1 e2
  subst e1 e2
  refine WP.spec_bind (WP.spec_and (eek_vppi_chainDK hA a2 irq_id D1 Pz hc hrn hRV1) hhi) ?_
  rintro ⟨s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3
  obtain ⟨⟨Ac3, Ub3, hs3, D3, k3⟩, hRV3⟩ := h3
  refine WP.spec_mono (syscall.finish.chainK hA a3 D3 hRV3) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨Ac', Ub', hs, c, k⟩ := hr
  exact ⟨Ac', Ub', fun x hx => hs1 (hs3 (hs hx)), c, k.trans (k3.trans k1)⟩

set_option maxHeartbeats 16000000 in
/-- **The vPPI event entry maps a chain state with `DelIn` to a chain state.** -/
theorem syscall.handle_vppi_event_entry.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq_id : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      Runnable (L.mem s1 (stA (L.curW s1))) ∧ RunVcpuInv st H.tcbs s1 ∧
      vcpu.handle_vppi_event st ar s1 a1 irq_id ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄) :
    syscall.handle_vppi_event_entry st ar s a irq_id ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  refine WP.spec_mono (syscall.handle_vppi_event_entry.chainK hA a irq_id D hpre) ?_
  rintro ⟨s', a'⟩ ⟨Ac', Ub', hs, c, -⟩
  exact ⟨Ac', Ub', hs, c⟩

end Fl4ProofsA64.P1.W7.R.ST
