/-
P1 (aarch64, Wave 19 slot 5, part 2): **the VCPU entries' `S1aStepEnt` without `[S] hksb`** (prefix `eek_`, over `S1aEntryEntKA`).

* `eek_vgic_chainDK`: `vcpu.handle_vgic_maintenance.chainD` with `S1aKD` (every branch is the identity or `handle_fault.chainDK`).
* `eek_completeRun_chainDK`: `vcpu.complete_run.chainD` with the kernel base kept (the `ArmVsK` of `ArmQIAt.ofRunW0`).
* **`syscall.handle_vgic_maintenance_entry.chainK` / `.entK`**, **`syscall.handle_vcpu_fault.chainK` / `.entK`**,
  **`syscall.handle_vcpu_run_exit.chainK` / `.entK`**, **`syscall.handle_vcpu_run_vppi.chainK` / `.entK`**: the `.chain` statements with
  `L.ksb s' = L.ksb s` added, and the `.ent` statements of `S1aEntryEntA` with `hksb` dropped (every other premise verbatim).
Named premises: [P] `P0.ArchTotal`; the per-run `hpre` of the original `.ent`. No [S] `hksb`, no new [J]/[W]/[S]; no free `∀ σ` hook.
New file only.
-/
import Fl4ProofsA64.P1.S1aEntryEntKA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "C0" s0:max s:max => Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s

/-! ## The VGIC maintenance entry -/

set_option maxHeartbeats 8000000 in
/-- **`handle_vgic_maintenance` with the kernel base kept** (`vcpu.handle_vgic_maintenance.chainD`'s proof, `handle_fault.chainDK`). -/
theorem eek_vgic_chainDK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (eisr : U64) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE)
    (hRV : RunVcpuInv st H.tcbs s) :
    vcpu.handle_vgic_maintenance st ar s a eisr ⦃ s' _ => KD Ub s s' ⦄ := by
  have hST : P0.StoreTotal st := L.total
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => KD Ub s s' ⦄ := (WP.spec_ok _).2 (S1aKD.refl D)
  have HF : ∀ f, faults.handle_fault st ar s a (L.curW s) f ⦃ s' _ => KD Ub s s' ⦄ :=
    fun f => faults.handle_fault.chainDK hA a _ f D Pz hc hrun hRV
  unfold vcpu.handle_vgic_maintenance
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have ect' : ct = L.curW s := ect
  subst ect'
  step with P0.vcpu.bound.p0 st s _ hST as ⟨v⟩
  split
  · exact ok0
  step with P0.sched.is_schedulable.p0 st s _ hST as ⟨b⟩
  split
  · step with P0.obj.Tcb.in_queues.p0 st _ s hST as ⟨i1⟩
    split
    · exact ok0
    · refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun r _ => ?_
      · split
        · step with P0.core.num.U64.trailing_zeros.spec as ⟨i2, _⟩
          simp only [lift, bind_ok, WP.spec_ok]
        · exact (WP.spec_ok _).2 trivial
      · obtain ⟨idx, iv⟩ := r
        exact HF _
  · exact ok0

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

/-- **`syscall.handle_vgic_maintenance_entry`'s `S1aStepEnt` without `[S] hksb`** (the statement of `.ent`, `hksb` dropped). -/
theorem syscall.handle_vgic_maintenance_entry.entK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (eisr : U64)
    (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      vcpu.handle_vgic_maintenance st ar s1 a1 eisr ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.handle_vgic_maintenance_entry st ar s a eisr ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (syscall.handle_vgic_maintenance_entry.chainK hA a eisr D hpre) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', -, c, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

/-! ## The vCPU-fault entry -/

set_option maxHeartbeats 16000000 in
/-- **The vCPU-fault entry maps a chain state with `DelIn` to a chain state, the kernel base kept** (`RpW.dmdK`'s `ksb`). -/
theorem syscall.handle_vcpu_fault.chainK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (hsr : U64) (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
      obj.Tcb.reg st (L.curW s1) s1 layout.reg.NEXT_IP ⦃ next =>
        obj.Tcb.set_reg st (L.curW s1) s1 layout.reg.FAULT_IP next ⦃ s3 =>
          CanBlock st H.tcbs Ac s3 (L.curW s1) ∧ L.mem s3 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s3 ∧
          faults.handle_fault st ar s3 a1 (L.curW s1) (.VcpuFault hsr) ⦃ s4 _ => RunVcpuInv st H.tcbs s4 ⦄ ⦄ ⦄ ⦄) :
    syscall.handle_vcpu_fault st ar s a hsr ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ := by
  unfold syscall.handle_vcpu_fault
  refine WP.spec_bind (syscall.budget_ok.chainDK hA a D hpre) ?_
  rintro ⟨b, s1, a1⟩ h1
  obtain ⟨hb, ⟨Ub1, hs1, D1, k1⟩, Pz, hreg⟩ := h1
  subst hb
  simp
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s1 := et
  subst et'
  refine WP.spec_bind hreg ?_
  intro next hset
  have I := D1.I
  have B := D1.ch.sys
  have Y := D1.ch.sym
  have hb1 := D1.ch.blk
  have hc0 := D1.ch.hc0
  have hks := D1.ch.hks
  have h0 := B.ly.h0
  have q := hb1.1.choose_spec.choose_spec
  have hct : L.curW s1 ∈ H.tcbs := q.curT
  refine WP.spec_bind (WP.spec_and (obj.Tcb.set_reg.wrK s1 _ layout.reg.FAULT_IP next (q.tcbs _ hct)
    (by simp [layout.reg.FAULT_IP])) hset) ?_
  rintro s3 ⟨⟨K, hK, e3⟩, hcb, hrun3, hRV3, hhf⟩
  subst e3
  have hKb : K.val < 3328 := by
    have : layout.reg.FAULT_IP.val < 384 := by simp [layout.reg.FAULT_IP]
    omega
  obtain ⟨h2, -, -⟩ := regW_all (K := K) (v := next) hb1 hct (by omega) hKb (by omega)
  have d2 : DMD st H Cs 0#u64 s1 (L.wr s1 (wa (L.curW s1) K) next) :=
    DMD.ofFld 0#u64 hb1 h0 Y B.vr ((writesIn_wr (field_aligned (q.tcbs _ hct) (by omega) (by omega))).mono
      fun b e => ⟨_, hct, K, by omega, by omega, by omega, by unfold LvO; omega, by omega, by omega, by omega, e⟩)
  have hp : ∀ k, H 0#u64 = some k → ¬ (ia ≤ (0#u64).val ∧ (0#u64).val < ie) →
      ∃ x ∈ OS, NamesA (capA st s1 x) 0#u64 k := fun k hk _ => by rw [h0] at hk; cases hk
  have W0 : RpWV st H Cs OS Vc ia ie Ac s1 s1 := RpWV.start B Y hb1
  obtain ⟨R3, k3⟩ := W0.1.dmdK I.del.heap I.del.os I.del.sca hc0 I.del.vr hks hp d2 h2
  have W3 := W0.dmd I hc0 hks hp d2 h2
  obtain ⟨Ub3, hs3, D3⟩ := S1aChainD.ofRpWV D1 W3 (IrqN.ofK I rfl R3.ksb I.irq k3)
  have Pz3 := SysPlace.ofXfer Pz R3.sys.sys.stz.1.1.mdbS R3.xs R3.ksb
  refine WP.spec_bind (WP.spec_and (faults.handle_fault.chainDK hA a1 _ _ D3 Pz3 hcb hrun3 hRV3) hhf) ?_
  rintro ⟨s4, a4⟩ h4
  simp only [WP.uncurry'_pair] at h4
  obtain ⟨⟨Ub4, hs4, D4, k4⟩, hRV4⟩ := h4
  refine WP.spec_mono (syscall.finish.chainK hA a4 D4 hRV4) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨Ac', Ub', hs, c, k⟩ := hr
  exact ⟨Ac', Ub', fun x hx => hs1 (hs3 (hs4 (hs hx))), c, k.trans (k4.trans (R3.ksb.trans k1))⟩

/-- **`syscall.handle_vcpu_fault`'s `S1aStepEnt` without `[S] hksb`** (the statement of `.ent`, `hksb` dropped). -/
theorem syscall.handle_vcpu_fault.entK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (hsr : U64)
    (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
      obj.Tcb.reg st (L.curW s1) s1 layout.reg.NEXT_IP ⦃ next =>
        obj.Tcb.set_reg st (L.curW s1) s1 layout.reg.FAULT_IP next ⦃ s3 =>
          CanBlock st H.tcbs Ac s3 (L.curW s1) ∧ L.mem s3 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s3 ∧
          faults.handle_fault st ar s3 a1 (L.curW s1) (.VcpuFault hsr) ⦃ s4 _ => RunVcpuInv st H.tcbs s4 ⦄ ⦄ ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.handle_vcpu_fault st ar s a hsr ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (syscall.handle_vcpu_fault.chainK hA a hsr D hpre) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', -, c, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

/-! ## `complete_run` and the run-exit entries -/

set_option maxHeartbeats 16000000 in
/-- **`complete_run` maps a chain state with `DelIn` to one, the kernel base kept** (`vcpu.complete_run.chainD`'s proof; the run's
`WritesIn` gives `ksb`). -/
theorem eek_completeRun_chainDK (hA : P0.ArchTotal ar) {s : S} (a : A) (stop m1 m2 m3 : U64) (D : CD Ub s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : ∀ y ∈ H.tcbs, L.actionW s ≠ y) (hnb : ¬ BlockedR (L.mem s (stA (L.curW s)))) (hRV : RunVcpuInv st H.tcbs s) :
    vcpu.complete_run st ar s a (L.curW s) stop m1 m2 m3 ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ∧ L.ksb s' = L.ksb s ⦄ := by
  obtain ⟨Dc, I⟩ := D
  have B := Dc.sys
  have Y := Dc.sym
  have h := Dc.blk
  have hc0 := Dc.hc0
  have hks := Dc.hks
  have h0 := B.ly.h0
  have q := h.1.choose_spec.choose_spec
  have hct : L.curW s ∈ H.tcbs := q.curT
  have c0 : C0 s s := ⟨hcsc, Ac, BlkOK.bxi h, rfl, rfl, Or.inl rfl, hna, hnb, WritesIn.refl _ _⟩
  have hW' : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  let U0 : Set U64 := {b | b ∈ Uq ∧ FrBw H OS b ∧ FrCw st OS s b}
  have hUs : ∀ b ∈ U0, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b := fun b hb => I.vty.usr b hb.1
  have hUF : ∀ b ∈ U0, FrBw H OS b ∧ FrCw st OS s b := fun b hb => hb.2
  have hBuf : ∀ x', WritesIn st s x' (RnN st H Cs Vc U0 (L.curW s) (L.ksb s)) → RunBuf st U0 x' (L.curW s) :=
    fun x' w => runBuf_of I B (I.del.vc.bcov _ hct)
      ((RunW.osk I h (w.mono fun b hb => rnn_runW hUF hct hb)).capA (I.del.vc.bcov _ hct))
  have fin : ∀ {x : S}, (C0 s x) → RQ st H Cs Vc U0 (L.curW s) s x →
      L.mem s (stA (L.curW s)) = sched.TS_RUNNING_VM → DS st H.tcbs OS Vc s x → ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty x ∧ L.ksb x = L.ksb s :=
      fun {x} c d hvm ds => by
    have f : WritesIn st s x (RunW st H Cs Vc OS s s) := d.w.mono fun b hb => rnn_runW hUF hct hb
    have dm : DMU st H Cs Vc OS s (L.curW s) 0#u64 s x :=
      DMU.ofTc h h0 Y B.vr f d.lv d.ep (by rw [hvm]; simp [sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_REPLY])
    have d0 : DMU st H Cs Vc OS s 0#u64 0#u64 s x := {
      w := dm.w
      lv := fun z hp _ hl => by
        by_cases hz : z = L.curW s
        · subst hz; exact Or.inl ⟨hct, Or.inl (by rw [hvm]; simp [sched.TS_RUNNING_VM, sched.TS_INACTIVE])⟩
        · exact dm.lv z hz hp hl
      idle := dm.idle
      isc := dm.isc
      vr := dm.vr
      sym := dm.sym }
    have hp0 : ∀ k, H 0#u64 = some k → ∃ y ∈ OS, NamesA (capA st s y) 0#u64 k := fun k hk => by
      rw [h0] at hk; cases hk
    have hS' := SysL.dfMDU I.del.heap I.del.os I.del.vc (fun b hb => (I.vty.w hb).2.1) h I.del.sca hp0 hp0 B d0
    obtain ⟨Ac', hb'⟩ := c.bxi
    have A' := ArmQIAt.ofRunW0 I B hks hc0 h f hS' hb'.blk
    obtain ⟨Ub', hs, c'⟩ := Dc.ofKeepA ⟨A'.1, A'.2.1.toDel, A'.2.2, RunW.osk I h f⟩ hb'.blk
    exact ⟨Ac', Ub', hs, ⟨c', DelIn.ofKeepTy I ⟨A'.1, A'.2.1.toDel, A'.2.2, RunW.osk I h f⟩ (I.vty.keepZ ds.2)⟩, f.1⟩
  have hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => by
    obtain ⟨v, hv, o, ho, h8, rfl⟩ := hb
    exact ⟨(hW' v hv o ho h8).2.1, (hW' v hv o ho h8).2.2⟩
  by_cases hv0 : L.mem s (runVcpuA (L.curW s)) = 0#u64
  · unfold vcpu.complete_run
    rw [eq_of_spec_fd P0.Consts.layout.tcb.RUN_VCPU.spec]
    simp only [lift, bind_ok, L.read_eq]
    have hv0' : L.mem s (core.num.U64.wrapping_add (L.curW s) 3672#u64) = 0#u64 := hv0
    rw [if_pos hv0']
    refine (WP.spec_ok _).2 ?_
    obtain ⟨Ub', hs, c'⟩ := Dc.ofKeep (S1aKeep.ofDMD (Vc' := Vc) (Ub := Uq) (Pt := Pt) (p := 0#u64) B Y h I.del.heap
      I.del.os I.del.sca hc0 I.del.vr hks (fun k hk => by rw [h0] at hk; cases hk) (DMD.refl 0#u64 h h0 Y B.vr) h) h
    exact ⟨Ac, Ub', hs, ⟨c', I⟩, rfl⟩
  · have hvm := hRV _ hct hv0
    have hvc : L.mem s (runVcpuA (L.curW s)) ∈ Vc := (I.vty.run _ hct).resolve_left hv0
    have hbuf := hBuf s (WritesIn.refl _ _)
    refine WP.spec_mono (WP.spec_and (WP.spec_and (vcpu.complete_run.ub hA c0 a _ stop m1 m2 m3 hct hvm (fun _ => hW' _ hvc)
      hUs hbuf) (vcpu.complete_run.rnv hA c0 hW' hUs a _ stop m1 m2 m3 hct (fun _ => hvc) (fun _ => hbuf)))
      (vcpu.complete_run.ubV hA I.del.os I.del.vc c0 I.vty a _ stop m1 m2 m3 hct hvm)) fun r hr => ?_
    obtain ⟨s', a'⟩ := r
    try simp only [WP.uncurry'_pair] at hr ⊢
    exact fin hr.1.1.1.cur (RQ.ofV h hct hUs hWv hr.1.2 hr.1.1.1.idle) hvm hr.2.2.2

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

/-- **`syscall.handle_vcpu_run_exit`'s `S1aStepEnt` without `[S] hksb`** (the statement of `.ent`, `hksb` dropped). -/
theorem syscall.handle_vcpu_run_exit.entK (hA : P0.ArchTotal ar) {s : S} (a : A) (stop w1 w2 w3 : U64)
    (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 =>
      (L.mem s1 (scA (L.curW s1)) ≠ 0#u64 → L.cscW s1 = L.mem s1 (scA (L.curW s1))) ∧
      (∀ y ∈ H.tcbs, L.actionW s1 ≠ y) ∧ ¬ BlockedR (L.mem s1 (stA (L.curW s1))) ∧ RunVcpuInv st H.tcbs s1 ∧
      vcpu.complete_run st ar s1 a1 (L.curW s1) stop w1 w2 w3 ⦃ s2 a2 =>
        BudgetSuff st ar s2 a2 ∧ RunVcpuInv st H.tcbs s2 ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.handle_vcpu_run_exit st ar s a stop w1 w2 w3 ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (syscall.handle_vcpu_run_exit.chainK hA a stop w1 w2 w3 D hpre) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', -, c, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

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

/-- **`syscall.handle_vcpu_run_vppi`'s `S1aStepEnt` without `[S] hksb`** (the statement of `.ent`, `hksb` dropped). -/
theorem syscall.handle_vcpu_run_vppi.entK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq_id : U64)
    (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 =>
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ Runnable (L.mem s1 (stA (L.curW s1))) ∧
      (L.mem s1 (scA (L.curW s1)) ≠ 0#u64 → L.cscW s1 = L.mem s1 (scA (L.curW s1))) ∧
      (∀ y ∈ H.tcbs, L.actionW s1 ≠ y) ∧ ¬ BlockedR (L.mem s1 (stA (L.curW s1))) ∧ RunVcpuInv st H.tcbs s1 ∧
      ∀ s2, (s2 = s1 ∨ ∃ v val, s2 = L.wr s1 (wa v vcpu.VPPI_MASKED) val) →
        machine.Store.cur_cpu st s2 ⦃ c => layout.irq.of irq_id c ⦃ i3 => machine.Arch.mask_irq ar a1 i3 true ⦃ a2 =>
          vcpu.complete_run st ar s2 a2 (L.curW s1) fl4_abi.consts.vcpu_run_stop.VPPI irq_id 0#u64 0#u64 ⦃ s3 a3 =>
            BudgetSuff st ar s3 a3 ∧ RunVcpuInv st H.tcbs s3 ⦄ ⦄ ⦄ ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.handle_vcpu_run_vppi st ar s a irq_id ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (syscall.handle_vcpu_run_vppi.chainK hA a irq_id D hpre) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', -, c, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

end Fl4ProofsA64.P1.W7.R.ST
