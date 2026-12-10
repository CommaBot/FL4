/-
P1 (aarch64, A64-P1 entry composition, Wave-11 slot 2, Stage (iii-a)): **`DelIn` through the `VcTy` route, `complete_run` and `handle_vgic_maintenance`**.

* **`DelIn.ofKeepTy`** / **`DelIn.ofCarryTy`**: `DelIn.ofKeepV` / `DelIn.ofCarry` with the VCPU typing at the end given directly (`VcTy`), not through `VKeep`: for the
  steps that write a VCPU word (`complete_run` zeroes them: `VKeepZ`, `VcTy.keepZ`; `handle_vppi_event` writes `VPPI_MASKED`).
* **`vcpu.complete_run.chainD`**: `complete_run.chain` with QueueVcTyThr's `complete_run.ubV` (`DS = OSKeep ∧ VKeepZ`).
* **`vcpu.handle_vgic_maintenance.chainD`**: `handle_fault.chainD`.

Named premises: none new. New file only.
Wave 21 (rule R): also hosts `eek_completeRun_chainDK` and `eek_vgic_chainDK` (moved from `S1aEntryEntKA2`); `complete_run.chainD` and `handle_vgic_maintenance.chainD` are their corollaries. Imports `S1aKsbBase`.
-/
import Fl4ProofsA64.P1.S1aEntryRpWVD
import Fl4ProofsA64.P1.QueueVcTyThr
import Fl4ProofsA64.P1.S1aKsbBase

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
local notation "C0" s0:max s:max => Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s

/-- **`DelIn` after a keep step, the VCPU typing given at its end**. -/
theorem DelIn.ofKeepTy {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0)
    (d : ArmQIAt st H Cs OS Vc ia ie s0 s ∧ TabKeepOrZero st s0 s ∧ ArmVsK st H OS Vc s0 s ∧ OSKeep st OS s0 s)
    (hv : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Uq s) : DelIn st ar H Cs OS Vc Uq Pt K Ty s := by
  have hk : L.ksb s = L.ksb s0 := d.2.2.1.1
  have vs : VsKeep st (L.ksb s0) Pt s0 s := d.2.2.1.2 Uq Pt I.del.vr I.fu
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
      irq := ?_
      vcc := d.1.2.2.2.1 I.vcc
      fu := I.fu.keepO d.2.2.2 }
  · rw [hk]; exact I.del
  · rw [hk]; exact I.fin
  · rw [hk]; exact I.tyk
  · rw [hk]; exact I.irq.oka I.del.irq (OKA.of_osk d.2.2.2)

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
/-- **`complete_run` maps a chain state with `DelIn` to one** (`complete_run.chain` with `ubV`: the `VcTy` by `VcTy.keepZ`). -/
theorem vcpu.complete_run.chainD (hA : P0.ArchTotal ar) {s : S} (a : A) (stop m1 m2 m3 : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : ∀ y ∈ H.tcbs, L.actionW s ≠ y) (hnb : ¬ BlockedR (L.mem s (stA (L.curW s)))) (hRV : RunVcpuInv st H.tcbs s) :
    vcpu.complete_run st ar s a (L.curW s) stop m1 m2 m3 ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  refine WP.spec_mono (eek_completeRun_chainDK hA a stop m1 m2 m3 D hcsc hna hnb hRV) ?_
  rintro ⟨s', a'⟩ ⟨Ac', Ub', hs, D', -⟩
  exact ⟨Ac', Ub', hs, D'⟩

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

set_option maxHeartbeats 8000000 in
/-- **`handle_vgic_maintenance` maps a chain state with `DelIn` to one** (`handle_fault.chainD`). -/
theorem vcpu.handle_vgic_maintenance.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (eisr : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE)
    (hRV : RunVcpuInv st H.tcbs s) :
    vcpu.handle_vgic_maintenance st ar s a eisr ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  refine WP.spec_mono (eek_vgic_chainDK hA a eisr D Pz hc hrun hRV) ?_
  rintro ⟨s', a'⟩ ⟨Ub', hs, D', -⟩
  exact ⟨Ac, Ub', hs, D'⟩

end Fl4ProofsA64.P1.W7.R.ST
