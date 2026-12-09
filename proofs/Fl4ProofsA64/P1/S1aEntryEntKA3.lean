/-
P1 (aarch64, Wave 19 slot 5, part 3): **the vPPI event entry's `S1aStepEnt` without `[S] hksb`** (prefix `eek_`, over `S1aEntryEntKA2`).

* `eek_vppi_chainDK`: `vcpu.handle_vppi_event.chainD` with `L.ksb s' = L.ksb s` (the same proof: `handle_fault.chainDK` at the chain state
  rebuilt after the `VPPI_MASKED` write, whose `RpW` carries `ksb`; the identity branches are `rfl`).
* **`syscall.handle_vppi_event_entry.chainK` / `.entK`**: the `.chain` statement with `L.ksb s' = L.ksb s` added, and the statement of
  `S1aEntryEntA`'s `.ent` with `hksb` dropped (every other premise verbatim).
Named premises: [P] `P0.ArchTotal`; the per-run `hpre` of the original `.ent`. No [S] `hksb`, no new [J]/[W]/[S]; no free `∀ σ` hook.
New file only.
-/
import Fl4ProofsA64.P1.S1aEntryEntKA2

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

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
    have hw : VcWords H.omega H.frame v := (I.vty.obj v hvc).1
    have hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => ⟨(I.vty.w hb).2.1, (I.vty.w hb).2.2⟩
    have VW : ∀ val : U64, RpW st H Cs OS Vc ia ie Ac s (L.wr s (wa v vcpu.VPPI_MASKED) val) ∧
        VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Uq (L.wr s (wa v vcpu.VPPI_MASKED) val) ∧
        IrqN st (L.ksb (L.wr s (wa v vcpu.VPPI_MASKED) val)) (L.wr s (wa v vcpu.VPPI_MASKED) val) ∧
        CanBlock st H.tcbs Ac (L.wr s (wa v vcpu.VPPI_MASKED) val) (L.curW s) ∧
        L.mem (L.wr s (wa v vcpu.VPPI_MASKED) val) (stA (L.curW s)) ≠ sched.TS_INACTIVE ∧
        RunVcpuInv st H.tcbs (L.wr s (wa v vcpu.VPPI_MASKED) val) := fun val => by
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

/-- **`syscall.handle_vppi_event_entry`'s `S1aStepEnt` without `[S] hksb`** (the statement of `.ent`, `hksb` dropped). -/
theorem syscall.handle_vppi_event_entry.entK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq_id : U64)
    (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      Runnable (L.mem s1 (stA (L.curW s1))) ∧ RunVcpuInv st H.tcbs s1 ∧
      vcpu.handle_vppi_event st ar s1 a1 irq_id ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.handle_vppi_event_entry st ar s a irq_id ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (syscall.handle_vppi_event_entry.chainK hA a irq_id D hpre) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', -, c, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

end Fl4ProofsA64.P1.W7.R.ST
