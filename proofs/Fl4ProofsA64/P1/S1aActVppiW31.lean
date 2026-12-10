import Fl4ProofsA64.P1.S1aActRunSA
import Fl4ProofsA64.P1.S1aActYield
import Fl4ProofsA64.P1.S1aEntryRpWVH

/-!
P1 (aarch64, Wave 31 slot 3): **the vPPI event entry without the `[S]` of `handle_vppi_event_entry.entD`, and the VPPI run-exit entry with the exit chain.**

* **`curKeep_vcwr`**: the `VPPI_MASKED` write keeps `CurKeep`.
* **`vcpu.handle_vppi_event.schedRv`**: `SchedAct` and `RunVcpuInv` after `handle_vppi_event` from a chain state whose current thread is not in `TS_RUNNING_VM`
  (the write by `eek_vppi_wr`, the fault by `handle_fault.schedRvXW`).
* **`syscall.handle_vppi_event_entry.entD'` / `.exit'`**: `.entD` / `.exit` with the `[S]` replaced by `stA cur ≠ TS_RUNNING_VM` after `update_timestamp`.
* **`syscall.handle_vppi_event_entry.exitX`**: `.exit` whose premise takes either one (the old premise implies it).
* **`syscall.handle_vcpu_run_vppi.entD` / `.exit`**: the VPPI run-exit entry (`rpwvh_write`, `eek_completeRun_chainDK`, `complete_run.schedRv`, `finish.entDK`).

**Entry boundary** (`crates/fl4-kernel-aarch64/src/entry.rs`, unverified): `fl4_entry` sends an exception taken while the current thread is `TS_RUNNING_VM`
with a non-zero `RUN_VCPU` word to `fl4_entry_vcpu_run`, which never returns to the native path; there a vPPI goes to `handle_vcpu_run_vppi` (only while that thread
is still current, `TS_RUNNING_VM`, on the same VCPU). `handle_vppi_event_entry` is called only from the native path (the thread is still current and bound to the
VCPU). So `.entD'` does not cover a current thread in `TS_RUNNING_VM`; a guest-time vPPI is the run-exit entry's. The one case the dispatch does not rule out by
itself is `TS_RUNNING_VM` with a zero `RUN_VCPU` word, which takes the native path: not covered by `.entD'`.

**Premises**: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (and `stA cur ≠ TS_RUNNING_VM` for vPPI, as for the four fault entries); per run `BudgetSuff`, `SysPlace`;
`UserOK` and `CurRun` from the entry state. No `[S]`. New file only.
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

/-- **A `VPPI_MASKED` write of a typed VCPU keeps `CurKeep`.** -/
theorem curKeep_vcwr {s : S} {v : U64} (D : CD Ub s) (hvc : v ∈ Vc) (val : U64) :
    CurKeep st s (L.wr s (wa v vcpu.VPPI_MASKED) val) := by
  have q := D.ch.blk.1.choose_spec.choose_spec
  have hx := (D.I.vty.obj v hvc).1 vcpu.VPPI_MASKED (by simp [vcpu.VPPI_MASKED]) (by simp [vcpu.VPPI_MASKED])
  refine CurKeep.ofW q (writesIn_wr (st := st) (s := s) (v := val) hx.1) (fun o ho e => ?_) (fun K hK e => ?_)
  · exact out_ne_node (q.omega _ hx.2.1) q.cur (q.nodes _ q.cur) (o := o) (by omega) (congrArg (·.val) e)
  · exact out_ne_field (q.omega _ hx.2.1) q.curT (q.tcbs _ q.curT) (K := K) (by omega) (congrArg (·.val) e)

set_option maxHeartbeats 16000000 in
/-- **`handle_vppi_event` keeps `SchedAct` and `RunVcpuInv`** (current thread not in `TS_RUNNING_VM`; module docstring). -/
theorem vcpu.handle_vppi_event.schedRv (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq_id : U64) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrn : Runnable (L.mem s (stA (L.curW s))))
    (hRV : RunVcpuInv st H.tcbs s) (hvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hs : SchedAct st s) :
    vcpu.handle_vppi_event st ar s a irq_id ⦃ s' _ => SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  have hST : P0.StoreTotal st := L.total
  have hct := hc.mem
  have I := D.I
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ⦄ :=
    (WP.spec_ok _).2 ⟨hs, hRV⟩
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
    refine WP.spec_bind (Pₘ := fun s1 => RpW st H Cs OS Vc ia ie Ac s s1 ∧ CanBlock st H.tcbs Ac s1 (L.curW s) ∧
      RunVcpuInv st H.tcbs s1 ∧ CurKeep st s s1) ?_ fun s1 hh => ?_
    · split
      · simp only [lift, bind_ok, L.read_eq, L.write_eq]
        refine (WP.spec_ok _).2 ?_
        obtain ⟨h1, -, -, h4, -, h6⟩ := eek_vppi_wr D Pz hc hrn hRV hvc
          (L.mem s (wa v vcpu.VPPI_MASKED) ||| 1#u64)
        exact ⟨h1, h4, h6, curKeep_vcwr D hvc _⟩
      · exact (WP.spec_ok _).2 ⟨RpW.start D.ch.sys D.ch.sym D.ch.blk, hc, hRV, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩  -- audit:anon-ok conjunction
    · obtain ⟨R, hc1, hRV1, k⟩ := hh
      step with LawfulStore.cur_cpu_spec as ⟨c1, _⟩
      step with P0.layout.irq.of.p0 as ⟨i2⟩
      refine WP.spec_bind (hA.mask_irq a i2 true) fun a1 _ => ?_
      exact faults.handle_fault.schedRvXW hA a1 _ _ Pz R I D.ch.hks hc1 hRV1
        (by rw [k.2.2.2.2.1]; exact hvm) (SchedAct.ofCurKeep hs k) (fun _ => k.1)
  · exact ok0

set_option maxHeartbeats 16000000 in
/-- **The vPPI event entry with the exit chain, no `[S]`** (`.entD` with `handle_vppi_event.schedRv` for its `[S]`). -/
theorem syscall.handle_vppi_event_entry.entD' (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq_id : U64) (D : CD Ub s) (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s)
    (ni : L.idleW s ≠ L.curW s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄) :
    syscall.handle_vppi_event_entry st ar s a irq_id ⦃ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  refine syscall.handle_vppi_event_entry.entD (extra := extra) (slot := slot) hA a irq_id D hU hC ni ?_
  refine WP.spec_mono (WP.spec_and (WP.spec_and hpre (sched.update_timestamp.chainDK hA a D))
    (sched.update_timestamp.curKeep hA a D)) fun r h => ?_
  obtain ⟨s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨⟨⟨hsuf, Pz, hRV1, hvm⟩, ⟨Ub1, hs1, D1, k1⟩⟩, ck⟩ := h
  have C1 : CurRun st s1 := hC.of_keep ck
  have ni1 : L.idleW s1 ≠ L.curW s1 := by rw [ck.1, ck.2.1]; exact ni
  have hc : CanBlock st H.tcbs Ac s1 (L.curW s1) := CanBlock.ofCur D1.ch.sys D1.ch.blk C1 ni1
  exact ⟨hsuf, Pz, hRV1, vcpu.handle_vppi_event.schedRv hA a1 irq_id D1 Pz hc (C1 ni1).2.1 hRV1 hvm  -- audit:anon-ok conjunction
    (SchedAct.ofCurKeep (SchedAct.ofCurRun hC) ck)⟩

/-- **The vPPI event entry from an entry state ends in an exit state, no `[S]`.** -/
theorem syscall.handle_vppi_event_entry.exit' (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq_id : U64)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄) :
    syscall.handle_vppi_event_entry st ar s a irq_id ⦃ s' _ =>
      S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, -, hU, hC, ni, -⟩ := E
  refine WP.spec_mono (syscall.handle_vppi_event_entry.entD' hA a irq_id D hU hC ni hpre) fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact S1aExitState.ofEntD h

/-- **The vPPI event entry from an entry state, either premise**: the old `[S]` (`.exit`) or `stA cur ≠ TS_RUNNING_VM` (`.exit'`). -/
theorem syscall.handle_vppi_event_entry.exitX (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq_id : U64)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      (vcpu.handle_vppi_event st ar s1 a1 irq_id ⦃ s3 _ => SchedAct st s3 ∧ RunVcpuInv st H.tcbs s3 ⦄ ∨
        L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM) ⦄) :
    syscall.handle_vppi_event_entry st ar s a irq_id ⦃ s' _ =>
      S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, hP, hU, hC, ni, hR⟩ := E
  refine syscall.handle_vppi_event_entry.exit hA a irq_id ⟨⟨Ac, Ub, D⟩, hP, hU, hC, ni, hR⟩ ?_
  refine WP.spec_mono (WP.spec_and (WP.spec_and hpre (sched.update_timestamp.chainDK hA a D))
    (sched.update_timestamp.curKeep hA a D)) fun r h => ?_
  obtain ⟨s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨⟨⟨hsuf, Pz, hRV1, hor⟩, ⟨Ub1, hs1, D1, k1⟩⟩, ck⟩ := h
  refine ⟨hsuf, Pz, hRV1, ?_⟩
  rcases hor with h | hvm
  · exact h
  have C1 : CurRun st s1 := hC.of_keep ck
  have ni1 : L.idleW s1 ≠ L.curW s1 := by rw [ck.1, ck.2.1]; exact ni
  exact vcpu.handle_vppi_event.schedRv hA a1 irq_id D1 Pz (CanBlock.ofCur D1.ch.sys D1.ch.blk C1 ni1) (C1 ni1).2.1 hRV1 hvm
    (SchedAct.ofCurKeep (SchedAct.ofCurRun hC) ck)

set_option maxHeartbeats 16000000 in
/-- **The VPPI run-exit entry with the exit chain** (module docstring). -/
theorem syscall.handle_vcpu_run_vppi.entD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq_id : U64) (D : CD Ub s) (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s)
    (ni : L.idleW s ≠ L.curW s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => RunVcpuInv st H.tcbs s1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
      ∀ s2, (s2 = s1 ∨ s2 = L.wr s1 (wa (L.mem s1 (wa (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED)
          (L.mem s1 (wa (L.mem s1 (wa (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED) ||| 1#u64)) →
        machine.Store.cur_cpu st s2 ⦃ c => layout.irq.of irq_id c ⦃ i3 => machine.Arch.mask_irq ar a1 i3 true ⦃ a2 =>
          vcpu.complete_run st ar s2 a2 (L.curW s1) fl4_abi.consts.vcpu_run_stop.VPPI irq_id 0#u64 0#u64 ⦃ s3 a3 =>
            BudgetSuff st ar s3 a3 ⦄ ⦄ ⦄ ⦄ ⦄) :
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
      L.ksb s2 = L.ksb s1 ∧ CurKeep st s1 s2 ∧ ∃ Ub2, Ub2 ⊆ Ub1 ∧ CD Ub2 s2 ∧ RunVcpuInv st H.tcbs s2) ?_ ?_
  · have ok1 : (ok s1 : Result S) ⦃ s2 =>
        (s2 = s1 ∨ s2 = L.wr s1 (wa (L.mem s1 (wa (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED)
            (L.mem s1 (wa (L.mem s1 (wa (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED) ||| 1#u64)) ∧
          L.ksb s2 = L.ksb s1 ∧ CurKeep st s1 s2 ∧ ∃ Ub2, Ub2 ⊆ Ub1 ∧ CD Ub2 s2 ∧ RunVcpuInv st H.tcbs s2 ⦄ :=
      (WP.spec_ok _).2 ⟨Or.inl rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Ub1, subset_rfl, D1, hRV1⟩
    split
    · rename_i hv0
      split
      · have hvc : L.mem s1 (wa (L.curW s1) 3672#u64) ∈ Vc :=
          (I.vty.run _ hct).resolve_left (bne_iff_ne.mp hv0)
        simp only [lift, bind_ok, L.read_eq, L.write_eq]
        obtain ⟨Ub2, hs2, D2, -, -, -, -, hRV2⟩ := rpwvh_write (v := L.mem s1 (wa (L.curW s1) 3672#u64))
          (L.mem s1 (wa (L.mem s1 (wa (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED) ||| 1#u64) D1 Pz hvc f.2.1 hRV1
          f.2.2.2.2.2.2 hna hnb
        exact (WP.spec_ok _).2 ⟨Or.inr rfl, L.ksb_wr _ _ _, curKeep_vcwr D1 hvc _, Ub2, hs2, D2, hRV2⟩
      · exact ok1
    · exact ok1
  · rintro s2 ⟨hcase, k2, ck2, Ub2, hs2, D2, hRV2⟩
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
    have key := WP.spec_and
      (eek_completeRun_chainDK hA a2 fl4_abi.consts.vcpu_run_stop.VPPI irq_id 0#u64 0#u64 D2 g.2.2.2.2.2.2 hna2 hnb2 hRV2)
      (vcpu.complete_run.schedRv hA a2 fl4_abi.consts.vcpu_run_stop.VPPI irq_id 0#u64 0#u64 D2 g.2.2.2.2.2.2 hna2 hnb2 hRV2 hsA2)
    rw [hcur] at key
    refine WP.spec_bind (WP.spec_and key ha2) ?_
    rintro ⟨s3, a3⟩ h3
    simp only [WP.uncurry'_pair] at h3
    obtain ⟨⟨⟨Ac3, Ub3, hs3, D3, k3⟩, hsA3, hRV3⟩, hsuf⟩ := h3
    refine WP.spec_bind (sched.check_budget.suff hsuf) ?_
    rintro ⟨b, s4, a4⟩ ⟨e1, e2⟩
    simp only at e1 e2
    subst e1 e2
    exact WP.spec_mono (finish.entDK hA a4 D3 hRV3 hsA3 hU (k3.trans (k2.trans k1))) fun r hr => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at hr ⊢
      obtain ⟨h1, Ac', Ub', hsub, c⟩ := hr
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, Ac', Ub', fun x hx => hs1 (hs2 (hs3 (hsub hx))), c⟩

/-- **The VPPI run-exit entry from an entry state ends in an exit state.** -/
theorem syscall.handle_vcpu_run_vppi.exit (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq_id : U64)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => RunVcpuInv st H.tcbs s1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
      ∀ s2, (s2 = s1 ∨ s2 = L.wr s1 (wa (L.mem s1 (wa (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED)
          (L.mem s1 (wa (L.mem s1 (wa (L.curW s1) 3672#u64)) vcpu.VPPI_MASKED) ||| 1#u64)) →
        machine.Store.cur_cpu st s2 ⦃ c => layout.irq.of irq_id c ⦃ i3 => machine.Arch.mask_irq ar a1 i3 true ⦃ a2 =>
          vcpu.complete_run st ar s2 a2 (L.curW s1) fl4_abi.consts.vcpu_run_stop.VPPI irq_id 0#u64 0#u64 ⦃ s3 a3 =>
            BudgetSuff st ar s3 a3 ⦄ ⦄ ⦄ ⦄ ⦄) :
    syscall.handle_vcpu_run_vppi st ar s a irq_id ⦃ s' _ =>
      S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, -, hU, hC, ni, -⟩ := E
  refine WP.spec_mono (syscall.handle_vcpu_run_vppi.entD hA a irq_id D hU hC ni hpre) fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact S1aExitState.ofEntD h

end Fl4ProofsA64.P1.W7.R.ST
