import Fl4ProofsA64.P1.S1aActExitNS

/-!
P1 (aarch64, Wave 30 slot 5): **the VGIC maintenance entry with the exit chain** (prefix `envg_`).

* **`eek_vgic_schedRv`**: `vcpu.handle_vgic_maintenance` keeps `SchedAct` and [J] `RunVcpuInv` (and the chain with the kernel base, as `eek_vgic_chainDK`):
  every branch is the identity or `handle_fault`, which `handle_fault.chainDK` and `handle_fault.schedRvX` (Slot 3) cover.
* **`syscall.handle_vgic_maintenance_entry.entD`**: `update_timestamp`, `check_budget` (`BudgetSuff` makes it the identity), the maintenance handler,
  `finish` (`finish.entDK`): `(S1aStepEnt ∧ SchedAct ∧ CurRun ∧ RunVcpuInv) ∧ ∃ Ac' Ub', Ub' ⊆ Ub ∧ S1aChainD …`.
* **`syscall.handle_vgic_maintenance_entry.exit`**: from an entry state, an exit state.
* **`syscall.handle_vppi_event_entry.entD` / `.exit`**: the same with `eek_vppi_chainDK` and the `[S]` above.

The vPPI event entry (below) has **one `[S]`**: `SchedAct` and `RunVcpuInv` after `handle_vppi_event` are a per-run premise (the `VPPI_MASKED` write branch rebuilds the chain
state for its `handle_fault`; re-deriving `SchedAct` there copies `eek_vppi_chainDK`'s ~80 lines).

**Premises**: the per-run `hpre` of the other entries (`BudgetSuff`, `SysPlace`, [J] `RunVcpuInv`, `stA cur ≠ TS_RUNNING_VM` after `update_timestamp`);
`UserOK`; the entry state's `CurRun`. No `[S]`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s

set_option maxHeartbeats 8000000 in
/-- **`handle_vgic_maintenance` keeps the chain, `SchedAct` and `RunVcpuInv`** (module docstring). -/
theorem eek_vgic_schedRv (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (eisr : U64) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE)
    (hRV : RunVcpuInv st H.tcbs s) (hvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hs : SchedAct st s) :
    vcpu.handle_vgic_maintenance st ar s a eisr ⦃ s' _ => KD Ub s s' ∧ SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  have hST : P0.StoreTotal st := L.total
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => KD Ub s s' ∧ SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ⦄ :=
    (WP.spec_ok _).2 ⟨S1aKD.refl D, hs, hRV⟩
  have HF : ∀ f, faults.handle_fault st ar s a (L.curW s) f ⦃ s' _ => KD Ub s s' ∧ SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ⦄ :=
    fun f => WP.spec_mono (WP.spec_and (faults.handle_fault.chainDK hA a _ f D Pz hc hrun hRV)
      (faults.handle_fault.schedRvX hA a (L.curW s) f Pz (RpWV.start D.ch.sys D.ch.sym D.ch.blk) D.I D.ch.hks hc hRV hvm hs
        (fun _ => rfl))) fun r h => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at h ⊢
      exact ⟨h.1, h.2⟩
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
/-- **The VGIC maintenance entry with the exit chain** (module docstring). -/
theorem syscall.handle_vgic_maintenance_entry.entD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (eisr : U64) (D : CD Ub s) (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s)
    (ni : L.idleW s ≠ L.curW s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄) :
    syscall.handle_vgic_maintenance_entry st ar s a eisr ⦃ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  unfold syscall.handle_vgic_maintenance_entry
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.update_timestamp.chainDK hA a D) hpre)
    (sched.update_timestamp.curKeep hA a D)) ?_
  rintro ⟨s1, a1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨⟨⟨Ub1, hs1, D1, k1⟩, hsuf, Pz, hRV1, hvm1⟩, ck⟩ := h1
  have C1 : CurRun st s1 := hC.of_keep ck
  have ni1 : L.idleW s1 ≠ L.curW s1 := by rw [ck.1, ck.2.1]; exact ni
  have hc : CanBlock st H.tcbs Ac s1 (L.curW s1) := CanBlock.ofCur D1.ch.sys D1.ch.blk C1 ni1
  have hrun : L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE := Runnable.ne_inactive (C1 ni1).2.1
  have hsA1 : SchedAct st s1 := SchedAct.ofCurKeep (SchedAct.ofCurRun hC) ck
  refine WP.spec_bind (sched.check_budget.suff hsuf) ?_
  rintro ⟨b, s2, a2⟩ ⟨e1, e2⟩
  simp only at e1 e2
  subst e1 e2
  refine WP.spec_bind (eek_vgic_schedRv hA a2 eisr D1 Pz hc hrun hRV1 hvm1 hsA1) ?_
  rintro ⟨s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3
  obtain ⟨⟨Ub3, hs3, D3, k3⟩, hsA3, hRV3⟩ := h3
  exact WP.spec_mono (finish.entDK hA a3 D3 hRV3 hsA3 hU (k3.trans k1)) fun r hr => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at hr ⊢
    obtain ⟨h1, Ac', Ub', hsub, c⟩ := hr
    exact ⟨h1, Ac', Ub', fun x hx => hs1 (hs3 (hsub hx)), c⟩

/-- **The VGIC maintenance entry from an entry state ends in an exit state** (module docstring). -/
theorem syscall.handle_vgic_maintenance_entry.exit (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (eisr : U64)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄) :
    syscall.handle_vgic_maintenance_entry st ar s a eisr ⦃ s' _ =>
      S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, -, hU, hC, ni, -⟩ := E
  refine WP.spec_mono (syscall.handle_vgic_maintenance_entry.entD hA a eisr D hU hC ni hpre) fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact S1aExitState.ofEntD h

set_option maxHeartbeats 16000000 in
/-- **The vPPI event entry with the exit chain** (module docstring). **[S]** `hpre`'s `vcpu.handle_vppi_event ⦃ SchedAct ∧ RunVcpuInv ⦄`. -/
theorem syscall.handle_vppi_event_entry.entD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq_id : U64) (D : CD Ub s) (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s)
    (ni : L.idleW s ≠ L.curW s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      vcpu.handle_vppi_event st ar s1 a1 irq_id ⦃ s3 _ => SchedAct st s3 ∧ RunVcpuInv st H.tcbs s3 ⦄ ⦄) :
    syscall.handle_vppi_event_entry st ar s a irq_id ⦃ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  unfold syscall.handle_vppi_event_entry
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.update_timestamp.chainDK hA a D) hpre)
    (sched.update_timestamp.curKeep hA a D)) ?_
  rintro ⟨s1, a1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨⟨⟨Ub1, hs1, D1, k1⟩, hsuf, Pz, hRV1, hhi⟩, ck⟩ := h1
  have C1 : CurRun st s1 := hC.of_keep ck
  have ni1 : L.idleW s1 ≠ L.curW s1 := by rw [ck.1, ck.2.1]; exact ni
  have hc : CanBlock st H.tcbs Ac s1 (L.curW s1) := CanBlock.ofCur D1.ch.sys D1.ch.blk C1 ni1
  refine WP.spec_bind (sched.check_budget.suff hsuf) ?_
  rintro ⟨b, s2, a2⟩ ⟨e1, e2⟩
  simp only at e1 e2
  subst e1 e2
  refine WP.spec_bind (WP.spec_and (eek_vppi_chainDK hA a2 irq_id D1 Pz hc (C1 ni1).2.1 hRV1) hhi) ?_
  rintro ⟨s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3
  obtain ⟨⟨Ac3, Ub3, hs3, D3, k3⟩, hsA3, hRV3⟩ := h3
  exact WP.spec_mono (finish.entDK hA a3 D3 hRV3 hsA3 hU (k3.trans k1)) fun r hr => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at hr ⊢
    obtain ⟨h1, Ac', Ub', hsub, c⟩ := hr
    exact ⟨h1, Ac', Ub', fun x hx => hs1 (hs3 (hsub hx)), c⟩

/-- **The vPPI event entry from an entry state ends in an exit state** (module docstring; the `[S]` is in `hpre`). -/
theorem syscall.handle_vppi_event_entry.exit (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq_id : U64)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      vcpu.handle_vppi_event st ar s1 a1 irq_id ⦃ s3 _ => SchedAct st s3 ∧ RunVcpuInv st H.tcbs s3 ⦄ ⦄) :
    syscall.handle_vppi_event_entry st ar s a irq_id ⦃ s' _ =>
      S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, -, hU, hC, ni, -⟩ := E
  refine WP.spec_mono (syscall.handle_vppi_event_entry.entD hA a irq_id D hU hC ni hpre) fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact S1aExitState.ofEntD h

end Fl4ProofsA64.P1.W7.R.ST
