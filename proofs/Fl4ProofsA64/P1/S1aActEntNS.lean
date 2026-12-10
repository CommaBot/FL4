import Fl4ProofsA64.P1.S1aActFinD
import Fl4ProofsA64.P1.S1aActFaultX
import Fl4ProofsA64.P1.S1aActUnkX
import Fl4ProofsA64.P1.S1aActIntr
import Fl4ProofsA64.P1.S1aActIntrRv
import Fl4ProofsA64.P1.S1aCurRunEnt
import Fl4ProofsA64.P1.S1aEntryTop
import Fl4ProofsA64.P1.S1aKsbD

/-!
P1 (aarch64, Wave 30 slot 5): **the three non-syscall entries with the exit chain, beside `SchedAct`, `CurRun` and [J] `RunVcpuInv`** (prefix `ens_`).

`handle_interrupt_entry.entD`, `handle_user_exception.entD`, `handle_vm_fault.entD`, `handle_vcpu_fault.entD`: each is the entry's `.chainK` (S1aEntryTop, S1aEntryRpWVG) with the last
step `syscall.finish.chainK` replaced by `syscall.finish.entD` (S1aActFinD), joined with `S1aStepEnt` as in `.entK`. The conclusion is
`(S1aStepEnt ∧ SchedAct ∧ CurRun ∧ RunVcpuInv) ∧ ∃ Ac' Ub', Ub' ⊆ Ub ∧ S1aChainD … s'` — the same shape as `syscall.syscall.yield.entD`.

* **`sched.update_timestamp.schedAct`**: `update_timestamp` keeps `SchedAct` (its footprint keeps the seven `CurRun` words: `CurKeep.ofPP`).
* **`eek_fault_finD`**: the fault tail `handle_fault; finish` with the exit chain: `faults.handle_fault.schedRvX` (Slot 3, S1aActFaultX) gives `SchedAct` and `RunVcpuInv`
  after the fault (the per-run premise is the pure state fact `stA cur ≠ TS_RUNNING_VM`, not a `handle_fault ⦃ RunVcpuInv ⦄` statement), `finish.entD` the rest.
* The interrupt entry uses `interrupt.handle_interrupt.schedAct` (S1aActIntr) and `.rvi` (S1aActIntrRv) for `SchedAct` and `RunVcpuInv` after the interrupt.

**Premises**: those of the `.chainK` of each entry (the per-run `hpre`), `UserOK` of the entry's user words and `SchedAct` at the start. No `[S]`.
New file only; depends on Slot 3's `S1aActFaultX`.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

/-- **`update_timestamp` keeps the seven `CurRun` words** (`CurKeep.ofPP`). -/
theorem sched.update_timestamp.curKeep (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s) :
    sched.update_timestamp st ar s a ⦃ s1 _ => CurKeep st s s1 ⦄ := by
  obtain ⟨Q0, R0, q⟩ := D.ch.blk.1
  refine WP.spec_mono (sched.update_timestamp.w (T := H.tcbs) hA s a (q.nodes _ q.cur)) fun r w => ?_
  obtain ⟨s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at w ⊢
  have w' : WritesIn st s s1 (PPW st s) := w
  exact CurKeep.ofPP q (ks_work_units D.ch.blk).2.1 w'

/-- **`update_timestamp` keeps `SchedAct`** (module docstring). -/
theorem sched.update_timestamp.schedAct (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s) (hs : SchedAct st s) :
    sched.update_timestamp st ar s a ⦃ s1 _ => SchedAct st s1 ⦄ :=
  WP.spec_mono (sched.update_timestamp.curKeep hA a D) fun r k => by
    obtain ⟨s1, a1⟩ := r
    exact SchedAct.ofCurKeep hs k

/-- **The tail `finish` with the exit chain, the kernel base kept, from a state with `SchedAct` and `RunVcpuInv`.** -/
theorem finish.entDK (hA : P0.ArchTotal ar) {s0 s : S} (a : A) (D : CD Ub s) (hRV : RunVcpuInv st H.tcbs s) (hs : SchedAct st s)
    (hU : UserOK st H.tcbs Cs H.omega H U s0) (hk : L.ksb s = L.ksb s0) :
    syscall.finish st ar s a ⦃ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ :=
  WP.spec_mono (WP.spec_and (syscall.finish.entD hA a D hRV hs) (syscall.finish.chainKD hA a D hRV)) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨⟨Ac', Ub', hsub, c⟩, hsa, hcr, hrv⟩, -, -, -, -, k⟩ := h
    exact ⟨⟨S1aStepEnt.ofChain c.ch hU (k.trans hk), hsa, hcr, hrv⟩, Ac', Ub', hsub, c⟩

set_option maxHeartbeats 16000000 in
/-- **The fault, then `finish`, with the exit chain** (twin of `eek_fault_finK`). -/
theorem eek_fault_finD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s0 s : S} (a : A)
    (f : error.Fault) (D : CD Ub s) (hU : UserOK st H.tcbs Cs H.omega H U s0) (hk0 : L.ksb s = L.ksb s0)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE) (hRV : RunVcpuInv st H.tcbs s)
    (hvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hs : SchedAct st s) :
    (do
      let (s2, a2) ← faults.handle_fault st ar s a (L.curW s) f
      syscall.finish st ar s2 a2) ⦃ s' _ =>
        (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
        ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  refine WP.spec_bind (WP.spec_and (faults.handle_fault.chainDK hA a (L.curW s) f D Pz hc hrun hRV)
    (faults.handle_fault.schedRvX hA a (L.curW s) f Pz (RpWV.start D.ch.sys D.ch.sym D.ch.blk) D.I D.ch.hks hc hRV hvm hs
      (fun _ => rfl))) ?_
  rintro ⟨s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3
  obtain ⟨⟨Ub3, hs3, D3, k3⟩, hsa3, hRV3⟩ := h3
  exact WP.spec_mono (finish.entDK hA a3 D3 hRV3 hsa3 hU (k3.trans hk0)) fun r hr => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at hr ⊢
    obtain ⟨h1, Ac', Ub', hsub, c⟩ := hr
    exact ⟨h1, Ac', Ub', fun x hx => hs3 (hsub hx), c⟩

set_option maxHeartbeats 16000000 in
/-- **The user-exception entry with the exit chain** (module docstring). The per-run premise is the same shape as the syscall entries': `CanBlock` and
`stA cur ≠ TS_INACTIVE` after `update_timestamp` come from `CurRun` (the `CurRun` words are kept). -/
theorem syscall.handle_user_exception.entD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number code : U64) (D : CD Ub s) (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s)
    (ni : L.idleW s ≠ L.curW s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄) :
    syscall.handle_user_exception st ar s a number code ⦃ s' _ => (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  unfold syscall.handle_user_exception
  refine WP.spec_bind (syscall.budget_ok.chainDK hA a D (Q := fun s1 a1 =>
      (SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM) ∧ CurKeep st s s1)
    (WP.spec_mono (WP.spec_and hpre (sched.update_timestamp.curKeep hA a D)) fun r h => by
      obtain ⟨s1, a1⟩ := r
      simp only [WP.uncurry'_pair] at h ⊢
      exact ⟨h.1.1, h.1.2, h.2⟩)) ?_
  rintro ⟨b, s1, a1⟩ h1
  obtain ⟨hb, ⟨Ub1, hs1, D1, k1⟩, ⟨Pz, hRV1, hvm1⟩, ck⟩ := h1
  subst hb
  have C1 : CurRun st s1 := hC.of_keep ck
  have ni1 : L.idleW s1 ≠ L.curW s1 := by rw [ck.1, ck.2.1]; exact ni
  have hc : CanBlock st H.tcbs Ac s1 (L.curW s1) := CanBlock.ofCur D1.ch.sys D1.ch.blk C1 ni1
  have hrun : L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE := Runnable.ne_inactive (C1 ni1).2.1
  have hsA1 : SchedAct st s1 := SchedAct.ofCurKeep (SchedAct.ofCurRun hC) ck
  simp
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s1 := et
  subst et'
  refine WP.spec_mono (eek_fault_finD hA a1 _ D1 hU k1 Pz hc hrun hRV1 hvm1 hsA1) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨h1, Ac', Ub', hsub, c⟩ := hr
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, Ac', Ub', fun x hx => hs1 (hsub hx), c⟩

set_option maxHeartbeats 16000000 in
/-- **The VM-fault entry with the exit chain** (module docstring). The per-run premise is the same shape as the syscall entries': `CanBlock` and
`stA cur ≠ TS_INACTIVE` after `update_timestamp` come from `CurRun` (the `CurRun` words are kept). -/
theorem syscall.handle_vm_fault.entD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (addr code : U64) (D : CD Ub s) (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s)
    (ni : L.idleW s ≠ L.curW s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄) :
    syscall.handle_vm_fault st ar s a addr code ⦃ s' _ => (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  unfold syscall.handle_vm_fault
  refine WP.spec_bind (syscall.budget_ok.chainDK hA a D (Q := fun s1 a1 =>
      (SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM) ∧ CurKeep st s s1)
    (WP.spec_mono (WP.spec_and hpre (sched.update_timestamp.curKeep hA a D)) fun r h => by
      obtain ⟨s1, a1⟩ := r
      simp only [WP.uncurry'_pair] at h ⊢
      exact ⟨h.1.1, h.1.2, h.2⟩)) ?_
  rintro ⟨b, s1, a1⟩ h1
  obtain ⟨hb, ⟨Ub1, hs1, D1, k1⟩, ⟨Pz, hRV1, hvm1⟩, ck⟩ := h1
  subst hb
  have C1 : CurRun st s1 := hC.of_keep ck
  have ni1 : L.idleW s1 ≠ L.curW s1 := by rw [ck.1, ck.2.1]; exact ni
  have hc : CanBlock st H.tcbs Ac s1 (L.curW s1) := CanBlock.ofCur D1.ch.sys D1.ch.blk C1 ni1
  have hrun : L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE := Runnable.ne_inactive (C1 ni1).2.1
  have hsA1 : SchedAct st s1 := SchedAct.ofCurKeep (SchedAct.ofCurRun hC) ck
  simp
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s1 := et
  subst et'
  step as ⟨i, ei⟩
  simp only [lift, vspace.vm_fault, bind_ok]
  refine WP.spec_mono (eek_fault_finD hA a1 _ D1 hU k1 Pz hc hrun hRV1 hvm1 hsA1) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨h1, Ac', Ub', hsub, c⟩ := hr
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, Ac', Ub', fun x hx => hs1 (hsub hx), c⟩

set_option maxHeartbeats 16000000 in
/-- **The vCPU-fault entry with the exit chain** (module docstring): `budget_ok`, `FAULT_IP := NEXT_IP` (`fault_ip_set.chainDK`, `curreg_set.keep`), the
fault, `finish`. -/
theorem syscall.handle_vcpu_fault.entD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (hsr : U64) (D : CD Ub s) (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s)
    (ni : L.idleW s ≠ L.curW s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM ⦄) :
    syscall.handle_vcpu_fault st ar s a hsr ⦃ s' _ => (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  unfold syscall.handle_vcpu_fault
  refine WP.spec_bind (syscall.budget_ok.chainDK hA a D (Q := fun s1 a1 =>
      (SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM) ∧ CurKeep st s s1)
    (WP.spec_mono (WP.spec_and hpre (sched.update_timestamp.curKeep hA a D)) fun r h => by
      obtain ⟨s1, a1⟩ := r
      simp only [WP.uncurry'_pair] at h ⊢
      exact ⟨h.1.1, h.1.2, h.2⟩)) ?_
  rintro ⟨b, s1, a1⟩ h1
  obtain ⟨hb, ⟨Ub1, hs1, D1, k1⟩, ⟨Pz, hRV1, hvm1⟩, ck⟩ := h1
  subst hb
  have C1 : CurRun st s1 := hC.of_keep ck
  have ni1 : L.idleW s1 ≠ L.curW s1 := by rw [ck.1, ck.2.1]; exact ni
  have hsA1 : SchedAct st s1 := SchedAct.ofCurKeep (SchedAct.ofCurRun hC) ck
  simp
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s1 := et
  subst et'
  step with obj.Tcb.reg.spec as ⟨next, hnext⟩
  refine WP.spec_bind (WP.spec_and (syscall.fault_ip_set.chainDK next D1 Pz
    (WP.spec_mono (curreg_set.keep layout.reg.FAULT_IP next (by simp [layout.reg.FAULT_IP]) D1.ch.blk) fun _ _ => trivial))
    (curreg_set.keep layout.reg.FAULT_IP next (by simp [layout.reg.FAULT_IP]) D1.ch.blk)) ?_
  rintro s3 ⟨⟨⟨Ub3, hs3, D3, k3⟩, Pz3, -⟩, ck3, hRVf⟩
  have C3 : CurRun st s3 := C1.of_keep ck3
  have ni3 : L.idleW s3 ≠ L.curW s3 := by rw [ck3.1, ck3.2.1]; exact ni1
  have hc : CanBlock st H.tcbs Ac s3 (L.curW s3) := CanBlock.ofCur D3.ch.sys D3.ch.blk C3 ni3
  have hrun : L.mem s3 (stA (L.curW s3)) ≠ sched.TS_INACTIVE := Runnable.ne_inactive (C3 ni3).2.1
  have hvm3 : L.mem s3 (stA (L.curW s3)) ≠ sched.TS_RUNNING_VM := by rw [ck3.1, ck3.2.2.2.2.1]; exact hvm1
  have hsA3 : SchedAct st s3 := SchedAct.ofCurKeep hsA1 ck3
  rw [← ck3.1]
  refine WP.spec_mono (eek_fault_finD hA a1 (.VcpuFault hsr) D3 hU (k3.trans k1) Pz3 hc hrun (hRVf hRV1) hvm3 hsA3)
    fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨h1, Ac', Ub', hsub, c⟩ := hr
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, Ac', Ub', fun x hx => hs1 (hs3 (hsub hx)), c⟩

set_option maxHeartbeats 16000000 in
/-- **The interrupt entry with the exit chain** (module docstring). -/
theorem syscall.handle_interrupt_entry.entD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq : U64) (D : CD Ub s) (hU : UserOK st H.tcbs Cs H.omega H U s) (hs : SchedAct st s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ⦄) :
    syscall.handle_interrupt_entry st ar s a irq ⦃ s' _ => (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  unfold syscall.handle_interrupt_entry
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.update_timestamp.chainDK hA a D) hpre)
    (sched.update_timestamp.schedAct hA a D hs)) ?_
  rintro ⟨s1, a1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨⟨⟨Ub1, hs1, D1, k1⟩, hsuf, Pz, hRV1⟩, hsA1⟩ := h1
  refine WP.spec_bind (sched.check_budget.suff hsuf) ?_
  rintro ⟨b, s2, a2⟩ ⟨e1, e2⟩
  simp only at e1 e2
  subst e1 e2
  refine WP.spec_bind (WP.spec_and (WP.spec_and (interrupt.handle_interrupt.chainDK hA a2 irq D1 Pz hRV1)
    (interrupt.handle_interrupt.rvi hA a2 irq D1.I D1.ch.sys D1.ch.sym D1.ch.blk D1.ch.hks Pz hRV1))
    (interrupt.handle_interrupt.schedAct hA a2 irq D1.I D1.ch.sys D1.ch.sym D1.ch.blk D1.ch.hks Pz hRV1 hsA1)) ?_
  rintro ⟨s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3
  obtain ⟨⟨⟨Ub3, hs3, D3, k3⟩, hRV3⟩, hsA3⟩ := h3
  exact WP.spec_mono (finish.entDK hA a3 D3 hRV3 hsA3 hU (k3.trans k1)) fun r hr => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at hr ⊢
    obtain ⟨h1, Ac', Ub', hsub, c⟩ := hr
    exact ⟨h1, Ac', Ub', fun x hx => hs1 (hs3 (hsub hx)), c⟩

end Fl4ProofsA64.P1.W7.R.ST
