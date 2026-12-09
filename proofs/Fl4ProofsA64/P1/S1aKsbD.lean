/-
P1 (aarch64, Wave 18 slot 1, stage 1a part 1): **`S1aKD`, the chain with the kernel base kept: the one place `[S] hksb` is retired**.

`S1aChain` / `S1aChainD` do not export `L.ksb s' = L.ksb s0`, so every `.ent` carried `[S] hksb`. Every walk, arm and
stage already proves it inside (`SW.1.ksb`, `RpW.ksb`, `XV.1.1` of every arm post, `WritesIn.1`); this file exports it.

* **`S1aKD Ub s0 s`**: `∃ Ub' ⊆ Ub`, the chain with `DelIn` at `s`, and `L.ksb s = L.ksb s0`; `S1aKD.refl`, `S1aKD.tr`.
* **`S1aChainD.ofSWK` / `ofRpWVK` / `ofRpPIK` / `ofArmNK` / `ofArmVK` / `ofArmTK` / `ofArmCnK` / `ofArmVCK`**: the existing closers with the `XV` / `SW` kernel base.
* K versions of the stages the arms and `syscall` use: `update_timestamp`, `fault_ip_set`, `budget_ok`, `handle_fault`,
  `set_thread_state.running`, `schedule`, `activate_thread`, `switch_to_thread`, `handle_interrupt`.
Named premises: none new ([P] `P0.ArchTotal` as the stages). No [J]/[W]/[S]; no free `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryAfterInvA
import Fl4ProofsA64.P1.S1aEntryRpWVG
import Fl4ProofsA64.P1.S1aCReplyVC
import Fl4ProofsA64.P1.S1aCTcbSusV
import Fl4ProofsA64.P1.S1aCnVC

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

variable (st ar) in
/-- **The chain with `DelIn` and the kernel base kept** (module docstring). -/
def S1aKD (H : Heap) (Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt : Set U64) (Lv Re bits KLv : U64 → Nat) (n : U64) (ia ie : Nat)
    (Ac : Set U64) (K : capability.Cap → Prop) (Ty : S → Prop) (s0 s : S) : Prop :=
  ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s ∧ L.ksb s = L.ksb s0

local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

theorem S1aKD.refl {s : S} (D : CD Ub s) : KD Ub s s := ⟨Ub, subset_rfl, D, rfl⟩

/-- **Compose**: a step from the middle state (with its own chain) after a step into it. -/
theorem S1aKD.tr {s0 s1 s2 : S} {Ub1 : Set U64} (hs : Ub1 ⊆ Ub) (k : L.ksb s1 = L.ksb s0) (h : KD Ub1 s1 s2) :
    KD Ub s0 s2 :=
  let ⟨Ub2, h2, D2, k2⟩ := h
  ⟨Ub2, h2.trans hs, D2, k2.trans k⟩

theorem S1aKD.mk {s0 s : S} (h : ∃ Ub', Ub' ⊆ Ub ∧ CD Ub' s) (k : L.ksb s = L.ksb s0) : KD Ub s0 s :=
  let ⟨Ub', hs, D'⟩ := h
  ⟨Ub', hs, D', k⟩

theorem S1aChainD.ofSWK {s0 s : S} (D : CD Ub s0) (W : SW st H Cs OS Vc ia ie Ac s0 s) : KD Ub s0 s :=
  S1aKD.mk (D.ofSW W) W.1.ksb

theorem S1aChainD.ofRpWVK {s0 s : S} (D : CD Ub s0) (W : RpWV st H Cs OS Vc ia ie Ac s0 s) (hirq : IrqN st (L.ksb s) s) :
    KD Ub s0 s :=
  S1aKD.mk (D.ofRpWV W hirq) W.1.ksb

/-- **`RpPI`'s kernel-base fact** (the `ksb` field of its `RpPost`). -/
theorem RpPI.ksb {s0 s : S} (P : RpPI st H Cs OS Vc ia ie Ac s0 s) : L.ksb s = L.ksb s0 :=
  P.1.2.2.2.2.1.1.1

theorem S1aChainD.ofRpPIK {s0 s : S} (D : CD Ub s0) (P : RpPI st H Cs OS Vc ia ie Ac s0 s) : KD Ub s0 s :=
  S1aKD.mk (D.ofRpPI P) P.ksb

theorem S1aChainD.ofArmNK {s q : S} (D : CD Ub s) (P : ArmNPost st H Cs OS Vc ia ie Ac s q) : KD Ub s q :=
  S1aKD.mk (D.ofArmN P) P.2.2.2.1.1.1

theorem S1aChainD.ofArmVK {s q : S} (D : CD Ub s) (P : ArmVPost st H Cs OS Vc ia ie Ac s q) : KD Ub s q :=
  S1aKD.mk (D.ofArmV P) P.2.2.2.1.1.1

theorem S1aChainD.ofArmTK {s q : S} (D : CD Ub s) (P : ArmTPost st H Cs OS Vc Uq ia ie Ac s q) : KD Ub s q :=
  S1aKD.mk (D.ofArmT P) P.2.2.2.1.1.1

theorem S1aChainD.ofArmCnK {s q : S} (D : CD Ub s) (P : ArmCnPost st H Cs OS Vc Uq Kt ia ie Ac s q) : KD Ub s q :=
  S1aKD.mk (D.ofArmCn P) P.2.2.2.2.2.1.1.1

theorem S1aChainD.ofArmVCK {s q : S} (D : CD Ub s) (P : ArmVCPost st H Cs OS Vc Uq Kt ia ie Ac s q) : KD Ub s q :=
  P.elim D.ofArmVK D.ofArmCnK

/-! ## The stages -/

set_option maxHeartbeats 8000000 in
theorem sched.update_timestamp.chainDK (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s) :
    sched.update_timestamp st ar s a ⦃ s' _ => KD Ub s s' ⦄ := by
  have C := D.ch
  refine WP.spec_mono (WP.spec_and (sched.update_timestamp.chainD hA a D)
    (sched.update_timestamp.keepS (Vc := Vc) hA a C.sys C.sym C.blk C.del.heap C.del.os C.hc0 C.del.vr C.del.wu)) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  exact S1aKD.mk hh.1 hh.2.1.2.2.1.1

set_option maxHeartbeats 8000000 in
theorem sched.schedule.chainDK (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s) (hRV : RunVcpuInv st H.tcbs s) :
    sched.schedule st ar s a ⦃ s' _ => KD Ub s s' ⦄ :=
  WP.spec_mono (sched.schedule.sw hA a D.I D.ch.sys D.ch.sym D.ch.blk D.ch.hc0 D.ch.hks hRV) fun r W => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at W ⊢
    exact D.ofSWK W

theorem sched.activate_thread.chainDK (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s) :
    sched.activate_thread st ar s a ⦃ s' _ => KD Ub s s' ⦄ :=
  WP.spec_mono (sched.activate_thread.sw hA a D.I D.ch.hc0 D.ch.hks (SW.start D.ch.sys D.ch.sym D.ch.blk)) fun r W => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at W ⊢
    exact D.ofSWK W.1

theorem interrupt.handle_interrupt.chainDK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq : U64) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hRV : RunVcpuInv st H.tcbs s) :
    interrupt.handle_interrupt st ar s a irq ⦃ s' _ => KD Ub s s' ⦄ :=
  WP.spec_mono (interrupt.handle_interrupt.sw hA a irq D.I D.ch.sys D.ch.sym D.ch.blk D.ch.hks Pz hRV) fun r W => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at W ⊢
    exact D.ofSWK W

theorem faults.handle_fault.chainDK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (i : U64) (f : error.Fault) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s i) (hrun : L.mem s (stA i) ≠ sched.TS_INACTIVE) (hRV : RunVcpuInv st H.tcbs s) :
    faults.handle_fault st ar s a i f ⦃ s' _ => KD Ub s s' ⦄ :=
  WP.spec_mono (faults.handle_fault.rpwv hA a i f Pz (RpWV.start D.ch.sys D.ch.sym D.ch.blk) D.I D.ch.hks D.I.irq
    hc hrun hRV) fun r P => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at P ⊢
      exact D.ofRpPIK P

set_option maxHeartbeats 4000000 in
theorem sched.set_thread_state.running.chainDK {s : S} {t : U64} (D : CD Ub s) (ht : t ∈ H.tcbs)
    (hr : L.mem s (stA t) = sched.TS_RESTART) :
    sched.set_thread_state st s t sched.TS_RUNNING ⦃ s' => KD Ub s s' ⦄ := by
  have W0 : RpWI st H Cs OS Vc ia ie Ac s s := ⟨RpWV.start D.ch.sys D.ch.sym D.ch.blk, D.I.irq⟩
  have hH : H t = some .tcb := ht
  have nm : ∀ k, H t = some k → ¬ (ia ≤ t.val ∧ t.val < ie) → ∃ x ∈ OS, NamesA (capA st s x) t k :=
    fun k hk hia => by
      rw [hH] at hk; cases hk
      exact D.ch.sys.ln t .tcb hH (LiveQ.tcb hH (Or.inl (by rw [hr]; simp [sched.TS_RESTART, sched.TS_INACTIVE]))) hia
  refine WP.spec_mono (WP.spec_and (sched.set_thread_state.dmdT t sched.TS_RUNNING D.ch.blk D.ch.sys.ly.h0 D.ch.sym
    D.ch.sys.vr ht (by rw [hr]; exact restart_ne.1))
    (sched.set_thread_state.running_bxi (BlkOK.bxi D.ch.blk) ht hr)) fun s' ⟨d, h5⟩ => ?_
  obtain ⟨W, -⟩ := RpWI.dmd D.I D.ch.hc0 D.ch.hks W0 nm d h5.blk
  exact D.ofRpPIK W.toPI

set_option maxHeartbeats 8000000 in
theorem syscall.fault_ip_set.chainDK {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (v : U64)
    {P : S → Prop} (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hset : obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP v ⦃ s3 => P s3 ⦄) :
    obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP v ⦃ s3 => KD Ub s s3 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s3 extra slot ∧ P s3 ⦄ := by
  have q := D.ch.blk.1.choose_spec.choose_spec
  refine WP.spec_mono (WP.spec_and (syscall.fault_ip_set.chainD v D Pz hset)
    (obj.Tcb.set_reg.wrK s _ layout.reg.FAULT_IP v (q.tcbs _ q.curT) (by simp [layout.reg.FAULT_IP]))) ?_
  rintro s3 ⟨⟨Ub3, hs3, D3, Pz3, hP⟩, K, -, e3⟩
  exact ⟨⟨Ub3, hs3, D3, by rw [e3]; exact L.ksb_wr _ _ _⟩, Pz3, hP⟩

set_option maxHeartbeats 8000000 in
theorem syscall.budget_ok.chainDK (hA : P0.ArchTotal ar) {s : S} (a : A) {Q : S → A → Prop} (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧ Q s1 a1 ⦄) :
    syscall.budget_ok st ar s a ⦃ b s' a' => b = true ∧ KD Ub s s' ∧ Q s' a' ⦄ := by
  unfold syscall.budget_ok
  refine WP.spec_bind (WP.spec_and (sched.update_timestamp.chainDK hA a D) hpre) ?_
  rintro ⟨s1, a1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨K1, hsuf, hQ⟩ := h1
  obtain ⟨sc, c, e1, e2, e3⟩ := hsuf
  have e := Fl4ProofsA64.P1.check_budget_restart_suf ar e1 e2 e3
  simp [e]
  exact ⟨K1, hQ⟩

end Fl4ProofsA64.P1.W7.R.ST
