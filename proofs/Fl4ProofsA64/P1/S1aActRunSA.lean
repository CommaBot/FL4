import Fl4ProofsA64.P1.S1aActEntRun
import Fl4ProofsA64.P1.S1aActPrim
import Fl4ProofsA64.P1.S1aActUnkX

/-!
P1 (aarch64, Wave 30 slot 5): **`vcpu.complete_run` of the current thread keeps `SchedAct` and [J] `RunVcpuInv`** (prefix `crsa_`).

`vcpu.complete_run.pre` (MdbRunW) exports the state `s10` before the final `set_thread_state y TS_RUNNING` and the footprint `N` (user words, VCPU
words, registers, `RUN_VCPU` words) up to there. `N` avoids the node words `CUR_THREAD`, `IDLE_THREAD`, `SCHED_ACTION`, `CUR_SC` and the current
thread's `STATE`, `SC` and `IN_QUEUES` words (`CurKeep.ofW`), so `SchedAct s10` follows from `SchedAct s`; `sched.set_thread_state.schedAct` (S1aActPrim, any value)
then gives `SchedAct` at the end. `RunVcpuInv` is `UbF.rvi` of `complete_run.ub` (the run's VCPU in `TS_RUNNING_VM`: [J] `RunVcpuInv`).

* **`vcpu.complete_run.schedRv`**: the premises of `eek_completeRun_chainDK` plus `SchedAct s`: `⦃ SchedAct ∧ RunVcpuInv ⦄`.
* **`syscall.handle_vcpu_run_exit.entDS` / `.exitS`**: `handle_vcpu_run_exit.entD` / `.exit` without their `[S]` (`complete_run`'s `SchedAct ∧ RunVcpuInv` is now this file's).

No `[S]`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "C0" s0:max s:max => Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s

set_option maxHeartbeats 16000000 in
/-- **`complete_run` of the current thread keeps `SchedAct` and `RunVcpuInv`** (module docstring). -/
theorem vcpu.complete_run.schedRv (hA : P0.ArchTotal ar) {s : S} (a : A) (stop m1 m2 m3 : U64) (D : CD Ub s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : ∀ y ∈ H.tcbs, L.actionW s ≠ y) (hnb : ¬ BlockedR (L.mem s (stA (L.curW s)))) (hRV : RunVcpuInv st H.tcbs s)
    (hs : SchedAct st s) :
    vcpu.complete_run st ar s a (L.curW s) stop m1 m2 m3 ⦃ s' _ => SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  obtain ⟨Dc, I⟩ := D
  have B := Dc.sys
  have h := Dc.blk
  have q := h.1.choose_spec.choose_spec
  have hct : L.curW s ∈ H.tcbs := q.curT
  have hN := q.nodes _ q.cur
  have hT := q.tcbs _ hct
  have c0 : C0 s s := ⟨hcsc, Ac, BlkOK.bxi h, rfl, rfl, Or.inl rfl, hna, hnb, WritesIn.refl _ _⟩
  have hW' : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  let U0 : Set U64 := {b | b ∈ Uq ∧ FrBw H OS b ∧ FrCw st OS s b}
  have hUs : ∀ b ∈ U0, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b := fun b hb => I.vty.usr b hb.1
  have hUF : ∀ b ∈ U0, FrBw H OS b ∧ FrCw st OS s b := fun b hb => hb.2
  have hBuf : ∀ x', WritesIn st s x' (RnN st H Cs Vc U0 (L.curW s) (L.ksb s)) → RunBuf st U0 x' (L.curW s) :=
    fun x' w => runBuf_of I B (I.del.vc.bcov _ hct)
      ((RunW.osk I h (w.mono fun b hb => rnn_runW hUF hct hb)).capA (I.del.vc.bcov _ hct))
  have hWv : ∀ b, VcW Vc b → b ∈ H.omega := fun b hb => by
    obtain ⟨v, hv, o, ho, h8, rfl⟩ := hb
    exact (hW' v hv o ho h8).2.1
  by_cases hv0 : L.mem s (runVcpuA (L.curW s)) = 0#u64
  · unfold vcpu.complete_run
    rw [eq_of_spec_fd P0.Consts.layout.tcb.RUN_VCPU.spec]
    simp only [lift, bind_ok, L.read_eq]
    have hv0' : L.mem s (core.num.U64.wrapping_add (L.curW s) 3672#u64) = 0#u64 := hv0
    rw [if_pos hv0']
    exact (WP.spec_ok _).2 ⟨hs, hRV⟩
  · have hvm := hRV _ hct hv0
    have hvc : L.mem s (runVcpuA (L.curW s)) ∈ Vc := (I.vty.run _ hct).resolve_left hv0
    have hbuf := hBuf s (WritesIn.refl _ _)
    refine WP.spec_mono (WP.spec_and (vcpu.complete_run.pre hA c0 hW' hUs a _ stop m1 m2 m3 hct (fun _ => hvc) (fun _ => hbuf))
      (vcpu.complete_run.ub hA c0 a _ stop m1 m2 m3 hct hvm (fun _ => hW' _ hvc) hUs hbuf)) fun r hr => ?_
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at hr ⊢
    obtain ⟨⟨-, hcase⟩, F, -⟩ := hr
    refine ⟨?_, F.rvi hRV⟩
    rcases hcase with rfl | ⟨s10, c10, w10, e10⟩
    · exact hs
    · have k10 : CurKeep st s s10 := by
        refine CurKeep.ofW q w10 (fun o ho hb => ?_) (fun K hK hb => ?_)
        · rcases hb with hb | hb | ⟨z, hz, hb | hb⟩
          · exact out_ne_node (hUs _ hb).out q.cur hN (o := o) (by omega) rfl
          · exact out_ne_node (q.omega _ (hWv _ hb)) q.cur hN (o := o) (by omega) rfl
          · obtain ⟨K', h1, h2, h3, e⟩ := hb
            exact node_ne_field hN (o := o) (by omega) hz (q.tcbs z hz) (K := K') (by omega) e
          · exact node_ne_field hN (o := o) (by omega) hz (q.tcbs z hz) (K := 3672#u64) (by simp) hb
        · rcases hb with hb | hb | ⟨z, hz, hb | hb⟩
          · exact out_ne_field (hUs _ hb).out q.curT hT (K := K) (by omega) rfl
          · exact out_ne_field (q.omega _ (hWv _ hb)) q.curT hT (K := K) (by omega) rfl
          · obtain ⟨K', h1, h2, h3, e⟩ := hb
            exact field_ne hT (q.tcbs z hz) (K1 := K) (K2 := K') (by omega) (by omega) (fun _ => by omega) e
          · have h36 : (3672#u64).val = 3672 := by simp
            exact field_ne hT (q.tcbs z hz) (K1 := K) (K2 := 3672#u64) (by omega) (by omega) (fun _ => by omega) hb
      have hs10 : SchedAct st s10 := SchedAct.ofCurKeep hs k10
      obtain ⟨Ac10, hb10⟩ := c10.bxi
      have q10 := hb10.1.choose_spec.choose_spec
      exact spec_of_eq (sched.set_thread_state.schedAct (X := ∅) s10 (L.curW s) sched.TS_RUNNING q10 hct hs10) e10

set_option maxHeartbeats 16000000 in
/-- **The VCPU guest-exit entry with the exit chain, no `[S]`** (`handle_vcpu_run_exit.entD` with `complete_run.schedRv` for its `SchedAct ∧ RunVcpuInv`). -/
theorem syscall.handle_vcpu_run_exit.entDS (hA : P0.ArchTotal ar) {s : S} (a : A) (stop w1 w2 w3 : U64) (D : CD Ub s)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => RunVcpuInv st H.tcbs s1 ∧
      vcpu.complete_run st ar s1 a1 (L.curW s1) stop w1 w2 w3 ⦃ s2 a2 => BudgetSuff st ar s2 a2 ⦄ ⦄) :
    syscall.handle_vcpu_run_exit st ar s a stop w1 w2 w3 ⦃ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  refine syscall.handle_vcpu_run_exit.entD hA a stop w1 w2 w3 D hU hC ni ?_
  refine WP.spec_mono (WP.spec_and (WP.spec_and hpre (sched.update_timestamp.chainDK hA a D))
    (sched.update_timestamp.curKeep hA a D)) fun r h => ?_
  obtain ⟨s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨⟨⟨hRV1, hcr⟩, ⟨Ub1, hs1, D1, k1⟩⟩, ck⟩ := h
  have C1 : CurRun st s1 := hC.of_keep ck
  have ni1 : L.idleW s1 ≠ L.curW s1 := by rw [ck.1, ck.2.1]; exact ni
  have f := C1 ni1
  have hna : ∀ y ∈ H.tcbs, L.actionW s1 ≠ y := fun y hy e =>
    ne0_of_heap D1.ch.sys.ly.h0 hy (by rw [← e]; exact f.1)
  have hnb : ¬ BlockedR (L.mem s1 (stA (L.curW s1))) := fun h => h.elim f.2.2.1 f.2.2.2.1
  have hsA1 : SchedAct st s1 := SchedAct.ofCurKeep (SchedAct.ofCurRun hC) ck
  refine ⟨hRV1, WP.spec_mono (WP.spec_and hcr (vcpu.complete_run.schedRv hA a1 stop w1 w2 w3 D1 f.2.2.2.2.2.2 hna hnb hRV1 hsA1))
    fun r2 h2 => ?_⟩
  obtain ⟨s2, a2⟩ := r2
  simp only [WP.uncurry'_pair] at h2 ⊢
  exact ⟨h2.1, h2.2.2, h2.2.1⟩

/-- **The VCPU guest-exit entry from an entry state ends in an exit state, no `[S]`.** -/
theorem syscall.handle_vcpu_run_exit.exitS (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (stop w1 w2 w3 : U64)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => RunVcpuInv st H.tcbs s1 ∧
      vcpu.complete_run st ar s1 a1 (L.curW s1) stop w1 w2 w3 ⦃ s2 a2 => BudgetSuff st ar s2 a2 ⦄ ⦄) :
    syscall.handle_vcpu_run_exit st ar s a stop w1 w2 w3 ⦃ s' _ =>
      S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, -, hU, hC, ni, -⟩ := E
  refine WP.spec_mono (syscall.handle_vcpu_run_exit.entDS hA a stop w1 w2 w3 D hU hC ni hpre) fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact S1aExitState.ofEntD h

end Fl4ProofsA64.P1.W7.R.ST
