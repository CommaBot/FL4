/-
P1 (aarch64, A64-P1 Wave-31 slot 4): **`ARMVCPURun` (`vcpu::decode_run`) keeps `SchedAct` and [J] `RunVcpuInv`**.

* **`vcpu.decode_run.act`**: from `SchedAct` and `RunVcpuInv` at the decode's state, both hold at every exit. This is where the
  invariant's `RUN_VCPU ≠ 0 → TS_RUNNING_VM` is established (`vcpu.run_tail.rvi`). An instance of `vcpu.decode_run.pcr`
  (`MdbRunQ`): the error leaves keep the state; before the tail the stall keeps both (`remote_tcb_stall.schedAct`, `UbF.rvi`)
  and the `WsfW` writes touch no `STATE` / `RUN_VCPU` / queue / node word; then `set_thread_state.schedAct`, `run_tail.rvi`,
  `vcpu.check.schedAct` and `vcpu.check.rvB`.

**Premises**: [P] `P0.ArchTotal`; [J] `RunVcpuInv` and `SchedAct` at the start; the decode's per-state facts `DelIn`, `DecPre`,
`SysPlace`, `SysL` (those of `vcpu.decode_run.runS`; no `[P] VcPl` / `VcObj`: the VCPU's words come from `DelIn.vty`). No new
predicate, no `[S]`. No concrete witness: `S2` has no VCPU object, so `DecPre` at a `Vcpu` cap is [V?]. New file only.
-/
import Fl4ProofsA64.P1.MdbRunQ
import Fl4ProofsA64.P1.RunVcpuFam
import Fl4ProofsA64.P1.S1aActArm
import Fl4ProofsA64.P1.S1aActVckRv

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "C0" s0:max s:max => Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s

set_option maxHeartbeats 16000000 in
/-- **`vcpu::decode_run` keeps `SchedAct` and `RunVcpuInv`** (module docstring). -/
theorem vcpu.decode_run.act (hA : P0.ArchTotal ar) {s : S} {vc : U64} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hcap : obj.Slot.cap st slot s = ok (.Vcpu vc)) (a : A) (len : U64) (call : Bool) (buf : U64)
    (hs : SchedAct st s) (hRV : RunVcpuInv st H.tcbs s) :
    vcpu.decode_run st ar s a vc len call buf ⦃ _ s' _ => SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  refine vcpu.decode_run.pcr hA I D P hcap a len call buf (Φ := fun _ s' => SchedAct st s' ∧ RunVcpuInv st H.tcbs s')
    (fun _ => ⟨hs, hRV⟩) fun x0 x a0 a1 a' h0 w0 _ c d => ?_
  have hb0 := D.bxi.blk
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have hvc : vc ∈ Vc := I.vcc slot P.src vc (by rw [capA_eq] at hcap; exact okinj hcap)
  have hW' : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  have hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => (I.vty.w hb).2
  let U0 : Set U64 := {b | b ∈ Ub ∧ FrBw H OS b ∧ FrCw st OS s b}
  have hUs : ∀ b ∈ U0, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b := fun b hb => I.vty.usr b hb.1
  have hUF : ∀ b ∈ U0, FrBw H OS b ∧ FrCw st OS s b := fun b hb => hb.2
  -- the stall (or nothing)
  have X0 : SchedAct st x0 ∧ RunVcpuInv st H.tcbs x0 ∧
      BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x0 ∧ L.curW x0 = L.curW s := by
    rcases h0 with rfl | e
    · exact ⟨hs, hRV, D.bxi, rfl⟩
    have h1 := smp.remote_tcb_stall.schedAct hA s a0 (L.mem s (wa vc vcpu.TCB)) D.bxi hs
    have h2 := smp.remote_tcb_stall.ub hA ((Stalled.refl0 D).cur0 D) a0 (L.mem s (wa vc vcpu.TCB))
    rw [e, WP.spec_ok] at h1 h2
    simp only [WP.uncurry'_pair] at h1 h2
    exact ⟨h1.1, h2.1.rvi hRV, h1.2.1, h1.2.2.1⟩
  obtain ⟨hs0, hRV0, hb, ec0⟩ := X0
  obtain ⟨⟨Q, R, q⟩, -, -, -, -⟩ := hb.blk
  -- the `WsfW` writes
  have ek : ActKey st x = ActKey st x0 ∧ RunK st x0 x := by
    refine ActKey.of_off q w0 fun b hb' => ?_
    rcases hb' with ⟨o, -, ho, h8, rfl⟩ | ⟨z, hz, ⟨K', k1, k2, k3, rfl⟩⟩
    · exact outside_off q (q.omega _ (hW' vc hvc o ho h8).2.1)
    · exact ⟨fun o ho _ => node_ne_field (K := K') (q.nodes _ q.cur) ho hz (q.tcbs z hz) (by omega),
        fun K hK => field_ne (q.tcbs _ q.curT) (q.tcbs z hz) (by omega) (by omega) (fun _ => by omega)⟩
  have kf : ∀ y ∈ H.tcbs, ∀ F : U64, (F.val = 3328 ∨ F.val = 3672) → L.mem x (wa y F) = L.mem x0 (wa y F) := by
    intro y hy F hF
    have hy' := q.tcbs y hy
    refine w0.mem_eq (field_aligned hy' (by omega) (by omega)) ?_
    rintro (⟨o, -, ho, h8, e⟩ | ⟨z, hz, ⟨K', k1, k2, k3, e⟩⟩)
    · exact out_ne_field (q.omega _ (hW' vc hvc o ho h8).2.1) hy hy' (K := F) (by omega) (congrArg UScalar.val e)
    · exact field_ne hy' (q.tcbs z hz) (K1 := F) (K2 := K') (by omega) (by omega) (fun _ => by omega) e
  have hRVx : RunVcpuInv st H.tcbs x :=
    hRV0.keep (fun y hy => by rw [stA_eq]; exact kf y hy 3328#u64 (Or.inl (by simp)))
      (fun y hy => kf y hy 3672#u64 (Or.inr (by simp)))
  have hsx : SchedAct st x := hs0.ofKey ek.1
  -- `RUN_VCPU(ct) := vc`, the Stage-2 root, `TS_RUNNING_VM`
  unfold runTailProg
  obtain ⟨Acx, hbx⟩ := c.bxi
  obtain ⟨⟨Qx, Rx, qx⟩, -, -, -, -⟩ := hbx.blk
  have ecx : L.curW x = L.curW s := c.curEq
  obtain ⟨c8, i8, e8, -⟩ := Cur0.vfC (K := 3672#u64) (v := vc) c hct (Or.inr (by simp))
  have hctx : L.curW s ∈ H.tcbs := hct
  have w8 : WritesIn st x (L.wr x (wa (L.curW s) 3672#u64) vc) (· = wa (L.curW s) 3672#u64) :=
    writesIn_wr (field_aligned (qx.tcbs _ hct) (by simp) (by simp))
  have ek8 : ActKey st (L.wr x (wa (L.curW s) 3672#u64) vc) = ActKey st x ∧
      RunK st x (L.wr x (wa (L.curW s) 3672#u64) vc) := by
    refine ActKey.of_off qx w8 fun b e => ?_
    subst e
    exact ⟨fun o ho _ => node_ne_field (K := 3672#u64) (qx.nodes _ qx.cur) ho hct (qx.tcbs _ hct) (by simp),
      fun K hK => field_ne (qx.tcbs _ qx.curT) (qx.tcbs _ hct) (by omega) (by simp) (fun _ => by simp; omega)⟩
  have hs8 := hsx.ofKey ek8.1
  refine WP.spec_bind (set_stage2_root_same hA _ a' _) ?_
  rintro ⟨s9, a3⟩ e9
  try simp only [uncurry_apply_pair, WP.uncurry'_pair] at e9 ⊢
  subst e9
  obtain ⟨Ac8, hb8⟩ := c8.bxi
  obtain ⟨⟨Q8, R8, q8⟩, hB8, hX8, hS8, hSg8⟩ := hb8.blk
  have h1 := vcpu.run_tail.rvi x (L.curW s) vc qx.tcbs hct hRVx Q8 R8 q8 hX8.1 hSg8.sub
  have h2 := sched.set_thread_state.schedAct (X := ∅) _ (L.curW s) sched.TS_RUNNING_VM q8 hct hs8
  have h3 := sched.set_thread_state.vm_cur0I c8 (Cur0.curEq c8)
  have h4 := sts_fine (L.wr x (wa (L.curW s) 3672#u64) vc) (L.curW s) sched.TS_RUNNING_VM (q8.nodes _ q8.cur)
    (qx.tcbs _ hct)
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and h1 h2) h3) h4) fun s10 hs10 => ?_
  obtain ⟨⟨⟨⟨-, erv, rv10⟩, sa10⟩, c10, i10, k10⟩, w10⟩ := hs10
  -- `vcpu.check`
  have d8 := d.trans (RQ.ofV hbx.blk hct (fun b hb' => (hUs b hb').ksb d.w.1) hWv (rnv_wr_rv (qx.tcbs) hct) i8)
  have d10 := d8.trans (RQ.ofV hb8.blk hct (fun b hb' => (hUs b hb').ksb d8.w.1) hWv (rnv_sts q8.cur rfl w10) i10)
  have ec10 : L.curW s10 = L.curW s := c10.curEq
  have c10' := c10
  obtain ⟨hcsc, Ac10, hb10, -, ecs10, esc10, hna10, -, -⟩ := c10'
  have hcsc10 : L.mem s10 (scA (L.curW s10)) ≠ 0#u64 → L.cscW s10 = L.mem s10 (scA (L.curW s10)) := by
    rw [ec10, ecs10]
    rcases esc10 with e | e
    · rw [e]; exact hcsc
    · exact fun h => absurd e h
  have hU10 : ∀ b ∈ U0, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s10 b := fun b hb' => (hUs b hb').ksb d10.w.1
  have hrv : L.mem s10 (runVcpuA (L.curW s10)) = vc := by rw [ec10]; exact erv
  have hBuf : ∀ x', WritesIn st s10 x' (RnN st H Cs Vc U0 (L.curW s10) (L.ksb s10)) → RunBuf st U0 x' (L.curW s10) := by
    intro x' w
    rw [ec10] at w ⊢
    have w' : WritesIn st s x' (RnN st H Cs Vc U0 (L.curW s) (L.ksb s)) :=
      (d10.w.trans w).mono fun _ hb' => hb'.elim id fun h => h.imp (RnV.ksb d10.w.1) id
    exact runBuf_of I B (I.del.vc.bcov _ hct)
      ((RunW.osk I hb0 (w'.mono fun b hb' => rnn_runW hUF hct hb')).capA (I.del.vc.bcov _ hct))
  rw [← ec10]
  refine WP.spec_bind (WP.spec_and
    (vcpu.check.schedAct (Vc := Vc) (U := U0) hA a3 hb10.blk hcsc10 hna10 hW' hU10 (Or.inr (hrv ▸ hvc)) hBuf sa10)
    (vcpu.check.rvB (Vc := Vc) (U := U0) hA a3 hb10.blk hcsc10 hna10 hW' hU10 (Or.inr (hrv ▸ hvc)) hBuf rv10)) ?_
  rintro ⟨s11, a4⟩ h
  simp only [WP.uncurry'_pair] at h
  exact (WP.spec_ok _).2 ⟨h.1.1, h.2⟩

end Fl4ProofsA64.P1.W7.R.ST
