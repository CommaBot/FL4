/-
P1 (aarch64, gen 156): **VCPU SetTCB (`decode_set_tcb`) to `ArmQIAt ∧ TabKeepOrZero`** (Architect ruling of 13:43Z,
item 1) on MdbRunF's `RunB` frame, reusing the deletion line's exact `unbind` walks (no new walk of `unbind`).

* **`vw_runB`**: a QueueVsWs `VW` word with the run frame `U ⊆ FrBw H OS` is a MdbRunF `RunB` word (MdbRunQ's
  `rnn_runW` cases, plus the bound-VCPU word 3664).
* **`DMB.ofCw`**: a `RunB` step whose liveness frame is `LvX.cw Cw` (only `STATE` words of `Cw` threads, each neither
  `TS_BLOCKED_ON_REPLY` nor `TS_INACTIVE` before) with the endpoint / notification state words kept is a `DMB 0 0`
  step (MdbRunF's `DMU.ofTc` body with MdbLiveM's `NzM.ofCw` / `LvM.ofNzM` for the liveness clause, `BorK.of_lvS`).
  **`DMB.ofVW`**: the same from a `VW` footprint (MdbLiveV's `LvF.ofVW`, MdbLiveT's `ep_kept` as in `ep_kept_vw`).
* **`vcpu.decode_set_tcb.armQ`**: from the decode's state `s`, with the run frame `U0 = Ub ∩ FrBw H OS` (as
  `decode_run`): `VcOK … U0` / `VcTy … U0 s` read off `DelIn` (`I.del.vc`, `I.vty`; `buf` by MdbRunQ's `runBuf_of`).
  The caller's restart (`Cw = {ct}`, runnable at `s`: `DecPre.run`; `DS.sts` for `VcTy`), `unbind vc` and
  `unbind old_v` (QueueVcTyThr's `vcpu.unbind.ubV`, QueueVsWs's `vcpu.unbind.vw` with `Cw = UbCw`: callers in
  `TS_RUNNING_VM`; `old_v ∈ Vc` by `VcTy.bnd` at the state after the first unbind), the stall of the target
  (`remote_tcb_stall.vw`, no `STATE` word), `vc + TCB := ptr` (a VCPU word), `set_bound ptr vc` (3664), the VM-root
  reload (no store write, `set_vm_root_ok_s`). Each step is a `DMB 0 0` step by `DMB.ofVW` (`DMB.trans`); closed by
  MdbRunF's `SysL.dfMDB` (`p = q = 0`) and MdbRunQ's `ArmQIAt.ofRunB0`. The target `ptr ∈ H.tcbs` by `DecPre.extra`.
* **`syscall.decode_invocation.setTcb_armQIAt`**.
* (gen 164, main #139 re-extraction after #134) after the stall of the target, its run in flight ends first:
  `complete_run ptr` in `TS_RUNNING_VM` (QueueVcTyThr's `complete_run.ubV` + QueueVsWs's `complete_run.vw` with
  `Cw = {ptr}`), else `cancel_run ptr` (the run VCPU's `RUN_CALLER` and `ptr`'s `RUN_VCPU` := 0, `vw_wr_vc` /
  `vw_wr_lnk`; the run VCPU in `Vc` by `VcTy.run`) — each a `DMB 0 0` step by `DMB.ofVW`; `VcTy … U0` is carried
  through the second unbind and the stall (`DS` / `keepZ`) for it.

(A64-S1A gen 40, Architect ruling for gen 40, R3) `vcpu.decode_set_tcb.armQ` and `setTcb_armQIAt` also post `ArmVsK`
(last conjunct; MdbRunQ's `ofRunB0`).

Named premises: none. Case facts: none new (`DelIn`, `HeapKsOff` as the other arms; `vc ∈ Vc` by `DelIn.vcc` at the
invoked slot). QueueDecVcpuB's [P] `VcpuObjA` and QueueUnbindB's [P] `VcPl` are not read.
-/
import Fl4ProofsA64.P1.MdbRunQ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat} {sd : S}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "C0" s0:max s:max => Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s

/-! ## The frame -/

/-- **A `VW` word with the run frame inside `FrBw` is a `RunB` word** (module docstring). -/
theorem vw_runB {s0 : S} {Cw : U64 → Prop} {b : U64} (hU : ∀ b ∈ U, FrBw H OS b ∧ FrCw st OS sd b)
    (h : VW st H.tcbs Cs Vc U (L.ksb s0) Cw b) : RunB st H Cs Vc OS sd s0 b := by
  rcases h with hb | hv | ⟨y, hy, ⟨K, k1, k2, -, e⟩ | e | e | ⟨-, e⟩⟩ | ⟨c, hc, o, ho, h88, s1, e1, e⟩
  · exact Or.inl (Or.inr (hU b hb))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hv))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨y, hy, K, by omega, by omega, by omega,
      ⟨by omega, by omega, by omega, by omega⟩, e⟩))))
  · exact Or.inr ⟨y, hy, e⟩
  · exact Or.inl (Or.inl (Or.inr ⟨y, hy, e⟩))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨y, hy, 3328#u64, by simp, by simp, by simp,
      ⟨by simp, by simp, by simp, by simp⟩, e.trans (stA_eq y)⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨c, hc, o, ho, h88, by rw [e, nodeAt_of_ksb e1]⟩)))))

/-- **A `RunB` step writing only `STATE` words of live-and-not-reply-blocked threads is a `DMB 0 0` step**
(module docstring). -/
theorem DMB.ofCw {Cw : U64 → Prop} {s s' : S} (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) (f : WritesIn st s s' (RunB st H Cs Vc OS sd s))
    (g : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.cw Cw) s s')
    (he : ∀ e, (H e = some .ep ∨ H e = some .ntfn) → L.mem s' (epTSA e) = L.mem s (epTSA e))
    (hc : ∀ y, Cw y → L.mem s (stA y) ≠ sched.TS_BLOCKED_ON_REPLY ∧ L.mem s (stA y) ≠ sched.TS_INACTIVE) :
    DMB st H Cs Vc OS sd 0#u64 0#u64 s s' := by
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hI : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  have ht3 : ∀ y k, (LvX.cw Cw).t y k → k = 3328 := fun _ _ e => e.2
  have Y' : SymL st H Cs s' := ⟨Y.dbg.lv hz g (fun y k e => by rw [ht3 y k e]; decide),
    Y.yld.lv hX.2.2.yt g (fun y k e => by rw [ht3 y k e]; decide) (fun _ _ e => (e : False).elim)⟩
  have VR' : ValidReplies st H s' := ValidReplies.lv VR hX.2.1 g (fun _ _ e => (e : False).elim)
    (fun _ _ e => e) (BorK.of_lvS g fun y k e => (hc y e.1).1)
  have lm : LvM st H Cs 0#u64 s s' := LvM.ofNzM (NzM.ofCw g (fun y e => (hc y e).2) he) Y Y' hz h0
  refine ⟨f, fun x hp _ hl => lm x hp hl, g.idle, ?_, VR', Y'⟩
  rw [g.idle]
  exact g.t _ hI 3464#u64 (by unfold LvO; simp) fun e => absurd e.2 (by decide)

/-- **A `VW` step with the run frame inside `FrBw`** (module docstring). -/
theorem DMB.ofVW {Cw : U64 → Prop} {s s' : S} (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) (hU : ∀ b ∈ U, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b)
    (hUF : ∀ b ∈ U, FrBw H OS b ∧ FrCw st OS sd b) (hW : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame)
    (w : WritesIn st s s' (VW st H.tcbs Cs Vc U (L.ksb s) Cw)) (hi : L.idleW s' = L.idleW s)
    (hc : ∀ y, Cw y → L.mem s (stA y) ≠ sched.TS_BLOCKED_ON_REPLY ∧ L.mem s (stA y) ≠ sched.TS_INACTIVE) :
    DMB st H Cs Vc OS sd 0#u64 0#u64 s s' := by
  have g := LvF.ofVW (LvC.of_blk h) (fun b hb => ⟨(hU b hb).out, (hU b hb).sg⟩) hW w hi
  refine DMB.ofCw h h0 Y VR (w.mono fun _ hb => vw_runB hUF hb) g (ep_kept h w fun b _ hb => ?_) hc
  rcases hb with hb | hb | ⟨y, hy, ⟨K, -, k2, -, rfl⟩ | rfl | rfl | ⟨-, rfl⟩⟩ | ⟨c, hc, o, ho, -, s1, e1, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (hU b hb).eps))
  · exact Or.inl (hW b hb).1
  · exact Or.inr (Or.inl ⟨y, hy, K, by omega, rfl⟩)
  · exact Or.inr (Or.inl ⟨y, hy, 3664#u64, by simp, rfl⟩)
  · exact Or.inr (Or.inl ⟨y, hy, 3672#u64, by simp, rfl⟩)
  · exact Or.inr (Or.inl ⟨y, hy, 3328#u64, by simp, stA_eq y⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, hc, o, ho, s1, e1, rfl⟩))

/-! ## `decode_set_tcb` -/

set_option hygiene false in
/-- An error leaf with the state unchanged. -/
local macro "errQ" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 E0
  | (simp only [bind_ok, bind_tc_ok, lift, error.illegal, error.truncated, error.range, error.invalid_arg,
      error.invalid_cap]
     first | exact E0 | exact (WP.spec_ok _).2 E0))

set_option maxHeartbeats 4000000 in
/-- **`decode_set_tcb.armQ` exporting the slot fact** (A64-S1A gen 41). -/
theorem vcpu.decode_set_tcb.armS (hA : P0.ArchTotal ar) {s : S} {vc : U64} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Vcpu vc)) (a : A) :
    vcpu.decode_set_tcb st ar s a vc extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ := by
  have hb0 : BK s := D.bxi.blk
  obtain ⟨Q0, R0, q0⟩ := hb0.1
  have hT : TcbPlaced H.tcbs := q0.tcbs
  have hct : L.curW s ∈ H.tcbs := q0.curT
  have c0 : C0 s s := (Stalled.refl0 D).cur0 D
  have hvc : vc ∈ Vc := I.vcc slot P.src vc (by rw [capA_eq] at hcap; exact okinj hcap)
  have hW : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  have hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => (I.vty.w hb).2
  have E0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s ∧ ArmVsK st H OS Vc s s ∧ OSKeep st OS s s :=
    (fun h => ⟨h.1, h.2, ArmVsK.refl s, OSKeep.rfl' s⟩) (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, hb0⟩ id (PoolR.refl s) (ArmVs.refl s))
  -- the run frame and the VCPU typing on it
  let U0 : Set U64 := {b | b ∈ Ub ∧ FrBw H OS b ∧ FrCw st OS s b}
  have hUs : ∀ b ∈ U0, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b := fun b hb => I.vty.usr b hb.1
  have hUF : ∀ b ∈ U0, FrBw H OS b ∧ FrCw st OS s b := fun b hb => hb.2
  have hV0 : VcOK H.tcbs H.scs H.scBits OS Vc U0 := ⟨I.del.vc.os, I.del.vc.sc,
    fun b hb => I.del.vc.ubos b hb.1, fun b hb => I.del.vc.ubv b hb.1, I.del.vc.bcov, I.del.vc.fit, I.del.vc.disj⟩
  have hv0 : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc U0 s :=
    ⟨I.vty.obj, I.vty.bnd, I.vty.run, hUs, fun t ht _ => runBuf_of I B (I.del.vc.bcov t ht) rfl, I.vty.ks⟩
  -- one `VW` step
  have stp : ∀ {x x' : S} {Cw : U64 → Prop}, (C0 s x) → DMB st H Cs Vc OS s 0#u64 0#u64 s x →
      WritesIn st x x' (VW st H.tcbs Cs Vc U0 (L.ksb x) Cw) → L.idleW x' = L.idleW x →
      (∀ y, Cw y → L.mem x (stA y) ≠ sched.TS_BLOCKED_ON_REPLY ∧ L.mem x (stA y) ≠ sched.TS_INACTIVE) →
      DMB st H Cs Vc OS s 0#u64 0#u64 s x' := fun {x x' Cw} c d w hi hc => by
    obtain ⟨Ac', hb⟩ := c.bxi
    exact d.trans (DMB.ofVW hb.blk B.ly.h0 d.sym d.vr (fun b hb' => (hUs b hb').ksb d.w.1) hUF hWv w hi hc)
  have vm : ∀ {x : S} {y : U64}, L.mem x (stA y) = sched.TS_RUNNING_VM →
      L.mem x (stA y) ≠ sched.TS_BLOCKED_ON_REPLY ∧ L.mem x (stA y) ≠ sched.TS_INACTIVE := fun e => by
    rw [e]; exact ⟨runnable_ne_reply (Or.inr (Or.inr rfl)), runnable_ne_inactive (Or.inr (Or.inr rfl))⟩
  have d0 : DMB st H Cs Vc OS s 0#u64 0#u64 s s :=
    ⟨WritesIn.refl _ _, fun _ _ _ h => h, rfl, rfl, B.vr, Y⟩
  -- the close
  have fin : ∀ {x : S}, (C0 s x) → DMB st H Cs Vc OS s 0#u64 0#u64 s x →
      ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x ∧ ArmVsK st H OS Vc s x ∧
        OSKeep st OS s x := fun {x} c d => by
    have hp0 : ∀ k, H 0#u64 = some k → ∃ y ∈ OS, NamesA (capA st s y) 0#u64 k := fun k hk => by
      rw [B.ly.h0] at hk; cases hk
    have hS' := SysL.dfMDB I.del.heap I.del.os I.del.vc (fun b hb => (I.vty.w hb).2.1) hb0 I.del.sca hp0 hp0 B d
    obtain ⟨Ac', hb'⟩ := c.bxi
    have A' := ArmQIAt.ofRunB0 I B hks P.core0 hb0 d.w hS' hb'.blk
    exact ⟨A'.1, A'.2.1.toDel, A'.2.2, RunB.osk I.del.os I.del.sca I.del.vc hb0 d.w⟩
  unfold vcpu.decode_set_tcb vcpu.set_bound
  rw [eq_of_spec_fd P0.Consts.layout.tcb.VCPU.spec, eq_of_spec_fd P0.Consts.layout.tcb.RUN_VCPU.spec]
  have hl0 : (0#usize).val < extra.val.length := by rw [extra.property]; simp
  refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra 0#usize hl0) fun sl hsl => ?_
  simp only [obj.Slot.is_null, bind_ok]
  refine spec_ite (fun _ => by errQ) (fun h0 => ?_)
  have hmem : sl ∈ extra.val := hsl ▸ List.getElem_mem hl0
  have hne : sl ≠ 0#u64 := by simpa using h0
  refine WP.spec_bind (D.extra s (WritesIn.refl _ _) sl hmem hne) fun c hc => ?_
  cases c
  all_goals try errQ
  rename_i ptr
  have hp : ptr ∈ H.tcbs := hc.2.1 ptr rfl
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  -- the caller's restart
  refine WP.spec_bind (WP.spec_and (Cur0.restart D) (WP.spec_and
    (sts_fine s (L.curW s) sched.TS_RESTART (q0.nodes _ q0.cur) (hT _ hct))
    (sched.set_thread_state.restart_blk (Es := ∅) s _ hb0 hct (runnable_ok D.run).1 (runnable_ok D.run).2)))
    fun s1 hs1 => ?_
  obtain ⟨c1, w1, -, -, -, k1⟩ := hs1
  have hv1 := hv0.keepZ (DS.sts I.del.os hV0 q0 hW hct w1).2
  have d1 := stp c0 d0 ((rnv_sts (Vc := Vc) (U := U0) (ct := L.curW s) q0.cur rfl w1).mono
    fun _ hb => rnv_vw hct hb) k1.idleW (fun y e => by
      subst e; exact ⟨runnable_ne_reply D.run, runnable_ne_inactive D.run⟩)
  -- `unbind vc`
  refine WP.spec_bind (WP.spec_and (vcpu.unbind.ubV hA I.del.os hV0 c1 hv1 a vc hvc)
    (vcpu.unbind.vw hA I.del.os hV0 c1 hv1 a vc hvc)) ?_
  rintro ⟨s2, a1⟩ ⟨⟨F2, D2⟩, w2⟩
  try simp only [uncurry_apply_pair, WP.uncurry'_pair]
  have hv2 := hv1.keepZ D2.2
  have d2 := stp c1 d1 w2 F2.idle fun y e => vm e.2
  -- `unbind old_v`
  step with vcpu.bound.spec as ⟨ov, eov⟩
  refine WP.spec_bind (Pₘ := fun r : S × A => (C0 s r.1) ∧ DMB st H Cs Vc OS s 0#u64 0#u64 s r.1 ∧
      VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc U0 r.1) ?_ ?_
  · split
    · rename_i hov
      have hov0 : ov ≠ 0#u64 := by simpa using hov
      have hovV : ov ∈ Vc := by
        rw [eov]; exact (hv2.bnd ptr hp).resolve_left (by rw [← eov]; exact hov0)
      refine WP.spec_mono (WP.spec_and (vcpu.unbind.ubV hA I.del.os hV0 F2.cur hv2 a1 ov hovV)
        (vcpu.unbind.vw hA I.del.os hV0 F2.cur hv2 a1 ov hovV)) ?_
      rintro ⟨s3, a2⟩ ⟨⟨F3, D3⟩, w3⟩
      exact ⟨F3.cur, stp F2.cur d2 w3 F3.idle fun y e => vm e.2, hv2.keepZ D3.2⟩
    · exact (WP.spec_ok _).2 ⟨F2.cur, d2, hv2⟩
  rintro ⟨s3, a2⟩ ⟨c3, d3, hv3⟩
  try simp only [uncurry_apply_pair, WP.uncurry'_pair]
  -- the stall of the target
  refine WP.spec_bind (WP.spec_and (WP.spec_and (smp.remote_tcb_stall.ub hA c3 a2 ptr)
    (smp.remote_tcb_stall.vw (Vc := Vc) (Ub := U0) hA c3 a2 ptr))
    (smp.remote_tcb_stall.ds hA I.del.os hV0 hW c3 a2 ptr)) ?_
  rintro ⟨s4, a3⟩ ⟨⟨⟨F4, -, -⟩, w4⟩, D4⟩
  try simp only [uncurry_apply_pair, WP.uncurry'_pair]
  have d4 := stp c3 d3 w4 F4.idle fun _ e => e.elim
  have hv4 := hv3.keepZ D4.2
  -- #134: the target's run in flight ends first (`complete_run` in `TS_RUNNING_VM`, else `cancel_run`)
  simp only [lift, bind_ok, L.read_eq]
  refine WP.spec_bind (Pₘ := fun r : S × A => (C0 s r.1) ∧ DMB st H Cs Vc OS s 0#u64 0#u64 s r.1) ?_ ?_
  · split
    · rename_i hne
      have hv : L.mem s4 (runVcpuA ptr) ≠ 0#u64 := by simpa [runVcpuA] using hne
      step with obj.Tcb.state.spec as ⟨i3, ei3⟩
      split
      · rename_i hvm
        have hvm' : L.mem s4 (stA ptr) = sched.TS_RUNNING_VM := by rw [← ei3]; exact hvm
        refine WP.spec_mono (WP.spec_and (vcpu.complete_run.ubV hA I.del.os hV0 F4.cur hv4 a3 _ _ _ _ _ hp hvm')
          (vcpu.complete_run.vw hA I.del.os hV0 F4.cur hv4 a3 _ _ _ _ _ hp hvm' (Cw := fun z => z = ptr) rfl)) ?_
        rintro ⟨s5, a5⟩ ⟨⟨F5, -⟩, w5⟩
        exact ⟨F5.cur, stp F4.cur d4 w5 F5.idle fun y e => by rw [e]; exact vm hvm'⟩
      · unfold vcpu.cancel_run
        rw [eq_of_spec_fd P0.Consts.layout.tcb.RUN_VCPU.spec]
        simp only [lift, bind_ok, L.read_eq, L.write_eq]
        split
        · have hvV : L.mem s4 (core.num.U64.wrapping_add ptr 3672#u64) ∈ Vc := (hv4.run ptr hp).resolve_left hv
          have hx := hW _ hvV vcpu.RUN_CALLER (by simp [vcpu.RUN_CALLER]) (by simp [vcpu.RUN_CALLER])
          obtain ⟨F5, -, -⟩ := UbF.omega (v := 0#u64) F4.cur hx.1 hx.2.1 hx.2.2
          have d5 := stp F4.cur d4 (vw_wr_vc (Cw := fun _ => False) (val := 0#u64) hvV (o := vcpu.RUN_CALLER)
            (by simp [vcpu.RUN_CALLER]) (by simp [vcpu.RUN_CALLER]) hx.1) F5.idle fun _ e => e.elim
          obtain ⟨F6, -, -, -⟩ := UbF.rv0w F5.cur hp
          have d6 := stp F5.cur d5 (vw_wr_lnk (Cw := fun _ => False) (v := 0#u64) (K := 3672#u64) q0 hp
            (Or.inr rfl)) F6.idle fun _ e => e.elim
          exact (WP.spec_ok _).2 ⟨F6.cur, d6⟩
        · rename_i hn; exact absurd hne hn
    · exact (WP.spec_ok _).2 ⟨F4.cur, d4⟩
  rintro ⟨s5, a4⟩ ⟨c5, d5⟩
  try simp only [uncurry_apply_pair, WP.uncurry'_pair]
  -- `vc + TCB := ptr`, `set_bound ptr vc`
  simp only [lift, bind_ok, L.write_eq]
  have hx0 := hW vc hvc vcpu.TCB (by simp [vcpu.TCB]) (by simp [vcpu.TCB])
  obtain ⟨F5, -, -⟩ := UbF.omega (v := ptr) c5 hx0.1 hx0.2.1 hx0.2.2
  have d5' := stp c5 d5 (vw_wr_vc (Cw := fun _ => False) (val := ptr) hvc (o := vcpu.TCB) (by simp [vcpu.TCB])
    (by simp [vcpu.TCB]) hx0.1) F5.idle fun _ e => e.elim
  obtain ⟨F6, -⟩ := UbF.bnd0 (v := vc) F5.cur hp
  have d6 := stp F5.cur d5' (vw_wr_lnk (Cw := fun _ => False) (v := vc) q0 hp (Or.inl rfl)) F6.idle
    fun _ e => e.elim
  -- the VM-root reload
  refine WP.spec_bind (sched.cur_thread.spec _) fun t _ => ?_
  refine WP.spec_bind (tcb_eq.blk ptr t) fun b _ => ?_
  split
  · refine WP.spec_bind (spec_eq' (P0.vspace.set_vm_root.p0 st ar _ a4 ptr L.total hA)) fun r hr => ?_
    obtain ⟨s8, a4⟩ := r
    have e8 : s8 = _ := set_vm_root_ok_s ar hr.1
    try simp only [WP.uncurry'_pair, uncurry_apply_pair]
    subst e8
    exact (WP.spec_ok _).2 (fin F6.cur d6)
  · exact (WP.spec_ok _).2 (fin F6.cur d6)

set_option maxHeartbeats 4000000 in
/-- **`ARMVCPUSetTCB` to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem vcpu.decode_set_tcb.armQ (hA : P0.ArchTotal ar) {s : S} {vc : U64} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Vcpu vc)) (a : A) :
    vcpu.decode_set_tcb st ar s a vc extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ :=
  WP.spec_mono (vcpu.decode_set_tcb.armS hA I D P B Y hks hcap a) fun r h => by
    obtain ⟨_, _, _⟩ := r
    exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **`setTcb_armQIAt` exporting the slot fact** (A64-S1A gen 41). -/
theorem syscall.decode_invocation.setTcb_armSAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {vc : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Vcpu vc))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.ARMVCPUSetTCB)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Vcpu vc) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  unfold vcpu.decode
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact WP.spec_mono (vcpu.decode_set_tcb.armS hA I D P B Y hks hcap a) fun r d => by
    obtain ⟨_, s', a'⟩ := r
    exact d

/-- **The `Vcpu` arm of `decode_invocation` at SetTCB to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem syscall.decode_invocation.setTcb_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {vc : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Vcpu vc))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.ARMVCPUSetTCB)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Vcpu vc) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.setTcb_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
