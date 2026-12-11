import Fl4ProofsA64.P1.S1aActSys
import Fl4ProofsA64.P1.S1aActVck
import Fl4ProofsA64.P1.S1aActSched
import Fl4ProofsA64.P1.S1aActComp
import Fl4ProofsA64.P1.S1aActSig2
import Fl4ProofsA64.P1.S1aEntryStagesA
import Fl4ProofsA64.P1.S1aEntryPlaceM
import Fl4ProofsA64.P1.S1aCurRunEnt

/-!
P1 (aarch64, A64-P1 Wave-27 slot 1): **`SchedAct` through the whole `Yield` entry** (last block of the vertical slice).

* **`syscall.finish.schedAct`**: `syscall::finish` keeps `SchedAct` from a chain state and leaves `CurRun` (`S1aCurRun`): `sched.schedule.schedAct` (with `sched.awaken.schedAct'`),
  `sched.activate_thread.schedAct`, `vcpu.check.schedAct`; the walk and the VCPU premises are `finish.chainK`'s and `check.swCK`'s.
* **`sched.activate_thread.runK`**: `activate_thread` keeps the action (idle not current), current thread, current SC and its `SC` field.
* **`syscall.syscall.yield.entA`**: `yield.entN`'s premises and `SchedAct s` give `S1aStepEnt`, `SchedAct` and `CurRun` at the exit
  (`gen.schedAct` with `handle_yield.schedAct` and `finish.schedAct`; the entry prefix keeps `SchedAct` through `CurKeep`).

**Re-walked** (frozen proof bodies repeated here): `finish.chainK` (`S1aEntryStagesA`: `timer.fire` premise, `EntryInv` after `schedule`,
the action-names-no-thread fact), `check.swCK` (same file: the VCPU premises), `yield.entK` (`S1aKsbGen`: the dispatch block),
`activate_thread.schedAct` (`S1aActFinish`).

* **`syscall.syscall.yield.entB`**: `entA` with its per-run facts at the decode state replaced by `CurRun`, `idle ≠ cur` and [J] `rv`
  at the start (`prefix.addRv`, `prefix.addKeep`, `CanBlock.ofCur`); the per-run premise left is the clock and flag facts.

**Premises**: [P] `P0.ArchTotal`; `yield.entN`'s per-run premise (with its [J] `RunVcpuInv`) and `hU`; `SchedAct s` (state fact);
`finish.schedAct` takes [J] `RunVcpuInv`. No `[S]`.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

/-- A `CurKeep` step keeps `SchedAct`. -/
theorem SchedAct.ofCurKeep {s s' : S} (h : SchedAct st s) (k : CurKeep st s s') : SchedAct st s' := by
  obtain ⟨k1, k2, k3, -, k5, k6, -⟩ := k
  intro h0 hn
  rw [k3] at h0
  rw [k1, k2] at hn
  rw [k1, k5, k6]
  exact h h0 hn

/-- **`activate_thread` is a `RunK` step** from a `SchedAct` state: `complete_yield_to` (`YW`) and the `NEXT_IP` write miss the words,
`sts cur RUNNING` by `set_thread_state.runK`. Re-walks `activate_thread.schedAct` (`S1aActFinish`) with the extra facts. -/
theorem sched.activate_thread.runK (hA : P0.ArchTotal ar) {s : S} (a : A) (h : BK s) (hs : SchedAct st s) :
    sched.activate_thread st ar s a ⦃ s' _ => RunK st s s' ⦄ := by
  obtain ⟨⟨Q, R, h0⟩, -⟩ := id h
  have hT := h0.tcbs
  have hcT : L.curW s ∈ H.tcbs := h0.curT
  have hN := h0.nodes _ h0.cur
  unfold sched.activate_thread
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have e : ct = L.curW s := ct_post
  subst e
  step with obj.Tcb.yield_to.spec as ⟨i, ei⟩
  refine WP.spec_bind (Pₘ := fun r : S × A => (BK r.1) ∧ SchedAct st r.1 ∧ CurKeep st s r.1) ?_ ?_
  · split
    · refine WP.spec_mono (WP.spec_and (schedcontext.complete_yield_to.blk hA s a _ h (fun _ => hcT))
        (schedcontext.complete_yield_to.yw hA s a _ h (fun _ => hcT))) ?_
      rintro ⟨s1, a1⟩ ⟨⟨h1, -, -⟩, w1⟩
      refine ⟨h1, (SchedAct.yw h0 hs w1).1, CurKeep.ofW h0 w1 (fun o ho hp => ?_) (fun K hK hp => ?_)⟩
      · rcases hp with hm | ⟨y, hy, K, ⟨hK | hK, hK8, e⟩⟩
        · exact out_ne_node (h0.omega _ hm) h0.cur hN (o := o) (by omega) rfl
        · exact node_ne_field hN (o := o) (by omega) hy (hT y hy) (by omega) e
        · exact node_ne_field hN (o := o) (by omega) hy (hT y hy) (by omega) e
      · rcases hp with hm | ⟨y, hy, K', ⟨hK2 | hK2, hK28, e⟩⟩
        · exact out_ne_field (K := K) (h0.omega _ hm) hcT (hT _ hcT) (by omega) rfl
        · exact field_ne (hT _ hcT) (hT y hy) (by omega) (by omega) (fun _ => by omega) e
        · exact field_ne (hT _ hcT) (hT y hy) (by omega) (by omega) (fun _ => by omega) e
    · exact (WP.spec_ok _).2 ⟨h, hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rintro ⟨s1, a1⟩ ⟨h1, hs1, k1⟩
  try simp only [WP.uncurry'_pair]
  have r1 : RunK st s s1 := ⟨k1.1, k1.2.1, k1.2.2.2.1, k1.2.2.2.2.2.2, fun _ => k1.2.2.1⟩
  have q1 := h1.1.choose_spec.choose_spec
  step with obj.Tcb.state.spec as ⟨v, ev⟩
  split
  swap
  · exact (WP.spec_ok _).2 r1
  step with obj.Tcb.reg.spec as ⟨pc, _⟩
  refine WP.spec_bind (obj.Tcb.set_reg.wrK s1 _ layout.reg.NEXT_IP pc (hT _ hcT) (by simp [layout.reg.NEXT_IP])) ?_
  rintro s2 ⟨K, hK, e2⟩
  subst e2
  have hK' : K.val < 3328 := by have : layout.reg.NEXT_IP.val < 384 := by simp [layout.reg.NEXT_IP]
                                omega
  have hc1 : L.curW s1 = L.curW s := k1.1
  have hc1T : L.curW s1 ∈ H.tcbs := by rw [hc1]; exact hcT
  obtain ⟨h2, -, -⟩ := regW_all (K := K) (v := pc) h1 hcT (by omega) hK' (by omega)
  have hs2 := hs1.wrTcb (K := K) (v := pc) hT hc1T hcT (q1.nodes _ q1.cur) (by omega) (by omega) (by omega) (by omega)
  have k2 : CurKeep st s1 (L.wr s1 (core.num.U64.wrapping_add (L.curW s) K) pc) :=
    CurKeep.ofW q1 (writesIn_wr (field_aligned (hT _ hcT) (by omega) (by omega)))
      (fun o ho e => node_ne_field (q1.nodes _ q1.cur) (o := o) (by omega) hcT (hT _ hcT) (K := K) (by omega) e)
      (fun K' hK2 e => field_ne (hT _ hc1T) (hT _ hcT) (by omega) (by omega) (fun _ => by omega) e)
  have r2 : RunK st s1 (L.wr s1 (core.num.U64.wrapping_add (L.curW s) K) pc) :=
    ⟨k2.1, k2.2.1, k2.2.2.2.1, k2.2.2.2.2.2.2, fun _ => k2.2.2.1⟩
  have r12 := r1.trans r2
  have h3 := sched.set_thread_state.runK h2 hs2
  rw [r12.1] at h3
  refine WP.spec_bind h3 fun s3 r3 => ?_
  exact (WP.spec_ok _).2 (r12.trans r3)

set_option maxHeartbeats 16000000 in
/-- **`syscall::finish` keeps `SchedAct` and gives `CurRun`** (module docstring); per-state fact [J] `RunVcpuInv`. -/
theorem syscall.finish.schedAct (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s) (hRV : RunVcpuInv st H.tcbs s)
    (hs : SchedAct st s) :
    syscall.finish st ar s a ⦃ s' _ => SchedAct st s' ∧ CurRun st s' ⦄ := by
  have h := D.ch.blk
  obtain ⟨⟨Q, Rq, q⟩, hB, hX, hS, hSg⟩ := id h
  have hfire : timer.fire st ar s a ⦃ s1 _ => Good st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 ⦄ :=
    WP.spec_mono (timer.fire.sw hA a D.I D.ch.hc0 D.ch.hks (SW.start D.ch.sys D.ch.sym D.ch.blk) hRV) fun r hr => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at hr ⊢
      obtain ⟨⟨Q', R', q'⟩, hB', hX', hS', -⟩ := hr.1.1.blk
      exact ⟨⟨Q', R', q'⟩, hB', hS', hX'⟩
  unfold syscall.finish
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.schedule.sw hA a D.I D.ch.sys D.ch.sym D.ch.blk D.ch.hc0 D.ch.hks hRV)
    (sched.schedule.inv hA s a Q Rq q hB hS hX hfire))
    (sched.schedule.schedAct hA s a Q Rq q hB hS hX hfire hs fun h0 =>
      sched.awaken.schedAct' hA a h D.ch.sys.ly.h0 D.ch.sym D.ch.sys.vr hRV h0)) ?_
  rintro ⟨s1, a1⟩ hh
  simp only [WP.uncurry'_pair] at hh
  obtain ⟨⟨W1, -, -, -, -, hA1, ea1, hcs1⟩, hsa1⟩ := hh
  obtain ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, -⟩ := id W1.1.blk
  have E1 : EntryInv st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 :=
    ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hX1.2.2.tm, hA1,
      fun e => notT_small (v := 0#u64) q1.tcbs (by simp) (by rw [← ea1, e]; exact q1.curT), fun _ => hcs1⟩
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (sched.activate_thread.sw hA a1 D.I D.ch.hc0 D.ch.hks W1)
    (sched.activate_thread.entry hA s1 a1 E1)) (sched.activate_thread.schedAct hA s1 a1 W1.1.blk hsa1))
    (sched.activate_thread.runK hA a1 W1.1.blk hsa1)) ?_
  rintro ⟨s2, a2⟩ hh2
  simp only [WP.uncurry'_pair] at hh2 ⊢
  obtain ⟨⟨⟨⟨W2, ea2⟩, E2⟩, hsa2⟩, k2⟩ := hh2
  have R := W2.1
  have q2 := R.blk.1.choose_spec.choose_spec
  step with sched.cur_thread.spec as ⟨t, et⟩
  have e : t = L.curW s2 := et
  subst e
  have hna : ∀ y ∈ H.tcbs, L.actionW s2 ≠ y := fun y hy e => by
    rcases ea2 with e2 | e2
    · rw [e2, ea1] at e; exact notT_small (v := 0#u64) q2.tcbs (by simp) (by rw [e]; exact hy)
    · rw [e2] at e; exact notT_small (v := 1#u64) q2.tcbs (by simp) (by rw [e]; exact hy)
  -- the VCPU premises at the post-`activate_thread` state (`check.swCK`'s)
  have hct : L.curW s2 ∈ H.tcbs := q2.curT
  have hvx := D.I.vty.keep W2.2.2
  have fux : FrUb st Uq OS s2 := R.xv.2 _ D.I.fu
  let U0 : Set U64 := {b | b ∈ Uq ∧ FrBw H OS b ∧ FrCw st OS s2 b}
  have hUF : ∀ b ∈ U0, FrBw H OS b ∧ FrCw st OS s2 b := fun b hb => hb.2
  have hBuf : ∀ x', WritesIn st s2 x' (RnN st H Cs Vc U0 (L.curW s2) (L.ksb s2)) → RunBuf st U0 x' (L.curW s2) :=
    fun x' w => runBuf_of' D.I.del.heap fux R.sys (D.I.del.vc.bcov _ hct)
      ((RunB.osk D.I.del.os D.I.del.sca D.I.del.vc R.blk ((w.mono fun b hb => rnn_runW hUF hct hb).mono
        fun _ hb => Or.inl hb)).capA (D.I.del.vc.bcov _ hct))
  refine WP.spec_mono (vcpu.check.schedAct (Vc := Vc) (U := U0) hA a2 R.blk E2.2.2.2.2.2.2.2 hna
    (fun v hv => (hvx.obj v hv).1) (fun b hb => hvx.usr b hb.1) (hvx.run _ hct) hBuf hsa2) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hr.1, fun hi => ?_⟩
  have K := k2.trans hr.2
  rw [K.1, K.2.1] at hi
  have act : L.actionW s' = 0#u64 := (K.2.2.2.2 hi).trans ea1
  have f := hr.1 act (by rw [K.1, K.2.1]; exact hi)
  refine ⟨act, f.1, fun b => nbr_runnable f.1 (Or.inl b), fun e => nbr_runnable f.1 (Or.inr e), f.2.1, f.2.2, fun _ => ?_⟩
  rw [K.2.2.1, K.1, K.2.2.2.1]
  exact hcs1

set_option maxHeartbeats 16000000 in
/-- **The `Yield` entry keeps `SchedAct` and gives `CurRun` at the exit**, beside `S1aStepEnt` (module docstring). -/
theorem syscall.syscall.yield.entA (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            (L.mem s2 (scA (L.curW s2)) ≠ 0#u64 → L.cscW s2 = L.mem s2 (scA (L.curW s2))) ∧
            L.actionW s2 ≠ L.curW s2 ∧ L.cscW s2 ∈ Ac ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
            RunVcpuInv st H.tcbs s2 ⦄ ⦄ ⦄ ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hs : SchedAct st s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysYield false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ := by
  have hP := syscall.prefix.addKeep hA a D Pz hU
    (Q' := fun s2 _ => (SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧
      (L.mem s2 (scA (L.curW s2)) ≠ 0#u64 → L.cscW s2 = L.mem s2 (scA (L.curW s2))) ∧
      L.actionW s2 ≠ L.curW s2 ∧ L.cscW s2 ∈ Ac ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
      RunVcpuInv st H.tcbs s2) ∧ SchedAct st s2)
    (fun _ _ _ Pz2 _ k hq => ⟨⟨Pz2, hq⟩, SchedAct.ofCurKeep hs k⟩) hpre
  refine WP.spec_mono (WP.spec_and (syscall.syscall.yield.entN hA a D Pz hpre hU)
    (syscall.syscall.gen.schedAct hA a
      (by simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX])
      D Pz hP (fun {Ub2 s2 a2} hQ hsa D2 => ?_) (fun D3 hRV3 hsa3 => syscall.finish.schedAct hA _ D3 hRV3 hsa3))) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    exact h
  obtain ⟨Pz2, hcsc, hna, hcA, hcb, hRV⟩ := hQ
  unfold syscall.dispatch_syscall
  step with sched.cur_thread.spec as ⟨t2, e2⟩
  step with obj.Tcb.reg.spec as ⟨cptr⟩
  step with obj.Tcb.reg.spec as ⟨reply⟩
  simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
    fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysReplyRecv,
    fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait, fl4_abi.syscall.SysYield]
  refine WP.spec_mono (WP.spec_and (WP.spec_and (syscall.handle_yield.sw hA a2 D2.I D2.ch.sys D2.ch.sym D2.ch.blk Pz2
    D2.ch.hks hcsc hna hcA hcb hRV) (syscall.handle_yield.rvSt hA a2 D2.ch.blk D2.ch.sys D2.ch.sym hcsc hna hcA))
    (syscall.handle_yield.schedAct hA a2 D2.ch.blk D2.ch.sys D2.ch.sym hcsc hna hcA hsa)) fun r h => ?_
  obtain ⟨s3, a3⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨⟨W, f⟩, hsa3⟩ := h
  -- the `simp` above reassociated the goal's conjunction
  exact ⟨D2.ofRpWVK (SW.toV W) (IrqN.ofK D2.I rfl W.1.ksb D2.I.irq W.2.1), hRV.rvSt f, hsa3⟩

set_option maxHeartbeats 4000000 in
/-- **The `Yield` entry from state facts at the start**: `CurRun s` (which gives `SchedAct s`), the idle thread not current and [J]
`RunVcpuInv s` replace `entA`'s per-run facts at the decode state; only the clock and flag facts of the prefix are left. -/
theorem syscall.syscall.yield.entB (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysYield false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ := by
  have hs : SchedAct st s := fun _ hn =>
    have f := hC hn
    ⟨f.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1⟩
  have h0 : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ True ⦄ ⦄ ⦄ ⦄ :=
    WP.spec_mono hpre fun _ hn => WP.spec_mono hn fun _ h1 => WP.spec_mono h1 fun _ hf =>
      ⟨hf.1, WP.spec_mono hf.2 fun r hr => by
        obtain ⟨s2, a2⟩ := r
        simp only [WP.uncurry'_pair] at hr ⊢
        exact ⟨hr, trivial⟩⟩
  have hR := syscall.prefix.addRv hA a D Pz hU hRV (Q' := fun s2 _ => RunVcpuInv st H.tcbs s2)
    (fun _ _ _ _ _ rv _ => rv) h0
  have hP := syscall.prefix.addKeep hA a D Pz hU
    (Q' := fun s2 _ => (L.mem s2 (scA (L.curW s2)) ≠ 0#u64 → L.cscW s2 = L.mem s2 (scA (L.curW s2))) ∧
      L.actionW s2 ≠ L.curW s2 ∧ L.cscW s2 ∈ Ac ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
      RunVcpuInv st H.tcbs s2)
    (fun s2 a2 d _ _ k rv => by
      obtain ⟨Ub', -, D2⟩ := d
      have C2 := hC.of_keep k
      have ni2 : L.idleW s2 ≠ L.curW s2 := by rw [k.1, k.2.1]; exact ni
      have f := C2 ni2
      have hB := D2.ch.blk
      exact ⟨f.2.2.2.2.2.2, na_of_act D2.ch.sys hB f.1, (cur_ac hB.2.1 (BlkOK.curMem hB) f.1 f.2.2.2.2.2.2).2,
        CanBlock.ofCur D2.ch.sys hB C2 ni2, rv⟩) hR
  exact syscall.syscall.yield.entA hA a D Pz hP hU hs

end Fl4ProofsA64.P1.W7.R.ST
