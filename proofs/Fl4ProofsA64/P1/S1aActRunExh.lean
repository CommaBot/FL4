import Fl4ProofsA64.P1.S1aActRunSA
import Fl4ProofsA64.P1.S1aActExh
import Fl4ProofsA64.P1.S1aActExitNS
import Fl4ProofsA64.P1.S1aSysPlaceCp2

/-!
P1 (aarch64, Wave 32 slot 1): **the VCPU guest-exit entry with an insufficient budget.** `handle_vcpu_run_exit` is `update_timestamp; complete_run;
check_budget; finish`: the budget is checked *after* `complete_run`, which ends with `set_thread_state ct TS_RUNNING`.

* **`sched.is_schedulable.true_of`**: a runnable thread with an active SC outside the release queue is schedulable.
* **`sched.set_thread_state.runEq`**: at the resume action, `set_thread_state` of the current (schedulable) thread to `TS_RUNNING` is the `STATE` write alone
  (`schedule_tcb` is the identity: `SCsOK.field` for the active SC, `wr_state_keys` for the words).
* **`vcpu.complete_run.curRun`**: `complete_run` of the current thread keeps `CurRun` and the `OS` words (`complete_run.schedRv`'s walk, `runEq` for its
  final step; `RunW.osk` of the footprint `RnV`), the current and idle words too.
* **`syscall.handle_vcpu_run_exit.exh.entD` / `.exit`**: `sched.check_budget.exh` (S1aActExh) at the state after `complete_run` (`CurRun`, `SysPlace` by
  `OSKeep`), then `finish.entDK`; per-run premise: `RunVcpuInv`, `SysPlace` after `update_timestamp`, `¬ BudgetSuff` after `complete_run`. **[V?]** (no witness).

Premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv`. No [S] / [W]; imports S1aActExh (Wave 32 slot 5). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- A runnable thread with an active SC outside the release queue is schedulable. -/
theorem sched.is_schedulable.true_of (s : S) (t : U64) (hrun : Runnable (L.mem s (stA t))) (hsc : L.mem s (scA t) ≠ 0#u64)
    (hrel : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) (hrm : L.rmax s (L.mem s (scA t)) ≠ 0#u64) :
    sched.is_schedulable st s t ⦃ b => b = true ⦄ := by
  unfold sched.is_schedulable
  step with sched.is_runnable.spec as ⟨b, hb⟩
  have hb' : b = true := by rw [hb]; exact decide_eq_true hrun
  subst hb'
  simp only [↓reduceIte]
  step with obj.Tcb.sc.spec as ⟨i, hi⟩
  step with obj.Sc.is_null.spec as ⟨b1, hb1⟩
  have hb1' : b1 = false := by rw [hb1, hi]; exact decide_eq_false hsc
  subst hb1'
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hact : sporadic.sc_active st s i ⦃ b => b = true ⦄ := by
    unfold sporadic.sc_active
    step with obj.Sc.refill_max.spec as ⟨m, hm⟩
    have hm0 : m ≠ 0#u64 := by rw [hm, hi]; exact hrm
    have hv : m.val ≠ 0 := fun e => hm0 (UScalar.eq_of_val_eq (by simpa using e))
    exact decide_eq_true (by simp only [GT.gt]; scalar_tac)
  step with hact as ⟨b2, hb2⟩
  subst hb2
  simp only [↓reduceIte]
  step with sched.in_release_queue.spec as ⟨b3, hb3⟩
  rw [hb3, hrel]; decide


/-- Writing the `STATE` word keeps the `SC` word. -/
theorem scA_wr_stA {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s : S} {t v : U64}
    (h : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R) (ht : t ∈ H.tcbs) :
    L.mem (L.wr s (stA t) v) (scA t) = L.mem s (scA t) := by
  have hT := h.tcbs
  have al : Aligned (stA t) := by rw [stA_eq]; exact field_aligned (hT t ht) (by simp) (by simp)
  rw [scA_eq]
  refine L.mem_wr_ne al (field_aligned (hT t ht) (K := 3464#u64) (by simp) (by simp)) fun e => ?_
  have := field_ne (K1 := 3328#u64) (K2 := 3464#u64) (hT t ht) (hT t ht) (by simp) (by simp) (fun _ => by simp)
  rw [← stA_eq] at this
  first
    | exact this (UScalar.eq_of_val_eq e)
    | exact this (UScalar.eq_of_val_eq e).symm

set_option maxHeartbeats 8000000 in
/-- **`set_thread_state` of the current thread to `TS_RUNNING` at the resume action is the `STATE` write alone**: the thread stays schedulable
(an active SC outside the release queue), so `schedule_tcb` is the identity. -/
theorem sched.set_thread_state.runEq {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s : S} {t : U64}
    (h : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R) (hS : SCsOK st H.tcbs H.omega H.frame H.scs H.scBits Ac s)
    (hX : XInv st H.tcbs Cs H.omega H.frame H.replies H.scs H.ntfns H.scBits s) (ht : t ∈ H.tcbs)
    (hcur : L.curW s = t) (ha : L.actionW s = 0#u64) (hsc : L.mem s (scA t) ≠ 0#u64) (hAc : L.mem s (scA t) ∈ Ac)
    (hcS : L.mem s (scA t) ∈ H.scs) (hrel : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) :
    sched.set_thread_state st s t sched.TS_RUNNING ⦃ s' => s' = L.wr s (stA t) sched.TS_RUNNING ⦄ := by
  unfold sched.set_thread_state
  refine WP.spec_bind (obj.Tcb.set_state.spec s t _) fun s1 e1 => ?_
  subst e1
  have hT := h.tcbs
  obtain ⟨ea, ec, ei, hinq, hst, hv⟩ := wr_state_keys h ht
  have al : Aligned (stA t) := by rw [stA_eq]; exact field_aligned (hT t ht) (by simp) (by simp)
  have hsc1 : L.mem (L.wr s (stA t) sched.TS_RUNNING) (scA t) = L.mem s (scA t) := by
    rw [scA_eq]
    refine L.mem_wr_ne al (field_aligned (hT t ht) (K := 3464#u64) (by simp) (by simp)) fun e => ?_
    have := field_ne (K1 := 3328#u64) (K2 := 3464#u64) (hT t ht) (hT t ht) (by simp) (by simp) (fun _ => by simp)
    rw [← stA_eq] at this
    first
      | exact this (UScalar.eq_of_val_eq e)
      | exact this (UScalar.eq_of_val_eq e).symm
  have hS1 : SCsOK st H.tcbs H.omega H.frame H.scs H.scBits Ac (L.wr s (stA t) sched.TS_RUNNING) := by
    rw [stA_eq]; exact SCsOK.field h hS hX ht (K := 3328#u64) (by simp) (by simp) (by simp)
  have hrm : L.rmax (L.wr s (stA t) sched.TS_RUNNING) (L.mem (L.wr s (stA t) sched.TS_RUNNING) (scA t)) ≠ 0#u64 := by
    rw [hsc1]; exact ((hS1.act _ hcS).1 hAc)
  have hsch := sched.is_schedulable.true_of (L.wr s (stA t) sched.TS_RUNNING) t (by rw [hv]; exact runnable_running)
    (by rw [hsc1]; exact hsc) (by rw [hinq t ht]; exact hrel) hrm
  unfold sched.schedule_tcb
  step with sched.cur_thread.spec as ⟨t1, e1⟩
  step with tcb_eq.blk as ⟨b, eb⟩
  have e1' : t1 = L.curW (L.wr s (stA t) sched.TS_RUNNING) := e1
  have hb : b = true := by rw [eb]; exact decide_eq_true (by rw [e1', ec, hcur])
  subst hb
  simp only [↓reduceIte]
  step with sched.action.spec as ⟨i, ei'⟩
  have hi : i = sched.ACTION_RESUME_CURRENT := by rw [ei', ea, ha, resume_val]
  simp only [hi, ↓reduceIte]
  step with hsch as ⟨b1, hb1⟩
  subst hb1
  simp only [↓reduceIte]
  exact (WP.spec_ok _).2 rfl


local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "C0" s0:max s:max => Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s
local notation "wa" => core.num.U64.wrapping_add

set_option maxHeartbeats 16000000 in
/-- **`complete_run` of the current thread keeps `CurRun` and the `OS` words** (`complete_run.schedRv`'s walk; the final `set_thread_state`
is the `STATE` write alone, `sched.set_thread_state.runEq`). -/
theorem vcpu.complete_run.curRun (hA : P0.ArchTotal ar) {s : S} (a : A) (stop m1 m2 m3 : U64) (D : CD Ub s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : ∀ y ∈ H.tcbs, L.actionW s ≠ y) (hnb : ¬ BlockedR (L.mem s (stA (L.curW s)))) (hRV : RunVcpuInv st H.tcbs s)
    (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s) :
    vcpu.complete_run st ar s a (L.curW s) stop m1 m2 m3 ⦃ s' _ => CurRun st s' ∧ OSKeep st OS s s' ∧ L.curW s' = L.curW s ∧ L.idleW s' = L.idleW s ⦄ := by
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
    exact (WP.spec_ok _).2 ⟨hC, OSKeep.rfl' s, rfl, rfl⟩
  · have hvc : L.mem s (runVcpuA (L.curW s)) ∈ Vc := (I.vty.run _ hct).resolve_left hv0
    have hbuf := hBuf s (WritesIn.refl _ _)
    refine WP.spec_mono (vcpu.complete_run.pre hA c0 hW' hUs a _ stop m1 m2 m3 hct (fun _ => hvc) (fun _ => hbuf)) fun r hr => ?_
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at hr ⊢
    obtain ⟨w, hcase⟩ := hr
    have osk : OSKeep st OS s s' := RunW.osk I h (w.mono fun b hb => rnn_runW hUF hct (Or.inl hb))
    rcases hcase with rfl | ⟨s10, c10, w10, e10⟩
    · exact ⟨hC, osk, rfl, rfl⟩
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
      have C10 : CurRun st s10 := hC.of_keep k10
      have ni10 : L.idleW s10 ≠ L.curW s10 := k10.ni ni
      have hcur : L.curW s10 = L.curW s := k10.1
      have f10 := C10 ni10
      obtain ⟨Ac10, hb10⟩ := c10.bxi
      obtain ⟨⟨Q10, R10, q10⟩, hB10, hX10, hSg10, hS10⟩ := id hb10
      have hy10 : L.curW s ∈ H.tcbs := hcur ▸ q10.curT
      have hsc : L.mem s10 (scA (L.curW s)) ≠ 0#u64 := by
        have := hB10.resume f10.1
        rwa [hcur] at this
      have hAc : L.mem s10 (scA (L.curW s)) ∈ Ac10 := by
        have := (cur_ac hB10 q10.curT f10.1 f10.2.2.2.2.2.2).1
        rw [hcur] at this
        exact this hsc
      obtain ⟨hcS, -, -⟩ := hX10.2.2.bound (L.curW s) hy10 hsc
      have hrel : (L.mem s10 (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 := by
        have := f10.2.2.2.2.2.1
        rwa [hcur] at this
      have E := spec_of_eq (sched.set_thread_state.runEq q10 hS10 hX10 hy10 hcur f10.1 hsc hAc hcS hrel) e10
      subst E
      obtain ⟨ea, ec, ei, hinq, hst, hv⟩ := wr_state_keys q10 hy10 (v := sched.TS_RUNNING)
      have e1 : L.curW (L.wr s10 (stA (L.curW s)) sched.TS_RUNNING) = L.curW s := ec.trans hcur
      have hcs : L.cscW (L.wr s10 (stA (L.curW s)) sched.TS_RUNNING) = L.cscW s10 := by
        rw [stA_eq]; exact cscW_wr_field q10.tcbs (q10.nodes _ q10.cur) hy10 (K := 3328#u64) (by simp) (by simp)
      have hsc1 := scA_wr_stA (v := sched.TS_RUNNING) q10 hy10
      refine ⟨?_, osk, e1, ei.trans k10.2.1⟩
      intro _
      rw [e1]
      refine ⟨by rw [ea]; exact f10.1, by rw [hv]; exact runnable_running, by rw [hv]; exact not_blocked_running,
        by rw [hv]; exact running_ne.1, by rw [hinq _ hy10, ← hcur]; exact f10.2.2.2.2.1,
        by rw [hinq _ hy10, ← hcur]; exact f10.2.2.2.2.2.1, fun hne => ?_⟩
      rw [hsc1, hcs]
      have := f10.2.2.2.2.2.2
      rw [hcur] at this
      rw [hsc1] at hne
      exact this hne


set_option maxHeartbeats 16000000 in
/-- **The VCPU guest-exit entry with an insufficient budget (after `complete_run`), with the exit chain** (module docstring). -/
theorem syscall.handle_vcpu_run_exit.exh.entD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (stop w1 w2 w3 : U64) (D : CD Ub s)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => RunVcpuInv st H.tcbs s1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
      vcpu.complete_run st ar s1 a1 (L.curW s1) stop w1 w2 w3 ⦃ s2 a2 => ¬ BudgetSuff st ar s2 a2 ⦄ ⦄) :
    syscall.handle_vcpu_run_exit st ar s a stop w1 w2 w3 ⦃ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  unfold syscall.handle_vcpu_run_exit
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.update_timestamp.chainDK hA a D) hpre)
    (sched.update_timestamp.curKeep hA a D)) ?_
  rintro ⟨s1, a1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨⟨⟨Ub1, hs1, D1, k1⟩, hRV1, Pz1, hx⟩, ck⟩ := h1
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
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and
    (eek_completeRun_chainDK hA a1 stop w1 w2 w3 D1 f.2.2.2.2.2.2 hna hnb hRV1)
    (vcpu.complete_run.curRun hA a1 stop w1 w2 w3 D1 f.2.2.2.2.2.2 hna hnb hRV1 C1 ni1))
    (vcpu.complete_run.schedRv hA a1 stop w1 w2 w3 D1 f.2.2.2.2.2.2 hna hnb hRV1 hsA1)) hx) ?_
  rintro ⟨s2, a2⟩ h2
  simp only [WP.uncurry'_pair] at h2
  obtain ⟨⟨⟨⟨Ac2, Ub2, hs2, D2, k2⟩, C2, osk, ec2, ei2⟩, hsA2, hRV2⟩, hx2⟩ := h2
  have ni2 : L.idleW s2 ≠ L.curW s2 := by rw [ec2, ei2]; exact ni1
  have g := C2 ni2
  have hB := D2.ch.blk
  have Pz2 := Pz1.keepO osk k2
  refine WP.spec_bind (sched.check_budget.exh hA a2 D2.I D2.ch.sys D2.ch.sym hB D2.ch.hks Pz2 g.2.2.2.2.2.2
    (na_of_act D2.ch.sys hB g.1) (cur_ac hB.2.1 (BlkOK.curMem hB) g.1 g.2.2.2.2.2.2).2
    (CanBlock.ofCur D2.ch.sys hB C2 ni2) hRV2 hsA2 D2.ch.hc0 hx2) ?_
  rintro ⟨b, s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3
  obtain ⟨-, P3, hsA3, hRV3, -⟩ := h3
  obtain ⟨Ub3, hs3, D3⟩ := S1aChainD.ofRpPI D2 P3
  exact WP.spec_mono (finish.entDK hA a3 D3 hRV3 hsA3 hU ((RpPI.ksb P3).trans (k2.trans k1))) fun r hr => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at hr ⊢
    obtain ⟨h1, Ac', Ub', hsub, c⟩ := hr
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, Ac', Ub', fun x hx => hs1 (hs2 (hs3 (hsub hx))), c⟩

/-- **The VCPU guest-exit entry with an insufficient budget, from an entry state, ends in an exit state** (module docstring). -/
theorem syscall.handle_vcpu_run_exit.exh.exit (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (stop w1 w2 w3 : U64)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => RunVcpuInv st H.tcbs s1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
      vcpu.complete_run st ar s1 a1 (L.curW s1) stop w1 w2 w3 ⦃ s2 a2 => ¬ BudgetSuff st ar s2 a2 ⦄ ⦄) :
    syscall.handle_vcpu_run_exit st ar s a stop w1 w2 w3 ⦃ s' _ =>
      S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, -, hU, hC, ni, -⟩ := E
  refine WP.spec_mono (syscall.handle_vcpu_run_exit.exh.entD hA a stop w1 w2 w3 D hU hC ni hpre) fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact S1aExitState.ofEntD h

end Fl4ProofsA64.P1.W7.R.ST
