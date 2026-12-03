/-
P1 (aarch64, A64-P1 completion, stage 2 (c), c2 part 3): **`vcpu::check` of the current thread keeps the S1a step
post** (frozen D4: one theorem per kernel function, from per-state premises).

* **`vcpu.check.rq0`**: MdbRunQ's `vcpu.check.rq` for a thread with no run VCPU (`RUN_VCPU` 0: `FAULT_IP := NEXT_IP`,
  state `RUNNING`), its branch copied; no `vc ∈ Vc` needed.
* **`vcpu.check.s1a`**: off `TS_RUNNING_VM` nothing is written; on it the run's carry `RQ` (`rq0` / `rq`, the run
  VCPU in `Vc` by `DelIn.vty.run`, the run frame in `Uq ∩ FrBw ∩ FrCw` by MdbRunQ's `runBuf_of`) is closed as in
  MdbRunQ's `decode_run.runS` (`DMU.ofTc`, `SysL.dfMDU`, `ArmQIAt.ofRunW0`, `RunW.osk`), then S1aCAll's
  `S1aStepR2K.ofKeep'`.
* **`sched.activate_thread.sw`** / **`.s1a`**: `complete_yield_to` (a `DMD sc` step, the SC named: live as a thread's
  `YIELD_TO`), the restarting thread's `NEXT_IP` register (`DMD.ofFld`) and `TS_RUNNING` (`set_thread_state.dmdT`).
* **`vcpu.check.swS`**: `vcpu.check.s1a` at the end of a walk `SW s0 s` (`VcTy` at `s` by the walk's `VKeep`, `FrUb`
  by its `XV`; `runBuf_of'`, MdbRunQ's `runBuf_of` from its parts).
* **`syscall.finish.s1a`**: `schedule.sw` (with QueueSchedule's `schedule.inv` for the action `0` and the current SC),
  `activate_thread.sw` (with QueueKeeps's `activate_thread.entry`), `vcpu.check.swS`. Per-state fact: [J]
  `RunVcpuInv`.

Named premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (contract §5; `syscall.finish.s1a`). Per-state facts (the `Cur0` parts at the state): the current SC is the current
thread's, the action names no thread, the current thread is not blocked. The [P] `RunBuf` of VcpuCheckInv is not
needed: `runBuf_of` derives it from `DelIn.fu` (`FrUb`).
-/
import Fl4ProofsA64.P1.S1aCSched
import Fl4ProofsA64.P1.MdbRunQ

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "C0" s0:max s:max => Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s

set_option maxHeartbeats 4000000 in
/-- **`vcpu::check` of a thread with no run VCPU, with the run's carry** (module docstring). -/
theorem vcpu.check.rq0 (hA : P0.ArchTotal ar) {U : Set U64} {s x : S} {ct : U64} (h : C0 s x)
    (d : RQ st H Cs Vc U ct s x) (hy : ct ∈ H.tcbs) (hv0' : L.mem x (runVcpuA ct) = 0#u64)
    (hW : ∀ v ∈ Vc, VcWords H.omega H.frame v) (hUs : ∀ b ∈ U, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b)
    (a : A) :
    vcpu.check st ar x a ct ⦃ s' _ => (C0 s s') ∧ RQ st H Cs Vc U ct s s' ⦄ := by
  have hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => by
    obtain ⟨v, hv, o, ho, h8, rfl⟩ := hb
    exact ⟨(hW v hv o ho h8).2.1, (hW v hv o ho h8).2.2⟩
  have hUx : ∀ {x1 : S}, RQ st H Cs Vc U ct s x1 → ∀ b ∈ U, UsrW st H.tcbs Cs H H.frame H.scs H.scBits x1 b :=
    fun d1 b hb => (hUs b hb).ksb d1.w.1
  obtain ⟨Ac1, hb1⟩ := h.bxi
  obtain ⟨⟨Q, R, hq⟩, hB, hX, hS, hSg⟩ := hb1.blk
  have hT := hq.tcbs
  have hta := hT ct hy
  have hN := hq.nodes _ hq.cur
  have hct : L.curW x ∈ H.tcbs := hq.curT
  unfold vcpu.check
  step with obj.Tcb.state.spec as ⟨i, ei⟩
  split
  · exact (WP.spec_ok _).2 (And.intro h d)
  rename_i hvm0
  have hvm : L.mem x (stA ct) = sched.TS_RUNNING_VM := by
    rw [← ei]; by_contra hne; exact hvm0 (bne_iff_ne.mpr hne)
  rw [eq_of_spec_fd P0.Consts.layout.tcb.RUN_VCPU.spec]
  simp only [lift, bind_ok, L.read_eq]
  have hv0 : L.mem x (core.num.U64.wrapping_add ct 3672#u64) = 0#u64 := hv0'
  rw [if_pos hv0]
  refine WP.spec_bind (P0.obj.Tcb.reg.p0 st _ x _ L.total) fun ip _ => ?_
  refine WP.spec_bind (obj.Tcb.set_reg.regW x hta (by simp [layout.reg.FAULT_IP]) (WritesIn.refl _ _))
    fun s1 w1 => ?_
  obtain ⟨F1, -, S1⟩ := UbF.regs h hy w1
  have d1 := d.trans (RQ.ofV hb1.blk hy (hUx d) hWv (rnv_regs hy w1) F1.idle)
  obtain ⟨_, _, _, q1⟩ := Cur0.q F1.cur
  refine WP.spec_bind (WP.spec_and (sched.set_thread_state.running_ub F1.cur hy (by rw [S1 ct hy]; exact hvm)
    (F1.rv0 ct hy hv0)) (sts_fine s1 ct sched.TS_RUNNING (q1.nodes _ q1.cur) hta)) fun s2 hw2 => ?_
  obtain ⟨hh, w2⟩ := hw2
  obtain ⟨Ac2, hb2⟩ := F1.cur.bxi
  have w2' : WritesIn st s1 s2 (RnV st H.tcbs Cs Vc U ct (L.ksb s1)) := rnv_sts q1.cur rfl w2
  exact (WP.spec_ok _).2 (And.intro hh.1.cur (d1.trans (RQ.ofV hb2.blk hy (hUx d1) hWv w2' hh.1.idle)))

set_option maxHeartbeats 8000000 in
/-- **`vcpu::check` of the current thread keeps the S1a step post** (module docstring). -/
theorem vcpu.check.s1a (hA : P0.ArchTotal ar) {K : capability.Cap → Prop} {Ty : S → Prop}
    {Uq Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {s : S} (a : A)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s))
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : ∀ y ∈ H.tcbs, L.actionW s ≠ y) (hnb : ¬ BlockedR (L.mem s (stA (L.curW s))))
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    vcpu.check st ar s a (L.curW s) ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ := by
  have h0 := B.ly.h0
  have q := h.1.choose_spec.choose_spec
  have hct : L.curW s ∈ H.tcbs := q.curT
  have c0 : C0 s s := ⟨hcsc, Ac, BlkOK.bxi h, rfl, rfl, Or.inl rfl, hna, hnb, WritesIn.refl _ _⟩
  have hW' : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  let U0 : Set U64 := {b | b ∈ Uq ∧ FrBw H OS b ∧ FrCw st OS s b}
  have hUs : ∀ b ∈ U0, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b := fun b hb => I.vty.usr b hb.1
  have hUF : ∀ b ∈ U0, FrBw H OS b ∧ FrCw st OS s b := fun b hb => hb.2
  have hBuf : ∀ x', WritesIn st s x' (RnN st H Cs Vc U0 (L.curW s) (L.ksb s)) → RunBuf st U0 x' (L.curW s) :=
    fun x' w => runBuf_of I B (I.del.vc.bcov _ hct)
      ((RunW.osk I h (w.mono fun b hb => rnn_runW hUF hct hb)).capA (I.del.vc.bcov _ hct))
  have fin : ∀ {x : S}, (C0 s x) → RQ st H Cs Vc U0 (L.curW s) s x →
      L.mem s (stA (L.curW s)) = sched.TS_RUNNING_VM → S1aStepR2K st Cs Ub Kt KLv ia ie n x := fun {x} c d hvm => by
    have f : WritesIn st s x (RunW st H Cs Vc OS s s) := d.w.mono fun b hb => rnn_runW hUF hct hb
    have dm : DMU st H Cs Vc OS s (L.curW s) 0#u64 s x :=
      DMU.ofTc h h0 Y B.vr f d.lv d.ep (by rw [hvm]; simp [sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_REPLY])
    have d0 : DMU st H Cs Vc OS s 0#u64 0#u64 s x := ⟨dm.w, fun z hp _ hl => by
      by_cases hz : z = L.curW s
      · subst hz; exact Or.inl ⟨hct, Or.inl (by rw [hvm]; simp [sched.TS_RUNNING_VM, sched.TS_INACTIVE])⟩
      · exact dm.lv z hz hp hl, dm.idle, dm.isc, dm.vr, dm.sym⟩
    have hp0 : ∀ k, H 0#u64 = some k → ∃ y ∈ OS, NamesA (capA st s y) 0#u64 k := fun k hk => by
      rw [h0] at hk; cases hk
    have hS' := SysL.dfMDU I.del.heap I.del.os I.del.vc (fun b hb => (I.vty.w hb).2.1) h I.del.sca hp0 hp0 B d0
    obtain ⟨Ac', hb'⟩ := c.bxi
    have A' := ArmQIAt.ofRunW0 I B hks hc0 h f hS' hb'.blk
    exact S1aStepR2K.ofKeep' ⟨A'.1, A'.2.1.toDel, A'.2.2, RunW.osk I h f⟩ I.del.vr I.fu I.vcc C Kc Df R sep KC
  by_cases hvm : L.mem s (stA (L.curW s)) = sched.TS_RUNNING_VM
  · by_cases hv0 : L.mem s (runVcpuA (L.curW s)) = 0#u64
    · exact WP.spec_mono (vcpu.check.rq0 hA c0 (RQ.refl s) hct hv0 hW' hUs a) fun r hr => by
        obtain ⟨s', a'⟩ := r
        try simp only [WP.uncurry'_pair] at hr ⊢
        exact fin hr.1 hr.2 hvm
    · have hvc : L.mem s (runVcpuA (L.curW s)) ∈ Vc := (I.vty.run _ hct).resolve_left hv0
      exact WP.spec_mono (vcpu.check.rq hA c0 (RQ.refl s) hct rfl hvc hW' hUs hBuf a) fun r hr => by
        obtain ⟨s', a'⟩ := r
        try simp only [WP.uncurry'_pair] at hr ⊢
        exact fin hr.1 hr.2 hvm
  · unfold vcpu.check
    step with obj.Tcb.state.spec as ⟨i, ei⟩
    rw [if_pos (by rw [ei]; exact bne_iff_ne.mpr hvm)]
    simp only [WP.spec_ok, WP.uncurry'_pair]
    exact S1aStepR2K.ofKeep' (S1aKeep.ofDMD (Vc' := Vc) (Ub := Uq) (Pt := Pt) (p := 0#u64) B Y h I.del.heap
      I.del.os I.del.sca hc0 I.del.vr hks (fun k hk => by rw [h0] at hk; cases hk) (DMD.refl 0#u64 h h0 Y B.vr) h)
      I.del.vr I.fu I.vcc C Kc Df R sep KC

set_option maxHeartbeats 8000000 in
/-- **`activate_thread` keeps the walk bundle**: `complete_yield_to` (S1aCYieldTo's `complete_yield_to.dmS`, a `DMD sc`
step, the SC named: live as a thread's `YIELD_TO`), then for a restarting current thread its `NEXT_IP` register
(`DMD.ofFld`) and `TS_RUNNING` (`set_thread_state.dmdT`, the thread named: live). -/
theorem sched.activate_thread.sw (hA : P0.ArchTotal ar) {K : capability.Cap → Prop} {Ty : S → Prop}
    {Uq : Set U64} {s0 s : S} (a : A) (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs)
    (hks : HeapKsOff H (L.ksb s0)) (W : SW st H Cs OS Vc ia ie Ac s0 s) :
    sched.activate_thread st ar s a ⦃ s' _ => SW st H Cs OS Vc ia ie Ac s0 s' ∧
      (L.actionW s' = L.actionW s ∨ L.actionW s' = 1#u64) ⦄ := by
  have h := W.1.blk
  have h0 := W.1.sys.ly.h0
  have q := h.1.choose_spec.choose_spec
  have hT := q.tcbs
  have hct : L.curW s ∈ H.tcbs := q.curT
  unfold sched.activate_thread
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  step with obj.Tcb.yield_to.spec as ⟨i, ei⟩
  refine WP.spec_bind (Pₘ := fun r : S × A => SW st H Cs OS Vc ia ie Ac s0 r.1 ∧ L.actionW r.1 = L.actionW s) ?_ ?_
  · split
    · rename_i hi
      have hy0 : L.mem s (yieldA (L.curW s)) ≠ 0#u64 := by rw [← ei]; simpa using hi
      have hsc : L.mem s (yieldA (L.curW s)) ∈ H.scs := h.2.2.1.2.2.yt.2.1 _ hct hy0
      refine WP.spec_mono (schedcontext.complete_yield_to.dmS hA a _ _ h h0 W.1.sym W.1.sys.vr hct rfl hsc) ?_
      rintro ⟨s1, a1⟩ hh
      simp only [WP.uncurry'_pair] at hh ⊢
      exact ⟨W.dmd I hc0 hks (fun k hk hia => W.1.sys.ln _ k hk
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hct, rfl⟩))))⟩)))) hia)
        hh.2.2.1 hh.1, hh.2.2.2.2.1.1⟩
    · exact (WP.spec_ok _).2 ⟨W, rfl⟩
  rintro ⟨s1, a1⟩ ⟨W1, ea1⟩
  try simp only [WP.uncurry'_pair] at W1 ea1 ⊢
  have h1 := W1.1.blk
  step with obj.Tcb.state.spec as ⟨v, ev⟩
  split
  · rename_i hv
    step with obj.Tcb.reg.spec as ⟨pc, _⟩
    refine WP.spec_bind (obj.Tcb.set_reg.wrK s1 _ layout.reg.NEXT_IP pc (hT _ hct)
      (by simp [layout.reg.NEXT_IP])) ?_
    rintro s2 ⟨K, hK, e2⟩
    subst e2
    have hK' : K.val < 3328 := by
      have : layout.reg.NEXT_IP.val < 384 := by simp [layout.reg.NEXT_IP]
      omega
    obtain ⟨h2, -, n2⟩ := regW_all (K := K) (v := pc) h1 hct (by omega) hK' (by omega)
    have d2 : DMD st H Cs 0#u64 s1 (L.wr s1 (wa (L.curW s) K) pc) :=
      DMD.ofFld 0#u64 h1 h0 W1.1.sym W1.1.sys.vr ((writesIn_wr (field_aligned (hT _ hct) (by omega) (by omega))).mono
        fun b e => ⟨_, hct, K, by omega, by omega, by omega, by unfold LvO; omega, by omega, by omega, by omega, e⟩)
    have W2 := W1.dmd0 I hc0 hks d2 h2
    have st2 : L.mem (L.wr s1 (wa (L.curW s) K) pc) (stA (L.curW s)) = sched.TS_RESTART := by
      rw [stA_eq, L.mem_wr_ne (field_aligned (hT _ hct) (by omega) (by omega))
        (field_aligned (hT _ hct) (by simp) (by simp))
        (fun e => field_ne (hT _ hct) (hT _ hct) (by omega) (by simp) (fun _ => by simp; omega)
          (UScalar.eq_of_val_eq e)), ← stA_eq, ← ev]
      exact hv
    obtain ⟨⟨Q2, R2, q2⟩, hB2, hX2, hS2, hSg2⟩ := id h2
    have hrun : Runnable sched.TS_RUNNING := Or.inl rfl
    refine WP.spec_bind (WP.spec_and (sts_all _ _ _ Q2 R2 q2 hB2 hX2 hS2 hSg2 hct
      (fun hb' => not_runnable_of_blocked hb' hrun)
      ⟨runnable_ne_reply hrun, runnable_ne_recv hrun⟩ (Or.inr (by rw [st2]; exact not_blocked_restart))
      (hX2.noref (hT _ hct) (by rw [st2]; exact restart_ne.1) (by rw [st2]; exact restart_ne.2))
      ⟨fun _ _ _ _ _ => hrun, fun _ _ _ => hrun, fun _ => hrun⟩)
      (sched.set_thread_state.dmdT (L.curW s) sched.TS_RUNNING h2 h0 W2.1.sym W2.1.sys.vr hct
        (by rw [st2]; simp [sched.TS_RESTART, sched.TS_BLOCKED_ON_REPLY]))) ?_
    rintro s3 ⟨⟨h3, hB3, hX3, hS3, hSg3, -, k3⟩, d3⟩
    simp only [WP.spec_ok, WP.uncurry'_pair]
    have b3 : BK s3 := ⟨⟨Q2, R2, h3.congrX empty_congr⟩, hB3, hX3, hS3, hSg3⟩
    refine ⟨W2.dmd I hc0 hks (fun k hk hia => ?_) d3 b3, ?_⟩
    · have e : H (L.curW s) = some .tcb := hct
      rw [e] at hk; cases hk
      exact W2.1.sys.ln _ .tcb hct (LiveQ.tcb hct (Or.inl (by rw [st2]; simp [sched.TS_RESTART, sched.TS_INACTIVE])))
        hia
    · rcases k3.act with e | e
      · exact Or.inl (e.trans (n2.1.trans ea1))
      · exact Or.inr e
  · exact (WP.spec_ok _).2 ⟨W1, Or.inl ea1⟩

/-- **`activate_thread` keeps the S1a step post** (`activate_thread.sw`, S1aCStepD's `S1aStepR2K.ofRpW`). -/
theorem sched.activate_thread.s1a (hA : P0.ArchTotal ar) {K : capability.Cap → Prop} {Ty : S → Prop}
    {Uq Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {s : S} (a : A)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s))
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    sched.activate_thread st ar s a ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ :=
  WP.spec_mono (sched.activate_thread.sw hA a I hc0 hks (SW.start B Y h)) fun r W => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at W ⊢
    exact S1aStepR2K.ofRpW W.1.1 W.1.2.1 I.del.vr I.fu I.vcc C Kc Df R sep KC

/-- MdbRunQ's `runBuf_of` from the parts it reads (`HeapOK`, `FrUb` and `SysL` at the state). -/
theorem runBuf_of' {Ub : Set U64} {s x : S} (hH : HeapOK H) (fu : FrUb st Ub OS s) (B : SysL st H Cs OS ia ie s)
    {y : U64} (hx : sbWordA y ∈ OS) (hc : capA st x (sbWordA y) = capA st s (sbWordA y)) :
    RunBuf st {b | b ∈ Ub ∧ FrBw H OS b ∧ FrCw st OS s b} x y := by
  intro ptr size rights dev x1 x2 x3 x4 bits sz hcap hdev hrw hbits hsz h63 hlt hge
  subst hdev
  rw [capA_eq, hc] at hcap
  have hcap0 := okinj hcap
  have hp : H ptr = some (.other bits.val) := B.sys.fr _ hx ptr size rights x1 x2 x3 x4 hcap0 bits hbits
  have hFo := (B.fo _ hx ptr size rights x1 x2 x3 x4 hcap0 bits hbits).1
  have hb64 : 12 ≤ bits.val := by
    cases size <;> simp only [capability.FrameSize.bits] at hbits <;> rw [← okinj hbits] <;> simp
  intro i hi
  obtain ⟨hal', hin⟩ := frame_off_words hH hp hbits hsz h63 hlt hge hi
  show _ ∈ Ub ∧ FrBw H OS _ ∧ FrCw st OS s _
  refine And.intro (fu _ hx ptr size rights x1 x2 x3 x4 hcap0 bits hbits _ hal' hin.1 hin.2)
    (And.intro (And.intro (frame_word hH hp hal' hin) (And.intro ⟨ptr, bits.val, hp, hb64, hin⟩ fun z hz g => ?_))
      ⟨_, hx, ptr, size, rights, x1, x2, x3, x4, bits, hcap0, hbits, hin⟩)
  rcases hFo z hz with g' | g' <;> omega

set_option maxHeartbeats 8000000 in
/-- **`vcpu::check` of the current thread at the end of a walk** (`vcpu.check.s1a` from the walk bundle `SW s0 s`:
`VcTy` by `VKeep`, `FrUb` by the walk's `XV`; the close from `s0`). -/
theorem vcpu.check.swS (hA : P0.ArchTotal ar) {K : capability.Cap → Prop} {Ty : S → Prop}
    {Uq Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {s0 s : S} (a : A)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0))
    (W : SW st H Cs OS Vc ia ie Ac s0 s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : ∀ y ∈ H.tcbs, L.actionW s ≠ y)
    (C : S1aArmCol st H Cs OS Vc Ub s0) (Kc : S1aCapCol st H OS Ub s0) (Df : DevFrAl st OS s0)
    (R2 : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s0) (sep : S1aKtUt st OS Kt s0)
    (KC : S1aHiK st OS Kt KLv s0) :
    vcpu.check st ar s a (L.curW s) ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ := by
  have R := W.1
  have h := R.blk
  have h0 := R.sys.ly.h0
  have q := h.1.choose_spec.choose_spec
  have hct : L.curW s ∈ H.tcbs := q.curT
  have hvx := I.vty.keep W.2.2
  have fux : FrUb st Uq OS s := R.xv.2 _ I.fu
  have hks' : HeapKsOff H (L.ksb s) := by rw [R.ksb]; exact hks
  have hvr' : VrOK H.omega H.frame H.scs H.scBits OS Vc Uq (L.ksb s) Pt := by rw [R.ksb]; exact I.del.vr
  have hW' : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (hvx.obj v hv).1
  let U0 : Set U64 := {b | b ∈ Uq ∧ FrBw H OS b ∧ FrCw st OS s b}
  have hUs : ∀ b ∈ U0, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b := fun b hb => hvx.usr b hb.1
  have hUF : ∀ b ∈ U0, FrBw H OS b ∧ FrCw st OS s b := fun b hb => hb.2
  have hBuf : ∀ x', WritesIn st s x' (RnN st H Cs Vc U0 (L.curW s) (L.ksb s)) → RunBuf st U0 x' (L.curW s) :=
    fun x' w => runBuf_of' I.del.heap fux R.sys (I.del.vc.bcov _ hct)
      ((RunB.osk I.del.os I.del.sca I.del.vc h ((w.mono fun b hb => rnn_runW hUF hct hb).mono
        fun _ hb => Or.inl hb)).capA (I.del.vc.bcov _ hct))
  have fin : ∀ {x : S}, (C0 s x) → RQ st H Cs Vc U0 (L.curW s) s x →
      L.mem s (stA (L.curW s)) = sched.TS_RUNNING_VM → S1aStepR2K st Cs Ub Kt KLv ia ie n x := fun {x} c d hvm => by
    have f : WritesIn st s x (RunW st H Cs Vc OS s s) := d.w.mono fun b hb => rnn_runW hUF hct hb
    have fB : WritesIn st s x (RunB st H Cs Vc OS s s) := f.mono fun _ hb => Or.inl hb
    have dm : DMU st H Cs Vc OS s (L.curW s) 0#u64 s x :=
      DMU.ofTc h h0 R.sym R.sys.vr f d.lv d.ep (by rw [hvm]; simp [sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_REPLY])
    have d0 : DMU st H Cs Vc OS s 0#u64 0#u64 s x := ⟨dm.w, fun z hp _ hl => by
      by_cases hz : z = L.curW s
      · subst hz; exact Or.inl ⟨hct, Or.inl (by rw [hvm]; simp [sched.TS_RUNNING_VM, sched.TS_INACTIVE])⟩
      · exact dm.lv z hz hp hl, dm.idle, dm.isc, dm.vr, dm.sym⟩
    have hp0 : ∀ k, H 0#u64 = some k → ∃ y ∈ OS, NamesA (capA st s y) 0#u64 k := fun k hk => by
      rw [h0] at hk; cases hk
    obtain ⟨S', Y'⟩ := SysL.dfMDU I.del.heap I.del.os I.del.vc (fun b hb => (hvx.w hb).2.1) h I.del.sca hp0 hp0
      R.sys d0
    obtain ⟨Ac', hb'⟩ := c.bxi
    have k : OSKeep st OS s x := RunB.osk I.del.os I.del.sca I.del.vc h fB
    have A' := ArmQIAt.ofRunBK I.del.heap hvr' hks' (TabF.of hvr' q R.sys.ly.ksw hc0) h fB k ⟨S', Y'⟩ hb'.blk
    have xc' := R.xc.trans (XC.keep k A'.2.1)
    have xv' := R.xv.trans (XV.keep A'.2.2 k)
    have Q' := ArmQIAt.ofXC (Vc := Vc) (ia := ia) (ie := ie) ⟨S', Y'⟩ ⟨Ac', hb'.blk⟩ xc' xv'.1.toVs
    exact S1aStepR2K.ofKeep' ⟨Q'.1, Q'.2, xv'.1, W.2.1.trans' k⟩ I.del.vr I.fu I.vcc C Kc Df R2 sep KC
  by_cases hvm : L.mem s (stA (L.curW s)) = sched.TS_RUNNING_VM
  · have hnb : ¬ BlockedR (L.mem s (stA (L.curW s))) := by
      rw [hvm]; simp [BlockedR, Blocked, sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_RECV,
        sched.TS_BLOCKED_ON_NTFN, sched.TS_BLOCKED_ON_REPLY]
    have c0 : C0 s s := ⟨hcsc, Ac, BlkOK.bxi h, rfl, rfl, Or.inl rfl, hna, hnb, WritesIn.refl _ _⟩
    by_cases hv0 : L.mem s (runVcpuA (L.curW s)) = 0#u64
    · exact WP.spec_mono (vcpu.check.rq0 hA c0 (RQ.refl s) hct hv0 hW' hUs a) fun r hr => by
        obtain ⟨s', a'⟩ := r
        try simp only [WP.uncurry'_pair] at hr ⊢
        exact fin hr.1 hr.2 hvm
    · have hvc : L.mem s (runVcpuA (L.curW s)) ∈ Vc := (hvx.run _ hct).resolve_left hv0
      exact WP.spec_mono (vcpu.check.rq hA c0 (RQ.refl s) hct rfl hvc hW' hUs hBuf a) fun r hr => by
        obtain ⟨s', a'⟩ := r
        try simp only [WP.uncurry'_pair] at hr ⊢
        exact fin hr.1 hr.2 hvm
  · unfold vcpu.check
    step with obj.Tcb.state.spec as ⟨i, ei⟩
    rw [if_pos (by rw [ei]; exact bne_iff_ne.mpr hvm)]
    simp only [WP.spec_ok, WP.uncurry'_pair]
    exact S1aStepR2K.ofRpW W.1 W.2.1 I.del.vr I.fu I.vcc C Kc Df R2 sep KC

set_option maxHeartbeats 16000000 in
/-- **`syscall::finish` keeps the S1a step post**: `schedule` (`schedule.sw`, with QueueSchedule's `schedule.inv` for
the action `0` and the current SC), `activate_thread` (`activate_thread.sw`, QueueKeeps's `activate_thread.entry` for
the current SC), `vcpu::check` of the current thread (`vcpu.check.swS`). Per-state fact: [J] `RunVcpuInv`. -/
theorem syscall.finish.s1a (hA : P0.ArchTotal ar) {K : capability.Cap → Prop} {Ty : S → Prop}
    {Uq Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {s : S} (a : A)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s)) (hRV : RunVcpuInv st H.tcbs s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    syscall.finish st ar s a ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ := by
  obtain ⟨⟨Q, Rq, q⟩, hB, hX, hS, hSg⟩ := id h
  unfold syscall.finish
  refine WP.spec_bind (WP.spec_and (sched.schedule.sw hA a I B Y h hc0 hks hRV)
    (sched.schedule.inv hA s a Q Rq q hB hS hX (WP.spec_mono (timer.fire.sw hA a I hc0 hks (SW.start B Y h) hRV)
      fun r hr => by
        obtain ⟨s', a'⟩ := r
        simp only [WP.uncurry'_pair] at hr ⊢
        obtain ⟨⟨Q', R', q'⟩, hB', hX', hS', -⟩ := hr.1.1.blk
        exact ⟨⟨Q', R', q'⟩, hB', hS', hX'⟩))) ?_
  rintro ⟨s1, a1⟩ hh
  simp only [WP.uncurry'_pair] at hh
  obtain ⟨W1, -, -, -, -, hA1, ea1, hcs1⟩ := hh
  obtain ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, -⟩ := id W1.1.blk
  have E1 : EntryInv st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 :=
    ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hX1.2.2.tm, hA1,
      fun e => notT_small (v := 0#u64) q1.tcbs (by simp) (by rw [← ea1, e]; exact q1.curT), fun _ => hcs1⟩
  refine WP.spec_bind (WP.spec_and (sched.activate_thread.sw hA a1 I hc0 hks W1)
    (sched.activate_thread.entry hA s1 a1 E1)) ?_
  rintro ⟨s2, a2⟩ hh2
  simp only [WP.uncurry'_pair] at hh2 ⊢
  obtain ⟨⟨W2, ea2⟩, E2⟩ := hh2
  have q2 := W2.1.blk.1.choose_spec.choose_spec
  step with sched.cur_thread.spec as ⟨t, et⟩
  have e : t = L.curW s2 := et
  subst e
  refine vcpu.check.swS hA a2 I hc0 hks W2 E2.2.2.2.2.2.2.2 (fun y hy e => ?_) C Kc Df R sep KC
  rcases ea2 with e2 | e2
  · rw [e2, ea1] at e; exact notT_small (v := 0#u64) q2.tcbs (by simp) (by rw [e]; exact hy)
  · rw [e2] at e; exact notT_small (v := 1#u64) q2.tcbs (by simp) (by rw [e]; exact hy)

end Fl4ProofsA64.P1.W7.R.ST
