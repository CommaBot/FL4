import Fl4ProofsA64.P1.S1aActYield

/-!
P1 (aarch64, A64-P1 Wave-28 slot 1): **[J] `RunVcpuInv` carried to the exit of the `Yield` entry**, beside the invariant records.

* **`sched.awaken.rvK`**: `awaken` keeps `RunVcpuInv` and every `RUN_VCPU` word (`timer.fire.sw` already returns `RunVcpuInv`;
  the release loop keeps the states, `awaken_loop.sch`).
* **`sched.schedule.rvi`**: after `awaken`, `schedule` writes no `STATE` word (`schedule.midF`) and no `RUN_VCPU` word (`schedule.sw`).
* **`sched.activate_thread.rvi`**: the one state write is `RESTART → RUNNING` of the current thread, which runs no VCPU.
* **`vcpuWord_usrW`**: a VCPU word is a user word in `vcpu.check.rv`'s sense (an aligned `Ω` word off the frame words lies in an
  `other` object, hence off every endpoint and notification). This discharges `check.rv`'s [P] `hpw` on the chain.
* **`syscall.finish.rvi`**, **`syscall.syscall.yield.entC`**: `yield.entB`'s premises also give `RunVcpuInv` at the exit, so the exit
  state has every state fact the next `entB` asks.

Re-walked: `finish.schedAct`'s `schedule` / `activate_thread` / VCPU-typing steps and `yield.entA` / `entB`'s entry prefix and dispatch.

**Premises**: `yield.entB`'s ([P] `P0.ArchTotal`; [J] `RunVcpuInv` at the start; the clock and flag facts). No new `[S]`/`[J]`/`[P]`.
Needs `schedule.midF` (`QueueSchedule`, W28 batch branch `par/w28-s1-xjx`).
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

/-- **`awaken` keeps `RunVcpuInv` and the `RUN_VCPU` words.** -/
theorem sched.awaken.rvK (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s) (hRV : RunVcpuInv st H.tcbs s) :
    sched.awaken st ar s a ⦃ s' _ => RunVcpuInv st H.tcbs s' ∧
      ∀ t ∈ H.tcbs, L.mem s' (runVcpuA t) = L.mem s (runVcpuA t) ⦄ := by
  unfold sched.awaken
  refine WP.spec_bind (timer.fire.sw hA a D.I D.ch.hc0 D.ch.hks (SW.start D.ch.sys D.ch.sym D.ch.blk) hRV) ?_
  rintro ⟨s1, a1⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨W1, r1⟩ := hh
  obtain ⟨⟨Q1, R1, q1⟩, hB1, -, -, hSg1⟩ := id W1.1.blk
  refine WP.spec_bind (WP.spec_and (sched.awaken_loop.sw _ D.I D.ch.hc0 D.ch.hks W1)
    (sched.awaken_loop.sch s1 _ Q1 R1 q1 hB1 hSg1)) fun s2 h2 => ?_
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨r1.keep h2.2.1.fr.st (fun t ht => (h2.1.2.2.run t ht).trans (W1.2.2.run t ht).symm), h2.1.2.2.run⟩

/-- **`schedule` keeps `RunVcpuInv`.** -/
theorem sched.schedule.rvi (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s) (hRV : RunVcpuInv st H.tcbs s) :
    sched.schedule st ar s a ⦃ s' _ => RunVcpuInv st H.tcbs s' ⦄ := by
  have h := D.ch.blk
  obtain ⟨⟨Q, Rq, q⟩, hB, hX, hS, -⟩ := id h
  have hfire : timer.fire st ar s a ⦃ s1 _ => Good st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 ⦄ :=
    WP.spec_mono (timer.fire.sw hA a D.I D.ch.hc0 D.ch.hks (SW.start D.ch.sys D.ch.sym D.ch.blk) hRV) fun r hr => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at hr ⊢
      obtain ⟨⟨Q', R', q'⟩, hB', hX', hS', -⟩ := hr.1.1.blk
      exact ⟨⟨Q', R', q'⟩, hB', hS', hX'⟩
  refine WP.spec_mono (WP.spec_and (sched.schedule.midF hA s a Q Rq q hB hS hX hfire)
    (sched.schedule.sw hA a D.I D.ch.sys D.ch.sym h D.ch.hc0 D.ch.hks hRV)) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨⟨-, -, -, -, -, -, -, -, s1, a1, haw, hst⟩, W⟩ := hr
  have hawk := sched.awaken.rvK hA a D hRV
  rw [haw] at hawk
  simp only [WP.spec_ok, WP.uncurry'_pair] at hawk
  exact hawk.1.keep hst fun t ht => (W.2.2.run t ht).trans (hawk.2 t ht).symm

/-- **`activate_thread` keeps `RunVcpuInv`.** -/
theorem sched.activate_thread.rvi (hA : P0.ArchTotal ar) {s : S} (a : A) (h : BK s) (hRV : RunVcpuInv st H.tcbs s) :
    sched.activate_thread st ar s a ⦃ s' _ => RunVcpuInv st H.tcbs s' ⦄ := by
  have h0 := h.1.choose_spec.choose_spec
  have hT := h0.tcbs
  have hcT : L.curW s ∈ H.tcbs := h0.curT
  unfold sched.activate_thread
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have ect' : ct = L.curW s := ect
  subst ect'
  step with obj.Tcb.yield_to.spec as ⟨i, ei⟩
  refine WP.spec_bind (Pₘ := fun r : S × A => (BK r.1) ∧ RunVcpuInv st H.tcbs r.1) ?_ ?_
  · split
    · refine WP.spec_mono (WP.spec_and (schedcontext.complete_yield_to.blk hA s a _ h (fun _ => hcT))
        (schedcontext.complete_yield_to.rvst hA s a _ h (fun _ => hcT))) ?_
      rintro ⟨s1, a1⟩ ⟨⟨h1, -, -⟩, f1⟩
      exact ⟨h1, hRV.rvSt f1⟩
    · exact (WP.spec_ok _).2 ⟨h, hRV⟩
  rintro ⟨s1, a1⟩ ⟨h1, r1⟩
  try simp only [WP.uncurry'_pair]
  step with obj.Tcb.state.spec as ⟨v, ev⟩
  split
  swap
  · exact (WP.spec_ok _).2 r1
  rename_i hv
  have hv' : v = sched.TS_RESTART := by simpa using hv
  step with obj.Tcb.reg.spec as ⟨pc, _⟩
  refine WP.spec_bind (obj.Tcb.set_reg.wrK s1 _ layout.reg.NEXT_IP pc (hT _ hcT) (by simp [layout.reg.NEXT_IP])) ?_
  rintro s2 ⟨K, hK, e2⟩
  subst e2
  have hK' : K.val < 3328 := by have : layout.reg.NEXT_IP.val < 384 := by simp [layout.reg.NEXT_IP]
                                omega
  obtain ⟨h2, -, -⟩ := regW_all (K := K) (v := pc) h1 hcT (by omega) hK' (by omega)
  have r2 := r1.wr_field (K := K) (v := pc) hT hcT (by omega) (by omega) (by omega) (by omega)
  have st2 : L.mem (L.wr s1 (core.num.U64.wrapping_add (L.curW s) K) pc) (stA (L.curW s)) = sched.TS_RESTART := by
    rw [stA_eq, L.mem_wr_ne (field_aligned (hT _ hcT) (by omega) (by omega))
      (field_aligned (hT _ hcT) (by simp) (by simp))
      (fun e => field_ne (hT _ hcT) (hT _ hcT) (by omega) (by simp) (fun _ => by simp; omega) (UScalar.eq_of_val_eq e)),
      ← stA_eq, ← ev]
    exact hv'
  have z2 := r2.zero hcT (by rw [st2]; simp [sched.TS_RESTART, sched.TS_RUNNING_VM])
  obtain ⟨⟨Q, R, q⟩, -, hX, -, hSg⟩ := h2
  refine WP.spec_bind (sched.set_thread_state.rvi _ _ sched.TS_RUNNING Q R q hcT hX.1 hSg.sub r2 (Or.inr z2)) fun s3 h3 => ?_
  exact (WP.spec_ok _).2 h3.2

/-- **A VCPU word is a `UsrW` word** (module docstring). -/
theorem vcpuWord_usrW {s : S} {b : U64} (hH : HeapOK H) (hal : Aligned b) (hΩ : b ∈ H.omega) (hf : b ∉ H.frame)
    (hout : OutsideObjs st H.tcbs Cs s b)
    (hks : ∀ o : U64, o.val < 223488 → o.val % 8 = 0 → core.num.U64.wrapping_add (L.ksb s) o ≠ b)
    (hsc : ∀ c ∈ H.scs, ¬ InSC c (H.scBits c) b) : UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b := by
  refine { out := hout, eps := fun e he => ?_, sg := hf, ks := hks, sc := hsc }
  obtain ⟨-, p, k, hp, hk, hin⟩ := hΩ
  have ho : ∃ z, k = .other z := by
    rcases hk with h | h | h | ⟨h, hn⟩
    · exact absurd ⟨hal, p, k, hp, Or.inl h, hin⟩ hf
    · exact absurd ⟨hal, p, k, hp, Or.inr (Or.inl h), hin⟩ hf
    · exact h
    · exact absurd ⟨hal, p, k, hp, Or.inr (Or.inr ⟨h, hn⟩), hin⟩ hf
  obtain ⟨z, rfl⟩ := ho
  have h1 : p.val ≤ b.val := hin.1
  have h2 : b.val < p.val + 2 ^ (HKind.other z).bits := hin.2
  have h8 : b.val % 8 = 0 := hal
  rcases he with he | he
  · have g := hH.disj p _ e _ hp he (fun x => by subst x; rw [hp] at he; cases he)
    have al := hH.align e _ he
    rw [show HKind.ep.bits = 4 from rfl, show (2 : Nat) ^ 4 = 16 by norm_num] at g al
    omega
  · have g := hH.disj p _ e _ hp he (fun x => by subst x; rw [hp] at he; cases he)
    have al := hH.align e _ he
    rw [show HKind.ntfn.bits = 6 from rfl, show (2 : Nat) ^ 6 = 64 by norm_num] at g al
    omega

set_option maxHeartbeats 16000000 in
/-- **`syscall::finish` keeps `RunVcpuInv`.** -/
theorem syscall.finish.rvi (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s) (hRV : RunVcpuInv st H.tcbs s) :
    syscall.finish st ar s a ⦃ s' _ => RunVcpuInv st H.tcbs s' ⦄ := by
  have h := D.ch.blk
  obtain ⟨⟨Q, Rq, q⟩, hB, hX, hS, -⟩ := id h
  have hfire : timer.fire st ar s a ⦃ s1 _ => Good st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 ⦄ :=
    WP.spec_mono (timer.fire.sw hA a D.I D.ch.hc0 D.ch.hks (SW.start D.ch.sys D.ch.sym D.ch.blk) hRV) fun r hr => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at hr ⊢
      obtain ⟨⟨Q', R', q'⟩, hB', hX', hS', -⟩ := hr.1.1.blk
      exact ⟨⟨Q', R', q'⟩, hB', hS', hX'⟩
  unfold syscall.finish
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.schedule.sw hA a D.I D.ch.sys D.ch.sym D.ch.blk D.ch.hc0 D.ch.hks hRV)
    (sched.schedule.inv hA s a Q Rq q hB hS hX hfire)) (sched.schedule.rvi hA a D hRV)) ?_
  rintro ⟨s1, a1⟩ hh
  simp only [WP.uncurry'_pair] at hh
  obtain ⟨⟨W1, -, -, -, -, hA1, ea1, hcs1⟩, r1⟩ := hh
  obtain ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, -⟩ := id W1.1.blk
  have E1 : EntryInv st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 :=
    ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hX1.2.2.tm, hA1,
      fun e => notT_small (v := 0#u64) q1.tcbs (by simp) (by rw [← ea1, e]; exact q1.curT), fun _ => hcs1⟩
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.activate_thread.sw hA a1 D.I D.ch.hc0 D.ch.hks W1)
    (sched.activate_thread.entry hA s1 a1 E1)) (sched.activate_thread.rvi hA a1 W1.1.blk r1)) ?_
  rintro ⟨s2, a2⟩ hh2
  simp only [WP.uncurry'_pair] at hh2 ⊢
  obtain ⟨⟨⟨W2, -⟩, E2⟩, r2⟩ := hh2
  have R := W2.1
  have q2 := R.blk.1.choose_spec.choose_spec
  step with sched.cur_thread.spec as ⟨t, et⟩
  have e : t = L.curW s2 := et
  subst e
  have hct : L.curW s2 ∈ H.tcbs := q2.curT
  have hvx := D.I.vty.keep W2.2.2
  have fux : FrUb st Uq OS s2 := R.xv.2 _ D.I.fu
  let U0 : Set U64 := {b | b ∈ Uq ∧ FrBw H OS b ∧ FrCw st OS s2 b}
  have hUF : ∀ b ∈ U0, FrBw H OS b ∧ FrCw st OS s2 b := fun b hb => hb.2
  have hBuf : RunBuf st U0 s2 (L.curW s2) :=
    runBuf_of' D.I.del.heap fux R.sys (D.I.del.vc.bcov _ hct)
      ((RunB.osk D.I.del.os D.I.del.sca D.I.del.vc R.blk
        (((WritesIn.refl s2 (RnN st H Cs Vc U0 (L.curW s2) (L.ksb s2))).mono fun b hb => rnn_runW hUF hct hb).mono
          fun _ hb => Or.inl hb)).capA (D.I.del.vc.bcov _ hct))
  -- `check.rv`'s user words: the run frame and the run VCPU's `RUN_CALLER` word
  let U1 : Set U64 := {b | b ∈ U0 ∨ (L.mem s2 (runVcpuA (L.curW s2)) ≠ 0#u64 ∧
    b = core.num.U64.wrapping_add (L.mem s2 (runVcpuA (L.curW s2))) vcpu.RUN_CALLER)}
  have hU1 : ∀ b ∈ U1, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s2 b := by
    rintro b (hb | ⟨hne, rfl⟩)
    · exact hvx.usr b hb.1
    have hv : L.mem s2 (runVcpuA (L.curW s2)) ∈ Vc := (hvx.run _ hct).resolve_left hne
    have c24 : vcpu.RUN_CALLER.val = 24 := by simp [vcpu.RUN_CALLER]
    have hw := vcw_of (o := vcpu.RUN_CALLER) hv (by omega) (by omega)
    obtain ⟨hal, hΩ, hf⟩ := hvx.w hw
    exact vcpuWord_usrW D.I.del.heap hal hΩ hf (q2.omega _ hΩ) (fun o ho _ => hvx.ks _ hw o ho) (D.I.del.vc.sc _ hw)
  refine WP.spec_mono (vcpu.check.rv (U := U1) hA (fun _ hn => hn) s2 a2 E2 hU1
    (fun p sz rt dv x1 x2 x3 x4 bi z h1 h2 h3 h4 h5 h6 h7 h8 i hi =>
      Or.inl (hBuf p sz rt dv x1 x2 x3 x4 bi z h1 h2 h3 h4 h5 h6 h7 h8 i hi))
    (fun hne => Or.inr ⟨hne, rfl⟩) r2) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simpa only [WP.uncurry'_pair] using hr

set_option maxHeartbeats 16000000 in
/-- **The `Yield` entry gives `RunVcpuInv` at the exit too** (module docstring). -/
theorem syscall.syscall.yield.entC (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysYield false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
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
    (Q' := fun s2 _ => (SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧
      (L.mem s2 (scA (L.curW s2)) ≠ 0#u64 → L.cscW s2 = L.mem s2 (scA (L.curW s2))) ∧
      L.actionW s2 ≠ L.curW s2 ∧ L.cscW s2 ∈ Ac ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
      RunVcpuInv st H.tcbs s2) ∧ SchedAct st s2)
    (fun s2 a2 d Pz2 _ k rv => by
      obtain ⟨Ub', -, D2⟩ := d
      have C2 := hC.of_keep k
      have ni2 : L.idleW s2 ≠ L.curW s2 := by rw [k.1, k.2.1]; exact ni
      have f := C2 ni2
      have hB := D2.ch.blk
      exact ⟨⟨Pz2, f.2.2.2.2.2.2, na_of_act D2.ch.sys hB f.1, (cur_ac hB.2.1 (BlkOK.curMem hB) f.1 f.2.2.2.2.2.2).2,
        CanBlock.ofCur D2.ch.sys hB C2 ni2, rv⟩, SchedAct.ofCurKeep hs k⟩) hR
  refine WP.spec_mono (WP.spec_and (syscall.syscall.yield.entB hA a D Pz hU hC ni hRV hpre)
    (syscall.syscall.gen.schedAct (Post := fun x => RunVcpuInv st H.tcbs x) hA a
      (by simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX])
      D Pz hP (fun {Ub2 s2 a2} hQ hsa D2 => ?_) (fun D3 hRV3 _ => syscall.finish.rvi hA _ D3 hRV3))) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
  obtain ⟨Pz2, hcsc, hna, hcA, hcb, hRV2⟩ := hQ
  unfold syscall.dispatch_syscall
  step with sched.cur_thread.spec as ⟨t2, e2⟩
  step with obj.Tcb.reg.spec as ⟨cptr⟩
  step with obj.Tcb.reg.spec as ⟨reply⟩
  simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
    fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysReplyRecv,
    fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait, fl4_abi.syscall.SysYield]
  refine WP.spec_mono (WP.spec_and (WP.spec_and (syscall.handle_yield.sw hA a2 D2.I D2.ch.sys D2.ch.sym D2.ch.blk Pz2
    D2.ch.hks hcsc hna hcA hcb hRV2) (syscall.handle_yield.rvSt hA a2 D2.ch.blk D2.ch.sys D2.ch.sym hcsc hna hcA))
    (syscall.handle_yield.schedAct hA a2 D2.ch.blk D2.ch.sys D2.ch.sym hcsc hna hcA hsa)) fun r h => ?_
  obtain ⟨s3, a3⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨⟨W, f⟩, hsa3⟩ := h
  exact ⟨D2.ofRpWVK (SW.toV W) (IrqN.ofK D2.I rfl W.1.ksb D2.I.irq W.2.1), hRV2.rvSt f, hsa3⟩

end Fl4ProofsA64.P1.W7.R.ST
