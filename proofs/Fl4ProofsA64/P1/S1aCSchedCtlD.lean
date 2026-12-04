/-
P1 (aarch64, A64-P1 completion, stage 1 (a13), part 5): **SchedControl ConfigureFlags keeps every capability**
(the SchedControl arm of `decode_invocation`, `*_armS` shape).

* **`schedcontext.decode_sched_control.armSAt`**: the caller's restart as MdbHiVsArm's `restart_caller.delRP` /
  `armVsK` (at the decode's start: `Stalled.refl0`), then S1aCSchedCtlC's `configure_flags.dmr` (a `DMR target target`
  step, `target` the extra slot's SC, named by that slot) with QueueScBindV's `configure_flags.blkV`; closed by
  `SysL.dfMDR`, `ArmQIAt.ofSusW` / `ArmVsK.ofSusW` and `ArmQIAt.transZ` (as S1aCScBind's Thread case).
* **`syscall.decode_invocation.schedControl_armS`**: the same at `decode_invocation`.

Named premises: [P] `P0.ArchTotal`. Case facts [J] (cap well-formedness; producer: the future cap-typing column):
`hcpu` (the invoked SchedControl cap's core is a core, `cpu ∈ Cs`) and `hsz` (a non-null extra slot's SchedContext
cap carries its object's size, `sz.val = H.scBits p`). Neither is implied by `SlotTy` / `CapTy` (`DelCapOK ∧ CapIn`).
-/
import Fl4ProofsA64.P1.S1aCSchedCtlC

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option hygiene false in
/-- An error leaf with the state unchanged. -/
local macro "errC" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 R0
  | (simp only [error.range, error.illegal, error.truncated, error.invalid_cap, bind_ok]
     exact (WP.spec_ok _).2 R0))

set_option maxHeartbeats 8000000 in
/-- **SchedControl ConfigureFlags keeps every capability** (module docstring), at `decode_sched_control`. -/
theorem schedcontext.decode_sched_control.armSAt (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl cpu len buf : U64}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedControl cpu) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcpu : cpu ∈ Cs)
    (hsz : ∀ x ∈ extra.val, x ≠ 0#u64 → ∀ p sz, capA st s x = .SchedContext p sz → sz.val = H.scBits p) :
    schedcontext.decode_sched_control st ar s a lbl cpu len buf extra ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ ArmVsK st H OS Vc s r.2.1 ∧
        OSKeep st OS s r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have h0 := B.ly.h0
  have hW : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  have R0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s ∧ ArmVsK st H OS Vc s s ∧ OSKeep st OS s s :=
    ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeepOrZero.refl s, ArmVsK.refl s, OSKeep.rfl' s⟩
  unfold schedcontext.decode_sched_control
  split
  · errC
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  refine WP.spec_bind (schedcontext.extra_cap.slot D (WritesIn.refl _ _)) ?_
  rintro o ho
  rcases o with _ | c
  · errC
  obtain ⟨x, hxm, hx0, hcx, hcO⟩ := ho c rfl
  have hxO : x ∈ OS := P.ext x hxm hx0
  simp only
  split
  · errC
  refine WP.spec_bind (P0.sporadic.max_period_us.p0 ar a hA) fun max_us _ => ?_
  step with sporadic.min_budget_us.spec as ⟨min_us, _⟩
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s ct buf 0#u64 hS) fun budget_us _ => ?_
  split
  · errC
  refine WP.spec_bind (hA.us_to_ticks a budget_us) fun budget _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s ct buf 1#u64 hS) fun period_us _ => ?_
  split
  · errC
  refine WP.spec_bind (hA.us_to_ticks a period_us) fun period _ => ?_
  refine WP.spec_bind (sporadic.min_budget.ok hA a) fun mb _ => ?_
  split
  · errC
  split
  · errC
  split
  · errC
  cases c
  all_goals first | errC | skip
  rename_i ptr sz
  obtain ⟨hpS, hp0, -⟩ := hcO.2.2 ptr sz rfl
  have hszv := hsz x hxm hx0 ptr sz hcx
  dsimp only
  obtain ⟨hP, hz⟩ := D.bxi.2.2.1.1.sc ptr hpS
  have h64 := hP.lt64
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s ct buf 2#u64 hS) fun er _ => ?_
  refine WP.spec_bind (sporadic.refill_absolute_max.val sz) fun mr hmr => ?_
  rw [hszv] at hmr
  have hab : 2 ≤ absMax (H.scBits ptr) := by
    unfold absMax; rw [if_neg (by omega)]
    have : 2 ^ 7 ≤ 2 ^ H.scBits ptr := Nat.pow_le_pow_right (by norm_num) hz
    omega
  have hlt := absMax_lt (H.scBits ptr)
  simp only [lift, bind_ok]
  split
  · errC
  rename_i hle
  have hsub : (core.num.U64.wrapping_sub mr sporadic.MIN_REFILLS).val = mr.val - 2 := by
    simp [core.num.U64.wrapping_sub_val_eq, sporadic.MIN_REFILLS, U64.size_def, U64.numBits]; omega
  have hle' : er.val ≤ mr.val - 2 := by have := hle; rw [gt_iff_val, hsub] at this; omega
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s ct buf 3#u64 hS) fun badge _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s ct buf 4#u64 hS) fun flags _ => ?_
  have ect' : ct = L.curW s := ect
  subst ect'
  -- the caller's restart
  have erc : tcb.restart_caller st s = sched.set_thread_state st s (L.curW s) sched.TS_RESTART := by
    unfold tcb.restart_caller; rw [cur_thread_ok, bind_ok]
  have RQ := WP.spec_and
    (tcb.restart_caller.delRP I D P B Y (Stalled.refl0 D) (DF.refl s) (DS.refl s) (VsKeep.refl s))
    (tcb.restart_caller.armVsK I D P B (Stalled.refl0 D) (DF.refl s) (DS.refl s))
  rw [erc] at RQ
  refine WP.spec_bind RQ ?_
  rintro s1 ⟨⟨⟨RS1, R1⟩, Q1, Z1⟩, K1⟩
  try simp only [lift, bind_ok]
  have hadd : (core.num.U64.wrapping_add er sporadic.MIN_REFILLS).val = er.val + 2 := by
    simp [core.num.U64.wrapping_add_val_eq, sporadic.MIN_REFILLS, U64.size_def, U64.numBits]; omega
  have hpo1 : ∀ p ∈ H.tcbs, L.mem s1 (runVcpuA p) ≠ 0#u64 → L.mem s1 (runVcpuA p) ∈ Vc := fun p hp hne =>
    (R1.jv.2.run p hp).resolve_left hne
  -- `configure_flags`
  refine WP.spec_bind (WP.spec_and
    (schedcontext.configure_flags.dmr hA a ptr cpu budget period _ badge flags RS1.blk h0 RS1.sym RS1.sys.vr hpS
      hp0 hcpu (by rw [hadd]; simp [sporadic.MIN_REFILLS]) (by rw [hadd]; omega) RS1.na hpo1 hW)
    (schedcontext.configure_flags.blkV hA a ptr cpu budget period _ badge flags RS1.blk hpS hp0 hcpu
      (by rw [hadd]; simp [sporadic.MIN_REFILLS]) (by rw [hadd]; omega) RS1.na
      fun p hp hne => hW _ (hpo1 p hp hne))) ?_
  rintro ⟨s2, a2⟩ ⟨d2, b2⟩
  -- the SC is named by the extra slot
  have named : ∀ k, H ptr = some k → ∃ y ∈ OS, NamesA (capA st s1 y) ptr k := fun k hk => by
    obtain ⟨z, hz'⟩ := hpS
    rw [hz'] at hk
    cases hk
    exact ⟨x, hxO, by rw [K1.2.capA hxO, hcx]; exact names_sc⟩
  have hS2 := SysL.dfMDR I.del.heap I.del.os I.del.vc (fun b hb => (R1.jv.2.w hb).2.1) RS1.blk I.del.sca
    named named R1.sys d2
  have A2 := ArmQIAt.ofSusW I R1 hks P.core0 RS1.blk d2.w hS2 b2
  have vk := (ArmVsK.ofSusW I R1 hks P.core0 RS1.blk d2.w).2
  exact (WP.spec_ok _).2 ((fun h => ⟨h.1, h.2, ArmVsK.trans K1.1 K1.2 vk.1, OSKeep.trans' K1.2 vk.2⟩)
    (ArmQIAt.transZ (ArmQIAt.ofDelR R1 Q1 Z1.1.toVs) Z1 A2 vk))

/-- **SchedControl ConfigureFlags keeps every capability** (the SchedControl arm of `decode_invocation`,
`*_armS` shape; case facts [J] `hcpu`, `hsz`). -/
theorem syscall.decode_invocation.schedControl_armS (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot cpu : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedControl cpu) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcpu : cpu ∈ Cs)
    (hsz : ∀ x ∈ extra.val, x ≠ 0#u64 → ∀ p sz, capA st s x = .SchedContext p sz → sz.val = H.scBits p)
    (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.SchedControl cpu) blk call don fp buf extra ⦃ _ s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s ∧ ArmVsK st H OS Vc s s ∧
        OSKeep st OS s s from
      ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeepOrZero.refl s, ArmVsK.refl s, OSKeep.rfl' s⟩)
  · exact WP.spec_mono (schedcontext.decode_sched_control.armSAt hA I D P B Y hks hcpu hsz) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact d

end Fl4ProofsA64.P1.W7.R.ST
