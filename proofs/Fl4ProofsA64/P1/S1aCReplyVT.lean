/-
P1 (aarch64, A64-P1 Wave-14 slot 2, T2): **the Reply walk with `VKeep` and `IrqN`, part 2: `do_reply_transfer`** (prefix `rpwvt_`).

* **`ipc.do_reply_transfer.rpwv`**: S1aCReplyM's `do_reply_transfer.rpw` over `RpWI` (S1aCReplyVM): the `DMD` steps by `RpWI.dmd`, the
  message transfer by S1aEntryRpWVA's `do_ipc_transfer.xjV` at `DelIn.ofRpWV` of the walk so far, the tail by
  `reply_tail.rpwv`; post `RpPI` (`RpPost`, `VKeep`, `IrqN`).

Named premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (contract §5). New file only.
-/
import Fl4ProofsA64.P1.S1aCReplyVM
import Fl4ProofsA64.P1.S1aCReplyM

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc U Ac : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 16000000 in
/-- **`do_reply_transfer` to the `RpPI` post** (module docstring). -/
theorem ipc.do_reply_transfer.rpwv (hA : P0.ArchTotal ar) {Uq Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A) (ct r : U64) (grant : Bool)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h : BK s) (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (hks : HeapKsOff H (L.ksb s)) (hr : r ∈ H.replies) (hct : ct ∈ H.tcbs) (hRV : RunVcpuInv st H.tcbs s) :
    ipc.do_reply_transfer st ar s a ct r grant ⦃ s' _ => RpPI st H Cs OS Vc ia ie Ac s s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have h0 := B.ly.h0
  have hT := h.1.choose_spec.choose_spec.tcbs
  have hSA := I.del.sca
  have hTS := I.ts
  have hvr := I.del.vr
  have hirq := I.irq
  have W0 : RpWI st H Cs OS Vc ia ie Ac s s := ⟨RpWV.start B Y h, hirq⟩
  have R0 := W0.1.1
  have dK : ∀ {p : U64} {s1 s2 : S}, RpWI st H Cs OS Vc ia ie Ac s s1 →
      (∀ k, H p = some k → ¬ (ia ≤ p.val ∧ p.val < ie) → ∃ x ∈ OS, NamesA (capA st s1 x) p k) →
      DMD st H Cs p s1 s2 → (BK s2) → RpWI st H Cs OS Vc ia ie Ac s s2 ∧ OSKeep st OS s1 s2 :=
    fun W hp d b => RpWI.dmd I P.core0 hks W hp d b
  have hp0 : ∀ {s1 : S} k, H 0#u64 = some k → ¬ (ia ≤ (0#u64).val ∧ (0#u64).val < ie) →
      ∃ x ∈ OS, NamesA (capA st s1 x) 0#u64 k := fun k hk => by rw [h0] at hk; cases hk
  unfold ipc.do_reply_transfer
  refine WP.spec_bind (obj.Reply.tcb.blk s r) fun i ei => ?_
  step with obj.Tcb.is_null.spec as ⟨b, eb⟩
  split
  · exact (WP.spec_ok _).2 W0.toPI
  rename_i hb
  have hi0 : i ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
  obtain ⟨-, hiT, -, -⟩ := h.2.2.1.2.1.back r hr (by rw [← ei]; exact hi0)
  rw [← ei] at hiT
  step with obj.Tcb.state.spec as ⟨v, ev⟩
  split
  · exact (WP.spec_ok _).2 W0.toPI
  rename_i hv
  have hst : L.mem s (stA i) = sched.TS_BLOCKED_ON_REPLY := by
    rw [← ev]; apply UScalar.eq_of_val_eq; simpa [sched.TS_BLOCKED_ON_REPLY] using hv
  have hni : L.idleW s ≠ i := fun e => h.2.1.idleNB (by rw [e, hst]; exact Or.inr rfl)
  -- `i` is live, so named at the start
  have nm : ¬ (ia ≤ i.val ∧ i.val < ie) → ∃ x ∈ OS, NamesA (capA st s x) i .tcb := fun hia =>
    B.ln i .tcb hiT (LiveQ.tcb hiT (Or.inl (by rw [hst]; simp [sched.TS_BLOCKED_ON_REPLY, sched.TS_INACTIVE]))) hia
  have nmK : ∀ {s1 : S}, (¬ (ia ≤ i.val ∧ i.val < ie) → ∃ x ∈ OS, NamesA (capA st s1 x) i .tcb) →
      ∀ k, H i = some k → ¬ (ia ≤ i.val ∧ i.val < ie) → ∃ x ∈ OS, NamesA (capA st s1 x) i k :=
    fun n k hk hia => by
      have e : H i = some .tcb := hiT
      rw [e] at hk; cases hk; exact n hia
  -- the reply's removal
  refine WP.spec_bind (ipc.reply_remove.rp hA a r i h h0 Y B.vr hRV hr hiT ei.symm hst) ?_
  rintro ⟨s3, a2⟩ ⟨b3, d3, st3, ac3, rv3⟩
  try simp only [WP.uncurry'_pair]
  obtain ⟨W3, k3⟩ := dK W0 hp0 d3 b3
  have R3 := W3.1.1
  have q3 := b3.1.choose_spec.choose_spec
  obtain ⟨dq3, dr3, da3⟩ := blocked_out q3 hiT (by rw [st3]; exact not_runnable_inactive)
  have P3 : RPre st H.tcbs Ac s3 i := ⟨hiT, st3, dq3, dr3, da3, by rw [d3.idle]; exact hni, ac3⟩
  -- the SC's refills
  step with obj.Tcb.sc.spec as ⟨i2, ei2⟩
  refine WP.spec_bind (sporadic.sc_sporadic.spec s3 i2) fun b1 hb1 => ?_
  refine WP.spec_bind (Pₘ := fun s4 => RpWI st H Cs OS Vc ia ie Ac s s4 ∧ OSKeep st OS s s4 ∧
      RPre st H.tcbs Ac s4 i ∧ RunVcpuInv st H.tcbs s4) ?_ ?_
  · have ok3 : (ok s3 : Result S) ⦃ s4 => RpWI st H Cs OS Vc ia ie Ac s s4 ∧ OSKeep st OS s s4 ∧
        RPre st H.tcbs Ac s4 i ∧ RunVcpuInv st H.tcbs s4 ⦄ := (WP.spec_ok _).2 ⟨W3, k3, P3, rv3⟩
    split
    · rename_i hb1t
      have hi20 := (hb1 hb1t).1
      step with obj.Sc.cpu.spec as ⟨cpu, _⟩
      step with obj.node_get.spec as ⟨cs, _⟩
      split
      · obtain ⟨⟨Q, R, q⟩, hB3, hX3, hS3, hSg3⟩ := id b3
        have hsc0 : L.mem s3 (scA i) ≠ 0#u64 := by rw [← ei2]; exact hi20
        obtain ⟨hcS, -, -⟩ := hX3.2.2.bound i hiT hsc0
        have hsc : i2 ∈ H.scs := by rw [ei2]; exact hcS
        have hAc : i2 ∈ Ac := by rw [ei2]; exact ac3 hsc0
        have hW : RefillsWF st s3 i2 (H.scBits i2) := hS3.wf hsc hAc
        have hSCin : SCin st s3 H.omega i2 (H.scBits i2) := ⟨hW, hX3.1.scW i2 hsc⟩
        have hN' := q.nodes _ q.cur
        have rp : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
        have aR : Aligned (L.nodeA s3 layout.node.REPROGRAM) :=
          nodeAt_aligned hN' (by rw [rp]; omega) (by rw [rp])
        have oR : Outside (L.nodeA s3 layout.node.REPROGRAM) i2 (H.scBits i2) :=
          hSCin.node_out q.omega q.cur hN' (by rw [rp]; omega) (by rw [rp])
        refine WP.spec_mono (WP.spec_and (sporadic.unblock_check.all s3 i i2 q hB3 hX3 hS3 hSg3 hiT ei2 hi20
          (by rw [ei2]; exact ac3 hsc0)) (sporadic.unblock_check.fr hW ⟨aR, oR⟩)) fun s4 hh => ?_
        obtain ⟨⟨q4, hB4, hX4, hS4, hSg4, ea4, -, ei4, f4, -⟩, w4⟩ := hh
        have b4 : BK s4 := ⟨⟨Q, R, q4⟩, hB4, hX4, hS4, hSg4⟩
        have dd : DMD st H Cs 0#u64 s3 s4 := DMD.ofNone b3 h0 R3.sym R3.sys.vr
          (WritesIn.mono w4 fun b hb => by
            rcases hb with hb | rfl
            · exact Or.inl (K8.kw_sc hsc hb.inSC)
            · exact Or.inl (K8.kw_node q.cur (by rw [rp]; omega) (by rw [rp]; omega)))
          (LvF.of_wi (LvC.of_blk b3) w4 fun b hb => by
            rcases hb with hb | rfl
            · exact Or.inr ⟨i2, hsc, hb⟩
            · exact Or.inl ⟨layout.node.REPROGRAM, by rw [rp]; omega, by rw [rp]; omega, by rw [rp]; omega, rfl⟩)
        obtain ⟨W4, k4⟩ := dK W3 hp0 dd b4
        have R4 := W4.1.1
        refine ⟨W4, k3.trans' k4, P3.keep ?_ ?_ ?_ ea4 ei4, rv3.keep (fun y hy => ?_) fun y hy => ?_⟩
        · rw [stA_eq]; exact f4 i hiT _ (by simp) (by simp)
        · rw [inqA_eq]; exact f4 i hiT _ (by simp) (by simp)
        · rw [scA_eq]; exact f4 i hiT _ (by simp) (by simp)
        · rw [stA_eq]; exact f4 y hy _ (by simp) (by simp)
        · exact f4 y hy 3672#u64 (by simp) (by simp)
      · exact ok3
    · exact ok3
  rintro s4 ⟨W4, k4, P4, rv4⟩
  have R4 := W4.1.1
  have b4 := R4.blk
  have nm4 : ¬ (ia ≤ i.val ∧ i.val < ie) → ∃ x ∈ OS, NamesA (capA st s4 x) i .tcb := fun hia => by
    obtain ⟨x, hx, hn⟩ := nm hia
    exact ⟨x, hx, by rw [k4.capA hx]; exact hn⟩
  have rz : ∀ {s5 : S}, RunVcpuInv st H.tcbs s5 → L.mem s5 (stA i) = sched.TS_INACTIVE →
      L.mem s5 (runVcpuA i) = 0#u64 := fun hR e =>
    hR.zero hiT (by rw [e]; simp [sched.TS_INACTIVE, sched.TS_RUNNING_VM])
  refine WP.spec_bind (P0.obj.Tcb.fault_type.p0 st i s4 hS) fun ft _ => ?_
  refine WP.spec_bind (Pₘ := fun r : S × A => RpWI st H Cs OS Vc ia ie Ac s r.1 ∧ RTail st H.tcbs Ac r.1 i ∧
      RunVcpuInv st H.tcbs r.1) ?_ ?_
  · split
    · -- the message
      have hks4 : HeapKsOff H (L.ksb s4) := by rw [R4.ksb]; exact hks
      have hvr4 : VrOK H.omega H.frame H.scs H.scBits OS Vc Uq (L.ksb s4) Pt := by rw [R4.ksb]; exact hvr
      have I4 := DelIn.ofRpWV I W4.1 W4.2
      refine WP.spec_bind (ipc.do_ipc_transfer.xjV (Vc := Vc) (Xq := ∅) hA a2 (P.keepO k4 R4.ksb) hSA hTS hks4 hvr4
        R4.sys R4.sym b4 hct hiT I4 W4.2) ?_
      rintro s5 ⟨X5, xc5, xv5, xs5, sd5⟩
      have R5 : RpW st H Cs OS Vc ia ie Ac s s5 :=
        ⟨X5.sys, X5.sym, X5.blk, R4.xc.trans xc5, R4.xv.trans xv5, XferSlots.before (fun z hz => k4.capA hz) xs5⟩
      have W5 : RpWI st H Cs OS Vc ia ie Ac s s5 := ⟨⟨R5, W4.1.2.trans sd5.1⟩, sd5.2.2 W4.2⟩
      have fr5 : ∀ y ∈ H.tcbs, ∀ K : U64, 3328 ≤ K.val → K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3392 →
          L.mem s5 (wa y K) = L.mem s4 (wa y K) := X5.fr
      have P5 : RPre st H.tcbs Ac s5 i := P4.keep
        (by rw [stA_eq]; exact fr5 i hiT _ (by simp) (by simp) (by simp) (by simp))
        (by rw [inqA_eq]; exact fr5 i hiT _ (by simp) (by simp) (by simp) (by simp))
        (by rw [scA_eq]; exact fr5 i hiT _ (by simp) (by simp) (by simp) (by simp)) X5.act X5.lv.idle
      have rv5 : RunVcpuInv st H.tcbs s5 := rv4.keep
        (fun y hy => by rw [stA_eq]; exact fr5 y hy _ (by simp) (by simp) (by simp) (by simp))
        fun y hy => fr5 y hy 3672#u64 (by simp) (by simp) (by simp) (by simp)
      have nm5 : ¬ (ia ≤ i.val ∧ i.val < ie) → ∃ x ∈ OS, NamesA (capA st s5 x) i .tcb := fun hia =>
        names_xfer xs5 (nm4 hia)
      obtain ⟨⟨Q5, R5q, q5⟩, -, hX5, -, hSg5⟩ := id R5.blk
      refine WP.spec_bind (WP.spec_and (WP.spec_and (P5.set (BlkOK.bxi R5.blk) not_blocked_running running_ne)
        (sched.set_thread_state.dmdT i _ R5.blk h0 R5.sym R5.sys.vr hiT (by rw [P5.st0]; exact inactive_ne.1)))
        (sched.set_thread_state.rvi s5 i _ Q5 R5q q5 hiT hX5.1 hSg5.sub rv5 (Or.inr (rz rv5 P5.st0))))
        fun s6 ⟨⟨⟨h6, t6⟩, d6⟩, _e6, rv6⟩ => ?_
      exact (WP.spec_ok _).2 ⟨(dK W5 (nmK nm5) d6 h6.blk).1, t6, rv6⟩
    · -- the fault reply
      refine WP.spec_bind (WP.spec_and (faults.handle_fault_reply.rf (s := s4) (a := a2) (snd := ct) hT hiT)
        (faults.handle_fault_reply.rg (s := s4) (a := a2) (snd := ct) hT hiT)) ?_
      rintro ⟨rs, s5, a3⟩ ⟨w5, g5⟩
      try simp only [WP.uncurry'_pair]
      obtain ⟨⟨Q, R, q4⟩, hB4, hX4, hS4, hSg4⟩ := id b4
      obtain ⟨q5, hB5, hX5, hS5, hSg5, ea5, -, ei5, -, f5, -⟩ :=
        xfer_all (U := ∅) q4 hB4 hX4 hS4 hSg4 (fun b hb => absurd hb (by simp)) w5
      have b5 : BK s5 := ⟨⟨Q, R, q5⟩, hB5, hX5, hS5, hSg5⟩
      obtain ⟨W5, k5⟩ := dK W4 hp0 (DMD.ofFld 0#u64 b4 h0 R4.sym R4.sys.vr (g5.mono fun _ hb => XferRegW.fld hb)) b5
      have R5 := W5.1.1
      have P5 : RPre st H.tcbs Ac s5 i := P4.keep (by rw [stA_eq]; exact f5 i hiT _ (by simp) (by simp) (by simp))
        (by rw [inqA_eq]; exact f5 i hiT _ (by simp) (by simp) (by simp))
        (by rw [scA_eq]; exact f5 i hiT _ (by simp) (by simp) (by simp)) ea5 ei5
      have rv5 : RunVcpuInv st H.tcbs s5 := rv4.keep
        (fun y hy => by rw [stA_eq]; exact f5 y hy _ (by simp) (by simp) (by simp))
        fun y hy => f5 y hy 3672#u64 (by simp) (by simp) (by simp)
      have nm5 : ¬ (ia ≤ i.val ∧ i.val < ie) → ∃ x ∈ OS, NamesA (capA st s5 x) i .tcb := fun hia => by
        obtain ⟨x, hx, hn⟩ := nm4 hia
        exact ⟨x, hx, by rw [k5.capA hx]; exact hn⟩
      unfold faults.clear_fault
      refine WP.spec_bind (obj.Tcb.set_fault_type.spec s5 i _) fun s6 e6 => ?_
      subst e6
      have al6 : Aligned (faultA i) := field_aligned (K := 3376#u64) (hT i hiT) (by simp) (by simp)
      have h6 := bxi_field (K := 3376#u64) (v := fl4_abi.consts.fault.NullFault) (BlkOK.bxi b5) hiT (by simp)
        (by simp) (by simp) (by simp)
      have hN5 := q5.nodes _ q5.cur
      have n6 := ani_field (K := 3376#u64) (v := fl4_abi.consts.fault.NullFault) hT hN5 hiT (by simp) (by simp)
      have fw : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3376 →
          L.mem (L.wr s5 (faultA i) fl4_abi.consts.fault.NullFault) (wa i K) = L.mem s5 (wa i K) := fun K a1 a2 a3 =>
        L.mem_wr_ne al6 (field_aligned (hT i hiT) a1 a2)
          (fun e => field_ne (K1 := 3376#u64) (hT i hiT) (hT i hiT) (by simp) a1 (fun _ => by simp; omega)
            (UScalar.eq_of_val_eq e))
      have P6 : RPre st H.tcbs Ac (L.wr s5 (faultA i) fl4_abi.consts.fault.NullFault) i :=
        P5.keep (by rw [stA_eq]; exact fw _ (by simp) (by simp) (by simp))
          (by rw [inqA_eq]; exact fw _ (by simp) (by simp) (by simp))
          (by rw [scA_eq]; exact fw _ (by simp) (by simp) (by simp)) n6.1 n6.2.1
      have d6 : DMD st H Cs 0#u64 s5 (L.wr s5 (faultA i) fl4_abi.consts.fault.NullFault) :=
        DMD.ofFld 0#u64 b5 h0 R5.sym R5.sys.vr ((writesIn_wr al6).mono fun b hb =>
          ⟨i, hiT, 3376#u64, by simp, by simp, by simp, by unfold LvO; simp, by simp, by simp, by simp, hb⟩)
      obtain ⟨W6, k6⟩ := dK W5 hp0 d6 h6.blk
      have R6 := W6.1.1
      have rv6 : RunVcpuInv st H.tcbs (L.wr s5 (faultA i) fl4_abi.consts.fault.NullFault) :=
        rv5.rvSt (RvSt.wr_field hT hiT (K := 3376#u64) (by simp) (by simp) (by simp) (by simp))
      have nm6 : ¬ (ia ≤ i.val ∧ i.val < ie) →
          ∃ x ∈ OS, NamesA (capA st (L.wr s5 (faultA i) fl4_abi.consts.fault.NullFault) x) i .tcb := fun hia => by
        obtain ⟨x, hx, hn⟩ := nm5 hia
        exact ⟨x, hx, by rw [k6.capA hx]; exact hn⟩
      obtain ⟨⟨Q6, R6q, q6⟩, -, hX6, -, hSg6⟩ := id R6.blk
      have fin : ∀ v : U64, ¬ Blocked v → (v ≠ sched.TS_BLOCKED_ON_REPLY ∧ v ≠ sched.TS_BLOCKED_ON_RECV) →
          sched.set_thread_state st (L.wr s5 (faultA i) fl4_abi.consts.fault.NullFault) i v ⦃ s7 =>
            RpWI st H Cs OS Vc ia ie Ac s s7 ∧ RTail st H.tcbs Ac s7 i ∧ RunVcpuInv st H.tcbs s7 ⦄ :=
        fun v hv1 hv2 => WP.spec_mono (WP.spec_and (WP.spec_and (P6.set h6 hv1 hv2)
          (sched.set_thread_state.dmdT i v R6.blk h0 R6.sym R6.sys.vr hiT (by rw [P6.st0]; exact inactive_ne.1)))
          (sched.set_thread_state.rvi _ i v Q6 R6q q6 hiT hX6.1 hSg6.sub rv6 (Or.inr (rz rv6 P6.st0))))
          fun s7 ⟨⟨⟨h7, t7⟩, d7⟩, _e7, rv7⟩ => ⟨(dK W6 (nmK nm6) d7 h7.blk).1, t7, rv7⟩
      split
      · exact WP.spec_bind (fin _ not_blocked_restart restart_ne) fun s7 h7 => (WP.spec_ok _).2 h7
      · exact WP.spec_bind (fin _ not_blocked_inactive inactive_ne) fun s7 h7 => (WP.spec_ok _).2 h7
  rintro ⟨s6, a6⟩ ⟨W6, t6, rv6⟩
  try simp only [WP.uncurry'_pair]
  exact reply_tail.rpwv hA P I hks W6 t6 rv6

end Fl4ProofsA64.P1.W7.R.ST
