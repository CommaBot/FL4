/-
P1 (aarch64, A64-P1 completion, stage 1 (a13), part 2): **`configure_flags`' first block as a `DMD target` step**.

* **`NScW.ofSC`**: an SC word off the SC liveness offsets (or the configured SC's `REFILL_MAX`) is an `NScW` word.
* **`cfA.dm`**: QueueSchedCtl's `cfA` block (the thread's stall, its release-queue and ready-queue removal, the
  current SC's `commit_time`) is a `DMD target` step: the stall writes no liveness word (MdbLiveX's
  `remote_tcb_stall.dfS`), the queue steps are S1aCYieldTo's `qstep`, `commit_time` writes ring, `CONSUMED` and node
  words (QueueSc's `commit_time.fr`, S1aCNScW's `DMD.ofNSc`).

Named premises: [P] `P0.ArchTotal`.
-/
import Fl4ProofsA64.P1.S1aCNScW
import Fl4ProofsA64.P1.QueueScBindV

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **An SC word off the SC liveness offsets** (or `p`'s `REFILL_MAX`) is an `NScW p` word. -/
theorem NScW.ofSC {p c b : U64} {s : S} (hc : c ∈ H.scs) (hP : Placed c (H.scBits c)) (hz : 7 ≤ H.scBits c)
    (hin : InSC c (H.scBits c) b)
    (hn : b.val ≠ c.val + 24 ∧ b.val ≠ c.val + 32 ∧ b.val ≠ c.val + 40 ∧ b.val ≠ c.val + 56 ∧
      (b.val = c.val + 72 → c = p)) :
    NScW st Cs H.scs H.scBits p s b :=
  Or.inr ⟨c, hc, hin, fun o hO e => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hn
    have hv := sc_word_val hP hz (o := o) (by unfold LvSO at hO; omega)
    rw [← e] at hv
    unfold LvSO at hO
    exact ⟨h5 (by omega), by omega⟩⟩

/-- An SC word at an offset below 128. -/
theorem NScW.ofSCo {p c o : U64} {s : S} (hc : c ∈ H.scs) (hP : Placed c (H.scBits c)) (hz : 7 ≤ H.scBits c)
    (ho : o.val < 128) (hn : o.val ≠ 24 ∧ o.val ≠ 32 ∧ o.val ≠ 40 ∧ o.val ≠ 56 ∧ (o.val = 72 → c = p)) :
    NScW st Cs H.scs H.scBits p s (wa c o) := by
  have hv := sc_word_val hP hz ho
  obtain ⟨-, h128, -⟩ := sc_lo hP hz
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  exact NScW.ofSC hc hP hz ⟨by rw [hv]; omega, by rw [hv]; omega⟩
    ⟨by rw [hv]; omega, by rw [hv]; omega, by rw [hv]; omega, by rw [hv]; omega, fun e => n5 (by rw [hv] at e; omega)⟩

set_option maxHeartbeats 4000000 in
/-- **`configure_flags`' first block is a `DMD target` step** (module docstring). -/
theorem cfA.dm (hA : P0.ArchTotal ar) (a : A) (i target : U64) {s : S} (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (hi : i ∈ H.tcbs) :
    (do
      let (s2, a2) ← smp.remote_tcb_stall st ar s a i
      let s3 ← sched.release_remove st s2 i
      let s4 ← sched.dequeue st s3 i
      let s5 ← sched.cur_sc st s4
      let b1 ← obj.Sc.Insts.CoreCmpPartialEqSc.eq s5 target
      let t ← if b1 then sched.commit_time st ar s4 a2 else ok s4
      ok (t, a2)) ⦃ r => DMD st H Cs target s r.1 ⦄ := by
  refine WP.spec_bind (WP.spec_and (K8.smp.remote_tcb_stall.blk hA s a i h)
    (smp.remote_tcb_stall.dfS hA s a i (BlkOK.bxi h))) ?_
  rintro ⟨s2, a2⟩ hh
  simp only [WP.uncurry'_pair] at hh
  obtain ⟨⟨b2, -, -, -, -⟩, -, -, -, f2, l2⟩ := hh
  have d2 : DMD st H Cs target s s2 := DMD.ofNone h h0 Y VR (K8.Foot.d (foot_noSc (Es := ∅) f2)) l2
  try simp only [uncurry_apply_pair]
  obtain ⟨⟨Q2, R2, q2⟩, hB2, -, -, hSg2⟩ := id b2
  refine WP.spec_bind (WP.spec_and (sched.release_remove.sch s2 i Q2 R2 q2 hB2 hSg2 hi)
    (K8.sched.release_remove.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s2 i q2 hi)) ?_
  rintro s3 ⟨hp3, f3⟩
  obtain ⟨b3, -, d3⟩ := qstep target b2 h0 d2.sym d2.vr hp3.1 f3
  obtain ⟨⟨Q3, R3, q3⟩, hB3, -, -, hSg3⟩ := id b3
  refine WP.spec_bind (WP.spec_and (sched.dequeue.sch s3 i Q3 R3 q3 hB3 hSg3 hi)
    (K8.sched.dequeue.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s3 i q3 hi)) ?_
  rintro s4 ⟨hp4, f4⟩
  obtain ⟨b4, -, d4⟩ := qstep target b3 h0 d3.sym d3.vr hp4.1 f4
  step with sched.cur_sc.spec as ⟨c5, _⟩
  refine WP.spec_bind (Pₘ := fun _ => True) (by unfold obj.Sc.Insts.CoreCmpPartialEqSc.eq; simp) fun b1 _ => ?_
  refine WP.spec_bind (Pₘ := fun t5 => DMD st H Cs target s4 t5) ?_
    fun t5 d5 => (WP.spec_ok _).2 (d2.trans (d3.trans (d4.trans d5)))
  split
  · obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id b4
    have hO := hX.1
    have hc : L.cscW s4 ∈ H.scs := hX.2.2.cur
    have hN' := q.nodes _ q.cur
    obtain ⟨hP, hz⟩ := hO.sc _ hc
    have cnv : layout.node.CONSUMED.val = 40 := by simp [layout.node.CONSUMED]
    have aC : Aligned (L.nodeA s4 layout.node.CONSUMED) := nodeAt_aligned hN' (by rw [cnv]; omega) (by rw [cnv])
    have oC : Outside (L.nodeA s4 layout.node.CONSUMED) (L.cscW s4) (H.scBits (L.cscW s4)) :=
      node_out_place (fun b hb hin => hO.scW _ hc b hb hin) q.omega q.cur hN' (by rw [cnv]; omega) (by rw [cnv])
    refine WP.spec_mono (sched.commit_time.fr hA a2 (hS.all _ hc).1 rfl aC oC) fun s' hw =>
      DMD.ofNSc b4 h0 d4.sym d4.vr (hw.1.mono fun b hb => ?_)
    rcases hb with (hr | e) | e
    · have hv80 := hr.1
      exact NScW.ofSC hc hP hz hr.inSC ⟨by omega, by omega, by omega, by omega, fun e => absurd e (by omega)⟩
    · rw [e]
      exact NScW.ofSCo hc hP hz (by simp [layout.sc.CONSUMED])
        ⟨by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED],
          by simp [layout.sc.CONSUMED], fun e => absurd e (by simp [layout.sc.CONSUMED])⟩
    · exact Or.inl ⟨L.cpu s4, q.cur, layout.node.CONSUMED, by rw [cnv]; omega, by rw [cnv], by rw [cnv]; omega,
        fun _ => by rw [cnv]; omega, e⟩
  · exact (WP.spec_ok _).2 (DMD.refl target b4 h0 d4.sym d4.vr)

end Fl4ProofsA64.P1.W7.R.ST
