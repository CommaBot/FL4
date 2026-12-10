import Fl4ProofsA64.P1.S1aActArm
/-!
P1 (aarch64, A64-P1 Wave-28 slot 2): **`SchedAct` through the Domain cap's `decode_invocation` arm**.

* **`obj.ks_set.schedAct`**, **`sched.set_dom_sched.schedAct`**: a state-block word is in `Ω`, outside every TCB and node
  (`SchedAct.wrOut`).
* **`domain.decode.schedAct`** / **`syscall.decode_invocation.domainAct`**: every arm of `domain::decode` keeps `SchedAct`: SetSet
  (the stall, the restart, `set_domain.schedAct`), ScheduleConfigure (the restart, `set_dom_sched`), ScheduleSetStart (the
  restart, three state-block words, `reschedule_required`), and the error leaves (no write).

Premises: `DecPre` (as `domain.decode.dfK`) and `SchedAct s`. No new `[J]`/`[P]`/`[W]`/`[S]` premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1.W7.R.ST

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac U : Set U64}
variable {T Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat}
variable {A : Type _} {ar : machine.Arch A}

/-- **A state-block word write keeps `BlkOK` and `SchedAct`.** -/
theorem obj.ks_set.schedAct (s : S) (o v : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (ho : o.val < 223488)
    (h8 : o.val % 8 = 0) (hs : SchedAct st s) :
    obj.ks_set st s o v ⦃ s' => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ SchedAct st s' ⦄ := by
  refine WP.spec_mono (WP.spec_and (obj.ks_set.blk s o v h ho h8) (obj.ks_set.spec s o v)) ?_
  rintro s' ⟨⟨h', -⟩, e⟩
  subst e
  have q := h.1.choose_spec.choose_spec
  exact ⟨h', hs.wrOut q.tcbs q.curT (q.nodes _ q.cur) q.cur (q.omega _ (h.2.2.2.2.ksΩ o ho h8))⟩

/-- **`set_dom_sched` at index 0 keeps `SchedAct`.** -/
theorem sched.set_dom_sched.schedAct (s : S) (i d du : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hi : i.val < 1) (hs : SchedAct st s) :
    sched.set_dom_sched st s i d du ⦃ s' => SchedAct st s' ⦄ := by
  have hi0 : i = 0#u64 := UScalar.eq_of_val_eq (by simp; omega)
  subst hi0
  unfold sched.set_dom_sched layout.ks.DOM_SCHEDULE
  simp only [lift, bind_ok, layout.WORD]
  step as ⟨w, hw⟩
  have o1 : (core.num.U64.wrapping_add w (core.num.U64.wrapping_mul 0#u64 16#u64)).val = 192 := by
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits, hw]
  have o2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add w (core.num.U64.wrapping_mul 0#u64 16#u64))
      8#u64).val = 200 := by
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits, hw]
  refine WP.spec_bind (obj.ks_set.schedAct s _ d h (by rw [o1]; omega) (by rw [o1]) hs) fun s1 ⟨b1, hs1⟩ => ?_
  exact WP.spec_mono (obj.ks_set.schedAct s1 _ du b1 (by rw [o2]; omega) (by rw [o2]) hs1) fun s2 ⟨_, h2⟩ => h2

set_option maxHeartbeats 4000000 in
/-- **`domain::decode` keeps `SchedAct`** (every arm; the shape of `domain.decode.dfK`). -/
theorem domain.decode.schedAct (hA : P0.ArchTotal ar) (s : S) (a : A) (lbl len buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .Domain extra)
    (hs : SchedAct st s) :
    domain.decode st ar s a lbl len buf extra ⦃ r => SchedAct st r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have h := D.bxi
  have hct : L.curW s ∈ H.tcbs := h.1.choose_spec.choose_spec.curT
  have R0 : SchedAct st s := hs
  have Er : ∀ e : error.SysError, (ok ((core.result.Result.Err (error.Exc.Sys e) : core.result.Result Unit error.Exc),
      s, a) : Result _) ⦃ r => SchedAct st r.2.1 ⦄ := fun _ => (WP.spec_ok _).2 hs
  have RS : sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s2 =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 ∧ SchedAct st s2 ⦄ := by
    obtain ⟨Q0, R1, q0⟩ := h.1
    exact WP.spec_mono (WP.spec_and (sched.set_thread_state.dfR s (L.curW s) h.blk hct D.run)
      (sched.set_thread_state.schedAct s (L.curW s) sched.TS_RESTART q0 hct hs)) fun _ ⟨⟨h2, _, _⟩, hs2⟩ => ⟨h2, hs2⟩
  unfold domain.decode
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  clear ect
  simp only [error.illegal, error.truncated, error.invalid_arg, error.range, bind_ok]
  by_cases hl1 : lbl = fl4_abi.label.DomainSetSet
  · have hl0 : (0#usize).val < extra.val.length := by rw [extra.property]; simp
    rw [if_pos hl1]
    split <;> [exact Er _; refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun dom _ => ?_]
    split <;> [exact Er _; refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra 0#usize hl0) fun sl hsl => ?_]
    simp only [obj.Slot.is_null, bind_ok]
    split <;> [exact Er _; rename_i h0]
    refine WP.spec_bind (D.extra s (WritesIn.refl _ _) sl (hsl ▸ List.getElem_mem hl0) (by simpa using h0))
      fun c hc => ?_
    cases c <;> first | exact Er _ | skip
    rename_i ptr
    have hpT : ptr ∈ H.tcbs := hc.2.1 ptr rfl
    dsimp only
    refine WP.spec_bind (smp.remote_tcb_stall.schedAct hA s a ptr h hs) ?_
    rintro ⟨s1, a1⟩ ⟨hs1, h1, ec1, es1⟩
    try simp only [WP.uncurry'_pair]
    have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by rw [es1]; exact D.run
    obtain ⟨Q1, R1, q1⟩ := h1.1
    refine WP.spec_bind (WP.spec_and (sched.set_thread_state.dfR s1 (L.curW s) h1.blk hct run1)
      (sched.set_thread_state.schedAct s1 (L.curW s) sched.TS_RESTART q1 hct hs1)) fun s2 ⟨⟨h2, _, _⟩, hs2⟩ => ?_
    exact WP.spec_bind (sched.set_domain.schedAct s2 ptr dom h2 hpT hs2) fun s3 hs3 => (WP.spec_ok _).2 hs3
  rw [if_neg hl1]
  have CF : ∀ index dom du : U64, index.val < 1 → (do
      let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
      let s2 ← sched.set_dom_sched st s1 index dom du
      ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s2, a)) ⦃ r =>
        SchedAct st r.2.1 ⦄ := fun index dom du hi =>
    WP.spec_bind RS fun s2 ⟨h2, hs2⟩ =>
      WP.spec_bind (sched.set_dom_sched.schedAct s2 index dom du h2 hi hs2) fun s3 hs3 =>
        (WP.spec_ok _).2 hs3
  by_cases hl2 : lbl = fl4_abi.label.DomainScheduleConfigure
  · rw [if_pos hl2]
    split
    · exact Er _
    refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun index _ => ?_
    refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun dom _ => ?_
    refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun du _ => ?_
    simp only [layout.NUM_DOMAIN_SCHEDULES, fl4_abi.config.NUM_DOMAIN_SCHEDULES]
    step as ⟨i, hi⟩
    split
    · step*
      all_goals first | exact Er _ | exact (WP.spec_ok _).2 R0
    rename_i hix
    have hix' : index.val < 1 := by simp at hix hi; omega
    split
    · step as ⟨i1, _⟩
      exact R0
    unfold domain.MAX_DURATION
    step as ⟨m1, _⟩
    step as ⟨m2, _⟩
    repeat' first
      | exact Er _
      | exact (WP.spec_ok _).2 R0
      | exact CF _ _ _ hix'
      | refine WP.spec_bind (P0.obj.ks_get.p0 st s _ hS) fun _ _ => ?_
      | split
      | step
  rw [if_neg hl2]
  by_cases hl3 : lbl = fl4_abi.label.DomainScheduleSetStart
  · rw [if_pos hl3]
    split
    · exact Er _
    refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun index _ => ?_
    simp only [layout.NUM_DOMAIN_SCHEDULES, fl4_abi.config.NUM_DOMAIN_SCHEDULES]
    split
    · step as ⟨i, _⟩
      exact R0
    refine WP.spec_bind (sched.dom_sched_duration.spec s index) fun i _ => ?_
    split
    · exact Er _
    refine WP.spec_bind RS fun s2 ⟨h2, hs2⟩ => ?_
    refine WP.spec_bind (obj.ks_set.schedAct s2 _ index h2 (by simp [layout.ks.DOM_SCHED_START])
      (by simp [layout.ks.DOM_SCHED_START]) hs2) fun s3 ⟨h3, hs3⟩ => ?_
    refine WP.spec_bind (obj.ks_set.schedAct s3 _ 0#u64 h3 (by simp [layout.ks.DOMAIN_TIME])
      (by simp [layout.ks.DOMAIN_TIME]) hs3) fun s4 ⟨h4, hs4⟩ => ?_
    step as ⟨i1, _⟩
    refine WP.spec_bind (obj.ks_set.schedAct s4 _ i1 h4 (by simp [layout.ks.DOM_SCHED_IDX])
      (by simp [layout.ks.DOM_SCHED_IDX]) hs4) fun s5 ⟨h5, hs5⟩ => ?_
    obtain ⟨Q5, R5, q5⟩ := h5.1
    refine WP.spec_bind (sched.reschedule_required.schedAct s5 Q5 R5 q5 h5.2.1 h5.2.2.2.2) fun s6 hs6 => ?_
    exact (WP.spec_ok _).2 hs6
  rw [if_neg hl3]
  exact Er _

/-- **The Domain cap's arm of `decode_invocation` keeps `SchedAct`.** -/
theorem syscall.decode_invocation.domainAct (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .Domain extra)
    (hs : SchedAct st s) (a : A) (lbl len slot : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .Domain blk call don fp buf extra ⦃ r s' _ =>
      SchedAct st s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · exact (WP.spec_ok _).mpr hs
  · exact WP.spec_mono (domain.decode.schedAct hA s a lbl len buf extra D hs) fun r d => by
      obtain ⟨r, s', a'⟩ := r
      exact d

end
end Fl4ProofsA64.P1
