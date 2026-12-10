import Fl4ProofsA64.P1.S1aActSched
import Fl4ProofsA64.P1.S1aActSig
import Fl4ProofsA64.P1.QueueKeeps
import Fl4ProofsA64.P1.QueueYield
import Fl4ProofsA64.P1.VcpuCheckInv

/-!
P1 (aarch64, A64-P1 Wave-26 slot 1): **`SchedAct` through `activate_thread`** (second block of the `Yield` vertical slice).

* **`SchedAct.yw`**: a `YW` footprint (the writes of `complete_yield_to`: words of `Ω`, a thread's registers and `YIELD_TO` word) keeps
  `SchedAct`: none of the five key words is in it.
* **`sched.activate_thread.schedAct`**: `complete_yield_to` (`YW`), then, for a restarted thread, `NEXT_IP := FAULT_IP` (a register write,
  `SchedAct.wrTcb`) and `set_thread_state ct RUNNING` (`sched.set_thread_state.schedAct`), the queue invariant at the middle states taken from
  `QueueKeeps` (`regW_all`, `complete_yield_to.blk`) as in `sched.activate_thread.entry`.

No premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {A : Type _} {ar : machine.Arch A}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

/-- **A `YW` footprint keeps `SchedAct`** (module docstring). -/
theorem SchedAct.yw {X : Set U64} {s s' : S} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hs : SchedAct st s) (w : WritesIn st s s' (YW T Ω)) :
    SchedAct st s' ∧ L.curW s' = L.curW s := by
  have hT := h.tcbs
  have hcT : L.curW s ∈ T := h.curT
  have hN := h.nodes _ h.cur
  have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s' (L.nodeAt s (L.cpu s) o) = L.mem s (L.nodeAt s (L.cpu s) o) := by
    intro o ho h8
    refine w.mem_eq (nodeAt_aligned hN ho h8) ?_
    rintro (hm | ⟨y, hy, K, ⟨hK | hK, hK8, e⟩⟩)
    · exact out_ne_node (h.omega _ hm) h.cur hN ho rfl
    · exact node_ne_field hN ho hy (hT y hy) (by omega) e
    · exact node_ne_field hN ho hy (hT y hy) (by omega) e
  have tf : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val = 3328 ∨ K.val = 3592) →
      L.mem s' (core.num.U64.wrapping_add (L.curW s) K) = L.mem s (core.num.U64.wrapping_add (L.curW s) K) := by
    intro K hK hK8 hK'
    refine w.mem_eq (field_aligned (hT _ hcT) hK hK8) ?_
    rintro (hm | ⟨y, hy, K', ⟨hK2 | hK2, hK28, e⟩⟩)
    · exact out_ne_field (h.omega _ hm) hcT (hT _ hcT) hK rfl
    · exact field_ne (hT _ hcT) (hT y hy) hK (by omega) (fun _ => by omega) e
    · exact field_ne (hT _ hcT) (hT y hy) hK (by omega) (fun _ => by omega) e
  have ea : L.actionW s' = L.actionW s := by
    unfold LawfulStore.actionW; rw [w.2.1, nodeAt_of_ksb w.1]; exact nd _ (by rw [act_val]; omega) (by rw [act_val])
  have ec : L.curW s' = L.curW s := by
    unfold LawfulStore.curW; rw [w.2.1, nodeAt_of_ksb w.1]; exact nd _ (by rw [curth0]; omega) (by rw [curth0])
  have ei : L.idleW s' = L.idleW s := by
    unfold LawfulStore.idleW; rw [w.2.1, nodeAt_of_ksb w.1]; exact nd _ (by rw [idle8]; omega) (by rw [idle8])
  refine ⟨hs.keep' (Or.inl ea) ec ei ?_ ?_, ec⟩
  · rw [stA_eq]; exact tf _ (by simp) (by simp) (Or.inl (by simp))
  · rw [inqA_eq]; exact tf _ (by simp) (by simp) (Or.inr (by simp))

/-- **`activate_thread` keeps `SchedAct`** (module docstring). -/
theorem sched.activate_thread.schedAct (hA : P0.ArchTotal ar) (s : S) (a : A)
    (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hs : SchedAct st s) :
    sched.activate_thread st ar s a ⦃ r => SchedAct st r.1 ⦄ := by
  have h0 := h.1.choose_spec.choose_spec
  have hT := h0.tcbs
  have hcT : L.curW s ∈ T := h0.curT
  unfold sched.activate_thread
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have ect' : ct = L.curW s := ect
  subst ect'
  step with obj.Tcb.yield_to.spec as ⟨i, ei⟩
  refine WP.spec_bind (Pₘ := fun r : S × A => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac r.1 ∧ SchedAct st r.1 ∧
      L.curW r.1 = L.curW s) ?_ ?_
  · split
    · refine WP.spec_mono (WP.spec_and (schedcontext.complete_yield_to.blk hA s a _ h (fun _ => hcT))
        (schedcontext.complete_yield_to.yw hA s a _ h (fun _ => hcT))) ?_
      rintro ⟨s1, a1⟩ ⟨⟨h1, -, n1⟩, w1⟩
      obtain ⟨hs1, ec1⟩ := SchedAct.yw h0 hs w1
      exact ⟨h1, hs1, ec1⟩
    · exact (WP.spec_ok _).2 ⟨h, hs, rfl⟩
  rintro ⟨s1, a1⟩ ⟨h1, hs1, hc1⟩
  try simp only [WP.uncurry'_pair]
  have q1 := h1.1.choose_spec.choose_spec
  step with obj.Tcb.state.spec as ⟨v, ev⟩
  split
  · step with obj.Tcb.reg.spec as ⟨pc, _⟩
    refine WP.spec_bind (obj.Tcb.set_reg.wrK s1 _ layout.reg.NEXT_IP pc (hT _ hcT)
      (by simp [layout.reg.NEXT_IP])) ?_
    rintro s2 ⟨K, hK, e2⟩
    subst e2
    have hK' : K.val < 3328 := by have : layout.reg.NEXT_IP.val < 384 := by simp [layout.reg.NEXT_IP]
                                  omega
    have hc1T : L.curW s1 ∈ T := by rw [hc1]; exact hcT
    obtain ⟨h2, -, n2⟩ := regW_all (K := K) (v := pc) h1 hcT (by omega) hK' (by omega)
    have hs2 := hs1.wrTcb (K := K) (v := pc) hT (by rw [hc1]; exact hcT) hcT (q1.nodes _ q1.cur) (by omega) (by omega)
      (by omega) (by omega)
    refine WP.spec_bind (sched.set_thread_state.schedAct _ _ sched.TS_RUNNING
      h2.1.choose_spec.choose_spec hcT hs2) ?_
    intro s3 h3
    exact (WP.spec_ok _).2 h3
  · exact (WP.spec_ok _).2 hs1

/-- **`vcpu::check` of the current thread keeps `SchedAct`**, from `vcpu.check.vck`: the `VckW` footprint keeps the current and idle words and
every `IN_QUEUES` word of the thread (`VckW.frames`), the action is kept or becomes `1`, and the `STATE` word is kept or becomes
`RUNNING` from a runnable state. Same premises `hbuf` [P] / `hpw` [P] as `vcpu.check.vck`. -/
theorem vcpu.check.schedAct {U : Set U64} (hA : P0.ArchTotal ar) (hNt : ∀ n ∈ Nt, H n = some .ntfn) (s : S) (a : A)
    (h : EntryInv st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hU : ∀ b ∈ U, UsrW st T Cs H Sg Scs Z s b)
    (hbuf : RunBuf st U s (L.curW s))
    (hpw : L.mem s (runVcpuA (L.curW s)) ≠ 0#u64 →
      core.num.U64.wrapping_add (L.mem s (runVcpuA (L.curW s))) vcpu.RUN_CALLER ∈ U) (hs : SchedAct st s) :
    vcpu.check st ar s a (L.curW s) ⦃ s' _ => SchedAct st s' ⦄ := by
  refine WP.spec_mono (vcpu.check.vck hA hNt s a h hU hbuf hpw) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨-, w, ha, hst, -⟩ := hh
  have hq := h.1.choose_spec.choose_spec
  have hcT : L.curW s ∈ T := hq.curT
  obtain ⟨-, ec, -, ei, fld, -⟩ := VckW.frames hq hcT w
  intro h0 hn
  rcases ha with ha | ha
  · rw [ei, ec] at hn
    obtain ⟨hr, hq0, hr0⟩ := hs (ha ▸ h0) hn
    rw [ec, inqA_eq, fld _ hcT 3592#u64 (by simp) (by simp) (fun _ => Or.inr ⟨by simp, by simp⟩), ← inqA_eq]
    refine ⟨?_, hq0, hr0⟩
    rcases hst with e | ⟨-, e⟩
    · rw [e]; exact hr
    · rw [e]; exact Or.inl rfl
  · rw [ha, choose_val] at h0; exact absurd h0 (by decide)

/-- **`schedule` then `activate_thread` (the first two steps of `syscall::finish`) keep `SchedAct`**: `schedule.schedAct` with
`schedule.inv` (for the `BlkOK` that `activate_thread.schedAct` needs at the middle state). Premise `hawk` [S] as in `schedule.schedAct`. -/
theorem sched.schedule_activate.schedAct (hA : P0.ArchTotal ar) (s : S) (a : A)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SCsOK st T Ω Sg Scs Z Ac s)
    (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hfire : timer.fire st ar s a ⦃ s1 _ => Good st T Cs Ω H Sg Rp Scs Nt Z Ac s1 ⦄)
    (hsa : SchedAct st s) (hawk : SchedAct st s → sched.awaken st ar s a ⦃ s' _ => SchedAct st s' ⦄) :
    (sched.schedule st ar s a >>= fun r => sched.activate_thread st ar r.1 r.2) ⦃ r => SchedAct st r.1 ⦄ := by
  refine WP.spec_bind (WP.spec_and (sched.schedule.inv hA s a Q R h hB hS hX hfire)
    (sched.schedule.schedAct hA s a Q R h hB hS hX hfire hsa hawk)) ?_
  rintro ⟨s1, a1⟩ hh
  simp only [WP.uncurry'_pair] at hh
  obtain ⟨⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, -⟩, hsa1⟩ := hh
  exact sched.activate_thread.schedAct hA s1 a1 ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hS1.sg⟩ hsa1

end

end Fl4ProofsA64.P1
