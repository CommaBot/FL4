import Fl4ProofsA64.P1.S1aKsbD
import Fl4ProofsA64.P1.S1aActRv
import Fl4ProofsA64.P1.FastSched

/-!
P1 (aarch64, Wave 33 slot 4, fault line 1): **`finish` keeps every thread's `STATE` word when nothing is waiting to be resumed.**

After a fault with no handler the faulting thread is `TS_INACTIVE` and the scheduler action is `ChooseNew`, so `finish` takes the choose-a-thread branch of `schedule`.
`finish` writes a `STATE` word only to turn a `Restart` thread (`activate_thread`) or a `RunningVM` one (`vcpu::check`) into `Running`, and `timer::fire` only through a due timeout.

* **`sched.activate_thread.keepSt`**: with no thread in `TS_RESTART`, every `STATE` word is kept.
* **`syscall.finish.keepSt`**: with no thread in `TS_RESTART` or `TS_RUNNING_VM` and no timeout set (`TIMER_MIN = 0`), every `STATE` word is kept by the whole `finish`.

Premises: [P] `P0.ArchTotal`; the chain with `DelIn` and [J] `RunVcpuInv` at the start. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

/-- `spec_exists_dut` at any universe. -/
theorem fault_spec_exists.{u} {α : Type u} {m : Result α} {P : α → Prop} (h : m ⦃ r => P r ⦄) :
    ∃ v, m = ok v ∧ P v := by
  revert h; cases m <;> simp [WP.spec_vis, WP.spec_div, WP.spec_ok]

/-- **`activate_thread` with no thread in `TS_RESTART` keeps every `STATE` word** (and the current thread). -/
theorem sched.activate_thread.keepSt (hA : P0.ArchTotal ar) {s : S} (a : A) (h : BK s)
    (hst : ∀ y ∈ H.tcbs, L.mem s (stA y) ≠ sched.TS_RESTART) :
    sched.activate_thread st ar s a ⦃ s' _ =>
      (∀ y ∈ H.tcbs, L.mem s' (stA y) = L.mem s (stA y)) ∧ L.curW s' = L.curW s ∧ BK s' ⦄ := by
  have q := h.1.choose_spec.choose_spec
  have hct : L.curW s ∈ H.tcbs := q.curT
  unfold sched.activate_thread
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  step with obj.Tcb.yield_to.spec as ⟨i, ei⟩
  refine WP.spec_bind (Pₘ := fun r : S × A =>
    (∀ y ∈ H.tcbs, L.mem r.1 (stA y) = L.mem s (stA y)) ∧ L.curW r.1 = L.curW s ∧ BK r.1) ?_ ?_
  · split
    · refine WP.spec_mono (WP.spec_and (schedcontext.complete_yield_to.blk hA s a _ h (fun _ => hct))
        (schedcontext.complete_yield_to.cs hA s a _ h (fun _ => hct))) ?_
      rintro ⟨s1, a1⟩ ⟨⟨h1, -, n1⟩, w1⟩
      refine ⟨fun y hy => ?_, n1.2.2, h1⟩
      have hy' := q.tcbs y hy
      have al : Aligned (stA y) := by rw [stA_eq]; exact field_aligned hy' (by simp) (by simp)
      refine WritesIn.mem_eq (show WritesIn st s s1 (CSW H.tcbs H.omega) from w1) al ?_
      rintro (inΩ | ⟨y', hy1, k, hk, -, -, -, ne, eq⟩)
      · rw [stA_eq] at inΩ
        exact out_ne_field (q.omega _ inΩ) hy hy' (by simp : (3328#u64 : U64).val < 4096) rfl
      · rw [stA_eq] at eq
        exact field_ne hy' (q.tcbs y' hy1) (by simp) hk (fun _ e => ne (by simpa using e.symm)) eq
    · exact (WP.spec_ok _).2 ⟨fun _ _ => rfl, rfl, h⟩
  rintro ⟨s1, a1⟩ ⟨keep, cur, h1⟩
  step with obj.Tcb.state.spec as ⟨i2, ei2⟩
  have ne : i2 ≠ sched.TS_RESTART := by rw [ei2, keep _ hct]; exact hst _ hct
  rw [ite_eq_right ne]
  exact (WP.spec_ok _).2 ⟨keep, cur, h1⟩

set_option maxHeartbeats 8000000 in
/-- **`finish` keeps every `STATE` word when no thread is to be resumed and no timeout is set** (module docstring). -/
theorem syscall.finish.keepSt (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s) (hRV : RunVcpuInv st H.tcbs s)
    (noTimer : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) = 0#u64)
    (hst : ∀ y ∈ H.tcbs, L.mem s (stA y) ≠ sched.TS_RESTART ∧ L.mem s (stA y) ≠ sched.TS_RUNNING_VM) :
    syscall.finish st ar s a ⦃ s' _ => ∀ y ∈ H.tcbs, L.mem s' (stA y) = L.mem s (stA y) ⦄ := by
  have h := D.ch.blk
  obtain ⟨⟨Q, Rq, q⟩, hB, hX, hS, hSg⟩ := id h
  have fire : timer.fire st ar s a = ok (s, a) := timer_fire_none ar s a (Or.inl noTimer)
  obtain ⟨s2, e2, released, -⟩ := fault_spec_exists (sched.awaken_loop.sch s layout.WALK_FUEL Q Rq q hB hSg)
  have awake : sched.awaken st ar s a = ok (s2, a) := by
    unfold sched.awaken
    rw [fire]
    simp only [bind_ok, uncurry_apply_pair, e2]
  unfold syscall.finish
  refine WP.spec_bind (WP.spec_and (sched.schedule.midF hA s a Q Rq q hB hS hX
    (by rw [fire]; exact (WP.spec_ok _).2 ⟨⟨Q, Rq, q⟩, hB, hS, hX⟩)) (sched.schedule.chainDK hA a D hRV)) ?_
  rintro ⟨s3, a3⟩ ⟨mid, chain⟩
  try simp only [WP.uncurry'_pair] at mid chain ⊢
  obtain ⟨-, -, -, -, -, -, -, -, s1, a1, aw, states⟩ := mid
  obtain ⟨_, -, D3, -⟩ := chain
  have same : s1 = s2 := (Prod.mk.inj (ok_inj_ff (aw.symm.trans awake))).1
  have k3 : ∀ y ∈ H.tcbs, L.mem s3 (stA y) = L.mem s (stA y) := fun y hy => by
    rw [states y hy, same]
    exact released.fr.st y hy
  refine WP.spec_bind (sched.activate_thread.keepSt hA a3 D3.ch.blk
    (fun y hy => by rw [k3 y hy]; exact (hst y hy).1)) ?_
  rintro ⟨s4, a4⟩ ⟨k4, -, h4⟩
  step with sched.cur_thread.spec as ⟨t, et⟩
  have e : t = L.curW s4 := et
  subst e
  have hct : L.curW s4 ∈ H.tcbs := h4.1.choose_spec.choose_spec.curT
  unfold vcpu.check
  step with obj.Tcb.state.spec as ⟨i, ei⟩
  have ne : (i != sched.TS_RUNNING_VM) = true := by
    have : i ≠ sched.TS_RUNNING_VM := by rw [ei, k4 _ hct, k3 _ hct]; exact (hst _ hct).2
    simpa using this
  rw [ite_eq_left ne]
  exact (WP.spec_ok _).2 fun y hy => (k4 y hy).trans (k3 y hy)

end Fl4ProofsA64.P1.W7.R.ST
