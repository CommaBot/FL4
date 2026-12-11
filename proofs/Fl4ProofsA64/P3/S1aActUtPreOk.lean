import Fl4ProofsA64.P1.QueueDecUt
import Fl4ProofsA64.P1.QueueUtRetype
import Fl4ProofsA64.P1.S1aActUtReset0

/-!
P3 (aarch64, Wave 36 slot 1): **the Untyped Retype decode succeeds, from the words** (`untyped.retype.ok_nr`, `untyped.decode.okNR`; step P2 of the `Pre` form).

`untyped.retype` without a reset (`reset = false`) has no error leaf: it ends `ok (Ok (), s3, a2)`. `untyped.decode.okNR` is the success counterpart of `untyped.decode.decG` (`QueueDecUt`): given the values the decode reads
(its six message arguments, the first extra slot, the current thread) and the checks it makes (`retype_size`, `retype_dest`, `ensure_empty_slots`, a source `Untyped` with a CDT child, so no reset, the window fits, the aligned base)
the decode returns `Ok`, ending in the retype's state. No spec-side state: every premise is a word of the entry state (the `Msg_k` / `Tgt_k` of a step).

Premises: [P] `P0.ArchTotal`. No [S]/[J]/[W]/[V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}

theorem shl_and63g (y x : U64) : (y <<< (x &&& 63#u64) : Result U64) ⦃ _ => True ⦄ := by
  p0_auto

/-- **`untyped.retype` without a reset returns `Ok`.** -/
theorem untyped.retype.ok_nr (hA : P0.ArchTotal ar) (s : S) (a : A) (slot base nt us dest off len : U64) (dev : Bool) :
    untyped.retype st ar s a slot false base nt us dest off len dev ⦃ r _ _ => r = core.result.Result.Ok () ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold untyped.retype
  simp only [Bool.false_eq_true, ↓reduceIte]
  have fin : ∀ s1 : S, (do
      let (s3, a2) ← objects.create_new_objects st ar s1 a nt slot dest off len base us dev
      ok (core.result.Result.Ok (), s3, a2) : Result ((core.result.Result Unit error.Exc) × S × A)) ⦃ r _ _ => r = core.result.Result.Ok () ⦄ := fun s1 =>
    WP.spec_bind (P0.objects.create_new_objects.p0 st ar s1 a nt slot dest off len base us dev hS hA) fun r _ =>
      (WP.spec_ok _).2 rfl
  refine WP.spec_bind (P0.objects.object_size.p0 nt us) fun o _ => ?_
  simp only [lift, bind_ok]
  refine WP.spec_bind (shl_and63g len _) fun total _ => ?_
  refine WP.spec_bind (P0.obj.Slot.cap.p0 st slot s hS) fun c _ => ?_
  cases c <;> first
    | (simp only [bind_ok]; exact fin s)
    | (simp only [bind_ok, lift]
       exact WP.spec_bind (P0.obj.Slot.set_cap.p0 st slot s _ hS) fun s1 _ => fin s1)

/-- **`untyped.decode` of a RAM Untyped source with a CDT child (no reset) succeeds**, given the values it reads and the checks it makes (module docstring). The conclusion names the state after the restart `s2`
and the retype's result: the decode returns the retype's `Ok`. -/
theorem untyped.decode.okNR (hA : P0.ArchTotal ar) {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot ptr sb fi : U64} (a : A) (lbl len buf : U64)
    (hlbl : lbl = fl4_abi.label.UntypedRetype) (hlen : ¬ len < 6#u64)
    {x : U64} (hx : Array.index_usize extra 0#usize = ok x) (hx0 : x ≠ 0#u64)
    {ct : U64} (hct : sched.cur_thread st s = ok ct)
    {nt us idx dep off win : U64}
    (h0 : msg.syscall_arg st s ct buf 0#u64 = ok nt) (h1 : msg.syscall_arg st s ct buf 1#u64 = ok us)
    (h2 : msg.syscall_arg st s ct buf 2#u64 = ok idx) (h3 : msg.syscall_arg st s ct buf 3#u64 = ok dep)
    (h4 : msg.syscall_arg st s ct buf 4#u64 = ok off) (h5 : msg.syscall_arg st s ct buf 5#u64 = ok win)
    (hnv : nt ≠ fl4_abi.consts.object.ArmVcpu) (hns : nt ≠ fl4_abi.consts.object.ArmStage2VSpace)
    {val : U64} (ers : untyped.retype_size nt us = ok (core.result.Result.Ok val)) (hv64 : val.val < 64)
    {dest : U64} (erd : untyped.retype_dest st s x idx dep off win = ok (core.result.Result.Ok dest))
    (ere : untyped.ensure_empty_slots st s dest off (core.num.U64.wrapping_add off win) = ok (core.result.Result.Ok ()))
    {e : error.Exc} (ern : cdt.ensure_no_children st s slot = ok (core.result.Result.Err e))
    {i2 i4 : U64} (e2 : (1#u64 <<< (sb &&& 63#u64) : Result U64) = ok i2)
    (e4 : (core.num.U64.wrapping_sub i2 fi >>> (val &&& 63#u64) : Result U64) = ok i4) (hwin : win.val ≤ i4.val)
    {al : U64} (eal : untyped.align_up (core.num.U64.wrapping_add ptr fi) val = ok al) :
    ∃ (s2 : S) (q : S) (a' : A), sched.set_thread_state st s ct sched.TS_RESTART = ok s2 ∧
      untyped.retype st ar s2 a slot false al nt us dest off win false = ok (core.result.Result.Ok (), q, a') ∧
      untyped.decode st ar s a lbl len slot (.Untyped ptr sb fi false) buf extra = ok (core.result.Result.Ok (), q, a') := by
  have hS : P0.StoreTotal st := L.total
  obtain ⟨s2, hst, -⟩ := spec_exists_u (P0.sched.set_thread_state.p0 st s ct sched.TS_RESTART hS)
  obtain ⟨⟨r, q, a'⟩, hrt, hr⟩ := spec_exists_u (untyped.retype.ok_nr (st := st) hA s2 a slot al nt us dest off win false)
  subst hr
  refine ⟨s2, q, a', hst, hrt, ?_⟩
  unfold untyped.decode
  subst hlbl
  rw [if_neg (by simp)]
  rw [if_neg hlen]
  rw [hx]
  simp only [obj.Slot.is_null, bind_ok]
  rw [if_neg (by simpa using hx0)]
  rw [hct]
  simp only [bind_ok]
  rw [h0, h1, h2, h3, h4, h5]
  simp only [bind_ok]
  rw [if_neg hnv, if_neg hns]
  rw [ers]
  simp only [irq_branch_ok, bind_ok]
  rw [erd]
  simp only [irq_branch_ok, bind_ok, lift]
  rw [ere]
  simp only [irq_branch_ok, bind_ok, untyped.as_untyped]
  rw [ern]
  simp only [bind_ok, uncurry_apply_pair, lift]
  rw [e2]
  simp only [bind_ok, lift]
  rw [e4]
  simp only [bind_ok]
  have h64 : (64#u64 : U64).val = 64 := rfl
  rw [if_neg (by rw [UScalar.lt_equiv]; omega)]
  rw [if_neg (by rw [ge_iff_le, UScalar.le_equiv]; omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [eal]
  simp only [bind_ok]
  rw [hst]
  simp only [bind_ok]
  exact hrt

/-- **`untyped.decode` of a free-index-0 RAM Untyped source (the reset is a no-op) succeeds**, given the values it reads and the checks it makes (module docstring). The conclusion names the state after the restart `s2`
and the retype's result: the decode returns the retype's `Ok`. -/
theorem untyped.decode.okR0 (hA : P0.ArchTotal ar) {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot ptr sb : U64} (a : A) (lbl len buf : U64)
    (hlbl : lbl = fl4_abi.label.UntypedRetype) (hlen : ¬ len < 6#u64)
    {x : U64} (hx : Array.index_usize extra 0#usize = ok x) (hx0 : x ≠ 0#u64)
    {ct : U64} (hct : sched.cur_thread st s = ok ct)
    {nt us idx dep off win : U64}
    (h0 : msg.syscall_arg st s ct buf 0#u64 = ok nt) (h1 : msg.syscall_arg st s ct buf 1#u64 = ok us)
    (h2 : msg.syscall_arg st s ct buf 2#u64 = ok idx) (h3 : msg.syscall_arg st s ct buf 3#u64 = ok dep)
    (h4 : msg.syscall_arg st s ct buf 4#u64 = ok off) (h5 : msg.syscall_arg st s ct buf 5#u64 = ok win)
    (hnv : nt ≠ fl4_abi.consts.object.ArmVcpu) (hns : nt ≠ fl4_abi.consts.object.ArmStage2VSpace)
    {val : U64} (ers : untyped.retype_size nt us = ok (core.result.Result.Ok val)) (hv64 : val.val < 64)
    {dest : U64} (erd : untyped.retype_dest st s x idx dep off win = ok (core.result.Result.Ok dest))
    (ere : untyped.ensure_empty_slots st s dest off (core.num.U64.wrapping_add off win) = ok (core.result.Result.Ok ()))
    {v : Unit} (ern : cdt.ensure_no_children st s slot = ok (core.result.Result.Ok v))
    {i2 i4 : U64} (e2 : (1#u64 <<< (sb &&& 63#u64) : Result U64) = ok i2)
    (e4 : (core.num.U64.wrapping_sub i2 0#u64 >>> (val &&& 63#u64) : Result U64) = ok i4) (hwin : win.val ≤ i4.val)
    {al : U64} (eal : untyped.align_up (core.num.U64.wrapping_add ptr 0#u64) val = ok al)
    {s2 : S} (hst : sched.set_thread_state st s ct sched.TS_RESTART = ok s2)
    (hc : obj.Slot.cap st slot s2 = ok (.Untyped ptr sb 0#u64 false)) :
    ∃ (q : S) (a' : A), untyped.retype st ar s2 a slot false al nt us dest off win false = ok (core.result.Result.Ok (), q, a') ∧
      untyped.decode st ar s a lbl len slot (.Untyped ptr sb 0#u64 false) buf extra = ok (core.result.Result.Ok (), q, a') := by
  have hS : P0.StoreTotal st := L.total
  obtain ⟨⟨r, q, a'⟩, hrt, hr⟩ := spec_exists_u (untyped.retype.ok_nr (st := st) hA s2 a slot al nt us dest off win false)
  subst hr
  refine ⟨q, a', hrt, ?_⟩  -- audit:anon-ok existential tuple (q, a', run, goal), not a record
  unfold untyped.decode
  subst hlbl
  rw [if_neg (by simp)]
  rw [if_neg hlen]
  rw [hx]
  simp only [obj.Slot.is_null, bind_ok]
  rw [if_neg (by simpa using hx0)]
  rw [hct]
  simp only [bind_ok]
  rw [h0, h1, h2, h3, h4, h5]
  simp only [bind_ok]
  rw [if_neg hnv, if_neg hns]
  rw [ers]
  simp only [irq_branch_ok, bind_ok]
  rw [erd]
  simp only [irq_branch_ok, bind_ok, lift]
  rw [ere]
  simp only [irq_branch_ok, bind_ok, untyped.as_untyped]
  rw [ern]
  simp only [bind_ok, uncurry_apply_pair, lift]
  rw [e2]
  simp only [bind_ok, lift]
  rw [e4]
  simp only [bind_ok]
  have h64 : (64#u64 : U64).val = 64 := rfl
  rw [if_neg (by rw [UScalar.lt_equiv]; omega)]
  rw [if_neg (by rw [ge_iff_le, UScalar.le_equiv]; omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [eal]
  simp only [bind_ok]
  rw [hst]
  simp only [bind_ok]
  rw [untyped.retype.reset0 st ar s2 a slot hc]
  exact hrt


end

end Fl4ProofsA64.P1.W7.R.ST
