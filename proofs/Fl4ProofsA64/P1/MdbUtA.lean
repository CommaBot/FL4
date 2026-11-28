/-
P1 (aarch64, gen 66): **the untyped decode's `UtArgs` equations** (ruling of 2026-11-28 08:54Z, item 2) — case
hypotheses of gen 64's `untyped.retype.stZFU` discharged from the decode's own checks (QueueDecUt's `UtArgs`), and
`hnb` (the current thread not blocked, l4v `ct_active`) from the decode's entry fact.

* **`untyped.ensure_empty_slots.null`**: `ensure_empty_slots dest lo hi = Ok ()` (untyped.rs:208–216, a loop of
  `cdt.ensure_empty_slot`) ⇒ every slot `slotIdx dest k`, `lo ≤ k < hi`, is null (loop invariant over
  `loop.spec_decr_nat`); **`UtArgs.hdn`**: hence the retype window `djA dest off j`, `j < win`, is null (the window
  does not wrap: `off + win ≤ 2 ^ radix`, radix < 64, MdbCovU's `retype_dest.cnode`). x86 analogue: P3
  `ensure_empty_slots_eq` (over the spec relation, not ported: this is the memory-side form).
* **`untyped.retype_size.okA`**: `retype_size nt us = Ok val` (untyped.rs:170–181) ⇒ `nt < 15`, `us < 64` and
  `val = zA nt us` (`object_size_eqA`); with `UtArgs`'s `val < 64` these are `stZFU`'s `hn`, `hus`, `hz`.
* **`untyped.retype.stZFA`**: `stZFU` without `hn`, `hz`, `hus`, `hdn` and `hnb`, the last from
  `Runnable` of the current thread's state (`runnable_ok`); **`untyped.retype.stZFP`**: the same with that fact
  read off the decode's precondition `DecPre.run` (seL4: invocations run from a running thread).

Still case hypotheses (owed): the alignment / free-index / window arithmetic (`hal`, `hfi`, `hA0`, `hAw`, `hinj`,
`hcan`: `align_up` and the window check of `UtArgs`), the device kinds (`hdev`: `is_frame_type`), the heap growth
(`hH'`, `hHH'`, `hHn`).

(gen 70) `stZFA`'s `hHn` is asked for a RAM retype only (`dev = false →`, as MdbFrU's `stZFU`).

No named premise; new theorems only.
-/
import Fl4ProofsA64.P1.MdbFrU
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {Sg : Set U64}
variable {H : Heap} {Cs Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-- The loop of `ensure_empty_slots`: from `i`, with every slot in `[lo, i)` null so far, an `Ok` result leaves
every slot in `[lo, hi)` null. -/
theorem untyped.ensure_empty_slots_loop.null (s : S) (cnode hi lo : U64) (r : core.result.Result Unit error.Exc)
    (i : U64) (hlo : lo.val ≤ i.val)
    (hr : r = .Ok () → ∀ k : U64, lo.val ≤ k.val → k.val < i.val → capA st s (slotIdx cnode k) = .Null) :
    untyped.ensure_empty_slots_loop st s cnode hi r i ⦃ r' => r' = .Ok () →
      ∀ k : U64, lo.val ≤ k.val → k.val < hi.val → capA st s (slotIdx cnode k) = .Null ⦄ := by
  unfold untyped.ensure_empty_slots_loop
  apply loop.spec_decr_nat (measure := fun x : core.result.Result Unit error.Exc × U64 => hi.val - x.2.val)
    (inv := fun x : core.result.Result Unit error.Exc × U64 => lo.val ≤ x.2.val ∧
      (x.1 = .Ok () → ∀ k : U64, lo.val ≤ k.val → k.val < x.2.val → capA st s (slotIdx cnode k) = .Null))
  · rintro ⟨r1, i1⟩ ⟨w1, w2⟩
    dsimp only at w1 w2 ⊢
    unfold untyped.ensure_empty_slots_loop.body
    by_cases hlt : i1 < hi
    · rw [if_pos hlt]
      have hlt' : i1.val < hi.val := hlt
      cases r1 with
      | Ok u =>
        simp only [core.result.Result.is_ok, bind_ok, ↓reduceIte]
        refine WP.spec_bind (slot_index_in cnode i1) fun e he => ?_
        subst he
        unfold cdt.ensure_empty_slot
        rw [capA_eq, bind_ok]
        by_cases hn : capA st s (slotIdx cnode i1) = .Null
        · rw [hn, is_null_t, bind_ok, if_pos rfl, bind_ok]
          step as ⟨i2, hi2⟩
          have hi2' : i2.val = i1.val + 1 := by scalar_tac
          try rw [WP.spec_ok]
          refine ⟨by omega, fun _ k hk1 hk2 => ?_, by omega⟩
          by_cases hk : k.val < i1.val
          · exact w2 rfl k hk1 hk
          · have : k = i1 := UScalar.eq_of_val_eq (by omega)
            rw [this]; exact hn
        · rw [is_null_f hn, bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          step as ⟨i2, hi2⟩
          have hi2' : i2.val = i1.val + 1 := by scalar_tac
          have h1 : lo.val ≤ i2.val := by omega
          have h2 : hi.val - i2.val < hi.val - i1.val := by omega
          try rw [WP.spec_ok]
          exact ⟨h1, fun e => (by cases e), h2⟩
      | Err e =>
        simp only [core.result.Result.is_ok, bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro e'; cases e'
    · rw [if_neg hlt, WP.spec_ok]
      intro e k hk1 hk2
      exact w2 e k hk1 (by have : ¬ i1.val < hi.val := hlt; omega)
  · exact ⟨hlo, hr⟩

/-- **`ensure_empty_slots` answering `Ok` empties its range** (module docstring). -/
theorem untyped.ensure_empty_slots.null {s : S} {cnode lo hi : U64}
    (h : untyped.ensure_empty_slots st s cnode lo hi = ok (.Ok ())) :
    ∀ k : U64, lo.val ≤ k.val → k.val < hi.val → capA st s (slotIdx cnode k) = .Null := by
  have h1 := untyped.ensure_empty_slots_loop.null (st := st) s cnode hi lo (.Ok ()) lo (le_refl _)
    (fun _ k hk1 hk2 => absurd hk2 (by omega))
  unfold untyped.ensure_empty_slots at h
  rw [h, WP.spec_ok] at h1
  exact h1 rfl

/-- **The retype window is empty** (module docstring). -/
theorem UtArgs.hdn {s0 : S} (hT : SlotTy st T Ω Sg H Rp Nt OS s0) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) {slot p sb fi aligned nt us dest off win : U64} {dev reset : Bool}
    (hU : UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) :
    ∀ j, j < win.val → capA st s0 (djA dest off j) = .Null := by
  obtain ⟨x, hxm, hx0, idx, dep, val, -, -, erd, ees, -⟩ := hU
  have hc := untyped.retype_dest.cnode (idx := idx) (dep := dep) (off := off) (win := win) hT (hx x hxm hx0)
  rw [erd, WP.spec_ok] at hc
  obtain ⟨y, hy, rd, g, b, hcy, hle⟩ := hc dest rfl
  have hr : rd.val < 64 := (RootOK.of_slot hT hy (by rw [capA_eq, hcy])).2 dest rd g b rfl
  have h63 : 2 ^ rd.val ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
  intro j hj
  have hjv : (⟨BitVec.ofNat 64 j⟩ : U64).val = j := by
    show (BitVec.ofNat 64 j).toNat = j
    simp only [BitVec.toNat_ofNat]; omega
  have hk : (wa off ⟨BitVec.ofNat 64 j⟩).val = off.val + j := by
    rw [wa_val, hjv, Nat.mod_eq_of_lt (by omega)]
  have hto : (wa off win).val = off.val + win.val := by rw [wa_val, Nat.mod_eq_of_lt (by omega)]
  exact untyped.ensure_empty_slots.null ees _ (by rw [hk]; omega) (by rw [hk, hto]; omega)

/-- **`retype_size`'s `Ok`** (module docstring). -/
theorem untyped.retype_size.okA {nt us val : U64} (h : untyped.retype_size nt us = ok (.Ok val)) :
    nt.val < 15 ∧ us.val < 64 ∧ val = zA nt.val us := by
  unfold untyped.retype_size at h
  by_cases hc : nt >= fl4_abi.consts.object.Count
  · rw [if_pos hc] at h
    simp only [error.invalid_arg] at h
    exact absurd (okinj h) (by simp)
  rw [if_neg hc] at h
  have hn : nt.val < 15 := by
    have : ¬ (fl4_abi.consts.object.Count).val ≤ nt.val := hc
    simp [fl4_abi.consts.object.Count] at this; omega
  rw [object_size_eqA nt us hn, bind_ok] at h
  dsimp only at h
  by_cases hu : us >= 64#u64
  · rw [if_pos hu] at h
    simp only [error.range] at h
    exact absurd (okinj h) (by simp)
  rw [if_neg hu] at h
  have hus : us.val < 64 := by
    have : ¬ (64#u64 : U64).val ≤ us.val := hu
    simp at this; omega
  refine ⟨hn, hus, ?_⟩
  split_ifs at h <;>
    first
    | exact (core.result.Result.Ok.inj (okinj h)).symm
    | (simp only [error.invalid_arg, error.range] at h; exact absurd (okinj h) (by simp))

section arch
variable {A : Type _} {ar : machine.Arch A}

/-- **`stZFU` with the `UtArgs` equations and `Runnable`** (module docstring). -/
theorem untyped.retype.stZFA (hA : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) (hW : WinOK H.tcbs H.omega) {s0 s2 : S} {H' : Heap}
    (hT0 : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s0) (hSt : StZ st H Cs OS s0) (hF : FrameOK st H OS s0)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s0 Q Rq) (hDb : DbgTz st H.tcbs Cs s0)
    (hrun : Runnable (L.mem s0 (Fl4ProofsA64.P1.stA (L.curW s0))))
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (h0 : 0#u64 ∈ Cs) (a : A)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} (hsrc : slot ∈ OS)
    (hcs : capA st s0 slot = .Untyped p sb fi dev)
    (hU : UtArgs st s0 extra slot p sb fi dev false aligned nt us dest off win)
    (hdev : dev = true → nt.val ≠ 1 ∧ nt.val ≠ 12 ∧ nt.val ≠ 14)
    (hal : aligned.val % 8 = 0)
    (hfi : fi.val < 2 ^ sb.val) (hA0 : p.val + fi.val ≤ aligned.val)
    (hAw : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hH' : ∀ q k, H' q = some k → H q = some k ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val))
    (hHH' : ∀ q k, H q = some k → H' q = some k)
    (hHn : dev = false →
      ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k)
    (hinj : ∀ j l, j < win.val → l < win.val → djA dest off j = djA dest off l → j = l)
    (hcan : ∀ j, j < win.val → CapRt.Canonical (bjA aligned (zA nt.val us) j)) :
    untyped.retype st ar s2 a slot false aligned nt us dest off win dev ⦃ r => r.1 = .Ok () ∧
      StZ st H' Cs OS r.2.1 ∧ FrameOK st H' OS r.2.1 ⦄ := by
  obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, -⟩ := id hU
  obtain ⟨hn, hus, hval⟩ := untyped.retype_size.okA ers
  exact untyped.retype.stZFU hA hH hO hW hT0 hSt hF q hDb (runnable_ok hrun).1 e h0 a hx hsrc hcs hU hn
    (by rw [← hval]; exact hv64) hdev hal hfi hA0 hAw hH' hHH' hHn (UtArgs.hdn hT0 hx hU) hinj hcan hus

/-- **`stZFA` with `Runnable` read off the decode's precondition** (`DecPre.run`). -/
theorem untyped.retype.stZFP (hA : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) (hW : WinOK H.tcbs H.omega) {s0 s2 : S} {H' : Heap}
    (hT0 : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s0) (hSt : StZ st H Cs OS s0) (hF : FrameOK st H OS s0)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s0 Q Rq) (hDb : DbgTz st H.tcbs Cs s0)
    {Scs : Set U64} {Z : U64 → Nat} {U Ac : Set U64} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H Sg Rp Scs Nt Z U Ac s0 cap extra)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (h0 : 0#u64 ∈ Cs) (a : A)
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} (hsrc : slot ∈ OS)
    (hcs : capA st s0 slot = .Untyped p sb fi dev)
    (hU : UtArgs st s0 extra slot p sb fi dev false aligned nt us dest off win)
    (hdev : dev = true → nt.val ≠ 1 ∧ nt.val ≠ 12 ∧ nt.val ≠ 14)
    (hal : aligned.val % 8 = 0)
    (hfi : fi.val < 2 ^ sb.val) (hA0 : p.val + fi.val ≤ aligned.val)
    (hAw : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hH' : ∀ q k, H' q = some k → H q = some k ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val))
    (hHH' : ∀ q k, H q = some k → H' q = some k)
    (hHn : ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k)
    (hinj : ∀ j l, j < win.val → l < win.val → djA dest off j = djA dest off l → j = l)
    (hcan : ∀ j, j < win.val → CapRt.Canonical (bjA aligned (zA nt.val us) j)) :
    untyped.retype st ar s2 a slot false aligned nt us dest off win dev ⦃ r => r.1 = .Ok () ∧
      StZ st H' Cs OS r.2.1 ∧ FrameOK st H' OS r.2.1 ⦄ :=
  untyped.retype.stZFA hA hH hO hW hT0 hSt hF q hDb D.run e h0 a hx hsrc hcs hU hdev hal hfi hA0 hAw hH' hHH'
    (fun _ => hHn) hinj hcan

end arch

end ST
end R
end W7

end

end Fl4ProofsA64.P1
