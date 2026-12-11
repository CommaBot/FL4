import Fl4ProofsA64.P1.S1aActScCfgVal

/-!
P3 (aarch64, W36 slot 4): **the write set and the ring values of `cfNull`** (the state a null-thread, round-robin `configure_flags` leaves).

* **`cfNull_writes`**: `cfNull` differs from its start `z` only on words inside the SchedContext `p` (`¬ Outside b p sb`).
* **`cfNull_vals`**: reading back `p`'s ring: `rperiod = 0`, `rmax = 2`, `rhead = 0`, `rtail = 1`, refill `0 = (now, bud)`, refill `1 = (now, 0)` (`rnState_vals` carried across the `set_cpu`, badge and `SPORADIC` writes, which are outside the ring words),
  and the three single words: `scCoreA p = cpu`, the `BADGE` word `= badge`, the `SPORADIC` word `= sp`.
Premises: `Placed p sb`, `2 ≤ absMax sb`. No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

local macro "waddr" : tactic => `(tactic| (simp [Aligned, Outside, periodA, maxA, headA, tailA, rtA, raA, scCoreA, scTcbA, layout.sc.TCB,
    layout.sc.CORE, layout.sc.BADGE, layout.sc.SPORADIC, core.num.U64.wrapping_add_val_eq,
    core.num.U64.wrapping_mul_val_eq, U64.size_def, UScalarTy.U64_numBits_eq, U64.numBits] <;> omega))

local macro "wneq" : tactic => `(tactic| (intro e; first
  | (have h := congrArg UScalar.val e; simp [periodA, maxA, headA, tailA, rtA, raA, scCoreA, scTcbA, layout.sc.TCB, layout.sc.CORE, layout.sc.BADGE, layout.sc.SPORADIC, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, UScalarTy.U64_numBits_eq, U64.numBits] at h; omega)
  | (simp [periodA, maxA, headA, tailA, rtA, raA, scCoreA, scTcbA, layout.sc.TCB, layout.sc.CORE, layout.sc.BADGE, layout.sc.SPORADIC, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, UScalarTy.U64_numBits_eq, U64.numBits] at e; omega)))

set_option hygiene false in
local macro "wneqO" : tactic => `(tactic| (intro e; simp [Outside, periodA, maxA, headA, tailA, rtA, raA, scCoreA, scTcbA, layout.sc.TCB, layout.sc.CORE, layout.sc.BADGE, layout.sc.SPORADIC, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, UScalarTy.U64_numBits_eq, U64.numBits] at e hout; omega))

theorem WritesIn.wr' {A : U64 → Prop} {z z' : S} {a v : U64} (h : WritesIn st z z' A) (ha : Aligned a) (hin : A a) :
    WritesIn st z (L.wr z' a v) A :=
  WritesIn.trans1 h ((writesIn_wr ha).mono (fun b e => e ▸ hin))

/-- **`cfNull` writes only inside `p`** (module docstring). -/
theorem cfNull_writes {z : S} {p : obj.Sc} {sb : Nat} (hP : Placed p sb) (hm : 2 ≤ absMax sb) (now bud cpu badge sp : U64) :
    WritesIn st z (cfNull st z p now bud cpu badge sp) (fun b => ¬ Outside b p sb) := by
  obtain ⟨h8, hb, hfit⟩ := hP.bounds (m := 2) (le_refl 2) hm
  unfold cfNull rnState LawfulStore.putS
  repeat' refine WritesIn.wr' ?_ (by waddr) (by waddr)
  exact WritesIn.refl _ _

/-- **`rnState` leaves the SC's `TCB` word alone.** -/
theorem rnState_tcb {z : S} {p : obj.Sc} {sb : Nat} (hP : Placed p sb) (hm : 2 ≤ absMax sb) (now bud : U64) :
    L.mem (rnState st z p now bud) (scTcbA p) = L.mem z (scTcbA p) := by
  obtain ⟨h8, hb, hfit⟩ := hP.bounds (m := 2) (le_refl 2) hm
  unfold rnState LawfulStore.putS
  iterate 9 rw [L.mem_wr_ne (by waddr) (by waddr) (by wneq)]

/-- **The ring and the three words `cfNull` leaves** (module docstring). -/
theorem cfNull_vals {z : S} {p : obj.Sc} {sb : Nat} (hP : Placed p sb) (hm : 2 ≤ absMax sb) (hnull : L.mem z (scTcbA p) = 0#u64)
    (now bud cpu badge sp : U64) :
    L.rperiod (cfNull st z p now bud cpu badge sp) p = 0#u64 ∧ L.rmax (cfNull st z p now bud cpu badge sp) p = 2#u64 ∧
    L.rhead (cfNull st z p now bud cpu badge sp) p = 0#u64 ∧ L.rtail (cfNull st z p now bud cpu badge sp) p = 1#u64 ∧
    L.refill (cfNull st z p now bud cpu badge sp) p 0#u64 = { time := now, amount := bud } ∧
    L.refill (cfNull st z p now bud cpu badge sp) p 1#u64 = { time := now, amount := 0#u64 } ∧
    L.mem (cfNull st z p now bud cpu badge sp) (scCoreA p) = cpu ∧
    L.mem (cfNull st z p now bud cpu badge sp) (core.num.U64.wrapping_add p layout.sc.BADGE) = badge ∧
    L.mem (cfNull st z p now bud cpu badge sp) (core.num.U64.wrapping_add p layout.sc.SPORADIC) = sp ∧
    L.mem (cfNull st z p now bud cpu badge sp) (scTcbA p) = 0#u64 := by
  obtain ⟨h8, hb, hfit⟩ := hP.bounds (m := 2) (le_refl 2) hm
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := rnState_vals (st := st) (s := z) hP hm now bud
  have oth : ∀ b, Aligned b → b ≠ scCoreA p → b ≠ core.num.U64.wrapping_add p layout.sc.BADGE →
      b ≠ core.num.U64.wrapping_add p layout.sc.SPORADIC →
      L.mem (cfNull st z p now bud cpu badge sp) b = L.mem (rnState st z p now bud) b := by
    intro b hb' n1 n2 n3
    unfold cfNull
    rw [L.mem_wr_ne (by waddr) hb' (fun e => n3 (UScalar.eq_of_val_eq e).symm),
      L.mem_wr_ne (by waddr) hb' (fun e => n2 (UScalar.eq_of_val_eq e).symm),
      L.mem_wr_ne (by waddr) hb' (fun e => n1 (UScalar.eq_of_val_eq e).symm)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold LawfulStore.rperiod; rw [oth _ (by waddr) (by wneq) (by wneq) (by wneq)]; exact v1
  · unfold LawfulStore.rmax; rw [oth _ (by waddr) (by wneq) (by wneq) (by wneq)]; exact v2
  · unfold LawfulStore.rhead; rw [oth _ (by waddr) (by wneq) (by wneq) (by wneq)]; exact v3
  · unfold LawfulStore.rtail; rw [oth _ (by waddr) (by wneq) (by wneq) (by wneq)]; exact v4
  · unfold LawfulStore.refill
    rw [oth _ (by waddr) (by wneq) (by wneq) (by wneq), oth _ (by waddr) (by wneq) (by wneq) (by wneq)]
    exact v5
  · unfold LawfulStore.refill
    rw [oth _ (by waddr) (by wneq) (by wneq) (by wneq), oth _ (by waddr) (by wneq) (by wneq) (by wneq)]
    exact v6
  · unfold cfNull
    rw [L.mem_wr_ne (by waddr) (by waddr) (by wneq), L.mem_wr_ne (by waddr) (by waddr) (by wneq)]
    exact L.mem_wr_same (by waddr)
  · unfold cfNull
    rw [L.mem_wr_ne (by waddr) (by waddr) (by wneq)]
    exact L.mem_wr_same (by waddr)
  · unfold cfNull
    exact L.mem_wr_same (by waddr)
  · rw [oth _ (by waddr) (by wneq) (by wneq) (by wneq), rnState_tcb hP hm]; exact hnull


/-- **The state after the decode's two thread-state writes and the round-robin configuration**: from `sP`, `Restart`, `cfNull`, then `Running` (the handle_invocation result `X`). -/
def cfX (st : machine.Store S) [L : LawfulStore st] (sP : S) (c : U64) (p : obj.Sc) (now bud cpu badge sp : U64) : S :=
  L.wr (cfNull st (L.wr sP (stA c) sched.TS_RESTART) p now bud cpu badge sp) (stA c) sched.TS_RUNNING

/-- **`cfX` writes only inside `p` and the thread's `STATE` word.** -/
theorem cfX_writes {sP : S} {c : U64} {p : obj.Sc} {sb : Nat} (hP : Placed p sb) (hm : 2 ≤ absMax sb) (hstA : Aligned (stA c))
    (now bud cpu badge sp : U64) :
    WritesIn st sP (cfX st sP c p now bud cpu badge sp) (fun b => ¬ Outside b p sb ∨ b = stA c) := by
  unfold cfX
  have w1 : WritesIn st sP (L.wr sP (stA c) sched.TS_RESTART) (fun b => ¬ Outside b p sb ∨ b = stA c) :=
    (writesIn_wr hstA).mono (fun b h => Or.inr h)
  have w2 := (cfNull_writes (st := st) (z := L.wr sP (stA c) sched.TS_RESTART) hP hm now bud cpu badge sp).mono
    (fun b h => (Or.inl h : ¬ Outside b p sb ∨ b = stA c))
  exact (w1.trans1 w2).wr' hstA (Or.inr rfl)

/-- **The ring and the three words `cfX` leaves** (`cfNull_vals` across the final `STATE` write; `c`'s `STATE` word is outside `p`). -/
theorem cfX_vals {sP : S} {c : U64} {p : obj.Sc} {sb : Nat} (hP : Placed p sb) (hm : 2 ≤ absMax sb) (hstA : Aligned (stA c))
    (hout : Outside (stA c) p sb) (hnull : L.mem sP (scTcbA p) = 0#u64) (hnT : scTcbA p ≠ stA c) (hnA : Aligned (scTcbA p))
    (now bud cpu badge sp : U64) :
    L.rperiod (cfX st sP c p now bud cpu badge sp) p = 0#u64 ∧ L.rmax (cfX st sP c p now bud cpu badge sp) p = 2#u64 ∧
    L.rhead (cfX st sP c p now bud cpu badge sp) p = 0#u64 ∧ L.rtail (cfX st sP c p now bud cpu badge sp) p = 1#u64 ∧
    L.refill (cfX st sP c p now bud cpu badge sp) p 0#u64 = { time := now, amount := bud } ∧
    L.refill (cfX st sP c p now bud cpu badge sp) p 1#u64 = { time := now, amount := 0#u64 } ∧
    L.mem (cfX st sP c p now bud cpu badge sp) (scCoreA p) = cpu ∧
    L.mem (cfX st sP c p now bud cpu badge sp) (core.num.U64.wrapping_add p layout.sc.BADGE) = badge ∧
    L.mem (cfX st sP c p now bud cpu badge sp) (core.num.U64.wrapping_add p layout.sc.SPORADIC) = sp ∧
    L.mem (cfX st sP c p now bud cpu badge sp) (scTcbA p) = 0#u64 := by
  obtain ⟨h8, hb, hfit⟩ := hP.bounds (m := 2) (le_refl 2) hm
  have hn1 : L.mem (L.wr sP (stA c) sched.TS_RESTART) (scTcbA p) = 0#u64 :=
    (L.mem_wr_ne hstA hnA (fun e => hnT (UScalar.eq_of_val_eq e).symm)).trans hnull
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := cfNull_vals (st := st) (z := L.wr sP (stA c) sched.TS_RESTART) hP hm hn1 now bud cpu badge sp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold LawfulStore.rperiod cfX; rw [L.mem_wr_ne hstA (by waddr) (by wneqO)]; exact v1
  · unfold LawfulStore.rmax cfX; rw [L.mem_wr_ne hstA (by waddr) (by wneqO)]; exact v2
  · unfold LawfulStore.rhead cfX; rw [L.mem_wr_ne hstA (by waddr) (by wneqO)]; exact v3
  · unfold LawfulStore.rtail cfX; rw [L.mem_wr_ne hstA (by waddr) (by wneqO)]; exact v4
  · unfold LawfulStore.refill cfX
    rw [L.mem_wr_ne hstA (by waddr) (by wneqO), L.mem_wr_ne hstA (by waddr) (by wneqO)]; exact v5
  · unfold LawfulStore.refill cfX
    rw [L.mem_wr_ne hstA (by waddr) (by wneqO), L.mem_wr_ne hstA (by waddr) (by wneqO)]; exact v6
  · unfold cfX; rw [L.mem_wr_ne hstA (by waddr) (by wneqO)]; exact v7
  · unfold cfX; rw [L.mem_wr_ne hstA (by waddr) (by wneqO)]; exact v8
  · unfold cfX; rw [L.mem_wr_ne hstA (by waddr) (by wneqO)]; exact v9
  · unfold cfX; rw [L.mem_wr_ne hstA hnA (by wneqO)]; exact v10


/-- **`cfX_vals` at any state that agrees with `cfX` on the words inside `p`** (the state after `finish`). -/
theorem cfX_vals_keep {sP y : S} {c : U64} {p : obj.Sc} {sb : Nat} (hP : Placed p sb) (hm : 2 ≤ absMax sb) (hstA : Aligned (stA c))
    (hout : Outside (stA c) p sb) (hnull : L.mem sP (scTcbA p) = 0#u64) (hnT : scTcbA p ≠ stA c) (hnA : Aligned (scTcbA p))
    (now bud cpu badge sp : U64)
    (hk : ∀ b, Aligned b → ¬ Outside b p sb → L.mem y b = L.mem (cfX st sP c p now bud cpu badge sp) b) :
    L.rperiod y p = 0#u64 ∧ L.rmax y p = 2#u64 ∧ L.rhead y p = 0#u64 ∧ L.rtail y p = 1#u64 ∧
    L.refill y p 0#u64 = { time := now, amount := bud } ∧ L.refill y p 1#u64 = { time := now, amount := 0#u64 } ∧
    L.mem y (scCoreA p) = cpu ∧ L.mem y (core.num.U64.wrapping_add p layout.sc.BADGE) = badge ∧
    L.mem y (core.num.U64.wrapping_add p layout.sc.SPORADIC) = sp ∧ L.mem y (scTcbA p) = 0#u64 := by
  obtain ⟨h8, hb, hfit⟩ := hP.bounds (m := 2) (le_refl 2) hm
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := cfX_vals (st := st) (sP := sP) hP hm hstA hout hnull hnT hnA now bud cpu badge sp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold LawfulStore.rperiod at v1 ⊢; rw [hk _ (by waddr) (by waddr)]; exact v1
  · unfold LawfulStore.rmax at v2 ⊢; rw [hk _ (by waddr) (by waddr)]; exact v2
  · unfold LawfulStore.rhead at v3 ⊢; rw [hk _ (by waddr) (by waddr)]; exact v3
  · unfold LawfulStore.rtail at v4 ⊢; rw [hk _ (by waddr) (by waddr)]; exact v4
  · unfold LawfulStore.refill at v5 ⊢
    rw [hk _ (by waddr) (by waddr), hk _ (by waddr) (by waddr)]; exact v5
  · unfold LawfulStore.refill at v6 ⊢
    rw [hk _ (by waddr) (by waddr), hk _ (by waddr) (by waddr)]; exact v6
  · rw [hk _ (by waddr) (by waddr)]; exact v7
  · rw [hk _ (by waddr) (by waddr)]; exact v8
  · rw [hk _ (by waddr) (by waddr)]; exact v9
  · rw [hk _ hnA (by waddr)]; exact v10

end

end Fl4ProofsA64.P1
