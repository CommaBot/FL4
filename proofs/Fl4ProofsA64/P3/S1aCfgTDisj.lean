import Fl4ProofsA64.P3.S1aMainDisj
import Fl4ProofsA64.P1.S1aCfgTDisp

/-!
P3 (aarch64, W36 slot 2): **the disjointness premises of `syscall.syscall.configureT.entryV` (mainline step 5) from `MainDisj`**.

`CfgF s1 t sa0 sa1 w0 w1` (the words the two installs and the buffer word write) is, by value, in `t`'s CTABLE / VTABLE slots (`t` … `t + 63`),, `t + 3512`, the sources' `NEXT` words `sa0 + 24`, `sa1 + 24` and the old successors' `PREV` words `nx + 16`.
On the main line the sources are the root CNode's slots 2 and 3 and their successors are the root TCB's slots 0 and 1 (`BootMdb1.sx_rt0 / sx_rt1`: the root TCB's slot inserts), so `nx0 = r`, `nx1 = r + 32` (hypotheses `hn0`, `hn1`).
Then each premise of the entry (`hrd1`, `hrd2`, `hrd3`, `hnode`, `hrun`, `hSt`, `hfoot`, `hq1`, `hq2`, `hqT`, `hstT`) is a fact about words of five regions (`MainDisj`) and `omega`.
One lemma per premise (`cfg_hrd1` … `cfg_hstT`), and **`cfgDisj`** states all eleven; `hstT`'s `hts` (`t` is inactive) is not a disjointness fact and is not covered.

Premises: hypotheses `MainDisj`, `Slots3`, `hn0`, `hn1`; all four hold on the boot witness `w1` (`S1aMainWit`), not yet carried to the state after mainline step 4. No [J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

theorem waL (u k : U64) (n : Nat) (hk : k.val = n) (h : u.val + n < 2 ^ 64) : (wa u k).val = u.val + n := by
  rw [waV (by omega), hk]

theorem MainDisj.nat {s : S} {r t rsc cn : U64} (M : MainDisj st s r t rsc cn) :
    t.val % 4096 = 0 ∧ t.val + 4096 ≤ 2 ^ 64 ∧ r.val % 4096 = 0 ∧ r.val + 4096 ≤ 2 ^ 64 ∧ t.val ≠ r.val ∧
    (rsc.val + 128 ≤ t.val ∨ t.val + 4096 ≤ rsc.val) ∧ (rsc.val + 128 ≤ r.val ∨ r.val + 4096 ≤ rsc.val) ∧
    (cn.val + 2 ^ 18 ≤ t.val ∨ t.val + 4096 ≤ cn.val) ∧ (cn.val + 2 ^ 18 ≤ r.val ∨ r.val + 4096 ≤ cn.val) ∧
    (cn.val + 2 ^ 18 ≤ rsc.val ∨ rsc.val + 128 ≤ cn.val) ∧ rsc.val + 128 ≤ 2 ^ 64 ∧ cn.val + 2 ^ 18 ≤ 2 ^ 64 :=
  ⟨M.tt.align, M.tt.fits, M.tr.align, M.tr.fits, M.trne, M.scT, M.scR, M.cnT, M.cnR, M.cnSc, M.scFit, M.cnFit⟩

theorem Slots3.nat {cn a b c : U64} (h : Slots3 cn a b c) :
    (cn.val ≤ a.val ∧ a.val + 32 ≤ cn.val + 2 ^ 18) ∧ (cn.val ≤ b.val ∧ b.val + 32 ≤ cn.val + 2 ^ 18) ∧
    (cn.val ≤ c.val ∧ c.val + 32 ≤ cn.val + 2 ^ 18) ∧ (a.val + 32 ≤ b.val ∨ b.val + 32 ≤ a.val) ∧
    (a.val + 32 ≤ c.val ∨ c.val + 32 ≤ a.val) ∧ (b.val + 32 ≤ c.val ∨ c.val + 32 ≤ b.val) :=
  ⟨h.ha, h.hb, h.hc, h.ab, h.ac, h.bc⟩ -- audit:anon-ok the target is a conjunction

theorem RdW.val {y b : U64} (h : RdW y b) (hy : y.val + 8 < 2 ^ 64) : b.val = y.val ∨ b.val = y.val + 8 := by
  rcases h with h | h
  · left; rw [h]
  · right; rw [h]; exact waL _ _ 8 (by simp) hy

theorem InsFoot.val {D src nx b : U64} (h : InsFoot D src nx b) (hD : D.val + 32 ≤ 2 ^ 64) (hs : src.val + 32 ≤ 2 ^ 64)
    (hn : nx.val + 32 ≤ 2 ^ 64) :
    b.val = D.val ∨ b.val = D.val + 8 ∨ b.val = D.val + 16 ∨ b.val = D.val + 24 ∨ b.val = src.val + 24 ∨
      b.val = nx.val + 16 := by
  -- holds for `InsFoot` with or without the `nx ≠ 0` condition on the last disjunct
  have h' : b = D ∨ b = wa D 8#u64 ∨ b = wa D 16#u64 ∨ b = wa D 24#u64 ∨ b = wa src 24#u64 ∨ b = wa nx 16#u64 := by
    unfold Fl4ProofsA64.P1.W7.R.ST.InsFoot at h; tauto
  rcases h' with h | h | h | h | h | h
  · left; rw [h]
  · right; left; rw [h]; exact waL _ _ 8 (by simp) (by omega)
  · right; right; left; rw [h]; exact waL _ _ 16 (by simp) (by omega)
  · right; right; right; left; rw [h]; exact waL _ _ 24 (by simp) (by omega)
  · right; right; right; right; left; rw [h]; exact waL _ _ 24 (by simp) (by omega)
  · right; right; right; right; right; rw [h]; exact waL _ _ 16 (by simp) (by omega)

variable {s1 x : S} {r t rsc cn sa0 sa1 slot w0 w1 : U64}


theorem vD1 (M : MainDisj st x r t rsc cn) : (slotIdx t layout.tcb.SLOT_CTABLE).val = t.val := by
  have := slotIdx_val (t := t) (i := layout.tcb.SLOT_CTABLE) M.tt.fits (by simp [layout.tcb.SLOT_CTABLE])
  simpa [layout.tcb.SLOT_CTABLE] using this

theorem vD2 (M : MainDisj st x r t rsc cn) : (slotIdx t layout.tcb.SLOT_VTABLE).val = t.val + 32 := by
  have := slotIdx_val (t := t) (i := layout.tcb.SLOT_VTABLE) M.tt.fits (by simp [layout.tcb.SLOT_VTABLE])
  simpa [layout.tcb.SLOT_VTABLE] using this

theorem vD3 (M : MainDisj st x r t rsc cn) : (slotIdx t layout.tcb.SLOT_BUFFER).val = t.val + 64 := by
  have := slotIdx_val (t := t) (i := layout.tcb.SLOT_BUFFER) M.tt.fits (by simp [layout.tcb.SLOT_BUFFER])
  simpa [layout.tcb.SLOT_BUFFER] using this

/-- **`CfgF` by value** (module docstring). -/
theorem CfgF.val (M : MainDisj st x r t rsc cn) (sl : Slots3 cn sa0 sa1 slot)
    (hn0 : (nxA st s1 sa0).val = r.val)
    (hn1 : (nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1).val = r.val + 32) {b : U64}
    (h : CfgF st s1 t sa0 sa1 w0 w1 b) :
    (b.val = t.val ∨ b.val = t.val + 8 ∨ b.val = t.val + 16 ∨ b.val = t.val + 24 ∨ b.val = t.val + 32 ∨
      b.val = t.val + 40 ∨ b.val = t.val + 48 ∨ b.val = t.val + 56) ∨ b.val = t.val + 3512 ∨
    b.val = sa0.val + 24 ∨ b.val = sa1.val + 24 ∨ b.val = r.val + 16 ∨ b.val = r.val + 48 := by
  have G := M.nat
  have H := sl.nat
  have d1 := vD1 M
  have d2 := vD2 M
  rcases h with h | h
  · rcases h with h | h
    · have := InsFoot.val h (by omega) (by omega) (by omega)
      omega
    · have := InsFoot.val h (by omega) (by omega) (by omega)
      omega
  · right; left; rw [h]; exact waL _ _ 3512 (by simp) (by omega)

theorem wav3 (y : U64) (h : y.val + 24 < 2 ^ 64) :
    (wa y 8#u64).val = y.val + 8 ∧ (wa y 16#u64).val = y.val + 16 ∧ (wa y 24#u64).val = y.val + 24 :=
  ⟨waL _ _ 8 (by simp) (by omega), waL _ _ 16 (by simp) (by omega), waL _ _ 24 (by simp) (by omega)⟩

theorem vScA {u : U64} (h : TcbAddr u) : (scA u).val = u.val + 3464 := by
  unfold scA; exact waL _ _ 3464 (by simp) (by have := h.fits; omega)

theorem vT3512 {u : U64} (h : TcbAddr u) : (wa u 3512#u64).val = u.val + 3512 :=
  waL _ _ 3512 (by simp) (by have := h.fits; omega)

/-- **`hrd1`.** -/
theorem cfg_hrd1 (M : MainDisj st x r t rsc cn) (sl : Slots3 cn sa0 sa1 slot) :
    ∀ y, (y = slotIdx t layout.tcb.SLOT_CTABLE ∨ y = slotIdx t layout.tcb.SLOT_VTABLE ∨ y = slotIdx t layout.tcb.SLOT_BUFFER ∨
      y = sa0 ∨ y = sa1 ∨ y = slot) → ∀ b, RdW y b → b ≠ stA r := by
  intro y hy b hb e
  have G := M.nat
  have H := sl.nat
  have d1 := vD1 M
  have d2 := vD2 M
  have d3 := vD3 M
  have vs := vStA M.tr
  have e' := congrArg UScalar.val e
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> (have := RdW.val hb (by omega); omega)

/-- **`hrd2`.** -/
theorem cfg_hrd2 (M : MainDisj st x r t rsc cn) (sl : Slots3 cn sa0 sa1 slot) (hn0 : (nxA st s1 sa0).val = r.val) :
    ∀ y, (y = slotIdx t layout.tcb.SLOT_VTABLE ∨ y = sa1 ∨ y = slot) → ∀ b, RdW y b →
      ¬ (InsFoot (slotIdx t layout.tcb.SLOT_CTABLE) sa0 (nxA st s1 sa0) b) := by
  intro y hy b hb hI
  have G := M.nat
  have H := sl.nat
  have d1 := vD1 M
  have d2 := vD2 M
  have := InsFoot.val hI (by omega) (by omega) (by omega)
  rcases hy with rfl | rfl | rfl <;> (have := RdW.val hb (by omega); omega)

/-- **`hrd3`.** -/
theorem cfg_hrd3 (M : MainDisj st x r t rsc cn) (sl : Slots3 cn sa0 sa1 slot) (hn0 : (nxA st s1 sa0).val = r.val)
    (hn1 : (nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1).val = r.val + 32) :
    ∀ b, RdW (slotIdx t layout.tcb.SLOT_BUFFER) b → ¬ CfgF st s1 t sa0 sa1 w0 w1 b := by
  intro b hb hc
  have G := M.nat
  have H := sl.nat
  have d3 := vD3 M
  have := CfgF.val M sl hn0 hn1 hc
  have := RdW.val hb (by omega)
  omega

/-- **`hnode`.** -/
theorem cfg_hnode (M : MainDisj st x r t rsc cn) (sl : Slots3 cn sa0 sa1 slot) (hn0 : (nxA st s1 sa0).val = r.val)
    (hn1 : (nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1).val = r.val + 32) :
    ∀ o : U64, o.val < 4288 → L.nodeAt x (L.cpu x) o ≠ stA r ∧
      ¬ CfgF st s1 t sa0 sa1 w0 w1 (L.nodeAt x (L.cpu x) o) := by
  intro o ho
  have G := M.nat
  have H := sl.nat
  have N1 := M.nT o ho
  have N2 := M.nR o ho
  have N3 := M.nCn o ho
  have vs := vStA M.tr
  refine ⟨fun e => ?_, fun hc => ?_⟩
  · have e' := congrArg UScalar.val e; omega
  · have := CfgF.val M sl hn0 hn1 hc; omega

/-- **`hrun`.** -/
theorem cfg_hrun (M : MainDisj st x r t rsc cn) (sl : Slots3 cn sa0 sa1 slot) (hn0 : (nxA st s1 sa0).val = r.val)
    (hn1 : (nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1).val = r.val + 32) :
    ∀ b, (b = scA r ∨ b = wa rsc layout.sc.REFILL_MAX ∨ b = inqA r) → b ≠ stA r ∧
      ¬ CfgF st s1 t sa0 sa1 w0 w1 b := by
  intro b hb
  have G := M.nat
  have H := sl.nat
  have vs := vStA M.tr
  have v1 := vScA M.tr
  have v2 : (wa rsc layout.sc.REFILL_MAX).val = rsc.val + 72 :=
    waL _ _ 72 (by simp [layout.sc.REFILL_MAX]) (by omega)
  have v3 := inqA_val M.tr
  have hbv : b.val = r.val + 3464 ∨ b.val = rsc.val + 72 ∨ b.val = r.val + 3592 := by
    rcases hb with h | h | h
    · left; rw [h, v1]
    · right; left; rw [h, v2]
    · right; right; rw [h, v3]
  refine ⟨fun e => ?_, fun hc => ?_⟩
  · have e' := congrArg UScalar.val e; omega
  · have := CfgF.val M sl hn0 hn1 hc; omega

/-- **`hSt`.** -/
theorem cfg_hSt (M : MainDisj st x r t rsc cn) (sl : Slots3 cn sa0 sa1 slot) (hn0 : (nxA st s1 sa0).val = r.val)
    (hn1 : (nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1).val = r.val + 32) :
    ¬ CfgF st s1 t sa0 sa1 w0 w1 (stA r) := by
  intro hc
  have G := M.nat
  have H := sl.nat
  have vs := vStA M.tr
  have := CfgF.val M sl hn0 hn1 hc
  omega

/-- **`hfoot`.** -/
theorem cfg_hfoot (M : MainDisj st x r t rsc cn) (sl : Slots3 cn sa0 sa1 slot) (hn0 : (nxA st s1 sa0).val = r.val)
    (hn1 : (nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1).val = r.val + 32) :
    ∀ b, RcFoot st r x b → ¬ CfgF st s1 t sa0 sa1 w0 w1 b := by
  intro b hb hc
  have G := M.nat
  have H := sl.nat
  have := CfgF.val M sl hn0 hn1 hc
  rcases RcFoot.val M.tr hb with ⟨K, hK, hKs⟩ | ⟨o, ho, rfl⟩
  · omega
  · have N1 := M.nT o ho
    have N3 := M.nCn o ho
    have N2 := M.nR o ho
    omega

/-- **`hq1`.** -/
theorem cfg_hq1 (M : MainDisj st x r t rsc cn) (sl : Slots3 cn sa0 sa1 slot) (hn0 : (nxA st s1 sa0).val = r.val)
    (hn1 : (nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1).val = r.val + 32) :
    ∀ b, (b = slotIdx t layout.tcb.SLOT_CTABLE ∨ b = wa (slotIdx t layout.tcb.SLOT_CTABLE) 8#u64 ∨
        b = wa (slotIdx t layout.tcb.SLOT_CTABLE) 16#u64) → b ≠ stA r ∧
      ¬ InsFoot (slotIdx t layout.tcb.SLOT_VTABLE) sa1
        (nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1) b ∧
      b ≠ wa t 3512#u64 ∧ b ≠ wa (slotIdx t layout.tcb.SLOT_CTABLE) 24#u64 ∧ b ≠ wa sa0 24#u64 ∧
      (nxA st s1 sa0 ≠ 0#u64 → b ≠ wa (nxA st s1 sa0) 16#u64) := by
  intro b hb
  have G := M.nat
  have H := sl.nat
  have d1 := vD1 M
  have d2 := vD2 M
  have vs := vStA M.tr
  have v3 := vT3512 M.tt
  have a1 := wav3 (slotIdx t layout.tcb.SLOT_CTABLE) (by omega)
  have a2 := wav3 sa0 (by omega)
  have a3 := wav3 (nxA st s1 sa0) (by omega)
  have hbv : b.val = t.val ∨ b.val = t.val + 8 ∨ b.val = t.val + 16 := by
    rcases hb with h | h | h
    · left; rw [h, d1]
    · right; left; rw [h, a1.1, d1]
    · right; right; rw [h, a1.2.1, d1]
  refine ⟨fun e => ?_, fun hI => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun _ e => ?_⟩
  · have e' := congrArg UScalar.val e; omega
  · have := InsFoot.val hI (by omega) (by omega) (by omega); omega
  · have e' := congrArg UScalar.val e; omega
  · have e' := congrArg UScalar.val e; omega
  · have e' := congrArg UScalar.val e; omega
  · have e' := congrArg UScalar.val e; omega

/-- **`hq2`.** -/
theorem cfg_hq2 (M : MainDisj st x r t rsc cn) (sl : Slots3 cn sa0 sa1 slot) (hn0 : (nxA st s1 sa0).val = r.val)
    (hn1 : (nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1).val = r.val + 32) :
    ∀ b, (b = slotIdx t layout.tcb.SLOT_VTABLE ∨ b = wa (slotIdx t layout.tcb.SLOT_VTABLE) 8#u64 ∨
        b = wa (slotIdx t layout.tcb.SLOT_VTABLE) 16#u64) → b ≠ stA r ∧ b ≠ wa t 3512#u64 ∧
      b ≠ wa (slotIdx t layout.tcb.SLOT_VTABLE) 24#u64 ∧ b ≠ wa sa1 24#u64 ∧
      (nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1 ≠ 0#u64 →
        b ≠ wa (nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1) 16#u64) := by
  intro b hb
  have G := M.nat
  have H := sl.nat
  have d2 := vD2 M
  have vs := vStA M.tr
  have v3 := vT3512 M.tt
  have a1 := wav3 (slotIdx t layout.tcb.SLOT_VTABLE) (by omega)
  have a2 := wav3 sa1 (by omega)
  have a3 := wav3 (nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1) (by omega)
  have hbv : b.val = t.val + 32 ∨ b.val = t.val + 40 ∨ b.val = t.val + 48 := by
    rcases hb with h | h | h
    · left; rw [h, d2]
    · right; left; rw [h, a1.1, d2]
    · right; right; rw [h, a1.2.1, d2]
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun _ e => ?_⟩ <;>
    (have e' := congrArg UScalar.val e; omega)

/-- **`hqT`.** -/
theorem cfg_hqT (M : MainDisj st x r t rsc cn) : wa t 3512#u64 ≠ stA r := by
  intro e
  have G := M.nat
  have e' := congrArg UScalar.val e
  have := vT3512 M.tt
  have := vStA M.tr
  omega

/-- **`hstT`** (the first two conjuncts and the node words). -/
theorem cfg_hstT (M : MainDisj st x r t rsc cn) (sl : Slots3 cn sa0 sa1 slot) (hn0 : (nxA st s1 sa0).val = r.val)
    (hn1 : (nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1).val = r.val + 32) :
    stA t ≠ stA r ∧ ¬ CfgF st s1 t sa0 sa1 w0 w1 (stA t) ∧
      ∀ o : U64, o.val < 4288 → stA t ≠ L.nodeAt x (L.cpu x) o := by
  have G := M.nat
  have H := sl.nat
  have vs := vStA M.tr
  have vt := vStA M.tt
  refine ⟨fun e => ?_, fun hc => ?_, fun o ho e => ?_⟩
  · have e' := congrArg UScalar.val e; omega
  · have := CfgF.val M sl hn0 hn1 hc; omega
  · have N1 := M.nT o ho
    have e' := congrArg UScalar.val e; omega

/-- **The eleven premises together** (`syscall.syscall.configureT.entryV`'s, in its order: `hrd1 hrd2 hrd3 hnode hrun hSt hfoot hq1 hq2 hqT hstT`; instantiate `s1 := bL.wr x (stA r) TS_RESTART`). -/
theorem cfgDisj (M : MainDisj st x r t rsc cn) (sl : Slots3 cn sa0 sa1 slot) (hn0 : (nxA st s1 sa0).val = r.val)
    (hn1 : (nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1).val = r.val + 32) :
    (∀ y, (y = slotIdx t layout.tcb.SLOT_CTABLE ∨ y = slotIdx t layout.tcb.SLOT_VTABLE ∨ y = slotIdx t layout.tcb.SLOT_BUFFER ∨
        y = sa0 ∨ y = sa1 ∨ y = slot) → ∀ b, RdW y b → b ≠ stA r) ∧
    (∀ y, (y = slotIdx t layout.tcb.SLOT_VTABLE ∨ y = sa1 ∨ y = slot) → ∀ b, RdW y b →
        ¬ (InsFoot (slotIdx t layout.tcb.SLOT_CTABLE) sa0 (nxA st s1 sa0) b)) ∧
    (∀ b, RdW (slotIdx t layout.tcb.SLOT_BUFFER) b → ¬ CfgF st s1 t sa0 sa1 w0 w1 b) ∧
    (∀ o : U64, o.val < 4288 → L.nodeAt x (L.cpu x) o ≠ stA r ∧ ¬ CfgF st s1 t sa0 sa1 w0 w1 (L.nodeAt x (L.cpu x) o)) ∧
    (∀ b, (b = scA r ∨ b = wa rsc layout.sc.REFILL_MAX ∨ b = inqA r) → b ≠ stA r ∧ ¬ CfgF st s1 t sa0 sa1 w0 w1 b) ∧
    (¬ CfgF st s1 t sa0 sa1 w0 w1 (stA r)) ∧
    (∀ b, RcFoot st r x b → ¬ CfgF st s1 t sa0 sa1 w0 w1 b) ∧
    (∀ b, (b = slotIdx t layout.tcb.SLOT_CTABLE ∨ b = wa (slotIdx t layout.tcb.SLOT_CTABLE) 8#u64 ∨
        b = wa (slotIdx t layout.tcb.SLOT_CTABLE) 16#u64) → b ≠ stA r ∧
      ¬ InsFoot (slotIdx t layout.tcb.SLOT_VTABLE) sa1
        (nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1) b ∧
      b ≠ wa t 3512#u64 ∧ b ≠ wa (slotIdx t layout.tcb.SLOT_CTABLE) 24#u64 ∧ b ≠ wa sa0 24#u64 ∧
      (nxA st s1 sa0 ≠ 0#u64 → b ≠ wa (nxA st s1 sa0) 16#u64)) ∧
    (∀ b, (b = slotIdx t layout.tcb.SLOT_VTABLE ∨ b = wa (slotIdx t layout.tcb.SLOT_VTABLE) 8#u64 ∨
        b = wa (slotIdx t layout.tcb.SLOT_VTABLE) 16#u64) → b ≠ stA r ∧ b ≠ wa t 3512#u64 ∧
      b ≠ wa (slotIdx t layout.tcb.SLOT_VTABLE) 24#u64 ∧ b ≠ wa sa1 24#u64 ∧
      (nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1 ≠ 0#u64 →
        b ≠ wa (nxA st (insSl st s1 (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1) 16#u64)) ∧
    (wa t 3512#u64 ≠ stA r) ∧
    (stA t ≠ stA r ∧ ¬ CfgF st s1 t sa0 sa1 w0 w1 (stA t) ∧ ∀ o : U64, o.val < 4288 → stA t ≠ L.nodeAt x (L.cpu x) o) :=
  ⟨cfg_hrd1 M sl, cfg_hrd2 M sl hn0, cfg_hrd3 M sl hn0 hn1, cfg_hnode M sl hn0 hn1, cfg_hrun M sl hn0 hn1,
    cfg_hSt M sl hn0 hn1, cfg_hfoot M sl hn0 hn1, cfg_hq1 M sl hn0 hn1, cfg_hq2 M sl hn0 hn1, cfg_hqT M,
    cfg_hstT M sl hn0 hn1⟩

end

end Fl4ProofsA64.P3
