import Fl4ProofsA64.P3.S1aMain8
import Fl4ProofsA64.P3.S1aMainKeep

/-!
P3 (aarch64, W36 slot 4): **carrying the `Main8` facts over one step** (`Main8Carry`, `Main8Carry.of_keep`).

`Main8Carry H p y` is the part of `Main8` that the entries from step 5 on do not change: `MainOld`, the words of the TCB `t` that are not its
state, queue or register words, the root thread's domain and bound-notification words, and root slots 53, 1001, 1002. A step with exit `y'`
that keeps the words `Pin8 p y` (`KeepW`), the kernel base and the core carries all of it, with the priority-255 queue head read at `y'`
(`t`'s `FAULT_TYPE`, which step 6 rewrites, is not part of it). Each step then only owes `KeepW … (Pin8 p y)`: from its write set (`KeepW.of_writes`), and by value for a word it
rewrites with the same value.
Premises: hypotheses only. No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The offsets in the TCB `t` that `Main8Carry` reads: slot 0 and slot 2 (cap words), domain, prio, flags, SC, yield, affinity. -/
def TOff8 (o : Nat) : Prop :=
  o = 0 ∨ o = 8 ∨ o = 64 ∨ o = 72 ∨ o = 3432 ∨ o = 3448 ∨ o = 3456 ∨ o = 3464 ∨ o = 3472 ∨ o = 3520

/-- The offsets in the root CNode that `Main8Carry` reads beyond `MainOld`: slot 53 (cap and `NEXT` words), slots 1001 and 1002 (cap words). -/
def COff8 (o : Nat) : Prop :=
  o = 32 * 53 ∨ o = 32 * 53 + 8 ∨ o = 32 * 53 + 24 ∨ o = 32 * 1001 ∨ o = 32 * 1001 + 8 ∨ o = 32 * 1002 ∨ o = 32 * 1002 + 8

/-- **The pinned words** of `Main8Carry`. -/
def Pin8 (p : MainP) (y : BS) (b : U64) : Prop :=
  MainPinOld p y b ∨ (∃ o, TOff8 o ∧ b.val = p.t.val + o) ∨ (b.val = p.r.val + 3432 ∨ b.val = p.r.val + 3368) ∨
    (∃ o, COff8 o ∧ b.val = p.cn.val + o) ∨ b.val = p.cn.val + 88 ∨ b.val = p.cn.val + 120 ∨ b.val = p.sc.val + 24

/-- **The facts of `Main8` that steps after step 5 do not change.** -/
structure Main8Carry (H : Heap) (p : MainP) (y : BS) : Prop where
  old : MainOld H p y
  tSc : bL.mem y (scA p.t) = p.sc
  tPrio : bL.mem y (prioA p.t) = 255#u64
  tAff : bL.mem y (affA p.t) = bL.cpu y
  tDom : bL.mem y (domA p.t) = p.dom
  tYield : bL.mem y (yieldA p.t) = 0#u64
  tFlags : bL.mem y (wa p.t 3456#u64) = 0#u64
  tCn : capA bst y (slotIdx p.t 0#u64) = .CNode p.cp p.crg p.cg p.cd
  tNoBuf : capA bst y (slotIdx p.t 2#u64) = .Null
  rDom : bL.mem y (domA p.r) = p.dom
  rBntfn : bL.mem y (wa p.r 3368#u64) = 0#u64
  slUt : capA bst y (mainSlot p.cn 53#u64) = .Untyped (bwv UTb) 20#u64 8192#u64 false
  slNew : capA bst y (mainSlot p.cn 1001#u64) = .Thread p.t
  nx53 : nxA bst y (mainSlot p.cn 53#u64) = mainSlot p.cn 1001#u64
  slFree : capA bst y (mainSlot p.cn 1002#u64) = .Null

/-- **`Main8Carry` along a step** (module docstring); the queue head `q` at `y'` is the only changing value. -/
theorem Main8Carry.of_keep {H : Heap} {T : Set U64} {p : MainP} {y y' : BS} {q : U64} (c : Main8Carry H p y)
    (k : KeepW bst y y' (Pin8 p y)) (hk : bL.ksb y' = bL.ksb y) (hc : bL.cpu y' = bL.cpu y)
    (hN : NodePlaced bst T y (bL.cpu y)) (fit : MainFit p) (ht : TcbAddr p.t) (hsc : p.sc.val + 128 ≤ 2 ^ 64)
    (hq : (bL.rqQ y' (bL.cpu y') 255#u64).head = q) : Main8Carry H (p.withV { p.vals with vQ255 := q }) y' := by
  have c8 := c.old.cnAl
  have s8 := c.old.scAl
  have cf := fit.cnFit
  have tf := ht.fits
  have ta : p.t.val % 4096 = 0 := by simpa using ht.align
  have rf := fit.tr.fits
  have ra : p.r.val % 4096 = 0 := by simpa using fit.tr.align
  have nxw : ∀ (K : U64) (o : Nat), K.val < 8192 → 32 * K.val + 24 = o → (o = 88 ∨ o = 120) →
      bL.mem y' (wa (mainSlot p.cn K) 24#u64) = bL.mem y (wa (mainSlot p.cn K) 24#u64) := by
    intro K o hK e ho
    have v : (mainSlot p.cn K).val = p.cn.val + 32 * K.val := mainSlot_val (by omega) (by omega)
    have e24 : (24#u64 : U64).val = 24 := rfl
    have v24 : (wa (mainSlot p.cn K) 24#u64).val = p.cn.val + o := by rw [waV (by rw [v]; omega), v, e24]; omega
    refine k _ (by unfold Aligned; omega) (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
    omega
  have sct : bL.mem y' (scTcbA p.sc) = bL.mem y (scTcbA p.sc) := by
    have e24 : layout.sc.TCB.val = 24 := by simp [layout.sc.TCB]
    have v : (scTcbA p.sc).val = p.sc.val + 24 := by unfold scTcbA; rw [waV (by rw [e24]; omega), e24]
    exact k _ (by unfold Aligned; omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr v))))))
  have e2 : (2#u64 : U64).val = 2 := by simp
  have e3 : (3#u64 : U64).val = 3 := by simp
  have old : MainOld H (p.withV { p.vals with vQ255 := q }) y' := by
    have w : WritesIn bst y y' (fun b => ¬ MainPinOld p y b) :=
      ⟨hk, hc, fun b ab hn => k b ab (Or.inl (Classical.not_not.1 hn))⟩
    refine MainOld.of_writes (H' := H) (v := { p.vals with vQ255 := q }) c.old w (fun _ _ hn => hn) hN fit (fun _ h => h) ?_
    exact
      { nxCn := (nxw 2#u64 88 (by omega) (by omega) (Or.inl rfl)).trans c.old.nxCn
        nxVs := (nxw 3#u64 120 (by omega) (by omega) (Or.inr rfl)).trans c.old.nxVs
        scTcb := sct.trans c.old.scTcb
        q255 := hq }
  have tw : ∀ (K : U64) (o : Nat), K.val = o → o % 8 = 0 → o < 4096 → TOff8 o → bL.mem y' (wa p.t K) = bL.mem y (wa p.t K) := by
    intro K o e h8 hl hp
    have ev : (wa p.t K).val = p.t.val + o := by rw [waV (by omega), e]
    exact k _ (by unfold Aligned; omega) (Or.inr (Or.inl ⟨o, hp, ev⟩))
  have rw' : ∀ (K : U64) (o : Nat), K.val = o → (o = 3432 ∨ o = 3368) → bL.mem y' (wa p.r K) = bL.mem y (wa p.r K) := by
    intro K o e hp
    have ev : (wa p.r K).val = p.r.val + o := by rw [waV (by omega), e]
    exact k _ (by unfold Aligned; omega) (Or.inr (Or.inr (Or.inl (by omega))))
  have cw : ∀ (b : U64) (o : Nat), b.val = p.cn.val + o → o % 8 = 0 → COff8 o → bL.mem y' b = bL.mem y b :=
    fun b o e h8 hp => k b (by unfold Aligned; omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, hp, e⟩))))
  have sv : ∀ (K : U64), K.val < 8192 → (mainSlot p.cn K).val = p.cn.val + 32 * K.val := fun K hK =>
    mainSlot_val (by omega) (by omega)
  have s8 : ∀ (K : U64), K.val < 8192 → (wa (mainSlot p.cn K) 8#u64).val = p.cn.val + 32 * K.val + 8 := fun K hK => by
    have e8 : (8#u64 : U64).val = 8 := rfl
    rw [waV (by rw [sv K hK]; omega), sv K hK, e8]
  have capK : ∀ (K : U64) (n : Nat), K.val = n → n < 8192 → COff8 (32 * n) → COff8 (32 * n + 8) →
      capA bst y' (mainSlot p.cn K) = capA bst y (mainSlot p.cn K) := by
    intro K n e hn h0 h1
    have v := sv K (by omega)
    have v8 := s8 K (by omega)
    unfold capA
    rw [cw _ (32 * n) (by rw [v, e]) (by omega) h0, cw _ (32 * n + 8) (by rw [v8, e]; omega) (by omega) h1]
  have tcap : ∀ (i : U64) (n : Nat), i.val = n → (n = 0 ∨ n = 2) → capA bst y' (slotIdx p.t i) = capA bst y (slotIdx p.t i) := by
    intro i n e hn
    have v : (slotIdx p.t i).val = p.t.val + 32 * n := by rw [slotIdx_val (by omega) (by omega), e]
    have v8 : (wa (slotIdx p.t i) 8#u64).val = p.t.val + (32 * n + 8) := by
      have e8 : (8#u64 : U64).val = 8 := rfl
      rw [waV (by rw [v]; omega), v, e8]; omega
    unfold capA
    rw [k _ (by unfold Aligned; omega) (Or.inr (Or.inl ⟨32 * n, by unfold TOff8; omega, v⟩)),
      k _ (by unfold Aligned; omega) (Or.inr (Or.inl ⟨32 * n + 8, by unfold TOff8; omega, v8⟩))]
  have v53 : (53#u64 : U64).val = 53 := by simp
  have v1001 : (1001#u64 : U64).val = 1001 := by simp
  have v1002 : (1002#u64 : U64).val = 1002 := by simp
  exact
    { old := old
      tSc := (tw 3464#u64 3464 (by simp) (by omega) (by omega) (by unfold TOff8; omega)).trans c.tSc
      tPrio := (tw 3448#u64 3448 (by simp) (by omega) (by omega) (by unfold TOff8; omega)).trans c.tPrio
      tAff := ((tw 3520#u64 3520 (by simp) (by omega) (by omega) (by unfold TOff8; omega)).trans c.tAff).trans hc.symm
      tDom := (tw 3432#u64 3432 (by simp) (by omega) (by omega) (by unfold TOff8; omega)).trans c.tDom
      tYield := (tw 3472#u64 3472 (by simp) (by omega) (by omega) (by unfold TOff8; omega)).trans c.tYield
      tFlags := (tw 3456#u64 3456 (by simp) (by omega) (by omega) (by unfold TOff8; omega)).trans c.tFlags
      tCn := (tcap 0#u64 0 (by simp) (Or.inl rfl)).trans c.tCn
      tNoBuf := (tcap 2#u64 2 (by simp) (Or.inr rfl)).trans c.tNoBuf
      rDom := (rw' 3432#u64 3432 (by simp) (Or.inl rfl)).trans c.rDom
      rBntfn := (rw' 3368#u64 3368 (by simp) (Or.inr rfl)).trans c.rBntfn
      slUt := (capK 53#u64 53 v53 (by omega) (by unfold COff8; omega) (by unfold COff8; omega)).trans c.slUt
      slNew := (capK 1001#u64 1001 v1001 (by omega) (by unfold COff8; omega) (by unfold COff8; omega)).trans c.slNew
      nx53 := by
        have v := sv 53#u64 (by omega)
        have e24 : (24#u64 : U64).val = 24 := rfl
        have v24 : (wa (mainSlot p.cn 53#u64) 24#u64).val = p.cn.val + (32 * 53 + 24) := by
          rw [waV (by rw [v]; omega), v, e24, v53]
        have e := cw _ (32 * 53 + 24) v24 (by omega) (by unfold COff8; omega)
        show sxF (bL.mem y' (wa (mainSlot p.cn 53#u64) 24#u64)) = _
        rw [e]; exact c.nx53
      slFree := (capK 1002#u64 1002 v1002 (by omega) (by unfold COff8; omega) (by unfold COff8; omega)).trans c.slFree }

end

end Fl4ProofsA64.P3.Wit
