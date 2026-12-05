/-
P3 (aarch64, Stage 4, line vsx-D, CP D1): **the cap-split fields of the record after `ARMASIDControlMakePool`**, the
pool twin of `P3/UtAsmCapsA` (`UtSlotsA` and the `utRt_*A` field lemmas, which are specific to a retype window).

MakePool changes exactly two cap slots of the (dropped) slot set: the childless parent untyped `x` (its free index
becomes `4096`, the whole block) and the null destination `v`, which receives `AsidPool frame base`. The new pool
page is a ghost-heap `other 12` object at `frame` (A64 P1's `PoolH`) and a member of the pools `Pp`.

* `PoolSlotsA`: where a cap of the slot set after MakePool comes from.
* `poolRt_zombieBndA`, `poolRt_zombieTcbA`, `poolRt_zombieNoVcpuA`, `poolRt_utBlkA`, `poolRt_capTyA`,
  `poolRt_idleAnchorA`, `poolRt_objAllocA`: the fields `zombieBnd`, `zombieTcb`, `zombieNoVcpu`, `utBlk`, `capTy`,
  `idleAnchor`, `objAlloc`.

No named premise: hypotheses only. New module.
-/
import Fl4ProofsA64.P3.UtAsmCapsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **Where a cap of the slot set after MakePool comes from**: an old slot kept, the parent untyped `x` (now full),
or the destination `v` (now the pool cap). -/
def PoolSlotsA (st : machine.Store S) [LawfulStore st] (OS OS' : Set U64) (s s' : S) (x v frame base : U64) :
    Prop :=
  ∀ u ∈ OS', (u ∈ OS ∧ u ≠ x ∧ u ≠ v ∧ capA st s' u = capA st s u) ∨ (u = x ∧ capA st s' u = .Untyped frame 12#u64 4096#u64 false) ∨
    (u = v ∧ capA st s' u = .AsidPool frame base)

variable {OS OS' : Set U64} {s s' : S} {x v frame base : U64}

/-- A zombie of the slot set after MakePool is an old one. -/
theorem poolRt_oldZombieA (F : PoolSlotsA st OS OS' s s' x v frame base) {u q t k : U64} (hu : u ∈ OS')
    (h : capA st s' u = .Zombie q t k) : u ∈ OS ∧ capA st s u = .Zombie q t k := by
  rcases F u hu with ⟨a, -, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
  · exact ⟨a, e.symm.trans h⟩
  · rw [e] at h; cases h
  · rw [e] at h; cases h

theorem poolRt_zombieBndA (h : UtZombieA st OS s) (F : PoolSlotsA st OS OS' s s' x v frame base) :
    UtZombieA st OS' s' := by
  intro y hy q t k e
  obtain ⟨a, b⟩ := poolRt_oldZombieA F hy e
  exact h y a q t k b

theorem poolRt_zombieTcbA {H H' : Heap} (h : ZombieTcbTA st H OS s) (F : PoolSlotsA st OS OS' s s' x v frame base)
    (hH : ∀ t ∈ H.tcbs, t ∈ H'.tcbs) : ZombieTcbTA st H' OS' s' := by
  intro u hu q k e
  obtain ⟨a, b⟩ := poolRt_oldZombieA F hu e
  exact hH q (h u a q k b)

theorem poolRt_zombieNoVcpuA {H : Heap} (h : ZombieTcbNoVcpuA st OS s) (hz : ZombieTcbTA st H OS s)
    (F : PoolSlotsA st OS OS' s s' x v frame base)
    (hm : ∀ t ∈ H.tcbs, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64)) : ZombieTcbNoVcpuA st OS' s' := by
  intro u hu q k e
  obtain ⟨a, b⟩ := poolRt_oldZombieA F hu e
  rw [hm q (hz u a q k b)]
  exact h u a q k b

/-- The new untyped keeps its size bound: `12 ≤ 39`. -/
theorem poolRt_utBlkA (h : UtBlk39A st OS s) (F : PoolSlotsA st OS OS' s s' x v frame base) :
    UtBlk39A st OS' s' := by
  intro u hu q b f d e
  rcases F u hu with ⟨a, -, -, k⟩ | ⟨-, k⟩ | ⟨-, k⟩
  · exact h u a q b f d (k.symm.trans e)
  · rw [k] at e
    simp only [capability.Cap.Untyped.injEq] at e
    obtain ⟨-, rfl, -⟩ := e
    decide
  · rw [k] at e; cases e

/-- The two new caps carry no heap-kind obligation (`Untyped`, `AsidPool`). -/
theorem poolRt_capTyA {H H' : Heap} (h : CapTyA st H OS s) (F : PoolSlotsA st OS OS' s s' x v frame base)
    (hH : ∀ q k, H q = some k → H' q = some k) : CapTyA st H' OS' s' := by
  intro u hu
  rcases F u hu with ⟨uo, -, -, k⟩ | ⟨-, k⟩ | ⟨-, k⟩
  · rw [k]
    obtain ⟨a, b, c, d, f⟩ := h u uo
    exact ⟨fun q b' x' y z w e => hH _ _ (a q b' x' y z w e), fun q b' x' y e => hH _ _ (b q b' x' y e),
      fun q g e => hH _ _ (c q g e), fun q sz e => hH _ _ (d q sz e), f⟩
  · rw [k]
    exact ⟨(fun _ _ _ _ _ _ e => by cases e), (fun _ _ _ _ e => by cases e), (fun _ _ e => by cases e),
      (fun _ _ e => by cases e), (fun _ e => by cases e)⟩
  · rw [k]
    exact ⟨(fun _ _ _ _ _ _ e => by cases e), (fun _ _ _ _ e => by cases e), (fun _ _ e => by cases e),
      (fun _ _ e => by cases e), (fun _ e => by cases e)⟩

/-- The idle-SC anchor is off the parent's block, so off the new full untyped (same block). -/
theorem poolRt_idleAnchorA (h : IdleAnchorOffA (st := st) OS s) (F : PoolSlotsA st OS OS' s s' x v frame base)
    {fi : U64} (hx : x ∈ OS) (hc : capA st s x = .Untyped frame 12#u64 fi false) :
    IdleAnchorOffA (st := st) OS' s' := by
  intro u hu q b f d e
  rcases F u hu with ⟨uo, -, -, k⟩ | ⟨-, k⟩ | ⟨-, k⟩
  · exact h u uo q b f d (k.symm.trans e)
  · have g := k.symm.trans e
    simp only [capability.Cap.Untyped.injEq] at g
    obtain ⟨g1, g2, -, -⟩ := g
    rw [← g1, ← g2]
    exact h x hx frame 12#u64 fi false hc
  · rw [k] at e; cases e

/-- **No joint object meets an untyped's free part after MakePool.** The old joint objects are off the pool block
(`hold`, `hobj`: the dead drop of the childless parent); the new joint objects are the pool page itself.
`hoth`: another untyped is off the block or holds it below its watermark (A64 P1's `pool_utOther`). -/
theorem poolRt_objAllocA {Z Z' : XSetsA} {H H' : Heap} (h : ObjAllocA (st := st) Z H OS s)
    (F : PoolSlotsA st OS OS' s s' x v frame base) {fi : U64} (hx : x ∈ OS)
    (hc : capA st s x = .Untyped frame 12#u64 fi false)
    (hobj : ∀ q bytes, JointObjectA Z' H' q bytes → (JointObjectA Z H q bytes ∧
        (q.val + bytes ≤ frame.val ∨ frame.val + 4096 ≤ q.val)) ∨ (q = frame ∧ bytes = 4096))
    (hoth : ∀ u ∈ OS, u ≠ x → ∀ q b f d, capA st s u = .Untyped q b f d →
      (frame.val + 4096 ≤ q.val ∨ q.val + 2 ^ b.val ≤ frame.val) ∨
        (q.val ≤ frame.val ∧ frame.val + 4096 ≤ q.val + f.val)) :
    ObjAllocA (st := st) Z' H' OS' s' := by
  intro o bytes ho u hu q b f d e
  rcases F u hu with ⟨uo, uxe, -, k⟩ | ⟨ux, k⟩ | ⟨-, k⟩
  · have e0 := k.symm.trans e
    rcases hobj o bytes ho with ⟨old, off⟩ | ⟨rfl, rfl⟩
    · exact h o bytes old u uo q b f d e0
    · rcases hoth u uo uxe q b f d e0 with (g | g) | g
      · left; omega
      · right; left; omega
      · right; right; omega
  · subst ux
    have g := k.symm.trans e
    simp only [capability.Cap.Untyped.injEq] at g
    obtain ⟨g1, g2, g3, -⟩ := g
    rw [← g1, ← g2, ← g3]
    have h12 : (12#u64 : U64).val = 12 := rfl
    have h4096 : (4096#u64 : U64).val = 4096 := rfl
    rcases hobj o bytes ho with ⟨old, off⟩ | ⟨rfl, rfl⟩
    · rw [h12]
      rcases off with g | g
      · left; omega
      · right; left; omega
    · rw [h12, h4096]
      right; right
      omega
  · rw [k] at e; cases e

/-- **`DevUtOffA` after MakePool**: the device untypeds are the old ones; the pool page is off them because the
source untyped is a RAM one (`sep`). -/
theorem poolRt_devUtOffA {Z Z' : XSetsA} {H H' : Heap} {ia ie : Nat} (h : DevUtOffA st Z H OS ia ie s)
    (F : PoolSlotsA st OS OS' s s' x v frame base) {fi : U64} (hx : x ∈ OS)
    (hc : capA st s x = .Untyped frame 12#u64 fi false)
    (hobj : ∀ q bytes, JointObjectA Z' H' q bytes → JointObjectA Z H q bytes ∨ (q = frame ∧ bytes = 4096))
    (hks : ∀ lo hi, RegionOffNodes st Z.Cs s lo hi → RegionOffNodes st Z'.Cs s' lo hi) :
    DevUtOffA st Z' H' OS' ia ie s' := by
  have dv : ∀ u ∈ OS', ∀ q b f, capA st s' u = .Untyped q b f true → u ∈ OS ∧ capA st s u = .Untyped q b f true := by
    intro u hu q b f e
    rcases F u hu with ⟨uo, -, -, k⟩ | ⟨-, k⟩ | ⟨-, k⟩
    · exact ⟨uo, k.symm.trans e⟩
    · rw [k] at e
      simp only [capability.Cap.Untyped.injEq] at e
      exact absurd e.2.2.2 (by simp)
    · rw [k] at e; cases e
  refine ⟨fun u hu q b f e o bytes ho => ?_, fun u hu q b f e => ?_, fun u hu q b f e => ?_,
    fun u hu q b f e w hw q' b' f' e' => ?_⟩
  · obtain ⟨uo, k⟩ := dv u hu q b f e
    rcases hobj o bytes ho with g | ⟨e1, e2⟩
    · exact h.obj u uo q b f k o bytes g
    · subst e2
      have e3 := congrArg UScalar.val e1
      have h12 : (12#u64 : U64).val = 12 := rfl
      rcases h.sep u uo q b f k x hx frame 12#u64 fi hc with d | d
      · left; rw [h12] at d; omega
      · right; omega
  · obtain ⟨uo, k⟩ := dv u hu q b f e
    exact hks _ _ (h.ks u uo q b f k)
  · obtain ⟨uo, k⟩ := dv u hu q b f e
    exact h.idle u uo q b f k
  · obtain ⟨uo, k⟩ := dv u hu q b f e
    rcases F w hw with ⟨wo, -, -, kw⟩ | ⟨-, kw⟩ | ⟨-, kw⟩
    · exact h.sep u uo q b f k w wo q' b' f' (kw.symm.trans e')
    · have g := kw.symm.trans e'
      simp only [capability.Cap.Untyped.injEq] at g
      rw [← g.1, ← g.2.1]
      exact h.sep u uo q b f k x hx frame 12#u64 fi hc
    · rw [kw] at e'; cases e'

end

end

end Fl4ProofsA64.P3
