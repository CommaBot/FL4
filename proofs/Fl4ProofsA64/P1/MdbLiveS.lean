/-
P1 (aarch64, gen 77): **`untyped::decode` keeps `SysL ∧ SymL`** (Architect ruling of 2026-11-28 15:06Z, item 1):
MdbLiveD's debug-list and yield-link symmetry through the retype, so both decode tops of `decode_invocation`
(`cnode_symL`, `untyped_symL`) are on the full bundle.

* **The creation's exact debug-link values** (MdbLiveU, gen 77): `DbgX` (after `j` objects of type 1 at bases
  `b_0, …, b_{j-1}`: node 0's head is `b_{j-1}`, `debug_next b_i = b_{i-1}` (the old head `h` for `i = 0`),
  `debug_prev b_i = b_{i+1}` (null for the last), the old head's `debug_prev` is `b_0`, the new TCBs' affinity and
  `YIELD_TO` words null), stepped by `create_object.dbgX` from MdbUZ's `create_object.tcbV` (the exact values of
  `debug_append`, with gen 77's affinity word) through `lvRG` (`liveR`), kept by `lvDC` (`liveD`). The new TCB's
  affinity is 0 (the zeroed window; `create_object` never writes the affinity word) and `debug_append` reads it, so it
  links the TCB into **core 0's** list — `DbgS.hd`'s affinity clause for core 0 (`0 ∈ Cs`, `UtDecP.core0`) and
  `DbgS.aff` along the new chain both hold.
* **`DbgS.chain`**: `DbgS` over the old TCBs before and the chain's values after (`ChainV`: the old TCBs' `debug_next`
  and affinity words and the other cores' heads kept, the old head's `debug_prev` the first new TCB) give `DbgS` over
  the old and new TCBs — the old head of core 0 has `debug_prev` null and affinity 0 (`DbgS.hd`), so no old link
  points at it and every new TCB's affinity agrees with it. **`YieldS.grow`**: new TCBs' `YIELD_TO` and new SCs'
  `YIELD_FROM` null, old links kept.
* **`sym_end`**: MdbLiveU's creation-end record `UtEnd` (with the kept heap's link targets `KTgt`, `DbgX`) and `SymL`
  at the decode's start give `SymL` over the grown heap (`uw_agree`: MdbLiveC's `LiveAgN`, with gen 77's affinity
  field; `crt_sc0`). The reset's drop: `KTgt.drop` from `DropOK.tl` / `node` / `yto` / `yfrom`.
* Tops: **`untyped.decode.symL`** (MdbLiveU's `untyped.decode.sysLI` with `I := SymL`), and
  **`syscall.decode_invocation.untyped_symL`** — with MdbLiveD's `cnode_symL` both decode tops keep `SysL ∧ SymL`.

Named premises: none new (MdbSysZ's [P] `A64FrameMasks`). Case facts: MdbLive's `SysPlace` / `A64Layout`.
-/
import Fl4ProofsA64.P1.MdbLiveD
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Sg Rp Nt : Set U64}

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-! ## The symmetry facts over fewer objects, and along a creation -/

theorem DbgS.sub {T T' : Set U64} {s : S} (D : DbgS st T Cs s) (h : ∀ y ∈ T', y ∈ T) : DbgS st T' Cs s :=
  ⟨fun y hy => D.dn y (h y hy), fun y hy => D.dp y (h y hy), D.hd, fun y hy => D.aff y (h y hy)⟩

theorem YieldS.sub {T T' Scs Scs' : Set U64} {s : S} (Y : YieldS st T Scs s) (h1 : ∀ y ∈ T', y ∈ T)
    (h2 : ∀ c ∈ Scs', c ∈ Scs) : YieldS st T' Scs' s :=
  ⟨fun c hc => Y.fy c (h2 c hc), fun t ht => Y.yf t (h1 t ht)⟩

/-- **The debug links after `W` TCBs `b 0, …, b (W-1)` put in front of core 0's list** (module docstring), from `s0`
to `s'`. -/
structure ChainV (st : machine.Store S) [L : LawfulStore st] (T1 Cs : Set U64) (s0 s' : S) (b : Nat → U64) (W : Nat) :
    Prop where
  dn : ∀ y ∈ T1, L.mem s' (dnA y) = L.mem s0 (dnA y)
  aff : ∀ y ∈ T1, L.mem s' (affA y) = L.mem s0 (affA y)
  dp : ∀ y ∈ T1, L.mem s' (dpA y) =
    if 0 < W ∧ L.mem s0 (L.nodeAt s0 0#u64 layout.node.DEBUG_TCBS) ≠ 0#u64 ∧
      y = L.mem s0 (L.nodeAt s0 0#u64 layout.node.DEBUG_TCBS) then b 0 else L.mem s0 (dpA y)
  hd : ∀ c ∈ Cs, c ≠ 0#u64 →
    L.mem s' (L.nodeAt s' c layout.node.DEBUG_TCBS) = L.mem s0 (L.nodeAt s0 c layout.node.DEBUG_TCBS)
  hd0 : L.mem s' (L.nodeAt s' 0#u64 layout.node.DEBUG_TCBS) =
    if 0 < W then b (W - 1) else L.mem s0 (L.nodeAt s0 0#u64 layout.node.DEBUG_TCBS)
  new : ∀ i, i < W → L.mem s' (dnA (b i)) =
      (if i = 0 then L.mem s0 (L.nodeAt s0 0#u64 layout.node.DEBUG_TCBS) else b (i - 1)) ∧
    L.mem s' (dpA (b i)) = (if i + 1 < W then b (i + 1) else 0#u64) ∧ L.mem s' (affA (b i)) = 0#u64

set_option maxHeartbeats 1000000 in
/-- **`DbgS` along a chain put in front of core 0's list** (module docstring). -/
theorem DbgS.chain {T1 T' : Set U64} {s0 s' : S} {b : Nat → U64} {W : Nat} (D : DbgS st T1 Cs s0)
    (Z : DbgTz st T1 Cs s0) (h0C : 0#u64 ∈ Cs) (hT0 : ∀ t ∈ T1, t ≠ 0#u64)
    (hT' : ∀ t ∈ T', t ∈ T1 ∨ ∃ i, i < W ∧ t = b i) (V : ChainV st T1 Cs s0 s' b W) : DbgS st T' Cs s' := by
  have hhT : L.mem s0 (L.nodeAt s0 0#u64 layout.node.DEBUG_TCBS) ≠ 0#u64 →
      L.mem s0 (L.nodeAt s0 0#u64 layout.node.DEBUG_TCBS) ∈ T1 := fun g => (Z.dh 0#u64 h0C).ne0 g
  have hh0 := D.hd 0#u64 h0C
  obtain ⟨Vdn, Vaf, Vdp, Vhd, Vh0, Vn⟩ := V
  generalize hh : L.mem s0 (L.nodeAt s0 0#u64 layout.node.DEBUG_TCBS) = h at hhT hh0 Vdp Vh0 Vn
  refine ⟨fun y hy h0' => ?_, fun y hy h0' => ?_, fun c hc h0' => ?_, fun y hy h0' => ?_⟩
  · -- `debug_next`
    rcases hT' y hy with hy1 | ⟨i, hi, rfl⟩
    · rw [Vdn y hy1] at h0' ⊢
      have hzT := (Z.dn y hy1).ne0 h0'
      have hne : ¬ (0 < W ∧ h ≠ 0#u64 ∧ L.mem s0 (dnA y) = h) := by
        rintro ⟨-, hn, e⟩
        have := D.dn y hy1 h0'
        rw [e, (hh0 hn).1] at this
        exact hT0 y hy1 this.symm
      rw [Vdp _ hzT, if_neg hne]; exact D.dn y hy1 h0'
    · obtain ⟨e1, -, -⟩ := Vn i hi
      rw [e1] at h0' ⊢
      by_cases hi0 : i = 0
      · rw [if_pos hi0] at h0' ⊢
        subst hi0
        rw [Vdp h (hhT h0'), if_pos ⟨hi, h0', rfl⟩]
      · rw [if_neg hi0] at h0' ⊢
        rw [(Vn (i - 1) (by omega)).2.1, if_pos (show i - 1 + 1 < W by omega), Nat.sub_add_cancel (by omega)]
  · -- `debug_prev`
    rcases hT' y hy with hy1 | ⟨i, hi, rfl⟩
    · rw [Vdp y hy1] at h0' ⊢
      by_cases e : 0 < W ∧ h ≠ 0#u64 ∧ y = h
      · rw [if_pos e, (Vn 0 e.1).1, if_pos rfl, e.2.2]
      · rw [if_neg e] at h0' ⊢
        have hzT := (Z.dp y hy1).ne0 h0'
        rw [Vdn _ hzT]; exact D.dp y hy1 h0'
    · obtain ⟨-, e2, -⟩ := Vn i hi
      rw [e2] at h0' ⊢
      by_cases hi1 : i + 1 < W
      · rw [if_pos hi1, (Vn (i + 1) hi1).1, if_neg (show i + 1 ≠ 0 by omega), Nat.add_sub_cancel]
      · rw [if_neg hi1] at h0'; exact absurd rfl h0'
  · -- a core's head
    by_cases hc0 : c = 0#u64
    · subst hc0
      rw [Vh0] at h0' ⊢
      by_cases hW : 0 < W
      · rw [if_pos hW]
        obtain ⟨-, e2, e3⟩ := Vn (W - 1) (by omega)
        rw [e2, if_neg (show ¬ (W - 1 + 1 < W) by omega), e3]; exact ⟨rfl, rfl⟩
      · rw [if_neg hW] at h0' ⊢
        rw [Vdp h (hhT h0'), if_neg (fun g => hW g.1), Vaf h (hhT h0')]
        exact hh0 h0'
    · rw [Vhd c hc hc0] at h0' ⊢
      have hzT := (Z.dh c hc).ne0 h0'
      obtain ⟨g1, g2⟩ := D.hd c hc h0'
      have hne : ¬ (0 < W ∧ h ≠ 0#u64 ∧ L.mem s0 (L.nodeAt s0 c layout.node.DEBUG_TCBS) = h) := by
        rintro ⟨-, hn, e⟩
        rw [e, (hh0 hn).2] at g2
        exact hc0 g2.symm
      rw [Vdp _ hzT, if_neg hne, Vaf _ hzT]; exact ⟨g1, g2⟩
  · -- affinity along `debug_next`
    rcases hT' y hy with hy1 | ⟨i, hi, rfl⟩
    · rw [Vdn y hy1] at h0' ⊢
      have hzT := (Z.dn y hy1).ne0 h0'
      rw [Vaf _ hzT, Vaf y hy1]; exact D.aff y hy1 h0'
    · obtain ⟨e1, -, e3⟩ := Vn i hi
      rw [e1] at h0' ⊢
      rw [e3]
      by_cases hi0 : i = 0
      · rw [if_pos hi0] at h0' ⊢
        rw [Vaf h (hhT h0')]; exact (hh0 h0').2
      · rw [if_neg hi0] at h0' ⊢
        exact (Vn (i - 1) (by omega)).2.2

/-- **`YieldS` along a creation** (module docstring): new TCBs' `YIELD_TO` and new SCs' `YIELD_FROM` null, the old
links kept and typed in the old sets. -/
theorem YieldS.grow {T1 Sc1 T' Sc' : Set U64} {s0 s' : S} (Y : YieldS st T1 Sc1 s0)
    (ht : ∀ t ∈ T1, L.mem s0 (yieldA t) ≠ 0#u64 → L.mem s0 (yieldA t) ∈ Sc1)
    (hc : ∀ c ∈ Sc1, L.mem s0 (scYieldFromA c) ≠ 0#u64 → L.mem s0 (scYieldFromA c) ∈ T1)
    (hT' : ∀ t ∈ T', t ∈ T1 ∨ L.mem s' (yieldA t) = 0#u64)
    (hS' : ∀ c ∈ Sc', c ∈ Sc1 ∨ L.mem s' (scYieldFromA c) = 0#u64)
    (vy : ∀ t ∈ T1, L.mem s' (yieldA t) = L.mem s0 (yieldA t))
    (vf : ∀ c ∈ Sc1, L.mem s' (scYieldFromA c) = L.mem s0 (scYieldFromA c)) : YieldS st T' Sc' s' := by
  refine ⟨fun c hc' h0 => ?_, fun t ht' h0 => ?_⟩
  · rcases hS' c hc' with hc1 | e
    · rw [vf c hc1] at h0 ⊢
      rw [vy _ (hc c hc1 h0)]; exact Y.fy c hc1 h0
    · exact absurd e h0
  · rcases hT' t ht' with ht1 | e
    · rw [vy t ht1] at h0 ⊢
      rw [vf _ (ht t ht1 h0)]; exact Y.yf t ht1 h0
    · exact absurd e h0

/-! ## The creation's end -/

set_option maxHeartbeats 1000000 in
/-- **`SymL` at the creation's end** (module docstring). -/
theorem sym_end {H1 H' : Heap} {OS1 : Set U64} {ia ie lo hi : Nat} {s0 s1 s' : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {aligned nt us dest off win : U64}
    (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi dev) (Y : SymL st H Cs s0)
    (LY : A64Layout st H OS ia ie s0)
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) : SymL st H' Cs s' := by
  obtain ⟨Ac, hB⟩ := R.bxi
  have h0 := R.core0
  obtain ⟨hN, hdp1, hhd1, -⟩ :=
    uw_agree R.heap hB (runnable_ne_inactive R.run) h0 U.sub U.hole U.reg U.w1 U.E.fr U.wh
  have hh1 : L.mem s1 (nwA st s1) = L.mem s0 (L.nodeAt s0 0#u64 layout.node.DEBUG_TCBS) := hhd1
  have hn' : L.nodeAt s' 0#u64 layout.node.DEBUG_TCBS = nwA st s1 := nodeAt_of_ksb U.E.fr.1 _ _
  obtain ⟨X1, X2, X3⟩ := U.X
  rw [hh1] at X1 X2 X3
  have hsub : ∀ y ∈ H1.tcbs, y ∈ H.tcbs := fun y hy => U.sub y _ hy
  have hT0 : ∀ t ∈ H1.tcbs, t ≠ 0#u64 := fun t ht => ne0_of_heap LY.h0 (U.sub t _ ht)
  -- the new TCBs: of a type-1 retype
  have hTn : ∀ t ∈ H'.tcbs, t ∈ H1.tcbs ∨ (nt.val = 1 ∧ ∃ i, i < win.val ∧ t = bjA aligned (zA nt.val us) i) :=
    fun t ht => by
      rcases U.ex t _ ht with h | ⟨-, j, hj, rfl, hk⟩
      · exact Or.inl h
      · exact Or.inr ⟨(newKind_kind hk).1 rfl, j, hj, rfl⟩
  refine ⟨?_, YieldS.grow (T1 := H1.tcbs) (Sc1 := H1.scs)
    (Y.yld.sub hsub fun c ⟨z, hz⟩ => ⟨z, U.sub c _ hz⟩) U.kt.2.1 U.kt.2.2
    (fun t ht => (hTn t ht).imp_right fun ⟨h1, i, hi, e⟩ => by rw [e]; exact (X3 i hi h1).2.2.2.1)
    (fun c ⟨z, hz⟩ => by
      cases hc1 : H1 c with
      | none => exact Or.inr (crt_sc0 U.A U.E U.ex c z hz hc1)
      | some k => exact Or.inl ⟨z, heap_kind U.grow hc1 hz⟩)
    (fun t ht => (hN.tcb t ht).2.2.1) fun c hc => (hN.sc c hc).2.2.2.1⟩
  by_cases h1 : nt.val = 1
  · refine DbgS.chain (T1 := H1.tcbs) (b := fun i => bjA aligned (zA nt.val us) i) (W := win.val)
      (Y.dbg.sub hsub) U.kt.1 h0 hT0 (fun t ht => (hTn t ht).imp_right fun g => g.2)
      ⟨fun y hy => (hN.tcb y hy).2.2.2.2, hN.aff, fun y hy => ?_, hN.dbgO, ?_, fun i hi => ?_⟩
    · rw [X2 y hy, hdp1 y hy]
      by_cases e : 0 < win.val ∧ L.mem s0 (L.nodeAt s0 0#u64 layout.node.DEBUG_TCBS) ≠ 0#u64 ∧
          y = L.mem s0 (L.nodeAt s0 0#u64 layout.node.DEBUG_TCBS)
      · rw [if_pos ⟨h1, e⟩, if_pos e]
      · rw [if_neg (fun g => e g.2), if_neg e]
    · rw [hn', X1]; unfold hdX
      by_cases e : 0 < win.val
      · rw [if_pos ⟨h1, e⟩, if_pos e]
      · rw [if_neg (fun g => e g.2), if_neg e]
    · obtain ⟨e1, e2, e3, -⟩ := X3 i hi h1
      exact ⟨e1, e2, e3⟩
  · refine DbgS.chain (T1 := H1.tcbs) (b := fun i => bjA aligned (zA nt.val us) i) (W := 0)
      (Y.dbg.sub hsub) U.kt.1 h0 hT0 (fun t ht => (hTn t ht).imp_right fun g => absurd g.1 h1)
      ⟨fun y hy => (hN.tcb y hy).2.2.2.2, hN.aff, fun y hy => ?_, hN.dbgO, ?_, fun i hi => absurd hi (by omega)⟩
    · rw [X2 y hy, hdp1 y hy, if_neg (fun g => h1 g.1), if_neg (fun g => absurd g.1 (lt_irrefl 0))]
    · rw [hn', X1]; unfold hdX
      rw [if_neg (fun g => h1 g.1), if_neg (lt_irrefl 0)]

/-! ## The tops -/

section top
variable {A : Type _} {ar : machine.Arch A}

/-- **`untyped::decode` keeps `SysL ∧ SymL`** (module docstring): MdbLiveU's `untyped.decode.sysLI` with
`I := SymL` (the error exits keep the start's, every creation's end by `sym_end`), from `SymL` at the start and
**[P] `A64FrameMasks`**. -/
theorem untyped.decode.symL (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0) (Y : SymL st H Cs s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ :=
  untyped.decode.sysLI hA D P B hcap hfm a lbl len buf (fun H' _ s' => SymL st H' Cs s') Y
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ E => sym_end (UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly) Y B.ly E

/-- **The untyped arm of `decode_invocation` keeps `SysL ∧ SymL`** (as MdbLiveD's `untyped_sysL`; with
`cnode_symL` both decode tops are on the full bundle). -/
theorem syscall.decode_invocation.untyped_symL (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0) (Y : SymL st H Cs s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s0 a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  exact untyped.decode.symL hA D P B Y hcap hfm a lbl len buf

end top

end ST
end R
end W7

end

end Fl4ProofsA64.P1
