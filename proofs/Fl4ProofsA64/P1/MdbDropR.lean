/-
P1 (aarch64, gen 126): **the region drop of a childless RAM untyped as a state step** (Architect ruling of gen 126,
item 1; the model of §124's MakePool finding: a childless untyped's region may still hold dead objects of the ghost
heap, so a step that clears the region and rewrites the untyped's cap is over `H.drop (RegionD H lo hi)` and
`OffR lo hi OS`, as the retype's reset).

* **`SysL.dropR`**: at a state `s` with the invoked untyped's placement `SysPlace` (slot `x`), `BlkOK`, `SysL H OS`,
  `SymL`, the region's `DropOK` (dead and unreferenced objects, QueueHeapDrop) and the slot's childlessness, a step
  to `s'` writing only the region `[p, p + 2^sb)` and the slot's two cap words, keeping every cap off the region but
  the slot's, leaving an `Untyped p sb i` cap in the slot (`i ≤ 2^sb`) and every RAM free part of `OffR` reading 0
  (`UtZeroA`), gives `SysL (H.drop R) (OffR …) ∧ SymL (H.drop R) ∧ BlkOK (H.drop R …)` at `s'`.
  `SysZ` by MdbRstZ's `RstF.bn` (the reset's frame from `s`) and `UtRV.mono`; the liveness / layout / cap fields by
  MdbLiveU's `DropF.of`, `UtEnd.drop0`, `UtEnd.sysL0` (the reset's preempted exit, moved out of `untyped.decode.sysLI`
  in this gen: `sysLI`'s statement unchanged, its RAM-reset branch now calls them); `SymL` by MdbLiveS's `sym_end` on
  the same record; `BlkOK` by QueueHeapDrop's `BlkOK.drop` at `s`, then QueueHeapDbg's `blk_of_writesD` with
  QueueRetypeP1's `retype_write_cls` and the debug words kept (`dropR_offDbgW`).
* `x` is any `OS` slot: `SysPlace` is read for the untyped's slot (MakePool's untyped is an extra cap). The untyped
  decode's record `UtDecP` is built at `s` from these facts (`UtDecP.ofDrop`).

Named premises: none. Case facts: none new (`DropOK` is MdbLive's `DropOK.of_liveNamed` at the caller). Threading
hypotheses beyond the ruled shape (listed in the handoff): the current thread runnable at `s` (`live_end`'s `run`),
the slot's cap before / after, childlessness, `i ≤ 2^sb` and `UtZeroA` after (the reset frame's `RstF.bn` inputs).
-/
import Fl4ProofsA64.P1.MdbLiveS
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-- **The untyped decode's record at a drop step's start** (`SysPlace` of the untyped's slot, `BlkOK`, `SysZ`, the
current thread runnable, the slot's cap, the region's `DropOK`). -/
theorem UtDecP.ofDrop {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {x p sb fi : U64} {Ac : Set U64}
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra x)
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (B : SysZ st H Cs OS s)
    (hrun : Runnable (L.mem s (stA (L.curW s)))) (hcx : capA st s x = .Untyped p sb fi false)
    (DK : DropOK st H (RegionD H p.val (p.val + 2 ^ sb.val)) Cs s) :
    UtDecP st H Cs H.frame Rp Nt OS s extra x p sb fi false :=
  { heap := P.heap, os := P.os, win := P.win, ty := P.ty, stz := B.stz, fr := B.fr, cz := B.cz,
    bxi := ⟨Ac, hb.bxi⟩, dbg := XInv.dbg hb.2.2.1, run := hrun, core0 := P.core0, ext := P.ext, src := P.src,
    cap := hcx, slotw := P.slotw, wu := P.wu, drop := fun _ _ => DK, ur := B.ur }

/-- **The drop step's words are no debug-list word of the dropped heap** (the region holds no kept TCB and no node;
the slot's words are cap-slot words, QueueSlotTyEp's `dbg_not_capw`). -/
theorem dropR_offDbgW {s : S} {x p sb : U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64}
    (q : SchedQueuesInv st H.tcbs Cs H.omega H s Q Rq) (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hx : x ∈ OS) (hnode : RegionOffNodes st Cs s p.val (p.val + 2 ^ sb.val))
    (hhole : ∀ q k, (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) q = some k →
      q.val + 2 ^ k.bits ≤ p.val ∨ p.val + 2 ^ sb.val ≤ q.val) :
    ∀ b, Aligned b → ((p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) ∨ b = x ∨ b = wa x 8#u64) →
      ¬ DbgW st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).tcbs Cs s b := by
  intro b _ hb hd
  rcases hb with ⟨h1, h2⟩ | e | e
  · rcases hd with ⟨y, hy, e | e⟩ | ⟨c, hc, e⟩
    · have hf := hH.fits y .tcb (Heap.mem_tcbs_drop.1 hy).1
      have g := hhole y .tcb hy
      simp only [HKind.bits] at hf g
      rw [e, dnA_val' (by omega)] at h1 h2
      omega
    · have hf := hH.fits y .tcb (Heap.mem_tcbs_drop.1 hy).1
      have g := hhole y .tcb hy
      simp only [HKind.bits] at hf g
      rw [e, dpA_val' (by omega)] at h1 h2
      omega
    · rw [e, nodeAt_val (q.nodes c hc) (by rw [debug_val]; omega), debug_val] at h1 h2
      rcases hnode.1 c hc with g | g <;> omega
  · have hn := dbg_not_capw q (Sg := H.frame) (b := b) (by rw [e]; exact hO.cw0 hx)
    refine hn ?_
    rcases hd with ⟨y, hy, e'⟩ | ⟨c, hc, e'⟩
    · exact Or.inl ⟨y, (Heap.mem_tcbs_drop.1 hy).1, e'⟩
    · exact Or.inr ⟨c, hc, e'⟩
  · have hn := dbg_not_capw q (Sg := H.frame) (b := b) (by rw [e]; exact hO.cw hx (by simp) (by simp))
    refine hn ?_
    rcases hd with ⟨y, hy, e'⟩ | ⟨c, hc, e'⟩
    · exact Or.inl ⟨y, (Heap.mem_tcbs_drop.1 hy).1, e'⟩
    · exact Or.inr ⟨c, hc, e'⟩

set_option maxHeartbeats 2000000 in
/-- **A step clearing a childless RAM untyped's region and rewriting its cap keeps `SysL ∧ SymL ∧ BlkOK` over the
dropped heap and `OffR`** (module docstring). -/
theorem SysL.dropR {s s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {x p sb fi i : U64} {ia ie : Nat}
    {Ac : Set U64} (P : SysPlace st H Cs H.frame Rp Nt OS s extra x)
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (DK : DropOK st H (RegionD H p.val (p.val + 2 ^ sb.val)) Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s)))) (hcx : capA st s x = .Untyped p sb fi false)
    (hnd : ∀ G par, TreeA st OS G par s → ∀ y, ¬ Mdb.Desc par y x)
    (w : WritesIn st s s' (fun b => (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) ∨ b = x ∨ b = wa x 8#u64))
    (kc : ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ x → capA st s' y = capA st s y)
    (hcx' : capA st s' x = .Untyped p sb i false) (hi : i.val ≤ 2 ^ sb.val)
    (hUZ : UtZeroA st (OffR p.val (p.val + 2 ^ sb.val) OS) s') :
    SysL st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Cs (OffR p.val (p.val + 2 ^ sb.val) OS) ia ie s' ∧
      SymL st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Cs s' ∧
      BlkOK st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).tcbs Cs
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).omega (H.drop (RegionD H p.val (p.val + 2 ^ sb.val)))
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).frame (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).replies
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).scs (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).ntfns
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).scBits Ac s' := by
  have R := UtDecP.ofDrop P hb B.sys hrun hcx DK
  have F := DropF.of R DK hnd
  have hO := P.os
  obtain ⟨v8, v16, v24⟩ := vals hO P.src
  have hw1 : WritesIn st s s' (fun b => CnW st H.tcbs H.omega H.frame s b ∨
      (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) ∨ PPW st s b) := w.mono fun b hb' => by
    rcases hb' with h | e | e
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inl (by rw [e]; exact hO.cw0 P.src))
    · exact Or.inl (Or.inl (by rw [e]; exact hO.cw P.src (by simp) (by simp)))
  have U := UtEnd.drop0 R F hw1 kc hcx'
  have E := UtEnd.sysL0 R B F U
  obtain ⟨Q, Rq, q⟩ := hb.1
  have hnode := R.stz.2.2 x R.src p sb fi R.cap
  -- the reset's frame from `s`: the link words of every kept slot
  have lk : ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, ∀ k : U64, (k = 16#u64 ∨ k = 24#u64) →
      L.mem s' (wa y k) = L.mem s (wa y k) := by
    intro y hy k hk
    have hyk : (wa y k).val = y.val + k.val := wv (hO.fit y hy.1) (by rcases hk with rfl | rfl <;> simp)
    have hk' : k.val = 16 ∨ k.val = 24 := by rcases hk with rfl | rfl <;> simp
    refine w.mem_eq (hO.al hy.1 (by omega) (by omega)) ?_
    rintro (⟨h1, h2⟩ | e | e)
    · rw [hyk] at h1 h2; rcases hy.2 with g | g <;> omega
    · have e' := congrArg UScalar.val e
      rw [hyk] at e'
      by_cases hyx : y = x
      · subst hyx; omega
      · rcases hO.disj y hy.1 x P.src hyx with g | g <;> omega
    · have e' := congrArg UScalar.val e
      rw [hyk, v8] at e'
      by_cases hyx : y = x
      · subst hyx; omega
      · rcases hO.disj y hy.1 x P.src hyx with g | g <;> omega
  have hf : RstF st (OffR p.val (p.val + 2 ^ sb.val) OS) x s s' :=
    ⟨w.1, w.2.1, kc, fun y hy => ⟨lk y hy _ (Or.inl rfl), lk y hy _ (Or.inr rfl)⟩⟩
  obtain ⟨h1, h2, h3⟩ := RstF.bn hO B.sys.stz B.sys.fr B.sys.cz P.src hcx hnd (R.ur.rin R.src R.cap) hf hcx' hi hUZ
    (not_islN_region q hnode)
  have hR1 : UtRV st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) (OffR p.val (p.val + 2 ^ sb.val) OS) s' := by
    refine UtRV.mono (H := H) (fun y hy => ?_) fun q k hq => (Heap.drop_eq_some.1 hq).2
    by_cases hyx : y = x
    · rw [hyx, hcx']
      have h1 := B.sys.ur x P.src
      rw [hcx] at h1
      exact h1.fi
    · rw [kc y hy hyx]; exact B.sys.ur y hy.1
  -- `BlkOK` over the dropped heap: in the same state, then along the writes
  have hb1 := hb.drop DK
  obtain ⟨⟨Q1, R1, q1⟩, -⟩ := id hb1
  have hD' : DbgTz st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).tcbs Cs s' :=
    DbgTz.of_writes q1.tcbs q1.nodes w (dropR_offDbgW q P.heap hO P.src hnode F.hole) F.kt.1
  have hbk := blk_of_writesD hb1 w.al (fun b hb' => retype_write_cls DK hnode hb'.1 (by
    rcases hb'.2 with h | e | e
    · exact Or.inr (Or.inl h)
    · have h0 := P.slotw.2 0#u64 (by simp) (by simp)
      rw [SFF.wadd0'] at h0
      exact Or.inl (by rw [e]; exact h0)
    · exact Or.inl (by rw [e]; exact P.slotw.2 8#u64 (by simp) (by simp)))) hD'
  obtain ⟨⟨e1, e2, e3⟩, e4, e5, e6, e7, e8, e9, e10⟩ := E
  exact ⟨⟨⟨h1, h2, h3, hR1⟩, e1, e2, e3, e4.cn, e4.bh, e5, e6, e7, e8, e9, e10⟩, sym_end R Y B.ly U, hbk⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
