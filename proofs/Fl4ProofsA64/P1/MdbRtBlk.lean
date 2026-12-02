/-
P1 (aarch64, gen 142, item 1): **`BlkOK` across the untyped decode** (retype and reset), over the grown heap of
MdbLiveU's `UtEnd`.

Route (§145's plan): the x86 port's `RetypeP1Step` (QueueRetypeTcb's `retypeP1Step`, every kind) and
`ResetP1Step` (QueueReset's `resetP1Step_holds`), with their premises (QueueUtRetype's `CreateOK` / `ResetOK`)
derived from the Mdb records instead of P3:
* the reset: MdbUtR's `stZFCRUGB` runs `resetP1Step_holds` at the restart state (`ResetOK` there, as
  `untyped.reset_untyped.wr`), so `BlkOK` holds over the dropped heap at the creation's start; without a reset,
  `UtDecP.blk2` (the restart); a device reset rewrites the cap only (`blk_of_capw`). These are MdbLiveU's
  **`UtEndB.blk`**, given at every creation end by `untyped.decode.sysLB` / MdbGrowN's `sysLNB`.
* the creation from `s1` to `s'` over the kept heap `H1`:
  * no new object (a device retype, an empty window, or a kind without a heap object): QueueRetypeP1's
    `retype_writes` over the hole `[lo, hi)` with no new TCB (`n = 0`); the heap is `H1` (`Heap.drop_eq_self`:
    no kept object meets the hole);
  * new objects: `RetypeP1Step` over the window `[aligned, aligned + win·2^z)` (inside the hole, `UtEnd.whR`) with
    `n = nt`: `DropOK` with nothing to drop (**`DropOK.ofNo`**: the current thread and SC are kept objects, off the
    hole), the write frame from `CrtE.fr` (`RFw`: cap-slot words over `H1` — `H1.frame ⊆ H.frame` —, the window,
    node 0's head and kept TCBs' `DEBUG_PREV` words, all `DbgW`), `WinInit` from `CrtE.zero` (kinds writing no
    memory), MdbLiveU's `UtEndB.wt` (`WinT`: a `Tcb` window's words zero or `TcbInitK` words, MdbUZ's
    `create_object.tcbVK`) and vacuously for `ArmVcpu` / `ArmHighVSpace` (`newKind` = `other`), `DbgLinksOK` from
    `DbgX` and the kept heap's link targets (`KTgt`, `uw_agree`), `WinPlaced` from `CrtA`, `UtArgs.zalA` and
    `A64Layout.ut0`; its heap is `UtEnd`'s `H'` (`grow` / `ex` / `hn` against `RetypeP1Step`'s keep / shape / new).
* **`UtEnd.blk`**: `BlkOK` over `H'` at the creation's end; tops **`untyped.decode.blkI`** (`SysL`, `BlkOK` and any
  further `I` over the grown slot set) and **`untyped.decode.blkN`**.

Named premises: none new (the tops read MdbSysZ's [P] `A64FrameMasks`, as `sysL`). Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbGrowN
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Rp Nt : Set U64}

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-- A heap's frame words over a bigger heap. -/
theorem Heap.frame_sub {H1 : Heap} (hH1 : ∀ q k, H1 q = some k → H q = some k) {b : U64} (hb : b ∈ H1.frame) :
    b ∈ H.frame := by
  obtain ⟨ha, p, k, hp, hk, hin⟩ := hb
  exact ⟨ha, p, k, hH1 p k hp, hk, hin⟩

/-- Dropping addresses that hold no object leaves the heap. -/
theorem Heap.drop_eq_self {H1 : Heap} {D : U64 → Prop} (nD : ∀ q, H1 q ≠ none → ¬ D q) : H1.drop D = H1 := by
  funext q
  by_cases hD : D q
  · have h1 : H1 q = none := by
      by_contra h; exact nD q h hD
    rw [h1]
    cases h : H1.drop D q with
    | none => rfl
    | some k => exact absurd hD (Heap.drop_eq_some.1 h).1
  · exact Heap.drop_of_not hD

/-- **`DropOK` with nothing to drop**: no object of the heap is in `D`, the current thread and SC are objects. -/
theorem DropOK.ofNo {H1 : Heap} {D : U64 → Prop} {s : S} (hH : HeapOK H1) (h0 : H1 0#u64 = none)
    (nD : ∀ q, H1 q ≠ none → ¬ D q) (hcur : L.curW s ∈ H1.tcbs) (hcsc : L.cscW s ∈ H1.scs) :
    DropOK st H1 D Cs s := by
  have ob : ∀ {q : U64} {k : HKind}, H1 q = some k → H1 q ≠ none := fun h => by rw [h]; simp
  have kr : ∀ x, KeptRef H1 D x := fun x hx => nD x hx
  obtain ⟨z, hz⟩ := hcsc
  exact ⟨hH, h0, fun q k hq hD => absurd hD (nD q (ob hq)), nD _ (ob (show H1 (L.curW s) = some .tcb from hcur)),
    nD _ (ob hz), fun _ _ _ p k hp hD => absurd hD (nD p (ob hp)), fun _ _ _ _ _ p k hp hD => absurd hD (nD p (ob hp)),
    fun _ _ _ _ => kr _, fun _ _ _ => kr _, fun _ _ _ => kr _, fun _ _ _ => kr _, fun _ _ _ => kr _,
    fun _ _ _ => kr _, fun _ _ _ => kr _, fun _ _ _ => kr _,
    fun _ _ _ => ⟨kr _, kr _, kr _, kr _, kr _⟩, fun _ _ => ⟨kr _, kr _, kr _⟩⟩

/-- Every 64-bit word. -/
def allW : List U64 := (List.finRange (2 ^ UScalarTy.numBits .U64)).map fun i => (UScalar.mk (BitVec.ofFin i) : U64)

theorem mem_allW (c : U64) : c ∈ allW := List.mem_map.2 ⟨c.bv.toFin, List.mem_finRange _, rfl⟩

open Classical in
/-- `s` with the word `b` taken from `s'` when it is an aligned `B` word. -/
noncomputable def wrB1 (st : machine.Store S) [L : LawfulStore st] (s' : S) (B : U64 → Prop) (b : U64) (s : S) : S :=
  if Aligned b ∧ B b then L.wr s b (L.mem s' b) else s

/-- `s` with the aligned `B` words of the list `l` taken from `s'`. -/
noncomputable def wrB (st : machine.Store S) [L : LawfulStore st] (s' : S) (B : U64 → Prop) : List U64 → S → S
  | [], s => s
  | b :: l, s => wrB st s' B l (wrB1 st s' B b s)

theorem wrB1_spec (s' : S) (B : U64 → Prop) (b : U64) (s : S) :
    L.ksb (wrB1 st s' B b s) = L.ksb s ∧ L.cpu (wrB1 st s' B b s) = L.cpu s ∧
    ∀ c, Aligned c → (b = c → B c → L.mem (wrB1 st s' B b s) c = L.mem s' c) ∧
      (¬ (b = c ∧ B c) → L.mem (wrB1 st s' B b s) c = L.mem s c) := by
  unfold wrB1
  by_cases hb : Aligned b ∧ B b
  · rw [if_pos hb]
    refine ⟨L.ksb_wr _ _ _, L.cpu_wr _ _ _, fun c hc => ⟨fun e _ => ?_, fun hn => ?_⟩⟩
    · rw [L.mem_wr _ _ _ _ hb.1 hc, if_pos e, e]
    · rw [L.mem_wr _ _ _ _ hb.1 hc, if_neg fun e => hn ⟨e, e ▸ hb.2⟩]
  · rw [if_neg hb]
    exact ⟨rfl, rfl, fun c hc => ⟨fun e hB => absurd ⟨e ▸ hc, e ▸ hB⟩ hb, fun _ => rfl⟩⟩

theorem wrB_spec (s' : S) (B : U64 → Prop) : ∀ (l : List U64) (s : S),
    L.ksb (wrB st s' B l s) = L.ksb s ∧ L.cpu (wrB st s' B l s) = L.cpu s ∧
    ∀ c, Aligned c → (c ∈ l → B c → L.mem (wrB st s' B l s) c = L.mem s' c) ∧
      (¬ (c ∈ l ∧ B c) → L.mem (wrB st s' B l s) c = L.mem s c)
  | [], s => ⟨rfl, rfl, fun c _ => ⟨fun h => absurd h (List.not_mem_nil), fun _ => rfl⟩⟩
  | b :: l, s => by
    obtain ⟨k, cp, m⟩ := wrB_spec s' B l (wrB1 st s' B b s)
    obtain ⟨k1, cp1, m1⟩ := wrB1_spec (st := st) s' B b s
    show L.ksb (wrB st s' B l (wrB1 st s' B b s)) = L.ksb s ∧ L.cpu (wrB st s' B l (wrB1 st s' B b s)) = L.cpu s ∧
      ∀ c, Aligned c → (c ∈ b :: l → B c → L.mem (wrB st s' B l (wrB1 st s' B b s)) c = L.mem s' c) ∧
        (¬ (c ∈ b :: l ∧ B c) → L.mem (wrB st s' B l (wrB1 st s' B b s)) c = L.mem s c)
    refine ⟨k.trans k1, cp.trans cp1, fun c hc => ⟨fun hm hB => ?_, fun hn => ?_⟩⟩
    · by_cases hl : c ∈ l
      · exact (m c hc).1 hl hB
      · rw [(m c hc).2 fun g => hl g.1]
        rcases List.mem_cons.1 hm with e | e
        · exact (m1 c hc).1 e.symm hB
        · exact absurd e hl
    · rw [(m c hc).2 fun g => hn ⟨List.mem_cons_of_mem _ g.1, g.2⟩]
      exact (m1 c hc).2 fun g => hn ⟨g.1 ▸ List.mem_cons_self .., g.2⟩

/-- **A write frame `B ∪ A` splits at an intermediate state**: `s` with the `B` words of `s'` (`wrB` over every word). -/
theorem WritesIn.split {s s' : S} {A B : U64 → Prop} (h : WritesIn st s s' (fun b => B b ∨ A b)) :
    ∃ s'' : S, WritesIn st s s'' B ∧ WritesIn st s'' s' A := by
  obtain ⟨k, cp, m⟩ := wrB_spec (st := st) s' B allW s
  refine ⟨wrB st s' B allW s, ⟨k, cp, fun c hc hB => (m c hc).2 fun g => hB g.2⟩,
    ⟨h.1.trans k.symm, h.2.1.trans cp.symm, fun c hc hA => ?_⟩⟩
  by_cases hB : B c
  · exact ((m c hc).1 (mem_allW c) hB).symm
  · rw [(m c hc).2 fun g => hB g.2]; exact h.2.2 c hc fun g => g.elim hB hA

set_option maxHeartbeats 4000000 in
/-- **`BlkOK` at a creation's end over the grown heap** (module docstring). -/
theorem UtEnd.blk {H1 H' : Heap} {OS1 : Set U64} {ia ie lo hi : Nat} {s0 s1 s' : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {aligned nt us dest off win : U64}
    (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi dev) (LY : A64Layout st H OS ia ie s0)
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hw : win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win)
    (UB : UtEndB st Cs H1 s1 s' dev aligned nt us win) :
    ∃ Ac', BlkOK st H'.tcbs Cs H'.omega H' H'.frame H'.replies H'.scs H'.ntfns H'.scBits Ac' s' := by
  obtain ⟨Ac1, hb1⟩ := UB.blk
  obtain ⟨Ac, hB⟩ := R.bxi
  have h0 := R.core0
  have hH1 : HeapOK H1 := U.hp1
  have h01 : H1 0#u64 = none := by
    cases e : H1 0#u64 with
    | none => rfl
    | some k => have := U.sub _ _ e; rw [LY.h0] at this; cases this
  obtain ⟨hN, hdp1, hhd1, -⟩ :=
    uw_agree R.heap hB (runnable_ne_inactive R.run) h0 U.sub U.hole U.reg U.w1 U.E.fr U.wh
  have hh1 : L.mem s1 (nwA st s1) = L.mem s0 (L.nodeAt s0 0#u64 layout.node.DEBUG_TCBS) := hhd1
  obtain ⟨X1, X2, X3⟩ := U.X
  have KT := U.kt.1
  have hk1 : L.ksb s1 = L.ksb s0 := U.w1.1
  have hk' : L.ksb s' = L.ksb s1 := U.E.fr.1
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
  -- the kept objects are off every sub-range of the hole
  have nD : ∀ lo' hi' : Nat, lo ≤ lo' → hi' ≤ hi → ∀ q, H1 q ≠ none → ¬ RegionD H1 lo' hi' q :=
    fun lo' hi' g1 g2 q hq hD => by
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hq
      unfold RegionD MeetsR at hD
      rw [hk] at hD
      simp only [Option.elim] at hD
      rcases U.hole q k hk with g | g
      · exact hD (Or.inl (by omega))
      · exact hD (Or.inr (by omega))
  have hnode : ∀ (s2 : S) (lo' hi' : Nat), L.ksb s2 = L.ksb s0 → lo ≤ lo' → hi' ≤ hi → RegionOffNodes st Cs s2 lo' hi' :=
      fun s2 lo' hi' hk2 g1 g2 => by
    have hr := U.reg
    unfold RegionOffNodes LawfulStore.nodeBase at hr ⊢
    rw [hk2]
    exact ⟨fun c hc => (hr.1 c hc).imp (fun g => by omega) (fun g => by omega),
      hr.2.imp (fun g => by omega) (fun g => by omega)⟩
  -- the creation's write frame: the seven TCB slots' words (written first, `WritesIn.split`; no invariant reads
  -- them, `W7.blk_of_capw`), then the x86-shaped frame of `RetypeP1Step`
  have hfr : ∀ lo' hi' : Nat, (WKA nt → lo' ≤ aligned.val ∧ aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ hi') →
      ∃ s2 : S, (∃ Ac2, BlkOK st H1.tcbs Cs H1.omega H1 H1.frame H1.replies H1.scs H1.ntfns H1.scBits Ac2 s2) ∧
        L.ksb s2 = L.ksb s0 ∧
        WritesIn st s2 s' (fun b => Fl4ProofsA64.P1.CapW (Heap.tcbs H1) (Heap.omega H1) (Heap.frame H1) b ∨
          (lo' ≤ b.val ∧ b.val < hi') ∨ DbgW st (Heap.tcbs H1) Cs s2 b) := fun lo' hi' hwin => by
    have w : WritesIn st s1 s' (fun b => W7.TLow H1.tcbs b ∨ (Fl4ProofsA64.P1.CapW (Heap.tcbs H1) (Heap.omega H1)
        (Heap.frame H1) b ∨ (lo' ≤ b.val ∧ b.val < hi') ∨ DbgW st (Heap.tcbs H1) Cs s1 b)) := U.E.fr.mono fun b hb => by
      rcases hb with hc | ⟨hwk, g1, g2⟩ | e | ⟨t, ht, e⟩
      · rcases hc with hT | ⟨hm, hn⟩
        · exact Or.inl hT
        · exact Or.inr (Or.inl (Or.inr ⟨hm, fun hf => hn (Heap.frame_sub U.sub hf)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by have := (hwin hwk).1; omega, by have := (hwin hwk).2; omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0#u64, h0, e⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inr e⟩)))
    obtain ⟨s2, w12, w2⟩ := WritesIn.split w
    exact ⟨s2, ⟨Ac1, (blk_of_capw hb1 w12 fun b hb => Or.inl hb).1⟩, w12.1.trans hk1,
      w2.mono fun b hb => hb.imp id (Or.imp id (DbgW.ksb w12.1.symm))⟩
  -- the debug links after the creation
  have hdl : ∀ (lo' hi' n : Nat), lo ≤ lo' → hi' ≤ hi → (nt.val = 1 → 0 < win.val → n = 1) → (n = 1 → nt.val = 1) →
      DbgLinksOK st H1 Cs s' lo' hi' aligned.val (2 ^ (zA nt.val us).val) win.val n := by
    intro lo' hi' n g1 g2 hn1 hn2
    have ref : ∀ x, Tz H1.tcbs x → NewTcbRef H1 lo' hi' aligned.val (2 ^ (zA nt.val us).val) win.val n x :=
      fun x hx => hx.elim Or.inl fun ht =>
        Or.inr (Or.inl ⟨ht, nD lo' hi' g1 g2 x (by rw [show H1 x = some .tcb from ht]; simp)⟩)
    have newR : ∀ i, i < win.val → n = 1 →
        NewTcbRef H1 lo' hi' aligned.val (2 ^ (zA nt.val us).val) win.val n (bjA aligned (zA nt.val us) i) :=
      fun i hi hn => Or.inr (Or.inr ⟨hn, i, hi, (bj_facts hi hfit).1⟩)
    refine ⟨fun y hy hy0 => ?_, fun c hc => ?_⟩
    · rcases hy with h | ⟨hyT, -⟩ | ⟨hn, j, hj, hv⟩
      · exact absurd h hy0
      · refine ⟨?_, ?_⟩
        · rw [(hN.tcb y hyT).2.2.2.2]; exact ref _ (KT.dn y hyT)
        · rw [X2 y hyT]
          split_ifs with hc
          · exact newR 0 hc.2.1 (hn1 hc.1 hc.2.1)
          · rw [hdp1 y hyT]; exact ref _ (KT.dp y hyT)
      · have hnt := hn2 hn
        have hy : y = bjA aligned (zA nt.val us) j := UScalar.eq_of_val_eq (by rw [hv, (bj_facts hj hfit).1])
        subst hy
        obtain ⟨Dn, Dp, -⟩ := X3 j hj hnt
        refine ⟨?_, ?_⟩
        · rw [Dn]
          split_ifs
          · rw [hh1]; exact ref _ (KT.dh 0#u64 h0)
          · exact newR (j - 1) (by omega) hn
        · rw [Dp]
          split_ifs with hc
          · exact newR (j + 1) hc hn
          · exact Or.inl rfl
    · by_cases hc0 : c = 0#u64
      · subst hc0
        rw [show L.nodeAt s' 0#u64 layout.node.DEBUG_TCBS = nwA st s1 from nodeAt_of_ksb hk' _ _, X1]
        unfold hdX
        split_ifs with hc
        · exact newR (win.val - 1) (by omega) (hn1 hc.1 hc.2)
        · rw [hh1]; exact ref _ (KT.dh 0#u64 h0)
      · rw [hN.dbgO c hc hc0]; exact ref _ (KT.dh c hc)
  by_cases hnew : dev = false ∧ 0 < win.val ∧ (newKind nt.val us.val).isSome
  · -- new objects: `RetypeP1Step` over the window
    obtain ⟨hd, hwin, hks⟩ := hnew
    subst hd
    obtain ⟨reset, hU⟩ : ∃ reset, UtArgs st s0 extra slot p sb fi false reset aligned nt us dest off win := by
      rcases hw with h | h
      · omega
      · exact h
    have hwh := U.whR rfl
    have hA0 : 0 < aligned.val := lt_of_lt_of_le (LY.ut0 slot R.src p sb fi R.cap) U.A.pa
    have hbits : ∀ kd, newKind nt.val us.val = some kd → kd.bits = (zA nt.val us).val :=
      fun kd hk => newKind_bitsA hk U.A.hn X.us64
    obtain ⟨s2, ⟨Ac2, hb2⟩, hk2, w2⟩ := hfr _ _ fun _ => ⟨le_rfl, le_rfl⟩
    obtain ⟨H'', Ac', hbH, hkeep, hsh, hnewH, -⟩ :=
      (retypeP1Step : RetypeP1Step st s2 s' H1 Cs Ac2 aligned.val (aligned.val + win.val * 2 ^ (zA nt.val us).val)
        aligned.val (2 ^ (zA nt.val us).val) win.val nt.val us.val) hb2 le_rfl le_rfl
        (fun kd hk => by rw [hbits kd hk])
        (DropOK.ofNo hH1 h01 (nD _ _ hwh.1 hwh.2) hb2.1.choose_spec.choose_spec.curT hb2.2.2.1.2.2.cur)
        (hnode s2 _ _ hk2 hwh.1 hwh.2) w2
        (fun _ hno b hba g1 g2 => by
          by_cases hwk : WKA nt
          · rcases hwk with e1 | e12 | e14
            · rcases UB.wt rfl e1 b hba g1 g2 with h | ⟨i, hi, K, hK, e⟩
              · exact Or.inl h
              · exact Or.inr ⟨e1, i, hi, K, hK, e⟩
            · exact absurd (show newKind nt.val us.val = some (.other 12) by rw [e12]; simp [newKind]) (hno 12)
            · exact absurd (show newKind nt.val us.val = some (.other 13) by rw [e14]; simp [newKind]) (hno 13)
          · exact Or.inl (U.E.zero rfl hwk b hba g1 g2))
        (hdl _ _ nt.val hwh.1 hwh.2 (fun h _ => h) id)
        ⟨fun kd hk => by
          rw [hbits kd hk]; exact ⟨(UtArgs.zalA R.ty R.ext R.cap R.utv hU).1, Nat.mod_self _⟩,
          hfit, hA0, fun h5 => U.A.sc h5⟩ h0
    have e : H'' = H' := by
      funext q
      cases h : H' q with
      | some k =>
        rcases U.ex q k h with h1 | ⟨-, j, hj, rfl, hk⟩
        · refine hkeep q k h1 fun hm => ?_
          rcases U.hole q k h1 with g | g
          · exact hm (Or.inl (by omega))
          · exact hm (Or.inr (by omega))
        · exact hnewH _ ⟨j, hj, (bj_facts hj hfit).1⟩ k hk
      | none =>
        cases h2 : H'' q with
        | none => rfl
        | some kd =>
          exfalso
          rcases hsh q kd h2 with ⟨h1, -⟩ | ⟨⟨j, hj, hv⟩, hk⟩
          · rw [U.grow q kd h1] at h; cases h
          · have hq : q = bjA aligned (zA nt.val us) j := UScalar.eq_of_val_eq (by rw [hv, (bj_facts hj hfit).1])
            rw [hq, U.hn rfl j hj kd hk] at h; cases h
    subst e
    exact ⟨Ac', hbH⟩
  · -- no new object: the hole's words only, over `H1`
    have e : H' = H1 := by
      funext q
      cases h : H' q with
      | some k =>
        rcases U.ex q k h with h1 | ⟨hd, j, hj, -, hk⟩
        · exact h1.symm
        · exact absurd ⟨hd, by omega, by rw [hk]; rfl⟩ hnew
      | none =>
        cases h1 : H1 q with
        | none => rfl
        | some k => rw [U.grow q k h1] at h; cases h
    have hn1 : nt.val = 1 → 0 < win.val → (0 : Nat) = 1 := fun h1 hw0 => by
      exfalso
      cases hd : dev
      · exact hnew ⟨hd, hw0, by rw [h1]; rfl⟩
      · rcases hw with h | ⟨reset, hU⟩
        · omega
        · exact (UtArgs.devTS hU hd).1 h1
    obtain ⟨s2, ⟨Ac2, hb2⟩, hk2, w2⟩ := hfr lo hi U.wh
    obtain ⟨hbD, -⟩ := retype_writes (H := H1) (Cs := Cs) (by decide : (0 : Nat) ≠ 1) hb2
      (DropOK.ofNo hH1 h01 (nD lo hi le_rfl le_rfl) hb2.1.choose_spec.choose_spec.curT hb2.2.2.1.2.2.cur)
      (hnode s2 lo hi hk2 le_rfl le_rfl) w2 (hdl lo hi 0 le_rfl le_rfl hn1 (fun h => absurd h (by decide)))
    rw [Heap.drop_eq_self (nD lo hi le_rfl le_rfl)] at hbD
    rw [e]
    exact ⟨Ac2, hbD⟩

section top
variable {A : Type _} {ar : machine.Arch A}

/-- **`untyped::decode` ends with `SysL`, `BlkOK` and any further `I`** over the grown heap and slot set (every
creation end by `UtEnd.blk`, the error exits at the decode's start). -/
theorem untyped.decode.blkIH (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) (I : Heap → Set U64 → S → Prop) (hI0 : I H OS s0)
    (hI : ∀ (H1 H' : Heap) (OS1 : Set U64) (s1 s' : S) (lo hi : Nat) (aligned nt us dest off win : U64),
      UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win → UtX H H1 lo hi us →
        (win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) →
        (H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
          hi = p.val + 2 ^ sb.val)) →
        WinHi st s' aligned nt us win.val → I H' (OS1 ∪ NewSl dev nt us aligned win) s') :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧
        (∃ Ac', BlkOK st H'.tcbs Cs H'.omega H' H'.frame H'.replies H'.scs H'.ntfns H'.scBits Ac' s') ∧
        I H' OS' s' ⦄ := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  refine WP.spec_mono (untyped.decode.sysLNBH hA D P B hcap hfm a lbl len buf
    (fun H' OS' s' => (∃ Ac', BlkOK st H'.tcbs Cs H'.omega H' H'.frame H'.replies H'.scs H'.ntfns H'.scBits Ac' s') ∧
      I H' OS' s') ⟨R.blk, hI0⟩
    fun H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp UB WH =>
      ⟨UtEnd.blk R B.ly E X hw UB, hI H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp WH⟩) ?_
  rintro ⟨r, s', a'⟩ ⟨H', OS', B', hb', hI'⟩
  exact ⟨H', OS', B', hb', hI'⟩

/-- Project the original post from the shared creation proof. -/
theorem untyped.decode.blkI (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) (I : Heap → Set U64 → S → Prop) (hI0 : I H OS s0)
    (hI : ∀ (H1 H' : Heap) (OS1 : Set U64) (s1 s' : S) (lo hi : Nat) (aligned nt us dest off win : U64),
      UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win → UtX H H1 lo hi us →
        (win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) →
        (H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
          hi = p.val + 2 ^ sb.val)) →
        I H' (OS1 ∪ NewSl dev nt us aligned win) s') :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧
        (∃ Ac', BlkOK st H'.tcbs Cs H'.omega H' H'.frame H'.replies H'.scs H'.ntfns H'.scBits Ac' s') ∧
        I H' OS' s' ⦄ :=
  untyped.decode.blkIH hA D P B hcap hfm a lbl len buf I hI0
    fun H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp _ =>
      hI H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp

/-- **`untyped::decode` ends with `SysL` and `BlkOK`** over the same heap and slot set (`blkI` with no further fact):
the retype's and the reset's `BlkOK`. -/
theorem untyped.decode.blkN (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧
        ∃ Ac', BlkOK st H'.tcbs Cs H'.omega H' H'.frame H'.replies H'.scs H'.ntfns H'.scBits Ac' s' ⦄ :=
  WP.spec_mono (untyped.decode.blkI hA D P B hcap hfm a lbl len buf (fun _ _ _ => True) trivial
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) fun _ ⟨H', OS', B', hb', _⟩ => ⟨H', OS', B', hb'⟩

end top

end ST
end R
end W7

end

end Fl4ProofsA64.P1
