/-
P1 (aarch64, gen 128): **ASIDControl MakePool, the pool object** (Architect ruling of gen 128, item 3, first half;
crates/fl4-core/src/arch/aarch64/vspace.rs, `vspace.decode`'s `AsidControl` arm).

After MdbPoolM's `poolDropR` the untyped `x` (in `extra[0]`) holds `Untyped p sb 2^sb false` and its region is
cleared; MakePool then inserts `AsidPool p base` as `x`'s child into the looked-up slot `val`. The pool object is a
ghost-heap `other` object of the region's size at `p`.

* **`DropF.slotCov`** (the ruling's open check, settled): a `SlotCov` slot (a slot of a CNode cap held by an `OS`
  slot — `lookup_target_slot`'s result by MdbCovL's `lookup_tgt_cov`) lies off the dropped region, so it is an `OffR`
  slot: the holding slot is non-null (`DropF.nn`), not the untyped's, so its CNode cap's object is in the dropped heap
  (`DropF.kp` over MdbBufH's `CnOmega`) and off the region (`DropF.hole`); the slot lies inside that object.
* **`TreeA.noDescN`**: MdbTreeA's `ensure_no_children.noDesc` from its fact (the first `NEXT` not in the region,
  `¬ InU`), **`InU.pool`**: that fact along a step keeping `x`'s `NEXT` and every other cap, `x`'s untyped's free
  index changed (MdbUt's `sra_ut_congr`): childlessness after the drop, over `OffR`.
* **`pool_utOther`**: against another untyped `y` the region is disjoint from `y`'s or inside `y`'s used part
  (MdbTreeA's `UtInvA.drange` / `inc`, as MdbVUR's `vuG`; `y` below `x` excluded by childlessness).
* **`LiveQ.monoK`**: MdbLiveC's `LiveQ.mono` read only at the live kinds (no `other` object is live).
* **`SysL.growO`**: at a fixed state, `SysL ∧ SymL ∧ BlkOK` over `H1` with `x`'s untyped full and childless and no
  `H1` object meeting the region give the same over **`PoolH H1 p sb`** (`H1` with `other sb` at `p`), with
  `HeapOK` and `OSOK` over it: `BlkOK` by QueueHeapAddO's `BlkOK.addOther` (`AddOKP` from the hole, `UtRV`'s
  alignment, `A64Layout.ut0`, `KsOffA`), `ValidUntypedA` / `UtRV` by `pool_utOther`, the rest over equal sets
  (`AddOKP.tcbs_eq` …) or a growing heap (`CnOP.grow`, `FrObj`).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbPoolM
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}

/-! ## The target slot off the region -/

set_option maxHeartbeats 1000000 in
/-- **A `SlotCov` slot lies off a dropped region** (module docstring). -/
theorem DropF.slotCov {s : S} {slot p sb : U64} (F : DropF st H Cs OS s slot p sb) (hH : HeapOK H)
    (hC : CnOmega st H OS s) (hcs : ∀ q r g b, capA st s slot ≠ .CNode q r g b) {y : U64} (hy : y ∈ OS)
    (h : SlotCov st OS s y) : y ∈ OffR p.val (p.val + 2 ^ sb.val) OS := by
  obtain ⟨z, hz, q, r, g, b, hcz, i, hi, e⟩ := h
  have hz0 : capA st s z ≠ .Null := by rw [hcz]; exact fun h => by cases h
  have hzx : z ≠ slot := fun e' => hcs q r g b (e' ▸ hcz)
  have hcn := F.kp z (F.nn z hz hz0) hzx (hC z hz)
  rw [hcz] at hcn
  have hq := hcn.1 q r g b rfl
  have hq' := F.sub _ _ hq
  have hf := hH.fits q _ hq'
  have hl := hH.lt64 q _ hq'
  have ho := F.hole _ _ hq
  simp only [HKind.bits] at hf hl ho
  rw [Nat.mod_eq_of_lt (by omega)] at hi
  have hK : 2 ^ (r.val + 5) = 2 ^ r.val * 32 := by rw [pow_add]; norm_num
  have h1 : i.val * 32 < 2 ^ 64 := by omega
  have h2 : q.val + i.val * 32 < 2 ^ 64 := by omega
  have hv : y.val = q.val + i.val * 32 := by
    rw [e]; unfold slotIdx
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  refine ⟨hy, ?_⟩
  rcases ho with g1 | g1
  · left; omega
  · right; omega

/-! ## Childlessness after the drop -/

section nd
variable {G : List (List U64)} {par : U64 → Option U64}

/-- **No descendant from `ensure_no_children`'s fact** (MdbTreeA's `noDesc`, from `¬ InU` of the first `NEXT`). -/
theorem TreeA.noDescN {s : S} (h : TreeA st OS G par s) {u p b i : U64} {d : Bool} (hu : u ∈ OS)
    (hc : capA st s u = .Untyped p b i d) (hn : ¬ InU st OS s (.Untyped p b i d) (NxA st s u)) :
    ∀ y, ¬ Mdb.Desc par y u := by
  intro y hy
  have huG : u ∈ G.flatten := (h.lk.members u).2 ⟨hu, by rw [hc]; exact fun e => by cases e⟩
  obtain ⟨ch, hch, huc⟩ := List.mem_flatten.1 huG
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem huc
  obtain ⟨dd, rest, hpost, hd⟩ := h.tree.seg ch hch pre u post hsplit
  have hyd := (hd y).1 hy
  cases dd with
  | nil => simp at hyd
  | cons d0 d' =>
    have e : ch = pre ++ u :: d0 :: (d' ++ rest) := by rw [hsplit, hpost]; simp
    have hn' := nx_split h.lk hch e
    exact hn (by rw [hn']; exact h.inU_desc hu hc ((hd d0).2 (by simp)))

end nd

/-- **`ensure_no_children`'s fact along a step** keeping `x`'s `NEXT` and every other cap of a smaller slot set, `x`'s
untyped's free index changed (module docstring). -/
theorem InU.pool {OS1 : Set U64} (hs : OS1 ⊆ OS) {s0 s : S} {x p sb fi n : U64} {d : Bool}
    (hn : ¬ InU st OS s0 (.Untyped p sb fi d) (NxA st s0 x)) (hN : NxA st s x = NxA st s0 x)
    (hc0 : capA st s0 x = .Untyped p sb fi d) (hc : capA st s x = .Untyped p sb n d)
    (hk : ∀ z ∈ OS1, z ≠ x → capA st s z = capA st s0 z) :
    ¬ InU st OS1 s (.Untyped p sb n d) (NxA st s x) := by
  rintro ⟨hm, hr⟩
  rw [hN] at hm hr
  refine hn ⟨hs hm, ?_⟩
  by_cases e : NxA st s0 x = x
  · rw [e] at hr ⊢
    rw [hc] at hr
    rw [hc0]
    rwa [sra_ut_congr p sb n fi d d (c' := .Untyped p sb fi d) (by rw [physA_ut, physA_ut])
      (by rw [ptrA_ut, ptrA_ut]) (by rw [sizeA_ut, sizeA_ut])] at hr
  · rw [hk _ hm e] at hr
    rwa [sra_ut_congr p sb n fi d d rfl rfl rfl] at hr

/-! ## The new object against the other untypeds -/

/-- **The region against another untyped** (module docstring): disjoint from its region, or inside its used part. -/
theorem pool_utOther {H1 : Heap} {OS1 : Set U64} {s : S} (B : SysZ st H1 Cs OS1 s) {x p sb fi : U64}
    (hx : x ∈ OS1) (hcx : capA st s x = .Untyped p sb fi false)
    (hnd : ∀ G par, TreeA st OS1 G par s → ∀ y, ¬ Mdb.Desc par y x)
    {y p' b' i' : U64} {d : Bool} (hy : y ∈ OS1) (hyx : y ≠ x) (hcy : capA st s y = .Untyped p' b' i' d) :
    (p.val + 2 ^ sb.val ≤ p'.val ∨ p'.val + 2 ^ b'.val ≤ p.val) ∨
      (p'.val ≤ p.val ∧ p.val + 2 ^ sb.val ≤ p'.val + i'.val) := by
  obtain ⟨G, par, hT⟩ := B.stz.1.1.tu
  have hU := hT.ut
  have R : ∀ z ∈ OS1, ∀ p b i d, capA st s z = .Untyped p b i d →
      baseA (capA st s z) = p.val ∧ topA (capA st s z) = p.val + 2 ^ b.val - 1 ∧ p.val + 2 ^ b.val ≤ 2 ^ 64 :=
    fun z hz p b i d h => by
      rw [h]
      exact ut_rangeA (capA_ut_b h) (by
        have := hU.reg z hz (by rw [h]; exact physA_ut _ _ _ _); rwa [h] at this)
  obtain ⟨xb, xt, -⟩ := R x hx p sb fi false hcx
  obtain ⟨yb, yt, -⟩ := R y hy p' b' i' d hcy
  have hb1 : 1 ≤ 2 ^ b'.val := Nat.one_le_two_pow
  have hsb1 : 1 ≤ 2 ^ sb.val := Nat.one_le_two_pow
  by_cases hD : DisjA (capA st s x) (capA st s y)
  · unfold DisjA at hD
    rw [xb, xt, yb, yt] at hD
    left; omega
  · rcases hU.drange y hy p' b' i' d hcy x hx (fun e => hyx e.symm) (by rw [hcx]; exact physA_ut _ _ _ _) hD
      with g | g
    · obtain ⟨-, g2, g3⟩ := hU.inc y hy p' b' i' d hcy x g
      rw [xb] at g2
      rw [xt] at g3
      right; omega
    · exact absurd g (hnd G par hT y)

/-! ## Liveness over the grown heap -/

/-- **`LiveQ.mono` at the live kinds only** (module docstring). -/
theorem LiveQ.monoK {H' : Heap} {s : S} {q : U64}
    (hK : ∀ q k, H' q = some k → (∀ z, k ≠ .other z) → H q = some k) (hl : LiveQ st H' Cs s q) :
    LiveQ st H Cs s q := by
  rcases hl with ⟨hk, hT⟩ | ⟨hk, he⟩ | ⟨hk, hn⟩ | ⟨hk, hr⟩ | ⟨hk, hS⟩
  · refine LiveQ.tcb (hK _ _ hk (fun _ h => by cases h)) ?_
    rcases hT with a | a | a | a | a | ⟨⟨y, hy, a⟩ | a⟩ | ⟨c, ⟨z, hc⟩, a⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨y, hK y .tcb hy (fun _ h => by cases h),
        a⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr a))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, ⟨z, hK c (.sc z) hc (fun _ h => by cases h)⟩,
        a⟩)))))
  · exact Or.inr (Or.inl ⟨hK _ _ hk (fun _ h => by cases h), he⟩)
  · exact LiveQ.ntfn (hK _ _ hk (fun _ h => by cases h)) hn
  · exact LiveQ.reply (hK _ _ hk (fun _ h => by cases h)) hr
  · obtain ⟨z, hz⟩ := hk
    refine LiveQ.sc ⟨z, hK _ _ hz (fun _ h => by cases h)⟩ ?_
    rcases hS with a | a | a | a | a | ⟨t, ht, a⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, hK t .tcb ht (fun _ h => by cases h), a⟩))))

/-! ## The pool object -/

/-- **`H1` with the pool object**: an `other` object of `sb` bits at `p`. -/
noncomputable abbrev PoolH (H1 : Heap) (p : U64) (sb : Nat) : Heap := H1.add (· = p) (.other sb)

set_option maxHeartbeats 4000000 in
/-- **The pool object at a fixed state** (module docstring). -/
theorem SysL.growO {H1 : Heap} {OS1 : Set U64} {s : S} (hH : HeapOK H1) (hO : OSOK H1.tcbs H1.omega H1.frame OS1)
    (hb : BlkOK st H1.tcbs Cs H1.omega H1 H1.frame H1.replies H1.scs H1.ntfns H1.scBits Ac s)
    (B : SysL st H1 Cs OS1 ia ie s) (Y : SymL st H1 Cs s) {x p sb fi : U64} (hx : x ∈ OS1)
    (hcx : capA st s x = .Untyped p sb fi false) (hfi : fi.val = 2 ^ sb.val)
    (hnd : ∀ G par, TreeA st OS1 G par s → ∀ y, ¬ Mdb.Desc par y x)
    (hole : ∀ q k, H1 q = some k → q.val + 2 ^ k.bits ≤ p.val ∨ p.val + 2 ^ sb.val ≤ q.val) :
    SysL st (PoolH H1 p sb.val) Cs OS1 ia ie s ∧ SymL st (PoolH H1 p sb.val) Cs s ∧
      BlkOK st (PoolH H1 p sb.val).tcbs Cs (PoolH H1 p sb.val).omega (PoolH H1 p sb.val)
        (PoolH H1 p sb.val).frame (PoolH H1 p sb.val).replies (PoolH H1 p sb.val).scs (PoolH H1 p sb.val).ntfns
        (PoolH H1 p sb.val).scBits Ac s ∧
      HeapOK (PoolH H1 p sb.val) ∧ OSOK (PoolH H1 p sb.val).tcbs (PoolH H1 p sb.val).omega
        (PoolH H1 p sb.val).frame OS1 ∧ PoolH H1 p sb.val p = some (.other sb.val) := by
  obtain ⟨⟨hal, h47, -⟩, -⟩ := B.sys.ur x hx p sb fi false hcx
  obtain ⟨G, par, hT⟩ := B.sys.stz.1.1.tu
  have hfit : p.val + 2 ^ sb.val ≤ 2 ^ 64 := by
    have := hT.ut.reg x hx (by rw [hcx]; exact physA_ut _ _ _ _)
    rw [hcx] at this
    exact (ut_rangeA (capA_ut_b hcx) this).2.2
  have hro := B.sys.stz.2.2 x hx p sb fi hcx
  have hp0 : 0 < p.val := B.ly.ut0 x hx p sb fi hcx
  have hb1 : 1 ≤ 2 ^ sb.val := Nat.one_le_two_pow
  have hfr : H1 p = none := by
    cases e : H1 p with
    | none => rfl
    | some k =>
      have := hole p k e
      have := @Nat.one_le_two_pow k.bits
      omega
  have A : AddOKP st H1 (· = p) (.other sb.val) Cs s :=
    { fresh := fun q e => by rw [show q = p from e]; exact hfr
      align := fun q e => by rw [show q = p from e]; exact hal
      fits := fun q e => by rw [show q = p from e]; exact hfit
      nz := fun q e h => by
        rw [show q = p from e] at h
        rw [h] at hp0
        simp at hp0
      disjH := fun q e r kr hr => by rw [show q = p from e]; exact (hole r kr hr).symm
      disjN := fun q q' e e' hne => absurd ((show q = p from e).trans (show q' = p from e').symm) hne
      nodes := fun q e c hc => by
        rw [show q = p from e]
        rcases hro.1 c hc with g | g
        · right; exact g
        · left; exact g
      ks := fun q e => by
        rw [show q = p from e]
        rcases hro.2 with g | g
        · right; omega
        · left; exact g }
  have eT : (PoolH H1 p sb.val).tcbs = H1.tcbs := A.tcbs_eq (by simp)
  have eS : (PoolH H1 p sb.val).scs = H1.scs := A.scs_eq (by simp)
  have eR : (PoolH H1 p sb.val).replies = H1.replies := A.replies_eq (by simp)
  have hg : ∀ q k, H1 q = some k → PoolH H1 p sb.val q = some k := fun q k hq => by
    exact (Heap.add_of_not (H := H1) (N := (· = p)) (kd := .other sb.val) (q := q)
      (fun e : q = p => by rw [e, hfr] at hq; cases hq)).trans hq
  have hpp : PoolH H1 p sb.val p = some (.other sb.val) := Heap.add_of_mem rfl
  -- the heap
  have hH' : HeapOK (PoolH H1 p sb.val) := by
    refine ⟨fun q k hq => ?_, fun q k hq => ?_, fun q k hq => ?_, fun q z hq => ?_, fun q k r kr hq hr hne => ?_⟩
    · rcases Heap.add_eq_some.1 hq with ⟨e, rfl⟩ | ⟨-, hq'⟩
      · rw [show q = p from e]; exact hal
      · exact hH.align q k hq'
    · rcases Heap.add_eq_some.1 hq with ⟨e, rfl⟩ | ⟨-, hq'⟩
      · rw [show q = p from e]; exact hfit
      · exact hH.fits q k hq'
    · rcases Heap.add_eq_some.1 hq with ⟨-, rfl⟩ | ⟨-, hq'⟩
      · show sb.val < 64; omega
      · exact hH.lt64 q k hq'
    · rcases Heap.add_eq_some.1 hq with ⟨-, h⟩ | ⟨-, hq'⟩
      · cases h
      · exact hH.scmin q z hq'
    · rcases Heap.add_eq_some.1 hq with ⟨e, rfl⟩ | ⟨ne, hq'⟩ <;>
        rcases Heap.add_eq_some.1 hr with ⟨e', rfl⟩ | ⟨ne', hr'⟩
      · exact absurd ((show q = p from e).trans (show r = p from e').symm) hne
      · rw [show q = p from e]; exact (hole r kr hr').symm
      · rw [show r = p from e']; exact hole q k hq'
      · exact hH.disj q k r kr hq' hr' hne
  have hO' : OSOK (PoolH H1 p sb.val).tcbs (PoolH H1 p sb.val).omega (PoolH H1 p sb.val).frame OS1 :=
    hO.mono fun b hb' => by
      rcases hb' with h | ⟨h1, h2⟩
      · left; rw [eT]; exact h
      · right; exact ⟨A.omega_sub h1, by rw [A.frame_eq_other]; exact h2⟩
  -- the untyped facts
  have hV : ValidUntypedA st (PoolH H1 p sb.val) OS1 s := by
    intro u hu p' b' i' hcu q k hq
    rcases Heap.add_eq_some.1 hq with ⟨e, rfl⟩ | ⟨-, hq'⟩
    · show q.val + 2 ^ sb.val ≤ p'.val + i'.val ∨ p'.val + 2 ^ b'.val ≤ q.val
      rw [show q = p from e]
      by_cases hux : u = x
      · rw [hux, hcx] at hcu
        injection hcu with a1 a2 a3
        subst a1 a2 a3
        left; omega
      · rcases pool_utOther B.sys hx hcx hnd hu hux hcu with (g | g) | g
        · left; omega
        · right; exact g
        · left; omega
    · exact B.sys.stz.1.2.2.1 u hu p' b' i' hcu q k hq'
  have hUR : UtRV st (PoolH H1 p sb.val) OS1 s := by
    intro u hu p' b' i' d' hcu
    obtain ⟨h1, h2⟩ := B.sys.ur u hu p' b' i' d' hcu
    refine ⟨h1, fun hd q k hq hm => ?_⟩
    rcases Heap.add_eq_some.1 hq with ⟨e, rfl⟩ | ⟨-, hq'⟩
    · show p'.val ≤ q.val ∧ q.val + 2 ^ sb.val ≤ p'.val + 2 ^ b'.val
      rw [show q = p from e] at hm ⊢
      unfold MeetsR at hm
      simp only [HKind.bits] at hm
      by_cases hux : u = x
      · rw [hux, hcx] at hcu
        injection hcu with a1 a2 a3
        subst a1 a2 a3
        omega
      · have hfb := B.sys.stz.1.1.fib hu p' b' i' d' hcu
        rcases pool_utOther B.sys hx hcx hnd hu hux hcu with g | g
        · exfalso; omega
        · omega
    · exact h2 hd q k hq' hm
  -- liveness
  have hLN : LiveNamed st (PoolH H1 p sb.val) Cs OS1 ia ie s := fun q k hq hl hia => by
    rcases Heap.add_eq_some.1 hq with ⟨-, rfl⟩ | ⟨-, hq'⟩
    · rcases LiveQ.kind hl hq with h | h | h | h | ⟨z, h⟩ <;> cases h
    · refine B.ln q k hq' (LiveQ.monoK (fun r kr hr hnk => ?_) hl) hia
      rcases Heap.add_eq_some.1 hr with ⟨-, rfl⟩ | ⟨-, hr'⟩
      · exact absurd rfl (hnk sb.val)
      · exact hr'
  have hVR : ValidReplies st (PoolH H1 p sb.val) s := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := B.vr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [eS]) <;> (try rw [eR]) <;> assumption
  have hLY : A64Layout st (PoolH H1 p sb.val) OS1 ia ie s :=
    ⟨(Heap.add_of_not (H := H1) (N := (· = p)) (kd := .other sb.val) (q := 0#u64)
      (fun e : (0#u64 : U64) = p => by rw [← e] at hp0; simp at hp0)).trans B.ly.h0,
      B.ly.ksw, B.ly.idleIn, B.ly.idleScIn, B.ly.idleOff, B.ly.ut0, B.ly.kslo⟩
  refine ⟨⟨⟨⟨⟨B.sys.stz.1.1, B.sys.stz.1.2.1, hV, B.sys.stz.1.2.2.2.1, B.sys.stz.1.2.2.2.2⟩, B.sys.stz.2.1,
      B.sys.stz.2.2⟩, fun y hy ptr size r x1 x2 x3 x4 hc bits hbt => FrAt.mono hg (B.sys.fr y hy ptr size r x1 x2 x3 x4 hc
      bits hbt), B.sys.cz, hUR⟩, hLN, hVR, hLY, fun y hy => CnOP.grow hg (B.cn y hy),
    fun y hy hB => B.bh y hy (by rw [eT] at hB; exact hB), B.ci, fun y hy => by rw [eS]; exact B.sc y hy, B.ct,
    B.fo, fun y hy hE => B.ep y hy (by rw [eT] at hE; exact hE), fun t ht => B.ipc t (by rw [eT] at ht; exact ht)⟩,
    ⟨by rw [eT]; exact Y.dbg, by rw [eT, eS]; exact Y.yld⟩, BlkOK.addOther A hH hb, hH', hO', hpp⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
