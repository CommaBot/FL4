/-
P3 (AArch64, merge line, record edit D1b, Architect-approved): **the clause shapes of the three record additions** and
of the narrowed VSpace typing. Definitions byte-identical to the Untyped line's `P3/UtD1bA` / `UtZombieA` (that line
removes its copies at its merge), upstream of the record so that `EntryA` can use them.

* `EntryInvA3`: `P2.S1b.EntryInvA` with `vs` narrowed to `VsTyR` over the installed pools (`PoolSet`).
* `UtVsOkA`: the installed pools' and reachable tables' words, and the ASID table's, are placed (A64 P1's `VrOK`).
* `UtBufAlA`: every TCB of `T` has an IPC buffer aligned to 1024. `UtZombieA`: a `Zombie`'s count fits its object.
* `utVsTyR_keepA`, `utVsPt_keepA`: writes missing the reachable words keep the typing and the reachable set.

No named premise.
-/
import Fl4ProofsA64.P3.FrameA
import Fl4ProofsA64.P1.MdbA64
import Fl4ProofsA64.P1.QueueReach
import Fl4ProofsA64.P1.QueueVsWs
import Fl4ProofsA64.P1.S1aNonUser
import Fl4ProofsA64.P2.S1bLay

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **`EntryInvA` with the narrowed VSpace typing** (module docstring). -/
structure EntryInvA3 (H : Heap) (Cs OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (s : S) : Prop where
  heap : HeapOK H
  bxi : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
  os : OSOK H.tcbs H.omega H.frame OS
  user : Fl4ProofsA64.P1.UserOK st H.tcbs Cs H.omega H U s
  vs : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s
  ksw : (L.ksb s).val + 788736 ≤ 2 ^ 64

/-- The installed pools and the tables reachable from them. -/
def utVsPtA (Pp Tb : Set U64) (Lv : U64 → Nat) (s : S) : Set U64 :=
  PoolSet st Pp s ∪ VsRt st (PoolSet st Pp s) ∅ Tb Lv s

/-- **The reachable VSpace words are placed** (module docstring). -/
def UtVsOkA (H : Heap) (OS V Pp Tb : Set U64) (Lv : U64 → Nat) (s : S) : Prop :=
  VrOK H.omega H.frame H.scs H.scBits OS V ∅ (L.ksb s) (utVsPtA st Pp Tb Lv s)

/-- **`hsal`** (module docstring). -/
def UtBufAlA (T : Set U64) (σ : Fl4SpecA64.State Unit) : Prop :=
  ∀ t ∈ T, ∀ y, σ.kheap (specPtr t) = some (.tcb y) → y.tcbIpcBuffer.toNat % 1024 = 0

variable {st}
variable {H : Heap} {OS V Pp Tb : Set U64} {Lv : U64 → Nat} {s s' : S}

theorem EntryInvA3.of_full {Cs U Ac : Set U64} (h : Fl4ProofsA64.P2.S1b.EntryInvA st H Cs OS U Ac Pp Tb Lv s) :
    EntryInvA3 st H Cs OS U Ac Pp Tb Lv s := by
  refine ⟨h.heap, h.bxi, h.os, h.user, ⟨fun o h1 h2 h8 hn => ?_, fun p hp => h.vs.pool p hp.1,
    fun p hp _ => h.vs.desc p hp⟩, h.ksw⟩
  exact ⟨h.vs.tbl o h1 h2 h8 hn, o, h1, h2, h8, rfl, hn⟩

theorem utVsPtA_sub : utVsPtA st Pp Tb Lv s ⊆ Pp ∪ Tb := fun _ h =>
  h.imp (fun h => h.1) (fun h => h.1)

/-- **The narrowed typing is kept** by a step that keeps or zeroes every reachable VSpace word and keeps the ASID
table. -/
theorem utVsTyR_keepA (h : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s) (hk : L.ksb s' = L.ksb s)
    (k : VsZ st (L.ksb s) (utVsPtA st Pp Tb Lv s) s s') (hps : PoolSet st Pp s' = PoolSet st Pp s) :
    VsTyR st (L.ksb s') (PoolSet st Pp s') ∅ Tb Lv s' := by
  rw [hk, hps]
  have hP : PoolSet st Pp s ⊆ utVsPtA st Pp Tb Lv s := Set.subset_union_left
  have hT : VsRt st (PoolSet st Pp s) ∅ Tb Lv s ⊆ utVsPtA st Pp Tb Lv s := Set.subset_union_right
  exact (h.sub.keepZ hP hT k).toRsub VsRt_sub (hr_rt (Set.empty_subset _))

/-- Every reachable table of a typing is one of its tables. -/
theorem vsReach_memA {kb : U64} {Pt : Set U64} (h : VsTyR st kb Pt ∅ Tb Lv s) {p : U64}
    (r : VsReach st Pt ∅ Lv s p) : p ∈ Tb := by
  induction r with
  | hr h => exact absurd h (Set.notMem_empty _)
  | root0 hp h1 h2 h0 h3 => exact ((h.pool _ hp _ h1 h2 h0).1 h3).1
  | root2 hp h1 h2 h3 =>
    refine ((h.pool _ hp _ h1 h2 fun e => ?_).2 h3).1
    rw [e] at h3
    exact absurd (congrArg (fun w : U64 => w.val) h3) (by simp)
  | step r hl h1 h2 h3 ih => exact (h.desc _ ih r hl _ h1 h2 h3).1

/-- (record edit #8) **Tables beyond the typed ones are not reached**: the typing closes the reachable set inside
`Tb`, so growing `Tb` (Retype's new tables) keeps it. -/
theorem utVsPtA_growA {Tb' : Set U64} (h : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s) (sub : Tb ⊆ Tb') :
    utVsPtA st Pp Tb' Lv s = utVsPtA st Pp Tb Lv s := by
  unfold utVsPtA
  congr 1
  ext p
  exact ⟨fun g => ⟨vsReach_memA h g.2, g.2⟩, fun g => ⟨sub g.1, g.2⟩⟩

/-- (record edit #8) **One descriptor written into the reachable tables grows the reachable set only by the new
tables** `N` (a pool assign's root, a mapped page table): the written word `x` points into `N`, `N` is closed under its
own table descriptors, every other reachable word is kept, and the installed pools are the same. The depths of the old
tables agree, because both typings fix them along every path. -/
theorem utVsPtA_wrA {Tb' : Set U64} {Lv' : U64 → Nat} {N : Set U64} {x : U64} {s' : S}
    (h : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s) (h' : VsTyR st (L.ksb s') (PoolSet st Pp s') ∅ Tb' Lv' s')
    (hP : PoolSet st Pp s' = PoolSet st Pp s)
    (same : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → b ≠ x → L.mem s' b = L.mem s b)
    (x0 : L.mem s' x ≠ 0#u64 → (L.mem s' x &&& 3#u64) = 0#u64 → L.mem s' x ∈ N)
    (x2 : (L.mem s' x &&& 3#u64) = 2#u64 → (L.mem s' x &&& ~~~3#u64) ∈ N)
    (x3 : (L.mem s' x &&& 3#u64) = 3#u64 → wa (L.mem s' x &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ N)
    (cl : ∀ q ∈ N, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → (L.mem s' (wa q o) &&& 3#u64) = 3#u64 →
      wa (L.mem s' (wa q o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ N) :
    utVsPtA st Pp Tb' Lv' s' ⊆ utVsPtA st Pp Tb Lv s ∪ N := by
  rw [hP] at h'
  have key : ∀ q, VsReach st (PoolSet st Pp s) ∅ Lv' s' q →
      (VsReach st (PoolSet st Pp s) ∅ Lv s q ∧ Lv' q = Lv q) ∨ q ∈ N := fun q r => by
    induction r with
    | hr g => exact absurd g (Set.notMem_empty _)
    | @root0 p o hp h1 h2 h0 h3 =>
      by_cases e : wa p o = x
      · rw [e] at h0 h3 ⊢; exact Or.inr (x0 h0 h3)
      have m := same _ (Or.inl ⟨p, Or.inl hp, o, h1, h2, rfl⟩) e
      have a := (h'.pool p hp o h1 h2 h0).1 h3
      rw [m] at h0 h3 a ⊢
      exact Or.inl ⟨.root0 hp h1 h2 h0 h3, a.2.trans ((h.pool p hp o h1 h2 h0).1 h3).2.symm⟩
    | @root2 p o hp h1 h2 h3 =>
      by_cases e : wa p o = x
      · rw [e] at h3 ⊢; exact Or.inr (x2 h3)
      have m := same _ (Or.inl ⟨p, Or.inl hp, o, h1, h2, rfl⟩) e
      have nz : L.mem s' (wa p o) ≠ 0#u64 := fun z => by
        rw [z] at h3
        exact absurd (congrArg (fun w : U64 => w.val) h3) (by simp)
      have a := (h'.pool p hp o h1 h2 nz).2 h3
      rw [m] at h3 nz a ⊢
      exact Or.inl ⟨.root2 hp h1 h2 h3, a.2.trans ((h.pool p hp o h1 h2 nz).2 h3).2.symm⟩
    | @step p o r hl h1 h2 h3 ih =>
      rcases ih with ⟨r0, el⟩ | n
      swap
      · exact Or.inr (cl p n o h1 h2 h3)
      by_cases e : wa p o = x
      · rw [e] at h3 ⊢; exact Or.inr (x3 h3)
      have pT := vsReach_memA h r0
      have m := same _ (Or.inl ⟨p, Or.inr ⟨pT, r0⟩, o, h1, h2, rfl⟩) e
      have pT' : p ∈ Tb' := vsReach_memA h' r
      have a := (h'.desc p pT' r hl o h1 h2 h3).2
      rw [m] at h3 a ⊢
      have l0 : Lv p < 3 := el ▸ hl
      exact Or.inl ⟨.step r0 l0 h1 h2 h3, by rw [a, el, (h.desc p pT r0 l0 o h1 h2 h3).2]⟩
  rintro q (hq | ⟨-, hr⟩)
  · rw [hP] at hq
    exact Or.inl (Or.inl hq)
  · rw [hP] at hr
    rcases key q hr with ⟨r0, -⟩ | n
    · exact Or.inl (Or.inr ⟨vsReach_memA h r0, r0⟩)
    · exact Or.inr n

/-- (record edit #8) The installed pools stay across a step keeping the ASID table. -/
theorem poolSet_asidA (hk : L.ksb s' = L.ksb s) (k : ∀ b, AsW (L.ksb s) b → L.mem s' b = L.mem s b) :
    PoolSet st Pp s' = PoolSet st Pp s := by
  have e : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 →
      L.mem s' (wa (L.ksb s') o) = L.mem s (wa (L.ksb s) o) := fun o h1 h2 h8 => by
    rw [hk]; exact k _ ⟨o, h1, h2, h8, rfl⟩
  ext p
  constructor <;> rintro ⟨hp, o, h1, h2, h8, hm, hn⟩
  · exact ⟨hp, o, h1, h2, h8, (e o h1 h2 h8).symm.trans hm, hn⟩
  · exact ⟨hp, o, h1, h2, h8, (e o h1 h2 h8).trans hm, hn⟩

/-- The installed pools only read the ASID table. -/
theorem poolSet_keepA (hk : L.ksb s' = L.ksb s)
    (k : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s' b = L.mem s b) :
    PoolSet st Pp s' = PoolSet st Pp s := by
  have e : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 →
      L.mem s' (wa (L.ksb s') o) = L.mem s (wa (L.ksb s) o) := fun o h1 h2 h8 => by
    rw [hk]; exact k _ (Or.inr ⟨o, h1, h2, h8, rfl⟩)
  ext p
  constructor <;> rintro ⟨hp, o, h1, h2, h8, hm, hn⟩
  · exact ⟨hp, o, h1, h2, h8, (e o h1 h2 h8).symm.trans hm, hn⟩
  · exact ⟨hp, o, h1, h2, h8, (e o h1 h2 h8).trans hm, hn⟩

/-- **A step missing every reachable VSpace word keeps the typing and the reachable set.** -/
theorem utVsPt_keepA (h : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s) (hk : L.ksb s' = L.ksb s)
    (k : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s' b = L.mem s b) :
    VsTyR st (L.ksb s') (PoolSet st Pp s') ∅ Tb Lv s' ∧ utVsPtA st Pp Tb Lv s' = utVsPtA st Pp Tb Lv s := by
  have hps := poolSet_keepA hk k
  have ty := utVsTyR_keepA h hk (VsZ.of_keep k) hps
  refine ⟨ty, ?_⟩
  have hP : PoolSet st Pp s ⊆ utVsPtA st Pp Tb Lv s := Set.subset_union_left
  have hT : VsRt st (PoolSet st Pp s) ∅ Tb Lv s ⊆ utVsPtA st Pp Tb Lv s := Set.subset_union_right
  have old' : VsTy st (L.ksb s) (PoolSet st Pp s) (VsRt st (PoolSet st Pp s) ∅ Tb Lv s) Lv s' :=
    h.sub.keepZ hP hT (VsZ.of_keep k)
  have f1 : VsRt st (PoolSet st Pp s') ∅ Tb Lv s' ⊆ VsRt st (PoolSet st Pp s) ∅ Tb Lv s := by
    rintro p ⟨-, hr⟩
    rw [hps] at hr
    exact old'.reach (Set.empty_subset _) hr
  have f2 : VsRt st (PoolSet st Pp s) ∅ Tb Lv s ⊆ VsRt st (PoolSet st Pp s') ∅ Tb Lv s' := by
    have key : ∀ p, VsReach st (PoolSet st Pp s) ∅ Lv s p → VsReach st (PoolSet st Pp s') ∅ Lv s' p := by
      intro p hr
      rw [hps]
      induction hr with
      | hr hR => exact .hr hR
      | @root0 q o hq ho h8 hn h0 =>
        have e : L.mem s' (wa q o) = L.mem s (wa q o) := k _ (Or.inl ⟨q, hP hq, o, ho, h8, rfl⟩)
        rw [← e]
        exact .root0 hq ho h8 (e ▸ hn) (e ▸ h0)
      | @root2 q o hq ho h8 h2 =>
        have e : L.mem s' (wa q o) = L.mem s (wa q o) := k _ (Or.inl ⟨q, hP hq, o, ho, h8, rfl⟩)
        rw [← e]
        exact .root2 hq ho h8 (e ▸ h2)
      | @step q o hq hl ho h8 h3 ih =>
        have hqR : q ∈ VsRt st (PoolSet st Pp s) ∅ Tb Lv s := ⟨(h.sub.reach (Set.empty_subset _) hq |>.1), hq⟩
        have e : L.mem s' (wa q o) = L.mem s (wa q o) := k _ (Or.inl ⟨q, hT hqR, o, ho, h8, rfl⟩)
        rw [← e]
        exact .step ih hl ho h8 (e ▸ h3)
    exact fun p hp => ⟨hp.1, key p hp.2⟩
  unfold utVsPtA
  rw [Set.Subset.antisymm f1 f2, hps]

/-- `VrOK` is monotone down in the table pages. -/
theorem vrOK_monoPtA {Ω Sg Scs Vc Ub Pt Pt' : Set U64} {Z : U64 → Nat} {kb : U64}
    (h : VrOK Ω Sg Scs Z OS Vc Ub kb Pt) (hs : Pt' ⊆ Pt) : VrOK Ω Sg Scs Z OS Vc ∅ kb Pt' := by
  have m : ∀ b, VsR kb Pt' b → VsR kb Pt b := fun b hb => hb.imp (ptw_mono hs) id
  exact ⟨fun b hb => h.al b (m b hb), fun b hb => h.om b (m b hb), fun b hb => h.sg b (m b hb),
    fun b hb => h.sc b (m b hb), fun b hb => h.os b (m b hb), fun b hb => h.vc b (m b hb),
    fun _ _ hn => hn, fun b hb => h.ks b (m b hb)⟩

end

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **[J]** A `Zombie`'s count fits its object (l4v `valid_cap`: `zombie_cte_num`). -/
def UtZombieA (OS : Set U64) (s : S) : Prop :=
  ∀ y ∈ OS, ∀ p t n, capA st s y = .Zombie p t n →
    (t = capability.ZOMBIE_TCB → n.val ≤ 7) ∧ (t ≠ capability.ZOMBIE_TCB → t.val < 64 ∧ n.val ≤ 2 ^ t.val)

variable {st}

theorem UtZombieA.keepA {OS : Set U64} {s s' : S} (capE : ∀ u ∈ OS, capA st s' u = capA st s u)
    (h : UtZombieA st OS s) : UtZombieA st OS s' := fun y hy p t n e => h y hy p t n ((capE y hy).symm.trans e)

end

end Fl4ProofsA64.P3
