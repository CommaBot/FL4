/-
P1 (aarch64, A64-S1A): Active reachability through zeroing and ASID-pool detachment.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Ept
import Fl4ProofsA64.P1.S1aHiCap
import Fl4ProofsA64.P1.MdbPoolN
import Fl4ProofsA64.P1.QueueUnmR

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {OS Pt Pp Pp' Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s s' : S}

local notation "wa" => core.num.U64.wrapping_add

theorem VsReach.poolMono {t : U64} (h : VsReach st Pp Hr Lv s t) (sub : Pp ⊆ Pp') :
    VsReach st Pp' Hr Lv s t := by
  induction h with
  | hr live => exact .hr live
  | root0 pool within aligned nz tag => exact .root0 (sub pool) within aligned nz tag
  | root2 pool within aligned tag => exact .root2 (sub pool) within aligned tag
  | step _ level within aligned tag ih => exact .step ih level within aligned tag

theorem S2Reach.poolMono {t : U64} (h : S2Reach st Pp Re bits s t) (sub : Pp ⊆ Pp') :
    S2Reach st Pp' Re bits s t := by
  induction h with
  | root pool within aligned tag => exact .root (sub pool) within aligned tag
  | step _ level within aligned tag ih => exact .step ih level within aligned tag

/-- Clearing descriptors and detaching ASID pools only removes Stage-1 walks. -/
theorem VsReach.activeZero {t : U64} (h : VsReach st (PoolSet st Pp s') ∅ Lv s' t)
    (ty : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s)
    (pools : Pp ⊆ Pt) (tables : Tb ⊆ Pt)
    (tab : TabKeepOrZero st s s') (z : VsZ st (L.ksb s) Pt s s') :
    VsReach st (PoolSet st Pp s) ∅ Lv s t :=
  VsReach.vsz (fun p (hp : p ∈ PoolSet st Pp s) => pools hp.1) tables (by simp) ty z (h.poolMono tab.poolSet)

/-- Clearing descriptors and detaching ASID pools only removes Stage-2 walks. -/
theorem S2Reach.activeZero {t : U64} (h : S2Reach st (PoolSet st Pp s') Re bits s' t)
    (ty : S2TyR st n (PoolSet st Pp s) Hr Te Re bits s)
    (pools : Pp ⊆ Pt) (tables : Gran Te bits ⊆ Pt) (placement : S2OK Te bits Hr)
    (tab : TabKeepOrZero st s s') (z : VsZ st (L.ksb s) Pt s s') :
    S2Reach st (PoolSet st Pp s) Re bits s t :=
  S2Reach.vsz (fun p (hp : p ∈ PoolSet st Pp s) => pools hp.1) tables placement ty z (h.poolMono tab.poolSet)

/-- A surviving Stage-1 descriptor names the same child at the same word. -/
theorem VsNm.activeZero {t b : U64} (h : VsNm st (PoolSet st Pp s') ∅ Lv s' t b)
    (ty : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s)
    (pools : Pp ⊆ Pt) (tables : Tb ⊆ Pt)
    (tab : TabKeepOrZero st s s') (z : VsZ st (L.ksb s) Pt s s') :
    VsNm st (PoolSet st Pp s) ∅ Lv s t b ∧ L.mem s' b = L.mem s b := by
  obtain ⟨p, o, root, level, within, al, e, desc, target⟩ := h
  exact VsNm.vsz (fun p (hp : p ∈ PoolSet st Pp s) => pools hp.1) tables (by simp) ty z
    ⟨p, o, root.poolMono tab.poolSet, level, within, al, e, desc, target⟩

/-- A surviving Stage-2 descriptor names the same child at the same word. -/
theorem S2Nm.activeZero {t b : U64} (h : S2Nm st (PoolSet st Pp s') Re bits s' t b)
    (ty : S2TyR st n (PoolSet st Pp s) Hr Te Re bits s)
    (pools : Pp ⊆ Pt) (tables : Gran Te bits ⊆ Pt) (placement : S2OK Te bits Hr)
    (tab : TabKeepOrZero st s s') (z : VsZ st (L.ksb s) Pt s s') :
    S2Nm st (PoolSet st Pp s) Re bits s t b ∧ L.mem s' b = L.mem s b := by
  obtain ⟨p, o, root, level, within, al, e, desc, target⟩ := h
  exact S2Nm.vsz (fun p (hp : p ∈ PoolSet st Pp s) => pools hp.1) tables placement ty z
    ⟨p, o, root.poolMono tab.poolSet, level, within, al, e, desc, target⟩

/-- The active Stage-1 typing is closed under zeroing words and detaching ASID pools. -/
theorem VsTyR.activeZero (h : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s)
    (pools : Pp ⊆ Pt) (tables : Tb ⊆ Pt) (tab : TabKeepOrZero st s s')
    (z : VsZ st (L.ksb s) Pt s s') : VsTyR st (L.ksb s') (PoolSet st Pp s') ∅ Tb Lv s' := by
  have sub := tab.poolSet (Pp := Pp)
  have keep := h.keepZ (fun p (hp : p ∈ PoolSet st Pp s) => pools hp.1) tables (by simp) z
  refine ⟨?_, fun p hp => keep.pool p (sub hp), fun p hp hr => keep.desc p hp (hr.poolMono sub)⟩
  intro o lo hi al nz
  refine ⟨?_, o, lo, hi, al, rfl, nz⟩
  have nz' : L.mem s' (wa (L.ksb s) o) ≠ 0#u64 := by rwa [← tab.1]
  rw [tab.1]
  exact (keep.tbl o lo hi al nz').1

/-- The active Stage-2 typing survives zeroing and ASID-pool detachment when the
reserved words of the live HighVSpace roots are kept. -/
theorem S2TyR.activeZero (h : S2TyR st n (PoolSet st Pp s) Hr Te Re bits s)
    (pools : Pp ⊆ Pt) (tables : Gran Te bits ⊆ Pt) (placement : S2OK Te bits Hr)
    (tab : TabKeepOrZero st s s') (z : VsZ st (L.ksb s) Pt s s') (hdr : HrW st Hr s s') :
    S2TyR st n (PoolSet st Pp s') Hr Te Re bits s' := by
  have sub := tab.poolSet (Pp := Pp)
  have keep := h.keep (fun p (hp : p ∈ PoolSet st Pp s) => pools hp.1) tables placement z hdr
  exact ⟨fun p hp => keep.tag p (sub hp), keep.hi, fun p hp hr => keep.desc p hp (hr.poolMono sub)⟩


/-- Clearing pool or ASID-table words preserves the absence of a root alias. -/
theorem NoRoot.activeZero {ptr : U64} (h : NoRoot st (PoolSet st Pp s) ∅ s ptr)
    (pools : Pp ⊆ Pt) (tab : TabKeepOrZero st s s') (z : VsZ st (L.ksb s) Pt s s') :
    NoRoot st (PoolSet st Pp s') ∅ s' ptr := by
  have old := NoRoot.vsz (fun p (hp : p ∈ PoolSet st Pp s) => pools hp.1) h z
  exact ⟨old.1, fun p hp => old.2 p (tab.poolSet hp)⟩


/-- A table with no ASID root entry and no active parent is unreachable in Stage 1. -/
theorem VsReach.falseOfNoParent {ptr : U64} (root : NoRoot st (PoolSet st Pp s) ∅ s ptr)
    (parent : ¬ ∃ b, VsNm st (PoolSet st Pp s) ∅ Lv s ptr b)
    (reach : VsReach st (PoolSet st Pp s) ∅ Lv s ptr) : False := by
  cases reach with
  | hr member => exact root.1 member
  | @root0 p o pool width align nz tag =>
    exact (root.2 p pool o width align nz).1 tag rfl
  | @root2 p o pool width align tag =>
    have nz : L.mem s (wa p o) ≠ 0#u64 := fun e => by rw [e] at tag; contradiction
    exact (root.2 p pool o width align nz).2 (by rw [tag]; decide) rfl
  | @step p o prev level width align tag =>
    exact parent ⟨wa p o, p, o, prev, level, width, align, rfl, tag, rfl⟩

/-- A table with no ASID root entry and no active parent is unreachable in Stage 2. -/
theorem S2Reach.falseOfNoParent {ptr : U64} (root : NoRoot st (PoolSet st Pp s) ∅ s ptr)
    (parent : ¬ ∃ b, S2Nm st (PoolSet st Pp s) Re bits s ptr b)
    (reach : S2Reach st (PoolSet st Pp s) Re bits s ptr) : False := by
  cases reach with
  | @root p o pool width align tag =>
    have nz : L.mem s (wa p o) ≠ 0#u64 := fun e => by rw [e] at tag; contradiction
    exact (root.2 p pool o width align nz).2 (by rw [tag]; decide) rfl
  | @step p o prev level width align tag =>
    exact parent ⟨wa p o, p, o, prev, level, width, align, rfl, tag, rfl⟩

/-- Root agreement survives removal of ASID entries when the cap slots are fixed. -/
theorem RootAgreement.activeZero (h : RootAgreement st OS Pp s) (pools : Pp ⊆ Pt)
    (tab : TabKeepOrZero st s s') (z : VsZ st (L.ksb s) Pt s s')
    (caps : ∀ x ∈ OS, capA st s' x = capA st s x) :
    RootAgreement st OS Pp s' :=
  h.keep tab caps (fun p hp o ho h8 => z _ (Or.inl ⟨p, pools hp.1, o, ho, h8, rfl⟩))

/-- Clearing active descriptors with fixed caps preserves cap backing, heap
typing and zeroed unmapped objects. -/
theorem VsLk.activeZero (h : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (tab : TabKeepOrZero st s s') (z : VsZ st (L.ksb s) Pt s s')
    (caps : ∀ x ∈ OS, capA st s' x = capA st s x)
    (unmapped : UnmZ st OS Pt (S2Rt st (PoolSet st Pp s) Te Re bits s) bits s) :
    VsLk st H OS Pp Tb Te Kt Lv Re bits s' := by
  have old1 (t : U64) (r : VsReach st (PoolSet st Pp s') ∅ Lv s' t) :=
    r.activeZero h.stage1 place.pools place.tables tab z
  have old2 (t : U64) (r : S2Reach st (PoolSet st Pp s') Re bits s' t) :=
    r.activeZero h.stage2 place.pools place.granules place.stage2 tab z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t r ht hk
    obtain ⟨x, hx, cap⟩ := h.lookup.bk1 t (old1 t r) ht hk
    exact ⟨x, hx, (caps x hx).symm ▸ cap⟩
  · intro t r ht
    obtain ⟨x, hx, cap⟩ := h.lookup.bk2 t (old2 t r) ht
    exact ⟨x, hx, (caps x hx).symm ▸ cap⟩
  · intro t ht x hx
    rw [caps x hx]
    exact h.lookup.kt t ht x hx
  · intro x hx y hy p size hu
    rw [caps x hx] at hu
    rw [caps y hy]
    exact h.lookup.ex x hx y hy p size hu
  · intro x hx p size hu o ho h8
    rw [caps x hx] at hu
    obtain ⟨word, _, zero⟩ := unmapped.words (kb := L.ksb s) hx hu.toSlot ho h8
    exact (z _ word).elim (·.trans zero) id
  · refine ⟨?_, ?_, fun t r ht => h.lookup.vh.2.2 t (old2 t r) ht⟩
    · intro x hx p size hu
      rw [caps x hx] at hu
      exact h.lookup.vh.1 x hx p size hu
    · intro t r ht hk
      rcases h.lookup.vh.2.1 t (old1 t r) ht hk with obj | ⟨R, obj, granule, x, hx, asid, cap⟩
      · exact Or.inl obj
      · exact Or.inr ⟨R, obj, granule, x, hx, asid, (caps x hx).trans cap⟩

/-- Every nonzero word in an active pool is selected by an exact ASID. -/
theorem ActiveAsidRoot.forWord {pool o : U64} (hp : pool ∈ PoolSet st Pp s)
    (ho : o.val < 4096) (aligned : o.val % 8 = 0) (nz : L.mem s (wa pool o) ≠ 0#u64) :
    ∃ asid, ActiveAsidRoot st Pp s asid (L.mem s (wa pool o)) := by
  have active := hp
  obtain ⟨_, off, lo, hi, al, entry, _⟩ := hp
  obtain ⟨j, ej⟩ := atOff_of_off lo hi al
  let idx : U64 := j &&& 127#u64
  have idxBound : idx.val < 128 := by
    change (j &&& 127#u64).val < 128
    rw [UScalar.val_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  let asid : U64 := ⟨BitVec.ofNat 64 (idx.val * 512 + o.val / 8)⟩
  have asidVal : asid.val = idx.val * 512 + o.val / 8 := by
    change (BitVec.ofNat 64 _).toNat = _
    simp only [BitVec.toNat_ofNat]
    omega
  exact ⟨asid, idx, o, idxBound, ho, aligned, asidVal, pool, active,
    by rw [show AtOff idx = off from (AtOff.mask j).trans ej]; exact entry, rfl, nz⟩

theorem maskedRoot {raw : U64} (tag : (raw &&& 3#u64) = 0#u64) :
    raw &&& ~~~3#u64 = raw := by
  apply UScalar.eq_of_val_eq
  have e := congrArg UScalar.bv tag
  change raw.bv &&& (3#64) = 0#64 at e
  change (raw.bv &&& ~~~3#64).toNat = raw.bv.toNat
  congr 1
  calc
    raw.bv &&& ~~~3#64 = (raw.bv &&& 3#64) ||| (raw.bv &&& ~~~3#64) := by rw [e, BitVec.zero_or]
    _ = raw.bv := by rw [← BitVec.and_or_distrib_left, BitVec.or_not_self, BitVec.and_allOnes]

private theorem MappedAsidRoot.kindFacts {c : capability.Cap} {p a tag : U64}
    (h : MappedAsidRoot c p a tag) : RngKeyA c ∧ ptrA c = p ∧ kindA c ≠ 14 := by
  rcases h with ⟨_, rfl⟩ | ⟨_, va, rfl⟩ | ⟨_, rfl⟩
  · have phys := physA_eq (.Pml4 p true a)
    have ptr := ptrA_eq (.Pml4 p true a)
    simp only [objects.cap_is_physical] at phys
    simp only [capability.Cap.ptr] at ptr
    exact ⟨⟨(okinj phys).symm, rfl, rfl⟩, (okinj ptr).symm, by change 17 ≠ 14; decide⟩
  · exact ⟨RngKeyA.ept _ _ _ _ _, ptrA_ept _ _ _ _ _, by change 19 ≠ 14; decide⟩
  · exact ⟨RngKeyA.hv _ _ _, ptrA_hv _ _ _, by change 25 ≠ 14; decide⟩

/-- A PageTable cap's object cannot also be an active ASID root. -/
theorem RootAgreement.pageTableNoRoot (h : RootAgreement st OS Pp s)
    (kinds : KindA st OS s) {x ptr a va : U64} {m : Bool} (hx : x ∈ OS)
    (cap : capA st s x = .PageTable ptr m a va) : NoRoot st (PoolSet st Pp s) ∅ s ptr := by
  refine ⟨by simp, ?_⟩
  intro pool hp o ho al nz
  obtain ⟨asid, entry⟩ := ActiveAsidRoot.forWord hp ho al nz
  obtain ⟨y, hy, root⟩ := h.backed _ _ entry
  obtain ⟨key, base, kind⟩ := root.kindFacts
  have avoid : (L.mem s (wa pool o) &&& ~~~3#u64) ≠ ptr := by
    intro eq
    have same := kinds.kind y hy x hx key (by rw [cap]; exact RngKeyA.pt _ _ _ _)
      (by rw [base, cap, ptrA_pt, eq])
    exact kind (same.trans (by rw [cap]; rfl))
  exact ⟨fun tag => by rw [← maskedRoot tag]; exact avoid, fun _ => avoid⟩

/-- The HighVSpace roots named by entries of an active pool. -/
def ActiveHigh (st : machine.Store S) [L : LawfulStore st] (Pp : Set U64) (s : S) : Set U64 :=
  {r | ∃ p ∈ PoolSet st Pp s, ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧
    (L.mem s (wa p o) &&& 3#u64) = 2#u64 ∧ r = (L.mem s (wa p o) &&& ~~~3#u64)}

private theorem ActiveHigh.reach {r : U64} (h : r ∈ ActiveHigh st Pp s) :
    VsReach st (PoolSet st Pp s) ∅ Lv s r := by
  obtain ⟨p, hp, o, ho, al, tag, rfl⟩ := h
  exact .root2 hp ho al tag

private theorem VsReach.dropActiveHigh {r : U64}
    (h : VsReach st (PoolSet st Pp s) (ActiveHigh st Pp s) Lv s r) :
    VsReach st (PoolSet st Pp s) ∅ Lv s r := by
  induction h with
  | hr h => exact ActiveHigh.reach h
  | root0 hp ho al nz tag => exact .root0 hp ho al nz tag
  | root2 hp ho al tag => exact .root2 hp ho al tag
  | step _ level ho al tag ih => exact .step ih level ho al tag

private theorem VsReach.addSeeds {Pools Seeds : Set U64} {r : U64}
    (h : VsReach st Pools ∅ Lv s r) : VsReach st Pools Seeds Lv s r := by
  induction h with
  | hr h => exact False.elim (Set.notMem_empty _ h)
  | root0 hp ho al nz tag => exact .root0 hp ho al nz tag
  | root2 hp ho al tag => exact .root2 hp ho al tag
  | step _ level ho al tag ih => exact .step ih level ho al tag

private theorem ActiveHigh.sub {r : U64} (h : r ∈ ActiveHigh st Pp s)
    (ty : S2TyR st n (PoolSet st Pp s) Hr Te Re bits s) : r ∈ Hr := by
  obtain ⟨p, hp, o, ho, al, tag, rfl⟩ := h
  have nz : L.mem s (wa p o) ≠ 0#u64 := fun eq => by rw [eq] at tag; cases tag
  rcases ty.tag p hp o ho al nz with ⟨tag0, _⟩ | ⟨_, live⟩ | ⟨tag1, _⟩
  · rw [tag0] at tag; cases tag
  · exact live
  · rw [tag1] at tag; cases tag

private theorem S2TyR.activeHigh (ty : S2TyR st n (PoolSet st Pp s) Hr Te Re bits s) :
    S2TyR st n (PoolSet st Pp s) (ActiveHigh st Pp s) Te Re bits s := by
  refine ⟨?_, fun r hr => ty.hi r (ActiveHigh.sub hr ty), ty.desc⟩
  intro p hp o ho al nz
  rcases ty.tag p hp o ho al nz with ⟨tag, off⟩ | ⟨tag, live⟩ | stage2
  · exact Or.inl ⟨tag, fun m => off (ActiveHigh.sub m ty)⟩
  · exact Or.inr (Or.inl ⟨tag, p, hp, o, ho, al, tag, rfl⟩)
  · exact Or.inr (Or.inr stage2)

private theorem S1aR2Core.highOfReach (h : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s)
    (place : HrOK (L.ksb s) Pp Tb Lv Hr) {r : U64} (live : r ∈ Hr)
    (reach : VsReach st (PoolSet st Pp s) ∅ Lv s r) : r ∈ ActiveHigh st Pp s := by
  cases reach with
  | hr h => exact False.elim (Set.notMem_empty _ h)
  | @root0 p o hp ho al nz tag =>
      rcases h.stage2.tag p hp o ho al nz with ⟨_, off⟩ | ⟨tag2, _⟩ | ⟨tag1, _⟩
      · exact (off live).elim
      · rw [tag2] at tag; cases tag
      · rw [tag1] at tag; cases tag
  | @root2 p o hp ho al tag => exact ⟨p, hp, o, ho, al, tag, rfl⟩
  | @step p o parent level ho al tag =>
      have parentTable := (h.stage1.sub.reach (hr_rt (by simp)) parent).1
      have childLevel := (h.stage1.desc p parentTable parent level o ho al tag).2
      rw [place.lv _ live] at childLevel
      omega

private theorem PtFnd.activeHigh {asid va ptr : U64}
    (h : PtFnd st n (PoolSet st Pp s) ∅ Lv Re bits s asid va ptr) :
    PtFnd st n (PoolSet st Pp s) (ActiveHigh st Pp s) Lv Re bits s asid va ptr where
  root := ⟨fun hR => by
    obtain ⟨p, hp, o, ho, al, tag, eq⟩ := hR
    have nz : L.mem s (wa p o) ≠ 0#u64 := fun e => by rw [e] at tag; cases tag
    have notZero : (L.mem s (wa p o) &&& 3#u64) ≠ 0#u64 := by rw [tag]; decide
    exact (h.root.2 p hp o ho al nz).2 notZero eq.symm, h.root.2⟩
  s2 := h.s2
  s1 b hb := by
    obtain ⟨p, o, reach, level, ho, al, e, tag, target⟩ := hb
    exact h.s1 b ⟨p, o, reach.dropActiveHigh, level, ho, al, e, tag, target⟩

/-- The typings and placement a walk needs, with the active HighVSpace roots as seeds. -/
private theorem S1aR2Core.activeTyping (h : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s)) :
    HrOK (L.ksb s) (PoolSet st Pp s) Tb Lv (ActiveHigh st Pp s) ∧ S2OK Te bits (ActiveHigh st Pp s) ∧
      VsTyR st (L.ksb s) (PoolSet st Pp s) (ActiveHigh st Pp s) Tb Lv s := by
  have sub : ActiveHigh st Pp s ⊆ Hr := fun _ hr => ActiveHigh.sub hr h.stage2
  exact ⟨⟨fun _ hr => place.high.sub (sub hr), fun r hr => place.high.lv r (sub hr),
      fun t ht o ho al r hr => place.high.tb t ht o ho al r (sub hr),
      fun p hp o ho al r hr => place.high.pp p hp.1 o ho al r (sub hr),
      fun r hr => place.high.asw r (sub hr)⟩,
    ⟨place.stage2.sz, place.stage2.al, fun b hb r hr => place.stage2.hr b hb r (sub hr)⟩,
    ⟨h.stage1.tbl, h.stage1.pool, fun p hp reach => h.stage1.desc p hp reach.dropActiveHigh⟩⟩

/-- A write inside the active walk footprint keeps or clears the VSpace words and keeps every live
HighVSpace root's reserved word. -/
private theorem S1aR2Core.walkFacts {s' : S} (h : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (aligned : ∀ b, VsR (L.ksb s) Pt b → Aligned b)
    (write : Wr0 st (TbO (VsRt st (PoolSet st Pp s) (ActiveHigh st Pp s) Tb Lv s) (ActiveHigh st Pp s) ∪
      Gran (S2Rt st (PoolSet st Pp s) Te Re bits s) bits) s s') :
    VsZ st (L.ksb s) Pt s s' ∧ HrW st Hr s s' ∧ Wr0 st Pt s s' := by
  have covers : TbO (VsRt st (PoolSet st Pp s) (ActiveHigh st Pp s) Tb Lv s) (ActiveHigh st Pp s) ∪
      Gran (S2Rt st (PoolSet st Pp s) Te Re bits s) bits ⊆ Pt :=
    Set.union_subset (fun _ ht => place.tables ht.1.1) ((gran_mono S2Rt_sub).trans place.granules)
  have allHeaders : HrW st Hr s s' := by
    refine Wr0.hrw (fun b hb => aligned b (Or.inl (ptw_mono covers hb)))
      (fun r hr => aligned _ (Or.inl ⟨r, place.tables (place.high.sub hr), 4088#u64, by simp, by simp, rfl⟩))
      ?_ write
    intro b hb r hr eq
    rcases ptw_union hb with htb | hte
    · obtain ⟨t, ht, o, ho, al, rfl⟩ := htb
      have same := place.high.tb t ht.1.1 o ho al r hr eq
      subst t
      exact ht.2 (h.highOfReach place.high hr ht.1.2.dropActiveHigh)
    · exact place.stage2.hr b (ptwb_mono S2Rt_sub (gran_ptwb (fun q (hq : q ∈ S2Rt st (PoolSet st Pp s) Te Re bits s) => place.stage2.sz q hq.1) hte)) r hr eq
  exact ⟨Wr0.vsz aligned covers write, allHeaders, write.imp id fun ⟨b, hb, eq⟩ => ⟨b, ptw_mono covers hb, eq⟩⟩

/-- Whatever table it is asked for, `unmap_page_table` keeps or clears the VSpace words and keeps every
live HighVSpace root's reserved word. -/
theorem vspace.unmap_page_table.activeWrites {A : Type _} {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (a : A)
    (h : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (aligned : ∀ b, VsR (L.ksb s) Pt b → Aligned b) (asid va ptr : U64) :
    vspace.unmap_page_table st ar s a asid va ptr ⦃ out =>
      VsZ st (L.ksb s) Pt s out.1 ∧ HrW st Hr s out.1 ∧ Wr0 st Pt s out.1 ⦄ := by
  obtain ⟨high, s2place, h1⟩ := h.activeTyping place
  exact WP.spec_mono
    (vspace.unmap_page_table.s2R hA hPl high s2place h1 h.stage2.activeHigh rfl a asid va ptr)
    fun _ write => h.walkFacts place aligned write

/-- The concrete PageTable unmap walk erases every reachable parent of its target
and preserves the reserved word of every live HighVSpace root. -/
theorem vspace.unmap_page_table.activeUnr {A : Type _} {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (a : A)
    (h : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (aligned : ∀ b, VsR (L.ksb s) Pt b → Aligned b) {asid va ptr : U64}
    (found : PtFnd st hPl.ipa (PoolSet st Pp s) ∅ Lv Re bits s asid va ptr) :
    vspace.unmap_page_table st ar s a asid va ptr ⦃ out =>
      VsZ st (L.ksb s) Pt s out.1 ∧ HrW st Hr s out.1 ∧
      (¬ ∃ b, S2Nm st (PoolSet st Pp s) Re bits out.1 ptr b) ∧
        (¬ ∃ b, VsNm st (PoolSet st Pp s) ∅ Lv out.1 ptr b) ∧ Wr0 st Pt s out.1 ⦄ := by
  obtain ⟨high, s2place, h1⟩ := h.activeTyping place
  have hp : PoolSet st Pp s ⊆ Pt := fun _ hp => place.pools hp.1
  refine WP.spec_mono
    (vspace.unmap_page_table.unr hA hPl high s2place aligned hp place.tables place.granules
      h1 h.stage2.activeHigh rfl a found.activeHigh) ?_
  rintro out ⟨write, no2, no1⟩
  obtain ⟨words, allHeaders, written⟩ := h.walkFacts place aligned write
  refine ⟨words, allHeaders, no2, ?_, written⟩
  rintro ⟨b, p, o, reach, level, ho, al, e, tag, target⟩
  exact no1 ⟨b, p, o, reach.addSeeds, level, ho, al, e, tag, target⟩

/-- The concrete walk preserves lookup backing, exact root-cap agreement and both typings.
The returned facts precede the wrapper's zeroing and cap rewrite. -/
theorem vspace.unmap_page_table.activeLookup {A : Type _} {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (a : A)
    {T Omega Sg Scs Vc Ub : Set U64} {Z : U64 → Nat}
    (vr : VrOK Omega Sg Scs Z OS Vc Ub (L.ksb s) Pt) (slots : OSOK T Omega Sg OS)
    (hh : HeapOK H) (pt : PtCap st Pt OS s) (ept : EptPlaced st H OS Pt s)
    (h : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s)) {asid va ptr : U64}
    (found : PtFnd st hPl.ipa (PoolSet st Pp s) ∅ Lv Re bits s asid va ptr) :
    vspace.unmap_page_table st ar s a asid va ptr ⦃ out =>
      VsLk st H OS Pp Tb Te Kt Lv Re bits out.1 ∧ RootAgreement st OS Pp out.1 ∧
      VsTyR st (L.ksb out.1) (PoolSet st Pp out.1) ∅ Tb Lv out.1 ∧
      S2TyR st hPl.ipa (PoolSet st Pp out.1) Hr Te Re bits out.1 ∧
      TeH H Te Re bits hPl.ipa ∧
      ¬ S2Reach st (PoolSet st Pp out.1) Re bits out.1 ptr ∧
      ¬ VsReach st (PoolSet st Pp out.1) ∅ Lv out.1 ptr ⦄ := by
  refine WP.spec_mono
    (vspace.unmap_page_table.activeUnr hA hPl a h place vr.al found) ?_
  rintro out ⟨z, headers, no2, no1, write⟩
  have writes := Wr0.w (fun b hb => vr.al b (Or.inl hb)) write
  have tab : TabKeepOrZero st s out.1 := ⟨writes.1, fun i => by
    rw [writes.1]
    exact z _ (Or.inr (asW_at (L.ksb s) i))⟩
  have caps : ∀ x ∈ OS, capA st out.1 x = capA st s x := by
    intro x hx
    have keep := capk_vsr vr slots (writes.mono fun _ hw => Or.inl hw) x hx
    rw [capA_eq, capA_eq] at keep
    exact okinj keep
  have no2' : ¬ ∃ b, S2Nm st (PoolSet st Pp out.1) Re bits out.1 ptr b := by
    rintro ⟨b, p, o, reach, level, width, align, addr, tag, target⟩
    exact no2 ⟨b, p, o, reach.poolMono tab.poolSet, level, width, align, addr, tag, target⟩
  have no1' : ¬ ∃ b, VsNm st (PoolSet st Pp out.1) ∅ Lv out.1 ptr b := by
    rintro ⟨b, p, o, reach, level, width, align, addr, tag, target⟩
    exact no1 ⟨b, p, o, reach.poolMono tab.poolSet, level, width, align, addr, tag, target⟩
  have noRoot := found.root.activeZero place.pools tab z
  exact ⟨VsLk.activeZero h place tab z caps (ept.unmZ h hh pt), h.root.activeZero place.pools tab z caps,
    h.stage1.activeZero place.pools place.tables tab z,
    h.stage2.activeZero place.pools place.granules place.stage2 tab z headers, h.heap,
    S2Reach.falseOfNoParent noRoot no2', VsReach.falseOfNoParent noRoot no1'⟩

end Fl4ProofsA64.P1.W7.R.ST
