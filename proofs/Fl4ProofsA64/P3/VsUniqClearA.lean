/-
P3 (aarch64, A64-P3 Stage 5, line `vsinv`, RO3): **`VsUniqA` across the removal of an ASID entry** (DelAsid's pool-entry
clear, DelAsidPool's table-word clear): the active ASID roots and the Stage-2 roots only shrink, no table descriptor changes.

* `RPathA`: a Stage-1 / window path with its root named (`VsPathA` forgets it); `RPathA.rpath_unique`: **two paths to
  one table start at one root** (the forest property `inj1` at every step, the root level by the shape facts);
* `walk_rpath`: the walk of an address from a root is a rooted path to the table of each of its slots.

No named premise. New module.
-/
import Fl4ProofsA64.P3.VsUniqShrinkA
import Fl4ProofsA64.P3.VsFindA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section s1
variable {th : TypedHeapA} {Pp S1 X Y T2 : Set U64} {Sh2 : U64 → Nat} {Lv : U64 → Nat} {mem mem' : U64 → U64}
  {ksb : U64} {σ : Fl4SpecA64.State Unit}

/-- A path from the named root `raw` (a pool word of tag 0 / 2). -/
inductive RPathA (S1 Y : Set U64) (mem : U64 → U64) (raw : U64) : U64 → Nat → U64 → Prop
  | native : tagA raw = 0 → raw ∈ S1 → RPathA S1 Y mem raw 0#u64 39 raw
  | high : tagA raw = 2 → untagA raw ∈ Y → RPathA S1 Y mem raw 2#u64 30 (wa (untagA raw) 4096#u64)
  | child {tag : U64} {sh : Nat} {t i : U64} : RPathA S1 Y mem raw tag sh t → S1TabA S1 Y t → 12 < sh →
      i.val < 512 → (mem (peAF t i) &&& 3#u64) = 3#u64 →
      RPathA S1 Y mem raw tag (sh - 9) (dTabA (mem (peAF t i)))

theorem RPathA.toPath {raw tag : U64} {sh : Nat} {t asid : U64} (h : RPathA S1 Y mem raw tag sh t)
    (ha : ActiveAsidRootA mem ksb Pp asid raw) : VsPathA Pp S1 Y mem ksb tag sh t := by
  induction h with
  | native ht hS => exact .native ha ht hS
  | high ht hy => exact .high ha ht hy
  | child _ htb h12 hi h3 ih => exact .child ih htb h12 hi h3

theorem RPathA.ofPath {tag : U64} {sh : Nat} {t : U64} (h : VsPathA Pp S1 Y mem ksb tag sh t) :
    ∃ asid raw, ActiveAsidRootA mem ksb Pp asid raw ∧ RPathA S1 Y mem raw tag sh t := by
  induction h with
  | @native asid raw ha ht hS => exact ⟨asid, raw, ha, .native ht hS⟩
  | @high asid raw ha ht hy => exact ⟨asid, raw, ha, .high ht hy⟩
  | child _ htb h12 hi h3 ih =>
    obtain ⟨a, r, ha, hr⟩ := ih
    exact ⟨a, r, ha, .child hr htb h12 hi h3⟩

theorem RPathA.of_mem {raw tag : U64} {sh : Nat} {t : U64}
    (hT : ∀ t j : U64, S1TabA S1 Y t → j.val < 512 → mem' (peAF t j) = mem (peAF t j))
    (h : RPathA S1 Y mem' raw tag sh t) : RPathA S1 Y mem raw tag sh t := by
  induction h with
  | native ht hS => exact .native ht hS
  | high ht hy => exact .high ht hy
  | @child tag sh t i _ htb h12 hi h3 ih =>
    rw [hT t i htb hi] at h3 ⊢
    exact .child ih htb h12 hi h3

/-- **The walk of an address from a rooted table is a rooted path to the table of each of its slots.** -/
theorem walk_rpath {raw tag : U64} {va t0 w : U64} {sh0 : Nat}
    {n : Nat} (W : WalkSlotA (S1TabA S1 Y) mem va t0 sh0 n w) (hn : n = 512)
    (hr : RPathA S1 Y mem raw tag sh0 t0) (hb : S1TabA S1 Y t0) :
    ∃ (t' : U64) (sh' : Nat) (j : U64), RPathA S1 Y mem raw tag sh' t' ∧ S1TabA S1 Y t' ∧ j.val < 512 ∧
      w = peAF t' j := by
  revert hr hb hn
  induction W with
  | here t sh n =>
    intro hn hr hb
    subst hn
    exact ⟨t, sh, _, hr, hb, walkIdx_lt va sh 512 (by norm_num) (by norm_num), rfl⟩
  | @down t sh n w h3 h12 hc W' ih =>
    intro hn hr hb
    subst hn
    exact ih rfl (.child hr hb h12 (walkIdx_lt va sh 512 (by norm_num) (by norm_num)) h3) hc

theorem raw_ext {a b : U64} (h1 : untagA a = untagA b) (h2 : tagA a = tagA b) : a = b := by
  apply UScalar.eq_of_val_eq
  have e : ∀ w : U64, (untagA w).val = 4 * (w.val / 4) := fun w => by
    unfold untagA
    rw [UScalar.val_and, show (18446744073709551612#u64 : U64).val = 2 ^ 64 - 1 - (2 ^ 2 - 1) from rfl,
      nat_and_hiA w.val 2 w.bv.isLt (by decide)]
    omega
  have a1 := e a
  have b1 := e b
  rw [h1] at a1
  unfold tagA at h2
  omega

theorem VsRelA.sh_of (R : VsRelA Pp S1 Lv X Y mem ksb σ) {tag : U64} {sh : Nat} {t : U64}
    (p : VsPathA Pp S1 Y mem ksb tag sh t) : sh ≤ 39 ∧ (t ∈ S1 → sh = 39 - 9 * Lv t) := by
  rcases (R.path_props p).2 with ⟨hS, -, h⟩ | ⟨-, h30, y, hy, -, hq⟩
  · exact ⟨by omega, fun _ => h⟩
  · exact ⟨by omega, fun hS => absurd (hq ▸ hS) (R.ytb y hy)⟩

/-- A native root path and a child path cannot end at one table. -/
theorem VsRelA.no_native_child (R : VsRelA Pp S1 Lv X Y mem ksb σ) {tag tag' tag'' : U64} {sh0 : Nat} {t t0 : U64}
    (p1 : VsPathA Pp S1 Y mem ksb tag 39 t) (pc : VsPathA Pp S1 Y mem ksb tag' (sh0 - 9) t)
    (pp : VsPathA Pp S1 Y mem ksb tag'' sh0 t0) (hS : t ∈ S1) : False := by
  have a := R.sh_of p1
  have c := R.sh_of pc
  have b := R.sh_of pp
  have := a.2 hS
  have := c.2 hS
  omega

theorem RPathA.inv {raw tag : U64} {sh : Nat} {t : U64} (h : RPathA S1 Y mem raw tag sh t) :
    (tagA raw = 0 ∧ raw ∈ S1 ∧ t = raw) ∨ (tagA raw = 2 ∧ untagA raw ∈ Y ∧ t = wa (untagA raw) 4096#u64) ∨
    ∃ (tag0 : U64) (sh0 : Nat) (t0 i : U64), RPathA S1 Y mem raw tag0 sh0 t0 ∧ S1TabA S1 Y t0 ∧ 12 < sh0 ∧
      i.val < 512 ∧ (mem (peAF t0 i) &&& 3#u64) = 3#u64 ∧ sh = sh0 - 9 ∧ t = dTabA (mem (peAF t0 i)) := by
  cases h with
  | native ht hS => exact Or.inl ⟨ht, hS, rfl⟩
  | high ht hy => exact Or.inr (Or.inl ⟨ht, hy, rfl⟩)
  | child hp htb h12 hi h3 => exact Or.inr (Or.inr ⟨_, _, _, _, hp, htb, h12, hi, h3, rfl, rfl⟩)

/-- **Two rooted paths to one table start at one root.** -/
theorem rpath_unique (R : VsRelA Pp S1 Lv X Y mem ksb σ) (U : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ)
    {raw1 tag1 : U64} {sh1 : Nat} {t : U64} (h1 : RPathA S1 Y mem raw1 tag1 sh1 t) :
    ∀ {a1 : U64}, ActiveAsidRootA mem ksb Pp a1 raw1 →
    ∀ {raw2 tag2 : U64} {sh2 : Nat}, RPathA S1 Y mem raw2 tag2 sh2 t → ∀ {a2 : U64},
      ActiveAsidRootA mem ksb Pp a2 raw2 → raw1 = raw2 := by
  induction h1 with
  | @native ht hS =>
    intro a1 ha1 raw2 tag2 sh2 h2 a2 ha2
    rcases h2.inv with ⟨-, -, e⟩ | ⟨-, hy', e⟩ | ⟨tg, s0, t0, i, hp, htb, h12, hi, h3, rfl, e⟩
    · exact e
    · rw [e] at hS
      exact absurd hS (R.ytb _ hy')
    · have p1 : VsPathA Pp S1 Y mem ksb 0#u64 39 raw1 := (RPathA.native ht hS).toPath ha1
      have pc : VsPathA Pp S1 Y mem ksb tg (s0 - 9) (dTabA (mem (peAF t0 i))) :=
        (RPathA.child hp htb h12 hi h3).toPath ha2
      rw [← e] at pc
      exact (R.no_native_child p1 pc (hp.toPath ha2) hS).elim
  | high ht hy =>
    intro a1 ha1 raw2 tag2 sh2 h2 a2 ha2
    rcases h2.inv with ⟨-, hS', e⟩ | ⟨ht2, hy', e⟩ | ⟨tg, s0, t0, i, hp, htb, h12, hi, h3, rfl, e⟩
    · rw [← e] at hS'
      exact absurd hS' (R.ytb _ hy)
    · have e1 := wa4096_val (R.yal _ hy)
      have e2 := wa4096_val (R.yal _ hy')
      have ev := congrArg UScalar.val e
      have hu : untagA raw1 = untagA raw2 := UScalar.eq_of_val_eq (by omega)
      exact raw_ext hu (by rw [ht, ht2])
    · have hc := R.child_tb (hp.toPath ha2) htb h12 hi h3
      rw [← e] at hc
      exact absurd hc (R.ytb _ hy)
  | @child tag sh t0 i hp htb h12 hi h3 ih =>
    intro a1 ha1 raw2 tag2 sh2 h2 a2 ha2
    rcases h2.inv with ⟨ht', hS', e⟩ | ⟨ht', hy', e⟩ | ⟨tg, s0, t1, i', hp', htb', h12', hi', h3', rfl, e⟩
    · have p1 : VsPathA Pp S1 Y mem ksb 0#u64 39 raw2 := (RPathA.native ht' hS').toPath ha2
      have pc : VsPathA Pp S1 Y mem ksb tag (sh - 9) (dTabA (mem (peAF t0 i))) :=
        (RPathA.child hp htb h12 hi h3).toPath ha1
      rw [e] at pc
      exact (R.no_native_child p1 pc (hp.toPath ha1) hS').elim
    · have hc := R.child_tb (hp.toPath ha1) htb h12 hi h3
      rw [e] at hc
      exact absurd hc (R.ytb _ hy')
    · have hdt : dTabA (mem (peAF t0 i)) = dTabA (mem (peAF t1 i')) := e
      have hS : dTabA (mem (peAF t0 i)) ∈ S1 := R.child_tb (hp.toPath ha1) htb h12 hi h3
      have hi1 := U.inj1 _ _ _ _ t0 t1 i i' (hp.toPath ha1) htb h12 hi h3 (hp'.toPath ha2) htb' h12' hi' h3' hdt hS
      have et := (peAF_injA_s (S1TabA.mod4k R htb) (S1TabA.mod4k R htb') hi hi' hi1).1
      subst et
      exact ih ha1 hp' ha2

end s1

section s2
variable {th : TypedHeapA} {Pp S1 X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem mem' : U64 → U64} {ksb : U64}
  {σ : Fl4SpecA64.State Unit}

/-- A Stage-2 table reached from the named root `r`. -/
inductive RS2A (X T2 : Set U64) (Sh2 : U64 → Nat) (mem : U64 → U64) (r : U64) : U64 → Prop
  | root : r ∈ X → RS2A X T2 Sh2 mem r r
  | stepRoot {i : U64} : r ∈ X → i.val < Fl4SpecA64.s2Geom.topMask + 1 → (mem (peAF r i) &&& 3#u64) = 3#u64 →
      dTabA (mem (peAF r i)) ∈ T2 → RS2A X T2 Sh2 mem r (dTabA (mem (peAF r i)))
  | stepPt {t i : U64} : RS2A X T2 Sh2 mem r t → t ∈ T2 → 12 < Sh2 t → i.val < 512 →
      (mem (peAF t i) &&& 3#u64) = 3#u64 → dTabA (mem (peAF t i)) ∈ T2 →
      RS2A X T2 Sh2 mem r (dTabA (mem (peAF t i)))

theorem RS2A.toReach {r t : U64} (h : RS2A X T2 Sh2 mem r t) (ha : ActiveS2RootA Pp X σ r) :
    S2ReachA Pp X T2 Sh2 mem σ t := by
  induction h with
  | root _ => exact .root ha
  | stepRoot _ hi h3 hc => exact .stepRoot ha hi h3 hc
  | stepPt _ ht h12 hi h3 hc ih => exact .stepPt ih ht h12 hi h3 hc

theorem RS2A.ofReach {t : U64} (h : S2ReachA Pp X T2 Sh2 mem σ t) :
    ∃ r, ActiveS2RootA Pp X σ r ∧ RS2A X T2 Sh2 mem r t := by
  induction h with
  | @root r ha => exact ⟨r, ha, .root ha.1⟩
  | @stepRoot r i ha hi h3 hc => exact ⟨r, ha, .stepRoot ha.1 hi h3 hc⟩
  | @stepPt t i _ ht h12 hi h3 hc ih =>
    obtain ⟨r, ha, hr⟩ := ih
    exact ⟨r, ha, .stepPt hr ht h12 hi h3 hc⟩

theorem RS2A.of_mem {r t : U64} (hxal : ∀ r ∈ X, 8192 ∣ r.val)
    (hE : ∀ b, ExtFootE X Y T2 b → mem' b = mem b) (h : RS2A X T2 Sh2 mem' r t) : RS2A X T2 Sh2 mem r t := by
  induction h with
  | root hX => exact .root hX
  | @stepRoot i hX hi h3 hc =>
    have h1k : i.val < 1024 := by have := s2Top1k; omega
    rw [hE _ (rootFootE hX (hxal _ hX) h1k)] at h3 hc ⊢
    exact .stepRoot hX hi h3 hc
  | @stepPt t i _ ht h12 hi h3 hc ih =>
    rw [hE _ (.s2pt t i ht hi)] at h3 hc ⊢
    exact .stepPt ih ht h12 hi h3 hc

theorem RS2A.inv {r t : U64} (h : RS2A X T2 Sh2 mem r t) :
    (t = r ∧ r ∈ X) ∨
    (∃ i : U64, r ∈ X ∧ i.val < Fl4SpecA64.s2Geom.topMask + 1 ∧ (mem (peAF r i) &&& 3#u64) = 3#u64 ∧
      dTabA (mem (peAF r i)) ∈ T2 ∧ t = dTabA (mem (peAF r i))) ∨
    (∃ t0 i : U64, RS2A X T2 Sh2 mem r t0 ∧ t0 ∈ T2 ∧ 12 < Sh2 t0 ∧ i.val < 512 ∧
      (mem (peAF t0 i) &&& 3#u64) = 3#u64 ∧ dTabA (mem (peAF t0 i)) ∈ T2 ∧ t = dTabA (mem (peAF t0 i))) := by
  cases h with
  | root hX => exact Or.inl ⟨rfl, hX⟩
  | stepRoot hX hi h3 hc => exact Or.inr (Or.inl ⟨_, hX, hi, h3, hc, rfl⟩)
  | stepPt hp ht h12 hi h3 hc => exact Or.inr (Or.inr ⟨_, _, hp, ht, h12, hi, h3, hc, rfl⟩)

/-- **Two rooted Stage-2 paths to one table start at one root.** -/
theorem rs2_unique (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ) (U : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ)
    {r1 t : U64} (h1 : RS2A X T2 Sh2 mem r1 t) (ha1 : ActiveS2RootA Pp X σ r1) :
    ∀ {r2 : U64}, RS2A X T2 Sh2 mem r2 t → ActiveS2RootA Pp X σ r2 → r1 = r2 := by
  induction h1 with
  | root hX =>
    intro r2 h2 ha2
    rcases h2.inv with ⟨e, -⟩ | ⟨i, hX2, hi, h3, hc, e⟩ | ⟨t0, i, hp, ht, h12, hi, h3, hc, e⟩
    · exact e
    · exact absurd e.symm (E.t2x _ hc _ hX).1
    · exact absurd e.symm (E.t2x _ hc _ hX).1
  | @stepRoot i hX hi h3 hc =>
    intro r2 h2 ha2
    have hi1k : i.val < 1024 := by have := s2Top1k; omega
    have w1 : S2EntryA Pp X T2 Sh2 mem σ (peAF r1 i) := Or.inl ⟨r1, i, ha1, hi, rfl⟩
    rcases h2.inv with ⟨e, hX2⟩ | ⟨i2, hX2, hi2, h32, hc2, e⟩ | ⟨t0, i2, hp, ht, h12, hi2, h32, hc2, e⟩
    · exact absurd e (E.t2x _ hc _ hX2).1
    · have w2 : S2EntryA Pp X T2 Sh2 mem σ (peAF r2 i2) := Or.inl ⟨r2, i2, ha2, hi2, rfl⟩
      have := U.inj2 _ _ w1 w2 h3 h32 e hc
      have hi2k : i2.val < 1024 := by have := s2Top1k; omega
      exact root_root_eq E hX hX2 hi1k hi2k this
    · have w2 : S2EntryA Pp X T2 Sh2 mem σ (peAF t0 i2) := Or.inr ⟨t0, i2, hp.toReach ha2, ht, h12, hi2, rfl⟩
      have := U.inj2 _ _ w1 w2 h3 h32 e hc
      exact absurd this (root_tab_ne E hX ht hi1k hi2)
  | @stepPt t0 i hp ht h12 hi h3 hc ih =>
    intro r2 h2 ha2
    have w1 : S2EntryA Pp X T2 Sh2 mem σ (peAF t0 i) := Or.inr ⟨t0, i, hp.toReach ha1, ht, h12, hi, rfl⟩
    rcases h2.inv with ⟨e, hX2⟩ | ⟨i2, hX2, hi2, h32, hc2, e⟩ | ⟨t1, i2, hp2, ht2, h122, hi2, h32, hc2, e⟩
    · exact absurd e (E.t2x _ hc _ hX2).1
    · have hi2k : i2.val < 1024 := by have := s2Top1k; omega
      have w2 : S2EntryA Pp X T2 Sh2 mem σ (peAF r2 i2) := Or.inl ⟨r2, i2, ha2, hi2, rfl⟩
      have := U.inj2 _ _ w1 w2 h3 h32 e hc
      exact absurd this.symm (root_tab_ne E hX2 ht hi2k hi)
    · have w2 : S2EntryA Pp X T2 Sh2 mem σ (peAF t1 i2) := Or.inr ⟨t1, i2, hp2.toReach ha2, ht2, h122, hi2, rfl⟩
      have := U.inj2 _ _ w1 w2 h3 h32 e hc
      have et := (peAF_injA_s (Nat.mod_eq_zero_of_dvd (E.tal t0 ht)) (Nat.mod_eq_zero_of_dvd (E.tal t1 ht2)) hi hi2 this).1
      subst et
      exact ih hp2 ha2

end s2

section clear
variable {th : TypedHeapA} {Pp S1 X Y T2 : Set U64} {Sh2 : U64 → Nat} {Lv : U64 → Nat} {mem mem' : U64 → U64}
  {ksb : U64} {σ σ' : Fl4SpecA64.State Unit}

/-- A root of `X` reached from `r` is `r` (a Stage-2 table is no root). -/
theorem RS2A.eq_of_mem (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ) {r t : U64} (h : RS2A X T2 Sh2 mem r t)
    (ht : t ∈ X) : t = r := by
  rcases h.inv with ⟨e, -⟩ | ⟨i, -, -, -, hc, e⟩ | ⟨t0, i, -, -, -, -, -, hc, e⟩
  · exact e
  · rw [e] at ht; exact absurd rfl (E.t2x _ hc _ ht).1
  · rw [e] at ht; exact absurd rfl (E.t2x _ hc _ ht).1

/-- **The walk of an address from a Stage-2 root is a rooted path to the table of each of its slots.** -/
theorem walk_rs2 (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ) {r0 va t w : U64} {sh n : Nat}
    (W : WalkSlotA (· ∈ T2) mem va t sh n w) (hT : S2WalkTabA Pp X T2 Sh2 mem σ t sh n)
    (hR : RS2A X T2 Sh2 mem r0 t) :
    ∃ t' j : U64, RS2A X T2 Sh2 mem r0 t' ∧
      ((t' ∈ X ∧ j.val < Fl4SpecA64.s2Geom.topMask + 1) ∨ (t' ∈ T2 ∧ j.val < 512)) ∧ w = peAF t' j := by
  revert hR
  induction W with
  | here t sh n =>
    intro hR
    have hn := hT.n_pos
    refine ⟨t, _, hR, ?_, rfl⟩
    rcases hT with ⟨ha, rfl, rfl⟩ | ⟨htT, hr, rfl, rfl⟩
    · exact Or.inl ⟨ha.1, walkIdx_lt va _ _ hn.1 hn.2⟩
    · exact Or.inr ⟨htT, walkIdx_lt va _ _ hn.1 hn.2⟩
  | @down t sh n w h3 h12 hc W' ih =>
    intro hR
    have hn := hT.n_pos
    have hi := walkIdx_lt va sh n hn.1 hn.2
    obtain ⟨hT', -⟩ := S2WalkTabA.step E hT hi h3 h12 hc
    refine ih hT' ?_
    rcases hT with ⟨ha, rfl, rfl⟩ | ⟨htT, hr, rfl, rfl⟩
    · have := RS2A.eq_of_mem E hR ha.1
      subst this
      exact .stepRoot ha.1 hi h3 hc
    · exact .stepPt hR htT h12 hi h3 hc

theorem S2RootOfAsidA.ofActive {r : U64} (h : ActiveS2RootA Pp X σ r) : ∃ a : U64, S2RootOfAsidA Pp X σ a r := by
  obtain ⟨hr, asid, p, f, h0, hp, htab, hk, hf⟩ := h
  have hv : (⟨BitVec.ofNat 64 asid.toNat⟩ : U64).val = asid.toNat := by
    show (BitVec.ofNat 64 asid.toNat).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le asid.isLt (Nat.pow_le_pow_right (by norm_num) (by decide)))
  have he : BitVec.ofNat 16 (⟨BitVec.ofNat 64 asid.toNat⟩ : U64).val = asid := by
    rw [hv]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt asid.isLt
  exact ⟨⟨BitVec.ofNat 64 asid.toNat⟩, hr, p, f, by rw [he]; exact h0, hp, by rw [he]; exact htab, hk,
    by rw [he]; exact hf⟩

theorem S2RootOfAsidA.congr {a b r : U64} (h : BitVec.ofNat 16 a.val = BitVec.ofNat 16 b.val)
    (hr : S2RootOfAsidA Pp X σ a r) : S2RootOfAsidA Pp X σ b r := by
  obtain ⟨hX, p, f, h0, hp, htab, hk, hf⟩ := hr
  exact ⟨hX, p, f, by rw [← h]; exact h0, hp, by rw [← h]; exact htab, hk, by rw [← h]; exact hf⟩

/-- **`VsUniqA` across the removal of an ASID entry** (module docstring): the active ASID roots and the Stage-2 roots
only shrink, no table descriptor changes, the caps are kept. A mapped page-table cap whose ASID was removed is left
with no reachable descriptor (the forest identifies the root of any surviving path with the old one). -/
theorem VsUniqA.of_clear (U : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ) (R : VsRelA Pp S1 Lv X Y mem ksb σ)
    (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ)
    (hmE : ∀ b, ExtFootE X Y T2 b → mem' b = mem b)
    (hT1 : ∀ t j : U64, S1TabA S1 Y t → j.val < 512 → mem' (peAF t j) = mem (peAF t j))
    (hAS : ∀ a r, ActiveAsidRootA mem' ksb Pp a r → ActiveAsidRootA mem ksb Pp a r)
    (hS2 : ∀ r, ActiveS2RootA Pp X σ' r → ActiveS2RootA Pp X σ r)
    (hSR : ∀ a r, S2RootOfAsidA Pp X σ' a r → S2RootOfAsidA Pp X σ a r)
    (hcap : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y) :
    VsUniqA th Pp S1 X Y T2 Sh2 mem' ksb σ' := by
  have hPold : ∀ {tag sh t}, VsPathA Pp S1 Y mem' ksb tag sh t → VsPathA Pp S1 Y mem ksb tag sh t := by
    intro tag sh t h
    induction h with
    | native ha ht hS => exact .native (hAS _ _ ha) ht hS
    | high ha ht hy => exact .high (hAS _ _ ha) ht hy
    | @child tag t i sh _ htb h12 hi h3 ih =>
      rw [hT1 t i htb hi] at h3 ⊢
      exact .child ih htb h12 hi h3
  have hReach : ∀ {q}, S2ReachA Pp X T2 Sh2 mem' σ' q → S2ReachA Pp X T2 Sh2 mem σ q := by
    intro q h
    induction h with
    | root ha => exact .root (hS2 _ ha)
    | @stepRoot r j ha hj h3 ht2 =>
      have h1k : j.val < 1024 := by have := s2Top1k; omega
      rw [hmE _ (rootFootE ha.1 (E.xal r ha.1) h1k)] at h3 ht2 ⊢
      exact .stepRoot (hS2 _ ha) hj h3 ht2
    | @stepPt t j _ ht h12 hj h3 ht2 ih =>
      rw [hmE _ (.s2pt t j ht hj)] at h3 ht2 ⊢
      exact .stepPt ih ht h12 hj h3 ht2
  have hS2E : ∀ {w}, S2EntryA Pp X T2 Sh2 mem' σ' w → S2EntryA Pp X T2 Sh2 mem σ w := by
    rintro w (⟨r, j, ha, hj, rfl⟩ | ⟨t, j, hr, ht, h12, hj, rfl⟩)
    · exact Or.inl ⟨r, j, hS2 _ ha, hj, rfl⟩
    · exact Or.inr ⟨t, j, hReach hr, ht, h12, hj, rfl⟩
  have hActive : ∀ {w r0 : U64} {va : U64}, ActiveS2RootA Pp X σ r0 → S2EntryA Pp X T2 Sh2 mem' σ' w →
      WalkSlotA (· ∈ T2) mem va r0 Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1) w →
      ActiveS2RootA Pp X σ' r0 := by
    intro w r0 va ha0 hw W
    obtain ⟨t', j', hR', hc', hwe⟩ := walk_rs2 E W (Or.inl ⟨ha0, rfl, rfl⟩) (.root ha0.1)
    rcases hw with ⟨r', j, ha', hj, hwe'⟩ | ⟨t, j, hrch, ht, h12, hj, hwe'⟩
    · have hj1k : j.val < 1024 := by have := s2Top1k; omega
      rcases hc' with ⟨hX', hj'⟩ | ⟨ht', hj'⟩
      · have hj'1k : j'.val < 1024 := by have := s2Top1k; omega
        have e := root_root_eq E ha'.1 hX' hj1k hj'1k (hwe'.symm.trans hwe)
        have e2 := RS2A.eq_of_mem E hR' hX'
        rw [← e2, ← e]
        exact ha'
      · exact absurd (hwe'.symm.trans hwe) (root_tab_ne E ha'.1 ht' hj1k hj')
    · obtain ⟨r', ha', hr'⟩ := RS2A.ofReach hrch
      have hr0 : RS2A X T2 Sh2 mem r' t := RS2A.of_mem E.xal hmE hr'
      rcases hc' with ⟨hX', hj'⟩ | ⟨ht', hj'⟩
      · have hj'1k : j'.val < 1024 := by have := s2Top1k; omega
        exact absurd (hwe'.symm.trans hwe) (fun h => root_tab_ne E hX' ht hj'1k hj h.symm)
      · have et := (peAF_injA_s (Nat.mod_eq_zero_of_dvd (E.tal t ht)) (Nat.mod_eq_zero_of_dvd (E.tal t' ht')) hj hj'
          (hwe'.symm.trans hwe)).1
        subst et
        have := rs2_unique E U hr0 (hS2 _ ha') hR' ha0
        rw [← this]
        exact ha'
  refine { t2 := ?_, s1 := ?_, out := ?_, inj2 := ?_, rootInj2 := ?_, inj1 := ?_, rootInj1 := ?_, rootOnce := ?_, ptOnce := ?_ }
  · intro y hy ptr asid va hcp hT w hw h3 hd
    rw [hcap y hy] at hcp
    have hw0 := hS2E hw
    have hf : mem' w = mem w := hmE w (hw0.foot E.xal)
    rw [hf] at h3 hd
    obtain ⟨r0, hr0, hws⟩ := U.t2 y hy ptr asid va hcp hT w hw0 h3 hd
    have hA' := hActive hr0.active hw hws
    obtain ⟨a2, ha2⟩ := S2RootOfAsidA.ofActive hA'
    have h2 := hSR _ _ ha2
    have hrr := U.rootInj2 _ _ _ h2 hr0
    refine ⟨r0, (S2RootOfAsidA.congr hrr ha2), hws.of_mem' ?_⟩
    intro t' sh' n' hh
    apply hmE _
    rcases hh with ⟨rfl, rfl⟩ | ⟨ht', rfl⟩
    · exact rootFootE hr0.1 (E.xal _ hr0.1)
        (Nat.lt_of_lt_of_le (walkIdx_lt va sh' _ (Nat.succ_pos _) (Nat.le_trans s2Top1k (by norm_num))) s2Top1k)
    · exact .s2pt t' _ ht' (walkIdx_lt va sh' 512 (by norm_num) (by norm_num))
  · intro y hy ptr asid va hcp hS tag sh t j hpath htab' h12 hj h3 hd
    rw [hcap y hy] at hcp
    have p0 := hPold hpath
    have hf := hT1 t j htab' hj
    rw [hf] at h3 hd
    obtain ⟨raw, hact, hw⟩ := U.s1 y hy ptr asid va hcp hS tag sh t j p0 htab' h12 hj h3 hd
    obtain ⟨a'', raw'', ha'', hrp''⟩ := RPathA.ofPath hpath
    have hrp0 := hrp''.of_mem hT1
    have hS1f : ∀ t' sh', S1TabA S1 Y t' →
        mem' (peAF t' (walkIdx va sh' 512)) = mem (peAF t' (walkIdx va sh' 512)) := fun t' sh' h =>
      hT1 t' _ h (walkIdx_lt va sh' 512 (by norm_num) (by norm_num))
    have fin : ∀ {tg : U64} {sh0 : Nat} {t0 : U64},
        WalkSlotA (S1TabA S1 Y) mem va t0 sh0 512 (peAF t j) → RPathA S1 Y mem raw tg sh0 t0 → S1TabA S1 Y t0 →
        ActiveAsidRootA mem' ksb Pp asid raw := by
      intro tg sh0 t0 W hr hb
      obtain ⟨t', sh', j', hrp, htb2, hj', hwe⟩ := walk_rpath W rfl hr hb
      have et := (peAF_injA_s (S1TabA.mod4k R htab') (S1TabA.mod4k R htb2) hj hj' hwe).1
      subst et
      have hq : raw'' = raw := rpath_unique R U hrp0 (hAS _ _ ha'') hrp hact
      subst hq
      have := U.rootInj1 _ _ _ (hAS _ _ ha'') hact
      subst this
      exact ha''
    rcases hw with ⟨h0, hr, hws⟩ | ⟨h2, hy2, hws⟩
    · refine ⟨raw, fin hws (.native h0 hr) (Or.inl hr), Or.inl ⟨h0, hr, hws.of_mem' ?_⟩⟩
      rintro t' sh' n' (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
      · exact hS1f _ _ (Or.inl hr)
      · exact hS1f _ _ h
    · refine ⟨raw, fin hws (.high h2 hy2) (Or.inr ⟨untagA raw, hy2, rfl⟩), Or.inr ⟨h2, hy2, hws.of_mem' ?_⟩⟩
      rintro t' sh' n' (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
      · exact hS1f _ _ (Or.inr ⟨untagA raw, hy2, rfl⟩)
      · exact hS1f _ _ h
  · intro y hy ptr asid va hcp
    rw [hcap y hy] at hcp
    exact U.out y hy ptr asid va hcp
  · intro w1 w2 h1 h2 v1 v2 hd hT
    have h1' := hS2E h1
    have h2' := hS2E h2
    have f1 : mem' w1 = mem w1 := hmE w1 (h1'.foot E.xal)
    have f2 : mem' w2 = mem w2 := hmE w2 (h2'.foot E.xal)
    rw [f1] at v1 hd hT
    rw [f2] at v2 hd
    exact U.inj2 w1 w2 h1' h2' v1 v2 hd hT
  · intro a1 a2 r h1 h2
    exact U.rootInj2 a1 a2 r (hSR _ _ h1) (hSR _ _ h2)
  · intro tag tag' sh sh' t t' j j' p1 tb1 h12 hj v1 p2 tb2 h12' hj' v2 hd hS
    have p1' := hPold p1
    have p2' := hPold p2
    rw [hT1 t j tb1 hj] at v1 hd hS
    rw [hT1 t' j' tb2 hj'] at v2 hd
    exact U.inj1 tag tag' sh sh' t t' j j' p1' tb1 h12 hj v1 p2' tb2 h12' hj' v2 hd hS
  · intro a1 a2 raw h1 h2
    exact U.rootInj1 a1 a2 raw (hAS _ _ h1) (hAS _ _ h2)
  · refine U.rootOnce.step (RootClosedA.pos (fun y hy r h => ?_) (fun y hy r h => ?_)) (fun r hI => ?_)
    · rw [hcap y hy] at h; exact h
    · rw [hcap y hy] at h; exact h
    · exact hI.imp (fun ⟨a, raw, h, e⟩ => ⟨a, raw, hAS _ _ h, e⟩) (fun ⟨a, h⟩ => ⟨a, hSR _ _ h⟩)
  · exact U.ptOnce.step (UClosed.pos (fun y hy r h => by rw [hcap y hy] at h; exact h)
      (fun y hy r h => by rw [hcap y hy] at h; exact h)).toE

/-- **`VsUniqA` across DelAsid's pool-entry clear** (`mem'` is `mem` with the word of pool `p` at `i` zeroed, the
spec pool's entry removed). -/
theorem VsUniqA.of_clearPool {p i : U64} {f : Fl4SpecA64.AsidPool}
    (U : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ) (R : VsRelA Pp S1 Lv X Y mem ksb σ)
    (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ)
    (hp : p ∈ Pp) (hi : i.val < 512) (hk : σ.kheap (specPtr p) = some (.archObj (.asidPool f)))
    (hoff : ∀ b, VsFootA ∅ S1 Y ksb b → b ≠ peAF p i)
    (hm : ∀ b, VsFootA Pp S1 Y ksb b → b ≠ peAF p i → mem' b = mem b)
    (hmE : ∀ b, ExtFootE X Y T2 b → mem' b = mem b) (hwrite : mem' (peAF p i) = 0#u64)
    (hσk : σ'.kheap (specPtr p) =
      some (.archObj (.asidPool (Function.update f (BitVec.ofNat 9 i.val) none))))
    (hσo : ∀ q, q ≠ p → σ'.kheap (specPtr q) = σ.kheap (specPtr q))
    (hσt : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hcap : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y) :
    VsUniqA th Pp S1 X Y T2 Sh2 mem' ksb σ' := by
  have hal := Nat.mod_eq_zero_of_dvd (R.pal p hp)
  have hword : ∀ q ∈ Pp, ∀ j : U64, j.val < 512 → peAF q j = peAF p i → q = p ∧ j = i :=
    fun q hq j hj => peAF_injA_s (Nat.mod_eq_zero_of_dvd (R.pal q hq)) hal hj hi
  have hmV : ∀ b, VsFootA ∅ S1 Y ksb b → mem' b = mem b := fun b hb =>
    hm b (by
      cases hb with
      | asid j hj => exact .asid j hj
      | pool q j hq hj => exact absurd hq (Set.notMem_empty q)
      | pt q j hq hj => exact .pt q j hq hj
      | high y j hy hj => exact .high y j hy hj) (hoff b hb)
  have hT1 : ∀ t j : U64, S1TabA S1 Y t → j.val < 512 → mem' (peAF t j) = mem (peAF t j) := by
    intro t j htb hj
    rcases htb with ht | ⟨y0, hy0, rfl⟩
    · exact hmV _ (.pt t j ht hj)
    · exact hmV _ (.high y0 j hy0 hj)
  have hHeap : ∀ p' g, σ'.kheap (specPtr p') = some (.archObj (.asidPool g)) →
      (σ.kheap (specPtr p') = some (.archObj (.asidPool g))) ∨
      (p' = p ∧ g = Function.update f (BitVec.ofNat 9 i.val) none) := by
    intro p' g h
    by_cases e : p' = p
    · right
      subst e
      rw [hσk] at h
      cases h
      exact ⟨rfl, rfl⟩
    · left
      rw [hσo p' e] at h
      exact h
  refine VsUniqA.of_clear U R E hmE hT1 ?_ ?_ ?_ hcap
  · rintro a r ⟨hj, lo, hhj, hlo, ha', pool, hpool, hpne, htab', hpe, hrne⟩
    have htab : mem' (atAF ksb hj) = mem (atAF ksb hj) :=
      hm _ (.asid hj hhj) (hoff _ (.asid hj hhj))
    rw [htab] at htab'
    by_cases he : peAF pool lo = peAF p i
    · rw [he, hwrite] at hpe
      exact absurd hpe.symm hrne
    · rw [hm _ (.pool pool lo hpool hlo) he] at hpe
      exact ⟨hj, lo, hhj, hlo, ha', pool, hpool, hpne, htab', hpe, hrne⟩
  · rintro r ⟨hr, asid, p', f', h0, hp', htab', hkh', hf'⟩
    rw [hσt] at htab'
    rcases hHeap p' f' hkh' with hk0 | ⟨hpp, hg⟩
    · exact ⟨hr, asid, p', f', h0, hp', htab', hk0, hf'⟩
    · rw [hg] at hf'
      by_cases hlo : Fl4SpecA64.asidLowBitsOf asid = BitVec.ofNat 9 i.val
      · rw [hlo, Function.update_self] at hf'
        cases hf'
      · rw [Function.update_of_ne hlo] at hf'
        exact ⟨hr, asid, p', f, h0, hp', htab', by rw [hpp]; exact hk, hf'⟩
  · rintro a r ⟨hr, p', f', h0, hp', htab', hkh', hf'⟩
    rw [hσt] at htab'
    rcases hHeap p' f' hkh' with hk0 | ⟨hpp, hg⟩
    · exact ⟨hr, p', f', h0, hp', htab', hk0, hf'⟩
    · rw [hg] at hf'
      by_cases hlo : Fl4SpecA64.asidLowBitsOf (BitVec.ofNat 16 a.val) = BitVec.ofNat 9 i.val
      · rw [hlo, Function.update_self] at hf'
        cases hf'
      · rw [Function.update_of_ne hlo] at hf'
        exact ⟨hr, p', f, h0, hp', htab', by rw [hpp]; exact hk, hf'⟩

/-- **`VsUniqA` across DelAsidPool's ASID-table word clear** (`mem'` is `mem` with the word `i` zeroed, the spec's table
entry removed, the pools kept). -/
theorem VsUniqA.of_clearTab {i : U64} (U : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ)
    (R : VsRelA Pp S1 Lv X Y mem ksb σ) (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ) (hi : i.val < 128)
    (hk : ksb.val + 788736 ≤ 2 ^ 64)
    (hm : ∀ b, VsFootA Pp S1 Y ksb b → b ≠ atAF ksb i → mem' b = mem b)
    (h0 : mem' (atAF ksb i) = 0#u64)
    (hpg : ∀ q j : U64, j.val < 512 → (q ∈ Pp ∨ q ∈ S1 ∨ ∃ y ∈ Y, q = wa y 4096#u64) → peAF q j ≠ atAF ksb i)
    (hmE : ∀ b, ExtFootE X Y T2 b → mem' b = mem b)
    (hσt : ∀ k q, σ'.archState.armAsidTable k = some q → σ.archState.armAsidTable k = some q)
    (hσk : ∀ q, σ'.kheap q = σ.kheap q)
    (hcap : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y) :
    VsUniqA th Pp S1 X Y T2 Sh2 mem' ksb σ' := by
  have hneAt : ∀ j : U64, j.val < 128 → j ≠ i → atAF ksb j ≠ atAF ksb i := by
    intro j hj hne e
    have hv := congrArg UScalar.val e
    rw [atAF_valA hk hj, atAF_valA hk hi] at hv
    exact hne (UScalar.eq_of_val_eq (by omega))
  have hT1 : ∀ t j : U64, S1TabA S1 Y t → j.val < 512 → mem' (peAF t j) = mem (peAF t j) := by
    intro t j htb hj
    rcases htb with ht | ⟨y0, hy0, rfl⟩
    · exact hm _ (.pt t j ht hj) (hpg t j hj (Or.inr (Or.inl ht)))
    · exact hm _ (.high y0 j hy0 hj) (hpg _ j hj (Or.inr (Or.inr ⟨y0, hy0, rfl⟩)))
  refine VsUniqA.of_clear U R E hmE hT1 ?_ ?_ ?_ hcap
  · rintro a r ⟨hj, lo, hhj, hlo, ha', pool, hpool, hpne, htab', hpe, hrne⟩
    by_cases he : hj = i
    · rw [he, h0] at htab'
      exact absurd htab'.symm hpne
    · rw [hm _ (.asid hj hhj) (hneAt hj hhj he)] at htab'
      rw [hm _ (.pool pool lo hpool hlo) (hpg pool lo hlo (Or.inl hpool))] at hpe
      exact ⟨hj, lo, hhj, hlo, ha', pool, hpool, hpne, htab', hpe, hrne⟩
  · rintro r ⟨hr, asid, p', f', h0', hp', htab', hkh', hf'⟩
    exact ⟨hr, asid, p', f', h0', hp', hσt _ _ htab', by rw [← hσk]; exact hkh', hf'⟩
  · rintro a r ⟨hr, p', f', h0', hp', htab', hkh', hf'⟩
    exact ⟨hr, p', f', h0', hp', hσt _ _ htab', by rw [← hσk]; exact hkh', hf'⟩

end clear

end

end Fl4ProofsA64.P3
