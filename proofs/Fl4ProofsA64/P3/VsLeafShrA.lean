/-
P3 (aarch64, A64-P3 Stage 5, line `vsinv`): **`VsUniqA` obligations of the leaf writes**.

* `hshr_oneA`, `s1Entry_offA`, `s2Entry_offA`: one written word of a page `q`; `q` outside the Stage-1 tables resp. the
  Stage-2 pages.
* `S1EntryA.notTab_of_relHi`: the window version of `S1EntryA.notTab_of_rel`.
* `VsUniqA.of_descEqA`: `VsUniqA` across a step that keeps every descriptor's type bits and table address (the access
  flag clear).

No named premise. New module.
-/
import Fl4ProofsA64.P3.VsUniqShrinkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Classical

local notation "wa" => core.num.U64.wrapping_add

theorem hshr_oneA {mem mem' : U64 → U64} {q i : U64} (hq : q.val % 4096 = 0)
    (hm : ∀ w, Aligned w → w ≠ peAF q i → mem' w = mem w)
    {Pp X T2 : Set U64} {Sh2 : U64 → Nat} {σ0 : Fl4SpecA64.State Unit} {S1 Y : Set U64} {kb : U64}
    (h2 : S2EntryA Pp X T2 Sh2 mem' σ0 (peAF q i) → NotTabA (mem' (peAF q i)))
    (h1 : S1EntryA Pp S1 Y mem' kb (peAF q i) → NotTabA (mem' (peAF q i))) :
    ∀ j : U64, j.val < 512 →
      (S2EntryA Pp X T2 Sh2 mem' σ0 (peAF q j) ∨ S1EntryA Pp S1 Y mem' kb (peAF q j)) →
      mem' (peAF q j) = mem (peAF q j) ∨ NotTabA (mem' (peAF q j)) := by
  intro j hj hP
  by_cases e : peAF q j = peAF q i
  · rw [e] at hP ⊢; exact Or.inr (hP.elim h2 h1)
  · exact Or.inl (hm _ (peAF_alignedA hq hj) e)

variable {Pp S1 X Y T2 : Set U64} {Sh2 Lv : U64 → Nat} {mem mem' : U64 → U64} {ksb : U64}
  {σ σ' : Fl4SpecA64.State Unit}

/-- A word of a page that is no Stage-1 table and no window table is no Stage-1 entry. -/
theorem s1Entry_offA (R : VsRelA Pp S1 Lv X Y mem ksb σ) {q i : U64} (hq : q.val % 4096 = 0) (hi : i.val < 512)
    (h1 : q ∉ S1) (h2 : ∀ y ∈ Y, q ≠ wa y 4096#u64) {m : U64 → U64} {kb : U64}
    (h : S1EntryA Pp S1 Y m kb (peAF q i)) : False := by
  obtain ⟨-, -, τ, i', -, hτ, -, hi', e⟩ := h
  have := (peAF_injA_s (S1TabA.mod4k R hτ) hq hi' hi e.symm).1
  subst this
  rcases hτ with h | ⟨y, hy, e⟩
  · exact h1 h
  · exact h2 y hy e

/-- A word of a Stage-1 table or window table is no Stage-2 entry. -/
theorem s2Entry_offA (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ) {q i : U64} (hq : q.val % 4096 = 0) (hi : i.val < 512)
    (hv : q ∈ VsPtA Pp S1 Y) {m : U64 → U64} {σ0 : Fl4SpecA64.State Unit}
    (h : S2EntryA Pp X T2 Sh2 m σ0 (peAF q i)) : False := by
  rcases h with ⟨r, j, hr, hj, e⟩ | ⟨t, j, -, ht, -, hj, e⟩
  · have hj1k : j.val < 1024 := by have := s2Top1k; omega
    obtain ⟨q', j', hq', hj', hpe⟩ := rootWordE (E.xal r hr.1) hj1k
    have hq4 : q'.val % 4096 = 0 := by
      rcases hq' with h | h <;> rw [h]
      · exact Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4096 ∣ 8192) (E.xal r hr.1))
      · exact waWin_modA (E.xal r hr.1)
    have := (peAF_injA_s hq4 hq hj' hi (hpe.symm.trans e.symm)).1
    subst this
    exact (E.pgd q' (Or.inr ⟨r, hr.1, hq'⟩)).1 hv
  · have := (peAF_injA_s (Nat.mod_eq_zero_of_dvd (E.tal t ht)) hq hj hi e.symm).1
    subst this
    exact (E.pgd t (Or.inl ht)).1 hv

theorem S1EntryA.notTab_of_relHi (R' : VsRelA Pp S1 Lv X Y mem' ksb σ') {b y j : U64}
    (hE : S1EntryA Pp S1 Y mem' ksb b) (hb : b = peAF (wa y 4096#u64) j) (hy : y ∈ Y) (hj : j.val < 512)
    {l1 : Fin 512 → Fl4SpecA64.PTE} (hk : σ'.kheap (specPtr y) = some (.archObj (.ext (.highVSpace l1))))
    (hnt : ∀ ppn, l1 ⟨j.val, hj⟩ ≠ .pageTablePTE ppn) : NotTabA (mem' b) := by
  obtain ⟨tag, sh, τ, i', hpath, hτ, h12, hi', hb'⟩ := hE
  have hτp := (peAF_injA_s (S1TabA.mod4k R' hτ) (waWin_modA (R'.yal y hy)) hi' hj (hb'.symm.trans hb)).1
  subst hτp
  obtain ⟨-, hcase⟩ := R'.path_props hpath
  rcases hcase with ⟨ht, -, -⟩ | ⟨-, -, y', hy', hact, hyc⟩
  · exact absurd ht (R'.ytb y hy)
  have ey : y' = y := by
    have h1 := wa4096_val (R'.yal y' hy')
    have h2 := wa4096_val (R'.yal y hy)
    have := congrArg UScalar.val hyc
    exact UScalar.eq_of_val_eq (by omega)
  rw [ey] at hact
  obtain ⟨l1', hk', hrel⟩ := R'.high y hy
  have e : l1' = l1 := by
    have h := Option.some.inj (hk'.symm.trans hk)
    injection h with h1
    injection h1 with h2
    injection h2 with h3
  subst e
  have hr := hrel hact j hj
  subst hb
  intro h3
  obtain ⟨hb0, hb1⟩ := (and3_bits_sh _).1 h3
  rcases hpte : l1' ⟨j.val, hj⟩ with _ | ⟨a, sm, at', r⟩ | ppn
  · rw [hpte] at hr
    have h0 : dBitA (mem' (peAF (wa y 4096#u64) j)) 0 = false := hr
    rw [hb0] at h0; cases h0
  · rw [hpte] at hr
    have := hr.2.2.2.1.1 hb1
    omega
  · exact hnt ppn hpte

/-! ## Same descriptors -/

/-- Same type bits and table address. -/
def DescEqA (a b : U64) : Prop := (a &&& 3#u64) = (b &&& 3#u64) ∧ dTabA a = dTabA b

theorem DescEqA.symm {a b : U64} (h : DescEqA a b) : DescEqA b a := ⟨h.1.symm, h.2.symm⟩

/-- The words the walks read, at either state. -/
structure DescKeepA (S1 X Y T2 : Set U64) (mem mem' : U64 → U64) : Prop where
  s2r : ∀ r ∈ X, ∀ i : U64, i.val < 1024 → DescEqA (mem' (peAF r i)) (mem (peAF r i))
  s2t : ∀ t ∈ T2, ∀ i : U64, i.val < 512 → DescEqA (mem' (peAF t i)) (mem (peAF t i))
  s1 : ∀ t, S1TabA S1 Y t → ∀ i : U64, i.val < 512 → DescEqA (mem' (peAF t i)) (mem (peAF t i))

theorem DescKeepA.symm (h : DescKeepA S1 X Y T2 mem mem') : DescKeepA S1 X Y T2 mem' mem :=
  ⟨fun r hr i hi => (h.s2r r hr i hi).symm, fun t ht i hi => (h.s2t t ht i hi).symm,
    fun t ht i hi => (h.s1 t ht i hi).symm⟩

theorem S2ReachA.descEq (K : DescKeepA S1 X Y T2 mem mem') (hP : PoolKeepA Pp σ σ') {q : U64}
    (h : S2ReachA Pp X T2 Sh2 mem σ q) : S2ReachA Pp X T2 Sh2 mem' σ' q := by
  have act : ∀ r, ActiveS2RootA Pp X σ r → ActiveS2RootA Pp X σ' r := by
    rintro r ⟨hr, asid, p, f, h0, hp, ht, hk, hf⟩
    exact ⟨hr, asid, p, f, h0, hp, by rw [hP.1]; exact ht, by rw [hP.2 p hp]; exact hk, hf⟩
  induction h with
  | root ha => exact .root (act _ ha)
  | @stepRoot r i ha hi h3 hT =>
    have e := K.s2r r ha.1 i (by have := s2Top1k; omega)
    rw [← e.2]
    exact .stepRoot (act _ ha) hi (e.1.trans h3) (by rw [e.2]; exact hT)
  | @stepPt t i _ ht h12 hi h3 hT ih =>
    have e := K.s2t t ht i hi
    rw [← e.2]
    exact .stepPt ih ht h12 hi (e.1.trans h3) (by rw [e.2]; exact hT)

theorem S2EntryA.descEq (K : DescKeepA S1 X Y T2 mem mem') (hP : PoolKeepA Pp σ σ') {w : U64}
    (h : S2EntryA Pp X T2 Sh2 mem σ w) :
    S2EntryA Pp X T2 Sh2 mem' σ' w ∧ DescEqA (mem' w) (mem w) := by
  rcases h with ⟨r, i, ha, hi, rfl⟩ | ⟨t, i, hr, ht, h12, hi, rfl⟩
  · refine ⟨Or.inl ⟨r, i, ?_, hi, rfl⟩, K.s2r r ha.1 i (by have := s2Top1k; omega)⟩
    obtain ⟨hr, asid, p, f, h0, hp, htb, hk, hf⟩ := ha
    exact ⟨hr, asid, p, f, h0, hp, by rw [hP.1]; exact htb, by rw [hP.2 p hp]; exact hk, hf⟩
  · exact ⟨Or.inr ⟨t, i, hr.descEq K hP, ht, h12, hi, rfl⟩, K.s2t t ht i hi⟩

theorem VsPathA.descEq (R : VsRelA Pp S1 Lv X Y mem ksb σ) (K : DescKeepA S1 X Y T2 mem mem')
    (hA : ∀ b, AsidWordsA Pp ksb b → mem' b = mem b) {tag : U64} {sh : Nat} {q : U64}
    (h : VsPathA Pp S1 Y mem ksb tag sh q) : VsPathA Pp S1 Y mem' ksb tag sh q := by
  have act : ∀ asid raw, ActiveAsidRootA mem ksb Pp asid raw → ActiveAsidRootA mem' ksb Pp asid raw := by
    rintro asid raw ⟨hi, lo, h1, h2, h3, pool, hp, h0, h4, h5, h6⟩
    exact ⟨hi, lo, h1, h2, h3, pool, hp, h0, (hA _ (Or.inl ⟨hi, h1, rfl⟩)).trans h4,
      (hA _ (Or.inr ⟨pool, lo, hp, h2, rfl⟩)).trans h5, h6⟩
  induction h with
  | native ha ht hm => exact .native (act _ _ ha) ht hm
  | high ha ht hm => exact .high (act _ _ ha) ht hm
  | @child tag tb i sh _ htb h12 hi h3 ih =>
    have e := K.s1 tb htb i hi
    rw [← e.2]
    exact .child ih htb h12 hi (e.1.trans h3)

theorem WalkSlotA.descEq {P : U64 → Prop} {va t w : U64} {sh n : Nat} (W : WalkSlotA P mem va t sh n w)
    (K : ∀ t' sh' n', ((t' = t ∧ n' = n) ∨ (P t' ∧ n' = 512)) →
      DescEqA (mem' (peAF t' (walkIdx va sh' n'))) (mem (peAF t' (walkIdx va sh' n')))) :
    WalkSlotA P mem' va t sh n w := by
  induction W with
  | here t sh n => exact .here t sh n
  | @down t sh n w h3 h12 hP W' ih =>
    have e := K t sh n (Or.inl ⟨rfl, rfl⟩)
    have ih' := ih (fun t' sh' n' hh => by
      rcases hh with ⟨rfl, rfl⟩ | hh
      · exact K _ _ _ (Or.inr ⟨hP, rfl⟩)
      · exact K _ _ _ (Or.inr hh))
    exact .down t sh n w (e.1.trans h3) h12 (by rw [e.2]; exact hP) (by rw [e.2]; exact ih')

theorem VsUniqA.of_descEqA {th : TypedHeapA} (U : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ)
    (R : VsRelA Pp S1 Lv X Y mem ksb σ) (R' : VsRelA Pp S1 Lv X Y mem' ksb σ')
    (K : DescKeepA S1 X Y T2 mem mem') (hA : ∀ b, AsidWordsA Pp ksb b → mem' b = mem b)
    (hP : PoolKeepA Pp σ σ') (hc : PtClosedA th S1 T2 mem mem') : VsUniqA th Pp S1 X Y T2 Sh2 mem' ksb σ' := by
  have hP' : PoolKeepA Pp σ' σ := ⟨hP.1.symm, fun p hp => (hP.2 p hp).symm⟩
  have hA' : ∀ b, AsidWordsA Pp ksb b → mem b = mem' b := fun b hb => (hA b hb).symm
  have e2 : ∀ w, S2EntryA Pp X T2 Sh2 mem' σ' w → S2EntryA Pp X T2 Sh2 mem σ w ∧ DescEqA (mem' w) (mem w) :=
    fun w h => let ⟨a, b⟩ := h.descEq K.symm hP'; ⟨a, b.symm⟩
  have p1 : ∀ tag sh t, VsPathA Pp S1 Y mem' ksb tag sh t → VsPathA Pp S1 Y mem ksb tag sh t :=
    fun _ _ _ h => h.descEq R' K.symm hA'
  have act : ∀ asid raw, ActiveAsidRootA mem' ksb Pp asid raw → ActiveAsidRootA mem ksb Pp asid raw :=
    fun _ _ h => ActiveAsidRootA.shrink (mem := mem) (mem' := mem') hA h
  have act' : ∀ asid raw, ActiveAsidRootA mem ksb Pp asid raw → ActiveAsidRootA mem' ksb Pp asid raw :=
    fun _ _ h => ActiveAsidRootA.shrink (mem := mem') (mem' := mem) hA' h
  have root : ∀ asid r, S2RootOfAsidA Pp X σ' asid r → S2RootOfAsidA Pp X σ asid r :=
    fun _ _ h => h.of_spec hP'.1 hP'.2
  have s1w : ∀ va t sh w, S1TabA S1 Y t → WalkSlotA (S1TabA S1 Y) mem va t sh 512 w →
      WalkSlotA (S1TabA S1 Y) mem' va t sh 512 w := fun va t sh w ht W =>
    W.descEq fun t' sh' n' hh => by
      rcases hh with ⟨rfl, rfl⟩ | ⟨h, rfl⟩
      · exact K.s1 _ ht _ (walkIdx_lt va sh' 512 (by norm_num) (by norm_num))
      · exact K.s1 _ h _ (walkIdx_lt va sh' 512 (by norm_num) (by norm_num))
  exact
    { t2 := fun y hy ptr asid va hcap hT w hw h3 hd => by
        obtain ⟨y0, hy0, hc0⟩ := (hc.pt y hy ptr asid va true hcap).resolve_right
          (fun h => h.elim (fun h => h.2 hT) (fun h => h.2 hT))
        obtain ⟨hw0, em⟩ := e2 w hw
        obtain ⟨r, hr, hws⟩ := U.t2 y0 hy0 ptr asid va hc0 hT w hw0 (em.1.symm.trans h3) (em.2.symm.trans hd)
        refine ⟨r, hr.of_spec hP.1 hP.2, hws.descEq fun t' sh' n' hh => ?_⟩
        have hn := s2Top1k
        rcases hh with ⟨rfl, rfl⟩ | ⟨h, rfl⟩
        · have := walkIdx_lt va sh' (Fl4SpecA64.s2Geom.topMask + 1) (by omega) (by omega)
          exact K.s2r _ hr.1 _ (by omega)
        · exact K.s2t _ h _ (walkIdx_lt va sh' 512 (by norm_num) (by norm_num))
      s1 := fun y hy ptr asid va hcap hS tag sh t i hpath htab h12 hi h3 hd => by
        obtain ⟨y0, hy0, hc0⟩ := (hc.pt y hy ptr asid va true hcap).resolve_right
          (fun h => h.elim (fun h => h.1 hS) (fun h => by cases h.1))
        have em := K.s1 t htab i hi
        obtain ⟨raw, hact, hw⟩ := U.s1 y0 hy0 ptr asid va hc0 hS tag sh t i (p1 _ _ _ hpath) htab h12 hi
          (em.1.symm.trans h3) (em.2.symm.trans hd)
        refine ⟨raw, act' _ _ hact, ?_⟩
        rcases hw with ⟨h0, hr, hws⟩ | ⟨h2, hy2, hws⟩
        · exact Or.inl ⟨h0, hr, s1w _ _ _ _ (Or.inl hr) hws⟩
        · exact Or.inr ⟨h2, hy2, s1w _ _ _ _ (Or.inr ⟨untagA raw, hy2, rfl⟩) hws⟩
      out := fun y hy ptr asid va hcap => by
        rcases hc.pt y hy ptr asid va false hcap with ⟨y0, hy0, hc0⟩ | h
        · exact U.out y0 hy0 ptr asid va hc0
        · exact h.elim (fun h => h.2) (fun h => h.2)
      inj2 := fun a b ha hb va vb e hT => by
        obtain ⟨ha0, ea⟩ := e2 a ha
        obtain ⟨hb0, eb⟩ := e2 b hb
        exact U.inj2 a b ha0 hb0 (ea.1.symm.trans va) (eb.1.symm.trans vb) (ea.2.symm.trans (e.trans eb.2))
          (ea.2 ▸ hT)
      rootInj2 := fun a1 a2 r h1 h2 => U.rootInj2 a1 a2 r (root _ _ h1) (root _ _ h2)
      inj1 := fun tag tag' sh sh' t t' i i' q1 b1 s1 i1 v1 q2 b2 s2 i2 v2 e hT => by
        have m1 := K.s1 t b1 i i1
        have m2 := K.s1 t' b2 i' i2
        exact U.inj1 tag tag' sh sh' t t' i i' (p1 _ _ _ q1) b1 s1 i1 (m1.1.symm.trans v1) (p1 _ _ _ q2) b2 s2 i2
          (m2.1.symm.trans v2) (m1.2.symm.trans (e.trans m2.2)) (m1.2 ▸ hT)
      rootInj1 := fun a1 a2 raw h1 h2 => U.rootInj1 a1 a2 raw (act _ _ h1) (act _ _ h2)
      rootOnce := U.rootOnce.step hc.root (fun r hI =>
        hI.imp (fun ⟨a, raw, h, e⟩ => ⟨a, raw, act _ _ h, e⟩) (fun ⟨a, h⟩ => ⟨a, root _ _ h⟩))
      ptOnce := U.ptOnce.step hc.ptu }

end Fl4ProofsA64.P3
