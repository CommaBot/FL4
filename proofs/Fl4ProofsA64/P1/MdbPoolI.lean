/-
P1 (aarch64, gen 129): **ASIDControl MakePool, the insert** (Architect ruling of gen 129, item 3b;
crates/fl4-core/src/arch/aarch64/vspace.rs 1194–1228, `cdt::insert(s, AsidPool { ptr: frame, asid_base: base },
parent, dest)`, cdt.rs 28–46).

The new `AsidPool p base` cap (a range key: physical, not untyped, not a frame) goes in as the child of the full,
childless `Untyped p 12 4096 false` cap of `extra[0]`: the retype shape, not the copy shape (MdbNz's `mdbO` needs
`AlikeA`, MdbTreeC's `tr` needs `UA`, both false here). `insert_with_cap` with a non-untyped new cap leaves the
source untouched (`set_untyped_cap_as_full` matches only an `Untyped` new cap; MdbTreeF's `srcU` and the full free
index), and then writes the words `insert_new_cap` writes; the lemmas below follow MdbTreeK / MdbTreeL's
`insert_new_cap` proofs (`lk`, `lkT`, `RngOneA64.insN`, `LoopK.step`'s freshness) over MdbStepF's
`insert_with_cap.lr`.

* `physA_ap` / `ptrA_ap` / `sizeA_ap` / **`RngKeyA.ap`**: the pool cap's attributes (objects.rs `cap_is_physical`,
  `Cap::ptr`, `cap_size_bits = bits::ASID_POOL = 12`).
* **`UtInvA.insK`**: MdbTreeA's `UtInvA.ins` for a non-untyped key child of the same range under a full untyped
  source with no descendants (x86 UntypedUtInv's `RetypeDelta.utinv` with one object filling the region; A64's
  `RetypeDeltaA` needs the source's old free part below the object, false for a full source).
* **`cdt.insert_with_cap.stK`**: `MdbST ∧ UtRev` along the insert, the ghost `insG src dest G`, the tree
  `update par dest (some src)`; `RngOneA64.insN` / `KindA` / `ClsA` from freshness (no `OS` key cap has the new
  cap's pointer), `NullLk` as MdbNull's `mdbN`.
* **`ZombiesFinal.insK`**: one new key cap whose pointer is no `Zombie`'s base; **`pool_zfr`** (no `Zombie` base in
  a heap hole), **`pool_fresh`** (the pool's pointer meets no key cap after the drop).
* **`PoolIns`** (record: the insert's inputs at a state), **`cdt.insert_with_cap.sysLP`** / **`cdt.insert.sysLP`**:
  MdbIrqC's `sysLI` for this insert (the other fields as there).

Named premises: none. Case facts: none new (the freshness and target-slot facts are hypotheses supplied by the
MakePool assembly: MdbUt's `ensure_no_children.noKey`, MdbBufH's `CnOmega` over the dropped heap).
-/
import Fl4ProofsA64.P1.MdbPoolG
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {Sg : Set U64}
variable {H : Heap} {Cs : Set U64} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}

/-! ## The pool cap -/

theorem physA_ap (p b : U64) : physA (.AsidPool p b) = true := by
  have h := physA_eq (.AsidPool p b); simp only [objects.cap_is_physical] at h; exact (okinj h).symm

theorem ptrA_ap (p b : U64) : ptrA (.AsidPool p b) = p := by
  have h := ptrA_eq (.AsidPool p b); simp only [capability.Cap.ptr] at h; exact (okinj h).symm

theorem sizeA_ap (p b : U64) : sizeA (.AsidPool p b) = fl4_abi.consts.bits.ASID_POOL := by
  have h := sizeA_eq (.AsidPool p b); simp only [objects.cap_size_bits] at h; exact (okinj h).symm

theorem RngKeyA.ap (p b : U64) : RngKeyA (.AsidPool p b) := ⟨physA_ap p b, rfl, rfl⟩

/-! ## The tree -/

section tree
variable {par : U64 → Option U64}

set_option maxHeartbeats 2000000 in
/-- **A non-untyped key child filling a full, childless untyped source** (module docstring). -/
theorem UtInvA.insK {s s' : S} (hU : UtInvA st OS par s) (hP : ParIn OS par) {src dest : U64}
    (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest)
    (hdp : ∀ z, par z ≠ some dest) (hdn : par dest = none)
    (hk : ∀ y ∈ OS, y ≠ dest → capA st s' y = capA st s y)
    {p b i : U64} {e : Bool} (hsc : capA st s src = .Untyped p b i e) (hfull : i.val = 2 ^ b.val)
    (qp : physA (capA st s' dest) = true) (qu : isUtA (capA st s' dest) = false)
    (qb : baseA (capA st s' dest) = baseA (capA st s src)) (qt : topA (capA st s' dest) = topA (capA st s src))
    (hut : ∀ y, ¬ Mdb.Desc par y src) :
    UtInvA st OS (Function.update par dest (some src)) s' := by
  have hD : ∀ y x, Mdb.Desc (Function.update par dest (some src)) y x ↔
      Mdb.Desc par y x ∨ (y = dest ∧ (x = src ∨ Mdb.Desc par src x)) := by
    intro y x
    rw [Mdb.desc_update_iff hdp hdn (by simpa using hsd)]
    constructor
    · rintro (h | ⟨hy, h | ⟨q, hq, h⟩⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hy, Or.inl (Option.some.inj h).symm⟩
      · exact Or.inr ⟨hy, Or.inr (by rw [Option.some.inj hq]; exact h)⟩
    · rintro (h | ⟨hy, hx | h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hy, Or.inl (by rw [hx])⟩
      · exact Or.inr ⟨hy, Or.inr ⟨src, rfl, h⟩⟩
  have ndD : ∀ x, ¬ Mdb.Desc par dest x := fun x => Mdb.not_desc_of_none hdn
  have nDd : ∀ y, ¬ Mdb.Desc par y dest := fun y => Mdb.not_desc_of_no_child hdp
  have hsrc' : capA st s' src = capA st s src := hk src hsrc hsd
  -- the source's range
  have hr := hU.reg src hsrc (by rw [hsc]; exact physA_ut _ _ _ _)
  rw [hsc] at hr
  obtain ⟨r1, r2, -⟩ := ut_rangeA (capA_ut_b hsc) hr
  have h2 : 1 ≤ 2 ^ b.val := Nat.one_le_two_pow
  rw [hsc] at qb qt
  rw [r1] at qb; rw [r2] at qt
  -- a cap of `s'` other than `dest`'s is untyped only off `dest`
  have nd : ∀ {x p' b' i' d'}, capA st s' x = .Untyped p' b' i' d' → x ≠ dest := fun h e => by
    rw [← e, h] at qu; cases qu
  refine ⟨fun x hx hp => ?_, fun x hx p' b' i' d' hc y hy => ?_, fun x hx p' b' i' d' hc y hy hp => ?_,
    fun x hx y hy hxy p' b' i1 i2 d1 d2 hcx hcy => ?_, fun x hx p' b' i' d' hc => ?_,
    fun x hx p' b' i' d' hc y hy hyx hp hdj => ?_, fun x y hd hu => ?_⟩
  -- reg
  · by_cases e : x = dest
    · rw [e, qb, qt]; omega
    · rw [hk x hx e] at hp ⊢; exact hU.reg x hx hp
  -- inc
  · have hxd := nd hc
    rw [hk x hx hxd] at hc
    rcases (hD y x).1 hy with h0 | ⟨hyd, hxs | h0⟩
    · have hyd : y ≠ dest := fun e => ndD x (by rw [← e]; exact h0)
      obtain ⟨hyO, -⟩ := desc_in hP h0
      rw [hk y hyO hyd]; exact hU.inc x hx p' b' i' d' hc y h0
    · subst hyd hxs
      rw [hsc] at hc
      injection hc with a1 a2 a3 a4
      subst a1 a2 a3 a4
      rw [qp, qb, qt]; exact ⟨rfl, le_refl _, by omega⟩
    · subst hyd
      obtain ⟨-, g2, g3⟩ := hU.inc x hx p' b' i' d' hc src h0
      rw [hsc, r1] at g2; rw [hsc, r2] at g3
      rw [qp, qb, qt]; exact ⟨rfl, g2, g3⟩
  -- noov
  · have hxd := nd hc
    rw [hk x hx hxd] at hc
    by_cases hyd : y = dest
    · subst hyd
      left; unfold DisjRA; rw [qb, qt]
      rcases hU.noov x hx p' b' i' d' hc src hsrc (by rw [hsc]; exact physA_ut _ _ _ _) with g | ⟨-, g⟩
      · unfold DisjRA at g; rw [hsc, r1, r2] at g; exact g
      · by_cases hxs : x = src
        · rw [hxs, hsc] at hc
          injection hc with a1 a2 a3 a4
          subst a1 a2 a3 a4
          left; omega
        · have hrx := hU.reg x hx (by rw [hc]; exact physA_ut _ _ _ _)
          rw [hc] at hrx
          obtain ⟨x1, x2, -⟩ := ut_rangeA (capA_ut_b hc) hrx
          unfold WithinA at g; rw [hc, x1, x2, hsc, r1, r2] at g
          have := @Nat.one_le_two_pow b'.val
          have hdj : ¬ DisjA (capA st s src) (capA st s x) := by
            unfold DisjA; rw [hc, x1, x2, hsc, r1, r2]; omega
          rcases hU.drange x hx p' b' i' d' hc src hsrc (Ne.symm hxs) (by rw [hsc]; exact physA_ut _ _ _ _) hdj
            with g' | g'
          · obtain ⟨-, -, g3⟩ := hU.inc x hx p' b' i' d' hc src g'
            rw [hsc, r2] at g3; left; omega
          · exact absurd g' (hut x)
    · rw [hk y hy hyd] at hp; rw [hk y hy hyd, hk x hx hxd]; exact hU.noov x hx p' b' i' d' hc y hy hp
  -- excl
  · rw [hk x hx (nd hcx)] at hcx; rw [hk y hy (nd hcy)] at hcy
    exact hU.excl x hx y hy hxy p' b' i1 i2 d1 d2 hcx hcy
  -- fib
  · rw [hk x hx (nd hc)] at hc; exact hU.fib x hx p' b' i' d' hc
  -- drange
  · have hxd := nd hc
    rw [hk x hx hxd] at hc
    have up : ∀ {a z}, Mdb.Desc par a z → Mdb.Desc (Function.update par dest (some src)) a z :=
      fun e => (hD _ _).2 (Or.inl e)
    have dn : ∀ {z}, (z = src ∨ Mdb.Desc par src z) → Mdb.Desc (Function.update par dest (some src)) dest z :=
      fun e => (hD _ _).2 (Or.inr ⟨rfl, e⟩)
    by_cases hyd : y = dest
    · subst hyd
      by_cases hxs : x = src
      · left; exact dn (Or.inl hxs)
      · have hd0 : ¬ DisjA (capA st s src) (capA st s x) := by
          rw [hk x hx hxd] at hdj
          unfold DisjA at hdj ⊢; rw [qb, qt] at hdj; rw [hsc, r1, r2]; exact hdj
        rcases hU.drange x hx p' b' i' d' hc src hsrc (Ne.symm hxs) (by rw [hsc]; exact physA_ut _ _ _ _) hd0
          with g | g
        · exact Or.inl (dn (Or.inr g))
        · exact absurd g (hut x)
    · rw [hk y hy hyd] at hp hdj; rw [hk x hx hxd] at hdj
      rcases hU.drange x hx p' b' i' d' hc y hy hyx hp hdj with g | g
      · exact Or.inl (up g)
      · exact Or.inr (up g)
  -- anc
  · rcases (hD y x).1 hd with h0 | ⟨hyd, -⟩
    · have hyd : y ≠ dest := fun e => ndD x (by rw [← e]; exact h0)
      have hxd : x ≠ dest := fun e => nDd y (by rw [← e]; exact h0)
      obtain ⟨hyO, hxO⟩ := desc_in hP h0
      rw [hk y hyO hyd] at hu; rw [hk x hxO hxd]; exact hU.anc x y h0 hu
    · rw [hyd, qu] at hu; cases hu

end tree

/-! ## The insert -/

section ins
variable {G : List (List U64)} {par : U64 → Option U64}

/-- **The source of the insert is untouched** when it is a full `Untyped` (MdbTreeF's `SrcU`). -/
theorem SrcU.full {d nc : capability.Cap} {p b i : U64} {e : Bool} (h : SrcU d (.Untyped p b i e) nc)
    (hfull : i.val = 2 ^ b.val) : d = .Untyped p b i e := by
  rcases h.1 with h1 | ⟨p', b', i', e', i1, h2, h3, h4⟩
  · exact h1
  · injection h2 with a1 a2 a3 a4
    subst a1 a2 a3 a4
    rw [h3]
    have : i1 = i := UScalar.eq_of_val_eq (by omega)
    rw [this]

set_option maxHeartbeats 2000000 in
/-- **`insert_with_cap` of a fresh non-untyped key cap under a full, childless `Untyped`** (module docstring). -/
theorem cdt.insert_with_cap.stK (hO : OSOK T Ω Sg OS) {s : S} (hM : MdbLk st OS G s) (hRO : RngOneA64 st G s)
    (hK : KindA st OS s) (hN : NullLk st OS s) (hC : ClsA st OS s) (hT : Mdb.MdbOK par G)
    (hU : UtInvA st OS par s) (hR : UtRev st OS s) {src dest p b i : U64} {e : Bool} {nc : capability.Cap}
    (hsrc : src ∈ G.flatten) (hd : dest ∈ OS) (hd0 : capA st s dest = .Null) (hdc : obj.sext48 dest = ok dest)
    (hsc : capA st s src = .Untyped p b i e) (hfull : i.val = 2 ^ b.val) (hw : CapRt.EncWf nc)
    (hkey : RngKeyA nc) (hpt : ptrA nc = p) (hsz : sizeA nc = b)
    (hfr : ∀ y ∈ OS, RngKeyA (capA st s y) → ptrA (capA st s y) ≠ p) (hut : ∀ y, ¬ Mdb.Desc par y src) :
    cdt.insert_with_cap st s nc (.Untyped p b i e) src dest ⦃ s' => MdbST st OS s' ∧ UtRev st OS s' ∧
      capA st s' dest = nc ∧ (∀ y ∈ OS, y ≠ dest → capA st s' y = capA st s y) ∧
      WritesIn st s s' (W7.CapW T Ω Sg) ⦄ := by
  have h0 : ∀ y ∈ OS, y ≠ 0#u64 := hO.nz
  have inOS : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hM.members y).1 hy).1
  have F := hM.lkF h0
  have os := inOS src hsrc
  have hs0 : capA st s src ≠ .Null := ((hM.members src).1 hsrc).2
  have hsc0 : capability.Cap.Untyped p b i e ≠ .Null := fun h => by cases h
  have dG : dest ∉ G.flatten := fun hm => ((hM.members dest).1 hm).2 hd0
  have hsd : src ≠ dest := fun e => dG (e ▸ hsrc)
  have hNm : NxA st s src ≠ 0#u64 → NxA st s src ∈ G.flatten := F.nxm _ hsrc
  have hnN : NxA st s src ≠ 0#u64 → NxA st s src ∈ OS := fun h => inOS _ (hNm h)
  have hNd : NxA st s src ≠ dest := fun e => by
    have h1 : NxA st s src ≠ 0#u64 := fun e0 => h0 dest hd (e ▸ e0)
    exact dG (e ▸ hNm h1)
  have hnc : nc ≠ .Null := fun h => RngKeyA.not_null (h ▸ hkey)
  refine WP.spec_mono (spec_andA (spec_andA (cdt.insert_with_cap.lrF hO (LR.self s) os hd hsd hdc hsc hsc0 hw hnN)
    (cdt.insert_with_cap.srcU hO os hd hsd hsc hw hnN))
    (cdt.insert_with_cap.utRev hO hR os hd hsd hdc hsc hsc0 hw hnN)) ?_
  rintro s' ⟨⟨⟨hW, hL, ed, -, ns, ek, -⟩, hsu⟩, hR'⟩
  have es : capA st s' src = capA st s src := by rw [hsc]; exact hsu.full hfull
  have hk : ∀ y ∈ OS, y ≠ dest → capA st s' y = capA st s y := fun y hy hyd => by
    by_cases e : y = src
    · rw [e]; exact es
    · exact ek y hy e hyd
  -- links
  have hLk : MdbLk st OS (insG src dest G) s' := by
    refine hM.ins h0 hsrc hd hd0 (by rw [ed]; exact hnc) (fun y hy hyd => by rw [hk y hy hyd]) ?_ ?_ ?_
      (fun hN => ?_) (fun y hy h1 h2 => ?_) (fun y hy h1 h2 => ?_)
    · rw [(hL src os).2]; simp
    · rw [(hL dest hd).1]; simp [hNd.symm]
    · rw [(hL dest hd).2]; simp [hsd.symm]
    · rw [(hL _ (inOS _ (hNm hN))).1]; simp [hN]
    · rw [(hL y hy).2]; simp [h1, h2]
    · rw [(hL y hy).1]; simp [h1, h2]
  -- the key facts: `dest` is the only key cap of pointer `p`
  have one : ∀ y ∈ OS, y ≠ dest → RngKeyA (capA st s' y) → ptrA (capA st s' y) ≠ ptrA (capA st s' dest) :=
    fun y hy hyd ky => by rw [hk y hy hyd, ed, hpt]; rw [hk y hy hyd] at ky; exact hfr y hy ky
  have hRO' : RngOneA64 st (insG src dest G) s' := by
    refine hRO.insN hM.nodup hsrc dG (fun y hy => hk y (inOS y hy) (fun e => dG (e ▸ hy)))
      (by rw [hsc]; exact nk_ut _ _ _ _) (fun _ y hy ky hc => ?_)
    have hyd : y ≠ dest := fun e => dG (e ▸ hy)
    rw [← hk y (inOS y hy) hyd] at ky hc
    exact one y (inOS y hy) hyd ky (ptrA_of_cls hc)
  have hK' : KindA st OS s' := ⟨fun x hx y hy kx ky hp => by
    by_cases hxd : x = dest
    · by_cases hyd : y = dest
      · rw [hxd, hyd]
      · exact (one y hy hyd ky (by rw [← hxd]; exact hp.symm)).elim
    · by_cases hyd : y = dest
      · exact (one x hx hxd kx (by rw [← hyd]; exact hp)).elim
      · rw [hk x hx hxd, hk y hy hyd]
        exact hK.kind x hx y hy (by rwa [hk x hx hxd] at kx) (by rwa [hk y hy hyd] at ky)
          (by rwa [hk x hx hxd, hk y hy hyd] at hp)⟩
  have hC' : ClsA st OS s' := ⟨fun x hx y hy kx ky hp => by
    by_cases hxd : x = dest
    · by_cases hyd : y = dest
      · rw [hxd, hyd]
      · exact (one y hy hyd ky (by rw [← hxd]; exact hp.symm)).elim
    · by_cases hyd : y = dest
      · exact (one x hx hxd kx (by rw [← hyd]; exact hp)).elim
      · rw [hk x hx hxd, hk y hy hyd]
        exact hC.cls x hx y hy (by rwa [hk x hx hxd] at kx) (by rwa [hk y hy hyd] at ky)
          (by rwa [hk x hx hxd, hk y hy hyd] at hp)⟩
  have hN' : NullLk st OS s' := fun z hz hz0 => by
    have zd : z ≠ dest := fun e => hnc (by rw [← ed, ← e]; exact hz0)
    have zs : z ≠ src := fun e => ns (by rw [← e]; exact hz0)
    rw [ek z hz zs zd] at hz0
    have nz : z ∉ G.flatten := fun m => ((hM.members z).1 m).2 hz0
    have zN : z ≠ NxA st s src := fun e => by
      by_cases h : NxA st s src = 0#u64
      · exact h0 z hz (e.trans h)
      · exact nz (e ▸ hNm h)
    obtain ⟨p0, n0⟩ := hN z hz hz0
    rw [(hL z hz).1, (hL z hz).2]
    simp only [zN, zd, zs, and_false, if_false]
    exact ⟨p0, n0⟩
  -- the tree
  have hdn : par dest = none := by
    cases e : par dest with
    | none => rfl
    | some q => exact absurd (hT.par_mem dest q e).1 dG
  have hP : ParIn OS par := fun a c e => ⟨inOS a (hT.par_mem a c e).1, inOS c (hT.par_mem a c e).2⟩
  have hsz' : sizeA nc = sizeA (capA st s src) := by rw [hsz, hsc, sizeA_ut]
  have hpt' : ptrA nc = ptrA (capA st s src) := by rw [hpt, hsc, ptrA_ut]
  have hU' := hU.insK hP os hd hsd (fun z e => dG (hT.par_mem z dest e).2) hdn hk hsc hfull
    (by rw [ed]; exact hkey.1) (by rw [ed]; exact hkey.2.1) (by unfold baseA; rw [ed, hpt'])
    (by unfold topA; rw [ed, hpt', hsz']) hut
  exact ⟨⟨_, _, hLk, hRO', hK', hN', hC', by rw [insG_eq]; exact hT.insert hsrc dG (Or.inl rfl), hU'⟩, hR', ed,
    hk, hW⟩

end ins

/-! ## `ZombiesFinal` -/

/-- **One new key cap whose pointer is no `Zombie`'s base**, every other `OS` slot's cap kept. -/
theorem ZombiesFinal.insK {s s' : S} {y : U64} {nc : capability.Cap} (h : ZombiesFinal st OS s) (hnz : NZA nc)
    (ed : capA st s' y = nc) (hk : ∀ z ∈ OS, z ≠ y → capA st s' z = capA st s z)
    (hzp : ∀ z ∈ OS, ∀ p t n, capA st s z = .Zombie p t n → ptrA nc ≠ p) : ZombiesFinal st OS s' := by
  intro z hz p t n hcz w hw hwz hkw
  have hzy : z ≠ y := fun e => by rw [e, ed] at hcz; exact hnz p t n hcz
  rw [hk z hz hzy] at hcz
  by_cases hwy : w = y
  · rw [hwy, ed]; exact hzp z hz p t n hcz
  · rw [hk w hw hwy] at hkw ⊢
    exact h z hz p t n hcz w hw hwz hkw

/-- **No `Zombie` has its base in a hole of the heap**: `Zombie` bases are `Ω` words or TCBs (MdbBufH's `CnOP`), so
off a region no object of the heap meets (for MakePool: the dropped heap and the untyped's region, `DropF.hole`). -/
theorem pool_zfr {H1 : Heap} {s : S} (hC : CnOmega st H1 OS s) {p sb : U64}
    (hole : ∀ q k, H1 q = some k → q.val + 2 ^ k.bits ≤ p.val ∨ p.val + 2 ^ sb.val ≤ q.val) :
    ∀ z ∈ OS, ∀ q t n, capA st s z = .Zombie q t n → p ≠ q := by
  intro z hz q t n hcz e
  have h1 : 1 ≤ 2 ^ sb.val := Nat.one_le_two_pow
  have hq := (hC z hz).2 q t n hcz
  subst e
  rcases hq with ⟨-, r, k, hr, -, i1, i2⟩ | hq
  · rcases hole r k hr with g | g <;> omega
  · have := @Nat.one_le_two_pow (HKind.tcb).bits
    rcases hole p .tcb hq with g | g <;> omega

/-- **The pool's pointer is fresh after the drop**: `ensure_no_children.noKey` at the decode's state (no key cap in
the region), every slot of the smaller set but the untyped's kept. -/
theorem pool_fresh {OS1 : Set U64} (hs : OS1 ⊆ OS) {s0 s : S} {x p sb fi : U64} {d : Bool}
    (hno : ∀ c ∈ OS, RngKeyA (capA st s0 c) →
      ¬ (p.val ≤ (ptrA (capA st s0 c)).val ∧ (ptrA (capA st s0 c)).val < p.val + 2 ^ sb.val))
    (hk : ∀ z ∈ OS1, z ≠ x → capA st s z = capA st s0 z) (hcx : capA st s x = .Untyped p sb fi d) :
    ∀ z ∈ OS1, RngKeyA (capA st s z) → ptrA (capA st s z) ≠ p := by
  intro z hz kz e
  have h1 : 1 ≤ 2 ^ sb.val := Nat.one_le_two_pow
  by_cases hzx : z = x
  · rw [hzx, hcx] at kz; exact nk_ut _ _ _ _ kz
  · rw [hk z hz hzx] at kz e
    exact hno z (hs hz) kz ⟨by rw [e], by rw [e]; omega⟩

/-! ## The insert on `SysL ∧ SymL` -/

/-- **MakePool's insert inputs at a state** (the source `x` full and childless, the target `y` null and placed, the
pool's pointer fresh): what `cdt.insert_with_cap.sysLP` reads besides the bundles. -/
structure PoolIns (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS : Set U64) (s : S) (x y p sb i : U64) :
    Prop where
  src : x ∈ OS
  tgt : y ∈ OS
  canon : obj.sext48 y = ok y
  cap : capA st s x = .Untyped p sb i false
  full : i.val = 2 ^ sb.val
  bits : sb = fl4_abi.consts.bits.ASID_POOL
  null : capA st s y = .Null
  nB : y ∉ BufS H.tcbs
  nE : y ∉ EptS H.tcbs
  cov : ∃ z ∈ OS, CovZ (capA st s z) y
  nd : ∀ G par, TreeA st OS G par s → ∀ z, ¬ Mdb.Desc par z x
  fresh : ∀ z ∈ OS, RngKeyA (capA st s z) → ptrA (capA st s z) ≠ p
  zfr : ∀ z ∈ OS, ∀ q t n, capA st s z = .Zombie q t n → p ≠ q

set_option maxHeartbeats 4000000 in
/-- **MakePool's insert keeps `SysL ∧ SymL` and `BlkOK`** (module docstring; MdbIrqC's `sysLI` with `stK` for the MDB and the
tree, `ZombiesFinal.insK`). -/
theorem cdt.insert_with_cap.sysLP (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s : S}
    (hb : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) {x y p sb i base : U64} (I : PoolIns st H OS s x y p sb i) :
    cdt.insert_with_cap st s (.AsidPool p base) (.Untyped p sb i false) x y ⦃ s' =>
      (SysL st H Cs OS ia ie s' ∧ SymL st H Cs s') ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ⦄ := by
  obtain ⟨hx, hy, hyc, hsc, hfull, hsb, hy0, hyB, hyE, hcd, hnd, hfr, hzp⟩ := I
  obtain ⟨Q, Rq, q⟩ := hb.1
  have hm := B.sys.stz.1.1
  have hS : MdbS st OS s := hm.mdbS
  have hxy : x ≠ y := fun e => by rw [e, hy0] at hsc; cases hsc
  have hsc0 : capability.Cap.Untyped p sb i false ≠ .Null := fun h => by cases h
  have hw : CapRt.EncWf (.AsidPool p base) := by
    have w := CapRt.decodeF_encWf (L.mem s x).bv (L.mem s (wa x 8#u64)).bv
    have e : CapRt.decodeF (L.mem s x).bv (L.mem s (wa x 8#u64)).bv = .Untyped p sb i false := hsc
    rw [e] at w; exact w.1
  have hnz : NZA (.AsidPool p base) := (fun _ _ _ h => by cases h)
  obtain ⟨-, nn⟩ := hS.lnk hO hx
  obtain ⟨G, par, hM, hRO, hK, hN, hC, hT, hU⟩ := hm
  have hsm : x ∈ G.flatten := (hM.members x).2 ⟨hx, by rw [hsc]; exact hsc0⟩
  obtain ⟨⟨-, hR, hV, hZ, hCA⟩, hz, hks⟩ := B.sys.stz
  obtain ⟨z0, hz0, hcz⟩ := hcd
  refine WP.spec_mono (WP.spec_and (WP.spec_and
    (cdt.insert_with_cap.stK hO hM hRO hK hN hC hT hU hR hsm hy hy0 hyc hsc hfull hw (RngKeyA.ap p base)
      (ptrA_ap p base) (by rw [sizeA_ap, hsb]) hfr (hnd G par ⟨hM, hT, hU⟩))
    (cdt.insert_with_cap.ubF hO hS hx hy hxy hyc hsc hsc0 hw (UB.of_not (fun _ _ _ h => by cases h))
      (fun _ _ _ _ h => by cases h; exact hU.fib x hx _ _ _ _ hsc)))
    (WP.spec_and (cdt.insert_with_cap.cov hO hCA hS hx hy hxy hyc hsc hsc0 hw hy0 fun _ => ⟨z0, hz0, hcz.1⟩)
      (cdt.insert_with_cap.covR (R := CovZ) CovZ.null (fun _ _ h => h.ut) hO B.sys.cz hS hx hy hxy hyc hsc hsc0
        hw hy0 fun _ _ => ⟨z0, hz0, hcz⟩))) ?_
  rintro s' ⟨⟨⟨m1, hR', ed, hk, w⟩, hW, u⟩, c4, cz⟩
  have g : LiveAg st H Cs s s' := LiveAg.ofCwN hb.blk w fun _ _ hb' => Or.inl hb'
  obtain ⟨y', vr', ly'⟩ := SVL.cw hb.blk ⟨Y, B.vr, B.ly⟩ w (fun _ _ hb' => Or.inl hb') u
  have nk : NamesKept st OS s s' := NamesKept.of_alike fun z hz hkz => by
    have hzy : z ≠ y := fun e => by rw [e, hy0] at hkz; exact RngKeyA.not_null hkz
    exact ⟨z, hz, by rw [hk z hz hzy]; exact AlikeA.refl _⟩
  have bi : BufInv st H OS s' := (BufInv.of B.cn B.bh).map fun z hz => by
    by_cases e : z = y
    · subst e
      refine Or.inr (Or.inr ⟨hyB, fun _ _ _ _ h => ?_, fun _ _ _ h => ?_⟩) <;> (rw [ed] at h; cases h)
    · exact Or.inr (Or.inl (hk z hz e))
  have ksk : L.ksb s' = L.ksb s := hW.1
  have ep' : EptSlot st H OS s' := B.ep.map fun z hz => by
    by_cases e : z = y
    · subst e; exact Or.inr (Or.inr hyE)
    · exact Or.inr (Or.inl (hk z hz e))
  refine ⟨⟨⟨⟨⟨⟨m1, hR', (vzW hH ⟨hV, hZ⟩ hW u).1, (vzW hH ⟨hV, hZ⟩ hW u).2, c4⟩,
      hz.insK hnz ed hk (fun z hz q t n h => by rw [ptrA_ap]; exact hzp z hz q t n h), hks.of_ub ksk u⟩,
      CapInv.ins (P := FrP H) B.sys.fr (fun _ _ _ _ _ _ _ h => by cases h) ed hk, cz,
      CapInv.ins (P := UtCP H) B.sys.ur (fun _ _ _ _ h => by cases h) ed hk⟩,
    B.ln.ag g nk, vr', ly', bi.cn, bi.bh,
    (CapInv.ins B.ci ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩ ed hk).idleMv g.idle
      (g.idleSc q.idleT),
    CapInv.ins B.sc (fun _ _ h => by cases h) ed hk,
    CtOff.ks ksk (CapInv.ins B.ct (CtOffP.of_not (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) ed hk),
    FrOff.ks ksk (CapInv.ins B.fo (fun _ _ _ _ _ _ _ h => by cases h) ed hk),
    ep',
    B.ipc.keep (IbK.of_w q.tcbs w fun y hy => ib_not_cw q hy)⟩, y'⟩, (blk_of_capw hb.blk w fun _ h => h).1⟩

/-- **`cdt::insert` of the pool cap** (cdt.rs 28–31: the source cap read from `x`). -/
theorem cdt.insert.sysLP (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s : S}
    (hb : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) {x y p sb i base : U64} (I : PoolIns st H OS s x y p sb i) :
    cdt.insert st s (.AsidPool p base) x y ⦃ s' => (SysL st H Cs OS ia ie s' ∧ SymL st H Cs s') ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ⦄ := by
  unfold cdt.insert
  rw [capA_eq, bind_ok, I.cap]
  exact cdt.insert_with_cap.sysLP hH hO hb B Y I

end ST
end R
end W7

end

end Fl4ProofsA64.P1
