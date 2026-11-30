/-
P1 (aarch64, gen 131): **`PoolOff` and `PoolNamed` after ASIDControl MakePool** (Architect ruling of gen 131,
item A, option (b); crates/fl4-core/src/arch/aarch64/vspace.rs 1194–1228).

* **`PoolNamed`** (the ruled case fact beside MdbAsidA's `PoolOff`, `PoolOff` unchanged): every nonzero ASID-table
  entry's pool is named by an `AsidPool` cap of an `OS` slot (x86_64 P3's `VsNamed.poolT` direction "entry → cap";
  FL4 clears the entry when the last pool cap is deleted, `vspace::delete_asid_pool`).
* `vspace.set_asid_table.eq` (the written word is `ks + AtOff i`, QueueUnmD's `vspace.asid_table.eq` shape),
  `capA_wr_off` (a word off a slot's 32 bytes written keeps its cap), `RegionOffNodes.ksb`.
* The pool heap's words: **`poolH_inR`** (an aligned word of the region is a word of the new `other` object, so an
  `Ω \ Sg` word of `PoolH (H.drop R) p n`), **`poolH_w`** (an `Ω \ Sg` word of `H` stays one: off the region by
  QueueHeapDrop's `Heap.omega_drop` and `RegionIn`, as MdbPoolT's `AsW.poolH`; in the region by `poolH_inR`).
* **`PoolW.poolH`** (an old entry's pool word, from the decode's `PoolW`), **`PoolW.newPool`** (the new pool's words:
  inside the 4 KiB pool object, off `OffR`'s slots, off the state block and the nodes by the untyped's `KsOffA`).
* **`PoolPost`** (record): what MdbPoolA's `vspace.makePool.finW` exposes about the post state (the pool heap's
  `HeapOK`, the kept state-block base, the table words, the new cap, the kept caps) and **`PoolPost.poolOff`** /
  **`PoolPost.poolNamed`**: `PoolOff` and `PoolNamed` at the post state over `PoolH (H.drop R) p sb` and `OffR`.

Finding (gen 131): `PoolOff` after MakePool does **not** need `PoolNamed`. An old entry's pool word `b` (an `Ω \ Sg`
word at the decode) either lies off the region (then its object is not dropped: `RegionIn`) or inside it (then it is
a word of the new pool object `other 12` at `p`, which covers the whole region). Gen 130's stop-first missed the
second case. `PoolNamed` is still kept (new entry by the target slot `v`, old entries by their kept caps).

Named premises: none. Case facts: **`PoolNamed`** (ruled, gen 131 item A, option (b)).
-/
import Fl4ProofsA64.P1.MdbPoolT
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T Ω Sg : Set U64} {H : Heap}
variable {Cs : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-- **[case fact, ruled 2026-11-30 00:34Z, gen 131 item A (b)] `PoolNamed`**: every nonzero ASID-table entry's pool
is named by an `AsidPool` cap of `OS` (module docstring). -/
def PoolNamed (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s : S) : Prop :=
  ∀ i, vspace.asid_table st s i ⦃ pool => pool ≠ 0#u64 → ∃ y ∈ OS, ∃ b, capA st s y = .AsidPool pool b ⦄

/-! ## Small facts -/

/-- **The ASID-table write** is one word at `ks + AtOff i`. -/
theorem vspace.set_asid_table.eq (s : S) (i v : U64) :
    vspace.set_asid_table st s i v = ok (L.wr s (wa (L.ksb s) (AtOff i)) v) := by
  apply eq_of_spec_fd
  unfold vspace.set_asid_table AtOff
  rw [eq_of_spec_fd P0.Consts.vspace.N_ASID_POOLS.spec, eq_of_spec_fd P0.Consts.layout.ks.ASID_TABLE.spec]
  step as ⟨i1, hi1⟩
  try (have e1 : i1 = 127#u64 := UScalar.eq_of_val_eq (by scalar_tac)
       subst e1)
  simp only [lift, bind_ok]
  exact obj.ks_set.spec s _ _

/-- A word written off a slot's 32 bytes keeps its cap. -/
theorem capA_wr_off (hO : OSOK T Ω Sg OS) {s : S} {y b v : U64} (hy : y ∈ OS) (hb : Aligned b)
    (h : ¬ (y.val ≤ b.val ∧ b.val < y.val + 32)) : capA st (L.wr s b v) y = capA st s y := by
  obtain ⟨v8, -, -⟩ := vals hO hy
  unfold capA
  rw [L.mem_wr_ne hb (hO.al0 hy) (fun e => h ⟨by omega, by omega⟩),
    L.mem_wr_ne hb (hO.al hy (k := 8#u64) (by simp) (by simp)) (fun e => h ⟨by omega, by omega⟩)]

theorem RegionOffNodes.ksb {s s' : S} {lo hi : Nat} (hk : L.ksb s' = L.ksb s) (h : RegionOffNodes st Cs s lo hi) :
    RegionOffNodes st Cs s' lo hi := by
  unfold RegionOffNodes LawfulStore.nodeBase at *
  rw [hk]; exact h

/-! ## The pool heap's words -/

/-- **An aligned word of the region** is an `Ω \ Sg` word of the pool heap (the new `other` object covers it). -/
theorem poolH_inR {n : Nat} {p b : U64} (ha : Aligned b) (h1 : p.val ≤ b.val) (h2 : b.val < p.val + 2 ^ n) :
    b ∈ (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ n))) p n).omega ∧
      b ∉ (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ n))) p n).frame := by
  refine ⟨⟨ha, p, .other n, Heap.add_of_mem rfl, Or.inr (Or.inr (Or.inl ⟨n, rfl⟩)), h1, by
    simp only [HKind.bits]; exact h2⟩, ?_⟩
  rintro ⟨-, q, k, hq, hk, hin⟩
  rcases Heap.add_eq_some.1 hq with ⟨-, rfl⟩ | ⟨-, hq'⟩
  · rcases hk with h | ⟨z, h⟩ | ⟨h, -⟩ <;> cases h
  · obtain ⟨hD, hH⟩ := Heap.drop_eq_some.1 hq'
    apply hD
    have g1 := hin.1; have g2 := hin.2
    simp only [RegionD, hH, Option.elim, MeetsR]
    omega

/-- **An `Ω \ Sg` word of `H` is one of the pool heap** (`RegionIn`: off the region its object is kept; in the
region it is a word of the new pool object). -/
theorem poolH_w {n : Nat} {p b : U64} (hRin : RegionIn H p.val (p.val + 2 ^ n)) (ha : Aligned b) (hom : b ∈ H.omega)
    (hsg : b ∉ H.frame) :
    b ∈ (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ n))) p n).omega ∧
      b ∉ (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ n))) p n).frame := by
  by_cases hR : p.val ≤ b.val ∧ b.val < p.val + 2 ^ n
  · exact poolH_inR ha hR.1 hR.2
  have hD : OffDrop H (RegionD H p.val (p.val + 2 ^ n)) b := fun q k hq hRq hin => by
    obtain ⟨i1, i2⟩ := RegionD.inside hRin hq hRq
    exact hR ⟨by have := hin.1; omega, by have := hin.2; omega⟩
  obtain ⟨-, q, k, hq, hk, hin⟩ := Heap.omega_drop hom hD
  have hqp : q ≠ p := fun e => by
    subst e
    obtain ⟨hD', hH⟩ := Heap.drop_eq_some.1 hq
    apply hD'
    have := @Nat.one_le_two_pow k.bits
    have := @Nat.one_le_two_pow n
    simp only [RegionD, hH, Option.elim, MeetsR]
    omega
  refine ⟨⟨ha, q, k, (Heap.add_of_not (N := (· = p)) (kd := .other n) hqp).trans hq, hk, hin⟩, fun hf => ?_⟩
  obtain ⟨ha', q', k', hq', hk', hin'⟩ := hf
  rcases Heap.add_eq_some.1 hq' with ⟨-, rfl⟩ | ⟨-, hq''⟩
  · rcases hk' with h | ⟨z, h⟩ | ⟨h, -⟩ <;> cases h
  · exact hsg (Heap.frame_drop_sub ⟨ha', q', k', hq'', hk', hin'⟩)

/-- **An old entry's pool word over the pool heap** (MdbAsidA's `PoolW` at the decode's state). -/
theorem PoolW.poolH {n : Nat} {p b : U64} {s s' : S} (hRin : RegionIn H p.val (p.val + 2 ^ n))
    (hk : L.ksb s' = L.ksb s) (w : PoolW st H Cs OS s b) :
    PoolW st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ n))) p n) Cs (OffR p.val (p.val + 2 ^ n) OS) s' b :=
  ⟨w.al, (poolH_w hRin w.al w.om w.sg).1, (poolH_w hRin w.al w.om w.sg).2, fun y hy => w.os y hy.1,
    RegionOffNodes.ksb hk w.ks⟩

/-- **The new pool's words** (module docstring). -/
theorem PoolW.newPool {n : Nat} {p : U64} {s : S} (hn : n = 12)
    (hH : HeapOK (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ n))) p n))
    (hks : RegionOffNodes st Cs s p.val (p.val + 2 ^ n)) (asid : U64) :
    PoolW st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ n))) p n) Cs (OffR p.val (p.val + 2 ^ n) OS) s
      (wa p (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) := by
  subst hn
  have hp := hH.align p _ (Heap.add_of_mem rfl)
  have hf := hH.fits p _ (Heap.add_of_mem rfl)
  simp only [HKind.bits] at hp hf
  have h4 : (2 : Nat) ^ 12 = 4096 := by norm_num
  rw [h4] at hp hf
  have ha := and511 asid
  have hm := mul8_val (and511 asid)
  have hv : (wa p (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)).val = p.val + (asid &&& 511#u64).val * 8 :=
    by rw [wadd_val (by rw [hm]; omega), hm]
  have hal : Aligned (wa p (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) := by
    show _ % 8 = 0; rw [hv]; omega
  have hin := poolH_inR (H := H) (n := 12) (p := p) hal (by rw [hv]; omega) (by rw [hv]; first | omega | (rw [h4]; omega))
  refine ⟨hal, hin.1, hin.2, fun y hy hyb => ?_, RegionOffNodes.sub hks (by rw [hv]; omega) (by rw [hv]; first | omega | (rw [h4]; omega))
    (by omega)⟩
  have := hy.2
  rw [hv] at hyb
  rw [h4] at this
  omega

/-! ## The post state of MakePool -/

/-- **What MakePool's tail exposes about its post state `s`** (from the decode's state `s0`; module docstring). -/
structure PoolPost (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS : Set U64) (s0 s : S)
    (x v p sb i base : U64) : Prop where
  heap : HeapOK (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val)
  ksb : L.ksb s = L.ksb s0
  tabI : L.mem s (wa (L.ksb s0) (AtOff i)) = p
  tab : ∀ j, AtOff j ≠ AtOff i → L.mem s (wa (L.ksb s0) (AtOff j)) = L.mem s0 (wa (L.ksb s0) (AtOff j))
  capV : capA st s v = .AsidPool p base
  vR : v ∈ OffR p.val (p.val + 2 ^ sb.val) OS
  kept : ∀ y ∈ OS, y ≠ x → y ≠ v → capA st s0 y ≠ .Null →
    y ∈ OffR p.val (p.val + 2 ^ sb.val) OS ∧ capA st s y = capA st s0 y

variable {ia ie : Nat}

/-- **`PoolOff` after MakePool** over the pool heap and `OffR` (module docstring: no `PoolNamed` needed). -/
theorem PoolPost.poolOff {s0 s : S} {x v p sb fi i base : U64} (B : SysL st H Cs OS ia ie s0) (hx : x ∈ OS)
    (hcx : capA st s0 x = .Untyped p sb fi false) (hsb : sb = fl4_abi.consts.bits.ASID_POOL)
    (Pp : PoolPost st H OS s0 s x v p sb i base) (hPO : PoolOff st H Cs OS s0) :
    PoolOff st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val) Cs
      (OffR p.val (p.val + 2 ^ sb.val) OS) s := by
  have hRin := B.sys.ur.rin hx hcx
  have hks := B.sys.stz.2.2 x hx p sb fi hcx
  have h12 : sb.val = 12 := by rw [hsb]; first | rfl | decide | simp [fl4_abi.consts.bits.ASID_POOL]
  intro j
  rw [vspace.asid_table.eq, Pp.ksb]
  apply (WP.spec_ok _).2
  intro hne asid
  by_cases e : AtOff j = AtOff i
  · rw [e, Pp.tabI]
    exact PoolW.newPool h12 Pp.heap (RegionOffNodes.ksb Pp.ksb hks) asid
  · rw [Pp.tab j e] at hne ⊢
    have h0 := hPO j
    rw [vspace.asid_table.eq] at h0
    exact PoolW.poolH hRin Pp.ksb ((WP.spec_ok _).1 h0 hne asid)

/-- **`PoolNamed` after MakePool** over `OffR`: the new entry by the target slot `v`, an old one by its kept cap. -/
theorem PoolPost.poolNamed {s0 s : S} {x v p sb fi i base : U64} (hcx : capA st s0 x = .Untyped p sb fi false)
    (hv0 : capA st s0 v = .Null) (Pp : PoolPost st H OS s0 s x v p sb i base) (hPN : PoolNamed st OS s0) :
    PoolNamed st (OffR p.val (p.val + 2 ^ sb.val) OS) s := by
  intro j
  rw [vspace.asid_table.eq, Pp.ksb]
  apply (WP.spec_ok _).2
  intro hne
  by_cases e : AtOff j = AtOff i
  · rw [e, Pp.tabI]
    exact ⟨v, Pp.vR, base, Pp.capV⟩
  · rw [Pp.tab j e] at hne ⊢
    have h0 := hPN j
    rw [vspace.asid_table.eq] at h0
    obtain ⟨y, hy, b, hc⟩ := (WP.spec_ok _).1 h0 hne
    have hyx : y ≠ x := fun h => by rw [h, hcx] at hc; cases hc
    have hyv : y ≠ v := fun h => by rw [h, hv0] at hc; cases hc
    obtain ⟨hyR, hk⟩ := Pp.kept y hy hyx hyv (by rw [hc]; exact fun h => by cases h)
    exact ⟨y, hyR, b, by rw [hk, hc]⟩

/-! ## The insert's write frame -/

/-- (gen 132) **`cdt::insert` writes only `OS` slot words** (MdbStepF's `insert_with_cap.lrF` at the word set
`InOS OS`, as QueueVsWs's `osw`), with the new cap, the kept caps and the source's cap (kept, or an untyped cap). -/
theorem cdt.insert.osKU (hO : OSOK T Ω Sg OS) {s : S} (hS : MdbS st OS s) {x y : U64} {nc : capability.Cap}
    (hx : x ∈ OS) (hy : y ∈ OS) (hxy : x ≠ y) (hyc : obj.sext48 y = ok y) (hsc0 : capA st s x ≠ .Null)
    (hw : CapRt.EncWf nc) : cdt.insert st s nc x y ⦃ s' => WritesIn st s s' (InOS OS) ∧ capA st s' y = nc ∧
      (∀ z ∈ OS, z ≠ x → z ≠ y → capA st s' z = capA st s z) ∧
      (capA st s' x = capA st s x ∨ ∃ p b i d, capA st s' x = .Untyped p b i d) ⦄ := by
  obtain ⟨-, nn⟩ := hS.lnk hO hx
  have hO' : OSOK (∅ : Set U64) {b | InOS OS b} ∅ OS :=
    ⟨fun z hz => ⟨hO.al0 hz, fun o ho _ => Or.inr ⟨⟨z, hz, by rw [wv (hO.fit z hz) ho]; omega,
      by rw [wv (hO.fit z hz) ho]; omega⟩, Set.notMem_empty _⟩⟩, hO.fit, hO.disj, hO.nz⟩
  unfold cdt.insert
  rw [capA_eq, bind_ok]
  refine WP.spec_mono (cdt.insert_with_cap.lrF hO' (LR.self s) hx hy hxy hyc rfl hsc0 hw nn) fun s' h =>
    ⟨h.1.mono fun b hb => ?_, h.2.2.1, fun z hz h1 h2 => h.2.2.2.2.2.1 z hz h1 h2, h.2.2.2.2.2.2⟩
  rcases hb with ⟨t, ht, -⟩ | ⟨hb, -⟩
  · exact absurd ht (Set.notMem_empty _)
  · exact hb

/-- **`cdt::insert` writes only `OS` slot words** (MdbStepF's `insert_with_cap.lrF` at the word set `InOS OS`, as
QueueVsWs's `osw`), with the new cap and the kept caps. -/
theorem cdt.insert.osK (hO : OSOK T Ω Sg OS) {s : S} (hS : MdbS st OS s) {x y : U64} {nc : capability.Cap}
    (hx : x ∈ OS) (hy : y ∈ OS) (hxy : x ≠ y) (hyc : obj.sext48 y = ok y) (hsc0 : capA st s x ≠ .Null)
    (hw : CapRt.EncWf nc) : cdt.insert st s nc x y ⦃ s' => WritesIn st s s' (InOS OS) ∧ capA st s' y = nc ∧
      ∀ z ∈ OS, z ≠ x → z ≠ y → capA st s' z = capA st s z ⦄ :=
  WP.spec_mono (cdt.insert.osKU hO hS hx hy hxy hyc hsc0 hw) fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
