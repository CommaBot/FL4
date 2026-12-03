/-
P1 (aarch64, A64-S1A gen 41): the deletion typing guarded by reachability (Architect ruling D2, 2026-12-03).

`HiDelTy`'s full `VsTy` asks `desc` at every table of `Tb`, the detached HighVSpace roots included; it fails on
reachable states (handoff trace: `delete_asid_pool` leaves a mapped root whose private level-1 table still names a
page table that is then deleted and retyped). `HiDelTyR` keeps `HiDelTy`'s placement and `roots` over all of `Hr`
and replaces the typing by R2's own narrowed typings (`VsTyR … ∅ …`, `S2TyR`). It is a projection of R2
(`HiDelTyR.ofR2`, at the active pool set).

The old finaliser lemmas are reused at the reachable sets `T = VsRt Pp ∅ Tb Lv s`, `Hr ∩ T` and `S2Rt …`
(`HiDelTyR`-free instance lemmas `HrOK.restrictT`, `S2OK.restrictT`, `S2Ty.restrictT`). A zeroed word of a
reachable table outside `Hr ∩ T` is no `R + 4088` word for any `R ∈ Hr` (`tbo_restrict`), so the typing keeps the
`hi` clause of every live root, detached ones included.

* `finKT_s2R`, `finKZ_s2R`, `tyk_s2R`: the class facts of `S2Q` over the narrowed typing;
* `DelIn.forHiDelR`, `HiDelTyR.finKZ`: `DelIn.forHiDel` / `HiDelTy.finKZ` at `HiDelTyR`;
* `HiDelTy.toR`: the old witness gives the new one.

Named premises: none (the [P] `ArchPlat` of the reused lemmas). No existing statement changes.
-/
import Fl4ProofsA64.P1.S1aStepR2Boot

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs OS Vc Ub Pt : Set U64}
  {Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The deletion typing guarded by reachability**: `HiDelTy` with R2's narrowed typings. -/
structure HiDelTyR (st : machine.Store S) [L : LawfulStore st] (Pt OS Pp Tb Hr Te : Set U64)
    (Lv Re bits : U64 → Nat) (n : U64) (s : S) : Prop where
  pools : Pp ⊆ Pt
  tables : Tb ⊆ Pt
  granules : Gran Te bits ⊆ Pt
  high : HrOK (L.ksb s) Pp Tb Lv Hr
  stage2 : S2OK Te bits Hr
  roots : HvRt st OS s ⊆ Hr
  ty : VsTyR st (L.ksb s) Pp ∅ Tb Lv s ∧ S2TyR st n Pp Hr Te Re bits s

/-- The old witness gives the guarded one. -/
theorem HiDelTy.toR {n : U64} {s : S} (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s) :
    HiDelTyR st Pt OS Pp Tb Hr Te Lv Re bits n s :=
  ⟨W.pools, W.tables, W.granules, W.high, W.stage2, W.roots, W.ty.1.toR, W.ty.2.toR⟩

/-- **R2 gives the guarded witness at its active pool set.** -/
theorem HiDelTyR.ofR2 {n : U64} {s : S} (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) :
    HiDelTyR st Pt OS (PoolSet st Pp s) Tb Hr Te Lv Re bits n s :=
  ⟨R.place.pools, R.place.tables, R.place.granules, R.place.high, R.place.stage2,
    fun _ h => R.highRoots ▸ h, R.core.stage1, R.core.stage2⟩

/-- The placement record of the guarded witness. -/
theorem HiDelTyR.place {n : U64} {s : S} (W : HiDelTyR st Pt OS Pp Tb Hr Te Lv Re bits n s) :
    S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s) :=
  ⟨W.pools, W.tables, W.granules, W.high, W.stage2⟩

/-! ## The reachable instance -/

section inst
variable {kb n : U64} {T : Set U64}

/-- `HrOK` at a sub-table-set, over the roots inside it. -/
theorem _root_.Fl4ProofsA64.P1.HrOK.restrictT (hO : HrOK kb Pp Tb Lv Hr) (hT : T ⊆ Tb) :
    HrOK kb Pp T Lv {R | R ∈ Hr ∧ R ∈ T} :=
  ⟨fun _ h => h.2, fun R h => hO.lv R h.1, fun t ht o ho h8 R hR e => hO.tb t (hT ht) o ho h8 R hR.1 e,
    fun p hp o ho h8 R hR => hO.pp p hp o ho h8 R hR.1, fun R hR => hO.asw R hR.1⟩

/-- `S2OK` at fewer objects and fewer roots. -/
theorem _root_.Fl4ProofsA64.P1.S2OK.restrictT {Te' Hr' : Set U64} (hS : S2OK Te bits Hr) (hT : Te' ⊆ Te) (hH : Hr' ⊆ Hr) :
    S2OK Te' bits Hr' :=
  have h := S2OK.sub hS hT
  ⟨h.sz, h.al, fun b hb R hR => h.hr b hb R (hH hR)⟩

/-- **`S2Ty` over the reachable roots**: a tag-2 pool entry names a reachable root. -/
theorem S2Ty.restrictT {s : S} (h1 : VsTyR st kb Pp ∅ Tb Lv s) (h2 : S2Ty st n Pp Hr Te Re bits s) :
    S2Ty st n Pp {R | R ∈ Hr ∧ R ∈ VsRt st Pp ∅ Tb Lv s} Te Re bits s := by
  refine ⟨fun p hp o ho h8 hne => ?_, fun R hR => h2.hi R hR.1, h2.desc⟩
  rcases h2.tag p hp o ho h8 hne with ⟨e, hn⟩ | ⟨e, hr⟩ | c
  · exact Or.inl ⟨e, fun h => hn h.1⟩
  · refine Or.inr (Or.inl ⟨e, hr, ?_, ?_⟩)
    · exact ((h1.pool p hp o ho h8 hne).2 e).1
    · exact VsReach.root2 hp ho h8 e
  · exact Or.inr (Or.inr c)

/-- A word of a reachable table outside the reachable roots is no `R + 4088` word of any root. -/
theorem tbo_restrict (hO : HrOK kb Pp Tb Lv Hr) (hT : T ⊆ Tb) {b : U64}
    (hb : PtW (TbO T {R | R ∈ Hr ∧ R ∈ T}) b) : ∀ R ∈ Hr, b ≠ wa R 4088#u64 := by
  obtain ⟨t, ⟨ht, htH⟩, o, ho, h8, rfl⟩ := hb
  intro R hR e
  have same := hO.tb t (hT ht) o ho h8 R hR e
  subst same
  exact htH ⟨hR, ht⟩

end inst

/-! ## The class facts over the narrowed typing -/

section s2kR
variable {Ω Sg Scs : Set U64} {Z : U64 → Nat} {kb : U64}

/-- **`FinKT` of `S2Q` over `VsTyR ∧ S2TyR`** (`finKT_s2`'s cases at the reachable sets). -/
theorem finKT_s2R (hP : P0.ArchTotal ar) (hPl : ArchPlat ar) (hR : VrOK Ω Sg Scs Z OS Vc Ub kb Pt)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) (hO : HrOK kb Pp Tb Lv Hr) (hS : S2OK Te bits Hr) :
    FinKT st ar kb Pt (fun s => VsTyR st kb Pp ∅ Tb Lv s ∧ S2TyR st hPl.ipa Pp Hr Te Re bits s) S2Q := by
  intro s a c fin hY hk hc
  let T := VsRt st Pp ∅ Tb Lv s
  let HrT : Set U64 := {R | R ∈ Hr ∧ R ∈ T}
  let TeR := S2Rt st Pp Te Re bits s
  have hT : T ⊆ Tb := VsRt_sub
  have hTR : TeR ⊆ Te := S2Rt_sub
  have hO' : HrOK kb Pp T Lv HrT := hO.restrictT hT
  have hS' : S2OK TeR bits HrT := hS.restrictT hTR fun _ h => h.1
  have hY1 : VsTy st kb Pp T Lv s := hY.1.sub
  have hY2 : S2Ty st hPl.ipa Pp HrT TeR Re bits s := S2Ty.restrictT hY.1 hY.2.sub
  have hTO : TbO T HrT ⊆ Pt := fun _ h => hTb (hT h.1)
  have hTeR : Gran TeR bits ⊆ Pt := (gran_mono hTR).trans hTe
  have hU : TbO T HrT ∪ Gran TeR bits ⊆ Pt := fun _ h => h.elim (fun h' => hTO h') (fun h' => hTeR h')
  have hRal : ∀ R ∈ Hr, Aligned (wa R 4088#u64) := fun R hRm => hR.al _ (hr_vsr hTb hO hRm)
  have keepTy : ∀ s', VsZ st kb Pt s s' → HrW st Hr s s' →
      VsTyR st kb Pp ∅ Tb Lv s' ∧ S2TyR st hPl.ipa Pp Hr Te Re bits s' :=
    fun _ v k => ⟨hY.1.keepZ hPp hTb (Set.empty_subset _) v, hY.2.keep hPp hTe hS v k⟩
  have tW : ∀ (X : Set U64), X ⊆ Pt → (∀ b, PtW X b → ∀ R ∈ Hr, b ≠ wa R 4088#u64) →
      ∀ r : (capability.Cap × capability.Cap) × S × A,
      r.1 = (.Null, .Null) ∧ Wr0 st X s r.2.1 → r.1 = (.Null, .Null) ∧
        WritesIn st s r.2.1 (VsR kb Pt) ∧
          (VsTyR st kb Pp ∅ Tb Lv r.2.1 ∧ S2TyR st hPl.ipa Pp Hr Te Re bits r.2.1) := by
    intro X hX hne r ⟨e, z⟩
    obtain ⟨w, v⟩ := wr0_vs hR (Wr0.mono hX z)
    exact ⟨e, w, keepTy _ v (Wr0.hrw (fun b hb => hR.al b (Or.inl (ptw_mono hX hb))) hRal hne z)⟩
  have neT : ∀ b, PtW (TbO T HrT) b → ∀ R ∈ Hr, b ≠ wa R 4088#u64 := fun _ hb => tbo_restrict hO hT hb
  have neG : ∀ b, PtW (Gran TeR bits) b → ∀ R ∈ Hr, b ≠ wa R 4088#u64 :=
    fun b hb => hS.hr b (gran_ptwb hS.sz (ptw_mono (gran_mono hTR) hb))
  have tT := tW _ hTO neT
  have tP := tW _ hPp fun b hb => hO.ppw hb
  have tU := tW _ hU fun b hb => (ptw_union hb).elim (neT b) (neG b)
  have tG := tW _ hTeR neG
  rcases hc with ((((⟨ptr, size, rights, mapped, asid, vaddr, rfl⟩ | ⟨p, m, ad, rfl⟩ | ⟨p, m, ad, rfl⟩) |
    ⟨p, b, rfl⟩ | ⟨ptr, size, rights, mapped, asid, vaddr, rfl⟩) | ⟨p, m, ad, v, rfl⟩ | ⟨p, m, ad, v, rfl⟩ |
    ⟨p, m, ad, v, rfl⟩) | ⟨p, l, m, ad, v, rfl⟩ | ⟨ptr, size, rights, dev, mapped, asid, vaddr, rfl⟩)
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_frame.hr (Hr := HrT) hP hO' s a ptr size rights mapped asid vaddr fin hY1 hk) tT
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_root.z hP s a p m ad fin (VsTy.ptPool (Pt := Pp) (fun _ h => h) hY1 hk ad)) tP
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_hvs.z hP s a p m ad fin (VsTy.ptPool (Pt := Pp) (fun _ h => h) hY1 hk ad)) tP
  · rw [fin_cap_eq_obj (by simp)]
    refine WP.spec_mono (fin_pool.hr hP hR hO hRal s a p b fin hk) fun r ⟨e, w, v, k⟩ => ?_
    exact ⟨e, w, keepTy _ v k⟩
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_dframe.hr (Hr := HrT) hP hO' s a ptr size rights mapped asid vaddr fin hY1 hk) tT
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_pt.s2 hP hPl hO' hS' s a p m ad v fin hY1 hY2 hk) tU
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_pd.s2 hP hPl hO' hS' s a p m ad v fin hY1 hY2 hk) tU
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_pdpt.s2 hP hPl hO' hS' s a p m ad v fin hY1 hY2 hk) tU
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_ept.s2 hP s a p l m ad v fin (VsTy.ptPool (Pt := Pp) (fun _ h => h) hY1 hk ad)) tP
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_eframe.s2 hP hPl hS' s a ptr size rights dev mapped asid vaddr fin hY1 hY2 hk) tG

/-- **`TyK` of `VsTyR ∧ S2TyR`.** -/
theorem tyk_s2R {n : U64} (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) (hO : HrOK kb Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr) :
    TyK st kb Pt (fun s => VsTyR st kb Pp ∅ Tb Lv s ∧ S2TyR st n Pp Hr Te Re bits s) :=
  fun _ _ h k => ⟨h.1.keepZ hPp hTb (Set.empty_subset _) k.vsz,
    h.2.keep hPp hTe hS k.vsz fun R hRm => k _ (hr_vsr hTb hO hRm)⟩

/-- **`FinKZ` of `S2Q` over `VsTyR ∧ S2TyR`**: `finKZ_s2` at the reachable sets of the start state. -/
theorem finKZ_s2R (hP : P0.ArchTotal ar) (hPl : ArchPlat ar) (hR : VrOK Ω Sg Scs Z OS Vc Ub kb Pt)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) (hO : HrOK kb Pp Tb Lv Hr) (hS : S2OK Te bits Hr) :
    FinKZ st ar kb Pt (fun s => VsTyR st kb Pp ∅ Tb Lv s ∧ S2TyR st hPl.ipa Pp Hr Te Re bits s) S2Q := by
  intro s a c fin hY hk hc
  have hT : VsRt st Pp ∅ Tb Lv s ⊆ Tb := VsRt_sub
  have hTR : S2Rt st Pp Te Re bits s ⊆ Te := S2Rt_sub
  exact finKZ_s2 hP hPl hR hPp (hT.trans hTb) ((gran_mono hTR).trans hTe) (hO.restrictT hT)
    (hS.restrictT hTR fun _ h => h.1) s a c fin ⟨hY.1.sub, S2Ty.restrictT hY.1 hY.2.sub⟩ hk hc

end s2kR

/-! ## The deletion inputs at the guarded witness -/

/-- `DelIn.forHiDel` at the guarded witness. -/
theorem DelIn.forHiDelR {s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hPl : ArchPlat ar)
    (W : HiDelTyR st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s) :
    DelIn st ar H Cs OS Vc Ub Pt S2Q (fun q => VsTyR st (L.ksb s) Pp ∅ Tb Lv q ∧
      S2TyR st hPl.ipa Pp Hr Te Re bits q) s where
  del := I.del
  fin := finKT_s2R I.del.arch hPl I.del.vr W.pools W.tables W.granules W.high W.stage2
  tyk := tyk_s2R W.pools W.tables W.granules W.high W.stage2
  kl := fun c hc => I.kl c (I.s2 c hc)
  kv := fun c hc => I.kv c (I.s2 c hc)
  s2 := fun _ h => h
  ts := I.ts
  vty := I.vty
  ty := W.ty
  irq := I.irq
  vcc := I.vcc
  fu := I.fu

/-- `HiDelTy.finKZ` at the guarded witness. -/
theorem HiDelTyR.finKZ {s : S} {hPl : ArchPlat ar}
    (W : HiDelTyR st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) :
    FinKZ st ar (L.ksb s) Pt (fun q => VsTyR st (L.ksb s) Pp ∅ Tb Lv q ∧
      S2TyR st hPl.ipa Pp Hr Te Re bits q) S2Q :=
  finKZ_s2R I.del.arch hPl I.del.vr W.pools W.tables W.granules W.high W.stage2

end Fl4ProofsA64.P1.W7.R.ST
