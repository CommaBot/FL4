/-
P1 (aarch64, gen 70): **cap-local invariants** — `CapInv P OS s` (every `OS` slot's cap satisfies `P`), stated once
for any predicate `P` on caps, so MdbNHO's `FrameOK` (gen 64/65) and MdbUtV's untyped-cap invariant `UtRV` (gen 70)
pass the deletion loop and the CNode decode through the same proofs (no copies: MdbFrK's and MdbFrC's `FrameOK` steps
are now the `FrP` instances of the ones here, statements unchanged).

* **The deletion loop** (for `P` holding of `Null` and of every `Zombie`): every loop step's cap map keeps each `OS`
  slot's cap, nulls it, writes a `Zombie`, or copies another `OS` slot's cap (**`CapInv.cm`**): `fin` (`finXQG`'s
  `OKA`, **`CapInv.oka`**), `setz` (**`obj.Slot.set_cap.ciZ`**), `swap` (**`cdt.cap_swap_for_delete.ci`**), `pre`
  (`OSKeep`, **`CapInv.keepO`**), `emp` (`cdt.empty_slot.capsJ`, **`CapInv.emptied`**). **`LoopMZ.ciM`** adds
  `CapInv P` to any `LoopMZ` field whose invariant gives `MdbS` (gen 64's `LoopMZ.frM`, the invariant abstracted);
  (gen 102) **`LoopME.ciM`** the same for a `LoopME` field.
* **The CNode decode** (for `P` closed along MdbFrE's `FE`, `FE d c → P c → P d`): every `OS` slot after a cap step
  holds a cap `FE` some `OS` slot's cap before (**`CapInv.fe`**): **`cdt.move_cap.ciS`**, **`cdt.insert_with_cap.ciS`**
  (the source kept or made a full `Untyped`, `FE.utI`), **`cdt.swap.ciS`** (MdbUZS's step forms); top
  **`cnode.decode.cnode_ci`** (MdbUZS's one traversal `cnode.decode.cnodeQ`). (gen 102) For `P` closed along
  `AlikeA ∧ FE` (`Null` included): **`CapInv.feA`**, **`cdt.move_cap.ciA`** / **`insert_with_cap.ciA`** /
  **`swap.ciA`** (each written cap is also `AlikeA` the replaced one, an untyped made full MdbStepF's `AlikeA.ut`), top
  **`cnode.decode.cnode_ciA`**; the `ciS` steps and `cnode_ci` are their instances.
* **`FrP H`**: `FrameOK H OS s` is `CapInv (FrP H) OS s` by definition; `FrP.null`, `FrP.zombie`, `FrP.fe`.

No named premise; new definitions and theorems only.
-/
import Fl4ProofsA64.P1.MdbNHO
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64} {P : capability.Cap → Prop}

/-- **A cap-local invariant**: every `OS` slot's cap satisfies `P` (module docstring). -/
def CapInv (st : machine.Store S) [L : LawfulStore st] (P : capability.Cap → Prop) (OS : Set U64) (s : S) : Prop :=
  ∀ y ∈ OS, P (capA st s y)

/-- **Boot**: null `OS` slots. -/
theorem CapInv.empty (hP0 : P .Null) {s : S} (h : ∀ x ∈ OS, capA st s x = .Null) : CapInv st P OS s :=
  fun y hy => by rw [h y hy]; exact hP0

theorem CapInv.sub {OS' : Set U64} {s : S} (h : CapInv st P OS s) (hs : OS' ⊆ OS) : CapInv st P OS' s :=
  fun y hy => h y (hs hy)

/-! ## The deletion loop -/

/-- **`CapInv` along a cap map that keeps, nulls, writes a `Zombie` or copies an `OS` slot's cap.** -/
theorem CapInv.cm {s s' : S} (h : CapInv st P OS s) (hP0 : P .Null) (hPz : ∀ p t n, P (.Zombie p t n))
    (hc : ∀ y ∈ OS, capA st s' y = .Null ∨ (∃ p t n, capA st s' y = .Zombie p t n) ∨
      ∃ y0 ∈ OS, capA st s' y = capA st s y0) : CapInv st P OS s' := by
  intro y hy
  rcases hc y hy with e | ⟨p, t, n, e⟩ | ⟨y0, hy0, e⟩
  · rw [e]; exact hP0
  · rw [e]; exact hPz p t n
  · rw [e]; exact h y0 hy0

theorem CapInv.oka {kb : U64} {s s' : S} (h : CapInv st P OS s) (hP0 : P .Null) (hPz : ∀ p t n, P (.Zombie p t n))
    (k : OKA st OS kb s s') : CapInv st P OS s' := h.cm hP0 hPz fun y hy => by
  rcases k y hy with e | ⟨-, e⟩
  · exact Or.inr (Or.inr ⟨y, hy, okinj ((capA_eq s' y).symm.trans (e.trans (capA_eq s y)))⟩)
  · exact Or.inl (okinj ((capA_eq s' y).symm.trans e))

theorem CapInv.keepO {s s' : S} (h : CapInv st P OS s) (k : OSKeep st OS s s') : CapInv st P OS s' :=
  fun y hy => by rw [k.capA hy]; exact h y hy

theorem CapInv.emptied {s s' : S} {x : U64} (h : CapInv st P OS s) (hP0 : P .Null)
    (hcr : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y) (hx0 : capA st s' x = .Null) : CapInv st P OS s' :=
  fun y hy => by
    by_cases e : y = x
    · rw [e, hx0]; exact hP0
    · rw [hcr y hy e]; exact h y hy

/-- **A `Zombie` write keeps `CapInv`.** -/
theorem obj.Slot.set_cap.ciZ (hO : OSOK T Ω Sg OS) {s : S} {x p t n : U64} (hx : x ∈ OS)
    (hp : Canon p) (h : CapInv st P OS s) (hP0 : P .Null) (hPz : ∀ p t n, P (.Zombie p t n)) :
    obj.Slot.set_cap st x s (.Zombie p t n) ⦃ s' => CapInv st P OS s' ⦄ := by
  rw [set_cap_zombie, WP.spec_ok]
  refine h.cm hP0 hPz fun y hy => ?_
  by_cases e : y = x
  · rw [e, capA_wr2_self hO hx (decode_zw p t n hp)]; exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
  · exact Or.inr (Or.inr ⟨y, hy, capA_wr2_other hO hx hy e⟩)

/-- (gen 99) **`cap_swap_for_delete`'s exact cap map**: the two caps exchanged, every other `OS` slot's cap kept
(`cdt.swap.lrWF`'s caps; `ci` and MdbBufH's `BufInv` step read it). -/
theorem cdt.cap_swap_for_delete.capx (hO : OSOK T Ω Sg OS) {s : S} (hS : MdbS st OS s) {x1 x2 : U64}
    (hx1 : x1 ∈ OS) (hx2 : x2 ∈ OS) (hs1 : obj.sext48 x1 = ok x1) (hs2 : obj.sext48 x2 = ok x2) :
    cdt.cap_swap_for_delete st s x1 x2 ⦃ s' => capA st s' x1 = capA st s x2 ∧ capA st s' x2 = capA st s x1 ∧
      ∀ y ∈ OS, y ≠ x1 → y ≠ x2 → capA st s' y = capA st s y ⦄ := by
  unfold cdt.cap_swap_for_delete
  simp only [obj.Slot.Insts.CoreCmpPartialEqSlot.eq, bind_ok]
  split
  · rename_i heq
    have e : x1 = x2 := by simpa using heq
    subst e
    exact (WP.spec_ok _).2 ⟨rfl, rfl, fun _ _ _ _ => rfl⟩
  · rename_i hne'
    have hne : x1 ≠ x2 := by simpa using hne'
    rw [capA_eq, bind_ok, capA_eq, bind_ok]
    obtain ⟨p1, n1⟩ := hS.lnk hO hx1
    obtain ⟨p2, n2⟩ := hS.lnk hO hx2
    refine WP.spec_mono (cdt.swap.lrWF hO (LR.self s) hx1 hx2 hne hs1 hs2 (CapRt.decodeF_encWf _ _)
      (CapRt.decodeF_encWf _ _) p1 n1 p2 n2) ?_
    rintro s' ⟨-, -, e1, e2, ek⟩
    exact ⟨e1, e2, ek⟩

/-- **`cap_swap_for_delete` keeps `CapInv`** (the two caps exchanged; (gen 99) from `capx`). -/
theorem cdt.cap_swap_for_delete.ci (hO : OSOK T Ω Sg OS) {s : S} (hS : MdbS st OS s) {x1 x2 : U64}
    (hx1 : x1 ∈ OS) (hx2 : x2 ∈ OS) (hs1 : obj.sext48 x1 = ok x1) (hs2 : obj.sext48 x2 = ok x2)
    (h : CapInv st P OS s) :
    cdt.cap_swap_for_delete st s x1 x2 ⦃ s' => CapInv st P OS s' ⦄ :=
  WP.spec_mono (cdt.cap_swap_for_delete.capx hO hS hx1 hx2 hs1 hs2) fun s' ⟨e1, e2, ek⟩ y hy => by
    by_cases a1 : y = x1
    · rw [a1, e1]; exact h x2 hx2
    · by_cases a2 : y = x2
      · rw [a2, e2]; exact h x1 hx1
      · rw [ek y hy a1 a2]; exact h y hy

section steps
variable {D Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 1000000 in
/-- **`CapInv P` added to a `LoopMZ` field whose invariant gives `MdbS`** (module docstring; gen 64's `frM`). -/
theorem LoopMZ.ciM {M : S → Prop} (hP0 : P .Null) (hPz : ∀ p t n, P (.Zombie p t n)) (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS)
    (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) {s0 : S}
    (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt) (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    (hM : LoopMZ st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0))
      (fun s x p t => ZrA st OS s x p t ∧ ZrT st s x p t) M) (hMS : ∀ s, M s → MdbS st OS s) :
    LoopMZ st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0))
      (fun s x p t => ZrA st OS s x p t ∧ ZrT st s x p t) (fun s => M s ∧ CapInv st P OS s) where
  fin s a x c f hC m hx hc hX hf := WP.spec_mono (WP.spec_and (hM.fin s a x c f hC m.1 hx hc hX hf)
    (finXQG hP hO hA hV hR hK hTy hC hIO hX.2.2 hX.2.1 hC.ksb hx hc hX.1 a f))
    fun r ⟨⟨m1, z1⟩, ⟨_, _, k, _⟩⟩ => ⟨⟨m1, m.2.oka hP0 hPz k⟩, z1⟩
  zz := hM.zz
  setz s x p t n hC m hx hp hz := WP.spec_mono (WP.spec_and (hM.setz s x p t n hC m.1 hx hp hz)
    (obj.Slot.set_cap.ciZ hO hx hp m.2 hP0 hPz)) fun _ h => h
  swap s p y hC m hp hy hne hz := WP.spec_mono (WP.spec_and (hM.swap s p y hC m.1 hp hy hne hz)
    (cdt.cap_swap_for_delete.ci hO (hMS s m.1) (hDO hp) (hDO hy) (hDC p hp) (hDC y hy) m.2)) fun _ h => h
  pre s a hC m := WP.spec_mono (WP.spec_and (hM.pre s a hC m.1)
    (sched.preemption_point.jv hP hO hV hC (by rw [hC.ksb]; exact hW)))
    fun r ⟨h1, ⟨_, k, _⟩⟩ => ⟨h1, m.2.keepO k⟩
  emp s a x cl hC m hx hcl := WP.spec_mono (WP.spec_and (hM.emp s a x cl hC m.1 hx hcl)
    (cdt.empty_slot.capsJ hP hO hC hap (hMS s m.1) hx hcl)) fun r ⟨h1, h2⟩ => ⟨h1, m.2.emptied hP0 h2.1 h2.2⟩

set_option maxHeartbeats 1000000 in
/-- (gen 102) **`CapInv P` added to a `LoopME` field whose invariant gives `MdbS`** (`LoopMZ.ciM`'s steps, `setd` a
`Zombie` write as `setz`; MdbLiveW's deletion field `DelS.fieldB` is a `LoopME`). -/
theorem LoopME.ciM {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop} {Em : S → U64 → Prop}
    (hP0 : P .Null) (hPz : ∀ p t n, P (.Zombie p t n)) (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS)
    (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) {s0 : S}
    (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt) (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    (hM : LoopME st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0)) Zr Em
      M) (hMS : ∀ s, M s → MdbS st OS s) :
    LoopME st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0)) Zr Em
      (fun s => M s ∧ CapInv st P OS s) where
  fin s a x c f hC m hx hc hX hf := WP.spec_mono (WP.spec_and (hM.fin s a x c f hC m.1 hx hc hX hf)
    (finXQG hP hO hA hV hR hK hTy hC hIO hX.2.2 hX.2.1 hC.ksb hx hc hX.1 a f))
    fun r ⟨⟨m1, z1, e1⟩, ⟨_, _, k, _⟩⟩ => ⟨⟨m1, m.2.oka hP0 hPz k⟩, z1, e1⟩
  en := hM.en
  setz s x p t n hC m hx hp hz :=
    WP.spec_and (hM.setz s x p t n hC m.1 hx hp hz) (obj.Slot.set_cap.ciZ hO hx hp m.2 hP0 hPz)
  setd s x p t n hC m hx hp hz he hn :=
    WP.spec_and (hM.setd s x p t n hC m.1 hx hp hz he hn) (obj.Slot.set_cap.ciZ hO hx hp m.2 hP0 hPz)
  swap s p y hC m hp hy hne hz := WP.spec_and (hM.swap s p y hC m.1 hp hy hne hz)
    (cdt.cap_swap_for_delete.ci hO (hMS s m.1) (hDO hp) (hDO hy) (hDC p hp) (hDC y hy) m.2)
  pre s a hC m := WP.spec_mono (WP.spec_and (hM.pre s a hC m.1)
    (sched.preemption_point.jv hP hO hV hC (by rw [hC.ksb]; exact hW)))
    fun r ⟨h1, ⟨_, k, _⟩⟩ => ⟨h1, m.2.keepO k⟩
  emp s a x cl hC m hx hcl he := WP.spec_mono (WP.spec_and (hM.emp s a x cl hC m.1 hx hcl he)
    (cdt.empty_slot.capsJ hP hO hC hap (hMS s m.1) hx hcl)) fun r ⟨h1, h2⟩ => ⟨h1, m.2.emptied hP0 h2.1 h2.2⟩

end steps

/-! ## The CNode decode -/

/-- (gen 102) **`CapInv` along a cap map whose every cap is `Null` or `AlikeA` an `OS` slot's cap before, and `FE` it**
(`P` closed along `AlikeA ∧ FE`, `Null` included). -/
theorem CapInv.feA {s s' : S} (h : CapInv st P OS s)
    (hPa : ∀ {d c : capability.Cap}, (AlikeA d c ∨ d = .Null) → FE d c → P c → P d)
    (hc : ∀ y ∈ OS, ∃ y0 ∈ OS, (AlikeA (capA st s' y) (capA st s y0) ∨ capA st s' y = .Null) ∧
      FE (capA st s' y) (capA st s y0)) : CapInv st P OS s' := by
  intro y hy
  obtain ⟨y0, hy0, ea, e⟩ := hc y hy
  exact hPa ea e (h y0 hy0)

/-- **`CapInv` along a cap map whose every cap is `FE` an `OS` slot's cap before** (`P` closed along `FE`). -/
theorem CapInv.fe {s s' : S} (h : CapInv st P OS s) (hPf : ∀ {d c : capability.Cap}, FE d c → P c → P d)
    (hc : ∀ y ∈ OS, ∃ y0 ∈ OS, FE (capA st s' y) (capA st s y0)) : CapInv st P OS s' := by
  intro y hy
  obtain ⟨y0, hy0, e⟩ := hc y hy
  exact hPf e (h y0 hy0)

/-- (gen 102) **`move_cap`** keeps `CapInv` for `P` closed along `AlikeA ∧ FE` (the source emptied, the destination
`AlikeA ∧ FE` the source). -/
theorem cdt.move_cap.ciA (hO : OSOK T Ω Sg OS)
    (hPa : ∀ {d c : capability.Cap}, (AlikeA d c ∨ d = .Null) → FE d c → P c → P d) :
    MvStep st OS (CapInv st P OS) := by
  intro a nc x y hma hq hx hy hxy hyc hw _ hal hf _
  obtain ⟨pp, nn⟩ := hma.lnk hO hx
  refine WP.spec_mono (cdt.move_cap.lrF hO (LR.self a) hx hy hxy hyc hw pp nn) ?_
  rintro s' ⟨-, -, ed, es, ek⟩
  refine hq.feA hPa fun z hz => ?_
  by_cases a1 : z = y
  · exact ⟨x, hx, by rw [a1, ed]; exact ⟨Or.inl hal, hf⟩⟩
  · by_cases a2 : z = x
    · exact ⟨x, hx, by rw [a2, es]; exact ⟨Or.inr rfl, FE.null _⟩⟩
    · exact ⟨z, hz, by rw [ek z hz a2 a1]; exact ⟨Or.inl (AlikeA.refl _), FE.refl _⟩⟩

/-- (gen 102) **`insert_with_cap`** keeps `CapInv` for `P` closed along `AlikeA ∧ FE` (the new cap `AlikeA ∧ FE` the
source, the source kept or made full). -/
theorem cdt.insert_with_cap.ciA (hO : OSOK T Ω Sg OS)
    (hPa : ∀ {d c : capability.Cap}, (AlikeA d c ∨ d = .Null) → FE d c → P c → P d) :
    InsStep st OS (CapInv st P OS) := by
  intro a nc sc x y hma hq hx hy hxy hyc hsc hsc0 hw _ hal _ _ hf _
  obtain ⟨-, nn⟩ := hma.lnk hO hx
  refine WP.spec_mono (spec_andA (cdt.insert_with_cap.lrF hO (LR.self a) hx hy hxy hyc hsc hsc0 hw nn)
    (cdt.insert_with_cap.srcU hO hx hy hxy hsc hw nn)) ?_
  rintro s' ⟨⟨-, -, ed, -, -, ek, -⟩, hU⟩
  refine hq.feA hPa fun z hz => ?_
  by_cases a1 : z = y
  · exact ⟨x, hx, by rw [a1, ed, hsc]; exact ⟨Or.inl hal, hf⟩⟩
  · by_cases a2 : z = x
    · refine ⟨x, hx, ?_⟩
      rw [a2]
      rcases hU.1 with e | ⟨p, b, i, e0, i1, es, e1, -⟩
      · rw [e, hsc]; exact ⟨Or.inl (AlikeA.refl _), FE.refl _⟩
      · rw [e1, hsc, es]; exact ⟨Or.inl (AlikeA.ut p b i1 e0 p b i e0), FE.utI p b i1 i e0⟩
    · exact ⟨z, hz, by rw [ek z hz a2 a1]; exact ⟨Or.inl (AlikeA.refl _), FE.refl _⟩⟩

/-- (gen 102) **`swap`** keeps `CapInv` for `P` closed along `AlikeA ∧ FE` (the caps exchanged, each `AlikeA ∧ FE` the
replaced one). -/
theorem cdt.swap.ciA (hO : OSOK T Ω Sg OS)
    (hPa : ∀ {d c : capability.Cap}, (AlikeA d c ∨ d = .Null) → FE d c → P c → P d) :
    SwStep st OS (CapInv st P OS) := by
  intro a c1 c2 x1 x2 hma hq hx1 hx2 hne hs1 hs2 hw1 hw2 _ _ ha1 ha2 hf1 hf2
  obtain ⟨p1, n1⟩ := hma.lnk hO hx1
  obtain ⟨p2, n2⟩ := hma.lnk hO hx2
  refine WP.spec_mono (cdt.swap.lrWF hO (LR.self a) hx1 hx2 hne hs1 hs2 hw1 hw2 p1 n1 p2 n2) ?_
  rintro s' ⟨-, -, e1, e2, ek⟩
  refine hq.feA hPa fun y hy => ?_
  by_cases a1 : y = x1
  · exact ⟨x2, hx2, by rw [a1, e1]; exact ⟨Or.inl ha2, hf2⟩⟩
  · by_cases a2 : y = x2
    · exact ⟨x1, hx1, by rw [a2, e2]; exact ⟨Or.inl ha1, hf1⟩⟩
    · exact ⟨y, hy, by rw [ek y hy a1 a2]; exact ⟨Or.inl (AlikeA.refl _), FE.refl _⟩⟩

/-- **`move_cap`** keeps `CapInv` (the source emptied, the destination `FE` the source; (gen 102) `ciA`). -/
theorem cdt.move_cap.ciS (hO : OSOK T Ω Sg OS) (hPf : ∀ {d c : capability.Cap}, FE d c → P c → P d) :
    MvStep st OS (CapInv st P OS) :=
  cdt.move_cap.ciA hO fun _ f h => hPf f h

/-- **`insert_with_cap`** keeps `CapInv` (the new cap `FE` the source, the source kept or made full; (gen 102)
`ciA`). -/
theorem cdt.insert_with_cap.ciS (hO : OSOK T Ω Sg OS) (hPf : ∀ {d c : capability.Cap}, FE d c → P c → P d) :
    InsStep st OS (CapInv st P OS) :=
  cdt.insert_with_cap.ciA hO fun _ f h => hPf f h

/-- **`swap`** keeps `CapInv` (the caps exchanged, each `FE` the replaced one; (gen 102) `ciA`). -/
theorem cdt.swap.ciS (hO : OSOK T Ω Sg OS) (hPf : ∀ {d c : capability.Cap}, FE d c → P c → P d) :
    SwStep st OS (CapInv st P OS) :=
  cdt.swap.ciA hO fun _ f h => hPf f h

/-- (gen 102) **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate keeps `CapInv`** for `P` closed along
`AlikeA ∧ FE` (MdbUZS's one traversal `cnode.decode.cnodeQ` with the `ciA` steps). -/
theorem cnode.decode.cnode_ciA {A : Type _} {ar : machine.Arch A}
    (hPa : ∀ {d c : capability.Cap}, (AlikeA d c ∨ d = .Null) → FE d c → P c → P d)
    (hO : OSOK H.tcbs H.omega Sg OS) (hW : WinOK H.tcbs H.omega)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hT : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s)
    (hm : MdbST st OS s) (hI : CapInv st P OS s)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ => CapInv st P OS s' ⦄ :=
  cnode.decode.cnodeQ hO hW q hT hm hI (fun _ k _ => hI.keepO k) (cdt.move_cap.ciA hO hPa)
    (cdt.insert_with_cap.ciA hO hPa) (cdt.swap.ciA hO hPa) a hl c hc hx

/-- **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate keeps `CapInv`** for `P` closed along `FE`
(module docstring). -/
theorem cnode.decode.cnode_ci {A : Type _} {ar : machine.Arch A} (hPf : ∀ {d c : capability.Cap}, FE d c → P c → P d)
    (hO : OSOK H.tcbs H.omega Sg OS) (hW : WinOK H.tcbs H.omega)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hT : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s)
    (hm : MdbST st OS s) (hI : CapInv st P OS s)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ => CapInv st P OS s' ⦄ :=
  cnode.decode.cnode_ciA (fun _ f h => hPf f h) hO hW q hT hm hI a hl c hc hx

/-! ## `FrameOK` as a cap-local invariant -/

/-- The cap-local form of MdbNHO's `FrameOK`: a non-device frame cap names a heap object of its size. -/
def FrP (H : Heap) (c : capability.Cap) : Prop :=
  ∀ ptr size rights x1 x2 x3 x4, c = .Frame ptr size rights false x1 x2 x3 x4 → FrObj H ptr size

theorem FrP.null (H : Heap) : FrP H .Null := fun _ _ _ _ _ _ _ h => by cases h

theorem FrP.zombie (H : Heap) (p t n : U64) : FrP H (.Zombie p t n) := fun _ _ _ _ _ _ _ h => by cases h

theorem FrP.fe {H : Heap} {d c : capability.Cap} (e : FE d c) (h : FrP H c) : FrP H d := by
  intro ptr size rights x1 x2 x3 x4 hc'
  obtain ⟨r, y1, y2, y3, y4, e0⟩ := e.1 ptr size rights false x1 x2 x3 x4 hc'
  exact h ptr size r y1 y2 y3 y4 e0

end ST
end R
end W7

end

end Fl4ProofsA64.P1
