/-
P4 (DESIGN.md §9), confidentiality **W1 at `DetExt`**: the outcome of `capMove` exists (forward run) on the `emb`-embedded witness states.

E2's `capMove_decomp` / `capMoveExt_mem` characterise every outcome of `capMove` at `DetExt`; the witness needs the converse: an outcome exists. `NEat m s` ("`m` has an outcome from `s`") with `bind_of` (give the
intermediate outcome) is enough for the deterministic tail of `capMove`; `setCap` of a CNode slot has its outcome (`setCap_cnode_memD`, the `Z = DetExt` copy of `EmptyA.setCap_cnode_memA`), and `capMoveExt` is
three `updateCdtList`s. No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitCNode
import Fl4ProofsA64.P4.ConfWitEmb
import Fl4ProofsA64.P4.ConfInvCNodeMove
import Fl4ProofsA64.P4.ConfInvExtCdt

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

/-- `m` has an outcome from `s`. -/
def NEat {α : Type} (m : NonDet (State DetExt) α) (s : State DetExt) : Prop := ∃ y, y ∈ (m s).1

theorem NEat.bind_of {α β : Type} {m : NonDet (State DetExt) α} {f : α → NonDet (State DetExt) β} {s : State DetExt} (a : α) (s1 : State DetExt)
    (h : (a, s1) ∈ (m s).1) (hf : NEat (f a) s1) : NEat (m >>= f) s := by
  obtain ⟨y, hy⟩ := hf
  exact ⟨y, ⟨(a, s1), h, hy⟩⟩

theorem NEat.pure {α : Type} (a : α) (s : State DetExt) : NEat (NonDet.pure a) s := ⟨(a, s), Set.mem_singleton _⟩

theorem updateCdtList_memD (σ : State DetExt) (f : CdtList → CdtList) :
    ((), cdtListUpdate (fun _ => f (cdtList σ)) σ) ∈ ((updateCdtList f : NonDet DetState Unit) σ).1 := by
  unfold updateCdtList setCdtList
  exact ⟨(cdtList σ, σ), Set.mem_singleton _, ⟨(σ, σ), Set.mem_singleton _, Set.mem_singleton _⟩⟩

theorem capMoveExt_ne (σ : State DetExt) (src dest : CslotPtr) (srcP destP : Option CslotPtr) :
    NEat (capMoveExt src dest srcP destP : NonDet DetState Unit) σ := by
  unfold capMoveExt
  refine NEat.bind_of () _ (updateCdtList_memD σ _) ?_
  split
  · exact NEat.pure _ _
  · refine NEat.bind_of () _ (updateCdtList_memD _ _) ?_
    exact ⟨_, updateCdtList_memD _ _⟩

theorem doExtendedOp_memD {σ σ'' : State DetExt} {eop : NonDet DetState Unit} (h : ((), σ'') ∈ (eop σ).1) :
    ((), { σ with exst := σ''.exst }) ∈ ((doExtendedOp eop : SMonad DetExt Unit) σ).1 :=
  ⟨(σ, σ), Set.mem_singleton _, ⟨(((), σ''), σ), ⟨h, rfl⟩, rfl⟩⟩

theorem NEat.doExt_bind {eop : NonDet DetState Unit} {g : Unit → NonDet (State DetExt) Unit} {s : State DetExt} (hne : NEat eop s)
    (hg : ∀ s', NEat (g ()) s') : NEat (doExtendedOp eop >>= g) s := by
  obtain ⟨⟨u, σ''⟩, h⟩ := hne
  exact NEat.bind_of () _ (doExtendedOp_memD h) (hg _)

theorem assertOpt_some_memD {α : Type} {o : Option α} {a : α} (h : o = some a) (σ : State DetExt) :
    (a, σ) ∈ ((NonDet.assertOpt o : NonDet (State DetExt) α) σ).1 := by
  rw [h]; rfl

theorem setCap_cnode_memD {σ : State DetExt} {p : ObjRef} {r : Nat} {cs : CnodeContents} {idx : List Bool} (a : Cap)
    (hk : σ.kheap p = some (.cnode r cs)) (hwf : wellFormedCnodeN r cs) (hl : idx.length = r) :
    ((), { σ with kheap := Function.update σ.kheap p (some (.cnode r (Function.update cs idx (some a)))) }) ∈
      ((setCap a (p, idx) : SMonad DetExt Unit) σ).1 := by
  have hd : idx ∈ dom cs := by rw [hwf]; exact hl
  have hty : aType (.cnode r cs) = aType (.cnode r (Function.update cs idx (some a))) := by
    simp only [aType, hwf, wf_updA a hwf hl, ↓reduceIte]
  unfold setCap
  refine ⟨(.cnode r cs, σ), assertOpt_some_memD hk σ, ?_⟩
  simp only [hd, hwf, and_self, ↓reduceIte]
  refine ⟨(_, σ), rfl, ?_⟩
  unfold setObject
  refine ⟨(.cnode r cs, σ), assertOpt_some_memD hk σ, ?_⟩
  exact ⟨((), σ), ⟨hty, rfl⟩, ⟨(σ, σ), rfl, rfl⟩⟩

/-- `capMove` has an outcome after its two `setCap`s. -/
theorem capMove_ne {σ s1 s2 : State DetExt} {newCap : Cap} {src dest : CslotPtr}
    (h1 : ((), s1) ∈ ((setCap newCap dest : SMonad DetExt Unit) σ).1) (h2 : ((), s2) ∈ ((setCap .nullCap src : SMonad DetExt Unit) s1).1) :
    NEat (capMove newCap src dest : SMonad DetExt Unit) σ := by
  unfold capMove
  refine NEat.bind_of () s1 h1 (NEat.bind_of () s2 h2 ?_)
  refine NEat.bind_of (s2.cdt src) s2 (Set.mem_singleton _) (NEat.bind_of (s2.cdt dest) s2 (Set.mem_singleton _)
    (NEat.bind_of s2.cdt s2 (Set.mem_singleton _) (NEat.bind_of (s2.cdt src) s2 (Set.mem_singleton _) (NEat.bind_of _ s2 (Set.mem_singleton _) ?_))))
  refine NEat.bind_of () _ ⟨(s2, s2), Set.mem_singleton _, Set.mem_singleton _⟩ ?_
  refine NEat.doExt_bind (capMoveExt_ne _ _ _ _ _) fun s' => ?_
  refine NEat.bind_of s'.isOriginalCap s' (Set.mem_singleton _) ?_
  refine NEat.bind_of () _ ⟨(s'.isOriginalCap, s'), Set.mem_singleton _, Set.mem_singleton _⟩ ?_
  exact ⟨_, ⟨(_, _), Set.mem_singleton _, Set.mem_singleton _⟩⟩

/-! ### The states and the outcome -/

theorem setCap_cnode_outD {σ : State DetExt} {p : ObjRef} {r : Nat} {cs : CnodeContents} {idx : List Bool} {a : Cap}
    (hk : σ.kheap p = some (.cnode r cs)) {x : Unit × State DetExt} (h : x ∈ ((setCap a (p, idx) : SMonad DetExt Unit) σ).1) :
    x = ((), { σ with kheap := Function.update σ.kheap p (some (.cnode r (Function.update cs idx (some a)))) }) := by
  obtain ⟨ko, ko', hk', hup, rfl⟩ := setCap_mem h
  rw [hk] at hk'
  obtain rfl := Option.some.inj hk'
  cases ko' <;> simp only [CapSlotUpd] at hup
  case cnode sz' cn' =>
    obtain ⟨rfl, rfl, -⟩ := hup
    rfl

def mvPostD (o : Notification) : State DetExt := mvSD (emb (mvS2 o)) srcM destM

theorem trunc_mvPostD (o : Notification) : trunc (mvPostD o) = mvPost o := rfl

/-- **The outcome of `capMove` at `DetExt`** on the embedded witness state. -/
theorem mv_memD (o : Notification) :
    ((), mvPostD o) ∈ ((capMove capU srcM destM : SMonad DetExt Unit) (emb (jS (fMv o)))).1 := by
  have k4 : (emb (jS (fMv o))).kheap 4 = some (.cnode 1 csF) := by simp [emb, jS_kheap, jK]
  have h1 := setCap_cnode_memD (σ := emb (jS (fMv o))) (p := 4) (idx := [true]) capU k4 csF_wf rfl
  have k4' : (emb (mvS1 o)).kheap 4 = some (.cnode 1 cs1) := by simp [emb, mvS1]
  have h2 := setCap_cnode_memD (σ := emb (mvS1 o)) (p := 4) (idx := [false]) .nullCap k4' cs1_wf rfl
  obtain ⟨y, hy⟩ := capMove_ne (newCap := capU) (src := srcM) (dest := destM) h1 h2
  obtain ⟨s1, s2, hs1, hs2, hy2⟩ := capMove_decomp hy
  have e1 := setCap_cnode_outD k4 hs1
  have e2 := setCap_cnode_outD (σ := s1) (by rw [(Prod.mk.inj e1).2]; exact k4') hs2
  have := (Prod.mk.inj e1).2
  subst this
  have := (Prod.mk.inj e2).2
  subst this
  have hyy : y = ((), mvPostD o) := by
    obtain ⟨u, y2⟩ := y
    cases u
    have : y2 = mvSD _ srcM destM := hy2
    rw [this]
    rfl
  rw [← hyy]; exact hy

theorem cdtParentSame_emb {L : Type} (aag : PASA L) (f : WFam) (slot : CslotPtr) : CdtParentSame aag (emb (jS f)) slot := fun p h => by
  simp [emb, jS] at h

/-- **W1 at `DetExt`** (one-label policy): the move of the endpoint cap from `[false]` to `[true]` of the subject's CNode, in two runs that differ in the hidden notification `0`
(E2's `capMove_rr`). -/
theorem move_witnessD :
    PasRefined (wAag gF ExL.lo) (emb (jS (fMv nIdle))) ∧ PasRefined (wAag gF ExL.lo) (emb (jS (fMv nAct))) ∧
    ReadsEquiv (wAag gF ExL.lo) (emb (jS (fMv nIdle))) (emb (jS (fMv nAct))) ∧
    AffectsEquiv (wAag gF ExL.lo) ExL.lo (emb (jS (fMv nIdle))) (emb (jS (fMv nAct))) ∧
    emb (jS (fMv nIdle)) ≠ emb (jS (fMv nAct)) ∧
    ((), mvPostD nIdle) ∈ ((capMove capU srcM destM : SMonad DetExt Unit) (emb (jS (fMv nIdle)))).1 ∧
    ((), mvPostD nAct) ∈ ((capMove capU srcM destM : SMonad DetExt Unit) (emb (jS (fMv nAct)))).1 ∧
    PasRefined (wAag gF ExL.lo) (mvPostD nIdle) ∧ PasRefined (wAag gF ExL.lo) (mvPostD nAct) ∧
    ReadsEquiv (wAag gF ExL.lo) (mvPostD nIdle) (mvPostD nAct) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (mvPostD nIdle) (mvPostD nAct) ∧
    mvPostD nIdle ≠ mvPostD nAct := by
  obtain ⟨hR, hA, hne⟩ := jS_pair (fMv nIdle) (o := nIdle) (o' := nAct) pair_ne
  have hRe := ReadsEquiv.emb hR
  have hAe := AffectsEquiv.emb hA
  have rr := capMove_rr (wAag gF ExL.lo) ExL.lo hRe hAe (newCap := capU) (src := srcM) (dest := destM)
    (lo_owned (by decide) |> canRead_of_owned) (lo_owned (by decide) |> canRead_of_owned) rfl
    (cdtParentSame_emb _ _ _) (cdtParentSame_emb _ _ _) (cdtParentSame_emb _ _ _) (cdtParentSame_emb _ _ _) (mv_memD nIdle) (mv_memD nAct)
  refine ⟨pasRefined_emb.2 (wit_refined (jS_witSt (fMv_ok nIdle (ntfn_ok (Or.inl rfl))))),
    pasRefined_emb.2 (wit_refined (jS_witSt (fMv_ok nAct (ntfn_ok (Or.inr rfl))))), hRe, hAe, fun h => hne (emb_injective h),
    mv_memD nIdle, mv_memD nAct,
    pasRefined_trunc.1 (by rw [trunc_mvPostD]; exact wit_refined (mvPost_witSt nIdle (Or.inl rfl))),
    pasRefined_trunc.1 (by rw [trunc_mvPostD]; exact wit_refined (mvPost_witSt nAct (Or.inr rfl))), rr.1, rr.2, ?_⟩
  intro h
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  have h0 : ∀ o, (mvPostD o).kheap 0 = some (.notification o) := fun o => mvPost_k0 o
  simp only [h0] at this
  exact pair_ne (by simpa using this)

/-- **W1 at `DetExt`, cross-label**: the same move under the two-label policy `aag3` (the endpoint `2` the cap names has the label `mid`, the hidden notification `0` is `hi`). -/
theorem move_witness3D :
    PasRefined aag3 (emb (jS (fMv nIdle))) ∧ PasRefined aag3 (emb (jS (fMv nAct))) ∧
    ReadsEquiv aag3 (emb (jS (fMv nIdle))) (emb (jS (fMv nAct))) ∧ AffectsEquiv aag3 Lb3.lo (emb (jS (fMv nIdle))) (emb (jS (fMv nAct))) ∧
    emb (jS (fMv nIdle)) ≠ emb (jS (fMv nAct)) ∧
    ((), mvPostD nIdle) ∈ ((capMove capU srcM destM : SMonad DetExt Unit) (emb (jS (fMv nIdle)))).1 ∧
    ((), mvPostD nAct) ∈ ((capMove capU srcM destM : SMonad DetExt Unit) (emb (jS (fMv nAct)))).1 ∧
    PasRefined aag3 (mvPostD nIdle) ∧ PasRefined aag3 (mvPostD nAct) ∧
    ReadsEquiv aag3 (mvPostD nIdle) (mvPostD nAct) ∧ AffectsEquiv aag3 Lb3.lo (mvPostD nIdle) (mvPostD nAct) ∧
    mvPostD nIdle ≠ mvPostD nAct := by
  obtain ⟨hR, hA, hne⟩ := jS_pair_gen aag3 Lb3.lo rfl A3.hidden (fMv nIdle) (o := nIdle) (o' := nAct) pair_ne
  have hRe := ReadsEquiv.emb hR
  have hAe := AffectsEquiv.emb hA
  have h4 : aag3.canRead 4 := canRead_of_owned (by simp [aagB])
  have rr := capMove_rr aag3 Lb3.lo hRe hAe (newCap := capU) (src := srcM) (dest := destM) h4 h4 rfl
    (cdtParentSame_emb _ _ _) (cdtParentSame_emb _ _ _) (cdtParentSame_emb _ _ _) (cdtParentSame_emb _ _ _) (mv_memD nIdle) (mv_memD nAct)
  refine ⟨pasRefined_emb.2 (A3.refined _ (jS_witSt (fMv_ok nIdle (ntfn_ok (Or.inl rfl)))) (fMv_good nIdle)),
    pasRefined_emb.2 (A3.refined _ (jS_witSt (fMv_ok nAct (ntfn_ok (Or.inr rfl)))) (fMv_good nAct)), hRe, hAe, fun h => hne (emb_injective h),
    mv_memD nIdle, mv_memD nAct,
    pasRefined_trunc.1 (by rw [trunc_mvPostD]; exact A3.refined _ (mvPost_witSt nIdle (Or.inl rfl)) (mvPost_good nIdle)),
    pasRefined_trunc.1 (by rw [trunc_mvPostD]; exact A3.refined _ (mvPost_witSt nAct (Or.inr rfl)) (mvPost_good nAct)), rr.1, rr.2, ?_⟩
  intro h
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  have h0 : ∀ o, (mvPostD o).kheap 0 = some (.notification o) := fun o => mvPost_k0 o
  simp only [h0] at this
  exact pair_ne (by simpa using this)

end

end Fl4ProofsA64.P4
