/-
P4 (DESIGN.md §9), confidentiality **C4 witness W2 at `DetExt`, the outcome** (`capDeleteOne` runs on the embedded `uS` pair).

`ConfWitDelete` shows every premise of `capDeleteOne_rr` on a different `PasRefined` pair; here each run has an **outcome** (the final `fastFinalise` is the identity whether the cap is final or not, so the explicit
value of `isFinalCap'` is not needed), the outcomes are `PasRefined` (`emptySlot_fin`), keep the hidden notification `0` (so they differ), and are `ReadsEquiv` / `AffectsEquiv` (`capDeleteOne_rr`).
No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitDelete
import Fl4ProofsA64.P4.ConfWitCNodeD
import Fl4ProofsA64.P4.AcFinEmpty

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

theorem NEat.doExt_bind_at {eop : NonDet DetState Unit} {g : Unit → NonDet (State DetExt) Unit} {s : State DetExt} (hne : NEat eop s)
    (hg : ∀ e, NEat (g ()) { s with exst := e }) : NEat (doExtendedOp eop >>= g) s := by
  obtain ⟨⟨u, σ''⟩, h⟩ := hne
  exact NEat.bind_of () _ (doExtendedOp_memD h) (hg _)

theorem getCap_cnode_memD {σ : State DetExt} {p : ObjRef} {r : Nat} {cs : CnodeContents} {idx : List Bool} {c : Cap}
    (hk : σ.kheap p = some (.cnode r cs)) (hwf : wellFormedCnodeN r cs) (hc : cs idx = some c) :
    (c, σ) ∈ ((getCap (p, idx) : SMonad DetExt Cap) σ).1 := by
  unfold getCap
  refine ⟨(.cnode r cs, σ), assertOpt_some_memD hk σ, ?_⟩
  try dsimp only
  first
    | exact ⟨((), σ), ⟨hwf, rfl⟩, ⟨(cs, σ), rfl, assertOpt_some_memD hc σ⟩⟩
    | exact ⟨(cs, σ), ⟨((), σ), ⟨hwf, rfl⟩, rfl⟩, assertOpt_some_memD hc σ⟩

theorem uSD_k4 (o : Notification) : (emb (uS o)).kheap 4 = some (.cnode 1 csF) := by
  change (uS o).kheap 4 = _
  rw [uS_kheap]; simp [uK]

theorem uSD_getCap (o : Notification) : (capU, emb (uS o)) ∈ ((getCap slotU : SMonad DetExt Cap) (emb (uS o))).1 :=
  getCap_cnode_memD (idx := [false]) (uSD_k4 o) csF_wf (by simp [csF, capU])

/-- `emptySlot` of the endpoint cap's slot has an outcome. -/
theorem emptySlot_neD (o : Notification) : NEat (emptySlot slotU .nullCap : SMonad DetExt Unit) (emb (uS o)) := by
  unfold emptySlot
  refine NEat.bind_of capU _ (uSD_getCap o) ?_
  have hne : capU ≠ .nullCap := by simp [capU]
  rw [if_neg hne]
  refine NEat.bind_of _ _ (Set.mem_singleton _) (NEat.bind_of _ _ (Set.mem_singleton _) (NEat.bind_of _ _ (Set.mem_singleton _) ?_))
  refine NEat.bind_of () _ ⟨(_, _), Set.mem_singleton _, Set.mem_singleton _⟩ ?_
  refine NEat.doExt_bind_at ⟨_, updateCdtList_memD _ _⟩ fun e => ?_
  refine NEat.bind_of () _ ⟨(_, _), Set.mem_singleton _, Set.mem_singleton _⟩ ?_
  refine NEat.bind_of () _ (setCap_cnode_memD (idx := [false]) .nullCap (σ := _) (p := 4) (r := 1) (cs := csF) (uSD_k4 o) csF_wf rfl) ?_
  exact ⟨_, Set.mem_singleton _⟩

theorem uSD_fastFinalise_ne (o : Notification) (fin : Bool) :
    ((), emb (uS o)) ∈ ((fastFinalise capU fin : SMonad DetExt Unit) (emb (uS o))).1 := by
  unfold capU fastFinalise
  cases fin
  · exact Set.mem_singleton _
  · simp only [NonDet.when, if_true]
    unfold cancelAllIpc
    have hk : (emb (uS o)).kheap 2 = some (.endpoint .idleEP) := by
      change (uS o).kheap 2 = _
      rw [uS_kheap]; simp [uK]
    exact ⟨(Endpoint.idleEP, emb (uS o)), by rw [getEndpoint_eq hk]; exact Set.mem_singleton _, Set.mem_singleton _⟩

/-- **The outcome of `capDeleteOne`** on the embedded witness state: it exists, is `PasRefined`, and keeps the hidden notification. -/
theorem delete_outcome (o : Notification) (ho : o.ntfnSc = none) :
    ∃ x, x ∈ ((capDeleteOne slotU : SMonad DetExt Unit) (emb (uS o))).1 ∧ PasRefined (wAag gF ExL.lo) x.2 ∧
      x.2.kheap 0 = some (.notification o) := by
  obtain ⟨y, hy⟩ := emptySlot_neD o
  have hp : PasRefined (wAag gF ExL.lo) (emb (uS o)) := pasRefined_emb.2 (wit_refined (uS_witSt ho))
  refine ⟨y, ?_, (emptySlot_fin hp (lo_owned (by decide)) CleanupOk.null hy).2, ?_⟩
  · unfold capDeleteOne
    refine ⟨(capU, emb (uS o)), uSD_getCap o, ?_⟩
    have hne : capU ≠ .nullCap := by simp [capU]
    unfold NonDet.unless
    dsimp only
    rw [if_neg hne]
    exact ⟨(decide (isFinalCap' capU (emb (uS o))), emb (uS o)), Set.mem_singleton _,
      ⟨((), emb (uS o)), uSD_fastFinalise_ne o _, hy⟩⟩
  · obtain ⟨cap, hc, h'⟩ := emptySlot_decomp hy
    rcases h' with ⟨-, rfl⟩ | ⟨-, s2, h2, h3⟩
    · rfl
    · have e3 : y = ((), s2) := by
        unfold postCapDeletion at h3
        exact pure_mem h3
      obtain ⟨ko, ko', hk', hup, e2⟩ := setCap_mem (p := 4) (cref := [false]) (c := .nullCap) h2
      have e4 : s2 = updHeap (emS (emb (uS o)) (4, [false])) 4 ko' := (Prod.mk.inj e2).2
      rw [e3]
      show s2.kheap 0 = _
      rw [e4]
      show (Function.update (emS (emb (uS o)) (4, [false])).kheap 4 (some ko')) 0 = _
      rw [Function.update_of_ne (by decide)]
      change (uS o).kheap 0 = _
      rw [uS_kheap]; simp [uK]

/-- **W2 at `DetExt`, full outcome**: in two runs that differ in the hidden notification `0`, `capDeleteOne` of the endpoint cap's slot has an outcome in each, both `PasRefined`,
`ReadsEquiv` / `AffectsEquiv`, and different. -/
theorem delete_fullOutcome (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PasRefined (wAag gF ExL.lo) (emb (uS o)) ∧ PasRefined (wAag gF ExL.lo) (emb (uS o')) ∧
    ReadsEquiv (wAag gF ExL.lo) (emb (uS o)) (emb (uS o')) ∧ emb (uS o) ≠ emb (uS o') ∧
    ∃ x y, x ∈ ((capDeleteOne slotU : SMonad DetExt Unit) (emb (uS o))).1 ∧ y ∈ ((capDeleteOne slotU : SMonad DetExt Unit) (emb (uS o'))).1 ∧
      PasRefined (wAag gF ExL.lo) x.2 ∧ PasRefined (wAag gF ExL.lo) y.2 ∧
      ReadsEquiv (wAag gF ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨hp, hp', hd, hall⟩ := delete_witness o o' ho ho' hne
  obtain ⟨hI, -, -⟩ := uS_pair o o' hne
  obtain ⟨x, hx, hpx, hk0⟩ := delete_outcome o ho
  obtain ⟨y, hy, hpy, hk0'⟩ := delete_outcome o' ho'
  refine ⟨hp, hp', ReadsEquiv.emb hI, hd, x, y, hx, hy, hpx, hpy, (hall x hx y hy).1, (hall x hx y hy).2, ?_⟩
  intro h
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  simp only [hk0, hk0'] at this
  exact hne (by simpa using this)

end

end Fl4ProofsA64.P4
