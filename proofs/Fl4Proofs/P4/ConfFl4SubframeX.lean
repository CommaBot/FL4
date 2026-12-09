/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, `X86PageDeriveSubframe`** (FL4 / l4h): the decoder gives the same result in two related
states, and the perform (a `capInsert` per destination slot) respects the equivalence.
Premises: **[S]** the extra caps are held by the subject (`hex`), and for the perform the source and destination slots are readable and
share a label, with `CdtLab` of both states (kept by each insertion). No [J]/[P]/[W].
-/
import Fl4Spec.Ext.Invocation
import Fl4Proofs.P4.ConfDecodeCnUtX
import Fl4Proofs.P4.ConfCsInsX
import Fl4Proofs.P4.ConfCancelAllX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- **`decodeDeriveSubframe`** with subject-held extra caps. -/
theorem decodeDeriveSubframe_sim (aag : PASX L) (l : L) {s s' : State DetExt} (hp : PasRefined aag s) (hI : ReadsEquivX aag s s')
    (hA : AffectsEquivX aag l s s') (args : List Data) (cte : CslotPtr) (cap : ArchCap) {excaps : List (Cap × CslotPtr)}
    (hex : ∀ c ∈ excaps, ∃ ptr, aag.objAbs ptr.1 = aag.subject ∧ capsOfState s ptr = some c.1) :
    NdSimE (decodeDeriveSubframe args cte cap excaps : SEMonad DetExt Fl4SubframeInvocation) s s' := by
  unfold decodeDeriveSubframe
  refine NdSimE.ite (fun _ => NdSimE.throwError _ s s') (fun hlen => ?_)
  have hl : 0 < excaps.length := by
    rcases Nat.eq_zero_or_pos excaps.length with h | h
    · exact absurd (Or.inl h) hlen
    · exact h
  have hroot : ∀ o r g, (the excaps[0]?).1 = .cnodeCap o r g → aag.objAbs o = aag.subject := by
    intro o r g h
    obtain ⟨ptr, hown, hcs⟩ := hex _ (the_getElem_mem excaps 0 hl)
    rw [h] at hcs
    exact hp.cnodeCap_owned hown hcs
  split
  swap
  · exact NdSimE.throwError _ s s'
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind ?_ (fun nc hnc => ?_)
  · unfold subframeNode
    refine NdSimE.ite (fun _ => NdSimE.returnOk _ s s') (fun _ => ?_)
    refine NdSimE.bind (lookupSlotForCnodeOp_sim aag l hp hI hA false hroot _ _) (fun ns hns => ?_)
    exact NdSimE.liftE (xdb_getCap aag l hI hA (lookupSlotForCnodeOp_owned' hp hroot hns).2)
  have hco : ∀ o r g, nc = .cnodeCap o r g → aag.objAbs o = aag.subject := by
    intro o r g hn
    change (Except.ok nc, s) ∈ ((subframeNode (the excaps[0]?).1 (the args[0]?) (the args[1]?) : SEMonad DetExt Cap) s).1 at hnc
    unfold subframeNode at hnc
    split_ifs at hnc
    · have e := Except.ok.inj (Prod.mk.inj (returnOkE_mem hnc)).1
      exact hroot o r g (e ▸ hn)
    · rcases bindE_mem hnc with ⟨slot, s1, h1, h2⟩ | ⟨e, s1, -, h2⟩
      · obtain ⟨hs1, hown⟩ := lookupSlotForCnodeOp_owned' hp hroot h1
        rw [hs1] at h2
        obtain ⟨c, s2, h3, e3⟩ := liftE_mem h2
        obtain ⟨hcs, -⟩ := getCap_memC h3
        have e4 : nc = c := Except.ok.inj (Prod.mk.inj e3).1
        rw [← e4, hn] at hcs
        exact hp.cnodeCap_owned hown hcs
      · cases (Prod.mk.inj h2).1
  split
  swap
  · exact NdSimE.throwError _ s s'
  rename_i ptr bits g
  have own := hco ptr bits g rfl
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (xdc_mapMEx _ (fun sl hsl => ?_)) (fun _ _ => NdSimE.returnOk _ s s')
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hsl
  exact ensureEmpty_sim aag l hI hA own

/-- `capInsert` between slots of one label keeps `CdtLab`. -/
theorem xflx_insert_lab {aag : PASX L} {σ : State DetExt} {c : Cap} {src dest : CslotPtr} (hL : CdtLab aag σ)
    (hlab : aag.objAbs src.1 = aag.objAbs dest.1) {x : Unit × State DetExt}
    (h : x ∈ ((capInsert c src dest : SMonad DetExt Unit) σ).1) : CdtLab aag x.2 := by
  obtain ⟨oc, s5, s6, -, h5, h6, ex⟩ := capInsert_run h
  have e6 : s6.cdt = σ.cdt := (setCap_cdt' h6).trans (setUC_cdt h5)
  rw [ex]
  intro q p hq
  change Function.update s6.cdt dest (if ciSp oc c (s6.isOriginalCap src) = true then some src else s6.cdt src) q = some p at hq
  rw [e6] at hq
  by_cases e : q = dest
  · rw [e, Function.update_self] at hq
    rw [e]
    split_ifs at hq
    · rw [← Option.some.inj hq]; exact hlab
    · exact (hL src p hq).trans hlab
  · rw [Function.update_of_ne e] at hq
    exact hL q p hq

/-- **`performDeriveSubframe`** into readable slots of the source's label. -/
theorem performDeriveSubframe_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hs : CdtLab aag s) (ht : CdtLab aag t) (iv : Fl4SubframeInvocation)
    (hsrc : aag.canRead iv.src.1) (hd : ∀ d ∈ iv.dests, aag.canRead d.1 ∧ aag.objAbs iv.src.1 = aag.objAbs d.1) :
    ERun aag l (performDeriveSubframe iv : SMonad DetExt Unit) s t := by
  intro x hx y hy
  refine ⟨Subsingleton.elim _ _, ?_⟩
  unfold performDeriveSubframe at hx hy
  let Inv : State DetExt → List (Nat × CslotPtr) → Prop := fun σ us =>
    CdtLab aag σ ∧ ∀ u ∈ us, aag.canRead u.2.1 ∧ aag.objAbs iv.src.1 = aag.objAbs u.2.1
  have start : ∀ σ : State DetExt, CdtLab aag σ → Inv σ ((List.range iv.dests.length).zip iv.dests) :=
    fun σ h => ⟨h, fun u hu => hd u.2 (List.of_mem_zip hu).2⟩
  have r := xcn_loop (aag := aag) (l := l) Inv (f := fun d : Nat × CslotPtr =>
      capInsert (.archObjectCap (.pageCap false (iv.base + BitVec.ofNat 64 (d.1 * 4096)) iv.rights .vmNoMap
        .x64SmallPage none)) iv.src d.2)
    (fun u rest a b I A ia ib x hx y hy => by
      obtain ⟨hr, hlab⟩ := ia.2 u (List.mem_cons_self ..)
      obtain ⟨-, I', A'⟩ := capInsert_rr I A _ hsrc hr hlab (ia.1.parent _) (ia.1.parent _) (ib.1.parent _) (ib.1.parent _) hx hy
      exact ⟨I', A', ⟨xflx_insert_lab ia.1 hlab hx, fun v hv => ia.2 v (List.mem_cons_of_mem _ hv)⟩,
        ⟨xflx_insert_lab ib.1 hlab hy, fun v hv => ib.2 v (List.mem_cons_of_mem _ hv)⟩⟩)
    _ s t hI hA (start s hs) (start t ht) x hx y hy
  exact ⟨r.1, r.2.1⟩

end

end Fl4Proofs.P4
