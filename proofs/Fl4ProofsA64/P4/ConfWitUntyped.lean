/-
P4 (DESIGN.md §9), confidentiality **W3 at `DetExt`**: the retype body of `invoke_untyped` (`retypeBody`, no reset), in two runs that differ in the hidden notification `0`
(`retypeBody_rr`, policy `gD`). **Scope, stated honestly:** `reset = false`; the source slot is `(4,[false])`, which holds the base endpoint cap (`retypeBody` does not look at which cap
the source is; its `bitsOf` is then the opaque `undefined`); `newType = endpointObject` (non-arch, non-untyped); **no destination slots** (`slots = []`: one `retypeRegion` of zero objects, no
`createCap`); `base = retypeBase = 16`. The outcome rewrites the source slot to an untyped cap, so the post-state is *not* claimed `PasRefined` (that cap's size is opaque); the
claim is the pre-state refinement, `ReadsEquiv`/`AffectsEquiv` of the two outcomes, and that they differ (at the hidden notification `0`). No premises.
-/
import Fl4ProofsA64.P4.ConfWitIrqCtl
import Fl4ProofsA64.P4.ConfInvUntyped

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

abbrev rbS : SMonad DetExt Unit := retypeBody cS 16 16 .endpointObject 0 ([] : List CslotPtr) false

theorem rr0 (σ1 : State DetExt) :
    (([] : List ObjRef), σ1) ∈ ((retypeRegion 16 ([] : List CslotPtr).length 0 .endpointObject false : SMonad DetExt (List ObjRef)) σ1).1 := by
  unfold retypeRegion
  refine mem_bind_ndD (x := (_, σ1)) (Set.mem_singleton _) (mem_bind_ndD (x := (_, σ1)) (Set.mem_singleton _) ?_)
  refine mem_bind_ndD (x := ((), σ1)) ?_ (Set.mem_singleton _)
  unfold NonDet.when
  rw [if_pos (by decide)]
  exact mem_bind_ndD (x := (σ1.kheap, σ1)) (Set.mem_singleton _) (mem_bind_ndD (x := (σ1.curDomain, σ1)) (Set.mem_singleton _)
    (mem_bind_ndD (x := (_, σ1)) (Set.mem_singleton _) (Set.mem_singleton _)))

theorem ia0 (σ1 : State DetExt) (l : List ObjRef) :
    ((), σ1) ∈ ((initArchObjects .endpointObject false 16 0 0 l : SMonad DetExt Unit) σ1).1 := by
  unfold initArchObjects
  rw [if_neg (by simp), if_neg (by simp)]
  exact Set.mem_singleton _

theorem rb_mem {σ : State DetExt} (hk : σ.kheap 4 = some (.cnode 1 csF)) :
    ∃ c : Cap, ((), { σ with kheap := Function.update σ.kheap 4 (some (.cnode 1 (Function.update csF [false] (some c)))) }) ∈ (rbS σ).1 := by
  have g1 : (Cap.endpointCap 2 0 rwF, σ) ∈ ((getCap cS : SMonad DetExt Cap) σ).1 := getCap_cn_memD hk csF_wf (by simp [csF])
  refine ⟨.untypedCap false 16 (bitsOf (.endpointCap 2 0 rwF)) (unat ((16 : BitVec 64) + (BitVec.ofNat 64 ([] : List CslotPtr).length <<< objBitsApi .endpointObject 0) - 16)), ?_⟩
  unfold rbS retypeBody
  refine mem_bind_ndD (x := (Cap.endpointCap 2 0 rwF, σ)) g1 ?_
  refine mem_bind_ndD (x := (_, σ)) (Set.mem_singleton _) ?_
  refine mem_bind_ndD (x := (_, σ)) (Set.mem_singleton _) ?_
  refine mem_bind_ndD (x := ((), _)) (setCap_cnode_memD (σ := σ) (p := 4) (idx := [false]) _ hk csF_wf rfl) ?_
  refine mem_bind_ndD (x := (([] : List ObjRef), _)) (rr0 _) ?_
  refine mem_bind_ndD (x := ((), _)) (ia0 _ _) ?_
  exact Set.mem_singleton _

theorem rb_k0 (o : Notification) {c : Cap} :
    (({ emb (jS (fBase o)) with kheap := Function.update (emb (jS (fBase o))).kheap 4 (some (.cnode 1 (Function.update csF [false] (some c)))) }) : State DetExt).kheap 0 =
      some (.notification o) := by
  show Function.update (emb (jS (fBase o))).kheap 4 (some (.cnode 1 (Function.update csF [false] (some c)))) 0 = _
  rw [Function.update_of_ne (by decide)]
  simp [emb, jS_kheap, jK, fBase]

/-- **W3 at `DetExt`** (diagonal policy `gD`): the retype body (scope in the module docstring), in two runs that differ in the hidden notification `0` (`retypeBody_rr`). -/
theorem retype_witness :
    PasRefined (wAag gD ExL.lo) (emb (jS (fBase nIdle))) ∧ PasRefined (wAag gD ExL.lo) (emb (jS (fBase nAct))) ∧
    ReadsEquiv (wAag gD ExL.lo) (emb (jS (fBase nIdle))) (emb (jS (fBase nAct))) ∧
    AffectsEquiv (wAag gD ExL.lo) ExL.lo (emb (jS (fBase nIdle))) (emb (jS (fBase nAct))) ∧
    emb (jS (fBase nIdle)) ≠ emb (jS (fBase nAct)) ∧
    ∃ s' t' : State DetExt, ((), s') ∈ (rbS (emb (jS (fBase nIdle)))).1 ∧ ((), t') ∈ (rbS (emb (jS (fBase nAct)))).1 ∧
      ReadsEquiv (wAag gD ExL.lo) s' t' ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo s' t' ∧ s' ≠ t' := by
  obtain ⟨hR, hA, hne⟩ := jS_pair_gen (wAag gD ExL.lo) ExL.lo rfl gD_hidden (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  have hRe := ReadsEquiv.emb hR
  have hAe := AffectsEquiv.emb hA
  obtain ⟨c, hs⟩ := rb_mem (σ := emb (jS (fBase nIdle))) (by simp [emb, jS_kheap, jK])
  obtain ⟨c', ht⟩ := rb_mem (σ := emb (jS (fBase nAct))) (by simp [emb, jS_kheap, jK])
  have pI := pasRefined_emb.2 (wit_refinedD (jS_witSt (fBase_ok nIdle (ntfn_ok (Or.inl rfl)))))
  have pA := pasRefined_emb.2 (wit_refinedD (jS_witSt (fBase_ok nAct (ntfn_ok (Or.inr rfl)))))
  have h4 : (wAag gD ExL.lo).canRead cS.1 := canRead_of_owned (by simp [wAag, cS])
  have rr := retypeBody_rr (wAag gD ExL.lo) ExL.lo hRe hAe h4 (fun d hd => by simp at hd) (CdtLab.ofPas pI gD_policyWfNI) (CdtLab.ofPas pA gD_policyWfNI)
    (fun a h => by cases h) hs ht
  refine ⟨pI, pA, hRe, hAe, fun h => hne (emb_injective h), _, _, hs, ht, rr.1, rr.2, fun h => ?_⟩
  have e : (some (KernelObject.notification nIdle) : Option KernelObject) = some (.notification nAct) := by
    rw [← rb_k0 nIdle (c := c), ← rb_k0 nAct (c := c')]
    exact congrArg (fun σ : State DetExt => σ.kheap 0) h
  exact pair_ne (by simpa using e)

end

end Fl4ProofsA64.P4
