/-
P4 (DESIGN.md §9), confidentiality **W3 at `DetExt`**: the retype body of `invoke_untyped` (`retypeBody`, no reset), in two runs that differ in the hidden notification `0`
(`retypeBody_rr`, policy `gD`). **Scope, stated honestly:** `reset = false`; the source slot is `(4,[false])` of the subject's CNode, which holds the **untyped cap**
`.untypedCap false 16 4 0` (an `ExtCap`); `newType = endpointObject` (non-arch, non-untyped); **no destination slots** (`slots = []`: one `retypeRegion` of zero objects, no `createCap`,
so the CDT stays empty); `base = retypeBase = 16`. The outcome rewrites the source cap to `.untypedCap false 16 4 fi` (the free index of an empty retype), again an `ExtCap`: **both the
pre- and the post-states are `PasRefined`**. No premises.
-/
import Fl4ProofsA64.P4.ConfWitIrqCtl
import Fl4ProofsA64.P4.ConfInvUntyped

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

abbrev rbS : SMonad DetExt Unit := retypeBody csSlot 16 16 .endpointObject 0 ([] : List CslotPtr) false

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

def uCap : Cap := .untypedCap false 16 4 0
def cuN : CnodeContents := Function.update csF [false] (some uCap)
def cuF (fi : Nat) : CnodeContents := Function.update cuN [false] (some (.untypedCap false 16 4 fi))

theorem cuN_wf : wellFormedCnodeN 1 cuN := wf_updA _ csF_wf rfl

theorem cnode_wo {cs : CnodeContents} (h : ∀ l c, cs l = some c → c = .nullCap ∨ (∃ e b R, c = .endpointCap e b R ∧ e ≠ 0) ∨ ExtCap c) :
    WitObj 4 (.cnode 1 cs) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, cs, rfl, by decide, h⟩))))

theorem cuN_h : ∀ l c, cuN l = some c → c = .nullCap ∨ (∃ e b R, c = .endpointCap e b R ∧ e ≠ 0) ∨ ExtCap c := fun l c hc => by
  simp only [cuN, uCap, Function.update_apply, csF] at hc
  split_ifs at hc
  all_goals first
    | (cases hc; exact Or.inr (Or.inr (ExtCap.untyped _ _ _ _ (by decide) (by norm_num))))
    | (cases hc; exact Or.inr (Or.inl ⟨2, 0, rwF, rfl, by decide⟩))
    | (cases hc; exact Or.inl rfl)
    | (cases hc)

theorem cuF_h (fi : Nat) : ∀ l c, cuF fi l = some c → c = .nullCap ∨ (∃ e b R, c = .endpointCap e b R ∧ e ≠ 0) ∨ ExtCap c := fun l c hc => by
  simp only [cuF, cuN, uCap, Function.update_apply, csF] at hc
  split_ifs at hc
  all_goals first
    | (cases hc; exact Or.inr (Or.inr (ExtCap.untyped _ _ _ _ (by decide) (by norm_num))))
    | (cases hc; exact Or.inr (Or.inl ⟨2, 0, rwF, rfl, by decide⟩))
    | (cases hc; exact Or.inl rfl)
    | (cases hc)

def pK (o : Notification) : State Unit := updK (jS (fBase o)) 4 (.cnode 1 cuN)
def pS (o : Notification) : State DetExt := emb (pK o)

theorem pK_wit (o : Notification) (ho : o = nIdle ∨ o = nAct) : WitSt (pK o) :=
  (jS_witSt (fBase_ok o (ntfn_ok ho))).upd 4 (cnode_wo cuN_h)

theorem pS_k4 (o : Notification) : (pS o).kheap 4 = some (.cnode 1 cuN) := by simp [pS, pK, emb, updK_kheap]

theorem pS_k0 (o : Notification) : (pS o).kheap 0 = some (.notification o) := by
  simp only [pS, pK, emb, updK_kheap]
  rw [Function.update_of_ne (by decide)]
  simp [jS_kheap, jK, fBase]

theorem rbS_mem {σ : State DetExt} (hk : σ.kheap 4 = some (.cnode 1 cuN)) :
    ∃ fi : Nat, ((), { σ with kheap := Function.update σ.kheap 4 (some (.cnode 1 (cuF fi))) }) ∈ (rbS σ).1 := by
  have g1 : (uCap, σ) ∈ ((getCap csSlot : SMonad DetExt Cap) σ).1 := getCap_cn_memD hk cuN_wf (by simp [cuN])
  refine ⟨unat ((16 : BitVec 64) + (BitVec.ofNat 64 ([] : List CslotPtr).length <<< objBitsApi .endpointObject 0) - 16), ?_⟩
  unfold rbS retypeBody
  refine mem_bind_ndD (x := (uCap, σ)) g1 ?_
  refine mem_bind_ndD (x := (_, σ)) (Set.mem_singleton _) ?_
  refine mem_bind_ndD (x := (_, σ)) (Set.mem_singleton _) ?_
  refine mem_bind_ndD (x := ((), _)) (setCap_cnode_memD (σ := σ) (p := 4) (idx := [false]) _ hk cuN_wf rfl) ?_
  refine mem_bind_ndD (x := (([] : List ObjRef), _)) (rr0 _) ?_
  refine mem_bind_ndD (x := ((), _)) (ia0 _ _) ?_
  exact Set.mem_singleton _

theorem post_ref (o : Notification) (ho : o = nIdle ∨ o = nAct) (fi : Nat) :
    PasRefined (wAag gD ExL.lo) ({ pS o with kheap := Function.update (pS o).kheap 4 (some (.cnode 1 (cuF fi))) } : State DetExt) :=
  pasRefined_emb.2 (wit_refinedD ((pK_wit o ho).upd 4 (cnode_wo (cuF_h fi))))

theorem post_k0 (o : Notification) (fi : Nat) :
    (({ pS o with kheap := Function.update (pS o).kheap 4 (some (.cnode 1 (cuF fi))) }) : State DetExt).kheap 0 = some (.notification o) := by
  show Function.update (pS o).kheap 4 (some (.cnode 1 (cuF fi))) 0 = _
  rw [Function.update_of_ne (by decide)]
  exact pS_k0 o

/-- **W3 at `DetExt`** (diagonal policy `gD`): the retype body (scope in the module docstring), in two runs that differ in the hidden notification `0` (`retypeBody_rr`);
pre- and post-states `PasRefined`. -/
theorem retype_witness :
    PasRefined (wAag gD ExL.lo) (pS nIdle) ∧ PasRefined (wAag gD ExL.lo) (pS nAct) ∧
    ReadsEquiv (wAag gD ExL.lo) (pS nIdle) (pS nAct) ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo (pS nIdle) (pS nAct) ∧ pS nIdle ≠ pS nAct ∧
    ∃ s' t' : State DetExt, ((), s') ∈ (rbS (pS nIdle)).1 ∧ ((), t') ∈ (rbS (pS nAct)).1 ∧
      PasRefined (wAag gD ExL.lo) s' ∧ PasRefined (wAag gD ExL.lo) t' ∧
      ReadsEquiv (wAag gD ExL.lo) s' t' ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo s' t' ∧ s' ≠ t' := by
  obtain ⟨hR, hA, -⟩ := jS_pair_gen (wAag gD ExL.lo) ExL.lo rfl gD_hidden (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  obtain ⟨hRp, hAp⟩ := rgSt_equiv (ReadsEquiv.emb hR) (AffectsEquiv.emb hA) (NonArch.cnode 1 cuN) [4]
  obtain ⟨c, hs⟩ := rbS_mem (σ := pS nIdle) (pS_k4 _)
  obtain ⟨c', ht⟩ := rbS_mem (σ := pS nAct) (pS_k4 _)
  have pI := pasRefined_emb.2 (wit_refinedD (pK_wit nIdle (Or.inl rfl)))
  have pA := pasRefined_emb.2 (wit_refinedD (pK_wit nAct (Or.inr rfl)))
  have h4 : (wAag gD ExL.lo).canRead csSlot.1 := canRead_of_owned (by simp [wAag, csSlot])
  have rr := retypeBody_rr (wAag gD ExL.lo) ExL.lo hRp hAp h4 (fun d hd => by simp at hd) (CdtLab.ofPas pI gD_policyWfNI)
    (CdtLab.ofPas pA gD_policyWfNI) (fun a h => by cases h) hs ht
  have ne : ∀ {s t : State DetExt} (o o' : Notification), s.kheap 0 = some (.notification o) → t.kheap 0 = some (.notification o') → o ≠ o' → s ≠ t :=
    fun o o' k k' h e => h (by have := congrArg (fun σ : State DetExt => σ.kheap 0) e; simp only [k, k'] at this; simpa using this)
  exact ⟨pI, pA, hRp, hAp, ne _ _ (pS_k0 _) (pS_k0 _) pair_ne, _, _, hs, ht, post_ref _ (Or.inl rfl) _, post_ref _ (Or.inr rfl) _, rr.1, rr.2,
    ne _ _ (post_k0 _ _) (post_k0 _ _) pair_ne⟩

end

end Fl4ProofsA64.P4
