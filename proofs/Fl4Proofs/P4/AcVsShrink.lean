/-
P4 (DESIGN.md §9), S4-0, x86: **`PasRefined` across a step that only shrinks the VSpace** (l4v `pas_refined_subseteq`,
`state_vrefs_subseteq`; the toolkit under `unmap_page_pas_refined`, `unmap_page_table_pas_refined`,
`delete_asid_pas_refined`, `delete_asid_pool_pas_refined`).

* `NvEq σ σ'`: the two states have the same non-VSpace objects (page tables, ASID pools and FL4's Ext roots may
  differ). It gives equal caps (`capOf` of a VSpace object is empty), TCBs, thread states and so on.
* `PasRefined.of_vsShrink`: if moreover every `stateVrefs` edge of `σ'` is one of `σ`, the ASID table of `σ'` is a
  restriction of `σ`'s, and the ASID pool entries of `σ'` are entries of `σ`'s, then `PasRefined aag σ'` follows from
  `PasRefined aag σ` (CDT and IRQ nodes equal). No premises: this is the monotone direction only (the map direction is
  per operation, S4a / S4c).
* `VsReach.owned`: **walk-is-subject** (l4v `pt_walk_is_subject`) at the level of `VsReach`: if every root an ASID pool
  names is subject-labelled, so is every table reached from it.
-/
import Fl4Proofs.P4.AcDefs

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] {aag : PASX L}

/-- The two states have the same non-VSpace objects. -/
def NvEq (σ σ' : State Z) : Prop := ∀ q ko, ¬ IsVsObj ko → (σ'.kheap q = some ko ↔ σ.kheap q = some ko)

theorem NvEq.symm {σ σ' : State Z} (h : NvEq σ σ') : NvEq σ' σ := fun q ko hv => (h q ko hv).symm

theorem NvEq.vcpuAt_eq {σ σ' : State Z} (h : NvEq σ σ') (v : ObjRef) : vcpuAt σ' v = vcpuAt σ v := by
  have key : ∀ x, σ'.kheap v = some (.archObj (.vcpu x)) ↔ σ.kheap v = some (.archObj (.vcpu x)) :=
    fun x => h v _ (by simp [IsVsObj])
  by_cases hex : ∃ x, σ.kheap v = some (.archObj (.vcpu x))
  · obtain ⟨x, hx⟩ := hex
    unfold vcpuAt
    rw [hx, (key x).2 hx]
  · have e1 : vcpuAt σ v = none := by
      unfold vcpuAt
      split
      · rename_i x hx; exact absurd ⟨x, hx⟩ hex
      · rfl
    have e2 : vcpuAt σ' v = none := by
      unfold vcpuAt
      split
      · rename_i x hx; exact absurd ⟨x, (key x).1 hx⟩ hex
      · rfl
    rw [e1, e2]

theorem capOf_some_nonVs {ko : KernelObject} {i : CnodeIndex} {c : Cap} (h : capOf ko i = some c) : ¬ IsVsObj ko := by
  rcases ko with _ | _ | _ | _ | _ | _ | a
  all_goals first
    | (simp [IsVsObj]; done)
    | (simp [capOf] at h; done)

theorem NvEq.capsFwd {σ σ' : State Z} (h : NvEq σ σ') {p : CslotPtr} {c : Cap} (hc : capsOfState σ' p = some c) :
    capsOfState σ p = some c := by
  unfold capsOfState at hc ⊢
  cases hk : σ'.kheap p.1 with
  | none => rw [hk] at hc; simp at hc
  | some ko =>
    rw [hk] at hc
    rw [(h p.1 ko (capOf_some_nonVs hc)).1 hk]
    exact hc

theorem NvEq.caps {σ σ' : State Z} (h : NvEq σ σ') : capsOfState σ' = capsOfState σ := by
  funext p
  cases hs : capsOfState σ' p with
  | some c => exact (h.capsFwd hs).symm
  | none =>
    cases hs' : capsOfState σ p with
    | none => rfl
    | some c => rw [h.symm.capsFwd hs'] at hs; cases hs

theorem NvEq.tcbFwd {σ σ' : State Z} (h : NvEq σ σ') {p : ObjRef} {t : Tcb} (hc : tcbOf σ' p = some t) :
    tcbOf σ p = some t := by
  have := h p (.tcb t) (by simp [IsVsObj])
  unfold tcbOf at hc ⊢
  cases hk : σ'.kheap p with
  | none => rw [hk] at hc; simp at hc
  | some ko =>
    rw [hk] at hc
    cases ko <;> simp at hc
    rename_i t0
    subst hc
    rw [this.1 hk]

theorem NvEq.tcbs {σ σ' : State Z} (h : NvEq σ σ') : tcbOf σ' = tcbOf σ := by
  funext p
  cases hs : tcbOf σ' p with
  | some t => exact (h.tcbFwd hs).symm
  | none =>
    cases hs' : tcbOf σ p with
    | none => rfl
    | some t => rw [h.symm.tcbFwd hs'] at hs; cases hs

theorem NvEq.obj {σ σ' : State Z} (h : NvEq σ σ') {q : ObjRef} {ko : KernelObject} (hv : ¬ IsVsObj ko)
    (hk : σ'.kheap q = some ko) : σ.kheap q = some ko := (h q ko hv).1 hk

/-- **Edges of `σ'` are edges of `σ`, or `P`-edges coming from `vref`** (VSpace-changing steps): the general form. -/
theorem StateObjsToPolicy.of_nv_gen {σ σ' : State Z} (P : ObjRef → ObjRef × Auth → Prop) (h : NvEq σ σ')
    (hc : σ'.cdt = σ.cdt) (hv : ∀ p x, x ∈ stateVrefs σ' p → x ∈ stateVrefs σ p ∨ P p x) {x y : ObjRef} {a : Auth}
    (hs : StateObjsToPolicy σ' x a y) : StateObjsToPolicy σ x a y ∨ P x (y, a) := by
  have cs := h.caps
  have tc := h.tcbs
  have ts : tcbStates σ' = tcbStates σ := by funext p; simp [tcbStates, tc]
  cases hs with
  | caps _ _ _ _ h1 h2 h3 => exact Or.inl (.caps _ _ _ _ (cs ▸ h1) h2 h3)
  | untyped _ _ _ h1 h2 => exact Or.inl (.untyped _ _ _ (cs ▸ h1) h2)
  | threadSt _ _ _ _ h1 h2 => exact Or.inl (.threadSt _ _ _ _ (ts ▸ h1) h2)
  | bound _ _ _ h1 h2 => exact Or.inl (.bound _ _ _ (tc ▸ h1) h2)
  | cdt _ _ h1 => exact Or.inl (.cdt _ _ (hc ▸ h1))
  | cdtDel _ _ h1 => exact Or.inl (.cdtDel _ _ (hc ▸ h1))
  | hrefTcb _ _ h1 => exact Or.inl (.hrefTcb _ _ (by rwa [h.vcpuAt_eq] at h1))
  | hrefVcpu _ _ h1 => exact Or.inl (.hrefVcpu _ _ (by rwa [h.vcpuAt_eq] at h1))
  | scTcb _ _ h1 =>
    obtain ⟨s, n, hk, ht⟩ := h1
    exact Or.inl (.scTcb _ _ ⟨s, n, h.obj (by simp [IsVsObj]) hk, ht⟩)
  | tcbSc _ _ h1 => exact Or.inl (.tcbSc _ _ (tc ▸ h1))
  | ntfnSc _ _ h1 =>
    obtain ⟨x, hk, ht⟩ := h1
    exact Or.inl (.ntfnSc _ _ ⟨x, h.obj (by simp [IsVsObj]) hk, ht⟩)
  | replyCapTcb _ _ _ _ h1 =>
    obtain ⟨r', hcap, ha, rep, hk, ht⟩ := h1
    exact Or.inl (.replyCapTcb _ _ _ _ ⟨r', cs ▸ hcap, ha, rep, h.obj (by simp [IsVsObj]) hk, ht⟩)
  | scReply _ _ h1 =>
    obtain ⟨s, n, hk, hr⟩ := h1
    exact Or.inl (.scReply _ _ ⟨s, n, h.obj (by simp [IsVsObj]) hk, hr⟩)
  | replyTcb _ _ h1 =>
    obtain ⟨rep, hk, ht⟩ := h1
    exact Or.inl (.replyTcb _ _ ⟨rep, h.obj (by simp [IsVsObj]) hk, ht⟩)
  | scYieldFrom _ _ h1 =>
    obtain ⟨s, n, hk, ht⟩ := h1
    exact Or.inl (.scYieldFrom _ _ ⟨s, n, h.obj (by simp [IsVsObj]) hk, ht⟩)
  | vref _ _ _ h1 =>
    rcases hv _ _ h1 with h2 | h2
    · exact Or.inl (.vref _ _ _ h2)
    · exact Or.inr h2

/-- **Edges of `σ'` are edges of `σ`** (VSpace-shrinking steps). -/
theorem StateObjsToPolicy.of_nv {σ σ' : State Z} (h : NvEq σ σ') (hc : σ'.cdt = σ.cdt)
    (hv : ∀ p, stateVrefs σ' p ⊆ stateVrefs σ p) {x y : ObjRef} {a : Auth} (hs : StateObjsToPolicy σ' x a y) :
    StateObjsToPolicy σ x a y := by
  rcases StateObjsToPolicy.of_nv_gen (fun _ _ => False) h hc (fun p x hx => Or.inl (hv p hx)) hs with h1 | h1
  · exact h1
  · exact h1.elim

/-- **`PasRefined` across a VSpace-shrinking step** (module docstring). -/
theorem PasRefined.of_vsShrink {σ σ' : State Z} (hp : PasRefined aag σ) (h : NvEq σ σ') (hc : σ'.cdt = σ.cdt)
    (hi : σ'.interruptIrqNode = σ.interruptIrqNode)
    (hv : ∀ p, stateVrefs σ' p ⊆ stateVrefs σ p)
    (hat : ∀ hi p, σ'.archState.x64AsidTable hi = some p → σ.archState.x64AsidTable hi = some p)
    (hpool : ∀ asid pp root f, σ'.kheap pp = some (.archObj (.asidPool f)) →
      nativeAsidRoot (f (asidLowBitsOf asid)) = some root →
      ∃ f', σ.kheap pp = some (.archObj (.asidPool f')) ∧ nativeAsidRoot (f' (asidLowBitsOf asid)) = some root) :
    PasRefined aag σ' where
  wf := hp.wf
  irqMap := fun i => by rw [hi]; exact hp.irqMap i
  domMap := fun p t hk => hp.domMap p t (h.obj (by simp [IsVsObj]) hk)
  objs := fun x a y hs => hp.objs x a y (StateObjsToPolicy.of_nv h hc hv hs)
  asids := fun l a l' hs => hp.asids l a l' (by
    cases hs with
    | asid ptr ac asid h1 h2 => exact .asid ptr ac asid (h.caps ▸ h1) h2
    | pool asid pp h1 h2 => exact .pool asid pp (hat _ _ h1) h2
    | lookup asid pp root h1 h2 =>
      obtain ⟨f, hf, he⟩ := h2
      obtain ⟨f', hf', he'⟩ := hpool asid pp root f hf he
      exact .lookup asid pp root (hat _ _ h1) ⟨f', hf', he'⟩)
  irqs := fun l a l' hs => hp.irqs l a l' (by
    cases hs with
    | controlled ptr cap irq h1 h2 => exact .controlled ptr cap irq (h.caps ▸ h1) h2)
  io := fun l a l' hs => hp.io l a l' (by
    cases hs with
    | port ptr f la o q h1 h2 h3 => exact .port ptr f la o q (h.caps ▸ h1) h2 h3
    | ctl ptr q h1 => exact .ctl ptr q (h.caps ▸ h1))
  replyCapLabel := fun sl r rr hs => hp.replyCapLabel sl r rr (h.caps ▸ hs)
  recvReplyLabel := fun t x ep r pl hk hst =>
    hp.recvReplyLabel t x ep r pl (h.obj (by simp [IsVsObj]) hk) hst
  replyGrantLabel := fun sl r rr hs hg => hp.replyGrantLabel sl r rr (h.caps ▸ hs) hg

/-- **`PasRefined` across a step that only changes VSpace objects**, each new `stateVrefs` edge being allowed by the
policy (the map direction). -/
theorem PasRefined.of_vsGrow {σ σ' : State Z} (hp : PasRefined aag σ) (h : NvEq σ σ') (hc : σ'.cdt = σ.cdt)
    (hi : σ'.interruptIrqNode = σ.interruptIrqNode)
    (hv : ∀ p x, x ∈ stateVrefs σ' p → x ∈ stateVrefs σ p ∨ (aag.objAbs p, x.2, aag.objAbs x.1) ∈ aag.policy)
    (hat : ∀ hi p, σ'.archState.x64AsidTable hi = some p → σ.archState.x64AsidTable hi = some p ∨
      ∀ asid, asidHighBitsOf asid = hi → asid ≠ 0 → (aag.objAbs p, Auth.asidPoolMapsAsid, aag.asidAbs asid) ∈ aag.policy)
    (hpool : ∀ asid pp root f, σ'.archState.x64AsidTable (asidHighBitsOf asid) = some pp → σ'.kheap pp = some (.archObj (.asidPool f)) →
      nativeAsidRoot (f (asidLowBitsOf asid)) = some root →
      (σ.archState.x64AsidTable (asidHighBitsOf asid) = some pp ∧
        ∃ f', σ.kheap pp = some (.archObj (.asidPool f')) ∧ nativeAsidRoot (f' (asidLowBitsOf asid)) = some root) ∨
        (aag.asidAbs asid, Auth.control, aag.objAbs root) ∈ aag.policy) :
    PasRefined aag σ' where
  wf := hp.wf
  irqMap := fun i => by rw [hi]; exact hp.irqMap i
  domMap := fun p t hk => hp.domMap p t (h.obj (by simp [IsVsObj]) hk)
  objs := fun x a y hs => by
    rcases StateObjsToPolicy.of_nv_gen (fun p x' => (aag.objAbs p, x'.2, aag.objAbs x'.1) ∈ aag.policy) h hc hv hs with
      h1 | h1
    · exact hp.objs x a y h1
    · exact h1
  asids := fun l a l' hs => by
    cases hs with
    | asid ptr ac asid h1 h2 => exact hp.asids _ _ _ (.asid ptr ac asid (h.caps ▸ h1) h2)
    | pool asid pp h1 h2 =>
      rcases hat _ _ h1 with h3 | hpol
      · exact hp.asids _ _ _ (.pool asid pp h3 h2)
      · exact hpol asid rfl h2
    | lookup asid pp root h1 h2 =>
      obtain ⟨f, hf, he⟩ := h2
      rcases hpool asid pp root f h1 hf he with ⟨ht, f', hf', he'⟩ | hpol
      · exact hp.asids _ _ _ (.lookup asid pp root ht ⟨f', hf', he'⟩)
      · exact hpol
  irqs := fun l a l' hs => hp.irqs l a l' (by
    cases hs with
    | controlled ptr cap irq h1 h2 => exact .controlled ptr cap irq (h.caps ▸ h1) h2)
  io := fun l a l' hs => hp.io l a l' (by
    cases hs with
    | port ptr f la o q h1 h2 h3 => exact .port ptr f la o q (h.caps ▸ h1) h2 h3
    | ctl ptr q h1 => exact .ctl ptr q (h.caps ▸ h1))
  replyCapLabel := fun sl r rr hs => hp.replyCapLabel sl r rr (h.caps ▸ hs)
  recvReplyLabel := fun t x ep r pl hk hst =>
    hp.recvReplyLabel t x ep r pl (h.obj (by simp [IsVsObj]) hk) hst
  replyGrantLabel := fun sl r rr hs hg => hp.replyGrantLabel sl r rr (h.caps ▸ hs) hg

/-- **Walk-is-subject** (l4v `pt_walk_is_subject`): if the roots the ASID pools name are subject-labelled, so is every
table reached from the ASID table. -/
theorem VsReach.owned {σ : State Z} (hp : PasRefined aag σ) {q : ObjRef} (hr : VsReach σ q)
    (hroots : ∀ pl ko r, σ.kheap pl = some ko → PoolEnt ko r → aag.objAbs r = aag.subject) :
    (∃ hi f, σ.archState.x64AsidTable hi = some q ∧ σ.kheap q = some (.archObj (.asidPool f))) ∨
      aag.objAbs q = aag.subject := by
  induction hr with
  | pool hi p f hp' hf => exact Or.inl ⟨hi, f, hp', hf⟩
  | root pl r ko hr hk hpe ih => exact Or.inr (hroots pl ko r hk hpe)
  | child q p ko hr hk ht ih =>
    rcases ih with ⟨hi, f, -, hq⟩ | hq
    · exfalso
      rw [hq] at hk
      cases hk
      simp [VsTable] at ht
    · have hedge : (p, Auth.control) ∈ stateVrefs σ q := ⟨ko, hr, hk, Or.inr (Or.inl ⟨p, ht, rfl⟩)⟩
      have := hp.objs q .control p (.vref q p .control hedge)
      rw [hq] at this
      exact Or.inr (hp.wf.1 _ this).symm

end

end Fl4Proofs.P4
