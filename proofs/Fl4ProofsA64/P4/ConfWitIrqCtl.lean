/-
P4 (DESIGN.md §9), confidentiality **W5 at `DetExt`**: the `IRQControl` body (`setIrqState .irqSignal irq; capInsert (.irqHandlerCap irq) controlSlot handlerSlot`), in two runs that differ in the hidden
notification `0` (`irqControl_rr`, policy `gD`). The subject's CNode `4` holds the cap in `[false]` (the base endpoint cap `capsOfState` returns; `irqControl_rr` does not look at which cap it is) and
`nullCap` in `[true]`; the outcome puts the IRQ-handler cap in `[true]` (an `ExtCap`), the CDT stays empty (`srcParent` is false: an endpoint cap is not the region of an IRQ handler). No premises.
-/
import Fl4ProofsA64.P4.ConfWitPol
import Fl4ProofsA64.P4.ConfInvIrqInv
import Fl4ProofsA64.P4.ConfWitCNodeD
import Fl4ProofsA64.P4.ConfInvCapInsert

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

def csSlot : CslotPtr := (4, [false])
def hS : CslotPtr := (4, [true])
def hC (irq : Irq) : CnodeContents := Function.update csF [true] (some (.irqHandlerCap irq))

theorem hC_wf (irq : Irq) : wellFormedCnodeN 1 (hC irq) := wf_updA _ csF_wf rfl

theorem getCap_cn_memD {σ : State DetExt} {p : ObjRef} {r : Nat} {cs : CnodeContents} {idx : List Bool} {c : Cap}
    (hk : σ.kheap p = some (.cnode r cs)) (hwf : wellFormedCnodeN r cs) (hc : cs idx = some c) :
    (c, σ) ∈ ((getCap (p, idx) : SMonad DetExt Cap) σ).1 := by
  unfold getCap
  refine ⟨(.cnode r cs, σ), assertOpt_some_memD hk σ, ?_⟩
  refine ⟨((), σ), ⟨hwf, rfl⟩, ?_⟩
  refine ⟨(cs, σ), rfl, ?_⟩
  simp [NonDet.assertOpt, hc, NonDet.pure]

theorem setIrq_memD (σ : State DetExt) (irq : Irq) (st : IrqState) :
    ((), irqSt σ irq st) ∈ ((setIrqState st irq : SMonad DetExt Unit) σ).1 := by
  let σ1 : State DetExt := { σ with interruptStates := Function.update σ.interruptStates irq st }
  let ms' : MachineState := { σ1.machineState with
    irqMasks := Function.update σ1.machineState.irqMasks irq (decide (st = .irqInactive)) }
  unfold setIrqState doMachineOp maskInterrupt
  refine mem_bind_ndD (x := ((), σ1)) rfl ?_
  refine mem_bind_ndD (x := (σ1.machineState, σ1)) rfl ?_
  refine mem_bind_ndD (x := (((), ms'), σ1)) ⟨rfl, rfl⟩ ?_
  refine mem_bind_ndD (x := ((), { σ1 with machineState := ms' })) (Set.mem_singleton _) ?_
  rfl

theorem capInsertExt_ne (σ : State DetExt) (sp : Bool) (src dest : CslotPtr) (srcP destP : Option CslotPtr) :
    NEat (capInsertExt sp src dest srcP destP : NonDet DetState Unit) σ := by
  unfold capInsertExt
  refine NEat.bind_of () _ (updateCdtList_memD σ _) ?_
  exact ⟨_, updateCdtList_memD _ _⟩

theorem ci_ne (σ : State DetExt) (irq : Irq) (hk : σ.kheap 4 = some (.cnode 1 csF)) :
    NEat (capInsert (.irqHandlerCap irq) csSlot hS : SMonad DetExt Unit) σ := by
  have g1 : (Cap.endpointCap 2 0 rwF, σ) ∈ ((getCap csSlot : SMonad DetExt Cap) σ).1 := getCap_cn_memD hk csF_wf (by simp [csF])
  have g2 : (Cap.nullCap, σ) ∈ ((getCap hS : SMonad DetExt Cap) σ).1 := getCap_cn_memD hk csF_wf (by simp [csF])
  have h5 : ((), σ) ∈ ((setUntypedCapAsFull (.endpointCap 2 0 rwF) (.irqHandlerCap irq) csSlot : SMonad DetExt Unit) σ).1 := by
    unfold setUntypedCapAsFull
    rw [if_neg (by simp [isUntypedCap])]
    exact Set.mem_singleton _
  have h6 := setCap_cnode_memD (σ := σ) (p := 4) (idx := [true]) (.irqHandlerCap irq) hk csF_wf rfl
  unfold capInsert
  refine NEat.bind_of _ σ g1 (NEat.bind_of _ σ (Set.mem_singleton _) (NEat.bind_of _ σ g2 (NEat.bind_of () σ ⟨rfl, rfl⟩
    (NEat.bind_of () σ h5 (NEat.bind_of () _ h6 ?_)))))
  refine NEat.bind_of _ _ (Set.mem_singleton _) (NEat.bind_of _ _ (Set.mem_singleton _) (NEat.bind_of _ _ (Set.mem_singleton _)
    (NEat.bind_of _ _ (Set.mem_singleton _) ?_)))
  refine NEat.bind_of () _ ⟨(_, _), Set.mem_singleton _, ⟨(_, _), Set.mem_singleton _, Set.mem_singleton _⟩⟩ ?_
  refine NEat.doExt_bind (capInsertExt_ne _ _ _ _ _ _) fun s' => ?_
  exact ⟨_, ⟨(_, _), Set.mem_singleton _, Set.mem_singleton _⟩⟩

theorem cap_cS {σ : State DetExt} (hk : σ.kheap 4 = some (.cnode 1 csF)) : capsOfState σ csSlot = some (.endpointCap 2 0 rwF) :=
  (getCap_memC (getCap_cn_memD hk csF_wf (by simp [csF]) : (Cap.endpointCap 2 0 rwF, σ) ∈ ((getCap csSlot : SMonad DetExt Cap) σ).1)).1

theorem ci_shape {σ : State DetExt} {irq : Irq} (hk : σ.kheap 4 = some (.cnode 1 csF)) (hc : σ.cdt = fun _ => none) {x : Unit × State DetExt}
    (h : x ∈ ((capInsert (.irqHandlerCap irq) csSlot hS : SMonad DetExt Unit) σ).1) :
    x.2.kheap = Function.update σ.kheap 4 (some (.cnode 1 (hC irq))) ∧ x.2.cdt = σ.cdt ∧
      x.2.interruptIrqNode = σ.interruptIrqNode ∧ x.2.archState = σ.archState := by
  obtain ⟨srcCap, s5, s6, sp, dO, hsc, hdc, h5, h6, hdo, hsp, ex⟩ := capInsert_decompD h
  have hcap := cap_cS hk
  rw [hcap] at hsc
  obtain rfl := (Option.some.inj hsc).symm
  have e5 : s5 = σ := by
    unfold setUntypedCapAsFull at h5
    rw [if_neg (by simp [isUntypedCap])] at h5
    exact (Prod.mk.inj (pure_mem h5)).2
  subst e5
  have e6 := setCap_cnode_outD (σ := s5) (p := 4) (idx := [true]) hk h6
  have e6' : s6 = _ := (Prod.mk.inj e6).2
  have hsp' : sp = false := by
    rw [hsp]
    exact decide_eq_false (fun ⟨_, hr, _⟩ => by simp [sameRegionAs, isEpCap] at hr)
  subst hsp'
  rw [ex, e6']
  refine ⟨rfl, ?_, rfl, rfl⟩
  funext r
  simp [insFinD, cdtLSet, Function.update_apply, hc]

theorem run_shape {irq : Irq} {o : Notification} (ho : o = nIdle ∨ o = nAct) {x : Unit × State DetExt}
    (hx : x ∈ ((do setIrqState .irqSignal irq; capInsert (.irqHandlerCap irq) csSlot hS : SMonad DetExt Unit) (emb (jS (fBase o)))).1) :
    WitSt (trunc x.2) ∧ x.2.kheap 0 = some (.notification o) := by
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 := setIrqState_mem hy1
  subst e1
  have hk : (irqSt (emb (jS (fBase o))) irq .irqSignal).kheap 4 = some (.cnode 1 csF) := by simp [irqSt, emb, jS_kheap, jK]
  obtain ⟨sk, sc, si, sa⟩ := ci_shape hk rfl h1
  have S := jS_witSt (fBase_ok o (ntfn_ok ho))
  have hO : WitObj 4 (.cnode 1 (hC irq)) := by
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, hC irq, rfl, by decide, fun l c hc => ?_⟩))))
    simp only [hC, Function.update_apply, csF] at hc
    split_ifs at hc
    all_goals first
      | (cases hc; exact Or.inr (Or.inr (ExtCap.irqH irq)))
      | (cases hc; exact Or.inr (Or.inl ⟨2, 0, rwF, rfl, by decide⟩))
      | (cases hc; exact Or.inl rfl)
      | (cases hc)
  refine ⟨(S.upd 4 hO).of_eq (σ' := trunc x.2) ?_ ?_ ?_ ?_, ?_⟩
  · simp only [updK_kheap]; exact sk
  · exact sc.trans rfl
  · exact si.trans rfl
  · show x.2.archState.armAsidTable = _
    rw [sa]; rfl
  · rw [sk, Function.update_of_ne (by decide)]
    simp [irqSt, emb, jS_kheap, jK, fBase]

/-- **W5 at `DetExt`** (diagonal policy `gD`): the `IRQControl` body on the subject's CNode, in two runs that differ in the hidden notification `0` (`irqControl_rr`). -/
theorem irqControl_witness (irq : Irq) :
    PasRefined (wAag gD ExL.lo) (emb (jS (fBase nIdle))) ∧ PasRefined (wAag gD ExL.lo) (emb (jS (fBase nAct))) ∧
    ReadsEquiv (wAag gD ExL.lo) (emb (jS (fBase nIdle))) (emb (jS (fBase nAct))) ∧
    AffectsEquiv (wAag gD ExL.lo) ExL.lo (emb (jS (fBase nIdle))) (emb (jS (fBase nAct))) ∧
    emb (jS (fBase nIdle)) ≠ emb (jS (fBase nAct)) ∧
    ∃ s' t' : State DetExt,
      ((), s') ∈ ((do setIrqState .irqSignal irq; capInsert (.irqHandlerCap irq) csSlot hS : SMonad DetExt Unit) (emb (jS (fBase nIdle)))).1 ∧
      ((), t') ∈ ((do setIrqState .irqSignal irq; capInsert (.irqHandlerCap irq) csSlot hS : SMonad DetExt Unit) (emb (jS (fBase nAct)))).1 ∧
      PasRefined (wAag gD ExL.lo) s' ∧ PasRefined (wAag gD ExL.lo) t' ∧ ReadsEquiv (wAag gD ExL.lo) s' t' ∧
      AffectsEquiv (wAag gD ExL.lo) ExL.lo s' t' ∧ s' ≠ t' := by
  obtain ⟨hR, hA, hne⟩ := jS_pair_gen (wAag gD ExL.lo) ExL.lo rfl gD_hidden (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  have hRe := ReadsEquiv.emb hR
  have hAe := AffectsEquiv.emb hA
  have ex : ∀ o : Notification, NEat (do setIrqState .irqSignal irq; capInsert (.irqHandlerCap irq) csSlot hS : SMonad DetExt Unit) (emb (jS (fBase o))) :=
    fun o => NEat.bind_of () _ (setIrq_memD _ irq .irqSignal) (ci_ne _ irq (by simp [irqSt, emb, jS_kheap, jK]))
  obtain ⟨⟨u, s'⟩, hs'⟩ := ex nIdle
  obtain ⟨⟨u', t'⟩, ht'⟩ := ex nAct
  cases u; cases u'
  have pI := pasRefined_emb.2 (wit_refinedD (jS_witSt (fBase_ok nIdle (ntfn_ok (Or.inl rfl)))))
  have pA := pasRefined_emb.2 (wit_refinedD (jS_witSt (fBase_ok nAct (ntfn_ok (Or.inr rfl)))))
  have h4 : (wAag gD ExL.lo).canRead 4 := canRead_of_owned (by simp [wAag])
  have rr := irqControl_rr (wAag gD ExL.lo) ExL.lo hRe hAe (irq := irq) pI pA gD_policyWfNI (handlerSlot := hS) (controlSlot := csSlot) h4 h4 rfl hs' ht'
  obtain ⟨S1, k1⟩ := run_shape (irq := irq) (Or.inl rfl) hs'
  obtain ⟨S2, k2⟩ := run_shape (irq := irq) (Or.inr rfl) ht'
  refine ⟨pI, pA, hRe, hAe, fun h => hne (emb_injective h), s', t', hs', ht', pasRefined_trunc.1 (wit_refinedD S1),
    pasRefined_trunc.1 (wit_refinedD S2), rr.1, rr.2, fun h => ?_⟩
  have e : s'.kheap 0 = t'.kheap 0 := congrArg (fun σ : State DetExt => σ.kheap 0) h
  rw [k1, k2] at e
  exact pair_ne (by simpa using e)

end

end Fl4ProofsA64.P4
