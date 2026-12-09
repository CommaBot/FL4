/-
P4 (DESIGN.md §9), confidentiality **C8-A3, stage S3a: the ASID control and ASID pool decoders** (l4v `arch_decode_invocation_reads_respects`),
and `performPgInvGetAddr`.

Premises: `PasRefined` of both states (ASID control: `ensureNoChildren`), and the capabilities used are held in the subject's slots. Holding
`asidControlCap` gives every ASID (`asidControl_owns`), so the whole ASID table is equal in the two runs. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfDecodeArch1
import Fl4ProofsA64.P4.ConfDecodeUntyped
import Fl4ProofsA64.P4.ConfDerive
import Fl4ProofsA64.P4.AcVsOps

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {s t : State DetExt}

/-- Holding the ASID control capability gives every ASID. -/
theorem asidControl_owns (hp : PasRefined aag s) {slot : CslotPtr} (hown : aag.objAbs slot.1 = aag.subject)
    (hc : capsOfState s slot = some (.archObjectCap .asidControlCap)) (asid : Asid) : aag.asidAbs asid = aag.subject :=
  cap_asid_owned hp hc hown (by simp [acapAsid])

/-- Every slot of the ASID table has a nonzero ASID. -/
theorem asid_in_slot (hb : AsidHighIndex) : ∃ a : Asid, a ≠ 0 ∧ asidHighBitsOf a = hb := by
  have h : ∀ i : Fin 128, ((BitVec.ofNat 16 (i.val * 512 + 1) : Asid) ≠ 0) ∧
      asidHighBitsOf (BitVec.ofNat 16 (i.val * 512 + 1) : Asid) = BitVec.ofNat 7 i.val := by decide
  obtain ⟨h1, h2⟩ := h ⟨hb.toNat, hb.isLt⟩
  exact ⟨_, h1, h2.trans (by simp)⟩

/-- The table entry of a slot whose ASIDs are the subject's. -/
theorem asidTable_slot_eq (hI : ReadsEquiv aag s t) {a : Asid} (ha : a ≠ 0) (hown : aag.asidAbs a = aag.subject) :
    s.archState.armAsidTable (asidHighBitsOf a) = t.archState.armAsidTable (asidHighBitsOf a) :=
  ((hI.states aag.subject SubjectReads.lrefl).asids a ha hown).1

/-- Reading a value from the state and going on with a computation that is the same for both values. -/
theorem NdSimE.getsK {ε α β : Type} {g : State DetExt → α} {f : α → NonDetE (State DetExt) ε β} (h : f (g s) = f (g t))
    (hf : NdSimE (f (g s)) s t) : NdSimE (NonDetE.liftE (NonDet.gets g) >>= f) s t := by
  have e : ∀ σ : State DetExt, ExceptT.run (NonDetE.liftE (NonDet.gets g) >>= f) σ = ExceptT.run (f (g σ)) σ := fun σ =>
    Fl4ProofsA64.P3.Endp.runE_liftE_bindAD (show (NonDet.gets g) σ = ({(g σ, σ)}, False) from rfl)
  unfold NdSimE NdSim NdDet at hf ⊢
  rw [e s, e t, ← h]; exact hf

theorem getsMap_ndSim {K α : Type} {f : State DetExt → K → Option α} {p : K} (h : f s p = f t p) :
    NdSim (NonDet.getsMap f p : SMonad DetExt α) s t := by
  have e : ∀ σ : State DetExt, (NonDet.getsMap f p : SMonad DetExt α) σ = NonDet.getsThe (fun σ => f σ p) σ := fun σ => by
    unfold NonDet.getsMap NonDet.getsThe NonDet.bind NonDet.gets
    refine Prod.ext (Set.ext fun x => by simp) (by simp)
  have h' := NdSim.getsThe (f := fun σ : State DetExt => f σ p) h
  unfold NdSim NdDet at h' ⊢
  rw [e s, e t]; exact h'

/-- At `DetExt` a constant selector is deterministic. -/
theorem selectExt_const_sim {D : Type} (v : D) (S : Set D) : NdSim (selectExt (fun _ => v) S : SMonad DetExt D) s t := by
  have e : ∀ σ : State DetExt, (selectExt (fun _ => v) S : SMonad DetExt D) σ =
      (NonDet.assert (v ∈ S) >>= fun _ => (pure v : SMonad DetExt D)) σ := fun σ => by
    have h : StateExt.selectSwitch σ.exst = true := rfl
    unfold selectExt
    refine Prod.ext (Set.ext fun x => ?_) (propext ?_) <;>
      simp [h, bind, pure, NonDet.bind, NonDet.get, NonDet.pure, NonDet.assert]
  have h' : NdSim (NonDet.assert (v ∈ S) >>= fun _ => (pure v : SMonad DetExt D)) s t :=
    NdSim.bind (NdSim.assert _ s t) (fun _ _ => NdSim.pure _ s t)
  unfold NdSim NdDet at h' ⊢
  rw [e s, e t]; exact h'

theorem NdSimE.throw_bind {ε α β : Type} {e : ε} {f : α → NonDetE (State DetExt) ε β} : NdSimE (NonDetE.throwError e >>= f) s t :=
  NdSimE.bind (NdSimE.throwError _ s t) (fun _ h => by have := throwE_mem h; simp at this)

/-- **The ASID control decoder.** -/
theorem decodeAsidControlInvocation_sim (l : L) (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hps : PasRefined aag s)
    (hpt : PasRefined aag t) (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (extraCaps : List (Cap × CslotPtr))
    (hc : ∃ slot : CslotPtr, aag.objAbs slot.1 = aag.subject ∧ capsOfState s slot = some (.archObjectCap .asidControlCap))
    (hex : ∀ ci ∈ extraCaps, aag.objAbs ci.2.1 = aag.subject ∧ capsOfState s ci.2 = some ci.1) :
    NdSimE (decodeAsidControlInvocation label args cte cap extraCaps : SEMonad DetExt ArchInvocation) s t := by
  unfold decodeAsidControlInvocation
  refine NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.throwError _ s t)
  refine NdSimE.ite (fun hl => ?_) (fun _ => NdSimE.throwError _ s t)
  obtain ⟨cslot, ho, hcs⟩ := hc
  have tbl : asidTable s = asidTable t := funext fun hb => by
    obtain ⟨a, ha, e⟩ := asid_in_slot hb
    rw [← e]
    exact asidTable_slot_eq hI ha (asidControl_owns hps ho hcs a)
  have m0 := the_getElem_mem extraCaps 0 (by omega)
  have m1 := the_getElem_mem extraCaps 1 (by omega)
  have hparent := (hex _ m0).1
  have hroot : ∀ o r g, (the extraCaps[1]?).1 = .cnodeCap o r g → aag.objAbs o = aag.subject := fun o r g e => by
    obtain ⟨hown, hcs'⟩ := hex _ m1
    rw [e] at hcs'
    exact hps.cnodeCap_owned hown hcs'
  obtain ⟨u, parentSlot, e0⟩ : ∃ u p, the extraCaps[0]? = (u, p) := ⟨_, _, rfl⟩
  rw [e0] at hparent ⊢
  dsimp only at hparent ⊢
  refine NdSimE.bind (NdSimE.liftE (NdSim.gets tbl)) (fun tb _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s t) (fun free _ => ?_)
  refine NdSimE.bind (NdSimE.whenE (fun _ => NdSimE.throwError _ s t)) (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.liftE (selectExt_const_sim (freeAsidSelect tb) _)) (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s t) (fun _ _ => ?_)
  split
  swap
  · exact NdSimE.throw_bind
  refine NdSimE.bind (NdSimE.returnOk _ s t) (fun pn _ => ?_)
  refine NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.throw_bind)
  refine NdSimE.bind (ensureNoChildren_sim aag l hps hpt hI hparent) (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s t) (fun _ _ => ?_)
  refine NdSimE.bind (lookupSlotForCnodeOp_sim aag l hps hI hA false hroot _ _) (fun dest hd => ?_)
  exact NdSimE.bind (ensureEmpty_sim aag l hI hA (lookupSlotForCnodeOp_owned' hps hroot hd).2) (fun _ _ => NdSimE.returnOk _ s t)

/-- **The ASID pool decoder**, for a pool capability held in the subject's slot. -/
theorem decodeAsidPoolInvocation_sim (hI : ReadsEquiv aag s t) (hps : PasRefined aag s) (label : Data) (args : List Data)
    (cte : CslotPtr) (p : ObjRef) (base : Asid) (extraCaps : List (Cap × CslotPtr)) {slot : CslotPtr}
    (hown : aag.objAbs slot.1 = aag.subject) (hcs : capsOfState s slot = some (.archObjectCap (.asidPoolCap p base))) :
    NdSimE (decodeAsidPoolInvocation label args cte (.asidPoolCap p base) extraCaps : SEMonad DetExt ArchInvocation) s t := by
  have hp : aag.objAbs p = aag.subject := by
    have e := heldCap_edge hps hown hcs (y := p) (a := .control)
      (by simp [objRefsAc, archObjRefsAc, aobjRef, ArchCap.acapObj]) (by simp [capAuthConferred, archCapAuthConferred])
    exact (hps.wf.1 _ e).symm
  have tbl : s.archState.armAsidTable (asidHighBitsOf base) = t.archState.armAsidTable (asidHighBitsOf base) := by
    obtain ⟨a, ha, e⟩ := asid_in_slot (asidHighBitsOf base)
    rw [← e]
    exact asidTable_slot_eq hI ha (cap_asid_owned hps hcs hown (by exact ⟨e, ha⟩))
  unfold decodeAsidPoolInvocation
  refine NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.throwError _ s t)
  refine NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.throwError _ s t)
  obtain ⟨ptCap, ptSlot, e0⟩ : ∃ u p, the extraCaps[0]? = (u, p) := ⟨_, _, rfl⟩
  rw [e0]
  dsimp only [ArchCap.acapObj, ArchCap.acapAsidBase]
  split
  swap
  · exact NdSimE.throwError _ s t
  refine NdSimE.getsK (by simp only [asidTable, tbl]) ?_
  refine NdSimE.bind (NdSimE.returnOk _ s t) (fun poolPtr _ => ?_)
  refine NdSimE.bind (NdSimE.whenE (fun _ => NdSimE.throwError _ s t)) (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE (fun _ => NdSimE.throwError _ s t)) (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.liftE ?_) (fun pool _ => ?_)
  · unfold getAsidPool
    exact getsMap_ndSim (by rw [asidPoolsOf_eq, asidPoolsOf_eq]; unfold asidPoolOf; rw [kheap_eq_owned hI hp])
  refine NdSimE.bind (NdSimE.returnOk _ s t) (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE (fun _ => NdSimE.throwError _ s t)) (fun _ _ => ?_)
  exact NdSimE.bind (NdSimE.liftE (selectExt_const_sim (freeAsidPoolSelect pool base) _)) (fun _ _ => NdSimE.returnOk _ s t)

/-- **`performPageInvocation` `pageGetAddr`**: returns the address of the argument, changes nothing. -/
theorem performPageGetAddress_rr (aag : PASA L) (l : L) (ptr : ObjRef) :
    ReadsRespects aag l (fun _ : State DetExt => True)
      (performPageInvocation (.pageGetAddr ptr) : SMonad DetExt (List Data)) := by
  intro s t hI hA _ _ x hx y hy
  unfold performPageInvocation performPgInvGetAddr at hx hy
  have a := pure_mem hx
  have b := pure_mem hy
  refine ⟨(congrArg Prod.fst a).trans (congrArg Prod.fst b).symm, ?_⟩
  rw [show x.2 = s from congrArg Prod.snd a, show y.2 = t from congrArg Prod.snd b]
  exact ⟨hI, hA⟩

end

end Fl4ProofsA64.P4
