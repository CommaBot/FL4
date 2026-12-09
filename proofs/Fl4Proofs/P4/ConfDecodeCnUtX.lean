/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2e decode, CNode and untyped** (port of AArch64 `ConfDerive`'s `deriveCap_sim`,
`ConfDecodeCNode`, `ConfDecodeUntyped`): `NdSimE`.

`ensureNoChildren_sim`: a CDT child of a slot of the subject is the subject's (a CDT edge is a `control` edge), so under `PasRefined` in
both runs the "has a child" test agrees. Both decoders walk only CNodes of the subject (root caps are held; looked-up node caps are read
from owned slots). Premises: `PasRefined` in both runs, the cap and extra caps held in subject slots. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfDecodeBaseX
import Fl4Proofs.P4.AcCsDecodeInv
import Fl4Proofs.P4.ConfCsInvX
import Fl4Proofs.P3.EpXferSpec

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- A computation with one outcome that keeps the state, and a result equal in two states, is `NdSim`. -/
theorem xdc_of_det {S α : Type} {m : NonDet S α} {r : S → α} (hm : ∀ σ, m σ = ({(r σ, σ)}, False)) {s t : S} (h : r s = r t) :
    NdSim m s t := by
  have e : m = NonDet.gets r := funext fun σ => hm σ
  rw [e]
  exact xdb_gets h

theorem ensureNoChildren_sim (aag : PASX L) {s t : State DetExt} (hps : PasRefined aag s) (hpt : PasRefined aag t)
    (hI : ReadsEquivX aag s t) {slot : CslotPtr} (hown : aag.objAbs slot.1 = aag.subject) :
    NdSimE (ensureNoChildren slot : SEMonad DetExt Unit) s t := by
  have hrun : ∀ σ : State DetExt, ExceptT.run (ensureNoChildren slot : SEMonad DetExt Unit) σ =
      ({(if (∃ c, σ.cdt c = some slot) then (Except.error SyscallError.revokeFirst : Except SyscallError Unit) else Except.ok (), σ)},
        False) := by
    intro σ
    unfold ensureNoChildren
    rw [Fl4Proofs.P3.Endp.runE_liftE_bind (show (NonDet.gets fun s : State DetExt => s.cdt) σ = ({(σ.cdt, σ)}, False) from rfl)]
    unfold NonDetE.whenE
    by_cases hP : ∃ c, σ.cdt c = some slot
    · rw [if_pos hP, if_pos hP]; rfl
    · rw [if_neg hP, if_neg hP]; rfl
  have child : ∀ {σ : State DetExt}, PasRefined aag σ → ∀ c, σ.cdt c = some slot → aag.canRead c.1 := fun hp c h => by
    have := hp.objs _ _ _ (StateObjsToPolicy.cdt slot c h)
    rw [hown] at this
    exact canRead_of_owned (hp.wf.1 _ this).symm
  refine xdc_of_det (r := fun σ => if (∃ c, σ.cdt c = some slot)
    then (Except.error SyscallError.revokeFirst : Except SyscallError Unit) else Except.ok ()) hrun ?_
  have hiff : (∃ c, s.cdt c = some slot) ↔ (∃ c, t.cdt c = some slot) := by
    constructor
    · rintro ⟨c, hc⟩
      have h2 : s.cdt c = t.cdt c := (hI.states _ (child hps c hc)).cdt c rfl
      exact ⟨c, by rw [← h2]; exact hc⟩
    · rintro ⟨c, hc⟩
      have h2 : s.cdt c = t.cdt c := (hI.states _ (child hpt c hc)).cdt c rfl
      exact ⟨c, by rw [h2]; exact hc⟩
  simp only [hiff]

theorem xdc_archDeriveCap {s t : State DetExt} (c : ArchCap) : NdSimE (archDeriveCap c : SEMonad DetExt Cap) s t := by
  unfold archDeriveCap
  split
  all_goals first
    | exact NdSimE.returnOk _ s t
    | exact NdSimE.throwError _ s t

theorem deriveCap_sim (aag : PASX L) {s t : State DetExt} (hps : PasRefined aag s) (hpt : PasRefined aag t)
    (hI : ReadsEquivX aag s t) {slot : CslotPtr} (hown : aag.objAbs slot.1 = aag.subject) (cap : Cap) :
    NdSimE (deriveCap slot cap : SEMonad DetExt Cap) s t := by
  unfold deriveCap
  cases cap <;> first
    | exact xdc_archDeriveCap _
    | exact NdSimE.bind (ensureNoChildren_sim aag hps hpt hI hown) (fun _ _ => NdSimE.returnOk _ s t)
    | exact NdSimE.returnOk _ s t


theorem decodeCnodeInvocation_sim (aag : PASX L) (l : L) {s s' : State DetExt} (hp : PasRefined aag s) (hp' : PasRefined aag s')
    (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s') (label : Data) (args : List Data) {cap : Cap} {excaps : List Cap}
    (hcap : ∀ o r g, cap = .cnodeCap o r g → aag.objAbs o = aag.subject)
    (hex : ∀ c ∈ excaps, ∃ ptr, aag.objAbs ptr.1 = aag.subject ∧ capsOfState s ptr = some c) :
    NdSimE (decodeCnodeInvocation label args cap excaps : SEMonad DetExt CnodeInvocation) s s' := by
  have hroot : ∀ c ∈ excaps, ∀ o r g, c = .cnodeCap o r g → aag.objAbs o = aag.subject := by
    intro c hc o r g hcg
    obtain ⟨ptr, hown, hcs⟩ := hex c hc
    subst hcg
    exact hp.cnodeCap_owned hown hcs
  have own : ∀ {isSource : Bool} {croot : Cap} {ptr : CapRef} {depth : Nat} {slot : CslotPtr},
      (∀ o r g, croot = .cnodeCap o r g → aag.objAbs o = aag.subject) →
      (Except.ok slot, s) ∈ ((lookupSlotForCnodeOp isSource croot ptr depth : SEMonad DetExt CslotPtr) s).1 →
      aag.objAbs slot.1 = aag.subject := fun hc h => (lookupSlotForCnodeOp_owned' hp hc h).2
  unfold decodeCnodeInvocation
  refine NdSimE.bind (NdSimE.unlessE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun index _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun bits _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun args _ => ?_)
  refine NdSimE.bind (lookupSlotForCnodeOp_sim aag l hp hI hA false hcap _ _) (fun destSlot hd => ?_)
  have hdest := own hcap hd
  refine NdSimE.ite (fun hbig => ?_) (fun _ => NdSimE.ite (fun _ => NdSimE.returnOk _ s s') (fun _ => NdSimE.ite
    (fun _ => NdSimE.returnOk _ s s') (fun _ => NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.ite (fun hrot => ?_)
    (fun _ => NdSimE.throwError _ s s')))))
  · -- copy / mint / move / mutate
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun args2 _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun srcRootCap hrc => ?_)
    obtain rfl := Except.ok.inj (Prod.mk.inj (returnOkE_mem hrc)).1
    refine NdSimE.bind (ensureEmpty_sim aag l hI hA hdest) (fun _ _ => ?_)
    have hsr := hroot _ (the_getElem_mem excaps 0 (by have := hbig.2.1; omega))
    refine NdSimE.bind (lookupSlotForCnodeOp_sim aag l hp hI hA true hsr _ _) (fun srcSlot hs => ?_)
    have hsrc := own hsr hs
    refine NdSimE.bind (NdSimE.liftE (xdb_getCap aag l hI hA hsrc)) (fun srcCap _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind ?_ (fun a _ => ?_)
    · generalize genInvocationType label = ty
      rcases args2 with _ | ⟨w1, _ | ⟨w2, rest⟩⟩ <;> cases ty <;> (try dsimp only) <;>
        first
        | exact NdSimE.returnOk _ s s'
        | exact NdSimE.throwError _ s s'
        | exact NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => NdSimE.returnOk _ s s')
    · obtain ⟨rights, capData, isMove⟩ := a
      refine NdSimE.bind (NdSimE.returnOk _ s s') (fun srcCap' _ => ?_)
      refine NdSimE.bind ?_ (fun newCap _ => ?_)
      · by_cases hm : isMove = true
        · simp only [hm, if_true]; exact NdSimE.returnOk _ s s'
        · simp only [hm]; exact deriveCap_sim aag hp hp' hI hsrc _
      · exact NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => NdSimE.returnOk _ s s')
  · exact NdSimE.bind (NdSimE.liftE (xdb_getCap aag l hI hA hdest)) (fun c _ =>
      NdSimE.bind (NdSimE.unlessE fun _ => NdSimE.throwError _ s s') (fun _ _ => NdSimE.returnOk _ s s'))
  · -- rotate
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun pivRoot hpr => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun srcRoot hsr' => ?_)
    obtain rfl := Except.ok.inj (Prod.mk.inj (returnOkE_mem hpr)).1
    obtain rfl := Except.ok.inj (Prod.mk.inj (returnOkE_mem hsr')).1
    have hs1 := hroot _ (the_getElem_mem excaps 1 (by have := hrot.2.2; omega))
    have hp0 := hroot _ (the_getElem_mem excaps 0 (by have := hrot.2.2; omega))
    refine NdSimE.bind (lookupSlotForCnodeOp_sim aag l hp hI hA true hs1 _ _) (fun srcSlot hs => ?_)
    have hsrc := own hs1 hs
    refine NdSimE.bind (lookupSlotForCnodeOp_sim aag l hp hI hA true hp0 _ _) (fun pivSlot hv => ?_)
    have hpiv := own hp0 hv
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.unlessE fun _ => ensureEmpty_sim aag l hI hA hdest) (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.liftE (xdb_getCap aag l hI hA hsrc)) (fun srcCap _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.liftE (xdb_getCap aag l hI hA hpiv)) (fun pivCap _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    exact NdSimE.returnOk _ s s'


section
variable {S ε α β : Type}

theorem xdc_mapMEx {f : α → NonDetE S ε β} {s s' : S} :
    ∀ (l : List α), (∀ a ∈ l, NdSimE (f a) s s') → NdSimE (NonDetE.mapMEx f l) s s'
  | [], _ => by unfold NonDetE.mapMEx; exact NdSimE.returnOk _ s s'
  | a :: rest, h => by
    unfold NonDetE.mapMEx
    exact NdSimE.bind (h a (by simp)) (fun _ _ => xdc_mapMEx rest (fun x hx => h x (by simp [hx])))

end


theorem dataToObjType_sim {s s' : State DetExt} (t : Data) : NdSimE (dataToObjType t : SEMonad DetExt ApiObjectType) s s' := by
  unfold dataToObjType
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
  repeat' (first
    | exact NdSimE.returnOk _ s s'
    | exact NdSimE.throwError _ s s'
    | refine NdSimE.ite (fun _ => ?_) (fun _ => ?_)
    | split)

/-- A node cap is a subject CNode's: either the root cap, or a cap read from an owned slot. -/
theorem nodeCap_owned (aag : PASX L) {s : State DetExt} (hp : PasRefined aag s) {rootCap nodeCap : Cap} {idx : CapRef} {depth : Nat}
    (hroot : ∀ o r g, rootCap = .cnodeCap o r g → aag.objAbs o = aag.subject)
    (hm : (Except.ok nodeCap, s) ∈ ((ExceptT.run (if depth = 0 then NonDetE.returnOk rootCap else (do
        let nodeSlot ← lookupTargetSlot rootCap idx depth
        NonDetE.liftE <| getCap nodeSlot : SEMonad DetExt Cap)) : NonDet (State DetExt) _) s).1) :
    ∀ o r g, nodeCap = .cnodeCap o r g → aag.objAbs o = aag.subject := by
  intro o r g hn
  by_cases hd : depth = 0
  · rw [if_pos hd] at hm
    have := Except.ok.inj (Prod.mk.inj (returnOkE_mem hm)).1
    subst this
    exact hroot o r g hn
  · rw [if_neg hd] at hm
    rcases bindE_mem hm with ⟨slot, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
    · obtain ⟨hs1, hown⟩ := lookupSlotForCnodeOp_owned' hp hroot h1
      subst hs1
      obtain ⟨c, s2, h3, e3⟩ := liftE_mem h2
      obtain ⟨hcs, rfl⟩ := getCap_memC h3
      have e4 : nodeCap = c := Except.ok.inj (Prod.mk.inj e3).1
      subst e4
      subst hn
      exact hp.cnodeCap_owned hown hcs
    · simp at h2

theorem decodeUntypedInvocation_sim (aag : PASX L) (l : L) {s s' : State DetExt} (hp : PasRefined aag s) (hp' : PasRefined aag s')
    (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s') (label : Data) (args : List Data) {slot : CslotPtr} {cap : Cap}
    {excaps : List Cap} (hslot : aag.objAbs slot.1 = aag.subject)
    (hex : ∀ c ∈ excaps, ∃ ptr, aag.objAbs ptr.1 = aag.subject ∧ capsOfState s ptr = some c) :
    NdSimE (decodeUntypedInvocation label args slot cap excaps : SEMonad DetExt UntypedInvocation) s s' := by
  have hroot : ∀ c ∈ excaps, ∀ o r g, c = .cnodeCap o r g → aag.objAbs o = aag.subject := by
    intro c hc o r g hcg
    obtain ⟨ptr, hown, hcs⟩ := hex c hc
    subst hcg
    exact hp.cnodeCap_owned hown hcs
  unfold decodeUntypedInvocation
  refine NdSimE.bind (NdSimE.unlessE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ hm => ?_)
  have hl := (whenE_throw_ok hm).1
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun rootCap hrc => ?_)
  have hrc' : rootCap = the excaps[0]? := Except.ok.inj (Prod.mk.inj (returnOkE_mem hrc)).1
  have hrm : rootCap ∈ excaps := by
    rw [hrc']; exact the_getElem_mem excaps 0 (by omega)
  have hroot' := hroot rootCap hrm
  refine NdSimE.bind (dataToObjType_sim _) (fun newType _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.unlessE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun nodeDepth _ => ?_)
  refine NdSimE.bind ?_ (fun nodeCap hnc => ?_)
  · by_cases hd : nodeDepth = 0
    · rw [if_pos hd]; exact NdSimE.returnOk _ s s'
    · rw [if_neg hd]
      refine NdSimE.bind (lookupSlotForCnodeOp_sim aag l hp hI hA false hroot' _ _) (fun ns hns => ?_)
      exact NdSimE.liftE (xdb_getCap aag l hI hA (lookupSlotForCnodeOp_owned' hp hroot' hns).2)
  · have hco := nodeCap_owned aag hp hroot' hnc
    dsimp only
    refine NdSimE.ite (P := isCnodeCap nodeCap) (fun hcn => ?_) (fun _ => NdSimE.bind (NdSimE.throwError _ s s') (fun _ ha => by have := throwE_mem ha; simp at this))
    xnd_sub
    have horef : aag.objAbs (objRefOf nodeCap) = aag.subject := by
      cases nodeCap <;> simp [isCnodeCap] at hcn
      rename_i o r g
      exact hco o r g rfl
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun oref hor => ?_)
    obtain rfl := Except.ok.inj (Prod.mk.inj (returnOkE_mem hor)).1
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun slots hsl => ?_)
    obtain rfl := Except.ok.inj (Prod.mk.inj (returnOkE_mem hsl)).1
    refine NdSimE.bind (xdc_mapMEx _ (fun sl hsl' => ?_)) (fun _ _ => ?_)
    · obtain ⟨cref, -, rfl⟩ := List.mem_map.1 hsl'
      exact ensureEmpty_sim aag l hI hA horef
    · refine NdSimE.bind (NdSimE.liftE (NdSim.catch ?_ (fun _ _ => NdSim.pure _ s s'))) (fun _ _ => ?_)
      · exact NdSimE.bind (ensureNoChildren_sim aag hp hp' hI hslot) (fun _ _ => NdSimE.returnOk _ s s')
      refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
      refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
      refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
      refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
      refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
      refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
      refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
      try dsimp only
      cases cap
      case untypedCap dev p sz fi =>
        xnd_sub
        refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
        exact NdSimE.returnOk _ s s'
      all_goals exact NdSimE.bind (NdSimE.liftE (NdSim.fail s s')) (fun _ ha => by
        obtain ⟨a, s2, h, _⟩ := liftE_mem ha; simp [NonDet.fail] at h)

end

end Fl4Proofs.P4
