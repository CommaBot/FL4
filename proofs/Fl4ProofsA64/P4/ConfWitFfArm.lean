/-
P4 (DESIGN.md §9), confidentiality **C4 witness W3: the final-cap arms of `fastFinalise` (`FfArm`) at `DetExt`**.

`ffArm_of` turns the unary premises `FfCtx` into `FfArm`. Here the premises hold on the embedded pair `emb (vS o)`, where `vS o` is `uS o` with the scheduler action fixed to `resumeCurThread`
(`SwOk` needs a known action: that of `exS` is an arbitrary choice). Scope, honestly:
* the **endpoint arm** is witnessed on the *idle* endpoint `2`, so its queue is **empty** and `CaInv` is the trivial one (`SwOk`, `TcbOk`, `Nodup []`);
* the **notification arm** is vacuous on this family (no notification cap in any slot);
* the **reply arm** is deferred: `WitObj` forbids Reply caps in CNodes (`noRc`).
No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitDeleteOut
import Fl4ProofsA64.P4.ConfInvFfArm
import Fl4ProofsA64.P4.ConfWitTcbPerf

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

/-- Every witness state is `PasRefined` for the full-`PolicyWfNI` policy `gD` (`wit_refined` for `gF`). -/
theorem wit_refinedD {σ : State Unit} (S : WitSt σ) : PasRefined (wAag gD ExL.lo) σ := by
  have lab : ∀ x : ObjRef, x ≠ 0 → (wAag gD ExL.lo).objAbs x = ExL.lo := fun x hx => if_neg hx
  refine pasRefined_wit _ S (gD_wfNI.wfAll ExL.lo (Or.inl ⟨1, by simp [wAag]⟩)) (fun i => ?_) (fun p hp => ?_) (fun _ _ _ => False) (fun x y a hx hy _ => ?_)
    (fun _ _ _ _ _ _ _ => not_false) (fun _ _ _ _ _ _ _ => not_false) (fun _ _ _ _ _ _ _ => not_false) (fun _ _ hx => by first | (simp [wAag, gD]; exact hx) | simp [wAag, gD, hx]) (fun _ _ _ _ _ _ => not_false) (fun _ _ _ _ _ _ _ => not_false) (fun _ _ _ _ _ => not_false)
    (fun _ _ _ _ => not_false) (fun _ _ _ _ _ _ _ _ _ _ => not_false) (fun t x ep r pl hk hst => by
      have w := S.tcb t x hk
      rw [lab t w.1, lab r (w.2.rr ep r pl hst)])
  · show (wAag gD ExL.lo).objAbs 100 = ExL.lo; exact lab 100 (by decide)
  · show (wAag gD ExL.lo).objAbs p ∈ ({ExL.lo} : Set ExL)
    rw [lab p hp]; rfl
  · first | exact ⟨lab x hx, lab y hy⟩ | exact (lab x hx).trans (lab y hy).symm | exact (lab y hy).trans (lab x hx).symm

/-- `uS o` with a known scheduler action. -/
def vS (o : Notification) : State Unit := { uS o with schedulerAction := .resumeCurThread }

theorem vS_kheap (o : Notification) (x : ObjRef) : (vS o).kheap x = uK o x := rfl

theorem vS_witSt {o : Notification} (h : o.ntfnSc = none) : WitSt (vS o) :=
  ⟨(uS_witSt h).cdt, (uS_witSt h).irq, (uS_witSt h).asid, (uS_witSt h).shape⟩

theorem vS_n0 (o o' : Notification) : vS o' = updK (vS o) 0 (.notification o') := by
  have hk : uK o' = Function.update (uK o) 0 (some (.notification o')) := by
    funext x
    simp only [uK, Function.update_apply]
    split_ifs <;> simp_all
  have e : vS o' = { vS o with kheap := uK o' } := rfl
  rw [e, hk]
  rfl

theorem vS_pair (o o' : Notification) (hne : o ≠ o') :
    ReadsEquiv (wAag gD ExL.lo) (vS o) (vS o') ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo (vS o) (vS o') ∧ vS o ≠ vS o' := by
  rw [vS_n0 o o, vS_n0 o o']
  refine ⟨?_, ?_, fun h => hne ?_⟩
  · exact (ReadsEquiv.refl (wAag gD ExL.lo) (vS o)).write_unobs (NonArch.notification o) (NonArch.notification o') gD_hidden
  · have h2 : AffectsEquiv (wAag gD ExL.lo) ExL.lo (vS o) (vS o) := fun _ => StatesEquivForLabels.refl _ _ _
    exact h2.write_unobs (NonArch.notification o) (NonArch.notification o') fun h => gD_hidden h.2
  · have := congrArg (fun σ : State Unit => σ.kheap 0) h
    simp [updK, vS_kheap, uK] at this
    exact this

theorem vSD_swOk {L : Type} (aag : PASA L) (o : Notification) : SwOk aag (emb (vS o)) := by
  intro p hp
  have e : (emb (vS o)).schedulerAction = .resumeCurThread := rfl
  rw [e] at hp; cases hp


theorem tcbMap_cases {x : Tcb} (w : WitTcb x) {i : CnodeIndex} {cap : Cap} (h : tcbCnodeMap x i = some cap) :
    cap = .nullCap ∨ cap = x.tcbIpcframe ∨ cap = x.tcbCtable := by
  unfold tcbCnodeMap at h
  simp only [Function.update_apply] at h
  split_ifs at h <;> first
    | (obtain rfl := Option.some.inj h; first | exact Or.inl w.c2 | exact Or.inr (Or.inl rfl) | exact Or.inl w.c4 | exact Or.inl w.c5 | exact Or.inl w.c6 | exact Or.inl w.c7 | exact Or.inr (Or.inr rfl))
    | simp at h

theorem gen_empty {c : Cap} (h : c = .nullCap ∨ c = frS ∨ c = frR ∨ c = .cnodeCap 4 1 gU) : genObjRefs capU ∩ genObjRefs c = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro g ⟨h1, h2⟩
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [genObjRefs, capU, frS, frR, objRefs, capIrqs, archGenRefs, capIrqOpt, archCapSetMap, archGenObjRefs, aobjRef] at h1 h2 <;> (subst h1; simp [ArchCap.acapObj] at h2)


theorem vSD_tcbOk {L : Type} (aag : PASA L) (o : Notification) : TcbOk aag (emb (vS o)) := by
  intro p x sc hk hx
  change (vS o).kheap p = some (.tcb x) at hk
  rw [vS_kheap] at hk
  unfold uK at hk
  split_ifs at hk <;> first
    | (cases hk; simp [tU, tW, tcbF, defaultTcb, setReg, setRegUc] at hx)
    | (exfalso; cases hk)

/-- The caps of the family: the endpoint cap in `slotU`, or one that names no endpoint. -/
theorem vS_capOf {o : Notification} {p : ObjRef} {c : CnodeIndex} {cap : Cap} {ko : KernelObject} (hk : (vS o).kheap p = some ko) (h : capOf ko c = some cap) :
    (p = 4 ∧ c = [false] ∧ cap = capU) ∨ cap = .nullCap ∨ cap = frS ∨ cap = frR ∨ cap = .cnodeCap 4 1 gU := by
  rw [vS_kheap] at hk
  unfold uK at hk
  split_ifs at hk with h0 h1 h2 h4 h5 h6 h7 <;> try (cases hk; simp [capOf] at h; done)
  · cases hk
    rcases tcbMap_cases tU_wit h with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · cases hk
    change csF c = some cap at h
    unfold csF at h
    split_ifs at h with hc hc'
    · cases h; exact Or.inl ⟨h4, hc, rfl⟩
    · cases h; exact Or.inr (Or.inl rfl)
  · cases hk
    rcases tcbMap_cases (wTcb frR_wit) h with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inl rfl)

theorem vSD_caps {o : Notification} {q : CslotPtr} {c : Cap} (h : capsOfState (emb (vS o)) q = some c) :
    (q = slotU ∧ c = capU) ∨ c = .nullCap ∨ c = frS ∨ c = frR ∨ c = .cnodeCap 4 1 gU := by
  obtain ⟨p, i⟩ := q
  unfold capsOfState at h
  cases hk : (emb (vS o)).kheap p with
  | none => rw [hk] at h; cases h
  | some ko =>
    rw [hk] at h
    rcases vS_capOf hk h with ⟨h1, h2, h3⟩ | e
    · exact Or.inl ⟨by have h2' : i = [false] := h2; simp [slotU, h1, h2'], h3⟩
    · exact Or.inr e

theorem vSD_final (o : Notification) : isFinalCap' capU (emb (vS o)) := by
  refine ⟨slotU, Set.ext fun cref => ⟨fun ⟨cap', hg, hne⟩ => ?_, fun h => ?_⟩⟩
  · obtain ⟨p, c⟩ := cref
    have hca : CapAt ((vS o).kheap p) c cap' := (getCap_singleton_iff (σ := emb (vS o))).1 hg
    refine Set.mem_singleton_iff.2 ?_
    have hc : capsOfState (emb (vS o)) (p, c) = some cap' := by
      unfold capsOfState
      rcases hca with ⟨sz, cs, e, -, h⟩ | ⟨x, e, h⟩
      · change (match (vS o).kheap p with | some ko => capOf ko c | none => none) = _
        rw [e]; exact h
      · change (match (vS o).kheap p with | some ko => capOf ko c | none => none) = _
        rw [e]; exact h
    rcases vSD_caps hc with ⟨h1, -⟩ | e | e | e | e
    · exact h1
    all_goals
      exfalso; apply hne; apply gen_empty
      first | exact Or.inl e | exact Or.inr (Or.inl e) | exact Or.inr (Or.inr (Or.inl e)) | exact Or.inr (Or.inr (Or.inr e))
  · rw [Set.mem_singleton_iff] at h
    subst h
    refine ⟨capU, (getCap_singleton_iff (σ := emb (vS o))).2 (Or.inl ⟨1, csF, ?_, csF_wf, ?_⟩), ?_⟩
    · show uK o 4 = _
      simp [uK]
    · simp [csF, capU]
    · exact Set.nonempty_iff_ne_empty.1 ⟨.objRef 2, by simp [genObjRefs, capU, objRefs]⟩


theorem vSD_slot_cap (o : Notification) : capsOfState (emb (vS o)) slotU = some capU := by
  unfold capsOfState slotU capU
  simp [emb_kheap, vS_kheap, uK, csF, capOf]

theorem vSD_fastFinalise (o : Notification) :
    ∀ x ∈ ((fastFinalise capU true : SMonad DetExt Unit) (emb (vS o))).1, x = ((), emb (vS o)) := by
  intro x hx
  unfold capU fastFinalise at hx
  simp only [NonDet.when, if_true] at hx
  unfold cancelAllIpc at hx
  have hk : (emb (vS o)).kheap 2 = some (.endpoint .idleEP) := by
    change uK o 2 = _
    simp [uK]
  obtain ⟨y, hy, h⟩ := bind_mem hx
  rw [getEndpoint_eq hk] at hy
  have e : y = (Endpoint.idleEP, emb (vS o)) := Set.mem_singleton_iff.mp hy
  subst e
  exact pure_mem h

theorem vSD_fastFinalise_ne (o : Notification) :
    ((), emb (vS o)) ∈ ((fastFinalise capU true : SMonad DetExt Unit) (emb (vS o))).1 := by
  unfold capU fastFinalise
  simp only [NonDet.when, if_true]
  unfold cancelAllIpc
  have hk : (emb (vS o)).kheap 2 = some (.endpoint .idleEP) := by
    change uK o 2 = _
    simp [uK]
  exact ⟨(Endpoint.idleEP, emb (vS o)), by rw [getEndpoint_eq hk]; exact Set.mem_singleton _, Set.mem_singleton _⟩

/-- The premise carrier: the embedded `vS o`. -/
def KW (σ : State DetExt) : Prop := ∃ o : Notification, σ = emb (vS o)

/-- **`FfCtx` holds on the witness family** (endpoint arm: idle endpoint, empty queue; notification and reply arms: no such cap in any slot). -/
theorem ffCtx_vS : FfCtx (wAag gD ExL.lo) KW where
  ep := by
    rintro σ ⟨o, rfl⟩ q r b g h -
    rcases vSD_caps h with ⟨-, e⟩ | e | e | e | e <;> simp [capU, frS, frR] at e
    obtain ⟨rfl, rfl, -⟩ := e
    refine ⟨canRead_of_owned (lo_owned (by decide)), .idleEP, ?_, vSD_swOk _ o, vSD_tcbOk _ o, List.nodup_nil, ?_⟩
    · change uK o 2 = _
      simp [uK]
    · intro u hu
      change u ∈ ([] : List ObjRef) at hu
      cases hu
  ntfn := by
    rintro σ ⟨o, rfl⟩ q n b rs h -
    rcases vSD_caps h with ⟨-, e⟩ | e | e | e | e <;> simp [capU, frS, frR] at e
  reply := by
    rintro σ ⟨o, rfl⟩ q r rs h -
    rcases vSD_caps h with ⟨-, e⟩ | e | e | e | e <;> simp [capU, frS, frR] at e

/-- **W3 at `DetExt`, the endpoint arm of `FfArm`**: in two runs that differ in the hidden notification `0`, `fastFinalise` of the final endpoint cap has an outcome in each (the endpoint is idle, the queue is empty),
`ffArm_of` gives `ReadsEquiv` / `AffectsEquiv`, both outcomes are `PasRefined`, and they differ. -/
theorem ffEp_fullOutcome (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PasRefined (wAag gD ExL.lo) (emb (vS o)) ∧ PasRefined (wAag gD ExL.lo) (emb (vS o')) ∧
    ReadsEquiv (wAag gD ExL.lo) (emb (vS o)) (emb (vS o')) ∧ emb (vS o) ≠ emb (vS o') ∧
    ∃ x y, x ∈ ((fastFinalise capU true : SMonad DetExt Unit) (emb (vS o))).1 ∧ y ∈ ((fastFinalise capU true : SMonad DetExt Unit) (emb (vS o'))).1 ∧
      PasRefined (wAag gD ExL.lo) x.2 ∧ PasRefined (wAag gD ExL.lo) y.2 ∧
      ReadsEquiv (wAag gD ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨hI, hA, hn⟩ := vS_pair o o' hne
  have hp : PasRefined (wAag gD ExL.lo) (emb (vS o)) := pasRefined_emb.2 (wit_refinedD (vS_witSt ho))
  have hp' : PasRefined (wAag gD ExL.lo) (emb (vS o')) := pasRefined_emb.2 (wit_refinedD (vS_witSt ho'))
  have hI' := ReadsEquiv.emb hI
  have hA' := AffectsEquiv.emb hA
  have hne' : emb (vS o) ≠ emb (vS o') := fun h => hn (emb_injective h)
  have key := ffArm_of (l := ExL.lo) ffCtx_vS (emb (vS o)) (emb (vS o')) capU slotU hI' hA' hp hp' ⟨o, rfl⟩ ⟨o', rfl⟩
    (canRead_of_owned (lo_owned (by decide))) (vSD_slot_cap o) (vSD_final o)
  exact ⟨hp, hp', hI', hne', ((), emb (vS o)), ((), emb (vS o')), vSD_fastFinalise_ne o, vSD_fastFinalise_ne o', hp, hp',
    (key _ (vSD_fastFinalise_ne o) _ (vSD_fastFinalise_ne o')).1, (key _ (vSD_fastFinalise_ne o) _ (vSD_fastFinalise_ne o')).2, hne'⟩

end

end Fl4ProofsA64.P4
