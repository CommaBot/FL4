/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the world of the `invokeIrqHandler` witnesses**: the world of `ConfWitTcbX` with a CNode at
the IRQ node holding a notification cap that `xwtcb_t3` also holds; the two worlds differ at the hidden thread. Refined, related and
different (`xwdi_joint`); `FinalAgree` holds on the pair; the cap is not final. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitTcbX
import Fl4Proofs.P4.ConfWitDecX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

def xwdi_cap : Cap := .notificationCap xwtcb_n4 0 ∅
def xwdi_cs (c : Cap) : CnodeContents := fun i => if i = [] then some c else none
def xwdi_h : Tcb := { xwtcb_tcb3 with tcbCtable := xwdi_cap }
def xwdi_objs (q : Priority) : List (ObjRef × KernelObject) :=
  (xww_irqN, .cnode 0 (xwdi_cs xwdi_cap)) :: (xwtcb_t3, .tcb xwdi_h) :: xwtcb_objs q
def xwdi_W (q : Priority) : State DetExt := xww_state (xwdi_objs q)

theorem xwdi_capL {p : ObjRef} (hp : wAagSX.objAbs p = ExL.lo) : xww_CapL wAagSX p xwdi_cap := by
  obtain ⟨-, -, -, -, a5⟩ := xwtcb_lo
  constructor <;> simp [xwdi_cap, objRefsAc, objRefs, untypedRange, capIrqsControlled, a5, hp]

theorem xwdi_wf (c : Cap) : wellFormedCnodeN 0 (xwdi_cs c) := by
  unfold wellFormedCnodeN
  ext x
  simp [dom, xwdi_cs, List.length_eq_zero_iff]

theorem xwdi_nodeOk {c : Cap} (h : xww_CapL wAagSX xww_irqN c) : xws_Ok xww_irqN (.cnode 0 (xwdi_cs c)) := by
  refine ⟨trivial, fun i c' e => ?_⟩
  simp only [capOf, xwdi_cs] at e
  split_ifs at e
  cases e
  exact h

theorem xwdi_hOk : xws_Ok xwtcb_t3 (.tcb xwdi_h) := by
  obtain ⟨-, -, -, a4, -⟩ := xwtcb_lo
  refine ⟨by simp [xww_ObjL, xwdi_h, xwtcb_tcb3, defaultTcb, tcbStToAuth, xwp_domLo, a4], fun i c e => ?_⟩
  have : c = xwdi_cap ∨ c = .nullCap := by
    simp only [capOf, tcbCnodeMap, Function.update_apply, xwdi_h, xwtcb_tcb3, defaultTcb] at e
    split_ifs at e <;> simp_all
  rcases this with rfl | rfl
  · exact xwdi_capL a4
  · exact xws_null _

theorem xwdi_ok {q : Priority} {p : ObjRef} {ko : KernelObject} (h : (xwdi_W q).kheap p = some ko) : xws_Ok p ko := by
  rcases List.mem_cons.mp (xww_mem (show (xwdi_objs q).lookup p = some ko from h)) with e | m
  · cases e
    exact xwdi_nodeOk (xwdi_capL (xwp_lo (by decide)))
  rcases List.mem_cons.mp m with e | m
  · cases e
    exact xwdi_hOk
  rcases List.mem_cons.mp m with e | m
  · cases e
    exact xwtcb_ok (q := q) rfl
  rcases List.mem_cons.mp m with e | m
  · cases e
    exact xwtcb_ok (q := q) rfl
  · exact xws_cleanOk (xww_objsOk q _ m)

theorem xwdi_refined (q : Priority) : PasRefined wAagSX (xwdi_W q) := xws_refined (fun _ _ h => xwdi_ok h) rfl rfl rfl

theorem xwdi_look (p : ObjRef) (h : p ≠ xwp_t2) : (xwdi_objs 0).lookup p = (xwdi_objs 1).lookup p := by
  have e := xwe_lookup 0 1 [] p h
  rw [List.append_nil, List.append_nil] at e
  simp only [xwdi_objs, xwtcb_objs, List.lookup_cons, e]

theorem xwdi_joint : xwe_Joint (xwdi_W 0) (xwdi_W 1) := by
  refine xwe_joint xwdi_look (xwdi_refined 0) (xwdi_refined 1) (fun e => ?_)
  have q : (0 : Priority) ≠ 1 := by decide
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  exact q (congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e)

/-- Two states whose heaps agree off the hidden thread, which holds the two worlds' TCBs there, agree on finality. -/
theorem xwdi_finalOf {s t : State DetExt} (look : ∀ p, p ≠ xwp_t2 → s.kheap p = t.kheap p)
    (ks : s.kheap xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 0)))
    (kt : t.kheap xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 1))) : FinalAgree wAagSX s t := fun _ c _ _ => by
  have same : ∀ (cref : CslotPtr) (c : Cap), ((getCap cref : SMonad DetExt Cap) s).1 = {(c, s)} ↔
      ((getCap cref : SMonad DetExt Cap) t).1 = {(c, t)} := fun cref c => by
    obtain ⟨p, i⟩ := cref
    by_cases h : p = xwp_t2
    · subst h
      have m : tcbCnodeMap (xww_tcb xwp_hiD xwp_n2 xwp_s2 0) = tcbCnodeMap (xww_tcb xwp_hiD xwp_n2 xwp_s2 1) := rfl
      rw [xwd_getCapTcb ks, xwd_getCapTcb kt, ← m]
      cases tcbCnodeMap (xww_tcb xwp_hiD xwp_n2 xwp_s2 0) i with
      | none => exact ⟨fun e => (Set.singleton_ne_empty _ e.symm).elim, fun e => (Set.singleton_ne_empty _ e.symm).elim⟩
      | some c' =>
        have one : ∀ σ : State DetExt, ((NonDet.assertOpt (some c') : SMonad DetExt Cap) σ).1 = {(c, σ)} ↔ c' = c := fun σ =>
          ⟨fun e => (Prod.mk.inj (Set.singleton_eq_singleton_iff.mp e)).1, fun e => by subst e; rfl⟩
        rw [one, one]
    · obtain ⟨-, fw, bw, -⟩ := NdSim.ofGetCap (s := s) (s' := t) (p, i) (look p h)
      constructor
      · intro e
        refine Set.eq_singleton_iff_unique_mem.mpr ⟨(fw (c, s) (by rw [e]; rfl)).2, fun x hx => ?_⟩
        obtain ⟨h1, h2⟩ := bw x hx
        rw [e] at h2
        exact Prod.ext (Prod.mk.inj h2).1 h1
      · intro e
        refine Set.eq_singleton_iff_unique_mem.mpr ⟨(bw (c, t) (by rw [e]; rfl)).2, fun x hx => ?_⟩
        obtain ⟨h1, h2⟩ := fw x hx
        rw [e] at h2
        exact Prod.ext (Prod.mk.inj h2).1 h1
  unfold isFinalCap'
  simp only [same]

theorem xwdi_final : FinalAgree wAagSX (xwdi_W 0) (xwdi_W 1) := xwdi_finalOf xwdi_look rfl rfl

theorem xwdi_kN (q : Priority) : (xwdi_W q).kheap xww_irqN = some (.cnode 0 (xwdi_cs xwdi_cap)) := rfl

theorem xwdi_getN (q : Priority) :
    (getCap (xww_irqN, []) : SMonad DetExt Cap) (xwdi_W q) = ({(xwdi_cap, xwdi_W q)}, False) := by
  have g : (getObject xww_irqN : SMonad DetExt KernelObject) (xwdi_W q) = ({(.cnode 0 (xwdi_cs xwdi_cap), xwdi_W q)}, False) := by
    unfold getObject NonDet.getsThe readObject
    rw [xwdi_kN]; rfl
  have c : (NonDet.assertOpt (xwdi_cs xwdi_cap []) : SMonad DetExt Cap) (xwdi_W q) = ({(xwdi_cap, xwdi_W q)}, False) := rfl
  unfold getCap
  show (getObject xww_irqN >>= _) (xwdi_W q) = _
  rw [nd_bind_one g]
  dsimp only
  have a : (NonDet.assert (wellFormedCnodeN 0 (xwdi_cs xwdi_cap)) : SMonad DetExt Unit) (xwdi_W q) = ({((), xwdi_W q)}, False) := by
    simp [NonDet.assert, xwdi_wf, NonDet.pure]
  show (NonDet.assert (wellFormedCnodeN 0 (xwdi_cs xwdi_cap)) >>= fun _ => _) (xwdi_W q) = _
  rw [nd_bind_one a, nd_pure_bind']
  exact c

theorem xwdi_notFinal (q : Priority) : ¬ isFinalCap' xwdi_cap (xwdi_W q) := fun ⟨cref, h⟩ => by
  have refs : genObjRefs xwdi_cap ∩ genObjRefs xwdi_cap ≠ ∅ := by
    rw [Set.inter_self]
    exact Set.nonempty_iff_ne_empty.mp ⟨GenObjRef.objRef xwtcb_n4, by simp [genObjRefs, xwdi_cap, objRefs]⟩
  have a : (xww_irqN, ([] : CnodeIndex)) ∈ ({cref} : Set CslotPtr) := h ▸ ⟨xwdi_cap, by rw [xwdi_getN], refs⟩
  have k : (xwdi_W q).kheap xwtcb_t3 = some (.tcb xwdi_h) := rfl
  have g : ((getCap (xwtcb_t3, tcbCnodeIndex 0) : SMonad DetExt Cap) (xwdi_W q)).1 = {(xwdi_cap, xwdi_W q)} := by
    rw [xwd_getCapTcb k, show tcbCnodeMap xwdi_h (tcbCnodeIndex 0) = some xwdi_cap from
      tcbCnodeMap_field xwdi_h (by decide : 0 < 6)]
    rfl
  have b : (xwtcb_t3, tcbCnodeIndex 0) ∈ ({cref} : Set CslotPtr) := h ▸ ⟨xwdi_cap, g, refs⟩
  have e := (Set.mem_singleton_iff.mp a).trans (Set.mem_singleton_iff.mp b).symm
  exact absurd (congrArg Prod.fst e) (show xww_irqN ≠ xwtcb_t3 by decide)

end

end Fl4Proofs.P4
