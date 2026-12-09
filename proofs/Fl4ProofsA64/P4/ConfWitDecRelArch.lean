/-
P4 (DESIGN.md §9), confidentiality **C9 witness: `decRel_of_arch` on a call that looks up an architecture cap**
(policy `gD`, `PolicyWfNI`).

`dSt o` is the family `hSS o` (the two states differ in the hidden notification `0`) with a **normal page-table cap** in the
slot the thread's cap pointer `cp0` resolves to. So the arch clause of `DecRel` is reached, and the `[S] FinalAgree` of
that cap is proved. No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfDecRelArch
import Fl4ProofsA64.P4.ConfInvFinal1
import Fl4ProofsA64.P4.ConfWitHandleInv
import Fl4ProofsA64.P4.ConfWitArchMap

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

def dArch : ArchCap := .pageTableCap pX .normalPtT none
def dCs : CnodeContents := Function.update csF [false] (some (.archObjectCap dArch))
def dSt (o : Notification) : State DetExt := updK (hSS o) 4 (.cnode 1 dCs)

theorem dSt_wf : wellFormedCnodeN 1 dCs := wf_updA _ csF_wf rfl
theorem dSt_k (o : Notification) {x : ObjRef} (h : x ≠ 4) : (dSt o).kheap x = (hSS o).kheap x := by
  show Function.update (hSS o).kheap 4 (some (.cnode 1 dCs)) x = _
  rw [Function.update_of_ne h]
theorem dSt_k1 (o : Notification) : (dSt o).kheap 1 = some (.tcb tU) := by rw [dSt_k o (by decide), hSS_k1]
theorem dSt_k4 (o : Notification) : (dSt o).kheap 4 = some (.cnode 1 dCs) := by simp [dSt, updK]

theorem dSt_refined {o : Notification} (ho : o.ntfnSc = none) : PasRefined aagWD (dSt o) :=
  PasRefined.of_setCap (hSS_refined o ho) (hSS_k4 o) (cref := [false]) (c := .archObjectCap dArch)
    (ko' := .cnode 1 dCs) ⟨rfl, rfl, by simp [dom, csF]⟩
    ⟨fun a o' h _ => by
        have : o' = pX := by
          simp [objRefsAc, archObjRefsAc, aobjRef, dArch] at h
          first | exact h | exact h.symm
        subst this; simp [wAag, gD, pX],
      fun o' h => by simp [untypedRange, dArch] at h, fun r r' rep t a h => by simp [dArch] at h,
      fun r r' h => by simp [dArch] at h, fun r r' h => by simp [dArch] at h,
      fun _ _ _ _ => by simp [wAag, gD],
      fun i h => by simp [capIrqsControlled, dArch] at h⟩

theorem dSt_rootAligned (o : Notification) : RootAlignedA (dSt o) := by
  intro hi pl ko r h _ _ _
  cases (show (none : Option ObjRef) = some pl from h)

/-- The cap pointer resolves to the architecture cap. -/
theorem dSt_lookup (o : Notification) :
    (Except.ok (.archObjectCap dArch, slotU), dSt o) ∈
      ((lookupCapAndSlot (Z := DetExt) 1 cp0 : LFMonad DetExt (Cap × CslotPtr)) (dSt o)).1 := by
  have hr : (lookupSlotForThread (Z := DetExt) 1 (dataToCptr 0)).run (dSt o) = ({(.ok (slotU, []), dSt o)}, False) := by
    rw [lookupSlotForThread_eqD (dSt_k1 o)]
    show (resolveAddressBits' (Z := DetExt) (.cnodeCap 4 1 gU, dataToCptr 0)).run (dSt o) = _
    rw [resolve_leafD (by simp [gU]) (by decide) (by decide) (by decide)]
    have : (4, (((dataToCptr 0).drop gU.length).take 1)) = slotU := by decide
    rw [this]
  have hg : getCap (Z := DetExt) slotU (dSt o) = ({(.archObjectCap dArch, dSt o)}, False) :=
    getCap_cnodeD (dSt_k4 o) dSt_wf (by simp [dCs])
  have h : (lookupCapAndSlot (Z := DetExt) 1 cp0 : LFMonad DetExt (Cap × CslotPtr)).run (dSt o) =
      ({(Except.ok (.archObjectCap dArch, slotU), dSt o)}, False) := by
    unfold lookupCapAndSlot
    rw [run_bind_okA hr]
    dsimp only
    rw [run_bind_okA (run_liftEA hg)]
    rfl
  rw [show (lookupCapAndSlot (Z := DetExt) 1 cp0 : LFMonad DetExt (Cap × CslotPtr)) (dSt o) = _ from h]
  exact Set.mem_singleton _

/-- Finality agrees on the pair: the states differ only in an object that holds no cap. -/
theorem dSt_final : FinalAgree aagWD (dSt nIdle) (dSt nAct) := by
  have e : ∀ (p : ObjRef) c a, CapAt ((dSt nIdle).kheap p) c a ↔ CapAt ((dSt nAct).kheap p) c a := fun p c a => by
    by_cases h0 : p = 0
    · subst h0
      have k : ∀ o : Notification, (dSt o).kheap 0 = some (.notification o) := fun o => by
        rw [dSt_k o (by decide), hSS_n0 o o]; simp [updK]
      rw [k, k]; simp [CapAt]
    · have : (dSt nIdle).kheap p = (dSt nAct).kheap p := by
        by_cases h4 : p = 4
        · subst h4; rw [dSt_k4, dSt_k4]
        · rw [dSt_k _ h4, dSt_k _ h4, hSS_n0 nIdle nAct]
          exact (Function.update_of_ne h0 _ _).symm
      rw [this]
  intro ptr cap _ _
  have hset : {cref | ∃ cap', ((getCap cref : SMonad DetExt Cap) (dSt nIdle)).1 = {(cap', dSt nIdle)} ∧
        genObjRefs cap ∩ genObjRefs cap' ≠ ∅} =
      {cref | ∃ cap', ((getCap cref : SMonad DetExt Cap) (dSt nAct)).1 = {(cap', dSt nAct)} ∧
        genObjRefs cap ∩ genObjRefs cap' ≠ ∅} := by
    ext ⟨p, c⟩
    simp only [Set.mem_setOf_eq, getCap_singleton_iff, e]
  unfold isFinalCap'
  rw [hset]

/-- **C9 witness**: the call looks up a normal page-table cap, `DecRel` holds by `decRel_of_arch`, and its arch clause
gives the decoder's agreement on two different `PasRefined` states. -/
theorem decRel_arch_witness :
    PolicyWfNI aagWD ∧ PasRefined aagWD (dSt nIdle) ∧ PasRefined aagWD (dSt nAct) ∧ RootAlignedA (dSt nIdle) ∧
    ReadsEquiv aagWD (dSt nIdle) (dSt nAct) ∧ AffectsEquiv aagWD ExL.lo (dSt nIdle) (dSt nAct) ∧ dSt nIdle ≠ dSt nAct ∧
    (Except.ok (.archObjectCap dArch, slotU), dSt nIdle) ∈
      ((lookupCapAndSlot (Z := DetExt) 1 cp0 : LFMonad DetExt (Cap × CslotPtr)) (dSt nIdle)).1 ∧
    DecRel aagWD 1 cp0 (dSt nIdle) (dSt nAct) ∧
    ∀ (label : Data) (args : List Data) (ci : CapRef),
      NdSimE (archDecodeInvocation label args ci slotU dArch [] : SEMonad DetExt ArchInvocation) (dSt nIdle) (dSt nAct) := by
  obtain ⟨hR, hA, -⟩ := hSS_pair nIdle nAct pair_ne
  have hR' : ReadsEquiv aagWD (dSt nIdle) (dSt nAct) := hR.write_same 4 (NonArch.cnode _ _)
  have hA' : AffectsEquiv aagWD ExL.lo (dSt nIdle) (dSt nAct) := hA.write_same 4 (NonArch.cnode _ _)
  have p0 := dSt_refined (o := nIdle) rfl
  have p1 := dSt_refined (o := nAct) rfl
  have D : DecRel aagWD 1 cp0 (dSt nIdle) (dSt nAct) := decRel_of_arch ExL.lo cp0 p0 p1 hR' hA' hSS_own
    ⟨dSt_rootAligned _, fun _ _ _ => dSt_final, fun _ _ _ _ => dSt_final⟩
  refine ⟨gD_wfNI, p0, p1, dSt_rootAligned _, hR', hA', fun h => pair_ne ?_, dSt_lookup _, D,
    fun label args ci => D.arch _ _ (dSt_lookup _) label args ci _ [] rfl (fun _ h => by simp at h)⟩
  have k : ∀ o : Notification, (dSt o).kheap 0 = some (.notification o) := fun o => by
    rw [dSt_k o (by decide), hSS_n0 o o]; simp [updK]
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  simp only [k] at this
  simpa using this

end

end Fl4ProofsA64.P4
