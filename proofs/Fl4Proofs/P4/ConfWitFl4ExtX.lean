/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, real runs of FL4 extension performs**: `performDeriveSubframe` (one frame cap inserted
into an empty CSlot) under `performDeriveSubframe_rr`, and `setTimer` under `invokeFl4Tcb_quiet_rr`, on the witness pair `xws_S 0 / 1`
(they differ in the hidden thread's priority); the post-states differ and are related.
Not covered: the decoders, the delegation equalities, `pml4Flush` (its machine operation is opaque), breakpoints and `writeFpu`
(they change nothing). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfFl4ExtX
import Fl4Proofs.P4.ConfFl4SubframeX
import Fl4Proofs.P4.ConfWitCsX
import Fl4Proofs.P4.ConfWitDeleteX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- One 4 KiB subframe into CSlot 1 of the subject's thread. -/
def xwflx_iv : Fl4SubframeInvocation := ⟨xwc_slot 0, 0x200000#64, vmReadWrite, [xwc_slot 1]⟩

theorem xwflx_subRun (q : Priority) : ∃ s' : State DetExt, ((), s') ∈ ((performDeriveSubframe xwflx_iv : SMonad DetExt Unit) (xws_S q)).1 ∧
    s'.kheap xwp_t2 = (xws_S q).kheap xwp_t2 := by
  obtain ⟨⟨u, s'⟩, h⟩ := capInsert_ex (xwc_t1h q) (.archObjectCap (.pageCap false (0x200000#64 + BitVec.ofNat 64 (0 * 4096))
      vmReadWrite .vmNoMap .x64SmallPage none)) (i := 0) (j := 1) (by decide) (by decide) rfl
    (by simp [xws_tcb, xww_tcb, defaultTcb, isUntypedCap, tcbField])
  cases u
  refine ⟨s', ?_, ?_⟩
  · unfold performDeriveSubframe
    exact ⟨((), s'), h, Set.mem_singleton _⟩
  · obtain ⟨c, s5, s6, -, hu, hs, ex⟩ := capInsert_run h
    have e : s' = ciOut s6 (xwc_slot 0) (xwc_slot 1) c _ := (Prod.mk.inj ex).2
    rw [e]
    show s6.kheap xwp_t2 = _
    rw [setCap_ne hs xwc_t2, setUC_ne hu xwc_t2]

theorem xwflx_timerRun (q : Priority) : (Except.ok [], { xws_S q with reprogramTimer := (xws_S q).reprogramTimer || true }) ∈
    ((invokeFl4Tcb (.setTimer xwp_t1 0 0) : PMonad DetExt (List Data)) (xws_S q)).1 := by
  unfold invokeFl4Tcb
  refine xwdel_le ?_
  refine ⟨(true, xws_S q), ⟨Set.mem_univ _, rfl⟩, ?_⟩
  exact ⟨((), _), Set.mem_singleton _, Set.mem_singleton _⟩

/-- **Real runs of the two performs.** -/
theorem xwflx_witness : PolicyWfNI wAagSX ∧ xwe_Joint (xws_S 0) (xws_S 1) ∧
    (∃ x y : Unit × State DetExt, x ∈ ((performDeriveSubframe xwflx_iv : SMonad DetExt Unit) (xws_S 0)).1 ∧
      y ∈ ((performDeriveSubframe xwflx_iv : SMonad DetExt Unit) (xws_S 1)).1 ∧ x.2 ≠ y.2 ∧
      ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2) ∧
    ∃ x y : Except Unit (List Data) × State DetExt, x ∈ ((invokeFl4Tcb (.setTimer xwp_t1 0 0) : PMonad DetExt (List Data)) (xws_S 0)).1 ∧
      y ∈ ((invokeFl4Tcb (.setTimer xwp_t1 0 0) : PMonad DetExt (List Data)) (xws_S 1)).1 ∧ x.2 ≠ y.2 ∧ x.1 = y.1 ∧
      ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 := by
  have J := xws_joint
  have J' := J
  obtain ⟨-, -, hI, hA, -, -, -⟩ := J'
  obtain ⟨a, ha, ka⟩ := xwflx_subRun 0
  obtain ⟨b, hb, kb⟩ := xwflx_subRun 1
  have R := performDeriveSubframe_rr hI hA (xwc_cdtLab rfl) (xwc_cdtLab rfl) xwflx_iv (xwc_read 0)
    (fun d hd => by
      obtain rfl := List.mem_singleton.mp hd
      exact ⟨xwc_read 1, (xwc_lab 0).trans (xwc_lab 1).symm⟩) _ ha _ hb
  have T := invokeFl4Tcb_quiet_rr hI hA (.setTimer xwp_t1 0 0) trivial _ (xwflx_timerRun 0) _ (xwflx_timerRun 1)
  refine ⟨xwp_wfNI, J, ⟨_, _, ha, hb, xws_ne ka kb, R.2⟩, _, _, xwflx_timerRun 0, xwflx_timerRun 1, xws_ne rfl rfl, T⟩

end

end Fl4Proofs.P4
