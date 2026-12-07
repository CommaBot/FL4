/-
P4 (DESIGN.md §9), S4 (VmFacts line), AArch64: **`VmFacts ∧ FinK` along the activation** (`fl4ActivateThread`), and
`PostSchedVm` from them. The carried invariant `I σ := VmFacts σ ∧ FinK σ` is closed under the four state changes of
`fl4ActivateThread_ivI`: a `FrameC` step (`ObjKeep`/`CapKeep.of_frameC`), a write of the same object, `restart → restart/running`
of the current thread (`FinK.setTcb`, `Unqueued.of_free`: `restart` is not queued), and a completed yield-to (`YieldStep`: one
scheduling context and the yielder's registers/link). No premises.
-/
import Fl4ProofsA64.P4.AcVmFacts
import Fl4ProofsA64.P4.AcFinInvVcpu
import Fl4ProofsA64.P4.AcVcpuFinish6

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem ObjKeep.of_frameC {σ σ' : State Z} (hf : FrameC σ σ') : ObjKeep σ σ' where
  ra := RootAlignedA.of_diff (fun x => by
    rcases hf.kheap x with e | ⟨sc, n, sc', a, b, -⟩
    · exact Or.inl e
    · exact Or.inr ⟨_, _, a, b, by simp [IsVsObj], by simp [IsVsObj]⟩) (by rw [hf.arch])
  ep p y := ⟨fun h => hf.back h (by rintro ⟨a, b, e⟩; cases e), fun h => hf.fwd h (by rintro ⟨a, b, e⟩; cases e)⟩
  ntfn p y := ⟨fun h => hf.back h (by rintro ⟨a, b, e⟩; cases e), fun h => hf.fwd h (by rintro ⟨a, b, e⟩; cases e)⟩
  reply p y := ⟨fun h => hf.back h (by rintro ⟨a, b, e⟩; cases e), fun h => hf.fwd h (by rintro ⟨a, b, e⟩; cases e)⟩
  tcb t x hx := ⟨x, hf.fwd hx (by rintro ⟨a, b, e⟩; cases e), rfl, rfl⟩

theorem FrameC.caps {σ σ' : State Z} (hf : FrameC σ σ') (sl : CslotPtr) : capsOfState σ' sl = capsOfState σ sl := by
  unfold capsOfState
  rcases hf.kheap sl.1 with e | ⟨sc, n, sc', a, b, -⟩
  · rw [e]
  · rw [a, b]; rfl

theorem FrameC.holder {σ σ' : State Z} (hf : FrameC σ σ') {p : ObjRef} (h : HolderOkA σ' p) : HolderOkA σ p := by
  rcases h with ⟨t, ht⟩ | ⟨r, cs, ht, hw⟩
  · exact Or.inl ⟨t, hf.back ht (by rintro ⟨a, b, e⟩; cases e)⟩
  · exact Or.inr ⟨r, cs, hf.back ht (by rintro ⟨a, b, e⟩; cases e), hw⟩

theorem CapKeep.of_frameC {σ σ' : State Z} (hf : FrameC σ σ') : CapKeep σ σ' :=
  fun _ _ ⟨sl, hh, hc⟩ => ⟨sl, hf.holder hh, by rw [← hf.caps]; exact hc⟩

theorem VmFacts.of_frameC {σ σ' : State Z} (h : VmFacts σ) (hf : FrameC σ σ') : VmFacts σ' where
  lr := by rw [hf.arch]; exact h.lr
  bound n x t tc hn hb ht := h.bound n x t tc (hf.back hn (by rintro ⟨a, b, e⟩; cases e)) hb
    (hf.back ht (by rintro ⟨a, b, e⟩; cases e))
  boundN p t n y hp hb hn := h.boundN p t n y (hf.back hp (by rintro ⟨a, b, e⟩; cases e)) hb
    (hf.back hn (by rintro ⟨a, b, e⟩; cases e))
  runVcpu t tc vc ht hr := by
    obtain ⟨v, hv⟩ := h.runVcpu t tc vc (hf.back ht (by rintro ⟨a, b, e⟩; cases e)) hr
    exact ⟨v, hf.fwd hv (by rintro ⟨a, b, e⟩; cases e)⟩
  frame sl p R sz dev md hh hc := h.frame sl p R sz dev md (hf.holder hh) (by rw [← hf.caps]; exact hc)

/-- The scheduling-context step of a yield: an in-place rewrite of one scheduling context keeps `FinK`. -/
theorem FinK.of_scUpd {σ σ' : State Unit} (h : FinK σ) {d : ObjRef} {y y' : SchedContext} {k : Nat}
    (hold : σ.kheap d = some (.schedContext y k)) (hk : σ'.kheap = Function.update σ.kheap d (some (.schedContext y' k)))
    (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable) : FinK σ' := by
  have bk : ∀ q ko, (∀ a b, ko ≠ .schedContext a b) → (σ'.kheap q = some ko ↔ σ.kheap q = some ko) := by
    intro q ko hn
    rw [hk]
    by_cases hx : q = d
    · subst hx; rw [Function.update_self, hold]
      exact ⟨fun e => absurd (Option.some.inj e).symm (hn _ _), fun e => absurd (Option.some.inj e).symm (hn _ _)⟩
    · rw [Function.update_of_ne hx]
  refine h.keep { ra := RootAlignedA.of_diff (fun x => ?_) ha
                  ep := fun p y => bk _ _ (by simp)
                  ntfn := fun p y => bk _ _ (by simp)
                  reply := fun p y => bk _ _ (by simp)
                  tcb := fun t x hx => ⟨x, (bk _ _ (by simp)).2 hx, rfl, rfl⟩ } ?_
  · by_cases hx : x = d
    · subst hx
      exact Or.inr ⟨_, _, hold, by rw [hk, Function.update_self], by simp [IsVsObj], by simp [IsVsObj]⟩
    · exact Or.inl (by rw [hk, Function.update_of_ne hx])
  · rintro c - ⟨sl, hh, hc⟩
    have hd : σ'.kheap sl.1 = σ.kheap sl.1 ∨ sl.1 = d := by
      by_cases hx : sl.1 = d
      · exact Or.inr hx
      · exact Or.inl (by rw [hk, Function.update_of_ne hx])
    have cp : capsOfState σ' sl = capsOfState σ sl := by
      unfold capsOfState
      rcases hd with e | e
      · rw [e]
      · rw [hk, e, Function.update_self, hold]; rfl
    refine ⟨sl, ?_, by rw [← cp]; exact hc⟩
    rcases hh with ⟨t, ht⟩ | ⟨r, cs, ht, hw⟩
    · rcases hd with e | e
      · exact Or.inl ⟨t, by rw [← e]; exact ht⟩
      · rw [e, hk, Function.update_self] at ht; cases ht
    · rcases hd with e | e
      · exact Or.inr ⟨r, cs, by rw [← e]; exact ht, hw⟩
      · rw [e, hk, Function.update_self] at ht; cases ht

/-- The carried invariant of the activation. -/
def VmFin (σ : State Unit) : Prop := VmFacts σ ∧ FinK σ

theorem VmFin.of_kheap {σ σ' : State Unit} (h : VmFin σ) (hk : σ'.kheap = σ.kheap)
    (ha : σ'.archState = σ.archState) : VmFin σ' :=
  ⟨{ lr := by rw [ha]; exact h.1.lr
     bound := by rw [BoundSym, hk]; exact h.1.bound
     boundN := by rw [hk]; exact h.1.boundN
     runVcpu := by rw [hk]; exact h.1.runVcpu
     frame := frameNoWrap_keep h.1.frame (CapKeep.of_kheap hk) }, h.2.of_kheap hk (by rw [ha])⟩

theorem VmFin.of_yield {σ σ' : State Unit} (h : VmFin σ) (hy : YieldStep σ σ') : VmFin σ' := by
  obtain ⟨ha, t, tc, sc, y, y', k, tc', ht, hsc, hk, he⟩ := hy
  have hne : t ≠ sc := fun e => by subst e; rw [ht] at hsc; cases hsc
  let σ1 : State Unit := { σ with kheap := Function.update σ.kheap sc (some (.schedContext y' k)) }
  have hcap : capOf (.schedContext y' k) = capOf (.schedContext y k) := rfl
  have c1 : VmCompat (.schedContext y k) (.schedContext y' k) :=
    VmCompat.ofOther (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have V1 : VmFacts σ1 := h.1.of_update hsc rfl c1 hcap rfl
  have K1 : FinK σ1 := h.2.of_scUpd hsc rfl rfl
  have ht1 : σ1.kheap t = some (.tcb tc) := by
    show Function.update σ.kheap sc _ t = _
    rw [Function.update_of_ne hne]; exact ht
  have hc2 : VmCompat (.tcb tc) (.tcb tc') := VmCompat.ofTcb (by rw [he]) (by rw [he])
  have hcap2 : capOf (.tcb tc') = capOf (.tcb tc) := by rw [he]; rfl
  exact ⟨V1.of_update ht1 hk hc2 hcap2 (by rw [ha]),
    (K1.setTcb ht1 hcap2 (Or.inl (by rw [he])) (Or.inl (by rw [he]))).of_kheap hk (by rw [ha])⟩

theorem VmFin.of_tcbStep {σ : State Unit} (h : VmFin σ) {p : ObjRef} {t0 t' : Tcb} (hk : σ.kheap p = some (.tcb t0))
    (hrs : t0.tcbState = .restart) (hs : t'.tcbState = .restart ∨ t'.tcbState = .running)
    (he : t' = { t0 with tcbState := t'.tcbState, tcbArch := t'.tcbArch }) :
    VmFin { σ with kheap := Function.update σ.kheap p (some (.tcb t')) } := by
  have hcap : capOf (.tcb t') = capOf (.tcb t0) := by rw [he]; rfl
  have hst : t'.tcbState = t0.tcbState ∨ Unqueued σ p := by
    rcases hs with e | e
    · exact Or.inl (e.trans hrs.symm)
    · exact Or.inr (Unqueued.of_free h.2 hk (by rw [hrs]; simp [FreeSt]))
  exact ⟨h.1.of_update hk rfl (VmCompat.ofTcb (by rw [he]) (by rw [he])) hcap rfl,
    h.2.setTcb hk hcap hst (Or.inl (by rw [he]))⟩

theorem fl4ActivateThread_vmfin (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) :
    IV aag (fun σ => PasRefined aag σ ∧ VmFin σ) (fl4ActivateThread : SMonad Unit Unit)
      (fun _ s => PasRefined aag s ∧ VmFin s) :=
  fl4ActivateThread_ivI hm hact (fun _ _ h hf => ⟨h.1.of_frameC hf, h.2.keep (ObjKeep.of_frameC hf) (CapKeep.of_frameC hf)⟩)
    (fun σ p ko h hk => h.of_kheap (Function.update_eq_self_iff.mpr hk.symm) rfl)
    (fun _ _ _ _ h hk hrs hs he => h.of_tcbStep hk hrs hs he) fun _ _ h hy => h.of_yield hy

/-- **`PostSchedVm` from the carried facts.** -/
theorem postSchedVm_of (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) {τ : State Unit}
    (hp : PasRefined aag τ) (h : VmFin τ) : PostSchedVm τ := by
  intro x hx t _ _
  obtain ⟨-, -, hv⟩ := fl4ActivateThread_vmfin hm hact τ ⟨hp, h⟩ x hx
  exact ⟨hv.2, { lr := hv.1.lr, bound := fun p t n y => hv.1.boundN p t n y, runVcpu := fun p t vc => hv.1.runVcpu p t vc }⟩

end

end Fl4ProofsA64.P4
