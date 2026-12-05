/-
P3 (aarch64, A64-P3 Stage 5, line prst): **the body facts at a preempted reset's exit**: `Sched.BodyPPA` at the grown
view and `PreExitA`, from the syscall-entry record, the spec frame (`UtPreKeepA`) from the restarted state, and the
preemption point's timing facts (`UtPpTimeA`).

No named premise besides [J] `JSyscallA`. New theorems only.
-/
import Fl4ProofsA64.P3.UtPreCarryA
import Fl4ProofsA64.P3.Stage3DispBaseA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σ3 : State Unit} {m m' : McState}

/-- **`BodyPPA` and `PreExitA` at a preempted reset's exit** (module docstring). -/
theorem utPre_exitA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x))
    (K : UtPreKeepA (stUpdA σ σ.curThread x .restart) σ3)
    {Clock : A → MachineState → Prop} {a3 : A} (T : UtPpTimeA Clock a3 σ3) (hg : McGrowA m m') :
    Sched.BodyPPA σ3 m' ∧ PreExitA σ3 := by
  set σ2 := stUpdA σ σ.curThread x .restart with hσ2
  obtain ⟨t, hkt, htsc, -⟩ := J.curInv.tcb
  obtain rfl : t = x := KernelObject.tcb.inj (Option.some.inj (hkt.symm.trans hk))
  obtain ⟨y0, k0, hy0⟩ := J.curInv.sc
  have ne : σ.curSc ≠ σ.curThread := fun e => by rw [e, hk] at hy0; cases hy0
  have ecur : σ3.curThread = σ.curThread := K.cur
  have ecsc : σ3.curSc = σ.curSc := K.csc
  have eact : σ3.schedulerAction = .resumeCurThread := K.act.trans J.act
  have erq : σ3.readyQueues = σ.readyQueues := K.rq
  have erls : σ3.releaseQueue = σ.releaseQueue := K.rls
  have h3t : σ3.kheap σ.curThread = some (.tcb { t with tcbState := .restart }) :=
    K.tcb _ (show σ2.kheap σ.curThread = _ by simp [hσ2, stUpdA, setObjA])
  have h3sc : σ3.kheap σ.curSc = some (.schedContext y0 k0) :=
    K.sc y0 k0 (show σ2.kheap σ.curSc = _ by simp only [hσ2, stUpdA, setObjA, Function.update_of_ne ne]; exact hy0)
  have htcb : ∀ x', σ3.kheap σ3.curThread = some (.tcb x') → x' = { t with tcbState := .restart } := fun x' h => by
    rw [ecur, h3t] at h
    exact (KernelObject.tcb.inj (Option.some.inj h)).symm
  -- the thread bound to the current SC is the current thread
  obtain ⟨z, j, hz, hzt⟩ := J.sr.inv.back _ _ _ hk htsc
  have hy0t : y0.scTcb = some σ.curThread := by
    rw [hy0] at hz
    obtain ⟨h1, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
    rw [h1]; exact hzt
  have hbound : ∀ y k o, σ3.kheap σ3.curSc = some (.schedContext y k) → y.scTcb = some o → o = σ.curThread :=
    fun y k o h ho => by
      rw [ecsc, h3sc] at h
      obtain ⟨h1, -⟩ := KernelObject.schedContext.inj (Option.some.inj h)
      rw [← h1, hy0t] at ho
      exact (Option.some.inj ho).symm
  have howner : ∀ y k, σ3.kheap σ3.curSc = some (.schedContext y k) → ∀ o, y.scTcb = some o →
      o ∉ σ3.releaseQueue := fun y k h o ho => by
    rw [hbound y k o h ho, erls]; exact J.curInv.notRel
  have noSw : ∀ u, σ3.schedulerAction ≠ .switchThread u := fun u h => by rw [eact] at h; cases h
  constructor
  · refine { validTime := T.valid, ready := fun _ _ _ _ _ => T.off, ctAct := fun _ x' h => ?_,
             sw := fun u h => absurd h (noSw u), scNotIdle := fun h => ?_,
             owner := fun y k h _ _ _ o ho => howner y k h o ho }
    · rw [htcb x' h]; exact Or.inr (Or.inl rfl)
    · rw [ecsc] at h ⊢
      obtain ⟨h1, h2⟩ := J.curScNotIdle h
      exact ⟨h1, fun c hc => by rw [hg.idleSc]; exact h2 c hc⟩
  · refine ⟨noSw, fun d p => by rw [ecur, erq]; exact J.sinv.ctQ J.act d p, fun x' h => ?_,
      by rw [ecur, erls]; exact J.curInv.notRel, fun _ x' h => by rw [htcb x' h]; rfl,
      fun y k h _ _ o ho => howner y k h o ho, fun y k o x' h ho hx => ?_⟩
    · rw [htcb x' h, ecsc]; exact Or.inr htsc
    · have eo := hbound y k o h ho
      rw [eo, ← ecur] at hx
      refine Or.inl ⟨eo.trans ecur.symm, ?_⟩
      rw [htcb x' hx]; rfl

end

end

end Fl4ProofsA64.P3
