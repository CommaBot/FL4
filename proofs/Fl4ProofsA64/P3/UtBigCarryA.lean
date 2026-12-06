/-
P3 (aarch64, A64-P3 Stage 5, line prst, Part B): **what a completed chunk loop carries**.

* `DelBudA` (the current SC's head ready and, with consumed time, still sufficient) is kept by a CNode write
  (`delBud_cnStepA`) and by an `Ok` preemption point (`delBud_ppA`: no clock tick, or a tick whose sufficiency check
  passed).
* `utBig_ppA`: the preemption point's loop hook with the timing facts, the frame (`UtPreKeepA`) and `DelBudA` carried
  on the `Ok` exit.
* `utBig_budA`: `DelBudA` after `delete_objects`, from the syscall-entry record.
* `BodyOKA.utKeepCur`: `BodyOKA` across the creation (`UtKeepCurA`).

Named premises: [P] `hnd`, `hNow`, `hag` (FL4's minimum budget is the spec's). New theorems only.
-/
import Fl4ProofsA64.P3.UtPreCarryA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

theorem delBud_cnStepA {σ σ' : State Unit} (B : DelBudA σ) (H : UtCnStepA σ σ') : DelBudA σ' := by
  intro y n hk hg
  have hk0 : σ.kheap σ.curSc = some (.schedContext y n) := by
    rw [← H.csc]; exact H.back hk (fun _ _ e => by cases e)
  rw [H.csc] at hg
  obtain ⟨r, o⟩ := B y n hk0 hg
  refine ⟨fun z j hz => ?_, fun hpos z j hz ha => ?_⟩
  · rw [hk] at hz
    obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
    rw [H.cons, H.time]
    exact r y n hk0
  · rw [hk] at hz
    obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
    rw [H.cons] at hpos ⊢
    rw [H.time]
    exact o hpos y n hk0 (fun h => ha (by rw [H.csc]; exact h))

/-- **An `Ok` preemption point keeps `DelBudA`** (module docstring). -/
theorem delBud_ppA {σ σ' : State Unit} (B : DelBudA σ) (hnd : numDomains = 1)
    (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hmono : σ.curTime ≤ rawNextA σ.machineState) (hag : fl4MinBudget = MIN_BUDGET)
    (h : (Except.ok (), σ') ∈ ((preemptionPoint (Z := Unit)).run σ).1) : DelBudA σ' := by
  rcases preemptionPoint_casesA hnd hNow h with ⟨-, e⟩ | ⟨t, F⟩
  · rw [e]; exact B
  obtain ⟨w, i, hw, ha, hsuf⟩ := (F rfl).sc
  have hw0 : σ.kheap σ.curSc = some (.schedContext w i) := by rw [← t.kheap, ← t.csc]; exact hw
  have ready : OffReadyA σ' := fun z j hz => by
    rw [t.kheap, t.csc] at hz
    exact t.offReady hmono (fun v k hv => (B w i hw0 (Or.inr ha)).1 v k hv) hz
  intro y n hk _
  refine ⟨ready, fun _ z j hz _ => ?_⟩
  rw [hw] at hz
  obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
  have hr := ready w i hw
  have hlt := σ'.curTime.isLt
  have e : ((refillHd w).rTime + σ'.consumedTime).toNat = (refillHd w).rTime.toNat + σ'.consumedTime.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by rw [hag]; exact hsuf, ?_, ?_⟩
  · unfold refillReady'
    rw [decide_eq_true_eq, BitVec.le_def, e]; exact hr
  · unfold refillReady refillReady'
    have e0 : ((refillHd w).rTime + 0).toNat = (refillHd w).rTime.toNat := by simp
    rw [decide_eq_true_eq, BitVec.le_def, e0]; omega

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **The preemption point's hook for a chunk loop that completes** (module docstring). -/
theorem utBig_ppA {OS : Set U64} {R Rp : S → A → State Unit → Prop} {Clock : A → MachineState → Prop}
    {σ0 : State Unit} (hnd : numDomains = 1)
    (hNow : ∀ σ : State Unit, fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hag : fl4MinBudget = MIN_BUDGET)
    (h : PPHypUtA st ar OS (fun s a σ => R s a σ ∧ UtPpTimeA Clock a σ) (fun s a σ => R s a σ ∧ UtPpTimeA Clock a σ))
    (hRp : ∀ s a σ, R s a σ → Rp s a σ) :
    PPHypUtA st ar OS (fun s a σ => R s a σ ∧ (UtPpTimeA Clock a σ ∧ UtPreKeepA σ0 σ ∧ DelBudA σ)) Rp := by
  rintro s a σ ⟨hR, hT, hK, hB⟩
  refine WP.spec_mono (h s a σ ⟨hR, hT⟩) ?_
  rintro r ⟨hc, σ', g⟩
  refine ⟨hc, σ', ?_⟩
  rcases g with ⟨e, mem, hR', hT'⟩ | ⟨e, mem, hR', -⟩
  · exact Or.inl ⟨e, mem, hR', hT', hK.ppStep hnd (hNow σ) mem,
      delBud_ppA hB hnd (hNow σ) (BitVec.le_trans hT.valid hT.cs) hag mem⟩
  · exact Or.inr ⟨e, mem, hRp _ _ _ hR'⟩

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σd : State Unit} {m : McState}

/-- **`DelBudA` at a state that keeps the frame and the time of the restarted entry state.** -/
theorem utBig_budA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x))
    (K : UtPreKeepA (stUpdA σ σ.curThread x .restart) σd) (htime : σd.curTime = σ.curTime)
    (hcons : σd.consumedTime = σ.consumedTime) : DelBudA σd := by
  obtain ⟨y0, k0, hy0⟩ := J.curInv.sc
  have ne : σ.curSc ≠ σ.curThread := fun e => by rw [e, hk] at hy0; cases hy0
  have ecsc : σd.curSc = σ.curSc := K.csc
  have hd : σd.kheap σ.curSc = some (.schedContext y0 k0) :=
    K.sc y0 k0 (show (stUpdA σ σ.curThread x .restart).kheap σ.curSc = _ by
      simp only [stUpdA, setObjA, Function.update_of_ne ne]; exact hy0)
  intro y n hy _
  rw [ecsc, hd] at hy
  obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hy)
  refine ⟨fun z j hz => ?_, fun hpos z j hz ha => ?_⟩
  · rw [ecsc, hd] at hz
    obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
    rw [hcons, htime]
    exact J.offReady y0 k0 hy0
  · rw [ecsc, hd] at hz
    obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
    rw [hcons] at hpos ⊢
    rw [htime]
    exact J.offOK hpos y0 k0 hy0 (fun h => ha (by rw [ecsc]; exact h))

end

/-- **`BodyOKA` across the creation** after a reset (module docstring). -/
theorem Sched.BodyOKA.utKeepCur {σ σ' : State Unit} {m : McState} (B : Sched.BodyOKA σ m) (K : UtKeepCurA σ σ')
    (hns : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (hsc : ∃ y k, σ.kheap σ.curSc = some (.schedContext y k)) (ht : ∃ x, σ.kheap σ.curThread = some (.tcb x)) :
    Sched.BodyOKA σ' m := by
  obtain ⟨y0, k0, hy0⟩ := hsc
  obtain ⟨x0, hx0⟩ := ht
  have hsc' : σ'.kheap σ.curSc = some (.schedContext y0 k0) := K.sc y0 k0 hy0
  have ht' : σ'.kheap σ.curThread = some (.tcb x0) := K.tcb x0 hx0
  have hy : ∀ y k, σ'.kheap σ'.curSc = some (.schedContext y k) → σ.kheap σ.curSc = some (.schedContext y k) :=
    fun y k h => by
      rw [K.glob.csc, hsc'] at h
      rw [hy0]; exact h
  have hg : ∀ y : SchedContext, (σ'.curSc = idleScPtr ∨ scActive y = true) → (σ.curSc = idleScPtr ∨ scActive y = true) :=
    fun y h => by rwa [K.glob.csc] at h
  refine { validTime := ?_, budget := fun y k hk g c => ?_, ctAct := fun h x hx => ?_, sw := fun u e => ?_,
           scNotIdle := fun h => ?_, owner := fun y k hk a ne c o ho => ?_ }
  · have := B.validTime
    unfold ValidMachineTimeA at this ⊢
    rw [K.glob.time, K.last]; exact this
  · rw [K.glob.cons, K.glob.act] at c
    obtain ⟨r, o⟩ := B.budget y k (hy y k hk) (hg y g) c
    refine ⟨fun z j hz => ?_, fun hpos z j hz ha => ?_⟩
    · rw [K.glob.cons, K.glob.time]; exact r z j (hy z j hz)
    · rw [K.glob.cons] at hpos ⊢
      rw [K.glob.time]
      exact o hpos z j (hy z j hz) (fun h => ha (by rw [K.glob.csc]; exact h))
  · rw [K.glob.cur, ht'] at hx
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
    exact B.ctAct (by rw [← K.glob.act]; exact h) x0 hx0
  · rw [K.glob.act] at e; exact absurd e (hns u)
  · rw [K.glob.csc] at h ⊢; exact B.scNotIdle h
  · rw [K.glob.rls]
    rw [K.glob.csc] at ne
    rw [K.glob.cons] at c
    exact B.owner y k (hy y k hk) a ne c o ho

end

end Fl4ProofsA64.P3
