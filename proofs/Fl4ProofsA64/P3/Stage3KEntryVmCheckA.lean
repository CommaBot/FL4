/-
P3 (aarch64, A64 P6 guest-A, E1): **the guest-resume `finish`'s `vcpu::check`: the entry record after a `Running` result**.

`vcpu::check` of a `TS_RUNNING_VM` caller ends in one of two ways: the caller stays in `TS_RUNNING_VM` with its run link
(the guest resumes: `KExitVmAt`), or it returns to `Running` (no run link left, `vcpu_check_missing_stage3A`, or a
pending signal ended the run, `complete_run`). The second is an ordinary kernel exit.

* `JStage3EntryA.ofDrRunning`: the entry record `JStage3EntryA` at a state a `DrA` step (`P3/Stage3VcpuRunA`) leaves with
  the current thread `running`, the action `resume_cur_thread` and the same scheduling context, from the entry facts at
  the state before. The same derivation as `exitBudgetPlugA`'s (`P3/Stage3VcpuExitWireA`) for the caller after
  `complete_run`.

Named premises: none new. New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryVmExitA
import Fl4ProofsA64.P3.Stage3VcpuRunA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **The entry record at a `Running` result of a `DrA` step** (module docstring). -/
theorem JStage3EntryA.ofDrRunning
    {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
    {J5 J7 : JSlotA S} {s' : S} {a' : A} {σ σ' : State Unit} {m : McState}
    (J' : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s' a' σ' m)
    (CI : CurInvA σ) (hOff : OffOKA σ) (R : OffReadyA σ) (AI : ActIdleA σ)
    (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc) (V : ValidMachineTimeA σ)
    (K : DrA σ σ') (hact : σ'.schedulerAction = .resumeCurThread) (hidle : σ'.idleThread = σ.idleThread)
    {x' : Tcb} (hx' : σ'.kheap σ'.curThread = some (.tcb x')) (hrun : x'.tcbState = .running)
    (hsc : ∀ y, σ.kheap σ.curThread = some (.tcb y) → x'.tcbSchedContext = y.tcbSchedContext) :
    JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s' a' σ' m := by
  obtain ⟨⟨t, ht, hts, -⟩, -, hactA, hnrel⟩ := CI
  have hcsc : σ'.curSc = σ.curSc := K.csc
  have hk1 : ∀ y k, σ'.kheap σ'.curSc = some (.schedContext y k) → σ.kheap σ.curSc = some (.schedContext y k) :=
    fun y k hk => by
      have := K.sc _ y k hk
      rwa [hcsc] at this
  obtain ⟨y2, k2, hky2⟩ := J'.sinv.curSc
  have hNoSw : ∀ u, σ'.schedulerAction ≠ .switchThread u := fun u => by rw [hact]; intro e; cases e
  have CI' : CurInvA σ' :=
    { tcb := ⟨x', hx', by rw [hsc t ht, hts, hcsc], by rw [hrun]; rfl⟩
      sc := ⟨y2, k2, hky2⟩
      active := fun hne y k hk => hactA (by rwa [hcsc] at hne) y k (hk1 y k hk)
      notRel := by rw [K.cur, K.rel]; exact hnrel }
  have R' : OffReadyA σ' := fun y k hk => by
    have := R y k (hk1 y k hk)
    rw [K.cons, K.time]; exact this
  have O' : OffOKA σ' := fun pos y k hk ha => by
    rw [K.cons] at pos
    have := hOff pos y k (hk1 y k hk) (fun ni => ha (by rwa [hcsc]))
    rw [K.cons, K.time]; exact this
  have AI' : ActIdleA σ' := by
    obtain ⟨-, -, -, -, -, hnr0⟩ := AI
    obtain ⟨xi, yi, ki, hxi, hsci, -, -⟩ := J'.sinv.idleSc
    obtain ⟨xi', hxi', hsti⟩ := J'.sinv.idleTcb
    rw [hxi] at hxi'
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hxi')
    exact ⟨fun u h => absurd h (hNoSw u), xi, hxi, hsci, hsti, by rw [hidle, K.rel]; exact hnr0⟩
  have V' : ValidMachineTimeA σ' := by
    unfold ValidMachineTimeA at V ⊢
    rw [K.time, K.last]; exact V
  exact ⟨J', CI', O', R', AI', fun h => by rw [hcsc] at h ⊢; exact hni h, V',
    ⟨fun u h => absurd h (hNoSw u), x', hx', Or.inl hrun⟩⟩

end

end

end Fl4ProofsA64.P3
