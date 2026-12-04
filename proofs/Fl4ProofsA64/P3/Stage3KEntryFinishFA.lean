/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, Plan A, item 4, first half): **`syscall.finish` at the record
with `hSched` and `hAct` discharged**.

`JStage3A.finishFA` is `JStage3A.finishA` with the scheduler's inputs derived (`scheduleExitFA`'s route) and the
activation inputs derived (`finishInputsA` at the record at the schedule exit; the activation is legal by
`exitFactsA`; `guest` is vacuous under `hNative`). `hExit` is also given the record and `exitFactsA`'s facts at the
schedule exit, so what is left of it is the record across `activate_thread` (discharged in
`P3/Stage3KEntryActRecA`).

Named premises: `SchedGapA`, `BodyExitA`, `idleHead`, `hSig` (Lift 2a), [P] `ArRootKeepA`,
`Fl4TicksToUsAgreeA`, [S4] `hNative`, [J] `hExit`, [S] `numNodes = 1`.

New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryTailA
import Fl4ProofsA64.P3.Stage3KEntryActA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.OuterEntry Classical

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

set_option maxHeartbeats 1000000 in
/-- **`syscall.finish` at the record** with `hSched` and `hAct` discharged (module docstring). -/
theorem JStage3A.finishFA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {s : S} {a : A} {σ : State Unit} {m : McState}
    {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hSw : SwA σ) (B : BodyExitA σ)
    (hSig : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (s : S) (a : A) (σ : State Unit) (t badge : U64),
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m →
      SwA σ → t ∈ Z.T → L.mem s (boundA t) ≠ 0#u64 →
      notification.send_signal st ar s a (L.mem s (boundA t)) badge ⦃ r =>
        ∃ σ' b Q' Rl', sendSignal (Z := Unit) (specPtr (L.mem s (boundA t))) b σ = ({((), σ')}, False) ∧
          JStage3A st AR { Z with Q := Q', R := Rl' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
            fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ' m ⦄)
    (G : SchedGapA (st := st) Z m κ s a σ ar tm view) (arK : ArRootKeepA ar AR)
    (idleHead : ∀ τ, ((), τ) ∈ (fl4Schedule kLimitA view σ).1 →
      ∀ y k, τ.kheap idleScPtr = some (.schedContext y k) → refillReady τ.curTime (refillHd y) = true)
    (toUs : ∀ a', Fl4TicksToUsAgreeA ar a')
    (hNative : ∀ τ1 τ2, ((), τ1) ∈ (fl4Schedule kLimitA view σ).1 →
      ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM)
    (hExit : ∀ (f out : S × A) σ1 τ1 τ2 Q Rl,
      timer.fire st ar s a = ok f → syscall.finish st ar s a = ok out →
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) f.1 f.2 σ1 m →
      fl4TimerFires σ σ1 → ((), τ1) ∈ (SchedTail kLimitA view σ1).1 →
      ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      (CurInvA τ1 ∧ OffOKA τ1 ∧ OffReadyA τ1 ∧ ActIdleA τ1 ∧ (τ1.curSc ≠ idleScPtr → NotIdleScA m τ1.curSc) ∧
        ValidMachineTimeA τ1 ∧ τ1.schedulerAction = .resumeCurThread ∧
        (∀ x, τ1.kheap τ1.curThread = some (.tcb x) → ActivateStateOKA x.tcbState)) →
      (∃ (s1 : S) (a1 : A) (Q' : U64 → U64 → List U64) (Rl' : U64 → List U64)
        (Tcur Ccur : Fl4SpecA64.CoreId → ObjRef) (hw : HwRootA),
        sched.schedule st ar s a = ok (s1, a1) ∧
        JStage3A st AR { Z with Q := Q', R := Rl', curOf := Tcur, curScOf := Ccur, hw := hw } H OS U Ac Pp Tb Lv ia ie
          N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s1 a1 τ1 m) →
      ∃ (Z' : XSetsA) (H' : Heap) (OS' U' Ac' Pp' Tb' : Set U64) (Lv' : U64 → Nat) (ia' ie' : Nat)
        (N' E' Rp' : Set U64) (Bf' : Set (U64 × Fl4SpecA64.Word)) (stack' : U64 → List U64) (κ' : U64 → U64),
        JStage3EntryA st AR Z' H' OS' U' Ac' Pp' Tb' Lv' ia' ie' N' E' Rp' Bf' stack' κ' fl4A64Platform.numNodes
          (J5A st) (J7A st (J7R2A st ar hPl.ipa)) out.1 out.2 τ2 m ∧
        (τ2.curThread ≠ τ2.idleThread →
          ∀ y, τ1.kheap τ1.curThread = some (.tcb y) → y.tcbState ≠ .idleThreadState)) :
    syscall.finish st ar s a ⦃ r =>
      StepPostA (KExitA st ar AR hPl.ipa m) (fl4Finish kLimitA view) σ r ⦄ := by
  have hcore : m.curCore < fl4A64Platform.numNodes := by
    rw [J.sr.sch.core]; exact hCs _ J.sr.sch.cpuCs
  have T := JStage3A.scheduleRecFFA hA hPl arch hCs h1 J (JStage3A.fire_budgetA hA hPl J hcore hSw B hSig) G arK
    (JStage3A.awaken_domWordsA hA hPl J hcore hSw B hSig)
  have W : syscall.finish st ar s a ⦃ r => ∃ σ1 τ1 τ2 f Q Rl,
      timer.fire st ar s a = ok f ∧
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) f.1 f.2 σ1 m ∧ FireRecA σ1 ∧
      fl4TimerFires σ σ1 ∧ ((), τ1) ∈ (SchedTail kLimitA view σ1).1 ∧
      ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 ∧
      ((), τ2) ∈ (fl4Finish kLimitA view σ).1 ∧
      (CurInvA τ1 ∧ OffOKA τ1 ∧ OffReadyA τ1 ∧ ActIdleA τ1 ∧ (τ1.curSc ≠ idleScPtr → NotIdleScA m τ1.curSc) ∧
        ValidMachineTimeA τ1 ∧ τ1.schedulerAction = .resumeCurThread ∧
        (∀ x, τ1.kheap τ1.curThread = some (.tcb x) → ActivateStateOKA x.tcbState)) ∧
      (∃ (s1 : S) (a1 : A) (Q' : U64 → U64 → List U64) (Rl' : U64 → List U64)
        (Tcur Ccur : Fl4SpecA64.CoreId → ObjRef) (hw : HwRootA),
        sched.schedule st ar s a = ok (s1, a1) ∧
        JStage3A st AR { Z with Q := Q', R := Rl', curOf := Tcur, curScOf := Ccur, hw := hw } H OS U Ac Pp Tb Lv ia ie
          N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s1 a1 τ1 m) ⦄ := by
    unfold syscall.finish
    refine WP.spec_bind (reachedResultA T) ?_
    rintro ⟨s1, a1⟩ ⟨scheduled, f, σ1, τ1, Qf, Rf, Q, Rl, Tcur, Ccur, hw, ef, J1, R1, B1, hf, tail, step', H3, J2⟩
    simp only [uncurry_apply_pair]
    dsimp only at J2 H3 scheduled
    have step := fl4Schedule_of_tail kLimitA view hf tail
    have facts := exitFactsA h1 J1 J2 R1 B1 tail (idleHead τ1 step)
    have noGuest : ∀ σ2 y, fl4ActivateThread (Z := Unit) τ1 = ({((), σ2)}, False) →
        σ2.kheap σ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM := fun σ2 y e hy => by
      have mem : ((), σ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 := by rw [e]; exact Set.mem_singleton _
      exact hNative τ1 σ2 step mem y hy
    have inputs := JStage3A.finishInputsA (ar := ar) J2 (toUs a1) facts.2.2.2.2.2.2.2
      (fun _ σ2 y _ e hy run => absurd run (noGuest σ2 y e hy))
    obtain ⟨nonnull, ticks, ⟨x, htcb, legal, pc⟩, -⟩ := inputs
    refine WP.spec_mono (finish_after_schedule_refinesA H3 a1 nonnull ticks htcb legal pc (fun _ σ2 y _ e hy run => absurd run (noGuest σ2 y e hy))) ?_
    rintro r ⟨ρ, abs, _⟩
    have mem : ((), ρ) ∈ (fl4FinishAfterSchedule (Z := Unit) τ1).1 := abs.symm ▸ Set.mem_singleton _
    have mem' := mem
    unfold Fl4SpecA64.fl4FinishAfterSchedule at mem'
    obtain ⟨⟨⟨⟩, τ2⟩, hact, rest⟩ := mem_bindA.1 mem'
    obtain ⟨⟨ct, τg⟩, hg, check⟩ := mem_bindA.1 rest
    have eg : ct = τ2.curThread ∧ τg = τ2 := by
      have := Set.mem_singleton_iff.1 hg
      exact ⟨(Prod.ext_iff.1 this).1, (Prod.ext_iff.1 this).2⟩
    obtain ⟨rfl, rfl⟩ := eg
    have eρ : ρ = τg :=
      fl4VcpuCheck_native _ _ (hNative τ1 τg step hact) τg rfl _ check
    subst eρ
    exact ⟨σ1, τ1, ρ, f, Qf, Rf, ef, J1, R1, hf, tail, hact, mem_bindA.2 ⟨((), τ1), step, mem⟩, facts,
      s1, a1, Q, Rl, Tcur, Ccur, hw, scheduled, J2⟩
  refine WP.spec_mono (reachedResultA W) ?_
  rintro out ⟨eout, σ1, τ1, τ2, f, Q, Rl, ef, J1, R1, hf, tail, hact, hfin, facts, atExit⟩
  obtain ⟨Z', H', OS', U', Ac', Pp', Tb', Lv', ia', ie', N', E', Rp', Bf', stack', κ', J2, hn⟩ :=
    hExit f out σ1 τ1 τ2 Q Rl ef eout J1 hf tail hact facts atExit
  refine ⟨τ2, hfin, Z', H', OS', U', Ac', Pp', Tb', Lv', ia', ie', N', E', Rp', Bf', stack', κ', J2, fun hni => ?_⟩
  exact JSyscallA.ofSchedExitAt kLimitA view hf R1 tail hact J2 J2.scNZ hni facts.2.2.2.2.2.2.2 (hn hni)

end

end

end Fl4ProofsA64.P3.Sched
