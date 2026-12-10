/-
P3 (aarch64, A64 P6 guest-A, E1): **the guest-resume `finish`'s `vcpu::check`: the entry record after a `Running` result**.

`vcpu::check` of a `TS_RUNNING_VM` caller ends in one of two ways: the caller stays in `TS_RUNNING_VM` with its run link
(the guest resumes: `KExitVmAt`), or it returns to `Running` (no run link left, `vcpu_check_missing_stage3A`, or a
pending signal ended the run, `complete_run`). The second is an ordinary kernel exit.

* `JStage3EntryA.ofDrRunning`: the entry record `JStage3EntryA` at a state a `DrA` step (`P3/Stage3VcpuRunA`) leaves with
  the current thread `running` or `restart`, the action `resume_cur_thread` and the same scheduling context, from the entry facts at
  the state before. The same derivation as `exitBudgetPlugA`'s (`P3/Stage3VcpuExitWireA`) for the caller after
  `complete_run`.

Named premises: none new. New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryFinishA
import Fl4ProofsA64.P3.Stage3VcpuRunA
import Fl4ProofsA64.P3.Stage3VcpuCompleteRunA
import Fl4ProofsA64.P3.Stage3DelSchedValidA
import Fl4ProofsA64.P3.VcpuSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64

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
    {x' : Tcb} (hx' : σ'.kheap σ'.curThread = some (.tcb x'))
    (hrun : x'.tcbState = .running ∨ x'.tcbState = .restart)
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
    { tcb := ⟨x', hx', by rw [hsc t ht, hts, hcsc], by rcases hrun with h | h <;> rw [h] <;> rfl⟩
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
    ⟨fun u h => absurd h (hNoSw u), x', hx', by rcases hrun with h | h; exacts [Or.inl h, Or.inr (Or.inl h)]⟩⟩

/-- **`KExitAt` at a `Running` result of a `DrA` step** (`JStage3EntryA.ofDrRunning`, and `JSyscallA` for a non-idle
current thread from the record's scheduler relations, as `JSyscallA.ofSchedExitAt` does at the activation). -/
theorem KExitAt.ofRunning
    {AR : A → HwRootA → Prop} {nA : U64} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
    {s' : S} {a' : A} {σ σ' : State Unit} {m : McState} {ar : machine.Arch A}
    (J' : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s' a' σ' m)
    (CI : CurInvA σ) (hOff : OffOKA σ) (R : OffReadyA σ) (AI : ActIdleA σ)
    (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc) (V : ValidMachineTimeA σ)
    (K : DrA σ σ') (hact : σ'.schedulerAction = .resumeCurThread) (hidle : σ'.idleThread = σ.idleThread)
    {x' : Tcb} (hx' : σ'.kheap σ'.curThread = some (.tcb x'))
    (hrun : x'.tcbState = .running ∨ x'.tcbState = .restart)
    (hsc : ∀ y, σ.kheap σ.curThread = some (.tcb y) → x'.tcbSchedContext = y.tcbSchedContext) :
    KExitAt st ar AR nA m s' a' σ' := by
  have EN := JStage3EntryA.ofDrRunning J' CI hOff R AI hni V K hact hidle hx' hrun hsc
  refine ⟨Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, EN, fun _ => ?_⟩
  have Y := J'.yieldQueueA
  have hc : ∀ x, σ'.kheap σ'.curThread = some (.tcb x) → x.tcbSchedContext = some σ'.curSc := fun x hx => by
    obtain ⟨t', ht', hts', -⟩ := EN.curInv.tcb
    rw [ht'] at hx
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
    exact hts'
  have hnid : σ'.curThread ≠ σ'.idleThread := fun e => by
    obtain ⟨z, hz, hs⟩ := J'.sinv.idleTcb
    rw [e, hz] at hx'
    have hzx := KernelObject.tcb.inj (Option.some.inj hx')
    rw [hzx] at hs
    rcases hrun with h | h <;> rw [h] at hs <;> cases hs
  obtain ⟨hcs, hcur⟩ := exit_cur_fields Y J'.scNZ hc hact hnid J'.schedValid
  have hk' : σ'.kheap (specPtr (L.curW s')) = some (.tcb x') := by rw [← Y.sched.sch.curThread]; exact hx'
  have hrunnable : Runnable (L.mem s' (stA (L.curW s'))) :=
    (runnable_iffA (J'.ep.at_tcb Y.sched.curT hk').st).2 (by rcases hrun with h | h <;> rw [h] <;> rfl)
  exact JSyscallA.ofExit EN hact hrunnable hcs hcur

/-! ## `vcpu::check` of a caller with a run link, at the spec -/

/-- **The spec's `vcpu::check` of a `TS_RUNNING_VM` caller with a run link**: nothing changes (no bound notification, or
one that is not active), or a pending signal ends the run (`complete_run`): the scheduler action is kept and the caller
is `running` (or `restart`), bound to the same scheduling context. -/
theorem fl4VcpuCheck_liveA {σ σ' : State Unit} {ct : ObjRef} {x : Tcb}
    (hx : σ.kheap ct = some (.tcb x)) (hvm : x.tcbState = .ext .runningVM) (hl : x.tcbExt.tcbRunVcpu ≠ none)
    (hsc : x.tcbSchedContext = some σ.curSc)
    (hact : ∃ y k, σ.kheap σ.curSc = some (.schedContext y k) ∧ scActive y = true)
    (hnr : ct ∉ σ.releaseQueue)
    (h : ((), σ') ∈ (fl4VcpuCheck (Z := Unit) ct σ).1) :
    σ' = σ ∨ (σ'.schedulerAction = σ.schedulerAction ∧ ∃ x2, σ'.kheap ct = some (.tcb x2) ∧
      x2.tcbSchedContext = some σ.curSc ∧ (x2.tcbState = .running ∨ x2.tcbState = .restart)) := by
  have hts : getThreadState (Z := Unit) ct σ = ({(x.tcbState, σ)}, False) := by
    unfold getThreadState; exact threadGet_eqSc _ hx
  have hpure : ∀ {τ : State Unit}, ((), σ') ∈ ((pure () : NonDet (State Unit) Unit) τ).1 → σ' = τ := fun {τ} h' =>
    (Prod.mk.inj (Set.mem_singleton_iff.1 (show ((), σ') ∈ ({((), τ)} : Set (Unit × State Unit)) from h'))).2
  unfold fl4VcpuCheck at h
  rw [nd_bind_oneSc hts, hvm] at h
  unfold Fl4Spec.NonDet.when at h
  rw [if_pos rfl] at h
  rw [nd_bind_oneSc (getRunVcpu_eqA hx)] at h
  cases hv : x.tcbExt.tcbRunVcpu with
  | none => exact absurd hv hl
  | some vc =>
    rw [hv] at h
    dsimp only at h
    rw [nd_bind_oneSc (getTcbObjRef_eq _ hx)] at h
    cases hb : x.tcbBoundNotification with
    | none => rw [hb] at h; exact Or.inl (hpure h)
    | some n =>
      rw [hb] at h
      dsimp only at h
      obtain ⟨⟨ntfn, σg⟩, hg, h2⟩ := mem_bindA.1 h
      obtain ⟨hkn, hσg⟩ := getNotification_mem hg
      have hσg' : σg = σ := hσg
      rw [hσg'] at h2
      dsimp only at h2 hkn
      cases hno : ntfn.ntfnObj with
      | idleNtfn => rw [hno] at h2; exact Or.inl (hpure h2)
      | waitingNtfn q => rw [hno] at h2; exact Or.inl (hpure h2)
      | activeNtfn badge =>
        rw [hno] at h2
        dsimp only at h2
        rw [nd_bind_oneSc (setNotification_eq _ hkn)] at h2
        have hne : ct ≠ n := fun e => by rw [e, hkn] at hx; cases hx
        obtain ⟨y, k, hy, hay⟩ := hact
        have hne2 : σ.curSc ≠ n := fun e => by rw [e, hkn] at hy; cases hy
        have hx' : (Notif.updK σ n (.notification { ntfn with ntfnObj := .idleNtfn })).kheap ct = some (.tcb x) := by
          rw [Notif.updK_kheap, Function.update_of_ne hne]; exact hx
        obtain ⟨hact', x2, hx2, hsc2, hst2⟩ := completeRunPostA ct .interrupt badge 0 0 hx' hsc
          ⟨y, k, by rw [Notif.updK_kheap]; exact (Function.update_of_ne hne2 _ _).trans hy, hay⟩ hnr
          (Or.inr (Or.inr ⟨hvm, hl⟩)) h2
        exact Or.inr ⟨hact', x2, hx2, hsc2, hst2⟩

end

end

end Fl4ProofsA64.P3
