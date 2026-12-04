/-
P3 (aarch64, A64-P3 Stage 3, T3 G4b): **`JSyscallA`'s exit fields from the schedule exit**.

At the final state `(s, σ)` of a kernel exit (after `schedule` and `activate_thread`), related by `YieldQueueRelA`:

* **`hc_of_words`**: when the current thread's SC word is non-null and is the current SC (`cscW`), the spec's current
  thread's TCB has `σ.curSc` as its SC (`SchedRelA.tcb`, `curScW`). It carries `P3/Stage3SchedCurA`'s word-level facts
  (`cur_sc_tail`) to the spec level, where `TKeepA` (the activation) keeps them.
* **`exit_cur_fields`**: `curSc` (`cscW` is the current thread's SC word) and `cur` (the SC word is non-null and the
  release-queue bit of the current thread is clear), from the spec-level `hc` (the current thread's SC is `σ.curSc`) and
  the F8 `act` clause (the current thread is outside the release queue; `SchedRelA`'s `rel` list and the queue bits).
* **`JSyscallA.ofExit`**: the record from a `JStage3EntryA` and the four fields.

Named premises: `hc` (discharged by `hc_of_words` at the schedule tail and `TKeepA` through the activation), the
non-idle current thread (the syscall entry's), F8.
-/
import Fl4ProofsA64.P3.Stage3SchedActivateA
import Fl4ProofsA64.P3.Stage3SchedCurA
import Fl4ProofsA64.P3.Stage3SchedRunA
import Fl4ProofsA64.P3.Stage3SyscallA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The word-level current-SC facts give the spec-level `hc`.** -/
theorem hc_of_words {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) (hnz : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (hcw : L.cscW s = L.mem s (scA (L.curW s))) :
    ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some σ.curSc := by
  intro x hx
  have ht := H.sched.curT
  have hcur := H.sched.sch.curThread
  obtain ⟨x', kx, ex⟩ := H.sched.sch.tcb (L.curW s) ht
  rw [hcur] at hx
  rw [hx] at kx
  have hxx : x = x' := by injection kx with h; injection h
  subst hxx
  have hcs : σ.curSc = scRenA m (L.cscW s) := by
    have := H.sched.sch
    rw [← this.csc, this.core]; exact this.curScOfW _ this.cpuCs
  rw [ex, optScA, if_neg hnz, hcs, hcw]

/-- **`JSyscallA`'s `curSc` and `cur`** (module docstring). -/
theorem exit_cur_fields {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    (hc : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some σ.curSc)
    (hA : σ.schedulerAction = .resumeCurThread) (hnid : σ.curThread ≠ σ.idleThread) (hF : SchedValidA σ) :
    (L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s))) ∧
      (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 := by
  have ht := H.sched.curT
  have hcur := H.sched.sch.curThread
  obtain ⟨x, kx, ex⟩ := H.sched.sch.tcb (L.curW s) ht
  have hx := hc x (by rw [hcur]; exact kx)
  rw [ex] at hx
  have nz : L.mem s (scA (L.curW s)) ≠ 0#u64 := by
    intro e; rw [optScA, if_pos e] at hx; cases hx
  have hs : σ.curSc = scRenA m (L.mem s (scA (L.curW s))) := by
    rw [optScA, if_neg nz] at hx; exact (Option.some.inj hx).symm
  have wC : L.mem s (scA (L.curW s)) ∈ Z.C := H.sched.rest.scMem _ ht nz
  have hcs : σ.curSc = scRenA m (L.cscW s) := by
    have := H.sched.sch
    rw [← this.csc, this.core]; exact this.curScOfW _ this.cpuCs
  have cC : L.cscW s ∈ Z.C := H.sched.cscC
  have hcw : L.cscW s = L.mem s (scA (L.curW s)) := H.sched.scp.inj _ cC _ wC (hcs.symm.trans hs)
  refine ⟨fun _ => hcw, ?_, nz⟩
  by_contra hb
  have := (H.sched.core.released (L.curW s) ht).1 hb
  rw [H.sched.curOn] at this
  have hm : σ.curThread ∈ σ.releaseQueue := by
    rw [H.sched.rest.rel, hcur]
    exact List.mem_map.2 ⟨_, this, rfl⟩
  exact (hF.act hA hnid).2 hm

/-- **`JSyscallA` from a kernel-entry record and the four exit facts.** -/
theorem JSyscallA.ofExit {A : Type} {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}
    (J : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (act : σ.schedulerAction = .resumeCurThread) (running : Runnable (L.mem s (stA (L.curW s))))
    (curSc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (cur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64) :
    JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m :=
  { J with act := act, running := running, curSc := curSc, cur := cur }

/-- **The spec side of the kernel exit**: `schedule` then `activate_thread` from an `FIA` state leave an `FIA` state at
`resumeCurThread`. `hidle`: the idle thread's TCB is in `idleThreadState` (`SInvXA.idleTcb`), so a restarting current
thread is not the idle thread and F8's `act` clause gives it an active SC outside the release queue. -/
theorem exit_spec (limit : Nat) (timer : State Unit → Fl4TimerView) {σ0 τ1 τ2 : State Unit} (hσ : FIA σ0)
    (hAwk : ∀ σ1, fl4TimerFires σ0 σ1 → FIA σ1)
    (hSw : ∀ σ1 σ2 σ3, fl4TimerFires σ0 σ1 → ((), σ2) ∈ (awaken (Z := Unit) σ1).1 →
      ((), σ3) ∈ (checkDomainTime (Z := Unit) σ2).1 → SwA σ3)
    (hidle : ∀ x, τ1.kheap τ1.idleThread = some (.tcb x) → x.tcbState = .idleThreadState)
    (h1 : ((), τ1) ∈ (fl4Schedule (Z := Unit) limit timer σ0).1)
    (h2 : ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1) :
    FIA τ2 ∧ τ2.schedulerAction = .resumeCurThread := by
  have F1 := fl4Schedule_fia limit timer hσ hAwk hSw h1
  have A1 := fl4Schedule_actA limit timer h1
  refine activate_act τ1 A1 (fun x hx hrs => ?_) τ1 ⟨rfl, F1⟩ _ h2
  have hne : τ1.curThread ≠ τ1.idleThread := fun e => by
    rw [e] at hx
    rw [hidle x hx] at hrs
    cases hrs
  exact F1.1.act A1 hne

end

end Fl4ProofsA64.P3.Sched
