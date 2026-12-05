/-
P3 (aarch64, A64-P3 Stage 5, line prst): **what the preempted Untyped reset carries through the chunk loop**.

* `UtPreKeepA σ0 σ`: the spec frame without the time fields: current thread, current SC, scheduler action, ready and
  release queues, the current thread's TCB and the current SC. Kept by a CNode write (`UtCnStepA`), by the preemption
  point (`preemptionPoint_casesA`) and obtained from `delete_objects` (`UtKeepCurA`).
* `utPre_ppA`: the preemption point's loop hook with `UtPreKeepA` added to the carried predicate.
* `utPre_startA`: at the state after `delete_objects`, from the syscall-entry record: `UtPreKeepA` and the preemption
  point's timing facts (`UtPpTimeA`).

Named premises: [P] `hnd` (one domain), `hNow` (the raw counter read is `getCurrentTime`); [P] `hFr` (the clock
relation reads the time state and the last machine time only). New definitions and theorems only.
-/
import Fl4ProofsA64.P3.UtPpHookA
import Fl4ProofsA64.P3.UtKeepCurA
import Fl4ProofsA64.P3.Stage3DelBodyLoopA
import Fl4ProofsA64.P3.Stage3SyscallA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

/-- **The spec frame of a preempted reset** (module docstring). -/
structure UtPreKeepA (σ0 σ : State Unit) : Prop where
  cur : σ.curThread = σ0.curThread
  csc : σ.curSc = σ0.curSc
  act : σ.schedulerAction = σ0.schedulerAction
  rq : σ.readyQueues = σ0.readyQueues
  rls : σ.releaseQueue = σ0.releaseQueue
  tcb : ∀ x, σ0.kheap σ0.curThread = some (.tcb x) → σ.kheap σ0.curThread = some (.tcb x)
  sc : ∀ y k, σ0.kheap σ0.curSc = some (.schedContext y k) → σ.kheap σ0.curSc = some (.schedContext y k)

theorem UtPreKeepA.ofKeepCur {σ0 σ : State Unit} (K : UtKeepCurA σ0 σ) : UtPreKeepA σ0 σ :=
  ⟨K.glob.cur, K.glob.csc, K.glob.act, K.glob.rq, K.glob.rls, K.tcb, K.sc⟩

theorem UtPreKeepA.cnStep {σ0 σ σ' : State Unit} (K : UtPreKeepA σ0 σ) (H : UtCnStepA σ σ') : UtPreKeepA σ0 σ' :=
  ⟨H.cur.trans K.cur, H.csc.trans K.csc, H.act.trans K.act, H.rq.trans K.rq, H.rls.trans K.rls,
    fun x h => H.keep (K.tcb x h) (fun _ _ e => by cases e),
    fun y k h => H.keep (K.sc y k h) (fun _ _ e => by cases e)⟩

/-- The preemption point keeps the frame, whatever its outcome. -/
theorem UtPreKeepA.ppStep {σ0 σ σ' : State Unit} {e : Except Unit Unit} (K : UtPreKeepA σ0 σ) (hnd : numDomains = 1)
    (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (h : (e, σ') ∈ ((preemptionPoint (Z := Unit)).run σ).1) : UtPreKeepA σ0 σ' := by
  rcases preemptionPoint_casesA hnd hNow h with ⟨-, e'⟩ | ⟨T, -⟩
  · rw [e']; exact K
  · exact ⟨T.cur.trans K.cur, T.csc.trans K.csc, T.act.trans K.act, T.rq.trans K.rq, T.rel.trans K.rls,
      fun x hx => by rw [T.kheap]; exact K.tcb x hx, fun y k hy => by rw [T.kheap]; exact K.sc y k hy⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **The preemption point's hook with the frame carried** (module docstring). -/
theorem utPre_ppA {OS : Set U64} {R : S → A → State Unit → Prop} {Clock : A → MachineState → Prop}
    {σ0 : State Unit} (hnd : numDomains = 1)
    (hNow : ∀ σ : State Unit, fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (h : PPHypUtA st ar OS (fun s a σ => R s a σ ∧ UtPpTimeA Clock a σ) (fun s a σ => R s a σ ∧ UtPpTimeA Clock a σ)) :
    PPHypUtA st ar OS (fun s a σ => R s a σ ∧ (UtPpTimeA Clock a σ ∧ UtPreKeepA σ0 σ))
      (fun s a σ => R s a σ ∧ (UtPpTimeA Clock a σ ∧ UtPreKeepA σ0 σ)) := by
  rintro s a σ ⟨hR, hT, hK⟩
  refine WP.spec_mono (h s a σ ⟨hR, hT⟩) ?_
  rintro r ⟨hc, σ', g⟩
  refine ⟨hc, σ', ?_⟩
  rcases g with ⟨e, mem, hR', hT'⟩ | ⟨e, mem, hR', hT'⟩
  · exact Or.inl ⟨e, mem, hR', hT', hK.ppStep hnd (hNow σ) mem⟩
  · exact Or.inr ⟨e, mem, hR', hT', hK.ppStep hnd (hNow σ) mem⟩

variable {AR : A → HwRootA → Prop} {Z Z' : XSetsA} {H H' : Heap} {OS OS' U U' Ac Ac' Pp Pp' Tb Tb' : Set U64}
  {Lv Lv' : U64 → Nat} {ia ie ia' ie' : Nat} {N N' E E' Rp Rp' : Set U64} {Bf Bf' : Set (U64 × Fl4SpecA64.Word)}
  {stack stack' : U64 → List U64} {κ κ' : U64 → U64} {n n' : Nat} {J5 J7 J5' J7' : JSlotA S} {s s' : S} {a a' : A}
  {σ : State Unit} {m m' : McState}

/-- **The frame and the timing facts after `delete_objects`**, from the entry record `J` and the record `J2` over the
dropped sets. -/
theorem utPre_startA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) {pu : Fl4SpecA64.Word} {sz : Nat}
    (J2 : JStage3A st AR Z' H' OS' U' Ac' Pp' Tb' Lv' ia' ie' N' E' Rp' Bf' stack' κ' n' J5' J7' s' a'
      (utDelStA pu sz (stUpdA σ σ.curThread x .restart)) m')
    {Clock : A → MachineState → Prop} (hCl : Clock a σ.machineState) (hCnt : CounterStepA σ)
    (hFr : ∀ a ms ms', Clock a ms → ms'.timeState = ms.timeState → ms'.lastMachineTime = ms.lastMachineTime →
      Clock a ms') :
    UtPpTimeA Clock a (utDelStA pu sz (stUpdA σ σ.curThread x .restart)) ∧
      UtPreKeepA (stUpdA σ σ.curThread x .restart) (utDelStA pu sz (stUpdA σ σ.curThread x .restart)) := by
  set σ2 := stUpdA σ σ.curThread x .restart with hσ2
  set σd := utDelStA pu sz σ2 with hσd
  have K : UtKeepCurA σ2 σd :=
    UtKeepCurA.ofDelStep (UtCnStepA.refl _) rfl J2.sinv.curTcb J2.sinv.curSc
  refine ⟨?_, UtPreKeepA.ofKeepCur K⟩
  obtain ⟨t, hkt, htsc, -⟩ := J.curInv.tcb
  obtain rfl : t = x := KernelObject.tcb.inj (Option.some.inj (hkt.symm.trans hk))
  obtain ⟨y0, k0, hy0⟩ := J.curInv.sc
  have ne : σ.curSc ≠ σ.curThread := fun e => by rw [e, hk] at hy0; cases hy0
  have h2sc : σ2.kheap σ.curSc = some (.schedContext y0 k0) := by
    simp only [hσ2, stUpdA, setObjA, Function.update_of_ne ne]; exact hy0
  have h2t : σ2.kheap σ.curThread = some (.tcb { t with tcbState := .restart }) := by
    simp [hσ2, stUpdA, setObjA]
  have hdsc : σd.kheap σ.curSc = some (.schedContext y0 k0) := K.sc y0 k0 h2sc
  have hdt : σd.kheap σ.curThread = some (.tcb { t with tcbState := .restart }) := K.tcb _ h2t
  have ecur : σd.curThread = σ.curThread := K.glob.cur
  have ecsc : σd.curSc = σ.curSc := K.glob.csc
  have eact : σd.schedulerAction = σ.schedulerAction := K.glob.act
  have erls : σd.releaseQueue = σ.releaseQueue := K.glob.rls
  have eidle : σd.idleThread = σ.idleThread := K.glob.idle
  have hsc : ∀ y k, σd.kheap σd.curSc = some (.schedContext y k) → y = y0 ∧ k = k0 := fun y k h => by
    rw [ecsc, hdsc] at h
    obtain ⟨h1, h2⟩ := KernelObject.schedContext.inj (Option.some.inj h)
    exact ⟨h1.symm, h2.symm⟩
  -- the current thread is not the idle thread, so the current SC is not the idle SC
  have hit : σ.curThread ≠ σ.idleThread := fun e => by
    obtain ⟨xi, hxi, hsi⟩ := J2.sinv.idleTcb
    rw [eidle, ← e, hdt] at hxi
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hxi)
    cases hsi
  have hci : σ.curSc ≠ idleScPtr := fun e => by
    obtain ⟨z, j, hz, hzo⟩ := J.sr.inv.back _ _ _ hk htsc
    obtain ⟨xi, yi, ki, -, -, hyi, hti⟩ := J.sinv.idleSc
    rw [← e, hz] at hyi
    obtain ⟨h1, -⟩ := KernelObject.schedContext.inj (Option.some.inj hyi)
    subst h1
    exact hit (Option.some.inj (hzo.symm.trans hti))
  have ha : scActive y0 = true := J.curInv.active hci _ _ hy0
  refine
    { valid := J.validTime
      cur := ⟨⟨_, by rw [ecur]; exact hdt, by rw [ecsc]; exact htsc, rfl⟩, ⟨y0, k0, by rw [ecsc]; exact hdsc⟩,
        fun _ y k h => by rw [(hsc y k h).1]; exact ha, by rw [ecur, erls]; exact J.curInv.notRel⟩
      off := fun y k h => by
        rw [(hsc y k h).1, K.glob.cons, K.glob.time]
        exact J.offReady y0 k0 hy0
      act := ?_
      clk := hFr a σ.machineState _ hCl rfl rfl
      scAct := fun y k h => by rw [(hsc y k h).1]; exact ha
      cs := hCnt }
  refine ⟨fun u h => ?_, ?_⟩
  · rw [eact, J.act] at h; cases h
  · obtain ⟨xi, yi, ki, hxi, hxs, -, -⟩ := J2.sinv.idleSc
    obtain ⟨xi', hxi', hsi⟩ := J2.sinv.idleTcb
    obtain rfl := KernelObject.tcb.inj (Option.some.inj (hxi.symm.trans hxi'))
    obtain ⟨-, -, -, -, hr⟩ := J.actIdle.2
    exact ⟨_, hxi, hxs, hsi, by rw [eidle, erls]; exact hr⟩

end

end

end Fl4ProofsA64.P3
