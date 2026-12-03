/-
P3 (AArch64, delete hooks, contract §36/§37 item 4): **the deletion loop's preemption point** (`PPHypDA`) from the
shared closure `P3/Stage3PreemptTA`.

* **`DelPpTimeA`** (§36 ruling): what the loop carries beside `DelXA` for the preemption point, kept minimal: the
  spec's current time is at most the last machine time (`ValidMachineTimeA`) and the clock relation. These are the only
  `update_timestamp` facts `JStage3TA.timestampA` reads.
* **`DelXA.stepPpA`**: `DStateA` and `DelXA` across a step that gives back the per-step record `JStage3TA` and keeps
  every `OS` slot word and the kernel-state base (`ParentAdjA`, `BufHold`, `CtOff` by their keep lemmas;
  `ZombieTcbNoVcpuA` from the record).
* **`delPp_hookA`**: `PPHypDA` at `W = Wp = DelJWQA s0 (DelXA …) ∧ DelPpTimeA`, through `preemption_point_actA`
  (`hSuf` only at an active current SC, §36 ruling).

Named premises (the shared preemption-platform set with the Untyped line's `utPp_hookA`):
* [J] `hvp`: no VSpace word of `Pp ∪ Tb`, and no ASID-table word, is a preemption-point word (at the loop's
  kernel-state base `s0`; Untyped's `hvp`, temporary like `hvsW`: `ent.vs` is not yet narrowed to reachable tables).
* [P] `P` (`NowAgreeA`), `hC` (`CounterStepA`), `hNow`, `hAr` (the arch relation after the timestamp), `hirq`
  (`irq_pending` is an outcome of `getActiveIRQ true` keeping the spec memory, the last machine time, the clock and
  the arch relation), `hmb` (the minimum budget), `hnd` (one domain). `hAr` / `hirq` are stated at every hardware
  root: `DelXA`'s `hw` is existential (the finalisers move it).

New module.
-/
import Fl4ProofsA64.P3.Stage3PreemptTA
import Fl4ProofsA64.P3.DelZeroKeepA
import Fl4ProofsA64.P3.DelCtOffA
import Fl4ProofsA64.P3.CnodeDelHookA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **What the deletion loop carries beside `DelXA` for the preemption point** (module docstring). -/
def DelPpTimeA {A : Type} (Clock : A → MachineState → Prop) (a : A) (σ : State Unit) : Prop :=
  ValidMachineTimeA σ ∧ Clock a σ.machineState

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S}

/-- **`DStateA` and `DelXA` across a step that returns the per-step record and keeps the `OS` slot words**
(module docstring). -/
theorem DelXA.stepPpA {s s' : S} {a' : A} {σ σ' : State Unit} {G : MdbGhostA} {Q : U64 → U64 → List U64}
    {R : U64 → List U64} {hw : HwRootA} {Ac : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {m : McState}
    (J' : JStage3TA st AR { Z with G := G, Q := Q, R := R, hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
      J5 J7 s' a' σ' m)
    (D : DStateA st Z.th OS s σ G) (osk : OSKeep st OS s s') (kb : L.ksb s' = L.ksb s)
    (hPA : ParentAdjA st G.chains G.par s) (hBH : BufHold st H OS s) (hCt : CtOff st (L.ksb s) OS s) :
    DStateA st Z.th OS s' σ' G ∧ DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n J5 J7 s' a' σ' G := by
  have capE : ∀ y ∈ OS, capA st s' y = capA st s y := fun y hy => osk.capA hy
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s' y = .Null := fun y hy hn => (capE y hy).trans (D.nul y hy hn)
  have site : DelSiteA st Z.th OS s' σ' G.chains :=
    { cov := J'.finCov
      fr := fun y hy z hz h1 h2 => by
        rw [capE y hy] at h1; rw [capE z hz] at h2; rw [capE y hy, capE z hz]
        exact D.fr y hy z hz h1 h2
      irq := Fl4ProofsA64.P3.IrqRunA.keepIrq D.irq fun y hy _ => by rw [capE y ((D.lk.members y).1 hy).1]
      zw := fun y hy q zt k hc => by
        rw [capE y (D.sub y hy)] at hc
        exact D.zw y hy q zt k hc }
  have D' : DStateA st Z.th OS s' σ' G :=
    DStateA.ofTA (Z := { Z with G := G, Q := Q, R := R, hw := hw }) J'.toJEntTA (D.mdbS.keep osk)
      (ZombiesFinal.recap D.zf fun y hy => Or.inl (capE y hy)) (D.tree.keepO osk) D.sub hnul site
  exact ⟨D', ⟨Q, R, hw, Ac, Bf, stack, m, J'⟩, ParentAdjA.keepOS D.lk osk hPA, J'.zombieNoVcpu,
    bufHold_sameA st hBH capE, ctOff_sameA st hCt kb capE⟩

/-- **`PPHypDA` for the deletion loop** (module docstring). -/
theorem delPp_hookA [J7PpA st J7] [J7PpKA st J7] (ar : machine.Arch A) (hnd : numDomains = 1)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (s0 : S)
    (hvp : ∀ b, VsR (L.ksb s0) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s0 b)
    (hC : ∀ σ : State Unit, ValidMachineTimeA σ → CounterStepA σ)
    (hNow : ∀ σ : State Unit, fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : ∀ (s : S) (a : A) (hw : HwRootA), AR a hw → sched.update_timestamp st ar s a ⦃ r => AR r.2 hw ⦄)
    (hirq : ∀ (a : A) (σ : State Unit) (hw : HwRootA), AR a hw → Clock a σ.machineState →
      ar.irq_pending a ⦃ r => ∃ o ms, (o, { σ with machineState := ms }) ∈
        (doMachineOp (getActiveIRQ true) σ).1 ∧ (r.1 = true ↔ ¬ o = none) ∧
        ms.underlyingMemory = σ.machineState.underlyingMemory ∧
        ms.lastMachineTime = σ.machineState.lastMachineTime ∧ Clock r.2 ms ∧ AR r.2 hw ⦄)
    (hmb : ∀ a : A, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) :
    PPHypDA st ar Z.th OS
      (fun s a σ G => DelJWQA st s0 (DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) J7) s a σ G ∧
        DelPpTimeA Clock a σ)
      (fun s a σ G => DelJWQA st s0 (DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) J7) s a σ G ∧
        DelPpTimeA Clock a σ) := by
  intro s a σ G D W
  have hvpS : ∀ s : S, SameCoreA st s0 s → ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b := by
    intro s sc b hb
    rw [sc.1] at hb
    exact ⟨(hvp b hb).1, fun h => (hvp b hb).2 (PPW.of sc.1 sc.2 h)⟩
  refine WP.spec_mono (preemption_point_actA (st := st) (ar := ar) OS
    (fun s a σ => DStateA st Z.th OS s σ G ∧
      (DelJWQA st s0 (DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) J7) s a σ G ∧
        DelPpTimeA Clock a σ)) hnd ?_ ?_ ?_ ?_ ?_ s a σ ⟨D, W⟩) ?_
  · rintro s a σ v s1 ⟨D, ⟨sc, ⟨Q, R, hw, Ac, Bf, stack, m, J⟩, hPA, -, hBH, hCt⟩, T⟩ h
    have e1 : s1 = L.wr s (wa (L.ksb s) layout.ks.WORK_UNITS) v := by
      have g := eq_of_spec_fd (obj.ks_set.spec (st := st) s layout.ks.WORK_UNITS v)
      exact okinj (h.symm.trans g)
    have hv : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ b ≠ wa (L.ksb s) layout.ks.WORK_UNITS := fun b hb =>
      ⟨(hvpS s sc b hb).1, fun e => (hvpS s sc b hb).2 (Or.inl e)⟩
    obtain ⟨J1, osk⟩ := J.workUnitsA hv v
    rw [← e1] at J1 osk
    have kb : L.ksb s1 = L.ksb s := by rw [e1]; exact L.ksb_wr _ _ _
    have cpu : L.cpu s1 = L.cpu s := by rw [e1]; exact L.cpu_wr _ _ _
    obtain ⟨D1, X1⟩ := DelXA.stepPpA J1 D osk kb hPA hBH hCt
    exact ⟨⟨D1, ⟨⟨kb.trans sc.1, cpu.trans sc.2⟩, X1⟩, T⟩, fun y hy => osk.capA hy⟩
  · rintro s a σ ⟨D, ⟨sc, ⟨Q, R, hw, Ac, Bf, stack, m, J⟩, hPA, -, hBH, hCt⟩, V, Cl⟩
    have har : AR a hw := J.j.1.ar
    refine WP.spec_mono (J.timestampA (hvpS s sc) P Cl hnd V (hC σ V) (hNow σ) (hAr s a hw har)) ?_
    rintro ⟨s', a'⟩ ⟨σ1, h1, J1, k, V1, Cl1, osk, kb, cpu⟩
    obtain ⟨D1, X1⟩ := DelXA.stepPpA J1 D osk kb hPA hBH hCt
    exact ⟨σ1, h1, ⟨D1, ⟨⟨kb.trans sc.1, cpu.trans sc.2⟩, X1⟩, V1, Cl1⟩, k⟩
  · rintro s a σ ⟨D, ⟨sc, ⟨Q, R, hw, Ac, Bf, stack, m, J⟩, hPA, -, hBH, hCt⟩, V, Cl⟩
    have har : AR a hw := J.j.1.ar
    refine WP.spec_mono (hirq a σ hw har Cl) ?_
    rintro r ⟨o, ms, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨D1, X1⟩ := DelXA.stepPpA (J.machineA h3 h6) D (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) rfl hPA hBH hCt
    refine ⟨o, _, h1, h2, D1, ⟨sc, X1⟩, ?_, h5⟩
    show σ.curTime ≤ ms.lastMachineTime
    rw [h4]
    exact V
  · rintro s a σ ⟨-, ⟨-, ⟨Q, R, hw, Ac, Bf, stack, m, J⟩, -⟩, -⟩
    exact J.scActiveA
  · rintro s a σ ⟨-, ⟨-, ⟨Q, R, hw, Ac, Bf, stack, m, J⟩, -⟩, -⟩ hact
    exact J.sufficientA (hmb a) hact
  · rintro r ⟨k, σ', h | h⟩
    · exact ⟨k, σ', h.2.2.1, Or.inl ⟨h.1, h.2.1, h.2.2.2⟩⟩
    · exact ⟨k, σ', h.2.2.1, Or.inr ⟨h.1, h.2.1, h.2.2.2⟩⟩

end

end

end Fl4ProofsA64.P3
