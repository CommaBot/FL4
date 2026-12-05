/-
P3 (AArch64, delete hooks, contract §37 item 4 / §39): **`DelPpTimeA` beside the loop's other hypotheses**.

* **`DelPpTimeA.keepA`**: the time facts across a spec step that keeps the current time and the machine state.
* **`swapHyp_timeA`**, **`zombieHyp_timeA`**, **`emptyHyp_timeA`**, **`rdTriv_timeA`**: the loop's own slot steps
  (`capSwapForDelete_msA`, `setCap_msA`, `emptySlot_msA`; the current time from `SpecSlotA`) and `RdTrivHypA` at
  `W ∧ DelPpTimeA`.
* **`FinHookKA.timeA`**: a finaliser hook at `W` / `Wx` is one at `W ∧ DelPpTimeA` / `Wx ∧ DelPpTimeA`, given
  `FinTimeSpecA` (the spec finaliser keeps the current time and the machine's time fields), a clock frame (the clock
  relation reads only the machine's time fields) and the concrete finaliser keeping the clock relation.
* The arch route to the last of these (§39): **`JStage3TA.mapARA`** / **`DelXA.mapARA`** (the record at a weaker arch
  relation), **`ArchKeepsA.andA`** (two arch relations kept together).

No named premise: `FinHookKA.timeA`'s three are hypotheses of the lemma (§39 proposes their discharge). New module.
-/
import Fl4ProofsA64.P3.DelPpA
import Fl4ProofsA64.P3.DelStepAsmA
import Fl4ProofsA64.P3.DelHookKindA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {Clock : A → MachineState → Prop}

/-- The time facts across a spec step that keeps the current time and the machine state (Task 0: and `CurEntryGA`'s
facts, `CurKeepA`). -/
theorem DelPpTimeA.keepA {a : A} {σ σ' : State Unit} (T : DelPpTimeA Clock a σ) (ht : σ'.curTime = σ.curTime)
    (hm : σ'.machineState = σ.machineState) (hk : CurKeepA σ σ') : DelPpTimeA Clock a σ' := by
  obtain ⟨V, Cl, C, E⟩ := T
  refine ⟨?_, ?_, ?_, E.keepA hk (by rw [ht]; exact BitVec.le_refl _)⟩
  · unfold ValidMachineTimeA; rw [ht, hm]; exact V
  · rw [hm]; exact Cl
  · unfold CounterStepA; rw [hm]; exact C

/-- (Task 0) **A slot-only spec step keeps `CurEntryGA`'s facts**: SCs are kept, and a TCB's SC binding is kept. -/
theorem SpecSlotA.curKeepA {σ σ' : State Unit} (H : SpecSlotA σ σ') : CurKeepA σ σ' := by
  refine ⟨H.csc, H.cons, fun t h => by rw [← H.rls]; exact h, fun y k h a => ?_, fun t x' h e _ => ?_⟩
  · rcases H.kh σ.curSc with e | ⟨r, cs, cs', -, e2⟩ | ⟨x, x', -, e2, -⟩
    · exact ⟨y, k, e.symm.trans h, a, rfl⟩
    · rw [e2] at h; cases h
    · rw [e2] at h; cases h
  · rcases H.kh t with ek | ⟨r, cs, cs', -, e2⟩ | ⟨x, x0, e1, e2, en⟩
    · exact ⟨x', ek.symm.trans h, e⟩
    · rw [e2] at h; cases h
    · rw [e2] at h
      cases h
      exact ⟨x, e1, by rw [← (tcbNcA_eq en).2.1]; exact e⟩

variable {T : Set U64} {th : TypedHeapA} {OS : Set U64} {W Wx : DelWA S A}
  {Rd Rz : S → A → State Unit → MdbGhostA → U64 → Prop}

/-- **`SwapHypA` at `W ∧ DelPpTimeA`**. -/
theorem swapHyp_timeA (h : SwapHypA st T th OS W) :
    SwapHypA st T th OS (fun s a σ G => W s a σ G ∧ DelPpTimeA Clock a σ) := by
  intro s s' a σ σ' G sl p zt n hW h1 D D' w HS hm hA hz hne hcap M
  exact ⟨h s s' a σ σ' G sl p zt n hW.1 h1 D D' w HS hm hA hz hne hcap M,
    hW.2.keepA HS.time (capSwapForDelete_msA _ _ σ _ hm) HS.curKeepA⟩

/-- **`ZombieHypA` at `W ∧ DelPpTimeA`**. -/
theorem zombieHyp_timeA (h : ZombieHypA st T th OS W Rz) :
    ZombieHypA st T th OS (fun s a σ G => W s a σ G ∧ DelPpTimeA Clock a σ) Rz := by
  intro s s' a σ σ' G sl p zt n hW hRz hZ hNZ D D' w HS hset hA hne hz hcap M
  exact ⟨h s s' a σ σ' G sl p zt n hW.1 hRz hZ hNZ D D' w HS hset hA hne hz hcap M,
    hW.2.keepA HS.time (setCap_msA _ _ σ ((), σ') (by rw [hset]; exact Set.mem_singleton _)) HS.curKeepA⟩

/-- **`EmptyHypA` at `W ∧ DelPpTimeA` / `Wx ∧ DelPpTimeA`**. -/
theorem emptyHyp_timeA (h : EmptyHypA st T th OS W Wx Rd) :
    EmptyHypA st T th OS (fun s a σ G => W s a σ G ∧ DelPpTimeA Clock a σ)
      (fun s a σ G => Wx s a σ G ∧ DelPpTimeA Clock a σ) Rd := by
  intro s s' a σ σ' G sl hW hRd D D' w HS hm hA hn h0 hcap M
  exact ⟨h s s' a σ σ' G sl hW.1 hRd D D' w HS hm hA hn h0 hcap M,
    hW.2.keepA HS.time (emptySlot_msA _ σ _ hm) HS.curKeepA⟩

/-- **`RdTrivHypA` at `W ∧ DelPpTimeA`**. -/
theorem rdTriv_timeA (h : RdTrivHypA st th OS W Rd) :
    RdTrivHypA st th OS (fun s a σ G => W s a σ G ∧ DelPpTimeA Clock a σ) Rd := by
  intro s a σ G sl c D hW
  exact h s a σ G sl c D hW.1

/-- **The spec finaliser keeps the current time and the machine's time fields** on the caps of kind `k` (Task 0: and
`CurEntryGA`'s facts, `CurKeepA`). -/
def FinTimeSpecA (Fn : FinFnA) (k : FinKindA) : Prop :=
  ∀ (c : capability.Cap) (ac : Cap) (d : Bool) (σ : State Unit) (x : Cap × Cap) (σ' : State Unit),
    finKindA c = some k → CapEqA c ac → (x, σ') ∈ (Fn ac d σ).1 →
    σ'.curTime = σ.curTime ∧ σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
      σ'.machineState.timeState = σ.machineState.timeState ∧ CurKeepA σ σ'

/-- **A finaliser hook keeps `DelPpTimeA`** (module docstring). -/
theorem FinHookKA.timeA {ar : machine.Arch A} {k : FinKindA} {Fn : FinFnA}
    (H : FinHookKA st k ar th OS Fn W Wx Rd Rz) (hS : FinTimeSpecA Fn k)
    (hFr : ∀ a ms ms', Clock a ms → ms'.timeState = ms.timeState → ms'.lastMachineTime = ms.lastMachineTime →
      Clock a ms')
    (hA : ∀ (s : S) (a : A) (σ : State Unit) (G : MdbGhostA) (sl : CslotPtr) (c : capability.Cap) (ac : Cap)
      (f : Bool), DStateA st th OS s σ G → W s a σ G → AbsSlotA th sl → capA st s (cslotAddrA sl) = c →
      finKindA c = some k → getCap (Z := Unit) sl σ = ({(ac, σ)}, False) → CapEqA c ac →
      (NeedsFinCA c → (f = true ↔ isFinalCap' ac σ)) → Clock a σ.machineState →
      objects.finalise_cap st ar s a c f false ⦃ r => Clock r.2.2 σ.machineState ⦄) :
    FinHookKA st k ar th OS Fn (fun s a σ G => W s a σ G ∧ DelPpTimeA Clock a σ)
      (fun s a σ G => Wx s a σ G ∧ DelPpTimeA Clock a σ) Rd Rz := by
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf
  refine WP.spec_mono (WP.spec_and (H s a σ G sl c ac f D hW.1 hsl hc hk hg hac hf)
    (hA s a σ G sl c ac f D hW.1 hsl hc hk hg hac hf hW.2.2.1)) ?_
  rintro r ⟨⟨h1, h2, h3, σ', G', ⟨d, hd, hmem⟩, D', hc', hoth, ⟨hWn, hWx⟩, hRd, hRz⟩, hCl⟩
  obtain ⟨e1, e2, e3, ek⟩ := hS c ac d σ _ σ' hk hac hmem
  have T' : DelPpTimeA Clock r.2.2 σ' := by
    refine ⟨?_, hFr _ _ _ hCl e3 e2, ?_, hW.2.2.2.2.keepA ek (by rw [e1]; exact BitVec.le_refl _)⟩
    · unfold ValidMachineTimeA
      rw [e1, e2]
      exact hW.2.1
    · unfold CounterStepA rawNextA
      rw [e2, e3]
      exact hW.2.2.2.1
  exact ⟨h1, h2, h3, σ', G', ⟨d, hd, hmem⟩, D', hc', hoth, ⟨fun h => ⟨hWn h, T'⟩, fun h => ⟨hWx h, T'⟩⟩, hRd, hRz⟩

/-- (integration round 2) `FinHookKA.timeA` with the time facts of the finaliser given only from the states of `W`
(through `P`): `CurKeepA` is not stateless for the Reply arm (`reply_remove` donates). -/
theorem FinHookKA.timePA {ar : machine.Arch A} {k : FinKindA} {Fn : FinFnA}
    (H : FinHookKA st k ar th OS Fn W Wx Rd Rz) (P : State Unit → Prop)
    (hP : ∀ (s : S) (a : A) (σ : State Unit) (G : MdbGhostA), W s a σ G → P σ)
    (hS : ∀ (c : capability.Cap) (ac : Cap) (d : Bool) (σ : State Unit) (x : Cap × Cap) (σ' : State Unit), P σ →
      finKindA c = some k → CapEqA c ac → (x, σ') ∈ (Fn ac d σ).1 →
      σ'.curTime = σ.curTime ∧ σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
        σ'.machineState.timeState = σ.machineState.timeState ∧ CurKeepA σ σ')
    (hFr : ∀ a ms ms', Clock a ms → ms'.timeState = ms.timeState → ms'.lastMachineTime = ms.lastMachineTime →
      Clock a ms')
    (hA : ∀ (s : S) (a : A) (σ : State Unit) (G : MdbGhostA) (sl : CslotPtr) (c : capability.Cap) (ac : Cap)
      (f : Bool), DStateA st th OS s σ G → W s a σ G → AbsSlotA th sl → capA st s (cslotAddrA sl) = c →
      finKindA c = some k → getCap (Z := Unit) sl σ = ({(ac, σ)}, False) → CapEqA c ac →
      (NeedsFinCA c → (f = true ↔ isFinalCap' ac σ)) → Clock a σ.machineState →
      objects.finalise_cap st ar s a c f false ⦃ r => Clock r.2.2 σ.machineState ⦄) :
    FinHookKA st k ar th OS Fn (fun s a σ G => W s a σ G ∧ DelPpTimeA Clock a σ)
      (fun s a σ G => Wx s a σ G ∧ DelPpTimeA Clock a σ) Rd Rz := by
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf
  refine WP.spec_mono (WP.spec_and (H s a σ G sl c ac f D hW.1 hsl hc hk hg hac hf)
    (hA s a σ G sl c ac f D hW.1 hsl hc hk hg hac hf hW.2.2.1)) ?_
  rintro r ⟨⟨h1, h2, h3, σ', G', ⟨d, hd, hmem⟩, D', hc', hoth, ⟨hWn, hWx⟩, hRd, hRz⟩, hCl⟩
  obtain ⟨e1, e2, e3, ek⟩ := hS c ac d σ _ σ' (hP s a σ G hW.1) hk hac hmem
  have T' : DelPpTimeA Clock r.2.2 σ' := by
    refine ⟨?_, hFr _ _ _ hCl e3 e2, ?_, hW.2.2.2.2.keepA ek (by rw [e1]; exact BitVec.le_refl _)⟩
    · unfold ValidMachineTimeA
      rw [e1, e2]
      exact hW.2.1
    · unfold CounterStepA rawNextA
      rw [e2, e3]
      exact hW.2.2.2.1
  exact ⟨h1, h2, h3, σ', G', ⟨d, hd, hmem⟩, D', hc', hoth, ⟨fun h => ⟨hWn h, T'⟩, fun h => ⟨hWx h, T'⟩⟩, hRd, hRz⟩

/-! ## The record at a weaker arch relation (the arch route, §39) -/

variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **`JStage3TA` at a weaker arch relation**: the arch relation is read only by `XTopAtA.ar`. -/
theorem JStage3TA.mapARA (f : ∀ a h, AR a h → AR' a h)
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    JStage3TA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m :=
  { J with j := ⟨{ J.j.1 with ar := f _ _ J.j.1.ar }, J.j.2⟩ }

/-- **`DelXA` at a weaker arch relation**. -/
theorem DelXA.mapARA (f : ∀ a h, AR a h → AR' a h) {G : MdbGhostA}
    (X : DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7 s a σ G) :
    DelXA st AR' Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7 s a σ G := by
  obtain ⟨⟨Q, R, hw, Ac, Bf, stack, J⟩, h⟩ := X
  exact ⟨⟨Q, R, hw, Ac, Bf, stack, J.mapARA f⟩, h⟩

/-- The arch relation of a `DelXA` state at its (existential) hardware root. -/
theorem DelXA.arA {G : MdbGhostA} (X : DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7 s a σ G) :
    ∃ hw, AR a hw := by
  obtain ⟨⟨Q, R, hw, Ac, Bf, stack, J⟩, -⟩ := X
  exact ⟨hw, J.j.1.ar⟩

end

/-- **Two arch relations kept together** (`ArchKeepsA` field by field). -/
theorem ArchKeepsA.andA {A : Type} {ar : machine.Arch A} {AR AR2 : A → HwRootA → Prop} (K : ArchKeepsA ar AR)
    (K2 : ArchKeepsA ar AR2) : ArchKeepsA ar (fun a h => AR a h ∧ AR2 a h) where
  invPage a h asid va hh := WP.spec_and (K.invPage a h asid va hh.1) (K2.invPage a h asid va hh.2)
  invAsid a h asid hh := WP.spec_and (K.invAsid a h asid hh.1) (K2.invAsid a h asid hh.2)
  cacheOp a h op root asid va n pa hh :=
    WP.spec_and (K.cacheOp a h op root asid va n pa hh.1) (K2.cacheOp a h op root asid va n pa hh.2)
  invS2Page a h asid va hh := WP.spec_and (K.invS2Page a h asid va hh.1) (K2.invS2Page a h asid va hh.2)
  invS2Vmid a h asid hh := WP.spec_and (K.invS2Vmid a h asid hh.1) (K2.invS2Vmid a h asid hh.2)
  invHiPage a h va hh := WP.spec_and (K.invHiPage a h va hh.1) (K2.invHiPage a h va hh.2)
  invHiVs a h y hh := WP.spec_and (K.invHiVs a h y hh.1) (K2.invHiVs a h y hh.2)
  hwAccessFlag := K.hwAccessFlag

end

end Fl4ProofsA64.P3
