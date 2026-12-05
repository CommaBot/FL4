/-
P3 (AArch64, delete hooks, contract §37 item 4 / §39): **the six VSpace finaliser hooks at `W ∧ DelPpTimeA`**
(`W` the `DelXA6` loop record).

The concrete finaliser keeps the clock relation (`FinHookKA.timeA`'s `hA`) by the hook itself, run at the arch relation
`AR' a h := AR a h ∧ Clock a σ.machineState` for the entry's `σ`: `ArchKeepsA` at `AR'` is `ArchKeepsA.andA K
(DelArchA.clockK)`, `DelArchA` at `AR'` from the `Clock` fields, the record at `AR'` by `JStage3TA.setArA`, and the
post's record gives `AR'` at the final arch state (**`FinHookKA.clockOfA`**). The spec side is `finTimeSpec_vsA`.

* **`finHookFrameTA`**, **`finHookPtTA`**, **`finHookPml4TA`**, **`finHookHighTA`**, **`finHookEptTA`**,
  **`finHookPoolTA`**.

Named premises: the hooks' own, and [P] `DelArchA`'s `Clock` fields (§36 ruling, "`Clock` in `DelArchA`"). New module.
-/
import Fl4ProofsA64.P3.DelTimeSpecA
import Fl4ProofsA64.P3.FinHookFrameA
import Fl4ProofsA64.P3.FinHookPtA
import Fl4ProofsA64.P3.FinHookRootKA
import Fl4ProofsA64.P3.FinHookPoolA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Sched Fl4Spec
  Fl4SpecA64

noncomputable section

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **`JStage3TA` at another arch relation holding at the record's own arch state.** -/
theorem JStage3TA.setArA {AR' : A → HwRootA → Prop}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) (h : AR' a Z.hw) :
    JStage3TA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m :=
  { J with j := ⟨{ J.j.1 with ar := h }, J.j.2⟩ }

/-- **The loop invariant with a fact about the arch state added to the arch relation.** -/
theorem DelJWQA.andArA {C : A → Prop} {s0 : S} {G : MdbGhostA}
    (W : DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7) s a σ G) (hC : C a) :
    DelJWQA st s0 (DelXA6G st Ag (fun a h => AR a h ∧ C a) Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7) s a σ G := by
  obtain ⟨sc, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, h⟩ := W
  exact ⟨sc, ⟨Q, R, hw, Ac, Bf, stack, J.setArA ⟨J.j.1.ar, hC⟩, X⟩, h⟩

/-- `DelBufOffA` at a stronger arch relation. -/
theorem DelBufOffA.andArA {C : A → Prop}
    (h : DelBufOffA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n J5 J7) :
    DelBufOffA st (fun a h => AR a h ∧ C a) Z H OS U Pp Tb Lv ia ie N E Rp κ n J5 J7 :=
  fun Q R hw G Ac Bf stack m s a σ J => h Q R hw G Ac Bf stack m s a σ (J.mapARA fun _ _ h => h.1)

/-- **`DelArchA` at `AR ∧ Clock · ms`.** -/
theorem DelArchA.andClockA {ar : machine.Arch A} {Clock : A → MachineState → Prop} (Da : DelArchA st ar AR Clock)
    (ms : MachineState) : DelArchA st ar (fun a h => AR a h ∧ Clock a ms) Clock :=
  { Da with
    fpuRelease := fun a h t hh => WP.spec_and (Da.fpuRelease a h t hh.1) (Da.clockFpu a ms t hh.2)
    vmRoot := fun s a h t hh => WP.spec_mono (WP.spec_and (Da.vmRoot s a h t hh.1) (Da.clockVm s a ms t hh.2))
      fun _ ⟨⟨h', e⟩, c⟩ => ⟨h', e, c⟩
    arIrqMask := fun a h i b hh => WP.spec_and (Da.arIrqMask a h i b hh.1) (Da.clockIrqMask a ms i b hh.2)
    arIrqFree := fun a h i hh => WP.spec_and (Da.arIrqFree a h i hh.1) (Da.clockIrqFree a ms i hh.2) }

variable {th : TypedHeapA}

/-- **The concrete finaliser keeps a fact about the arch state** that a hook at `AR ∧ C` gives back (module
docstring). -/
theorem FinHookKA.clockOfA {ar : machine.Arch A} {k : FinKindA} {Fn : FinFnA} {C : A → Prop} {s0 : S}
    {J7x : JSlotA S} {Rd Rz : S → A → State Unit → MdbGhostA → U64 → Prop}
    (H' : FinHookKA st k ar Z.th OS Fn
      (DelJWQA st s0 (DelXA6G st Ag (fun a h => AR a h ∧ C a) Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7))
      (DelJWQA st s0 (DelXA6G st Ag (fun a h => AR a h ∧ C a) Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7x)) Rd Rz)
    (s : S) (a : A) (σ : State Unit) (G : MdbGhostA) (sl : CslotPtr) (c : capability.Cap) (ac : Cap) (f : Bool)
    (D : DStateA st Z.th OS s σ G)
    (W : DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7) s a σ G) (hsl : AbsSlotA Z.th sl)
    (hc : capA st s (cslotAddrA sl) = c) (hk : finKindA c = some k) (hg : getCap (Z := Unit) sl σ = ({(ac, σ)}, False))
    (hac : CapEqA c ac) (hf : NeedsFinCA c → (f = true ↔ isFinalCap' ac σ)) (hC : C a) :
    objects.finalise_cap st ar s a c f false ⦃ r => C r.2.2 ⦄ := by
  refine WP.spec_mono (H' s a σ G sl c ac f D (W.andArA hC) hsl hc hk hg hac hf) ?_
  rintro r ⟨-, -, -, σ', G', -, -, -, -, ⟨hn, hx⟩, -, -⟩
  by_cases hr : RmOKA r.1.1 (cslotAddrA sl)
  · obtain ⟨_, h⟩ := (hx hr).2.toDelXA.arA; exact h.2
  · obtain ⟨_, h⟩ := (hn hr).2.toDelXA.arA; exact h.2

variable {ar : machine.Arch A} {Clock : A → MachineState → Prop}

/-- **The Frame hook at `W ∧ DelPpTimeA`**. -/
theorem finHookFrameTA [PlainStore st] (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (K : ArchKeepsA ar AR)
    (Da : DelArchA st ar AR Clock) (hIpa : ∀ a, S2IpaE ar a) (s0 : S)
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s0))
    (hbf : DelBufOffA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa)))
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop) :
    FinHookKA st .frame ar Z.th OS fl4FinaliseCap
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st (J7R2A st ar hPl.ipa))) s a σ G ∧ DelPpTimeA Clock a σ)
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st J7R2tA)) s a σ G ∧ DelPpTimeA Clock a σ)
      (DelRdXA st ar Z H OS hPl.ipa Rv) (DelRzA st) := by
  refine FinHookKA.timeA (finHookFrameA hA hPl K hIpa s0 hT hbf Rv) (finTimeSpec_vsA (by simp)) Da.clockFr ?_
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl
  exact FinHookKA.clockOfA (C := fun a => Clock a σ.machineState)
    (finHookFrameA hA hPl (K.andA (Da.clockK σ.machineState)) hIpa s0 hT hbf.andArA Rv)
    s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl

/-- **The PageTable hook at `W ∧ DelPpTimeA`**. -/
theorem finHookPtTA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (K : ArchKeepsA ar AR)
    (Da : DelArchA st ar AR Clock) (hIpa : ∀ a, S2IpaE ar a) (s0 : S)
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s0))
    (hbf : DelBufOffA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa)))
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop) :
    FinHookKA st .pageTable ar Z.th OS fl4FinaliseCap
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st (J7R2A st ar hPl.ipa))) s a σ G ∧ DelPpTimeA Clock a σ)
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st J7R2tA)) s a σ G ∧ DelPpTimeA Clock a σ)
      (DelRdXA st ar Z H OS hPl.ipa Rv) (DelRzA st) := by
  refine FinHookKA.timeA (finHookPtA hA hPl K hIpa s0 hT hbf Rv) (finTimeSpec_vsA (by simp)) Da.clockFr ?_
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl
  exact FinHookKA.clockOfA (C := fun a => Clock a σ.machineState)
    (finHookPtA hA hPl (K.andA (Da.clockK σ.machineState)) hIpa s0 hT hbf.andArA Rv)
    s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl

/-- **The Pml4 hook at `W ∧ DelPpTimeA`**. -/
theorem finHookPml4TA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (K : ArchKeepsA ar AR)
    (Da : DelArchA st ar AR Clock) (s0 : S)
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s0))
    (hbf : DelBufOffA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa)))
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop) :
    FinHookKA st .pml4 ar Z.th OS fl4FinaliseCap
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st (J7R2A st ar hPl.ipa))) s a σ G ∧ DelPpTimeA Clock a σ)
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st J7R2tA)) s a σ G ∧ DelPpTimeA Clock a σ)
      (DelRdXA st ar Z H OS hPl.ipa Rv) (DelRzA st) := by
  refine FinHookKA.timeA (finHookPml4A hA hPl K Da s0 hT hbf Rv) (finTimeSpec_vsA (by simp)) Da.clockFr ?_
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl
  exact FinHookKA.clockOfA (C := fun a => Clock a σ.machineState)
    (finHookPml4A hA hPl (K.andA (Da.clockK σ.machineState)) (Da.andClockA σ.machineState) s0 hT hbf.andArA Rv)
    s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl

/-- **The HighVSpace hook at `W ∧ DelPpTimeA`**. -/
theorem finHookHighTA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (K : ArchKeepsA ar AR)
    (Da : DelArchA st ar AR Clock) (s0 : S)
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s0))
    (hbf : DelBufOffA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa)))
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop) :
    FinHookKA st .highVSpace ar Z.th OS fl4FinaliseCap
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st (J7R2A st ar hPl.ipa))) s a σ G ∧ DelPpTimeA Clock a σ)
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st J7R2tA)) s a σ G ∧ DelPpTimeA Clock a σ)
      (DelRdXA st ar Z H OS hPl.ipa Rv) (DelRzA st) := by
  refine FinHookKA.timeA (finHookHighA hA hPl K Da s0 hT hbf Rv) (finTimeSpec_vsA (by simp)) Da.clockFr ?_
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl
  exact FinHookKA.clockOfA (C := fun a => Clock a σ.machineState)
    (finHookHighA hA hPl (K.andA (Da.clockK σ.machineState)) (Da.andClockA σ.machineState) s0 hT hbf.andArA Rv)
    s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl

/-- **The Ept hook at `W ∧ DelPpTimeA`**. -/
theorem finHookEptTA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (K : ArchKeepsA ar AR)
    (Da : DelArchA st ar AR Clock) (s0 : S)
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s0))
    (hbf : DelBufOffA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa)))
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop) :
    FinHookKA st .ept ar Z.th OS fl4FinaliseCap
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st (J7R2A st ar hPl.ipa))) s a σ G ∧ DelPpTimeA Clock a σ)
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st J7R2tA)) s a σ G ∧ DelPpTimeA Clock a σ)
      (DelRdXA st ar Z H OS hPl.ipa Rv) (DelRzA st) := by
  refine FinHookKA.timeA (finHookEptA hA hPl K Da s0 hT hbf Rv) (finTimeSpec_vsA (by simp)) Da.clockFr ?_
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl
  exact FinHookKA.clockOfA (C := fun a => Clock a σ.machineState)
    (finHookEptA hA hPl (K.andA (Da.clockK σ.machineState)) (Da.andClockA σ.machineState) s0 hT hbf.andArA Rv)
    s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl

/-- **The AsidPool hook at `W ∧ DelPpTimeA`**. -/
theorem finHookPoolTA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (K : ArchKeepsA ar AR)
    (Da : DelArchA st ar AR Clock) (s0 : S) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s0))
    (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s0) (peAF y j))
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop) :
    FinHookKA st .asidPool ar Z.th OS fl4FinaliseCap
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st (J7R2A st ar hPl.ipa))) s a σ G ∧ DelPpTimeA Clock a σ)
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st J7R2tA)) s a σ G ∧ DelPpTimeA Clock a σ)
      (DelRdXA st ar Z H OS hPl.ipa Rv) (DelRzA st) := by
  refine FinHookKA.timeA (finHookPoolA hA hPl K Da s0 hT hYAs Rv) (finTimeSpec_vsA (by simp)) Da.clockFr ?_
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl
  exact FinHookKA.clockOfA (C := fun a => Clock a σ.machineState)
    (finHookPoolA hA hPl (K.andA (Da.clockK σ.machineState)) (Da.andClockA σ.machineState) s0 hT hYAs Rv)
    s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl

end

end

end Fl4ProofsA64.P3
