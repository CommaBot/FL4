/-
P3 (AArch64, Stage 6 `dev`, D2): **`utCreate_recDevA`** -- the creation of a device Untyped / frame retype without a
reset, with the whole record after it, relation level, from the creation start (after the caller's restart write).
It is `utCreate_recA` at `dev = true`, minus what a device retype does not do (no TCB, VCPU or `HighVSpace`: `hVP`,
`hKt`, `hK0`, `hkw` are not needed; no new typed-heap object, no new slot, no new IPC / scheduler object: `Z` changes
only in its CDT ghost `G` (`utDevZA`), `H`, `OS`, `U`, `Ac` and the multi-core view `m` are kept).

The two stages of `P3/UtDevSpecA`: `JStage3A.of_devNewA` (the slot writes, at the spec state `σ1` before the data
pages) and `JStage3A.of_dpGrowA` (the new device data pages).

No named premise beyond those of `utCreate_recA`. New module.
-/
import Fl4ProofsA64.P3.UtDevRecA
import Fl4ProofsA64.P3.UtDevKeepA
import Fl4ProofsA64.P3.CnSlotSbA
import Fl4ProofsA64.P3.Stage3CapBufA
import Fl4ProofsA64.P3.Stage3Rec5A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **The sets after a device creation**: the ghost chains grow, nothing else. -/
abbrev utDevZA (Z : XSetsA) (slot dest off win : U64) : XSetsA :=
  { Z with G := ⟨utGA slot (djA dest off) Z.G.chains win.val, utPA slot (djA dest off) Z.G.par win.val⟩ }

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N Ep Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s s2 : S} {a : A} {σ2 : State Unit} {m : McState}

/-- **The heap after a device creation is the heap before.** -/
theorem utEnd_heapDevA {H0 H1 H' : Heap} {Cs OS0 OS1 : Set U64} {s0 s1 s' : S} {slot p sb : U64} {lo hi : Nat}
    {aligned nt us dest off win : U64}
    (U : UtEnd st H0 Cs OS0 s0 slot p sb true H1 H' OS1 s1 s' lo hi aligned nt us dest off win) : H' = H1 := by
  funext q
  cases hq : H' q with
  | none =>
    cases hh : H1 q with
    | none => rfl
    | some k => rw [U.grow q k hh] at hq; cases hq
  | some k =>
    rcases U.ex q k hq with h | ⟨h, -⟩
    · exact h.symm
    · cases h

/-- **A device Untyped's window is clear of the record's objects, nodes and state block.** -/
theorem utDev_winClrA {Z : XSetsA} {s : S} {ia ie : Nat} {x p sb fi : U64} {lo hi : Nat}
    (D : DevUtOffA st Z H OS ia ie s) (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi true)
    (h1 : p.val ≤ lo) (h2 : hi ≤ p.val + 2 ^ sb.val) : UtClrA st Z H s lo hi := by
  have r := D.ks x hx p sb fi hc
  refine ⟨fun q bytes hj => ?_, fun c hc' => ?_, ?_⟩
  · rcases D.obj x hx p sb fi hc q bytes hj with g | g <;> omega
  · rcases r.1 c hc' with g | g <;> omega
  · rcases r.2 with g | g <;> omega

/-- `StateRelA` before the new data pages: the typed heap's objects are off the new addresses. -/
theorem DpGrowA.stateRelA {σ σ' : State Unit} {P : ObjRef → Prop} {d : KernelObject} (G : DpGrowA σ σ' P d)
    {th : TypedHeapA} {mem : U64 → U64} (hth : ∀ p, th p ≠ none → ¬ P (specPtr p)) (h : StateRelA th mem σ') :
    StateRelA th mem σ where
  cnode := fun p r hp => by
    obtain ⟨cs, e, w, r'⟩ := h.cnode p r hp
    exact ⟨cs, by rw [← G.off _ (hth p (by rw [hp]; simp))]; exact e, w, r'⟩
  tcb := fun t ht => by
    obtain ⟨x, e, r'⟩ := h.tcb t ht
    exact ⟨x, by rw [← G.off _ (hth t (by rw [ht]; simp))]; exact e, r'⟩

theorem CdtRelA.ofEqA {S : Type} {st : machine.Store S} [L : LawfulStore st] {th : TypedHeapA} {s : S}
    {σ σ' : State Unit} {G : MdbGhostA} (h : CdtRelA st th s σ G) (hc : σ'.cdt = σ.cdt)
    (ho : σ'.isOriginalCap = σ.isOriginalCap) : CdtRelA st th s σ' G where
  tree := h.tree
  cdt := fun sl hs => by rw [hc]; exact h.cdt sl hs
  cdt_slot := fun sl q e => h.cdt_slot sl q (by rw [← hc]; exact e)
  orig := fun sl hs => by rw [ho]; exact h.orig sl hs
  par_slot := h.par_slot
  prev := h.prev

end

end

end Fl4ProofsA64.P3