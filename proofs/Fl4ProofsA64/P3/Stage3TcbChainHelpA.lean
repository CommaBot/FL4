/-
P3 (aarch64, A64-P4 `tcbcfg`, CP2): **small helpers of the SetSpace / Configure chains**.

* `chgZ_keepA`: a slot that held `c` (or was lost to this chain: null, a zombie's home) keeps that disjunction across a
  `ChgZA` step.
* `JStage3A.tcbSrcCnA`: an extra-slot address of the decode is a CNode slot of the typed heap.
* `tcbSlotNeA`: a CNode slot is no TCB cap slot.
* `setSpace_specA`, `setSpace_specPre{3,0,1}A`: the spec's `invoke_tcb` of a SetSpace (`threadControlCaps` with fault
  handler, CSpace and VSpace roots) from the outcomes of its three `fl4InstallTcbCap`s.

New module; no premise.
-/
import Fl4ProofsA64.P3.Stage3TcbSetSpaceSelA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

theorem chgZ_keepA {s0 s1 : S} {y : U64} {c : capability.Cap} (h : ChgZA st s0 s1 y)
    (hy : capA st s0 y = c ∨ capA st s0 y = .Null ∨ HomeZA st s0 y) :
    capA st s1 y = c ∨ capA st s1 y = .Null ∨ HomeZA st s1 y := by
  rcases h with e | e | e
  · rcases hy with h | h | ⟨zt, k, h⟩
    · exact Or.inl (e.trans h)
    · exact Or.inr (Or.inl (e.trans h))
    · exact Or.inr (Or.inr ⟨zt, k, e.trans h⟩)
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr e)

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **An extra-slot address of the decode is a CNode slot** (module docstring). -/
theorem JStage3A.tcbSrcCnA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {x : U64} (hSC : SlotCov st OS s x) {κx : CslotPtr} (hAx : AbsSlotA Z.th κx) (hκx : cslotAddrA κx = x) :
    ∃ ps, κx.1 = specPtr ps ∧ Z.th ps = some (.cnode κx.2.length) := by
  obtain ⟨ss', ps, hss1, hss2, hss3, -⟩ := J.cnSlot_of_covA hSC
  have ess : κx = ss' := cslotAddrA_inj J.j.1.place hAx ⟨ps, hss1, Or.inl hss2⟩ (hκx.trans hss3.symm)
  subst ess
  exact ⟨ps, hss1, hss2⟩

/-- **A CNode slot is no TCB cap slot** (module docstring). -/
theorem tcbSlotNeA {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {κ0 : CslotPtr} {ps t : U64} {i : Nat}
    (hi : i < 7) (hA0 : AbsSlotA th κ0) (hc : κ0.1 = specPtr ps ∧ th ps = some (.cnode κ0.2.length))
    (hthT : th t = some .tcb) : cslotAddrA κ0 ≠ cslotAddrA (specPtr t, tcbCnodeIndex i) := fun e => by
  have hAd : AbsSlotA th (specPtr t, tcbCnodeIndex i) := ⟨t, rfl, Or.inr ⟨hthT, i, hi, rfl⟩⟩
  have h := cslotAddrA_inj hP hA0 hAd e
  have e1 : specPtr ps = specPtr t := by rw [← hc.1, h]
  have h2 := hc.2
  rw [specPtr_inj e1, hthT] at h2
  cases h2

section spec
variable {σ1 σ2 σ3 σ4 : Fl4SpecA64.State Unit} {t : ObjRef} {κs : CslotPtr} {fh0 c0 v0 : Cap × CslotPtr}

theorem setSpace_specA
    (h3 : (.ok (), σ2) ∈ ((fl4InstallTcbCap (Z := Unit) t κs 3 (some fh0)).run σ1).1)
    (h0 : (.ok (), σ3) ∈ ((fl4InstallTcbCap (Z := Unit) t κs 0 (some c0)).run σ2).1)
    (h1 : (.ok (), σ4) ∈ ((fl4InstallTcbCap (Z := Unit) t κs 1 (some v0)).run σ3).1) :
    (.ok [], σ4) ∈ ((fl4InvokeTcb (.threadControlCaps t κs (some fh0) none (some c0) (some v0) none)).run σ1).1 := by
  have hSkip (n : Nat) : fl4InstallTcbCap (Z := Unit) t κs n none = Fl4Spec.NonDetE.returnOk () := rfl
  have hFrame : fl4InstallTcbFrameCap (Z := Unit) t κs none = Fl4Spec.NonDetE.returnOk () := rfl
  simp only [fl4InvokeTcb, hSkip, hFrame]
  refine mem_bindE_okD h3 ?_
  rw [run_bind_okD (run_returnOkD () σ2)]
  refine mem_bindE_okD h0 ?_
  refine mem_bindE_okD h1 ?_
  rw [run_bind_okD (run_returnOkD () σ4)]
  rfl

theorem setSpace_specPre3A
    (h3 : (.error (), σ2) ∈ ((fl4InstallTcbCap (Z := Unit) t κs 3 (some fh0)).run σ1).1) :
    (.error (), σ2) ∈ ((fl4InvokeTcb (.threadControlCaps t κs (some fh0) none (some c0) (some v0) none)).run σ1).1 := by
  simp only [fl4InvokeTcb]
  exact mem_bindE_errD h3

theorem setSpace_specPre0A
    (h3 : (.ok (), σ2) ∈ ((fl4InstallTcbCap (Z := Unit) t κs 3 (some fh0)).run σ1).1)
    (h0 : (.error (), σ3) ∈ ((fl4InstallTcbCap (Z := Unit) t κs 0 (some c0)).run σ2).1) :
    (.error (), σ3) ∈ ((fl4InvokeTcb (.threadControlCaps t κs (some fh0) none (some c0) (some v0) none)).run σ1).1 := by
  have hSkip (n : Nat) : fl4InstallTcbCap (Z := Unit) t κs n none = Fl4Spec.NonDetE.returnOk () := rfl
  simp only [fl4InvokeTcb, hSkip]
  refine mem_bindE_okD h3 ?_
  rw [run_bind_okD (run_returnOkD () σ2)]
  exact mem_bindE_errD h0

theorem setSpace_specPre1A
    (h3 : (.ok (), σ2) ∈ ((fl4InstallTcbCap (Z := Unit) t κs 3 (some fh0)).run σ1).1)
    (h0 : (.ok (), σ3) ∈ ((fl4InstallTcbCap (Z := Unit) t κs 0 (some c0)).run σ2).1)
    (h1 : (.error (), σ4) ∈ ((fl4InstallTcbCap (Z := Unit) t κs 1 (some v0)).run σ3).1) :
    (.error (), σ4) ∈ ((fl4InvokeTcb (.threadControlCaps t κs (some fh0) none (some c0) (some v0) none)).run σ1).1 := by
  have hSkip (n : Nat) : fl4InstallTcbCap (Z := Unit) t κs n none = Fl4Spec.NonDetE.returnOk () := rfl
  simp only [fl4InvokeTcb, hSkip]
  refine mem_bindE_okD h3 ?_
  rw [run_bind_okD (run_returnOkD () σ2)]
  refine mem_bindE_okD h0 ?_
  exact mem_bindE_errD h1

end spec

end

end

end Fl4ProofsA64.P3
