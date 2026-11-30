/-
P1 (aarch64, A64-S1A gen 28, Architect 21:25Z ruling items 1–2): **MdbArmVsG's footprints and zero records at the
a64 producers' own footprints and carries** (downstream of them; the ruled `ArmQIAt` field is not added yet, see the
handoff's stop-first finding on the deletion family).

* **`SusW.tk`** (Suspend / SetSchedParams' `SusW`, hence `SspW`) and **`RunB.tk`** (the Run / VCPU family's `RunB`,
  hence `RunW`): every word is a `TkW` word, or for `RunB` an `FrCw` word at the decode's state `sd` (A64-S1A gen 30:
  `RunB`'s frame disjunct is `FrBw ∧ FrCw st OS sd`, the FrBw export).
* **`UnmMid.armVsZ`**: MdbVsUnmQ's `UnmMid` carry (Page / PageTable Unmap, Stage 1 and 2, PageTable Map's
  restart) with its `PtW Pt` words kept or zeroed (`PtZ`) is a zero step at every placement (`ArmVsZ.ofDZ`, the
  `DfW` half's `¬ AsW` by MdbArmTab's `DfW.notAsW`).
* **`sched.set_thread_state.unmMidZ`**: the caller's restart gives `UnmMid ∧ PtZ` (`PtZ.ofKeep`); MdbArmVsG's
  `PtZ.wr0` / `PtZ.zr` carry `PtZ` along `UnmMid.wr0` / `UnmMid.zr`.
* **`obj.Slot.set_cap.armVsZ`**: the in-place cap write closing an unmapping keeps a zero stretch
  (`ArmVsZ.thenOS`: `CapW` words of an `OS` slot).

Named premises: none. Case facts: none.
-/
import Fl4ProofsA64.P1.MdbArmVsG
import Fl4ProofsA64.P1.MdbVsMapC
import Fl4ProofsA64.P1.MdbRunF
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat} {sd : S}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## The non-VSpace footprints -/

/-- **A `SusW` word is a `TkW` word** (module docstring). -/
theorem SusW.tk {s0 : S} {b : U64} (h : SusW st H Cs Vc s0 b) : TkW st H Cs Vc s0 b := by
  rcases h with (h | h | h) | ⟨y, hy, e⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨y, hy, 3672#u64, by simp, e⟩))

/-- **A `RunB` word is a `TkW` word or an `FrCw` word at the decode's state** (module docstring). -/
theorem RunB.tk {s0 : S} {b : U64} (h : RunB st H Cs Vc OS sd s0 b) : TkW st H Cs Vc s0 b ∨ FrCw st OS sd b := by
  rcases h with (h | h) | ⟨y, hy, e⟩
  · exact Or.inl (SusW.tk h)
  · exact Or.inr h.2
  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨y, hy, 3664#u64, by simp, e⟩)))

/-! ## The unmapping carry -/

/-- **An `UnmMid` stretch with its `PtW Pt` words kept or zeroed is a zero step** (module docstring). -/
theorem UnmMid.armVsZ {s s1 : S} {cap : capability.Cap} {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (M : UnmMid st H Cs OS Pt Ac s s1) (Z : PtZ st Pt s s1) : ArmVsZ st H OS Vc s s1 := by
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have F : TabF st H Cs OS s := TabF.of I.del.vr q B.ly.ksw P.core0
  exact ArmVsZ.ofDZ q M.d.w (fun b hd => DfW.notAsW P.heap F I.del.vr (fun c hc => q.nodes c hc) hd) Z

/-- **The caller's restart gives `UnmMid ∧ PtZ`** (module docstring). -/
theorem sched.set_thread_state.unmMidZ {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      UnmMid st H Cs OS Pt Ac s s1 ∧ PtZ st Pt s s1 ⦄ :=
  WP.spec_mono (sched.set_thread_state.unmMid I D) fun _ h => ⟨h.1, PtZ.ofKeep h.2⟩

/-- **The in-place cap write of an `OS` slot keeps a zero stretch** (module docstring). -/
theorem obj.Slot.set_cap.armVsZ {s0 s : S} {slot : U64} (hO : OSOK H.tcbs H.omega H.frame OS) (hs : slot ∈ OS)
    (h : ArmVsZ st H OS Vc s0 s) (nc : capability.Cap) :
    obj.Slot.set_cap st slot s nc ⦃ s' => ArmVsZ st H OS Vc s0 s' ⦄ :=
  WP.spec_mono (obj.Slot.set_cap.capw (st := st) (s := s) (c := nc) ((OSOK.inOS hO).slot slot hs)) fun _ w =>
    ArmVsZ.thenOS h w (by
      rintro b (⟨t, ht, -⟩ | ⟨hb, -⟩)
      · exact absurd ht (Set.notMem_empty _)
      · exact hb)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
