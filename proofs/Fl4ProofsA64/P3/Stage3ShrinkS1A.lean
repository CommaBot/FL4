/-
P3 (aarch64, A64 Stage 7, line S1-C, E3): **the whole record at the shrunk Stage-1 ghost** — `J7A.shrinkS1A`,
`JStage3A.shrinkS1A`: `JStage3A` at `{ Z with S1 := Z.S1 \ {p} }` from `JStage3A` at `Z`, for a non-root table `p`
(`Z.Lv p ≠ 0`) that no reachable valid table descriptor of the shrunk walk names (`hno`, as `VsRelA.shrinkS1`) and
that no mapped page-table cap names (`hcaps`: `PtCapInA` is the only field that reads `S1` through the caps).

The S1 twin of the T2 arm's final tuple (`Stage3ArmPtUnmT2A`): only `j` (`JAtZAX.shrinkS1A`), `ap`, `s1`, `ptH`,
`vsVc`, `objAlloc`, `setsInH`, `unmPt`, `tabS1` / `tabExt`, `bufOff`, `devUtOff`, `ptCapIn`, `j7` read `S1`; the other
records that take `Z` whole are rebuilt field by field (they read no `S1`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.VsUniqShrinkS1A
import Fl4ProofsA64.P3.Stage3A
import Fl4ProofsA64.P3.Stage3J5A
import Fl4ProofsA64.P3.Stage3J7A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **J7 at a smaller `S1`**: only the `link` clause reads it (and `R`, supplied by the caller). -/
theorem J7A.shrinkS1A {R : Set U64 → JSlotA S} {Z : XSetsA} {S1' : Set U64} {H : Heap} {OS : Set U64} {s : S}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} (hS : S1' ⊆ Z.S1)
    (hR : ∀ Pt, R Pt Z H OS s σ m → R Pt { Z with S1 := S1' } H OS s σ m) (h : J7A st R Z H OS s σ m) :
    J7A st R { Z with S1 := S1' } H OS s σ m := by
  obtain ⟨Pt, Ub, vr, pn, ac, cc, vc, df, hi, link, sa, fu, ual, vcu, r⟩ := h
  exact ⟨Pt, Ub, vr, pn, ac, cc, vc, df, hi, fun p hp => link p (SchedPageA.shrinkS1A st hS hp), sa, fu, ual,
    vcu, hR Pt r⟩

/-- **`JStage3A` at `{ Z with S1 := Z.S1 \ {p} }`** (module docstring). -/
theorem JStage3A.shrinkS1A {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {Rj : Set U64 → JSlotA S} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st Rj) s a σ m)
    {p : U64} (hlv : Z.Lv p ≠ 0)
    (hno : ∀ w, S1EntryA Z.Pp (Z.S1 \ {p}) Z.Y (L.mem s) (L.ksb s) w → (L.mem s w &&& 3#u64) = 3#u64 →
      dTabA (L.mem s w) ≠ p)
    (hcaps : ∀ y, IsSlotA Z.th y → ∀ asid va : U64, capAtA (L.mem s) y ≠ .PageTable p true asid va)
    (hR : ∀ Pt, Rj Pt Z H OS s σ m → Rj Pt { Z with S1 := Z.S1 \ {p} } H OS s σ m) :
    JStage3A st AR { Z with S1 := Z.S1 \ {p} } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st Rj)
      s a σ m := by
  have hS : Z.S1 \ {p} ⊆ Z.S1 := fun _ h => h.1
  exact
    { J with
      j := J.j.shrinkS1A hlv hno
      ap := { J.ap with vs := fun b hb => J.ap.vs b (VsFootA.monoS1 hS hb) }
      s1 := fun _ h => J.s1 h.1
      ptH := fun q hq => J.ptH q (by rcases hq with h | h; exact Or.inl h; exact Or.inr h.1)
      objAlloc := fun p0 bytes hp0 => J.objAlloc p0 bytes (JointObjectA.monoS1A hS hp0)
      vsVc := fun b hb => J.vsVc b (VsFootA.monoS1 hS hb)
      sr := { J.sr with rest := ⟨J.sr.rest.rq, J.sr.rest.rqDom, J.sr.rest.rel, J.sr.rest.consumed, J.sr.rest.repr,
        J.sr.rest.curDom, J.sr.rest.domTime, J.sr.rest.prio, J.sr.rest.scMem, J.sr.rest.refillMax⟩ }
      setsInH := SetsInHA.shrinkS1A hS J.setsInH
      deadExt := { J.deadExt with }
      unmPt := J.unmPt.shrinkS1A
      tabS1 := fun q hq => (J.tabS1 q hq.1).shrinkS1A
      tabExt := J.tabExt.shrinkS1A
      bufOff := J.bufOff.shrinkS1A hS
      devUtOff := { J.devUtOff with
        obj := fun u hu q b fi hc p0 bytes hp0 => J.devUtOff.obj u hu q b fi hc p0 bytes (JointObjectA.monoS1A hS hp0) }
      ptCapIn := fun y hy ptr asid va hc => by
        rcases J.ptCapIn y hy ptr asid va hc with ⟨h1, h2⟩ | h
        · have hne : ptr ≠ p := fun e => hcaps y hy asid va (by rw [← e]; exact hc)
          exact Or.inl ⟨⟨h1, fun e => hne (Set.mem_singleton_iff.1 e)⟩, h2⟩
        · exact Or.inr h
      j5 := J.j5
      j7 := J.j7.shrinkS1A hS hR }

end

end

end Fl4ProofsA64.P3
