/-
P3 (AArch64): the affinity effect of the cross-core thread Bind branch.
FL4's `bind_tcb` migrates the TCB to its new SC's core. The x86
`ScBind.bind_tcb_refines` handles a single core, where migration is a no-op.
The AArch64 proof needs the changed affinity in the multicore view.
-/
import Fl4ProofsA64.P3.ScSwitchA
import Fl4ProofsA64.P1.ScAff
open Aeneas Aeneas.Std

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

/-- A successful binding that moves a TCB to a different core cannot keep the
same `m.tcbAffinity`. The new SC binding and `ScAff` describe the migration
post-state, with the SC's core still fixed by `κ`. -/
theorem sc_bind_migration_no_same_viewA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {Z Z' : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ σ' : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ)
    {sc t : U64} (ht : t ∈ Z.T) (ht' : t ∈ Z'.T) (hc : sc ∈ Z.C) (hc' : sc ∈ Z'.C)
    (hne : L.mem s (affA t) ≠ L.mem s (scCoreA sc)) (h0 : sc ≠ 0#u64)
    (hbind : L.mem s' (scA t) = sc) (ha : ScAff st Z'.T s') :
    ¬ SchedSRA st Z' m κ s' σ' := by
  intro H'
  have hm := ha.core_eq ht' (by rw [hbind]; exact h0)
  rw [hbind, H.aff_eq H' ht ht', H'.scCore sc hc', ← H.scCore sc hc] at hm
  exact hne hm

end Fl4ProofsA64.P3.Sched
