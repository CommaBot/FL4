/-
P3 (AArch64): the timeout-message SC update at the IPC and MCS join.

A timeout-faulted sender cannot be any core's idle thread. Its SC therefore has its native spec name.
The update touches only the SC's consumed word and preserves the idle TCBs.

No named premises. The time conversion laws are those of `update_consumed_tcbA`.
-/
import Fl4ProofsA64.P3.EpFaultTmoA
import Fl4ProofsA64.P3.ScIdleA
import Fl4ProofsA64.P3.ScConsA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Sched

noncomputable section

/-- The idle TCBs on every platform core exist and have no fault. -/
def IdleNoFaultA (m : McState) (σ : State Unit) : Prop :=
  ∀ c < fl4A64Platform.numNodes, ∃ x, σ.kheap (m.idleThreadOf c) = some (.tcb x) ∧ x.tcbFault = none

theorem IdleNoFaultA.notIdle {m : McState} {σ : State Unit} (hi : IdleNoFaultA m σ)
    {t : ObjRef} {x : Tcb} {b : Word} (hk : σ.kheap t = some (.tcb x)) (hf : x.tcbFault = some (.timeout b)) :
    ∀ c < fl4A64Platform.numNodes, t ≠ m.idleThreadOf c := by
  intro c hc e
  obtain ⟨xi, hki, hfi⟩ := hi c hc
  rw [e, hki] at hk
  cases hk
  rw [hfi] at hf
  cases hf

/-- The MCS heap frame keeps every idle TCB's fault field. -/
theorem IdleNoFaultA.of_skeep {m : McState} {σ σ' : State Unit} (hi : IdleNoFaultA m σ)
    (hkeep : SKeepA σ σ') : IdleNoFaultA m σ' := by
  intro c hc
  obtain ⟨x, hx, hf⟩ := hi c hc
  obtain ⟨y, hy, sc, rfl⟩ := hkeep.tcb _ x hx
  exact ⟨_, hy, hf⟩

/-- The timeout-update field at the scheduler relation with the idle no-fault invariant. -/
theorem timeoutScOpA_of_sched {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {E R : Set U64} {Bf : Set (U64 × Word)}
    (hscOut : ∀ s σ, SchedSRA st Z m κ s σ → ∀ a, EFoot Z.T E R Bf a → ¬ ScFootA Z.C m σ a)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    TimeoutScOpA st ar Z.T E R Bf (fun s σ => SchedSRA st Z m κ s σ ∧ IdleNoFaultA m σ) := by
  constructor
  intro s a σ t _ ⟨H, hi⟩ ht x b hk hf h0
  have hname := H.scName_of_notIdle ht h0 (hi.notIdle hk hf)
  obtain ⟨_, hup⟩ := update_consumed_tcbA H a ht h0 hmax (htu a)
  refine WP.spec_mono hup ?_
  rintro r ⟨y, n, v, hky, hspec, _, hw, H'⟩
  let p := scNameA m (L.mem s (scA t))
  let σ' := updKSc σ p (.schedContext { y with scConsumed := v.bv } n)
  have hkeep : ∀ q o, σ.kheap q = some o → (∀ z k, o ≠ .schedContext z k) → σ'.kheap q = some o := by
    intro q o hq ho
    have hne : q ≠ p := by
      intro eq
      change σ.kheap p = _ at hky
      rw [eq, hky] at hq
      cases hq
      exact ho y n rfl
    simp [σ', updKSc, hne, hq]
  have hview : KView σ σ' := by
    refine ⟨?_, ?_, ?_, rfl⟩
    · exact fun q z hz => hkeep q _ hz (by intro z k e; cases e)
    · exact fun q z hz => ⟨z, hkeep q _ hz (by intro z k e; cases e), rfl⟩
    · exact fun q z hz => ⟨z, hkeep q _ hz (by intro z k e; cases e), rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨σ', ?_, ?_, hview, H', hi.of_skeep (SKeepA.of_obj hkeep)⟩
  · rw [← hname]; exact hspec
  · intro w hwA hwE
    exact hw.2.2 w hwA (fun hwSc => hscOut s σ H w hwE ⟨_, H.rest.scMem t ht h0, y, n, hky, hwSc⟩)

/-- The specification's `w0` TCBs start without faults. -/
theorem w0_idleNoFaultA {kb ib now : U64} {nc : Nat} (hL : BootLayA ib nc)
    (hnn : fl4A64Platform.numNodes ≤ nc) : IdleNoFaultA (bootMA ib nc) (bootSA kb ib nc now) := by
  intro c hc
  have hcn := lt_of_lt_of_le hc hnn
  exact ⟨_, bootKA_tcb hL hcn, rfl⟩

/-- The specification's `w1` retains the idle TCBs and their empty faults. -/
theorem w1_idleNoFaultA {kb ib now sl : U64} {nc : Nat} (hL : BootLayA ib nc)
    (P : Fl4ProofsA64.P1.W7.R.ST.BootWit.BootLay1 kb ib nc) (hnn : fl4A64Platform.numNodes ≤ nc) :
    IdleNoFaultA (w1MA ib nc) (w1SA kb ib nc now sl) := by
  intro c hc
  have hcn := lt_of_lt_of_le hc hnn
  exact ⟨_, w1KA_idle hL P hcn, rfl⟩

end
end Fl4ProofsA64.P3.Endp
