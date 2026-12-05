/-
P3 (aarch64, A64-P3-IPC gen 4, ruling item 4): **the CNode CancelBadgedSends step** (label 26 of the A64 front end's
numbering, `.cnodeCancelBadgedSends`), as a standalone adapter in the shape of x86's `XCancelBadgedHyp`
(`P3/IpcCancelBadged.xCancelBadged`), on `EpStateRel ∧ SR` over `SchedOpsEA`: FL4 sets the caller `Restart`, then runs
`cancel_badged_sends`; the spec's `cancel_badged_sends` runs from the state after its own restart of the caller.

* `not_ep_queued` (x86 `IpcRel.not_ep_queued`): a TCB whose state code is below 3 (`Inactive` / `Running` / `Restart`)
  is in no endpoint queue (queued threads carry code 3 or 4, `EpObjRel.queue`).
* **`restart_cancel_badged_rel`**: the restart, then gen 4's `cancel_badged_rel` (spec not failing).

Not wired into `JAtZA` / `CnodeFrontA` (ruling: held until the coordinated S3/IPC merge); the wiring then instantiates
`SR` with `JAtZA`'s scheduler part and takes the caller running (`hrun`, gen 5: `Running`, for `NoBlockE`) from the
decode site, as x86's `cn_cancel_topX`. Hypotheses: `EPlaced`, the caller in `T`, the endpoint in `E`, `hrun`, the spec's restart outcome
`hst`; (gen 7) the endpoint's queued threads on the current core (`hon`, for `cancel_badged_rel`); the interface. No
named premise.
-/
import Fl4ProofsA64.P3.EpCancelA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {SR : S → Fl4SpecA64.State Unit → Prop}

/-- A TCB with a state code below 3 is in no endpoint queue (x86 `IpcRel.not_ep_queued`). -/
theorem not_ep_queued {m : U64 → U64} {σ : Fl4SpecA64.State Unit} (hR : EpStateRel T E R Bf m σ) {t : U64}
    (ht : t ∈ T) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) (hrun : tsCode x.tcbState < 3) :
    ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue := by
  intro e he z hz hm
  obtain ⟨xs, -, hxs, hB⟩ := (hR.at_ep he hz).queue
  rw [hxs, List.mem_map] at hm
  obtain ⟨y, hy, ey⟩ := hm
  have := specPtr_inj ey
  subst this
  have hst := (hR.at_tcb ht hk).st
  rcases (hB y hy).2 with h | h <;> omega

set_option maxHeartbeats 4000000 in
/-- **CancelBadgedSends's IPC step** (x86 `xCancelBadged`'s leaf): FL4's restart of the caller then
`cancel_badged_sends p b`, against the spec's `cancel_badged_sends` from the state `σ1` after the spec's restart; the
spec does not fail. -/
theorem restart_cancel_badged_rel (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {ct : U64} (hct : ct ∈ T)
    {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr ct) = some (.tcb xt)) (hrun : xt.tcbState = .running)
    {p : U64} (hp : p ∈ E) (b : U64) {σ1 : Fl4SpecA64.State Unit}
    (hst : Fl4SpecA64.setThreadState (Z := Unit) (specPtr ct) .restart σ = ({((), σ1)}, False))
    (hon : ∀ z, σ.kheap (specPtr p) = some (.endpoint z) → ∀ t ∈ T, specPtr t ∈ z.epQueue →
      L.mem s (affA t) = L.cpu s) :
    (do
      let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
      endpoint.cancel_badged_sends st s1 p b) ⦃ s' =>
      ¬ (Fl4SpecA64.cancelBadgedSends (Z := Unit) (specPtr p) b.bv σ1).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.cancelBadgedSends (Z := Unit) (specPtr p) b.bv σ1).1 ∧
        EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ⦄ := by
  rw [setThreadState_eq .restart hkt] at hst
  have hσ1 : σ1 = stsAct (updK σ (specPtr ct) (.tcb { xt with tcbState := .restart })) (specPtr ct) :=
    (congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hst))).symm
  subst hσ1
  have hcode : sched.TS_RESTART.val = tsCode .restart := by unfold sched.TS_RESTART; rfl
  refine WP.spec_bind (set_thread_state_rel hO hP s σ hR hSR hct hkt
    (not_ep_queued hR hct hkt (by rw [hrun]; decide)) .restart (by decide) sched.TS_RESTART hcode
    (NoBlockE.updT hkt _ (Or.inr (Or.inl ⟨rfl, (by rw [hrun]; exact fun h => by cases h),
      Or.inl (Or.inl (by rw [hrun]; rfl))⟩)))) ?_
  rintro s1 ⟨hR1, hS1⟩
  refine cancel_badged_rel hO hP s1 _ hR1 hS1 hp b fun z hz t ht hm =>
    (hO.coreKeep _ _ _ _ hSR hS1).onCore ht (hon z ?_ t ht hm)
  rw [stsAct_kheap, updK_kheap] at hz
  by_cases hpc : specPtr p = specPtr ct
  · rw [hpc, Function.update_self] at hz; cases hz
  · rwa [Function.update_of_ne hpc] at hz

end

end Fl4ProofsA64.P3.Endp
