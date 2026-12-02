/-
P3 (aarch64, A64-P3-MCS gen 8): **`ScInvA` at boot** (`w0`: `bootSA` / `bootMA`; `w1`: `w1SA` / `w1MA`), with
idle SCs excluded from `ScInvA.rr` (ruling 00:50Z: l4v's boot idle SC, `JBootA.idleScObjA`, has the single refill
`⟨0, 0⟩` and is never round-robin charged; `NotIdleScA`).

* `bootKA_scA`: a boot SC has period 0, refills, and is some core's idle SC (`¬ NotIdleScA`), given
  `nc ≤ numNodes` (`hnc`: the booted cores are platform cores; `NotIdleScA` quantifies below
  `fl4A64Platform.numNodes`, S3's boot below `nc`).
* `bootKA_backA`: an idle TCB's SC is bound back to it (x86 `Inv.back` at boot).
* **`boot_scInvA`**: `ScInvA (bootMA ib nc) (bootSA kb ib nc now mt)` (no notification, empty release queue).
* **`w1_scInvA`**: `ScInvA (w1MA ib nc) (w1SA kb ib nc now mt sl)`; `w1` adds the root TCB and the root SC
  (`rootScA now sl`: period 0, refills `⟨now, sl⟩, ⟨now, 0⟩`), whose `RRokA` needs `MIN_BUDGET ≤ sl` (`hsl`, the
  boot time slice).

Gen 11 (ruling 02:05Z): `ScInvA.tcbScNotIdle` at both: vacuous at `w0` (its TCBs are the idle threads); at `w1`
the root TCB's SC is not idle (**`w1_rootSc_notIdleA`**), which needs every platform core booted (`hnn :
numNodes ≤ nc`: otherwise an unbooted core `c ∈ [nc, numNodes)`'s idle-SC address `idle_base + 8192 c + 4096` may
be the root SC's, which `BootLayA` / `BootLay1` allow).

No named premise; `hnc` / `hnn` / `hsl` are hypotheses on the boot constants (open question in the handoff).
-/
import Fl4ProofsA64.P3.ScGlueA
import Fl4ProofsA64.P3.JEntW1A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

section
variable {kb ib now mt sl : U64} {nc : Nat}

/-- A boot SC has period 0 and refills, and is an idle SC. -/
theorem bootKA_scA (hnc : nc ≤ Fl4SpecA64.fl4A64Platform.numNodes) {p : Fl4SpecA64.ObjRef}
    {y : Fl4SpecA64.SchedContext} {n : Nat} (h : bootKA kb ib nc now mt p = some (.schedContext y n)) :
    y.scPeriod = 0 ∧ y.scRefills ≠ [] ∧ ¬ NotIdleScA (bootMA ib nc) p := by
  unfold bootKA at h
  split_ifs at h with h1 h2 h3
  · cases h; exact ⟨rfl, by simp [idleScObjA], fun hn => hn.1 h1⟩
  · cases h
  · cases h
    obtain ⟨c, -, hc, rfl⟩ := h3
    exact ⟨rfl, by simp [idleScObjA], fun hn => hn.2 c (by omega) rfl⟩
  · cases h

/-- An idle TCB's SC is bound back to it. -/
theorem bootKA_backA (hL : BootLayA ib nc) {u q : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb}
    (hx : bootKA kb ib nc now mt u = some (.tcb x)) (hq : x.tcbSchedContext = some q) :
    ∃ y n, bootKA kb ib nc now mt q = some (.schedContext y n) ∧ y.scTcb = some u := by
  rcases bootKA_cases hL hx with ⟨c, hc, rfl, -⟩ | ⟨_, e⟩ | e
  · rw [bootKA_tcb hL hc] at hx; cases hx; cases hq
    by_cases h0 : c = 0
    · subst h0; rw [bootRen0 hL]; exact ⟨_, _, bootKA_sc0 hL, rfl⟩
    · rw [bootRen hL (Nat.pos_of_ne_zero h0) hc]
      exact ⟨_, _, bootKA_sc hL (Nat.pos_of_ne_zero h0) hc, rfl⟩
  · cases e
  · cases e

/-- **`ScInvA` at `w0`** (module docstring). -/
theorem boot_scInvA (hL : BootLayA ib nc) (hnc : nc ≤ Fl4SpecA64.fl4A64Platform.numNodes) :
    ScInvA (bootMA ib nc) (bootSA kb ib nc now mt) where
  refills _ _ _ h _ hp := absurd (bootKA_scA hnc h).1 hp
  rr _ _ _ h _ _ := ⟨(bootKA_scA hnc h).2.1, fun hn => absurd hn (bootKA_scA hnc h).2.2⟩
  ntfnIdle _ _ h := by rcases bootKA_cases hL h with ⟨_, _, _, _, e⟩ | ⟨_, e⟩ | e <;> cases e
  ntfnIdleOf _ _ h := by rcases bootKA_cases hL h with ⟨_, _, _, _, e⟩ | ⟨_, e⟩ | e <;> cases e
  relSc _ hu := by cases hu
  sorted := List.Pairwise.nil
  back _ _ _ hx hp := bootKA_backA hL hx hp
  tcbScNotIdle _ _ _ hx _ hi := by
    rcases bootKA_cases hL hx with ⟨c, hc, rfl, -⟩ | ⟨_, e⟩ | e
    · exact (hi c (by omega) rfl).elim
    · cases e
    · cases e

/-- The root SC's refills are `RRokA` when the time slice holds `MIN_BUDGET`. -/
theorem rootScA_rr (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) : RRokA (rootScA now sl) := by
  refine ⟨by simp [rootScA], ?_, ?_⟩
  · simp only [rootScA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have := sl.bv.isLt; simpa using this
  · exact hsl

/-- (gen 11) **The root SC is no idle SC** at `w1`, given that every platform core was booted (`hnn`): it lies above
the idle area (`BootLay1.ibR`) and is not `idle_sc_ptr`. -/
theorem w1_rootSc_notIdleA (hL : BootLayA ib nc) (P : BootLay1 kb ib nc)
    (hnn : Fl4SpecA64.fl4A64Platform.numNodes ≤ nc) : NotIdleScA (w1MA ib nc) (specPtr (bwv SCb)) := by
  refine ⟨fun h => ?_, fun c hc h => ?_⟩
  · have := specPtr_eq_idleSc.1 h; rw [vSC] at this; omega
  · have hc' : c < nc := by omega
    have e := congrArg UScalar.val (specPtr_inj (p := bwv SCb) (q := idleSA ib c) h)
    rw [vSC, idleSA_val hL hc'] at e
    have := P.ibR
    omega

/-- **`ScInvA` at `w1`** (module docstring; gen 11: + `hnn` for `tcbScNotIdle`). -/
theorem w1_scInvA (hL : BootLayA ib nc) (P : BootLay1 kb ib nc) (hnc : nc ≤ Fl4SpecA64.fl4A64Platform.numNodes)
    (hnn : Fl4SpecA64.fl4A64Platform.numNodes ≤ nc)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) : ScInvA (w1MA ib nc) (w1SA kb ib nc now mt sl) where
  refills p y n h _ hp := by
    change w1KA kb ib nc now mt sl p = _ at h
    rcases w1KA_cases hL h with e | e | e | e | ⟨-, e⟩ | e | ⟨h0, -⟩
    all_goals try (cases e; done)
    · cases e; exact absurd rfl hp
    · exact absurd (bootKA_scA hnc h0).1 hp
  rr p y n h _ _ := by
    change w1KA kb ib nc now mt sl p = _ at h
    rcases w1KA_cases hL h with e | e | e | e | ⟨-, e⟩ | e | ⟨h0, -⟩
    all_goals try (cases e; done)
    · cases e; exact ⟨by simp [rootScA], fun _ => rootScA_rr hsl⟩
    · exact ⟨(bootKA_scA hnc h0).2.1, fun hn => absurd hn (bootKA_scA hnc h0).2.2⟩
  ntfnIdle _ _ h := by
    change w1KA kb ib nc now mt sl _ = _ at h
    rcases w1KA_cases hL h with e | e | e | e | ⟨-, e⟩ | e | ⟨-, ⟨_, _, _, _, e⟩ | ⟨_, e⟩ | e⟩ <;> cases e
  ntfnIdleOf _ _ h := by
    change w1KA kb ib nc now mt sl _ = _ at h
    rcases w1KA_cases hL h with e | e | e | e | ⟨-, e⟩ | e | ⟨-, ⟨_, _, _, _, e⟩ | ⟨_, e⟩ | e⟩ <;> cases e
  relSc _ hu := by cases hu
  sorted := List.Pairwise.nil
  back u x q hx hq := by
    change w1KA kb ib nc now mt sl u = _ at hx
    change ∃ y n, w1KA kb ib nc now mt sl q = _ ∧ _
    unfold w1KA at hx
    split_ifs at hx with h1 h2 h3 h4 h5 h6
    · cases hx
    · cases hx; cases hq
      have eu : u = specPtr (bwv RTb) := by
        rw [← specPtr_fl4Ptr u]; congr 1; exact UScalar.eq_of_val_eq (h2.trans vRT.symm)
      subst eu; exact ⟨_, _, w1KA_sc, rfl⟩
    · cases hx
    · cases hx
    · cases hx
    · cases hx
    · rcases bootKA_cases hL hx with ⟨c, hc, rfl, -⟩ | ⟨_, e⟩ | e
      · rw [bootKA_tcb hL hc] at hx; cases hx; cases hq
        by_cases e0 : c = 0
        · subst e0; rw [bootRen0 hL]; exact ⟨_, _, w1KA_sc0 hL, rfl⟩
        · rw [bootRen hL (Nat.pos_of_ne_zero e0) hc]
          exact ⟨_, _, w1KA_scc hL P (Nat.pos_of_ne_zero e0) hc, rfl⟩
      · cases e
      · cases e
  tcbScNotIdle u x q hx hq hi := by
    change w1KA kb ib nc now mt sl u = _ at hx
    rcases w1KA_cases hL hx with e | e | e | e | ⟨-, e⟩ | e | ⟨-, ⟨c, hc, rfl, -⟩ | ⟨_, e⟩ | e⟩
    all_goals try (cases e; done)
    · cases e; cases hq; exact w1_rootSc_notIdleA hL P hnn
    · exact (hi c (by omega) rfl).elim

end

end

end Fl4ProofsA64.P3.Sched
