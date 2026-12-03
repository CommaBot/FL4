/-
P3 (aarch64, A64-P3 Untyped W3 leaves): **a retyped TCB and scheduling context from FL4's words**, against the spec's
`default_tcb` and `default_sched_context`, with no dependency on the joint record or the ghost heap.

* **`ut_tcbRelA`** / **`ut_tcbNtfnRelA`**: `TcbRelE` / `TcbRel1` at `defaultTcb d`, from zeroed state, fault, binding
  and priority words and the user registers `init_context` leaves (zero but `SPSR_EL1 = 0x140`).
* **`ut_scRelA`**: `ScRelWA` at `defaultSchedContext` (an inactive SC), from zeroed header words.

No named premise. Hypotheses: the words; the SC's placement; the new SC is no core's idle SC. New lemmas only.
-/
import Fl4ProofsA64.P3.EpRelA
import Fl4ProofsA64.P3.NtfnRelA
import Fl4ProofsA64.P3.ScRelA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- The user register words of a new TCB (`regs::init_context` on zeroed memory). -/
def UtRegsA (m : U64 → U64) (t : U64) : Prop :=
  ∀ r : Fl4SpecA64.Register, m (regA t (regIdxA r)) = if r = .spsrEl1 then 0x140#u64 else 0#u64

theorem ut_newContextA (r : Fl4SpecA64.Register) :
    (Fl4SpecA64.defaultArchTcb.tcbContext.userRegs r) = if r = .spsrEl1 then 0x140#64 else 0#64 := by
  show Function.update (fun _ => (0 : Fl4SpecA64.Word)) .spsrEl1 Fl4SpecA64.pstateUser r = _
  rw [Function.update_apply]; rfl

/-- **A new TCB matches `default_tcb`** (the endpoint-side record). -/
theorem ut_tcbRelA (R : Set U64) (m : U64 → U64) (t : U64) (d : Fl4SpecA64.Domain) (hst : m (stA t) = 0#u64)
    (hregs : UtRegsA m t) (hprio : m (prioA t) = 0#u64) (hfault : m (tFaultA t) = 0#u64)
    (hbound : m (tBoundA t) = 0#u64) : TcbRelE R m t (Fl4SpecA64.defaultTcb d) := by
  refine
    { st := by rw [hst]; rfl
      blk := fun e h => by cases h
      send := fun e sd h => by cases h
      recv := fun e r sd h => by cases h
      reply := fun r h => by cases h
      regs := fun r => ?_
      prio := by rw [hprio]; rfl
      fault0 := ⟨fun _ => rfl, fun _ => hfault⟩
      faultT := ⟨fun h => ?_, fun ⟨_, h⟩ => by cases h⟩
      bound := by rw [optRef, ite_eq_left hbound]; rfl
      faultR := hfault }
  · change (m (regA t (regIdxA r))).bv = Fl4SpecA64.defaultArchTcb.tcbContext.userRegs r
    rw [hregs r, ut_newContextA]
    split <;> rfl
  · rw [hfault] at h; exact absurd h (by decide)

/-- **A new TCB matches `default_tcb`** (the notification-side record). -/
theorem ut_tcbNtfnRelA (m : U64 → U64) (t : U64) (d : Fl4SpecA64.Domain) (hst : m (stA t) = 0#u64)
    (hbadge : m (badgeRegA t) = 0#u64) (hprio : m (prioA t) = 0#u64) : TcbRel1 m t (Fl4SpecA64.defaultTcb d) := by
  refine
    { st := by rw [hst]; rfl
      blk := fun n h => by cases h
      badge := ?_
      prio := by rw [hprio]; rfl }
  rw [hbadge]
  show (0#u64 : U64).bv = badgeOf (Fl4SpecA64.defaultTcb d)
  unfold badgeOf
  change _ = Fl4SpecA64.defaultArchTcb.tcbContext.userRegs Fl4SpecA64.badge_register
  rw [ut_newContextA, ite_eq_right (by decide)]
  rfl

/-- **`JStage3A.scSize` for a retyped SC** (Architect 00:17Z): `default_object`'s size is `us - 7`, within the new heap
object of size `2 ^ us`. -/
theorem ut_scSizeA {H : Heap} {c : U64} {us : Nat} {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit}
    (hH : H c = some (.sc us)) (hus : Fl4SpecA64.minSchedContextBits ≤ us)
    (hk : σ.kheap (scNameA m c) =
      some (.schedContext Fl4SpecA64.defaultSchedContext (us - Fl4SpecA64.minSchedContextBits))) :
    ∀ x n, σ.kheap (scNameA m c) = some (.schedContext x n) →
      n + Fl4SpecA64.minSchedContextBits ≤ H.scBits c := by
  intro x n h
  rw [hk] at h
  cases h
  have e : H.scBits c = us := by
    unfold Heap.scBits
    rw [hH]
  rw [e]
  omega

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **A new scheduling context matches `default_sched_context`** (inactive, so no ring is related). -/
theorem ut_scRelA (ii : Prop) (hii : ¬ ii) (s : S) (sc : U64) (n : Nat)
    (hpl : Placed sc (n + Fl4SpecA64.minSchedContextBits))
    (hperiod : L.mem s (periodA sc) = 0#u64) (hmax : L.mem s (maxA sc) = 0#u64)
    (hw : ∀ K : U64, K = 8#u64 ∨ K = 24#u64 ∨ K = 32#u64 ∨ K = 40#u64 ∨ K = 48#u64 ∨ K = 56#u64 ∨ K = 64#u64 →
      L.mem s (scWA sc K) = 0#u64) :
    ScRelWA st ii s sc Fl4SpecA64.defaultSchedContext n := by
  have h24 := hw 24#u64 (by simp)
  have h32 := hw 32#u64 (by simp)
  have h40 := hw 40#u64 (by simp)
  have h56 := hw 56#u64 (by simp)
  have h64 := hw 64#u64 (by simp)
  have hm : (L.rmax s sc).val = 0 := by
    show (L.mem s (maxA sc)).val = 0
    rw [hmax]; rfl
  exact
    { pl := hpl
      period := by
        show (0 : Fl4SpecA64.Ticks) = (L.mem s (periodA sc)).bv
        rw [hperiod]; rfl
      consumed := by rw [hw 8#u64 (by simp)]; rfl
      tcb := by rw [h24, optRefS_zero]; rfl
      reply := by rw [h32, optRefS_zero]; rfl
      ntfn := by rw [h40, optRefS_zero]; rfl
      badge := by rw [hw 48#u64 (by simp)]; rfl
      yieldFrom := by rw [h56, optRefS_zero]; rfl
      sporadic := by rw [h64]; rfl
      spor := fun h => absurd h64 h
      idle := fun h => absurd h hii
      max := by rw [hm]; rfl
      act := fun h => absurd hm h }

end

end

end Fl4ProofsA64.P3
