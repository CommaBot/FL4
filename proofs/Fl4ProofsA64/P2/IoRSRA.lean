/-
# P2 (line P2-A64I, generation 6): the rule-8 tag of the AArch64 `IoRSR`

AArch64 only (hand-written). x86_64's region-tagged read set `IoRSR` (`P2/InvDelPteIoR.lean`: `IoRS` at a word of a
region other than `.none`, or a kernel-global word) leaves out the VCPU words (rule 7: region `.none`) but not
AArch64's rule-8 words (a bound guest's registers / `STATE`, owned by its VCPU's lock). The declining invocation path
reads registers of the caller only; of other TCBs it reads non-register fields (`TIMER_DEADLINE` 3528, `SC` 3464). So
the AArch64 `IoRSR` adds the tag **`NoGuestO K s x`**: a rule-8 offset of a TCB is read only for the current thread.

* `NoGuestO`, `RegG` (the region conjunct of `ioRSR_of`: region not `.none`, and `NoGuestO`);
* `regG_cur`, `regG_tcb`: a field of the current thread, and a non-rule-8 field of any TCB, are tagged;
* **`notSpecial_of_noGuestO`**: for an unbound current thread (`CurUnbound`), a tagged word in no VCPU is no
  `Special` word (rules 7 / 8 decide it as `own` does).

No named premise (`CurUnbound` is an argument). Gen 12 (P2-A64I, Architect 05:53Z, in place): `notSpecial_of_noGuestO`
takes `¬ ∃ v, InVcpu K v x` instead of `K.vcpus = ∅` (gen 11's `notSpecial_of_noGuestOV`, folded in).
-/
import Fl4ProofsA64.P2.AccessIoOwn
import Fl4ProofsA64.P2.OwnMapVcpu
import Fl4ProofsA64.P2.CurUnbound
import Fl4ProofsA64.P1.FastSched  -- `tcb_wadd_val`
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout fld region)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV Special GuestOff InVcpu)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {K : KLayout} {s : S}

/-- (a64) `x` is a rule-8 offset of no TCB but the current thread's. -/
def NoGuestO (K : KLayout) (s : S) (x : U64) : Prop :=
  ∀ t, region K x = .tcb t → GuestOff (x.val - t.val) → t = L.curW s

/-- (a64) The region tag of `ioRSR_of`: a region other than `.none`, and `NoGuestO`. -/
def RegG (K : KLayout) (s : S) (x : U64) : Prop :=
  region K x ≠ .none ∧ ∀ t, region K x = .tcb t → GuestOff (x.val - t.val) → t = L.curW s

/-- A word of the current thread's region is tagged. -/
theorem regG_cur {x : U64} (hr : region K x = .tcb (L.curW s)) : RegG (L := L) K s x :=
  ⟨by rw [hr]; simp, fun t ht _ => by rw [hr] at ht; injection ht with e; exact e.symm⟩

/-- A field off the rule-8 offsets of any TCB is tagged. -/
theorem regG_tcb {t off : U64} (ht : TcbAddr t) (hr : region K (fld t off) = .tcb t) (h2 : off.val < 4096)
    (hg : ¬ GuestOff off.val) : RegG (L := L) K s (fld t off) := by
  refine ⟨by rw [hr]; simp, fun t' ht' hg' => ?_⟩
  rw [hr] at ht'
  injection ht' with e
  subst e
  have hv : (fld t off).val = t.val + off.val := tcb_wadd_val ht h2
  rw [hv, Nat.add_sub_cancel_left] at hg'
  exact absurd hg' hg

/-- (a64; gen 12: no `K.vcpus = ∅`) **A tagged word in no VCPU is no `Special` word** for an unbound current
thread. -/
theorem notSpecial_of_noGuestO {K : KLayoutV} {x : U64} (hv : ¬ ∃ v, InVcpu K v x)
    (hub : CurUnbound K.vcpuOf (L.curW s)) (h : NoGuestO (L := L) K.toKLayout s x) : ¬ Special K x := by
  rintro (h' | ⟨t, ht, hv', hg⟩)
  · exact hv h'
  · apply hv'
    rw [h t ht hg]
    exact hub

end

end Fl4ProofsA64.P2.PathObl
