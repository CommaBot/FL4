/-
P3 (aarch64, A64-P3 Lift 1b): **the remote stalls of a syscall entry on one core stall nothing**
(`P3/DelScStallA`'s `stall_singleA` at `JSyscallA`).

* `JSyscallA.stallTA`: the stall of a TCB of the record.
* `StallSitesA`: the stalls a non-arch decoder runs before it can return an `Err`: the invoked thread
  (`tcb.decode`), the thread bound to the invoked SchedContext (`schedcontext.decode`).
* `JSyscallA.stallSitesA`: they hold for the cap of an `OS` slot.

Premises: [P] `hCs`; [S] `h1` (`numNodes = 1`). New module.
-/
import Fl4ProofsA64.P3.DelScStallA
import Fl4ProofsA64.P3.DelNtfnEntA
import Fl4ProofsA64.P3.Stage3SyscallA
import Fl4ProofsA64.P3.Stage3SysPlaceA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

section
variable {S A : Type}

/-- **The stalls a non-arch decoder runs before an `Err`** (module docstring). -/
def StallSitesA (st : machine.Store S) (ar : machine.Arch A) (s : S) (a : A) (cap : capability.Cap) : Prop :=
  (∀ t, cap = .Thread t → smp.remote_tcb_stall st ar s a t = ok (s, a)) ∧
  (∀ sc b, cap = .SchedContext sc b → ∃ i, obj.Sc.tcb st sc s = ok i ∧
    (if i != 0#u64 then smp.remote_tcb_stall st ar s a i else ok (s, a)) = ok (s, a))

variable {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The stall of a TCB of the record** (module docstring). -/
theorem JSyscallA.stallTA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) {t : U64} (ht : t ∈ Z.T) :
    smp.remote_tcb_stall st ar s a t = ok (s, a) :=
  (J.toJStage3A.toTA J.sact J.noSwitch).stall_singleA hCs h1 ht

/-- **The decoder stalls of an `OS` slot's cap** (module docstring). -/
theorem JSyscallA.stallSitesA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) {slot : U64} (hsl : slot ∈ OS) :
    StallSitesA st ar s a (capA st s slot) := by
  refine ⟨fun t hc => J.stallTA hCs h1 (J.tcbs ▸ (J.toJStage3A.slotCapTy hsl).1.2.2.2.2.2 t hc), fun sc b hc => ?_⟩
  refine ⟨L.mem s (scTcbA sc), eq_of_spec_fd (Fl4ProofsA64.P1.obj.Sc.tcb.spec s sc), ?_⟩
  by_cases h0 : L.mem s (scTcbA sc) = 0#u64
  · rw [if_neg (by simp [h0])]
  rw [if_pos (by simpa using h0)]
  have hH : sc ∈ H.scs := ⟨_, (J.capTy slot hsl).2.2.2.1 sc b hc⟩
  have T := J.toJStage3A.toTA J.sact J.noSwitch
  exact J.stallTA hCs h1 (J.tcbs ▸ T.blkA.2.2.1.2.2.yt.1 sc hH h0)

end

end

end Fl4ProofsA64.P3
