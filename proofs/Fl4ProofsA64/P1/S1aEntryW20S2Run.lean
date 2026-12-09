/-
P1 (aarch64, A64-P1 Wave-20 slot 4, root-current witness, part 3): **`SnRun` at the root-current state `S2`** (prefix `s2run_`).

`SnRun` (`S1aEntrySysSendA`) is the per-run fact of the `Send` / `NBSend` entry after `handle_invocation`: the placement `SysPlace` at the state it returns,
`after_invocation`'s `Err` facts, and `RunVcpuInv` at the end. At A64-P3's `witS` (`S2`: the root TCB current, its `x0`–`x6` a CNode Copy message, `WitMsg.copy`),
over the concrete arch `AR1`, this file proves:
* **`s2_runVcpu_zero`**: every TCB's `RUN_VCPU` word is 0 at `S2` (`w1`'s `m1_run`; the nine words are off it, `s2_tfld`).
* **`s2_snRun`**: `SnRun` at `(S2, a)`, `cptr = 2`, `blk = false`, from the tail of the run: (ii) the `Err` arm is vacuous (`wit_notPreempted`: the run never returns `Err`),
  (iii) with `r = Ok`, `after_invocation` is the identity, so `RunVcpuInv` at the end follows from `RUN_VCPU = 0` at `S2` and its being kept (`hP`).

The remaining per-run input here is the **interface `hP`** (discharged in `S1aEntryW20S2RunP` / `S1aEntryW20S2RunQ.s2_snRun_final`, which has no `hP`): `handle_invocation` at `S2` returns a state with `SysPlace` and with the `RUN_VCPU` word of every TCB kept. Both facts are
instances of the generic CNode-arm tail lemmas (Wave 20 slot 3), not specific to `S2`.

Named premises: `U : WitUw uw` [W] (the two IPC-buffer words, as `wit_decodeOk`). `hP` is an interface parameter of `s2_snRun` (a per-run triple at this very state, no `∀ σ` hook), no longer a [J] premise of the entry:
`S1aEntryW20S2RunQ.s2_snRun_final` discharges it. New file only.
-/
import Fl4ProofsA64.P3.A64WitTopA
import Fl4ProofsA64.P1.S1aEntryW19S2Chain
import Fl4ProofsA64.P1.S1aEntrySysSendA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r now mt sl uw
local notation "S1" => w1S KB IB 1 r now mt sl uw
local notation "H1" => w1H KB IB 1

/-- **Every TCB's `RUN_VCPU` word is 0 at `witSc c0`, any message `c0`** (Rule R sibling of `s2_runVcpu_zero`). -/
theorem s2c_runVcpu_zero {c0 : WitMsg} {t : U64} (ht : t ∈ (H1).tcbs) :
    bL.mem (witSc c0 r now mt sl uw) (runVcpuA t) = 0#u64 := by
  have e : bL.mem (witSc c0 r now mt sl uw) (wa t 3672#u64) = bL.mem S1 (wa t 3672#u64) :=
    s2_tfld (c0 := c0) ht (by simp) (by simp)
  have z := m1_run (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 ht
  unfold runVcpuA at z ⊢
  rw [e]
  exact z

/-- **Every TCB's `RUN_VCPU` word is 0 at `S2`** (module docstring). -/
theorem s2_runVcpu_zero {t : U64} (ht : t ∈ (H1).tcbs) : bL.mem S2 (runVcpuA t) = 0#u64 :=
  s2c_runVcpu_zero (c0 := WitMsg.copy) ht

/-- **`SnRun` at `(S2, a)`** (module docstring). -/
theorem s2_snRun {Cs OS Ac : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (U : WitUw uw) (a : WA)
    (hP : syscall.handle_invocation bst AR1 S2 a false false false false 2#u64 ⦃ _ s1 _ =>
      SysPlace bst H1 Cs (H1).frame (H1).replies (H1).ntfns OS s1 extra slot ∧
        ∀ t ∈ (H1).tcbs, bL.mem s1 (runVcpuA t) = bL.mem S2 (runVcpuA t) ⦄) :
    SnRun bst AR1 H1 Cs OS Ac extra slot false S2 a 2#u64 := by
  obtain ⟨⟨r1, s1, a1⟩, he, hSP, hRv⟩ := spec_existsA hP
  have hc : bL.mem S2 (regWA (bL.curW S2) layout.reg.CAP) = 2#u64 := by
    rw [curW2]; exact wit_capWord
  have hnerr : ∀ x, r1 ≠ core.result.Result.Err x := fun x hx => by
    subst hx
    refine wit_notPreempted (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (a := a) U (call := false) (blk := false)
      (don := false) (x := x) (s' := s1) (a' := a1) ?_
    rw [hc]; exact he
  have hok : r1 = core.result.Result.Ok () := by
    rcases r1 with u | x
    · cases u; rfl
    · exact absurd rfl (hnerr x)
  subst hok
  unfold SnRun
  rw [he]
  refine (WP.spec_ok _).2 ⟨hSP, fun x h => absurd h (hnerr x), ?_⟩
  unfold syscall.after_invocation
  refine (WP.spec_ok _).2 ?_
  intro t ht hne
  exact absurd (by rw [hRv t ht, s2_runVcpu_zero ht]) hne

end

end Fl4ProofsA64.P3.Wit
