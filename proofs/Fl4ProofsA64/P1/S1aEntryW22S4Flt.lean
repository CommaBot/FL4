/-
P1 (aarch64, Wave 22 slot 4, part 1): **`handle_fault` with a `Null` fault handler keeps [J] `RunVcpuInv`, and its instance at the root-current state `S2`** (prefix `s2flt_`).

* **`faults.handle_fault.nullRv`** (generic): at a `BlkOK` state `s`, for a thread `t` of `T` whose fault-handler slot holds `Null` and whose `RUN_VCPU` word is 0,
  `handle_fault t f` (`send_fault_ipc` on `Null` declines, then `set_thread_state t TS_INACTIVE`) ends in `RunVcpuInv` (`sched.set_thread_state.rvi`), for every fault `f`.
* **`s2_fault_rv`**: at `S2 = witSc c0 …`, over `AR1`, for any fault: `handle_fault bst AR1 S2 a (bwv RTb) f ⦃ s' _ => RunVcpuInv bst (H1).tcbs s' ⦄`
  (`wit_faultCap`: the root TCB's handler slot is `Null`; `s2_runVcpu_zero`; `BlkOK` from `s2_chainAR1`).

Named premises: [P] `P0.ArchTotal` (for the generic lemma's `set_thread_state` only through `rvi`: none beyond the `BlkOK` shape). No [J]/[S]/[W], no `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW20S2Pre
import Fl4ProofsA64.P1.RunVcpuFam
import Fl4ProofsA64.P1.S1aEntryW20S2Run
import Fl4ProofsA64.P1.S1aEntryW21S2Flt
import Fl4ProofsA64.P3.A64Wit2TierA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T Cs Ω : Set U64} {H : Heap}
  {Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64} {A : Type _} {ar : machine.Arch A}

/-- **`handle_fault` on a `Null` handler keeps `RunVcpuInv`** (module docstring). -/
theorem faults.handle_fault.nullRv {s : S} (a : A) (t : U64) (f : error.Fault)
    (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (ht : t ∈ T) (hRV : RunVcpuInv st T s)
    (hnull : capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) = .Null)
    (hz : L.mem s (runVcpuA t) = 0#u64) :
    faults.handle_fault st ar s a t f ⦃ s' _ => RunVcpuInv st T s' ⦄ := by
  have hs : obj.Tcb.slot t layout.tcb.SLOT_FAULT_HANDLER = ok (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) := by
    simp [obj.Tcb.slot, lift, slotIdx, layout.cte.SIZE]
  obtain ⟨⟨Q, R, q⟩, -, hX, -, hSg⟩ := id h
  unfold faults.handle_fault
  rw [hs, bind_ok, capA_eq, bind_ok]
  step with obj.Tcb.sc.spec as ⟨sci, esci⟩
  rw [hnull]
  unfold faults.send_fault_ipc
  refine WP.spec_bind (Pₘ := fun r : Bool × S × A => r = (false, s, a)) ?_ ?_
  · exact (WP.spec_ok _).2 rfl
  · rintro ⟨x, s2, a2⟩ hx
    simp only [uncurry_apply_pair]
    obtain ⟨h1, h2'⟩ := Prod.mk.inj hx
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2'
    subst h1 h2 h3
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine WP.spec_bind (sched.set_thread_state.rvi _ t _ Q R q ht hX.1 hSg.sub hRV (Or.inr hz)) ?_
    intro s3 h3
    exact (WP.spec_ok _).2 h3.2
end

end Fl4ProofsA64.P1.W7.R.ST

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

/-- **At the root-current state `S2` (the `WitMsg.copy` message), `handle_fault` of the root thread keeps `RunVcpuInv`, for every fault** (module docstring). -/
theorem s2_fault_rv (a : WA) (f : error.Fault) :
    faults.handle_fault bst AR1 (witS r wNow mt sl uw) a (bwv RTb) f ⦃ s' _ => RunVcpuInv bst (w1H KB IB 1).tcbs s' ⦄ := by
  obtain ⟨Ub', -, D⟩ := s2_chainAR1 (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have hz : ∀ y ∈ (w1H KB IB 1).tcbs, bL.mem (witS r wNow mt sl uw) (runVcpuA y) = 0#u64 := fun y hy => s2_runVcpu_zero hy
  have ht : bwv RTb ∈ (w1H KB IB 1).tcbs := (s2_canBlock (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)).mem
  refine faults.handle_fault.nullRv a _ f D.ch.blk ht (fun y hy h0 => absurd (hz y hy) h0) ?_ (hz _ ht)
  have := wit_faultCap (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  rwa [curW2] at this

end

end Fl4ProofsA64.P3.Wit
