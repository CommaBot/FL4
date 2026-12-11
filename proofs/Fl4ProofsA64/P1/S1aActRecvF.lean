import Fl4ProofsA64.P1.S1aActRecvEnt
import Fl4ProofsA64.P1.S1aActFaultX

/-!
P1 (aarch64, A64-P1 Wave-30 slot 3): **the `Recv` / `NBRecv` / `Wait` / `NBWait` entry without the `[S] hCF` of `recv.entA`.**

* **`RecvR`**: `RecvS` assuming its first component (`cap_fault_recv` keeps `SchedAct`), i.e. the second component alone (the `receive_from_sender` hook,
  which Slot 3's W29 leaves discharge).
* **`syscall.syscall.recv.entAF`**: `recv.entA` with `RecvS` replaced by `RecvR`; the first component comes from the chain state at the decode
  state (`syscall.cap_fault_recv.schedActX`, S1aActFaultX), added to the per-run facts by `syscall.prefix.addKeep`.

Named premises: those of `recv.entA` minus `[S] hCF`; no new premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

variable (st ar H Cs Ac) in
/-- `RecvS` given its first component (module docstring). -/
def RecvR (s : S) (a : A) : Prop :=
  (∀ cptr lf, syscall.cap_fault_recv st ar s a cptr lf ⦃ s' _ => SchedAct st s' ⦄) → RecvS st H Cs Ac ar s a

set_option maxHeartbeats 16000000 in
/-- **The `Recv` family entry keeps `SchedAct` and gives `CurRun`, `recv.entA` without `[S] hCF`** (module docstring). -/
theorem syscall.syscall.recv.entAF (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysRecv ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBRecv ∧ blk = false ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysWait ∧ blk = true ∧ rep = false) ∨
      (number = fl4_abi.syscall.SysNBWait ∧ blk = false ∧ rep = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
            L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧ (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) ∧
            RunVcpuInv st H.tcbs s2 ∧ L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM ∧
            syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ∧
            RecvR st H Cs Ac ar s2 a2 ⦄ ⦄ ⦄ ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hs : SchedAct st s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ := by
  refine syscall.syscall.recv.entA hA a hnum D Pz ?_ hU hs
  exact syscall.prefix.addKeep hA a D Pz hU
    (Q := fun s2 a2 => CanBlock st H.tcbs Ac s2 (L.curW s2) ∧ L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧
      (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) ∧ RunVcpuInv st H.tcbs s2 ∧
      L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM ∧
      syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ∧ RecvR st H Cs Ac ar s2 a2)
    (Q' := fun s2 a2 => CanBlock st H.tcbs Ac s2 (L.curW s2) ∧ L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧
      (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) ∧ RunVcpuInv st H.tcbs s2 ∧
      L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM ∧
      syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ∧ RecvS st H Cs Ac ar s2 a2)
    (fun s2 a2 d Pz2 _ k q => by
      obtain ⟨_, -, D2⟩ := d
      obtain ⟨hc, hrun, h3, hRV, hvm, hhi, hR⟩ := q
      exact ⟨hc, hrun, h3, hRV, hvm, hhi, hR fun cptr lf =>
        WP.spec_mono (syscall.cap_fault_recv.schedActX hA a2 cptr lf D2 Pz2 hc hRV hvm (SchedAct.ofCurKeep hs k))
          fun r h => by
            obtain ⟨s3, a3⟩ := r
            simp only [WP.uncurry'_pair] at h ⊢
            exact h.1⟩) hpre

end Fl4ProofsA64.P1.W7.R.ST
