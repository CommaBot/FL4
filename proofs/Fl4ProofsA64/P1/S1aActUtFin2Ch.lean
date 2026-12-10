import Fl4ProofsA64.P1.S1aActSendEEnt

/-!
P1 (aarch64, Wave 35 slot 5): **the chain and `SnQE` at the state after the entry prefix of an Endpoint `Send` / `NBSend`, and the chain at the state `dispatch_syscall` hands to `finish`.**

* **`syscall.syscall.sendE.prefixX`**: the prefix of the `Send`-class `syscall` (the `NEXT_IP` read, the `FAULT_IP` write, the flag clear, `update_timestamp`) ends, under the entry's own premise on an Endpoint arm,
  at a state `s2` with the chain `S1aChainD` (over a smaller `Ub`), [J] `RunVcpuInv` and `SnQE` (the per-run facts `dispatch_syscall.sendE.chainD` takes).
  It is the hook of `syscall.syscall.sendGen.entBA` at `sendE.entBA`'s instantiation (`syscall.prefix.addRv`, `.addKeep`) with the chain kept in the post; nothing new is assumed.
* **`syscall.dispatch_syscall.sendE.chainX`**: from such an `s2` and an equation `dispatch_syscall … s2 a2 = ok (X, a3)`, the chain `S1aChainD` and [J] `RunVcpuInv` at `X`.

Premises: [P] `P0.ArchTotal`; the entry state's facts (chain, `SysPlace`, `UserOK`, `CurRun`, `idle ≠ cur`, `STATE ≠ RUNNING_VM`, `RunVcpuInv`) and the prefix premise with the arm `EpArm`. No [S]. New file only.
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

set_option maxHeartbeats 16000000 in
/-- **The entry prefix of an Endpoint `Send` / `NBSend` with the chain and `SnQE` at its end** (module docstring). -/
theorem syscall.syscall.sendE.prefixX (hA : P0.ArchTotal ar) {s : S} (a : A) {blk : Bool}
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → EpArm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            (∃ Ub2, Ub2 ⊆ Ub ∧ CD Ub2 s2) ∧ RunVcpuInv st H.tcbs s2 ∧
              SnQE st ar H Cs OS U Ac extra slot blk s2 a2 ⦄ ⦄ ⦄ ⦄ := by
  have hR := syscall.prefix.addRv hA a D Pz hU hRV
    (Q' := fun s2 a2 => RunVcpuInv st H.tcbs s2 ∧
      ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → EpArm st s2 cptr)
    (fun _ _ _ _ _ rv hq => ⟨rv, hq⟩) hpre
  exact syscall.prefix.addKeep hA a D Pz hU
    (Q' := fun s2 a2 => (∃ Ub2, Ub2 ⊆ Ub ∧ CD Ub2 s2) ∧ RunVcpuInv st H.tcbs s2 ∧
      SnQE st ar H Cs OS U Ac extra slot blk s2 a2)
    (fun s2 a2 d Pz2 hU2 k hq => by
      obtain ⟨Ub2, hs2, D2⟩ := d
      have C2 := hC.of_keep k
      have ni2 := k.ni ni
      refine ⟨⟨Ub2, hs2, D2⟩, hq.1, fun cptr hc => ?_⟩
      have harm := hq.2 cptr hc
      have m := SnDecMinX'.toMinX D2 Pz2 (SnDecMinX'.ofL C2 ni2 (k.nvm nvm) hq.1 (SnDecL.ofEp harm))
      exact ⟨SnDecFull.toE (SnDecMinX.toFull D2 Pz2 hU2 m), fun _ => SnFlt.ofCur D2.ch.sys D2.ch.blk Pz2 C2 ni2 hq.1,
        EpArm.snRun hA D2 Pz2 (LkDec.ofMinX D2 Pz2 hU2 m) harm⟩) hR

/-- **The chain at the state `dispatch_syscall` hands to `finish`** (module docstring). -/
theorem syscall.dispatch_syscall.sendE.chainX (hA : P0.ArchTotal ar) {s : S} (a : A) {X : S} {a3 : A} {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (hQ : SnQE st ar H Cs OS U Ac extra slot blk s a)
    (e : syscall.dispatch_syscall st ar s a number = ok (X, a3)) :
    ∃ Ub3, Ub3 ⊆ Ub ∧ CD Ub3 X ∧ RunVcpuInv st H.tcbs X := by
  have h := syscall.dispatch_syscall.sendE.chainD hA a hnum D hQ
  rw [e, WP.spec_ok] at h
  exact h

end Fl4ProofsA64.P1.W7.R.ST
