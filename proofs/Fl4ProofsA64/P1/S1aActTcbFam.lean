import Fl4ProofsA64.P1.S1aActEntTcbWrCall

/-!
P1 (aarch64, Wave 36 slot 2): **the TCB family's entry** (`syscall.syscall.tcbWr.entD`), the D-layer entry of `S1aStepAny.tcb`.

* **`TcbArm st s cptr`**: the per-run arm fact of the family, **a disjunction over the covered arms by label** (each arm is a `TlsArm`-style lookup fact with its own tail facts, where it has any). Now: `WriteRegsArm`. Adding an arm adds one disjunct here
  and one line to each of the hooks of `tcb.entD`; the constructor and its consumers do not change.
* **`syscall.syscall.tcbWr.entD`**: `Send` / `NBSend` / `Call` over the `SnArmG2` gate: `S1aStepEnt`, `SchedAct`, `CurRun`, [J] `RunVcpuInv` and the chain over some active set at the exit
  (`sendGen.entD` / `callGen.entD` with `Arm := WriteRegsArm`). One constructor per arm family (`tcbWr`, `tcbSsp`, `tcbCfg`): their gates differ (`SnArmG2`, `SnArmIS` with tail `XIS`, …), and a union gate would need its own `entX`.

Premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` at the start. No `[S]` yet (the arms with tail facts carry them inside their arm predicate, as `ScArm` does). New file only.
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
set_option quotPrecheck false in
local notation "ED" s':max =>
  ((S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
    ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s')

set_option maxHeartbeats 16000000 in
/-- **A `Send` / `NBSend` / `Call` of a TCB-family arm, with the chain at the exit** (module docstring). -/
theorem syscall.syscall.tcbWr.entD (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false) ∨
      (number = fl4_abi.syscall.SysCall ∧ blk = true))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : S1aPre st ar s a (S1aCapArm st fun s c => WriteRegsArm st s c)) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ED s' ⦄ := by
  rcases hnum with h | h | ⟨rfl, -⟩
  · exact syscall.syscall.sendWr.entD hA a (Or.inl h) D Pz hU hC ni nvm hRV hpre
  · exact syscall.syscall.sendWr.entD hA a (Or.inr h) D Pz hU hC ni nvm hRV hpre
  · exact syscall.syscall.callWr.entD hA a D Pz hU hC ni nvm hRV hpre

end Fl4ProofsA64.P1.W7.R.ST
