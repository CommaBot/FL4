/-
# P1 (AArch64 local paths): **declines end to end** — the general entry after a declined local entry

fl4-sync runs a declined local entry's general entry (`handle_syscall` / `handle_interrupt_entry`) from the
state the decline left. These contracts say it ends as the general entry from the local entry's own entry
state, with the Arch value the decline left (x86_64 `P1/FastLocalDecline.lean`'s `*_decline_general`, before
collapse A B3). All are corollaries of existing lemmas, no new walk:

* **`sysRoT_iff_roT`**: A64-LR's `SysRoT` (`P1/LocalSys.lean`) and P2-A64T's `RoT` (`P1/LocalTimerBase.lean`) are the
  same proposition (`Iff.rfl`);
* **`handle_syscall_pre_same`**: after a decline's prefix (`LocalPre`, a `RoT` number) `handle_syscall` runs as
  from the entry state (`localPre_syscall_same`, `P1/LocalNbwRun.lean`);
* **`invocation_decline_general`** (`invocation_local_decline`, `P1/LocalInvDec.lean`),
  **`syscall_decline_general`** (`syscall_local_decline`, `P1/LocalSys.lean`), **`rr_vm_decline_general`**
  (`rr_vm_local_decline`, `P1/LocalRRVm.lean`): modelled on `nbwait_decline_general`;
* **`vm_timer_pre_same`** / **`vm_timer_decline_general`**: a declined kernel-timer guest interrupt
  (`vm_timer_local_decline`, `P1/LocalVmTimer.lean`) leaves `handle_interrupt_entry` unchanged
  (`irq_pre_same`, `P1/LocalTimerBase.lean`).

Premises: `StoreExt` [P] (as `localPre_syscall_same` / `irq_pre_same`). No new premise.
-/
import Fl4ProofsA64.P1.LocalNbwRun
import Fl4ProofsA64.P1.LocalInvDec
import Fl4ProofsA64.P1.LocalRRVm
import Fl4ProofsA64.P1.LocalVmTimer
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A) [L : LawfulStore st]

/-- A64-LR's `SysRoT` is P2-A64T's `RoT`. -/
theorem sysRoT_iff_roT {s : S} {n : I64} : SysRoT st s n ↔ RoT st s n := Iff.rfl

/-- **`handle_syscall` after a decline's prefix** (x86_64 `handle_syscall_pre_same`; `StoreExt` [P]). -/
theorem handle_syscall_pre_same (hX : StoreExt st) (hA : P0.ArchTotal ar) {T : Set U64} (hT : TcbPlaced T)
    {s : S} (hN : NodePlaced st T s (L.cpu s)) (hcT : L.curW s ∈ T) {a : A} {r : S × A}
    (hP : LocalPre (st := st) ar s a r) {n : I64} (hR : SysRoT st s n) :
    syscall.handle_syscall st ar r.1 r.2 n = syscall.handle_syscall st ar s r.2 n := by
  unfold syscall.handle_syscall
  rw [localPre_syscall_same ar hX hA hT hN hcT hP (sysRoT_iff_roT.mp hR) true]

/-- A decline that is the entry state or a prefix with a `SysRoT` number leaves `handle_syscall` unchanged. -/
theorem decline_general_of (hX : StoreExt st) (hA : P0.ArchTotal ar) {T : Set U64} (hT : TcbPlaced T) {s s' : S}
    (hN : NodePlaced st T s (L.cpu s)) (hcT : L.curW s ∈ T) {a a' : A} {n : I64}
    (h : (s' = s ∧ a' = a) ∨ (LocalPre (st := st) ar s a (s', a') ∧ SysRoT st s n)) :
    syscall.handle_syscall st ar s' a' n = syscall.handle_syscall st ar s a' n := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hP, hR⟩
  · rfl
  · exact handle_syscall_pre_same ar hX hA hT hN hcT hP hR

/-- **The decline contract of the invocation local entry** (x86_64 `invocation_decline_general`). -/
theorem invocation_decline_general (hX : StoreExt st) (hA : P0.ArchTotal ar) {T : Set U64} (hT : TcbPlaced T)
    {s s' : S} (hN : NodePlaced st T s (L.cpu s)) (hcT : L.curW s ∈ T) {a a' : A} {n : I64} {p : localinv.Plan}
    (h : syscall.handle_invocation_local st ar s a n p = ok (false, s', a')) :
    syscall.handle_syscall st ar s' a' n = syscall.handle_syscall st ar s a' n :=
  decline_general_of ar hX hA hT hN hcT (invocation_local_decline ar h)

/-- **The decline contract of the syscall local entry** (x86_64 `syscall_decline_general`). -/
theorem syscall_decline_general (hX : StoreExt st) (hA : P0.ArchTotal ar) {T : Set U64} (hT : TcbPlaced T)
    {s s' : S} (hN : NodePlaced st T s (L.cpu s)) (hcT : L.curW s ∈ T) {a a' : A} {n : I64}
    {found : U64 × U64} (h : syscall.handle_syscall_local st ar s a n found = ok (false, s', a')) :
    syscall.handle_syscall st ar s' a' n = syscall.handle_syscall st ar s a' n :=
  decline_general_of ar hX hA hT hN hcT (syscall_local_decline ar h)

/-- **The decline contract of the VM ReplyRecv local entry** (x86_64 `rr_vm_decline_general`). -/
theorem rr_vm_decline_general (hX : StoreExt st) (hA : P0.ArchTotal ar) {T : Set U64} (hT : TcbPlaced T)
    {s s' : S} (hN : NodePlaced st T s (L.cpu s)) (hcT : L.curW s ∈ T) {a a' : A} {found : U64 × U64}
    (h : syscall.handle_reply_recv_vm_local st ar s a found = ok (false, s', a')) :
    syscall.handle_syscall st ar s' a' fl4_abi.syscall.SysReplyRecv =
      syscall.handle_syscall st ar s a' fl4_abi.syscall.SysReplyRecv :=
  decline_general_of ar hX hA hT hN hcT (rr_vm_local_decline ar h)

/-- **After a declined kernel-timer guest interrupt the general interrupt entry runs as from the entry
state** (x86_64 `vm_timer_pre_same`; `StoreExt` [P]). -/
theorem vm_timer_pre_same (hX : StoreExt st) (hA : P0.ArchTotal ar) {T : Set U64} {s s' : S}
    (hN : NodePlaced st T s (L.cpu s)) {a a' : A} {irq n : U64} {p : localtimer.TimerIrqPlan}
    (h : localvm.handle_vm_timer_irq_local st ar s a irq p n = ok (false, s', a')) (irq' : U64) :
    syscall.handle_interrupt_entry st ar s' a' irq' = syscall.handle_interrupt_entry st ar s a' irq' := by
  rcases vm_timer_local_decline ar h with ⟨rfl, rfl⟩ | hu
  · rfl
  · exact irq_pre_same (r := (s', a')) ar hX hA hN hu irq'

/-- **The decline contract of the kernel-timer guest interrupt** (x86_64 `vm_timer_decline_general`): fl4-sync's
`handle_interrupt_entry … irq` from the declined state is the one from the entry state. -/
theorem vm_timer_decline_general (hX : StoreExt st) (hA : P0.ArchTotal ar) {T : Set U64} {s s' : S}
    (hN : NodePlaced st T s (L.cpu s)) {a a' : A} {irq n : U64} {p : localtimer.TimerIrqPlan}
    (h : localvm.handle_vm_timer_irq_local st ar s a irq p n = ok (false, s', a')) :
    syscall.handle_interrupt_entry st ar s' a' irq = syscall.handle_interrupt_entry st ar s a' irq :=
  vm_timer_pre_same ar hX hA hN h irq

end

end Fl4ProofsA64.P1
