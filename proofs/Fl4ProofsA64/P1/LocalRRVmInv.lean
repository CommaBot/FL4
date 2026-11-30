/-
# P1 (AArch64): the ReplyRecv bundle from the entry invariants (line a64lr)

**`RRPreAtG.of_inv`** (x86_64 `P1/FastVmLocal.lean`): at an entry state with `EntryInv` (and `EntryHyps0`), the
ReplyRecv read bundle `RRPreAtG ty` holds for any fault type with an `HfrRestart` instance, under m68's ring-sum
bound `RRSumAt` [J] and the capability-space placement `CnOffAt` [J]. It composes the generated chain
`RRPreAt5.of_invG` (`P1/FastTailRR.lean`), `RRPreAt2.of5G` (`P1/FastRRLk.lean`) and `RRPreAt.of2G`
(`P1/FastRREnt.lean`), x86_64's proofs re-checked over `Fl4CoreA64` (AArch64's syscall entry writes
`NEXT_IP - 4` to `FAULT_IP`).

Corollaries (new statements; `P1/LocalRRVm.lean`'s are unchanged): **`rr_vm_local_same_inv`** and
**`rr_vm_local_triple_inv`** are `rr_vm_local_same` / `rr_vm_local_triple` with their statement hypothesis
`RRPreAtG … VMFault s a` discharged by `RRPreAtG.of_inv` at the `VMFault` instance `hfrRestart_vm`.

Premises: `StoreExt` [P] (as `rr_vm_local_same`), `CnOff` [J] (`hCn`, as there), `RRSumAt` [J], `CnOffAt` [J]
(both as x86_64's `RRPreAtG.of_inv`). `EntryHyps0`, `EntryInv`, `P3Ok s`, `hNt`, `BXI` and `hfd` are statement
hypotheses as on x86_64.
-/
import Fl4ProofsA64.P1.LocalRRVm
import Fl4ProofsA64.P1.FastTailRR
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A) [L : LawfulStore st]

/-- **`RRPreAtG` at an entry state** with `EntryInv` (x86_64 `P1/FastVmLocal.lean`: m70's `RRPreAt5.of_inv`,
m68's `RRPreAt2.of5`, m67's `RRPreAt.of2`, over the fault type), under `RRSumAt` / `CnOffAt` [J]. -/
theorem RRPreAtG.of_inv {ty : U64} [HfrRestart st ar ty] {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat}
    {U Ac : Set U64} {H : Heap} {P3Ok : S → Prop}
    (hA : P0.ArchTotal ar) (E0 : EntryHyps0 st ar T Cs Ω H Sg Rp Scs Nt Z U P3Ok)
    (hNt : ∀ n ∈ Nt, H n = some .ntfn)
    {s : S} {a : A} (hP : P3Ok s) (h : EntryInv st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hSum : RRSumAt (L := L) ar Scs s a) (hCn : CnOffAt (L := L) ar T Cs Sg s a) :
    RRPreAtG (L := L) ar ty s a :=
  RRPreAt.of2G ar hA E0 hP h (RRPreAt2.of5G ar hA E0 hNt hP h hSum hCn (RRPreAt5.of_invG ar hA E0 hNt hP h hSum))

/-- **The VM-fault ReplyRecv local entry refines the general entry, from the entry invariants**:
`rr_vm_local_same` with `RRPreAtG … VMFault s a` from `RRPreAtG.of_inv`. `hX : StoreExt` [P], `hCn` [J],
`hSum : RRSumAt` [J], `hCnA : CnOffAt` [J]. -/
theorem rr_vm_local_same_inv (hX : StoreExt st) (hA : P0.ArchTotal ar) {T Cs Ω Sg Rp Scs Nt : Set U64}
    {Z : U64 → Nat} {U Ac : Set U64} {H : Heap} {P3Ok : S → Prop}
    (E0 : EntryHyps0 st ar T Cs Ω H Sg Rp Scs Nt Z U P3Ok) (hNt : ∀ n ∈ Nt, H n = some .ntfn)
    {s s' : S} {a a' : A} {found : U64 × U64} (hP3 : P3Ok s) (hE : EntryInv st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hSum : RRSumAt (L := L) ar Scs s a) (hCnA : CnOffAt (L := L) ar T Cs Sg s a)
    {Ac' : Set U64} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac' s)
    (hCn : ∀ t, sched.cur_thread st s = ok t → CnOff (L := L) T Cs Sg s t)
    (hfd : ∀ t, sched.cur_thread st s = ok t → fastpath.reply_caps st s t = ok (some found))
    (h : syscall.handle_reply_recv_vm_local st ar s a found = ok (true, s', a')) :
    syscall.handle_syscall st ar s a fl4_abi.syscall.SysReplyRecv = ok (s', a') :=
  rr_vm_local_same ar hX hA (RRPreAtG.of_inv (ty := fl4_abi.consts.fault.VMFault) ar hA E0 hNt hP3 hE hSum hCnA)
    hI hCn hfd h

/-- **The VM-fault ReplyRecv local entry where it ran: the general entry's postconditions, from the entry
invariants** (`rr_vm_local_triple` with `RRPreAtG.of_inv`; premises as `rr_vm_local_same_inv`). -/
theorem rr_vm_local_triple_inv (hX : StoreExt st) (hA : P0.ArchTotal ar) {T Cs Ω Sg Rp Scs Nt : Set U64}
    {Z : U64 → Nat} {U Ac : Set U64} {H : Heap} {P3Ok : S → Prop}
    (E0 : EntryHyps0 st ar T Cs Ω H Sg Rp Scs Nt Z U P3Ok) (hNt : ∀ n ∈ Nt, H n = some .ntfn)
    {s : S} {a : A} {found : U64 × U64} {P : S × A → Prop} (hP3 : P3Ok s)
    (hE : EntryInv st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hSum : RRSumAt (L := L) ar Scs s a) (hCnA : CnOffAt (L := L) ar T Cs Sg s a)
    {Ac' : Set U64} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac' s)
    (hCn : ∀ t, sched.cur_thread st s = ok t → CnOff (L := L) T Cs Sg s t)
    (hfd : ∀ t, sched.cur_thread st s = ok t → fastpath.reply_caps st s t = ok (some found))
    (hG : syscall.handle_syscall st ar s a fl4_abi.syscall.SysReplyRecv ⦃ P ⦄) :
    syscall.handle_reply_recv_vm_local st ar s a found ⦃ r => r.1 = true → P (r.2.1, r.2.2) ⦄ :=
  rr_vm_local_triple ar hX hA (RRPreAtG.of_inv (ty := fl4_abi.consts.fault.VMFault) ar hA E0 hNt hP3 hE hSum hCnA)
    hI hCn hfd hG

end

end Fl4ProofsA64.P1
