/-
P1 (aarch64, Wave 19 slot 1, part B): **`syscall.syscall.unkTotal.entK` and `unkTotal.fast.entK`: the out-of-range `syscall` on every number, the kernel base kept, without `[S] hksb`**.
* **`fldWr.chainDK`**, **`syscall.name_thread_loop.chainDK`**, **`syscall.debug_name_thread.chainDK`**, **`syscall.debug_syscall.chainNTK`**, **`syscall.handle_unknown_syscall.chainNK`**: the `SysDebugNameThread` arm with `S1aKD`
  (the loop is `name_thread_loop.chainD`'s body with the kernel base added to its invariant).
* **`syscall.handle_unknown_syscall.chainVK`**: the `SysVMEnter` arm; **`.totalK`**: the three-way split on the number (`UnkPre2`).
* **`syscall.syscall.unkTotal.entK`** (through S1aKsbUnkA's `unkGen.chainK`, its handler premise discharged here) and **`syscall.syscall.unkTotal.fast.entK`** (`fast_of_general`): the statements of the `.ent` theorems with `hksb` dropped.
Named premises: [P] `P0.ArchTotal`; the per-run `UnkPre2` fact of `unkTotal.ent` (`UnkPre` / `UnkPreN` / `UnkPreV` by number); no [S] `hksb`, no new [J]/[W]; no undischarged `∀ σ` hook on the exported `*.entK`. New file only.
-/
import Fl4ProofsA64.P1.S1aKsbUnkA
import Fl4ProofsA64.P1.S1aEntrySysUnkTA
import Fl4ProofsA64.P1.S1aEntryFastDecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

set_option maxHeartbeats 16000000 in
/-- **The out-of-range `syscall`'s `S1aStepEnt`, every number, without `[S] hksb`** (`unkTotal.ent` with `hksb` dropped). -/
theorem syscall.syscall.unkTotal.entK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64}
    (hu : number < fl4_abi.syscall.SYSCALL_MIN ∨ number > fl4_abi.syscall.SYSCALL_MAX)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          UnkPre2 st ar H Ac Cs OS extra slot number s1 a ⦄ ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (syscall.syscall.unkGen.chainK hA a hu D Pz
    (P := fun s1 => UnkPre2 st ar H Ac Cs OS extra slot number s1 a) hpre
    (fun hP D1 Pz1 => syscall.handle_unknown_syscall.totalK hA a number D1 Pz1 hP)) fun r h => by
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', -, c, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

set_option maxHeartbeats 16000000 in
/-- **The out-of-range `syscall` with `fast = true`: `S1aStepEnt` without `[S] hksb`** (`unkTotal.fast.ent` with `hksb` dropped). -/
theorem syscall.syscall.unkTotal.fast.entK (hS : P0.StoreTotal st) (hA : P0.ArchTotal ar) (hX : StoreExt st)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64} (hF : FastPre (L := L) ar s a number)
    (hu : number < fl4_abi.syscall.SYSCALL_MIN ∨ number > fl4_abi.syscall.SYSCALL_MAX)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          UnkPre2 st ar H Ac Cs OS extra slot number s1 a ⦄ ⦄ ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number true ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.fast_of_general ar hS hA hX hF (syscall.syscall.unkTotal.entK hA a hu D Pz hpre hU)

end Fl4ProofsA64.P1.W7.R.ST
