/-
P1 (aarch64, A64-P1 Wave-24 slot 5, part 2): **the non-call entries without the `SysPlace` conjunct at the decoded state `s2`**.

`yield.entK'`, `recv.entK` and `replyRecv.entK` carry `SysPlace … s2 extra slot` in their per-run premise at the state after `update_timestamp`. The entry prefix keeps `SysPlace`
(`syscall.prefix.addPlace`), so it follows from the entry's own `SysPlace` at `s`:
* **`syscall.syscall.yield.entN`**, **`syscall.syscall.recv.entN`**: `yield.entK'` / `recv.entK` over a premise without the `SysPlace` conjunct.
* **`RrGate`**, **`SnDecFull.toRr`**, **`RrQM`** / **`RrPreM`**: `RrQ` / `RrPre` with `RrDec` replaced by `SnDecMinX' st RrGate XnoneG` (the Reply cap's lookups, `RrDec`'s gate), and
  **`syscall.syscall.replyRecv.entN`** / **`replyRecv.fast.entN`**. `RrRun`'s `SysPlace` conjuncts are at the states after the invocation (`s1`, `s1'`, `s2`), which `addPlace` does not reach: kept.
Named premises: [P] `P0.ArchTotal` (and the fast entry's `StoreTotal` / `StoreExt` / `FastPre`). No new premise. New file only.
-/
import Fl4ProofsA64.P1.S1aSnDecMin2
import Fl4ProofsA64.P1.S1aDecRestX
import Fl4ProofsA64.P1.S1aEntryYieldRv
import Fl4ProofsA64.P1.S1aKsbRecv
import Fl4ProofsA64.P1.S1aKsbRr

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

set_option maxHeartbeats 2000000 in
/-- **The `Yield` arm without the `SysPlace` conjunct at `s2`** (`yield.entK'` over the entry prefix's `addPlace`). -/
theorem syscall.syscall.yield.entN (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            (L.mem s2 (scA (L.curW s2)) ≠ 0#u64 → L.cscW s2 = L.mem s2 (scA (L.curW s2))) ∧
            L.actionW s2 ≠ L.curW s2 ∧ L.cscW s2 ∈ Ac ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
            RunVcpuInv st H.tcbs s2 ⦄ ⦄ ⦄ ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysYield false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.yield.entK' hA a D Pz
    (syscall.prefix.addPlace hA a D Pz hU
      (Q' := fun s2 _ => SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧
        (L.mem s2 (scA (L.curW s2)) ≠ 0#u64 → L.cscW s2 = L.mem s2 (scA (L.curW s2))) ∧
        L.actionW s2 ≠ L.curW s2 ∧ L.cscW s2 ∈ Ac ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
        RunVcpuInv st H.tcbs s2)
      (fun _ _ _ Pz2 _ hq => ⟨Pz2, hq⟩) hpre) hU

set_option maxHeartbeats 16000000 in
/-- **The `Recv` / `NBRecv` / `Wait` / `NBWait` arms without the `SysPlace` conjunct at `s2`** (`recv.entK` over `addPlace`). -/
theorem syscall.syscall.recv.entN (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysRecv ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBRecv ∧ blk = false ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysWait ∧ blk = true ∧ rep = false) ∨
      (number = fl4_abi.syscall.SysNBWait ∧ blk = false ∧ rep = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
            L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧ (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) ∧
            RunVcpuInv st H.tcbs s2 ∧ L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM ∧
            syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄ ⦄ ⦄ ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.recv.entK hA a hnum D Pz
    (syscall.prefix.addPlace hA a D Pz hU
      (Q' := fun s2 a2 => SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
        L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧ (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) ∧
        RunVcpuInv st H.tcbs s2 ∧ L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM ∧
        syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄)
      (fun _ _ _ Pz2 _ hq => ⟨Pz2, hq⟩) hpre) hU

/-- **`RrDec`'s gate**: the invoked cap is a Reply cap. -/
def RrGate (cap : capability.Cap) (_ : U64) : Prop := ∃ p g, cap = .Reply p g

theorem SnDecFull.toRr {s : S} {cptr : U64} (h : SnDecFull st RrGate XnoneG H Cs OS U Ac s cptr) :
    RrDec st H Cs OS U Ac s cptr :=
  fun r1 cap buf info e a b c d f => (h r1 cap buf info e a b c d f).imp id fun h => ⟨h.1, h.2.1⟩

variable (st ar) in
/-- **`RrQ` with `RrDec` replaced by the minimal decode premise.** -/
def RrQM (H : Heap) (Cs OS Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot rg : U64) (blk rep : Bool)
    (s : S) (a : A) : Prop :=
  ∀ cptr, obj.Tcb.reg st (L.curW s) s rg = ok cptr →
    SnDecMinX' st RrGate XnoneG H Ac s cptr ∧ RrRun st ar H Cs OS Ac extra slot blk rep s a cptr

variable (st ar) in
/-- **`RrPre` over `RrQM`.** -/
def RrPreM (H : Heap) (Cs OS Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot rg : U64) (blk rep : Bool)
    (s : S) (a : A) : Prop :=
  obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
    obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
      obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
        sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
          RrQM st ar H Cs OS Ac extra slot rg blk rep s2 a2 ⦄ ⦄ ⦄ ⦄

/-- **`RrPreM` gives `RrPre`** at a chain state (the entry prefix's `addPlace`). -/
theorem RrPreM.toPre (hA : P0.ArchTotal ar) {s : S} (a : A) {rg : U64} {blk rep : Bool}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hpre : RrPreM st ar H Cs OS Ac extra slot rg blk rep s a) :
    RrPre st ar H Cs OS U Ac extra slot rg blk rep s a :=
  syscall.prefix.addPlace hA a D Pz hU (Q' := RrQ st ar H Cs OS U Ac extra slot rg blk rep)
    (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
      let ⟨x, y⟩ := hq cptr hc
      ⟨SnDecFull.toRr (SnDecMinX.toFull D2 Pz2 hU2 (SnDecMinX'.toMinX D2 Pz2 x)), y⟩) hpre

set_option maxHeartbeats 2000000 in
/-- **`ReplyRecv` / `NBSendRecv` / `NBSendWait` with the minimal decode premise** (`replyRecv.entK` over `RrPreM.toPre`). -/
theorem syscall.syscall.replyRecv.entN (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {rg : U64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysReplyRecv ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendRecv ∧ rg = layout.reg.NBSEND_RECV_DEST ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendWait ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : RrPreM st ar H Cs OS Ac extra slot rg blk rep s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.replyRecv.entK hA a hnum D Pz (RrPreM.toPre hA a D Pz hU hpre) hU

set_option maxHeartbeats 2000000 in
/-- **The `ReplyRecv`-class `syscall` with `fast = true` and the minimal decode premise.** -/
theorem syscall.syscall.replyRecv.fast.entN (hS : P0.StoreTotal st) (hA : P0.ArchTotal ar) (hX : StoreExt st)
    {s : S} (a : A) {number : Std.I64} {rg : U64} {blk rep : Bool} (hF : FastPre (L := L) ar s a number)
    (hnum : (number = fl4_abi.syscall.SysReplyRecv ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendRecv ∧ rg = layout.reg.NBSEND_RECV_DEST ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendWait ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : RrPreM st ar H Cs OS Ac extra slot rg blk rep s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number true ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.replyRecv.fast.entK hS hA hX a hF hnum D Pz (RrPreM.toPre hA a D Pz hU hpre) hU

/-- **`yield.entN`'s premise follows from `yield.entK'`'s** (the old one with its `SysPlace` conjunct dropped). -/
theorem syscall.yield.preN {s : S} {a : A}
    (h : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧
            (L.mem s2 (scA (L.curW s2)) ≠ 0#u64 → L.cscW s2 = L.mem s2 (scA (L.curW s2))) ∧
            L.actionW s2 ≠ L.curW s2 ∧ L.cscW s2 ∈ Ac ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
            RunVcpuInv st H.tcbs s2 ⦄ ⦄ ⦄ ⦄) :
    obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            (L.mem s2 (scA (L.curW s2)) ≠ 0#u64 → L.cscW s2 = L.mem s2 (scA (L.curW s2))) ∧
            L.actionW s2 ≠ L.curW s2 ∧ L.cscW s2 ∈ Ac ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
            RunVcpuInv st H.tcbs s2 ⦄ ⦄ ⦄ ⦄ :=
  WP.spec_mono h fun _ hn => WP.spec_mono hn fun _ h1 => WP.spec_mono h1 fun _ hf => ⟨hf.1, WP.spec_mono hf.2 fun r hr => by
    obtain ⟨s2, a2⟩ := r
    simp only [WP.uncurry'_pair] at hr ⊢
    exact ⟨hr.1, hr.2.2⟩⟩

/-- **`recv.entN`'s premise follows from `recv.entK`'s** (the old one with its `SysPlace` conjunct dropped). -/
theorem syscall.recv.preN {s : S} {a : A} {blk rep : Bool}
    (h : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
            L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧ (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) ∧
            RunVcpuInv st H.tcbs s2 ∧ L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM ∧
            syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄ ⦄ ⦄ ⦄) :
    obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
            L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧ (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) ∧
            RunVcpuInv st H.tcbs s2 ∧ L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM ∧
            syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄ ⦄ ⦄ ⦄ :=
  WP.spec_mono h fun _ hn => WP.spec_mono hn fun _ h1 => WP.spec_mono h1 fun _ hf => ⟨hf.1, WP.spec_mono hf.2 fun r hr => by
    obtain ⟨s2, a2⟩ := r
    simp only [WP.uncurry'_pair] at hr ⊢
    exact ⟨hr.1, hr.2.2⟩⟩

end Fl4ProofsA64.P1.W7.R.ST
