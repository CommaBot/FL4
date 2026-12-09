/-
P1 (aarch64, A64-P1 Wave-24 slot 4, part 2): **the `Send` / `NBSend` / `SysCall` entry premises without the per-run facts of the Notification signal arm**.

* **`SnRunR`** / **`CaRunR`**: the Notification signal arm (`NtfnArm`), or the old `SnRun` / `CaRun`. Only that **one arm** is discharged; every other arm
  still takes the right disjunct. The caller's `RUN_VCPU` = 0 is not a premise: it follows from `rv` / `nvm` of `DecPre`.
* **`SnPreR`** / **`CaPreR`**: `SnPreG` / `CaPreG` with `SnRunR` / `CaRunR`, over any `Dec`.
* **`SnPreR.toG`** / **`CaPreR.toG`**: at a chain state with the entry's `SysPlace` and `UserOK`, `SnPreR Dec → SnPreG Dec`, for every `Dec` giving `LkDec`
  there. It composes with any weakening of the decode premise.
* **`LkDec.ofMinX`**: `SnDecMinX G X` gives `LkDec`.
* **`syscall.syscall.sendI.entR`**, **`callI.entR`**: `sendI.entM` / `callI.entM` over `SnPreR` / `CaPreR`.
Named premises: [P] `P0.ArchTotal`, `ArchPlat`, as `.entM`. No new [S]/[J]/[W]; no `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW24S4Run

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

variable (st ar) in
/-- **`SnRun` outside the Notification signal arm**. -/
def SnRunR (H : Heap) (Cs OS Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (blk : Bool)
    (s : S) (a : A) (cptr : U64) : Prop :=
  NtfnArm st s cptr ∨ SnRun st ar H Cs OS Ac extra slot blk s a cptr

variable (st ar) in
/-- **`CaRun` outside the Notification signal arm**. -/
def CaRunR (H : Heap) (Cs OS Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64)
    (s : S) (a : A) (cptr : U64) : Prop :=
  NtfnArm st s cptr ∨ CaRun st ar H Cs OS Ac extra slot s a cptr

variable (st ar) in
/-- `SnQG` with `SnRunR`. -/
def SnQR (Dec : S → U64 → Prop) (H : Heap) (Cs OS Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64)
    (blk : Bool) (s : S) (a : A) : Prop :=
  ∀ cptr, obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr →
    Dec s cptr ∧ (blk = true → SnFlt st H Cs OS Ac s) ∧ SnRunR st ar H Cs OS Ac extra slot blk s a cptr

variable (st ar) in
/-- `CaQG` with `CaRunR`. -/
def CaQR (Dec : S → U64 → Prop) (H : Heap) (Cs OS Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64)
    (s : S) (a : A) : Prop :=
  ∀ cptr, obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr →
    Dec s cptr ∧ SnFlt st H Cs OS Ac s ∧ CaRunR st ar H Cs OS Ac extra slot s a cptr

variable (st ar) in
/-- **The `Send` / `NBSend` entry's per-run premise** (`SnPreG` with `SnRunR`). -/
def SnPreR (Dec : S → U64 → Prop) (H : Heap) (Cs OS Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (slot : U64) (blk : Bool) (s : S) (a : A) : Prop :=
  obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
    obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
      obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
        sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
          SnQR st ar Dec H Cs OS Ac extra slot blk s2 a2 ⦄ ⦄ ⦄ ⦄

variable (st ar) in
/-- **The `SysCall` entry's per-run premise** (`CaPreG` with `CaRunR`). -/
def CaPreR (Dec : S → U64 → Prop) (H : Heap) (Cs OS Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (slot : U64) (s : S) (a : A) : Prop :=
  obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
    obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
      obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
        sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
          CaQR st ar Dec H Cs OS Ac extra slot s2 a2 ⦄ ⦄ ⦄ ⦄

/-- **`SnPreR → SnPreG`** at a chain state, for any `Dec` giving `LkDec` (module docstring). -/
theorem SnPreR.toG (hA : P0.ArchTotal ar) {s : S} {a : A} {blk : Bool} {Dec : S → U64 → Prop}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hLk : ∀ s2, (∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s2) →
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot → UserOK st H.tcbs Cs H.omega H U s2 →
      ∀ cptr, Dec s2 cptr → LkDec st H Cs OS U Ac s2 cptr)
    (hpre : SnPreR st ar Dec H Cs OS Ac extra slot blk s a) : SnPreG st ar Dec H Cs OS Ac extra slot blk s a :=
  syscall.prefix.addPlace hA a D Pz hU (Q' := SnQG st ar Dec H Cs OS Ac extra slot blk)
    (fun s2 _ hD Pz2 hU2 hq cptr hc =>
      let ⟨x, y, z⟩ := hq cptr hc
      ⟨x, y, z.elim (fun h => let ⟨_, _, D2⟩ := hD
        h.snRun hA D2 Pz2 (hLk s2 hD Pz2 hU2 cptr x)) id⟩) hpre

/-- **`CaPreR → CaPreG`** (as `SnPreR.toG`). -/
theorem CaPreR.toG (hA : P0.ArchTotal ar) {s : S} {a : A} {Dec : S → U64 → Prop}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hLk : ∀ s2, (∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s2) →
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot → UserOK st H.tcbs Cs H.omega H U s2 →
      ∀ cptr, Dec s2 cptr → LkDec st H Cs OS U Ac s2 cptr)
    (hpre : CaPreR st ar Dec H Cs OS Ac extra slot s a) : CaPreG st ar Dec H Cs OS Ac extra slot s a :=
  syscall.prefix.addPlace hA a D Pz hU (Q' := CaQG st ar Dec H Cs OS Ac extra slot)
    (fun s2 _ hD Pz2 hU2 hq cptr hc =>
      let ⟨x, y, z⟩ := hq cptr hc
      ⟨x, y, z.elim (fun h => let ⟨_, _, D2⟩ := hD
        h.caRun hA D2 Pz2 (hLk s2 hD Pz2 hU2 cptr x)) id⟩) hpre

/-- **`SnDecMinX G X` gives `LkDec`** at a chain state. -/
theorem LkDec.ofMinX {G X} {s : S} {cptr : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (h : SnDecMinX st G X H Ac s cptr) : LkDec st H Cs OS U Ac s cptr := fun r1 cap buf info e er ec ei eb ee =>
  let x := SnDecMinX.toFull D Pz hU h r1 cap buf info e er ec ei eb ee
  ⟨x.2.1, x.2.2.1⟩

/-- **`Send` / `NBSend` over the `SnArmI` arms, without the per-run facts of the Notification signal arm**. -/
theorem syscall.syscall.sendI.entR (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (a : A) {number : Std.I64}
    {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreR st ar (fun s c => SnDecMinX st SnArmI (XI st H) H Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendI.entM hA hPl a hnum D Pz
    (SnPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMinX D2 Pz2 hU2 h) hpre) hU

/-- **`SysCall` over the `SnArmI` arms, without the per-run facts of the Notification signal arm**. -/
theorem syscall.syscall.callI.entR (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreR st ar (fun s c => SnDecMinX st SnArmI (XI st H) H Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callI.entM hA hPl a D Pz
    (CaPreR.toG hA D Pz hU (fun _ ⟨_, _, D2⟩ Pz2 hU2 _ h => LkDec.ofMinX D2 Pz2 hU2 h) hpre) hU

end Fl4ProofsA64.P1.W7.R.ST
