/-
P1 (aarch64, A64-P1 Wave-25 slot 5, part 4): **the `Send` / `NBSend` entry premise with the per-run facts discharged on five arms**.

* **`SnRunR2`**: `SnRun` is not needed on the Notification signal arm (`NtfnArm`, W24), the CNode `Copy` / `Mint` arm (`CnCpArm`, S1aEntryW25S5Cn), the `SetTLSBase` / `SetFlags` arms
  (`TlsArm`, `FlagsArm`) or the `Domain` cap arm (`DomainArm`, S1aEntryW25S5Df); every other arm takes the last disjunct. **`SnRunR.toR2`**: `SnRunR → SnRunR2`.
* **`SnQR2`**, **`SnPreR2`**: `SnQR` / `SnPreR` with `SnRunR2`. **`SnPreR.toR2`**: `SnPreR → SnPreR2` (the `.entR2` premise is strictly weaker than the `.entR` one).
* **`SnPreR2.toG`**: at a chain state, `SnPreR2 Dec → SnPreG Dec` for every `Dec` giving `LkDec` there.
The entries over these premises are in S1aEntryW25S5R (`.entR2`). Only the `Send` / `NBSend` shape (the `SysCall` shape keeps `CaRun`).
Named premises: [P] `P0.ArchTotal`. No new [S]/[J]/[W]; no `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW25S5Df

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

variable (st ar) in
/-- **`SnRun` outside the Notification signal, CNode `Copy` / `Mint`, `SetTLSBase`, `SetFlags` (`FlagsArm`, S1aEntryW25S5Df) and `Domain` cap (`DomainArm`, no label condition) arms**. -/
def SnRunR2 (H : Heap) (Cs OS Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (blk : Bool)
    (s : S) (a : A) (cptr : U64) : Prop :=
  NtfnArm st s cptr ∨ CnCpArm st s cptr ∨ TlsArm st s cptr ∨ FlagsArm st s cptr ∨ DomainArm st s cptr ∨ SnRun st ar H Cs OS Ac extra slot blk s a cptr

/-- **`SnRunR → SnRunR2`**. -/
theorem SnRunR.toR2 {blk : Bool} {s : S} {a : A} {cptr : U64} (h : SnRunR st ar H Cs OS Ac extra slot blk s a cptr) :
    SnRunR2 st ar H Cs OS Ac extra slot blk s a cptr :=
  h.elim Or.inl fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

variable (st ar) in
/-- `SnQR` with `SnRunR2`. -/
def SnQR2 (Dec : S → U64 → Prop) (H : Heap) (Cs OS Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64)
    (blk : Bool) (s : S) (a : A) : Prop :=
  ∀ cptr, obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr →
    Dec s cptr ∧ (blk = true → SnFlt st H Cs OS Ac s) ∧ SnRunR2 st ar H Cs OS Ac extra slot blk s a cptr

variable (st ar) in
/-- **The `Send` / `NBSend` entry's per-run premise** (`SnPreR` with `SnRunR2`). -/
def SnPreR2 (Dec : S → U64 → Prop) (H : Heap) (Cs OS Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (slot : U64) (blk : Bool) (s : S) (a : A) : Prop :=
  obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
    obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
      obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
        sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
          SnQR2 st ar Dec H Cs OS Ac extra slot blk s2 a2 ⦄ ⦄ ⦄ ⦄

/-- **`SnPreR → SnPreR2`** (module docstring). -/
theorem SnPreR.toR2 {Dec : S → U64 → Prop} {blk : Bool} {s : S} {a : A}
    (h : SnPreR st ar Dec H Cs OS Ac extra slot blk s a) : SnPreR2 st ar Dec H Cs OS Ac extra slot blk s a := by
  unfold SnPreR at h
  unfold SnPreR2
  refine WP.spec_mono h fun next h1 => ?_
  refine WP.spec_mono h1 fun s1 h2 => ?_
  refine WP.spec_mono h2 fun f h3 => ⟨h3.1, ?_⟩
  refine WP.spec_mono h3.2 fun ⟨s2, a2⟩ h4 => ?_
  simp only [WP.uncurry'_pair] at h4 ⊢
  exact ⟨h4.1, fun cptr hc => ⟨(h4.2 cptr hc).1, (h4.2 cptr hc).2.1, (h4.2 cptr hc).2.2.toR2⟩⟩

/-- **`SnPreR2 → SnPreG`** at a chain state, for any `Dec` giving `LkDec` (module docstring). -/
theorem SnPreR2.toG (hA : P0.ArchTotal ar) {s : S} {a : A} {blk : Bool} {Dec : S → U64 → Prop}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hLk : ∀ s2, (∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s2) →
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot → UserOK st H.tcbs Cs H.omega H U s2 →
      ∀ cptr, Dec s2 cptr → LkDec st H Cs OS U Ac s2 cptr)
    (hpre : SnPreR2 st ar Dec H Cs OS Ac extra slot blk s a) : SnPreG st ar Dec H Cs OS Ac extra slot blk s a :=
  syscall.prefix.addPlace hA a D Pz hU (Q' := SnQG st ar Dec H Cs OS Ac extra slot blk)
    (fun s2 _ hD Pz2 hU2 hq cptr hc =>
      let ⟨x, y, z⟩ := hq cptr hc
      let ⟨_, _, D2⟩ := hD
      let hl := hLk s2 hD Pz2 hU2 cptr x
      ⟨x, y, by
        rcases z with h | h | h | h | h | h
        exacts [h.snRun hA D2 Pz2 hl, h.snRun D2 Pz2 hl, h.snRun hA D2 Pz2 hl, h.snRun hA D2 Pz2 hl,
          h.snRun hA D2 Pz2 hl, h]⟩) hpre

end Fl4ProofsA64.P1.W7.R.ST
