/-
# P2 (line P2-NBW, generation 3): the accepted NBWait entry keeps the chain's stable ghosts

SlJStPostIo's `jreachSt_ioSt` for the NBWait local entry `handle_nbwait_local` (fl4-sync's `local_nbwait`).

* `LocNbw`: the accepted NBWait runs with their spec outcomes (U29's syscall clause: a native number `n`, its
  spec syscall `c`, an outcome of `fl4KernelEntrySyscall true c`; `nt` the notification fl4-sync names).
* **`jreachSt_nbwSt`**: from every `JReachSt` state, an accepted `handle_nbwait_local … n nt` has an outcome `σ'`
  of `fl4KernelEntrySyscall true c` with `JReachSt` at `(s', a', σ')` through a `LocSt` step: P3's
  `kernel_entry_nbw_localSt17` (StPostNbwTop, `StPostNbw`) at the chain's own ghosts; the kernel-state base by
  `ksbEq_of_irqNode` with P3 `SInvU.nk_fl4KernelEntrySyscall`.
* **`LocAllN`** / `LocAllNSt`: SlJStLocTop's `LocAll` with `LocNbw` beside it (`LocAll ∨ LocNbw`; `LocAll` itself
  and its users unchanged). `LocKeepSt` of `LocAllNSt` is `locKeepSt_st`; `locAllN_of_all` / `locAllN_of_nbw`
  embed both step kinds, so every `jreachSt_*St` of SlJStLocTop's chain (each generic in the step relation through
  its `hsub`) and `jreachSt_nbwSt` close the same `JReachSt … LocAllNSt` set.

Inputs: U29's syscall-clause inputs that the route reads (`hct`, `hn`, `hflag`, `hFin`); platform premises U29's
(a subset). No new premise.
-/
import Fl4Proofs.P2.SlJStLocTop
import Fl4Proofs.P3.StPostNbwTop
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2.PathObl
open fl4_core Fl4Proofs.P1 Fl4Proofs.P2.OwnMap
open Fl4Proofs.P3 Fl4Proofs.P3.Sched Fl4Proofs.P3.Vs Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} (arI : machine.Arch A)

/-- (P2-NBW gen 3) **The accepted NBWait runs** with their spec outcomes (module docstring). -/
def LocNbw (s : S) (a : A) (σ : Fl4Spec.State Unit) (s' : S) (a' : A) (σ' : Fl4Spec.State Unit) : Prop :=
  ∃ (n : I64) (c : Fl4Spec.Syscall) (nt : U64), NativeSys n c ∧
    syscall.handle_nbwait_local st arI s a n nt = ok (true, s', a') ∧
    ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscall (Z := Unit) true c σ).1

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}

set_option maxHeartbeats 4000000 in
/-- (P2-NBW gen 3) **The accepted NBWait entry from a `JReachSt` state** (module docstring). -/
theorem jreachSt_nbwSt [Fl4Proofs.P1.PlainStore st] (hARI : ARIface arI AR) (hA : P0.ArchTotal arI)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlat arI MR) (hKD : MRKeepD arI MR)
    (hPA : PPPlatA arI AR) (hT : TimeAgree arI) (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hRef : ArchRefines arI AR) (hDR : SetDlDetR (A := A) MR)
    {Loc : S → A → Fl4Spec.State Unit → S → A → Fl4Spec.State Unit → Prop}
    {th : TypedHeap} {B : Set (U64 × Fl4Spec.Word)} {H : Heap} {Cs : Set U64} {k : U64}
    (hK : LocKeepSt (L := L) arI AR Loc th B H Cs)
    (hsub : ∀ s a σ s' a' σ', LocSt (L := L) arI AR (LocNbw (st := st) arI) th B H Cs s a σ s' a' σ' →
      Loc s a σ s' a' σ')
    {s : S} {a : A} {σ : Fl4Spec.State Unit} (hJ : JReachSt (L := L) arI AR MR Loc th B H Cs k s a σ)
    (n : I64) (c : Fl4Spec.Syscall) (nt : U64) (hct : σ.curThread ≠ σ.idleThread) (hn : NativeSys n c)
    (hflag : ∀ ct v, sched.cur_thread st s = ok ct → obj.Tcb.flags st ct (L.wr s (regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄)
    (hFin : ∀ x ∈ (specFront c σ).1, ∀ (Z' : XSets) (H' : P1.Heap) (Cs' Ac' : Set U64)
      (Lst' : U64 → List U64) (D' : Set U64) (s' : S) (a' : A),
        KFrontF (L := L) arI n s a s' a' →
        JAtZR (L := L) arI AR Z' H' Cs' Ac' Lst' D' s' a' x.2 →
        KFinAtR13 (L := L) arI AR Z' H' Cs' s' a' x.2)
    {s' : S} {a' : A} (hrun : syscall.handle_nbwait_local st arI s a n nt = ok (true, s', a')) :
    ∃ σ', ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscall (Z := Unit) true c σ).1 ∧
      JReachSt (L := L) arI AR MR Loc th B H Cs k s' a' σ' := by
  obtain ⟨Z, Ac, Lst, D, hth, hB, -, J, hvx⟩ := hJ.atSt' hK
  have := hvx
  have hT' := kernel_entry_nbw_localSt17 hARI hA hnd hM hKD hPA hT hmax htu hRef hDR hJ.reach J n c nt hct hn
    hflag hFin
  rw [hrun, WP.spec_ok] at hT'
  obtain ⟨σ', hy, hR', G, V, Ac', Lst', D', J'⟩ := hT' rfl
  have hks : L.ksb s' = L.ksb s :=
    ksbEq_of_irqNode J J' (SInvU.nk_fl4KernelEntrySyscall (N := σ.interruptIrqNode) true c σ rfl _ hy)
  refine ⟨σ', hy, .loc hJ (hsub _ _ _ _ _ _ ⟨⟨n, c, nt, hn, hrun, hy⟩, hks,
    Z.mv G V, Ac', Lst', D', hth, hB, J', ⟨hvx.eq⟩⟩) hR'⟩

end

/-! ## `LocNbw` beside `LocAll` -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} (arI : machine.Arch A)
variable (AR : A → Fl4Spec.Cr3 → Prop)

/-- (P2-NBW gen 3) **The accepted local runs proved stable, NBWait included** (module docstring). -/
def LocAllN (s : S) (a : A) (σ : Fl4Spec.State Unit) (s' : S) (a' : A) (σ' : Fl4Spec.State Unit) : Prop :=
  LocAll (st := st) arI s a σ s' a' σ' ∨ LocNbw (st := st) arI s a σ s' a' σ'

/-- (P2-NBW gen 3) **The chain's step relation with NBWait** (module docstring). -/
abbrev LocAllNSt (th : TypedHeap) (B : Set (U64 × Fl4Spec.Word)) (H : Heap) (Cs : Set U64) :
    S → A → Fl4Spec.State Unit → S → A → Fl4Spec.State Unit → Prop :=
  LocSt (L := L) arI AR (LocAllN (st := st) arI) th B H Cs

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}
variable {th : TypedHeap} {B : Set (U64 × Fl4Spec.Word)} {H : Heap} {Cs : Set U64}

/-- (P2-NBW gen 3) **A `LocSt` step of any `LocAll` kind is a `LocAllNSt` step** (module docstring). -/
theorem locAllN_of_all {Loc0 : S → A → Fl4Spec.State Unit → S → A → Fl4Spec.State Unit → Prop}
    (h : ∀ s a σ s' a' σ', Loc0 s a σ s' a' σ' → LocAll (st := st) arI s a σ s' a' σ') :
    ∀ s a σ s' a' σ', LocSt (L := L) arI AR Loc0 th B H Cs s a σ s' a' σ' →
      LocAllNSt (L := L) arI AR th B H Cs s a σ s' a' σ' :=
  fun _ _ _ _ _ _ ⟨h1, h2⟩ => ⟨Or.inl (h _ _ _ _ _ _ h1), h2⟩

/-- (P2-NBW gen 3) **A `LocSt` NBWait step is a `LocAllNSt` step.** -/
theorem locAllN_of_nbw :
    ∀ s a σ s' a' σ', LocSt (L := L) arI AR (LocNbw (st := st) arI) th B H Cs s a σ s' a' σ' →
      LocAllNSt (L := L) arI AR th B H Cs s a σ s' a' σ' :=
  fun _ _ _ _ _ _ ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩

/-- (P2-NBW gen 3) **`LocKeepSt` of the chain's step relation with NBWait** (`locKeepSt_st`). -/
theorem locKeepSt_allN : LocKeepSt (L := L) arI AR (LocAllNSt (L := L) arI AR th B H Cs) th B H Cs :=
  locKeepSt_st _ _ _ _ _

end

end Fl4Proofs.P2.PathObl
