/-
P3 (aarch64, A64-P3 Lift 1a, T3 dispatch): **the one-word-reply dispatch group** (`Stage3DispBaseA`):
`ARMPageGetAddress` (`P3/Stage3LiftGetAddrA`) and `ARMPageTestAndClearAccessed` (`P3/Stage3LiftTestClearA`).

Named premises: those of `getAddrA` and `testClearA` ([P] `ArchKeepsA` for the latter).

Pinning: `testClear`'s message words and extra caps are the front end's (`FrontPinA`); the spec decode's `CapRef`
argument is `[]`.
-/
import Fl4ProofsA64.P3.Stage3LiftGetAddrA
import Fl4ProofsA64.P3.Stage3LiftTestClearA
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.Stage3LiftBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- The spec outcome of a one-word reply invocation `inv`. -/
def ReplySpecA (σ : Fl4SpecA64.State Unit) (call : Bool) (inv : Fl4ArchInvocation) (σ' : Fl4SpecA64.State Unit) :
    Prop :=
  ∃ (x : Fl4SpecA64.Tcb) (σ2 : Fl4SpecA64.State Unit) (w : Fl4SpecA64.Word),
    σ.kheap σ.curThread = some (.tcb x) ∧
    (.ok [w], σ2) ∈ ((fl4ArchPerformInvocation (Z := Unit) inv).run (stUpdA σ σ.curThread x .restart)).1 ∧
    ((), σ') ∈ ((do
      Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, [w]))
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1

/-- The spec outcome of `ARMPageTestAndClearAccessed` with decoder result `D`: rejected, or the one-word reply. -/
def TestClearOutA (σ : Fl4SpecA64.State Unit) (call : Bool) (p : Fl4SpecA64.ObjRef)
    (D : Set (Except Fl4SpecA64.SyscallError Fl4ArchInvocation × Fl4SpecA64.State Unit) × Prop)
    (σ' : Fl4SpecA64.State Unit) : Prop :=
  (σ' = σ ∧ ∃ e', D = ({(.error e', σ)}, False)) ∨
    (D = ({(.ok (.testAndClearAccessed p), σ)}, False) ∧ ReplySpecA σ call (.testAndClearAccessed p) σ')

/-- **The one-word reply arms in scope** (module docstring). -/
inductive ReplyScopeA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (ar : machine.Arch A) (s : S)
    (σ : Fl4SpecA64.State Unit) :
    U64 → U64 → U64 → Bool → Bool → Bool → Bool → U64 → Aeneas.Std.Array obj.Slot 3#usize →
    (Fl4SpecA64.State Unit → Prop) → Prop
  | getAddress
      (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (hcov : SlotCov st OS s (cslotAddrA cte))
      (fpa rt asid va : U64) (sz : capability.FrameSize) (dev mp e : Bool)
      (hcap : capA st s (cslotAddrA cte) = .Frame fpa sz rt dev mp e asid va)
      (len buf : U64) (blk call don fp : Bool) (extra : Aeneas.Std.Array obj.Slot 3#usize)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) :
      ReplyScopeA AR Z OS ar s σ fl4_abi.label.ARMPageGetAddress len (cslotAddrA cte) blk call don fp buf extra
        (ReplySpecA σ call (.spec (.invokePage (.pageGetAddr (specPtr fpa)))))
  | testClear
      (K : ArchKeepsA ar AR) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
      (hcov : SlotCov st OS s (cslotAddrA cte)) (fpa rt asid va : U64) (sz : capability.FrameSize) (dev mp e : Bool)
      (hcap : capA st s (cslotAddrA cte) = .Frame fpa sz rt dev mp e asid va)
      (len buf : U64) (blk call don fp : Bool) (extra : Aeneas.Std.Array obj.Slot 3#usize)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (args : List U64) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (mi : Fl4SpecA64.MessageInfo)
      (c : Fl4SpecA64.Cap) (buffer : Option Fl4SpecA64.ObjRef)
      (hF : FrontPinA Z.th σ (cslotAddrA cte) mi cte c exs buffer (args.map UScalar.bv)) :
      ReplyScopeA AR Z OS ar s σ fl4_abi.label.ARMPageTestAndClearAccessed len (cslotAddrA cte) blk call don fp buf
        extra (TestClearOutA σ call (specPtr fpa) ((fl4ArchDecodeInvocation (Z := Unit) call
          (.ext .armPageTestAndClearAccessed) (args.map UScalar.bv) [] cte
          (absFrameE e (specPtr fpa) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) exs).run σ))

variable {st}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The one-word reply group is sound.** -/
theorem ReplyScopeA.sound (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop}
    (h : ReplyScopeA st AR Z OS ar s σ lbl len slot blk call don fp buf extra Out) :
    DispPostA st AR ar hPl.ipa n Z.Cs s a m lbl len slot blk call don fp buf extra Out := by
  cases h with
  | getAddress cte hab hcov fpa rt asid va sz dev mp e hcap _ _ _ _ _ _ _ hext hSC =>
    obtain ⟨⟨r, s', a'⟩, eq, -, hrO, x, σ2, σ3, w, hx, -, hp, hr, ⟨uc, hsh⟩, Q, Rl, J2⟩ := spec_existsA
      (J.getAddrA hA hM hPl hfm cte hab hcov fpa rt asid va sz dev mp e hcap len buf blk call don fp extra hext hSC
        [] [] [])
    refine ⟨r, s', a', σ3, ?_, ⟨x, σ2, w, hx, hp, hr⟩, Sched.curW_keptA J.toJStage3A J2 (by rw [hsh]; rfl),
      A64RelS3.ofJ J2 (Sched.BodyOKA.ofReply J hx hsh), fun h => absurd (hrO.symm.trans h) (by intro e; cases e)⟩
    rw [hcap]; exact eq
  | testClear K cte hab hcov fpa rt asid va sz dev mp e hcap len buf blk call don fp extra hext hSC args exs =>
    obtain ⟨⟨r, s', a'⟩, eq, h⟩ := spec_existsA
      (J.testClearA hA hM hPl hfm K cte hab hcov fpa rt asid va sz dev mp e hcap len buf blk call don fp extra hext
        hSC args [] exs)
    rcases h with ⟨er, he⟩ | ⟨hD, hrO, x, σ2, σ3, w, hx, -, hp, hr, ⟨uc, hsh⟩, Q, Rl, J2⟩
    · simp only [Prod.mk.injEq] at er
      obtain ⟨e', hDe, ex, hrx, hrel⟩ := he
      refine ⟨r, s', a', σ, by rw [hcap]; exact eq, Or.inl ⟨rfl, e', hDe⟩, by rw [er.1], ?_,
        fun h => (hrel.ne_preempted) (by have := hrx.symm.trans h; injection this)⟩
      rw [er.1, er.2]
      exact A64RelS3.ofJ J.toJStage3A J.bodyOKA
    · exact ⟨r, s', a', σ3, by rw [hcap]; exact eq, Or.inr ⟨hD, x, σ2, w, hx, hp, hr⟩,
        Sched.curW_keptA J.toJStage3A J2 (by rw [hsh]; rfl), A64RelS3.ofJ J2 (Sched.BodyOKA.ofReply J hx hsh),
        fun h => absurd (hrO.symm.trans h) (by intro e; cases e)⟩

end

end

end Fl4ProofsA64.P3
