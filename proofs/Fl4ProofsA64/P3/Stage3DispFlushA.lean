/-
P3 (aarch64, A64-P3 Lift 1, T3 dispatch): **the cache-maintenance dispatch group** (`Stage3DispBaseA`): the
VSpace-root, Stage-2 root and frame flushes (`P3/Stage3LiftFlushA`).

Named premises: [P] `ArchKeepsA`, `S2IpaE` (Stage-2 and frame constructors).

Pinning: each constructor's extra caps and message words are the front end's (`FrontPinA`); the spec decode's
`CapRef` argument is `[]` (the cache-maintenance decoders do not read it).
-/
import Fl4ProofsA64.P3.Stage3LiftFlushA
import Fl4ProofsA64.P3.Stage3DispBaseA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- The spec outcome of one cache-maintenance invocation with decoder result `D`. -/
def FlushOutA (σ : Fl4SpecA64.State Unit)
    (D : Set (Except Fl4SpecA64.SyscallError Fl4ArchInvocation × Fl4SpecA64.State Unit) × Prop)
    (σ' : Fl4SpecA64.State Unit) : Prop :=
  (σ' = σ ∧ ∃ e', D = ({(.error e', σ)}, False)) ∨
    ∃ inv x rv, (.ok inv, σ) ∈ D.1 ∧ ¬ D.2 ∧ σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (.ok rv, σ') ∈ ((fl4ArchPerformInvocation (Z := Unit) inv).run (stUpdA σ σ.curThread x .restart)).1

/-- **The cache-maintenance arms in scope** (module docstring). -/
inductive FlScopeA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (ar : machine.Arch A) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) :
    U64 → U64 → U64 → Bool → Bool → Bool → Bool → U64 → Aeneas.Std.Array obj.Slot 3#usize →
    (Fl4SpecA64.State Unit → Prop) → Prop
  | vsRoot
      (K : ArchKeepsA ar AR) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
      (hcov : SlotCov st OS s (cslotAddrA cte)) (ptr asid : U64) (mp : Bool)
      (hcap : capA st s (cslotAddrA cte) = .Pml4 ptr mp asid)
      (lbl length buf : U64) (hl : 42 ≤ lbl.val ∧ lbl.val ≤ 45) (blk call don fp : Bool)
      (extra : Aeneas.Std.Array obj.Slot 3#usize) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (args : List U64) (hlen : length.val = args.length)
      (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
      (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (mi : Fl4SpecA64.MessageInfo) (c : Fl4SpecA64.Cap)
      (buffer : Option Fl4SpecA64.ObjRef)
      (hF : FrontPinA Z.th σ (cslotAddrA cte) mi cte c exs buffer (args.map UScalar.bv)) :
      FlScopeA AR Z OS ar s a σ lbl length (cslotAddrA cte) blk call don fp buf extra
        (FlushOutA σ ((fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf lbl.bv) (args.map UScalar.bv) [] cte
          (.pageTableCap (specPtr ptr) .vsRootPtT (mapDataA mp asid 0#u64)) exs).run σ))
  | s2Root
      (K : ArchKeepsA ar AR) (hIpa : S2IpaE ar a) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
      (hcov : SlotCov st OS s (cslotAddrA cte)) (ptr asid va : U64) (mp : Bool)
      (hcap : capA st s (cslotAddrA cte) = .Ept ptr 0#u64 mp asid va)
      (lbl length buf : U64) (blk call don fp : Bool)
      (extra : Aeneas.Std.Array obj.Slot 3#usize) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (args : List U64) (hlen : length.val = args.length)
      (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
      (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (mi : Fl4SpecA64.MessageInfo) (c : Fl4SpecA64.Cap)
      (buffer : Option Fl4SpecA64.ObjRef)
      (hF : FrontPinA Z.th σ (cslotAddrA cte) mi cte c exs buffer (args.map UScalar.bv)) :
      FlScopeA AR Z OS ar s a σ lbl length (cslotAddrA cte) blk call don fp buf extra
        (FlushOutA σ ((fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf lbl.bv) (args.map UScalar.bv) [] cte
          (.ext (.stage2VSpaceCap (specPtr ptr) (asidDataA mp asid))) exs).run σ))
  | frame
      (K : ArchKeepsA ar AR) (hIpa : S2IpaE ar a) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
      (hcov : SlotCov st OS s (cslotAddrA cte)) (fpa rt asid va : U64) (sz : capability.FrameSize) (dev mp e : Bool)
      (hcap : capA st s (cslotAddrA cte) = .Frame fpa sz rt dev mp e asid va)
      (lbl length buf : U64) (hl : 51 ≤ lbl.val ∧ lbl.val ≤ 54) (blk call don fp : Bool)
      (extra : Aeneas.Std.Array obj.Slot 3#usize) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (args : List U64) (hlen : length.val = args.length)
      (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
      (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
      (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
      (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst)) (mi : Fl4SpecA64.MessageInfo) (c : Fl4SpecA64.Cap)
      (buffer : Option Fl4SpecA64.ObjRef)
      (hF : FrontPinA Z.th σ (cslotAddrA cte) mi cte c exs buffer (args.map UScalar.bv)) :
      FlScopeA AR Z OS ar s a σ lbl length (cslotAddrA cte) blk call don fp buf extra
        (FlushOutA σ ((fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf lbl.bv) (args.map UScalar.bv) [] cte
          (absFrameE e (specPtr fpa) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) exs).run σ))

variable {st}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- `FlushPostA` gives the dispatch post. -/
theorem FlushPostA.dispA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {D : Set (Except Fl4SpecA64.SyscallError Fl4ArchInvocation × Fl4SpecA64.State Unit) × Prop}
    (h : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra
      ⦃ r => FlushPostA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA m σ D r ⦄) :
    DispPostA st AR ar nA n Z.Cs s a m lbl len slot blk call don fp buf extra (FlushOutA σ D) := by
  obtain ⟨⟨r, s', a'⟩, e, p⟩ := spec_existsA h
  cases r with
  | Err er =>
    obtain ⟨J', e', hD, hrel⟩ := p
    exact ⟨_, s', a', σ, e, Or.inl ⟨rfl, e', hD⟩, Sched.curW_keptA J.toJStage3A J' rfl, A64RelS3.ofJ J' J.bodyOKA,
      fun h => hrel.ne_preempted (by injection h)⟩
  | Ok u =>
    cases u
    obtain ⟨inv, x, σ', rv, h1, h2, h3, h4, h5, BK, J'⟩ := p
    exact ⟨_, s', a', σ', e, Or.inr ⟨inv, x, rv, h1, h2, h3, h4, h5⟩, Sched.curW_keptA J.toJStage3A J' BK.cur,
      A64RelS3.ofJ J' (Sched.BodyOKA.ofKeep J h3 BK), (by intro e; cases e)⟩

/-- **The cache-maintenance group is sound.** -/
theorem FlScopeA.sound
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop}
    (h : FlScopeA st AR Z OS ar s a σ lbl len slot blk call don fp buf extra Out) :
    DispPostA st AR ar nA n Z.Cs s a m lbl len slot blk call don fp buf extra Out := by
  cases h with
  | vsRoot K cte hab hcov ptr asid mp hcap lbl length buf hl blk call don fp extra hext args hlen hargs exs =>
    refine FlushPostA.dispA J (H := H) (U := U) (Ac := Ac) (Pp := Pp) (Tb := Tb) (Lv := Lv) (ia := ia) (ie := ie)
      (N := N) (E := E) (Rp := Rp) (Bf := Bf) (stack := stack) (κ := κ) (n := n) (Z := Z) (OS := OS) ?_
    rw [hcap]
    exact J.vsFlushA K cte hab hcov ptr asid mp hcap lbl len buf hl blk call don fp extra hext args hlen hargs
      [] exs
  | s2Root K hIpa cte hab hcov ptr asid va mp hcap lbl length buf blk call don fp extra hext args hlen hargs exs =>
    refine FlushPostA.dispA J (H := H) (U := U) (Ac := Ac) (Pp := Pp) (Tb := Tb) (Lv := Lv) (ia := ia) (ie := ie)
      (N := N) (E := E) (Rp := Rp) (Bf := Bf) (stack := stack) (κ := κ) (n := n) (Z := Z) (OS := OS) ?_
    rw [hcap]
    exact J.s2FlushA K hIpa cte hab hcov ptr asid va mp hcap lbl len buf blk call don fp extra hext args hlen
      hargs [] exs
  | frame K hIpa cte hab hcov fpa rt asid va sz dev mp e hcap lbl length buf hl blk call don fp extra hext args hlen
      hargs x0 hx0 exs hex =>
    refine FlushPostA.dispA J (H := H) (U := U) (Ac := Ac) (Pp := Pp) (Tb := Tb) (Lv := Lv) (ia := ia) (ie := ie)
      (N := N) (E := E) (Rp := Rp) (Bf := Bf) (stack := stack) (κ := κ) (n := n) (Z := Z) (OS := OS) ?_
    rw [hcap]
    exact J.frFlushA K hIpa cte hab hcov fpa rt asid va sz dev mp e hcap lbl len buf hl blk call don fp extra hext
      args hlen hargs x0 hx0 [] exs hex

end

end

end Fl4ProofsA64.P3
