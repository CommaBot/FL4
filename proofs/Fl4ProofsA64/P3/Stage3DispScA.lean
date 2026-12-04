/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **the SchedContext dispatch group** (`Stage3DispBaseA`): Bind of a notification
(`JSyscallA.scBindNtfnA`) and UnbindObject of the SC's notification (`JSyscallA.scUnbindNtfnA`).

A new arm is a constructor of `ScScopeA` and a case of `ScScopeA.sound`.

Named premises: [P] `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`; [S] `h1` (`numNodes = 1`, the remote stall).
New module.
-/
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.Stage3ScNtfnA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The SchedContext arms in scope** (module docstring), indexed as the other groups. -/
inductive ScScopeA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (ar : machine.Arch A) (s : S) (a : A)
    (σ : State Unit) :
    U64 → U64 → U64 → Bool → Bool → Bool → Bool → U64 → Aeneas.Std.Array obj.Slot 3#usize →
    (State Unit → Prop) → Prop
  | bindNtfn
      {slot lbl len buf sc sz p badge : U64} {blk call don send recv : Bool}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.SchedContextBind)
      (he : schedcontext.extra_cap st s extra 0#usize = ok (some (.Notification p badge send recv)))
      (hn : obj.Sc.ntfn st sc s = ok 0#u64) (hn' : obj.Ntfn.sc st p s = ok 0#u64) :
      ScScopeA AR Z OS ar s a σ lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          invokeSchedContext (Z := Unit) (.invokeSchedContextBind (specPtr sc)
            (.notificationCap (specPtr p) badge.bv (rightsOfA send recv false false))) σ1 = ({([], σ')}, False))
  | unbindNtfn
      {slot lbl len buf sc sz p badge : U64} {blk call don send recv : Bool}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.SchedContextUnbindObject)
      (he : schedcontext.extra_cap st s extra 0#usize = ok (some (.Notification p badge send recv)))
      (hn : obj.Sc.ntfn st sc s = ok p) :
      ScScopeA AR Z OS ar s a σ lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          invokeSchedContext (Z := Unit) (.invokeSchedContextUnbindObject (specPtr sc)
            (.notificationCap (specPtr p) badge.bv (rightsOfA send recv false false))) σ1 = ({([], σ')}, False))

variable {st}

/-- **The SchedContext group is sound** (module docstring). -/
theorem ScScopeA.sound {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : ScScopeA st AR Z OS ar s a σ lbl len slot blk call don fp buf extra Out) :
    DispPostA st AR ar hPl.ipa s a m lbl len slot blk call don fp buf extra Out := by
  cases h with
  | bindNtfn hCs h1 hslot hcov hcap hext hSC hlbl he hn hn' =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.scBindNtfnA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl he hn hn'
    exact ⟨_, _, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, A64RelS3.ofJ J2⟩
  | unbindNtfn hCs h1 hslot hcov hcap hext hSC hlbl he hn =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.scUnbindNtfnA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl he hn
    exact ⟨_, _, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, A64RelS3.ofJ J2⟩

end

end

end Fl4ProofsA64.P3
