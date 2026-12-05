/-
P3 (aarch64, A64-P3 Lift 1b, T3 dispatch): **the Domain dispatch group** (`Stage3DispBaseA`): `DomainSetSet` on any
thread, the caller included (`P3/Stage3LiftDomainA`'s `setDomainA`), and `DomainScheduleConfigure` /
`DomainScheduleSetStart` (`P3/Stage3DomSchedA`'s `domConfigureA`, `domSetStartA`).

Named premises: `set`: [P] `hCs`; [S] `h1` (`numNodes = 1`: the target is on this core and its stall stalls nothing,
`P3/Stage3StallA`). `configure` and `setStart`: none beyond the accepted decode's conditions on the message words and
the schedule words.
-/
import Fl4ProofsA64.P3.Stage3LiftDomainA
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.Stage3StallA
import Fl4ProofsA64.P3.Stage3LiftBodyA
import Fl4ProofsA64.P3.DelNtfnRecA
import Fl4ProofsA64.P3.Stage3DomSchedA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The Domain arms in scope** (module docstring). -/
inductive DomScopeA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (ar : machine.Arch A) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) :
    U64 → U64 → U64 → Bool → Bool → Bool → Bool → U64 → Aeneas.Std.Array obj.Slot 3#usize →
    (Fl4SpecA64.State Unit → Prop) → Prop
  | set (slot : U64) (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Domain)
      (len buf x0 t : U64) (blk call don : Bool) (extra : Aeneas.Std.Array obj.Slot 3#usize)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hl : len ≠ 0#u64) (hd : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok 0#u64)
      (he : Array.index_usize extra 0#usize = ok x0) (hx : x0 ≠ 0#u64) (hx0 : x0 ∈ OS)
      (hcx : capA st s x0 = .Thread t)
      (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) :
      DomScopeA AR Z OS ar s a σ fl4_abi.label.DomainSetSet len slot blk call don false buf extra
        (fun σ' => ∃ σ1,
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          Fl4SpecA64.invokeDomain (Z := Unit) (.invokeDomainSet (specPtr t) 0) σ1 = ({((), σ')}, False))
  | configure (slot : U64) (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Domain)
      (len buf dur : U64) (blk call don : Bool) (extra : Aeneas.Std.Array obj.Slot 3#usize)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hl : ¬ len < 3#u64) (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok 0#u64)
      (hd : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok 0#u64)
      (hu : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok dur) (hmax : dur.val < 2 ^ 56)
      (hend : dur = 0#u64 → Sched.domStartWordA (st := st) s ≠ 0#u64) :
      DomScopeA AR Z OS ar s a σ fl4_abi.label.DomainScheduleConfigure len slot blk call don false buf extra
        (fun σ' => ∃ σ1,
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          Fl4SpecA64.invokeDomain (Z := Unit)
            (.invokeDomainScheduleConfigure 0 0 (Fl4SpecA64.ucast Fl4SpecA64.domainDurationLen dur.bv)) σ1 =
            ({((), σ')}, False))
  | setStart (slot : U64) (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Domain)
      (len buf idx w : U64) (blk call don : Bool) (extra : Aeneas.Std.Array obj.Slot 3#usize)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hl : ¬ len < 1#u64) (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok idx)
      (hidx : idx < layout.NUM_DOMAIN_SCHEDULES) (hw : sched.dom_sched_duration st s idx = ok w) (hw0 : w ≠ 0#u64) :
      DomScopeA AR Z OS ar s a σ fl4_abi.label.DomainScheduleSetStart len slot blk call don false buf extra
        (fun σ' => ∃ σ1,
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          Fl4SpecA64.invokeDomain (Z := Unit) (.invokeDomainScheduleSetStart idx.val) σ1 = ({((), σ')}, False))

variable {st}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The Domain group is sound.** -/
theorem DomScopeA.sound (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop}
    (h : DomScopeA st AR Z OS ar s a σ lbl len slot blk call don fp buf extra Out) :
    DispPostA st AR ar hPl.ipa n Z.Cs s a m lbl len slot blk call don fp buf extra Out := by
  cases h with
  | set slot hsl hcov hcap len buf x0 t blk call don extra hext hSC hl hd he hx hx0 hcx hCs h1 =>
    have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hx0).1.2.2.2.2.2 t hcx
    have T := J.toJStage3A.toTA J.sact J.noSwitch
    have hon : L.mem s (affA t) = L.cpu s := T.onCore_single hCs h1 ht
    have hstall := J.stallTA hCs h1 ht
    obtain ⟨σ1, σ2, s2, h1, h2, hdec, ⟨xc, hxc, hra⟩, Q, J2⟩ :=
      J.setDomainA hA hM hPl hfm hsl hcov hcap hext hSC hl hd he hx hx0 hcx hon hstall
    have hcur : σ2.curThread = σ.curThread := by
      obtain ⟨f, h | h⟩ := hra <;> rw [h] <;> rfl
    exact ⟨_, s2, a, σ2, hdec, ⟨σ1, h1, h2⟩, Sched.curW_keptA J.toJStage3A J2 hcur,
      A64RelS3.ofJ J2 (Sched.BodyOKA.ofRqAct J hxc hra), (by intro e; cases e)⟩
  | configure slot hsl hcov hcap len buf dur blk call don extra hext hSC hl hi hd hu hmax hend =>
    obtain ⟨σ1, σ2, s2, h1, h2, hdec, B, hcur, Q, J2⟩ :=
      J.domConfigureA hA hM hPl hfm hsl hcov hcap hext hSC hl hi hd hu hmax hend (blk := blk) (call := call)
        (don := don)
    exact ⟨_, s2, a, σ2, hdec, ⟨σ1, h1, h2⟩, Sched.curW_keptA J.toJStage3A J2 hcur, A64RelS3.ofJ J2 B,
      (by intro e; cases e)⟩
  | setStart slot hsl hcov hcap len buf idx w blk call don extra hext hSC hl hi hidx hw hw0 =>
    obtain ⟨σ1, σ2, s2, h1, h2, hdec, B, hcur, Q, J2⟩ :=
      J.domSetStartA hA hM hPl hfm hsl hcov hcap hext hSC hl hi hidx hw hw0 (blk := blk) (call := call) (don := don)
    exact ⟨_, s2, a, σ2, hdec, ⟨σ1, h1, h2⟩, Sched.curW_keptA J.toJStage3A J2 hcur, A64RelS3.ofJ J2 B,
      (by intro e; cases e)⟩

end

end

end Fl4ProofsA64.P3
