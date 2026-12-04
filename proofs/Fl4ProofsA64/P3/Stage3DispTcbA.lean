/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **the TCB dispatch group** (`Stage3DispBaseA`): UnbindNotification on a bound
thread (`JSyscallA.unbindNtfnA`), SetMCPriority (`JSyscallA.setMcpA`), BindNotification (`JSyscallA.bindNtfnA`).

A new arm is a constructor of `TcbScopeA` and a case of `TcbScopeA.sound`.

Named premises: [P] `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`; [P] `hmb`, `hmax`, `htu`; [S] `h1` (`numNodes = 1`, the remote
stall).
New module.
-/
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.Stage3TcbUnbindA
import Fl4ProofsA64.P3.Stage3TcbMcpA
import Fl4ProofsA64.P3.Stage3TcbBindA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The TCB arms in scope** (module docstring), indexed as the other groups. -/
inductive TcbScopeA (Z : XSetsA) (OS : Set U64) (ar : machine.Arch A) (s : S) (σ : State Unit) :
    U64 → U64 → U64 → Bool → Bool → Bool → Bool → U64 → Aeneas.Std.Array obj.Slot 3#usize →
    (State Unit → Prop) → Prop
  | unbindNtfn
      {slot lbl len buf t : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBUnbindNotification) (hb : L.mem s (boundA t) ≠ 0#u64) :
      TcbScopeA Z OS ar s σ lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.notificationControl (specPtr t) none)).run σ1).1)
  | setMcp
      {slot lbl len buf t p auth argSlot : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBSetMCPriority)
      (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok argSlot))
      (hp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok p)
      (harg : argSlot ∈ OS) (hac : capA st s argSlot = .Thread auth) (hle : ¬ L.mem s (mcpA auth) < p) :
      TcbScopeA Z OS ar s σ lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ∀ κs : CslotPtr, (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs none
            (some (BitVec.ofNat 8 p.val, specPtr auth)) none none)).run σ1).1)
  | bindNtfn
      {slot lbl len buf t p badge ns : U64} {blk call don send : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.TCBBindNotification)
      (he : tcb.extra ⟨len, buf, call, slot, extra⟩ 0#usize = ok (some ns))
      (hns : ns ∈ OS) (hncap : capA st s ns = .Notification p badge send true)
      (hfree : L.mem s (boundA t) = 0#u64) (hq : obj.Ntfn.head st p s = ok 0#u64)
      (hnfree : obj.Ntfn.bound_tcb st p s = ok 0#u64) :
      TcbScopeA Z OS ar s σ lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok [], σ') ∈ ((fl4InvokeTcb (.notificationControl (specPtr t) (some (specPtr p)))).run σ1).1)

variable {st}

/-- **The TCB group is sound** (module docstring). -/
theorem TcbScopeA.sound {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
    {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : TcbScopeA st Z OS ar s σ lbl len slot blk call don fp buf extra Out) :
    DispPostA st AR ar hPl.ipa s a m lbl len slot blk call don fp buf extra Out := by
  cases h with
  | unbindNtfn hCs h1 hslot hcov hcap hext hSC hlbl hb =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.unbindNtfnA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl hb
    exact ⟨_, _, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, A64RelS3.ofJ J2⟩
  | setMcp hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.setMcpA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle
    exact ⟨_, _, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, A64RelS3.ofJ J2⟩
  | bindNtfn hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl he hns hncap hfree hq hnfree =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.bindNtfnA hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl he hns hncap hfree hq hnfree
    exact ⟨_, _, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, A64RelS3.ofJ J2⟩

end

end

end Fl4ProofsA64.P3
