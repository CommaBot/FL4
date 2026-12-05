/-
P3 (aarch64, A64-P3 Lift 1b, T3 dispatch): **`InvSpecA` over the whole dispatch scope** (`DispScopeA`: Plan B's four
groups and the five Lift 1 groups), in the shape of the `InvSpecA` clause of `JSyscallA.invocationA`'s `hScope`.
`P3/Stage3ScopeA`'s `hScopeA` takes a `DispScopeA` member at every invocation site and gives this clause.

Named premises: those of the arms, [P] `IrqPlatA` (IRQ control issue). New module.
-/
import Fl4ProofsA64.P3.Stage3InvSpecL1IrqTopA
import Fl4ProofsA64.P3.Stage3DispVcpuA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {Clock : A → Fl4SpecA64.MachineState → Prop}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- A Plan B scope member is a dispatch scope member. -/
theorem DispScopeA.of4 {lbl len slot : U64} {blk call don fp : Bool} {buf : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (h : ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock nA lbl len slot blk call
      don fp buf extra Out) :
    ∃ Out, DispScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock nA lbl len slot blk call don
      fp buf extra Out :=
  h.imp fun _ h => Or.inl h

/-- **`InvSpecA` over the dispatch scope** (module docstring). -/
theorem DispScopeA.invSpecA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hIP : IrqPlatA st ar)
    (hCnt : Sched.CounterStepA σ)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {info : msginfo.MessageInfo} {slot buf : U64} {blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {Out : State Unit → Prop}
    (h : DispScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot blk call don fp buf extra Out)
    (hinfo : msg.msg_info st s (L.curW s) = ok info) {cptr : CapRef}
    (r : core.result.Result Unit error.Exc) (s' : S) (a' : A) (σ' : State Unit)
    (hd : syscall.decode_invocation st ar s a info.label (msgLenA info buf) slot (capA st s slot) blk call don fp buf
      extra = ok (r, s', a')) (hOut : Out σ')
    (done : Bool) (hdone : (done = true ∧ r = .Ok ()) ∨ (done = false ∧ r = .Err error.Exc.Preempted))
    (mi : MessageInfo) (sl : CslotPtr) (c : Cap) (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef)
    (args : List Data)
    (hmi : getMessageInfo (Z := Unit) σ.curThread σ = ({(mi, σ)}, False))
    (front : (frontSpecA σ.curThread cptr mi).run σ = ({(.ok (sl, c, excaps, buffer), σ)}, False))
    (hsl : slot = cslotAddrA sl) (hc : CapRelA (capA st s slot) c) (hok : ExtraOKA Z.th (L.mem s) extra excaps)
    (hab : AbsSlotA Z.th sl) (hBV : BufViewA (L.mem s) σ.machineState.underlyingMemory buf buffer)
    (gc : getCap (Z := Unit) sl σ = ({(c, σ)}, False))
    (eib : lookupIpcBuffer (Z := Unit) false σ.curThread σ = ({(buffer, σ)}, False))
    (hex : (lookupExtraCaps (Z := Unit) σ.curThread buffer mi).run σ = ({(.ok excaps, σ)}, False))
    (gargs : getMrs (Z := Unit) σ.curThread buffer mi σ = ({(args, σ)}, False)) :
    InvSpecA call blk don done mi.miLabel args cptr sl c excaps buffer σ σ' := by
  have F : FrontPinA Z.th σ slot mi sl c excaps buffer args := ⟨hmi, hsl, hab, gc, eib, hex, gargs⟩
  have B : ArgsLabA st s info buf mi args := J.argsLabA hinfo hBV hmi gargs
  rcases h with h | h | h | h | h | h | h
  · exact DispScope4A.invSpecA hA hM hPl J hfm h hinfo r s' a' σ' hd hOut done hdone mi sl c excaps buffer args hmi
      front hsl hc hok hab hBV gc eib hex gargs
  · exact FlScopeA.invSpecA J h rfl hd hOut hdone F hc B cptr
  · exact IrqScopeA.invSpecA (hCnt := hCnt) hA hM hPl hIP J hfm h rfl rfl hd hOut hdone F hc hok B cptr
  · exact ReplyScopeA.invSpecA hA hM hPl J hfm h rfl hd hOut hdone F hc B cptr
  · exact DomScopeA.invSpecA hA hM hPl J hfm h rfl rfl hd hOut hdone F hc hok B cptr
  · exact (ErrScopeA.false_of h hd hdone).elim
  · exact VcpuScopeA.invSpecA J h hd hOut hdone F cptr

end

end

end Fl4ProofsA64.P3
