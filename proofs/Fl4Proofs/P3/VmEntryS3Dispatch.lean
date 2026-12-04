import Fl4Proofs.P3.VmInvAfterX
import Fl4Proofs.P3.VmKEntry
import Fl4Proofs.P3.VmEntryS3Decode

/-!
The reached VM invocation decoder receives the successful lookup equation
for the invoked slot and capability. It applies to ordinary invocations
and to the first phase of the three receive continuations.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open Classical fl4_core Fl4Proofs.P1 Vs Notif Endp Ipc Sched

noncomputable section

variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable (arI : machine.Arch A) (AR : A → Fl4Spec.Cr3 → Prop)
variable (MR : A → Fl4Spec.MachineState → Prop)

/-- Decode the cap actually selected for this invocation. -/
def VDispReachAtFor (scope : U64 → capability.Cap → Prop) (on rc : Fl4Spec.ObjRef → Bool) (Z : XSets) (s : S) (ar : A) (σ : Fl4Spec.State Unit) (ct : U64)
    (is_call blocking can_donate first_phase : Bool) (cptr : U64) : Prop :=
  ∀ (info : msginfo.MessageInfo) (mi : Fl4Spec.MessageInfo) (buf : U64) (buffer : Option Fl4Spec.ObjRef)
    (r2 : core.result.Result (Aeneas.Std.Array obj.Slot 3#usize) error.Fault)
    (er : Except Fl4Spec.Fault (List (Fl4Spec.Cap × Fl4Spec.CslotPtr))) (args : List Fl4Spec.Data),
    msg.msg_info st s ct = ok info → Fl4Spec.getMessageInfo (Z := Unit) ct.bv σ = ({(mi, σ)}, False) →
    msg.lookup_ipc_buffer st s false ct = ok buf →
    Fl4Spec.lookupIpcBuffer (Z := Unit) false ct.bv σ = ({(buffer, σ)}, False) →
    ipc.lookup_extra_caps st s ct buf info = ok r2 →
    (Fl4Spec.lookupExtraCaps (Z := Unit) ct.bv buffer mi).run σ = ({(er, σ)}, False) →
    Fl4Spec.getMrs (Z := Unit) ct.bv buffer mi σ = ({(args, σ)}, False) →
    ∀ (sl : Fl4Spec.CslotPtr) (c : capability.Cap) (e : Aeneas.Std.Array obj.Slot 3#usize)
      (exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)), (∃ p, sl.1 = p.bv ∧ Z.th p = some (.cnode sl.2.length)) →
      capAt (L.mem s) (cslotAddr sl) = ok c →
      Fl4Spec.getCap (Z := Unit) sl σ = ({(absCap c, σ)}, False) → LookAt ct cptr σ sl c → r2 = .Ok e → er = .ok exs → scope info.label c →
      syscall.decode_invocation st arI s ar info.label (msgLen info buf) (cslotAddr sl) c blocking is_call
        can_donate first_phase buf e ⦃ res =>
          let m := specDecV first_phase mi.miLabel args (Fl4Spec.toBl cptr.bv) sl c exs buffer
          VDispPostVEX (L := L) arI AR MR on rc σ blocking is_call can_donate m s res ∨
            VDispReplyVEX (L := L) arI (AR := AR) on rc σ blocking is_call can_donate m ct s res ⦄

/-- All caps returned by lookup. -/
abbrev VDispReachAt := VDispReachAtFor (L := L) arI AR MR (fun _ _ => True)

/-- An EPT page-map label takes the EPT decoder independently of the
mapping fields in a selected frame cap. -/
def FrameMapEptAt (lbl : U64) : capability.Cap → Prop
  | .Frame .. => lbl = fl4_abi.label.X86PageMapEPT
  | _ => False

/-- The native decoder branches remaining after the VM-side split. -/
abbrev VDispReachNativeAt := VDispReachAtFor (L := L) arI AR MR
  (fun lbl c => NativeCap c ∧ ¬ FrameMapEptAt lbl c)

set_option maxHeartbeats 4000000 in
/-- Assemble the VM branches and the selected native decoder branches.
A Frame at `X86PageMapEPT` is handled by the EPT decoder before the
native-cap split, including an unmapped Frame. -/
theorem VmEptState.dispatchReached [PlainStore st]
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    (hRef : ArchRefines arI AR) (hVA : ZvVirtAgree arI)
    (hK : ARKeep arI AR) (hSy : ZvSyncKeep arI AR) (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    (hAT : P0.ArchTotal arI) (hAM : ARMask arI AR) (hVal : PortInValAt arI a σ)
    (on rc : Fl4Spec.ObjRef → Bool) {ct : U64} (hct : sched.cur_thread st s = ok ct) (hRun : ZvCtRun σ ct)
    (call blk don fp : Bool) (cptr : U64)
    (hNative : VDispReachNativeAt (L := L) arI AR MR on rc Z s a σ ct call blk don fp cptr) :
    VDispReachAt (L := L) arI AR MR on rc Z s a σ ct call blk don fp cptr := by
  intro info mi buf buffer r2 er args hinfo hmi hbuf hbufS hr2 her hmrs sl c ex exs hsl hc hcs hlook hr he _
  by_cases hMap : FrameMapEptAt info.label c
  · cases c <;> try exact hMap.elim
    case Frame ptr sz rights dev m ep asid va =>
      have hLabel : info.label = fl4_abi.label.X86PageMapEPT := hMap
      obtain ⟨hlbl, q⟩ := J.1.1.selectedDecode hct hinfo hmi hbuf hbufS hr2 her hmrs hsl hc hlook hr he
      rw [← hlbl, hLabel]
      exact WP.spec_mono (J.selectedFrameMapEpt hni hRef hVA q buffer on rc blk call don fp) fun _ h => Or.inl h
  · by_cases hN : NativeCap c
    · exact hNative info mi buf buffer r2 er args hinfo hmi hbuf hbufS hr2 her hmrs sl c ex exs hsl hc hcs
        hlook hr he ⟨hN, hMap⟩
    · exact (J.dispatchAtNonNativeX arI AR MR hni hRef hVA hK hSy hCap hAT hAM hVal on rc hct hRun call blk don fp cptr)
        info mi buf buffer r2 er args hinfo hmi hbuf hbufS hr2 her hmrs sl c ex exs hsl hc hcs hr he hN

variable {arI AR MR}

/-- Pass the successful lookup to the reached decoder.
[J] Entry/current-thread facts and the decoder's selected-cap post.
[P] The invocation's machine and scheduler agreements. -/
theorem VmEptState.handleInvocationReached (hAK : ARKeep arI AR) (hA : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    (hM : MachPlatC arI MR) (hPA : PPPlatA arI AR) (on rc : Fl4Spec.ObjRef → Bool)
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64}
    {D : Set U64} {s : S} {ar : A} {σ : Fl4Spec.State Unit}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s ar σ) (hni : Entered σ)
    {ct : U64} (hct : sched.cur_thread st s = ok ct) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (is_call blocking can_donate first_phase : Bool) (cptr : U64)
    (hD : VDispReachAt (L := L) arI AR MR on rc Z s ar σ ct is_call blocking can_donate first_phase cptr) :
    syscall.handle_invocation st arI s ar is_call blocking can_donate first_phase cptr ⦃ res =>
      HIPostVEX (L := L) arI AR MR on rc σ is_call blocking can_donate first_phase cptr res ⦄ := by
  have hB := JAtZB.xferH (J := J.1.1)
  obtain ⟨info, mi, buf, buffer, r2, er, argsU, h1, h2, h3, h4, h5, h6, h7⟩ :=
    JAtZB.frontEx arI J.1.1 hB.1 hB.2.1 hct
  exact J.handleInvocationAtLookupX arI hAK hA hnd hM hPA on rc hni hct hnq hvfh is_call blocking can_donate first_phase
    cptr info h1 mi h2 buf h3 buffer h4 r2 h5 er h6 _ h7
    (fun sl c e exs hsl hc hsc hlook h2e hre => hD info mi buf buffer r2 er _ h1 h2 h3 h4 h5 h6 h7 sl c e exs hsl hc hsc hlook h2e hre trivial)

end

end Fl4Proofs.P3
