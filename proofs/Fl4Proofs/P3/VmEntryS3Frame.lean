/-
A selected native Frame cap at a VM entry, every label: PageMap and PageUnmap
(`VmEntryS3FrameMap`), PageMapEPT (`selectedFrameMapEpt`), DeriveSubframe, TestAndClearAccessed, GetAddress and the
illegal labels (VmDisp's frame leaves, generalised in place to any mapping state).
[P] Native VSpace architecture refinement and VM agreement. No existing statement changed.
-/
import Fl4Proofs.P3.VmEntryS3FrameMap
import Fl4Proofs.P3.FrontEndLabel
import Fl4Proofs.P3.XTopJointVsMap

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Vs Notif Endp Ipc Sched Fl4Proofs.P1

noncomputable section
section
variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {Z : XSets} {H : P1.Heap} {Cs Ac D V X : Set U64} {Lst : U64 → List U64}
variable {XL : U64 → Nat} {s : S} {a : A} {σ : Fl4Spec.State Unit}

set_option maxHeartbeats 4000000 in
/-- **A selected native Frame cap, every label** (module docstring): PageMap / PageUnmap by
`selectedNativeFrameS3`, PageMapEPT by `selectedFrameMapEpt`, DeriveSubframe, TestAndClearAccessed and GetAddress by the
VmDisp leaves, every other label `IllegalOperation`.
[J] The running caller at the reached dispatch. [P] Native VSpace refinement and VM agreement. -/
theorem VmEptState.selectedFrameS3 [PlainStore st]
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR) (hVA : ZvVirtAgree arI)
    {lbl ct cptr len buf p rt asid va : U64} {sz : capability.FrameSize} {d m ep : Bool}
    {sl : Fl4Spec.CslotPtr} {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Frame p sz rt d m ep asid va) ex args exs)
    (hn : NativeCap (.Frame p sz rt d m ep asid va)) (hRun : ZvCtRun σ ct)
    {MR : A → Fl4Spec.MachineState → Prop}
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Frame p sz rt d m ep asid va)
      blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Frame p sz rt d m ep asid va) exs buffer) s res ∨
      VDispReplyVEX (L := L) arI (AR := AR) on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Frame p sz rt d m ep asid va) exs buffer) ct s res ⦄ := by
  by_cases hE : lbl = fl4_abi.label.X86PageMapEPT
  · subst hE
    exact WP.spec_mono (J.selectedFrameMapEpt hni hRef hVA q buffer on rc blk call don fp) fun _ h => Or.inl h
  have hlbl := frame_label lbl hE
  by_cases hmu : lbl = fl4_abi.label.X86PageMap ∨ lbl = fl4_abi.label.X86PageUnmap
  · exact WP.spec_mono (J.selectedNativeFrameS3 hni hRef hmu q hn (MR := MR) buffer on rc blk call don fp)
      fun _ h => Or.inl h
  have hm : lbl ≠ fl4_abi.label.X86PageMap := fun h => hmu (Or.inl h)
  have hu : lbl ≠ fl4_abi.label.X86PageUnmap := fun h => hmu (Or.inr h)
  by_cases hg : lbl = fl4_abi.label.X86PageGetAddress
  · exact WP.spec_mono (J.frameGetAddrAnyDispX arI q.current hRun hlbl hg sz d m ep blk call don fp sl ex
      args (Fl4Spec.toBl cptr.bv) exs buffer on rc) fun _ h => Or.inr h
  by_cases ht : lbl = fl4_abi.label.X86PageTestAndClearAccessed
  · subst ht
    exact WP.spec_mono (J.frameTacNativeDispX arI q.current hRun sz d m ep blk call don fp sl q.absSlot
      (capV_of_capAt q.capAt) hn ex args (Fl4Spec.toBl cptr.bv) exs buffer on rc) fun _ h => Or.inr h
  by_cases hd : lbl = fl4_abi.label.X86PageDeriveSubframe
  · subst hd
    obtain ⟨pc, hp, hpc⟩ := q.slot
    rcases sl with ⟨sp, idx⟩
    dsimp only at hp hpc
    subst sp
    have hs := J.frameDeriveAnyDispX arI (MR := MR) hni hpc q.current q.capAt (args.map fun x => (⟨x⟩ : U64))
      q.length q.words blk call don fp ex (Fl4Spec.toBl cptr.bv) exs
      (ExtraOK.vsExtra J.1.1.xtop.rel.1 q.extra) buffer on rc
    rw [show (args.map fun x => (⟨x⟩ : U64)).map UScalar.bv = args from zv_map_mk args] at hs
    exact WP.spec_mono hs fun _ h => Or.inl h
  · exact WP.spec_mono (J.frameOtherAnyDispX arI (MR := MR) q.current hlbl hm hu hg ht hd p rt asid va len buf sz d m ep
      blk call don fp sl ex args (Fl4Spec.toBl cptr.bv) exs buffer on rc) fun _ h => Or.inl h

end
end
end Fl4Proofs.P3
