import Fl4Proofs.P3.JAtZBThrPost
import Fl4Proofs.P3.JAtZBThrPostF
import Fl4Proofs.P3.VmEntryS3Decode

/-! The adapter from a route-F Thread label's `ThrPost` (over `JAtZB` with `NatFoot`) to the VM dispatcher post.

No premise. New file; no existing statement changed. -/

open Aeneas Aeneas.Std Result
namespace Fl4Proofs.P3
open Classical fl4_core Vs Notif Endp Ipc Sched

noncomputable section

variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {MR : A → Fl4Spec.MachineState → Prop}
variable {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac D : Set U64}
variable {Lst : U64 → List U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- On the TCB invocations installing no cap the extended perform is the native one. -/
theorem invokeTcbVF_native {i : Fl4Spec.TcbInvocation} (h : NativeTcbInv i) :
    Fl4Spec.invokeTcbVF (Z := Unit) i = Fl4Spec.invokeTcb i := by
  cases i <;> try rfl
  case threadControlCaps => exact h.elim
  case threadControlSched t sl fh mcp prio sc =>
    cases h
    rfl

/-- The second-phase decoder at a Thread cap is `tcb::decode`; a `ThrPost` there is the VM dispatcher post. The
spec decoder is the native one under `.base` (`hdV`, every label but SetEPTRoot). -/
theorem VmEptState.thrPost
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct cptr len buf p : U64} {sl : Fl4Spec.CslotPtr} {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Thread p) ex args exs)
    (lbl : U64) (slbl : Fl4Spec.Data) (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool)
    (blk call don : Bool)
    (hdV : specDecV false lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (specDec false slbl args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer))
    (h : tcb.decode st arI s a lbl p ⟨len, buf, call, cslotAddr sl, ex⟩ ⦃ res =>
      ThrPost (L := L) arI AR Z H Cs s a σ (specDec false slbl args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer)
        res ⦄) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Thread p) blk call don false buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV false lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer) s res ⦄ := by
  rw [decode_invocation_thread_eq arI s a lbl len (cslotAddr sl) p blk call don buf ex ct q.current]
  refine WP.spec_mono h ?_
  rintro res (⟨e, h1, h2, h3, e', hm, hr⟩ | ⟨i, hD, hVF, h1, σ1, hst, σ', hz, V', Ac', Lst', D', B', F⟩)
  · refine Or.inl ⟨e, h1, h2, ⟨e', ?_, hr⟩, ?_⟩
    · rw [hdV]; exact run_liftME_err hm
    · rw [h2, h3]; exact J.anyX arI
  · refine Or.inr ⟨.base (.invokeTCB i), ?_, σ1, hst, (.ok [], σ'), ?_,
      Or.inl ⟨h1, rfl, (J.ofNat B' F).anyX arI⟩⟩
    · rw [hdV]; exact DecOut.liftME hD
    · show _ ∈ ((Fl4Spec.invokeTcbVF i).run σ1).1
      rw [invokeTcbVF_native hVF]; exact hz

/-- `VmEptState.thrPost` for a label replying inside the decoder: a `ThrPostR` is the VM reply post. -/
theorem VmEptState.thrPostR
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct cptr len buf p : U64} {sl : Fl4Spec.CslotPtr} {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Thread p) ex args exs)
    (lbl : U64) (slbl : Fl4Spec.Data) (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool)
    (blk call don : Bool)
    (hdV : specDecV false lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (specDec false slbl args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer))
    (h : tcb.decode st arI s a lbl p ⟨len, buf, call, cslotAddr sl, ex⟩ ⦃ res =>
      ThrPostR (L := L) arI AR Z H Cs s a σ call
        (specDec false slbl args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer) ct res ⦄) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Thread p) blk call don false buf ex ⦃ res =>
      VDispReplyVEX (L := L) arI (AR := AR) on rc σ blk call don
        (specDecV false lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer) ct s res ⦄ := by
  rw [decode_invocation_thread_eq arI s a lbl len (cslotAddr sl) p blk call don buf ex ct q.current]
  refine WP.spec_mono h ?_
  rintro res (⟨e, h1, h2, h3, e', hm, hr⟩ |
    ⟨h1, hne, i, hD, hVF, σ1, hst, rr, σy, hz, z, hzm, hR, V', Ac', Lst', D', B', F⟩)
  · refine Or.inl ⟨e, h1, h2, ⟨e', ?_, hr⟩, ?_⟩
    · rw [hdV]; exact run_liftME_err hm
    · rw [h2, h3]; exact J.anyX arI
  · refine Or.inr ⟨h1, hne, .base (.invokeTCB i), ?_, σ1, hst, rr, σy, ?_, z, hzm, hR, (J.ofNat B' F).anyX arI⟩
    · rw [hdV]; exact DecOut.liftME hD
    · show _ ∈ ((Fl4Spec.invokeTcbVF i).run σ1).1
      rw [invokeTcbVF_native hVF]; exact hz

/-- `VmEptState.thrPost` for a TCB extension label (`ThrPostF`): the extended perform of `.base (.invokeFl4TCB j)` is
the native one. -/
theorem VmEptState.thrPostF
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct cptr len buf p : U64} {sl : Fl4Spec.CslotPtr} {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Thread p) ex args exs)
    (lbl : U64) (slbl : Fl4Spec.Data) (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool)
    (blk call don : Bool)
    (hdV : specDecV false lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (specDec false slbl args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer))
    (h : tcb.decode st arI s a lbl p ⟨len, buf, call, cslotAddr sl, ex⟩ ⦃ res =>
      ThrPostF (L := L) arI AR Z H Cs s a σ (specDec false slbl args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer)
        res ⦄) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Thread p) blk call don false buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV false lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer) s res ⦄ := by
  rw [decode_invocation_thread_eq arI s a lbl len (cslotAddr sl) p blk call don buf ex ct q.current]
  refine WP.spec_mono h ?_
  rintro res (⟨e, h1, h2, h3, e', hm, hr⟩ | ⟨j, hD, h1, σ1, hst, σ', hz, V', Ac', Lst', D', B', F⟩)
  · refine Or.inl ⟨e, h1, h2, ⟨e', ?_, hr⟩, ?_⟩
    · rw [hdV]; exact run_liftME_err hm
    · rw [h2, h3]; exact J.anyX arI
  · refine Or.inr ⟨.base (.invokeFl4TCB j), ?_, σ1, hst, (.ok [], σ'), ?_,
      Or.inl ⟨h1, rfl, (J.ofNat B' F).anyX arI⟩⟩
    · rw [hdV]; exact DecOut.liftME hD
    · exact hz

/-- `VmEptState.thrPostR` for a TCB extension label (`ThrPostRF`). -/
theorem VmEptState.thrPostRF
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct cptr len buf p : U64} {sl : Fl4Spec.CslotPtr} {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Thread p) ex args exs)
    (lbl : U64) (slbl : Fl4Spec.Data) (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool)
    (blk call don : Bool)
    (hdV : specDecV false lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (specDec false slbl args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer))
    (h : tcb.decode st arI s a lbl p ⟨len, buf, call, cslotAddr sl, ex⟩ ⦃ res =>
      ThrPostRF (L := L) arI AR Z H Cs s a σ call
        (specDec false slbl args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer) ct res ⦄) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Thread p) blk call don false buf ex ⦃ res =>
      VDispReplyVEX (L := L) arI (AR := AR) on rc σ blk call don
        (specDecV false lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer) ct s res ⦄ := by
  rw [decode_invocation_thread_eq arI s a lbl len (cslotAddr sl) p blk call don buf ex ct q.current]
  refine WP.spec_mono h ?_
  rintro res (⟨e, h1, h2, h3, e', hm, hr⟩ |
    ⟨h1, hne, j, hD, σ1, hst, rr, σy, hz, z, hzm, hR, V', Ac', Lst', D', B', F⟩)
  · refine Or.inl ⟨e, h1, h2, ⟨e', ?_, hr⟩, ?_⟩
    · rw [hdV]; exact run_liftME_err hm
    · rw [h2, h3]; exact J.anyX arI
  · refine Or.inr ⟨h1, hne, .base (.invokeFl4TCB j), ?_, σ1, hst, rr, σy, hz, z, hzm, hR, (J.ofNat B' F).anyX arI⟩
    rw [hdV]; exact DecOut.liftME hD

/-- `VmEptState.thrPostF` for the FPU labels (`ThrPostFX`: `JBN` in the error arm). -/
theorem VmEptState.thrPostFX
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct cptr len buf p : U64} {sl : Fl4Spec.CslotPtr} {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Thread p) ex args exs)
    (lbl : U64) (slbl : Fl4Spec.Data) (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool)
    (blk call don : Bool)
    (hdV : specDecV false lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (specDec false slbl args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer))
    (h : tcb.decode st arI s a lbl p ⟨len, buf, call, cslotAddr sl, ex⟩ ⦃ res =>
      ThrPostFX (L := L) arI AR Z H Cs s σ (specDec false slbl args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer)
        res ⦄) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Thread p) blk call don false buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV false lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Thread p) exs buffer) s res ⦄ := by
  rw [decode_invocation_thread_eq arI s a lbl len (cslotAddr sl) p blk call don buf ex ct q.current]
  refine WP.spec_mono h ?_
  rintro res (⟨e, h1, h2, ⟨e', hm, hr⟩, V', Ac', Lst', D', B', F⟩ |
    ⟨j, hD, h1, σ1, hst, σ', hz, V', Ac', Lst', D', B', F⟩)
  · refine Or.inl ⟨e, h1, h2, ⟨e', ?_, hr⟩, ?_⟩
    · rw [hdV]; exact run_liftME_err hm
    · exact (J.ofNat B' F).anyX arI
  · refine Or.inr ⟨.base (.invokeFl4TCB j), ?_, σ1, hst, (.ok [], σ'), hz,
      Or.inl ⟨h1, rfl, (J.ofNat B' F).anyX arI⟩⟩
    rw [hdV]; exact DecOut.liftME hD

end
end Fl4Proofs.P3
