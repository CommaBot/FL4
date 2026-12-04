import Fl4Proofs.P3.XTopJointTdx
import Fl4Proofs.P3.VmEntryS3Decode

/-!
Selected TDX dispatch. The shared decoder matches the status and reply at
the reached caller. [P] TDCALL preserves the native CR3 relation.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Vs Endp Ipc

noncomputable section

section

variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
  {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
  {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

private theorem TdxArchStep.keepS3 (hK : MRKeepD arI AR) {a' : A}
    (h : TdxArchStep arI a a') {c : Fl4Spec.Cr3} (ha : AR a c) : AR a' c := by
  rcases h with ⟨p, d0, d1, d2, d3, d4, d5, d6, d7, v, ht⟩ |
    ⟨i, d0, d1, d2, d3, d4, d5, v, ht⟩ | ⟨p, n, v, ht⟩
  · have hR := hK.tdx_report a p d0 d1 d2 d3 d4 d5 d6 d7 c ha
    rw [ht, WP.spec_ok] at hR
    exact hR
  · have hR := hK.tdx_extend_rtmr a i d0 d1 d2 d3 d4 d5 c ha
    rw [ht, WP.spec_ok] at hR
    exact hR
  · have hR := hK.tdx_get_quote a p n c ha
    rw [ht, WP.spec_ok] at hR
    exact hR

set_option maxHeartbeats 3000000 in
/-- The selected TDX decoder follows the shared label, frame, length, and
hardware-status proofs. [P] The TDCALL preserves the CR3 relation. -/
theorem VmEptState.selectedTdxS3 [P1.PlainStore st]
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hAT : P0.ArchTotal arI) (hK : MRKeepD arI AR)
    {ct cptr len buf lbl : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl .TdxControl ex args exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) .TdxControl blk call don fp buf ex ⦃ res =>
      VDispReplyVEX (L := L) arI (AR := AR) on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl .TdxControl exs buffer) ct s res ⦄ := by
  let words : List U64 := args.map fun w => ⟨w⟩
  have hm : words.map UScalar.bv = args := by
    simp [words, List.map_map, Function.comp_def]
  have B := J.1.1
  have hR := decodeTdxOfTail arI s a σ (VEAnyX (L := L) arI AR) (J.anyX arI) B.kern.tdx hAT
    lbl len buf ct q.current words q.length q.words ex exs (ExtraOK.rel1 B.xtop.rel.1 q.extra)
    (cslotAddr sl) blk call don fp (Fl4Spec.toBl cptr.bv) sl buffer
  have hBase : DecOKRMX (L := L) arI (VEAnyX (L := L) arI AR) s a σ lbl len (cslotAddr sl)
      .TdxControl blk call don fp buf ex lbl.bv (words.map UScalar.bv) (Fl4Spec.toBl cptr.bv)
      sl exs buffer ct := by
    apply hR
    intro inv v a1 ha hd
    obtain ⟨_, x, hk, hr⟩ := B.curRunnable hni q.current
    obtain ⟨hcur, _, _⟩ := B.curEq q.current
    obtain ⟨htcb, _, _⟩ := B.xtop.curTcb hcur
    have ht := B.thT ct htcb
    obtain ⟨s1, σ1, hst, eσ1, hs1, _, _, _, B1, F1⟩ := B.restartRunJ q.current hk hr
    have J1 := J.ofNat (V' := Z.vs) B1 F1
    have J1A := J1.archV (ha.keepS3 hK B1.xtop.fin.1.1.2.2.2.2.2.2)
    have hk1 : σ1.kheap ct.bv = some (.tcb { x with tcbState := .restart }) := by
      simp only [eσ1, Notif.stsAct_kheap, Notif.updK_kheap, Function.update_self]
    rw [hs1, bind_ok]
    refine WP.spec_bind (J1A.1.1.reply1JFoot ht hk1 rfl call v) ?_
    rintro s2 ⟨hne, σ2, _, hTail, B2, F2⟩
    refine (WP.spec_ok _).2 (Or.inr ⟨rfl, hne, .invokeArchObject (.tdx inv),
      DecOut.of_eq (run_liftME_ok (run_liftME_ok hd)), σ1, hst, [v.bv], σ1, ?_, ?_⟩)
    · exact mem_liftE (ε := Unit) (x := ([v.bv], σ1)) (tdx_perform_out inv σ1 v.bv)
    · exact ⟨((), σ2), by rw [hTail]; exact Set.mem_singleton _, B2.xtop.relTop,
        (J1A.ofNat (V' := Z.vs) B2 F2).anyX arI⟩
  rw [hm] at hBase
  refine WP.spec_mono hBase ?_
  intro res post
  have hDec : specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl .TdxControl exs buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (specDec fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl .TdxControl exs buffer) := by
    exact Fl4Spec.fl4DecodeInvocationV_base _ _ _ _ _ _ _ _ (by simp [absCap, Fl4Spec.VirtRoute])
  rw [hDec]
  rcases post with ⟨e, he, hs, ⟨e', hd, hE⟩, hJ⟩ |
    ⟨hres, hne, inv, hdi, σ1, hst, rr, σy, hp, z, hz, hRt, hJ⟩
  · exact Or.inl ⟨e, he, hs, ⟨e', run_liftME_err hd, hE⟩, hJ⟩
  · have hI : ∃ op, inv = .invokeArchObject op := Sched.DecOut.liftME_inv hdi
    obtain ⟨op, rfl⟩ := hI
    -- the TDX decoder yields a `tdx` arch invocation, which the VM perform does not substitute
    have hns : ¬ Fl4Spec.PerformSubst (.invokeArchObject op) := by
      obtain ⟨j, hj⟩ := DecOut.liftME2_inv (f := Fl4Spec.Fl4Invocation.invokeArchObject)
        (g := Fl4Spec.Fl4ArchInvocation.tdx) hdi
      cases hj
      exact id
    have hp' : (Except.ok rr, σy) ∈ ((Fl4Spec.fl4PerformInvocationVF (Z := Unit) on rc blk call don
        (.base (.invokeArchObject op))).run σ1).1 := by
      rw [VirtF13.fl4PerformInvocationVF_base on rc blk call don _ hns]; exact hp
    exact Or.inr ⟨hres, hne, _, hdi.liftME, σ1, hst, rr, σy, hp', z, hz, hRt, hJ⟩

end

end

end Fl4Proofs.P3
