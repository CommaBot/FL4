/-
P3 (line mmuAD, Stage 3 Wave 2, Reply arm): **the selected Reply cap at `VmEptState`**.

`VmEptState.selectedReplyS3` is P3/VmEntryS3SendF's `selectedEndpointS3F` for `.Reply p g`: `decode_invocation` of a Reply cap is
`set_thread_state Restart` (`VmEptState.restartK`) then `do_reply_transfer` (`VmEptState.replyXferV`, P3/VmEntryS3ReplyTmo) and
`Ok`; the spec's decode is `specDec_reply` and its perform `mem_perform_reply`. New file; no existing statement changed.

Premises: `hAT`, `hmax`, `htu`, `hmb` [P] (as the native `replyLeafJ`); `hRT` [J] (`RunTmoPV` for a timeout handler endpoint with
receivers waiting; the native `runTmoP_recv`).
-/
import Fl4Proofs.P3.VmEntryS3ReplyTmo
import Fl4Proofs.P3.VmEntryS3Send
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3

open fl4_core Classical Fl4Proofs.P1 Vs Notif Endp Ipc Sched

noncomputable section

variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {MR : A → Fl4Spec.MachineState → Prop}
variable {Z : XSets} {H : P1.Heap} {Cs Ac D V X : Set U64} {Lst : U64 → List U64}
variable {XL : U64 → Nat} {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- A reply cap in a slot names one of the replies (`JAtZ.slotR`, at a `VmEptState`). -/
theorem VmEptState.slotR (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {sl : Fl4Spec.CslotPtr}
    (hA : AbsSlot Z.th sl) {p : U64} {g : Bool}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.Reply p g)) : p ∈ Z.R := by
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  exact J.1.1.hset.2.2 p ((hJ.typed _ hA.isSlot).2.2 p g (capV_of_capAt hc))

set_option maxHeartbeats 16000000 in
/-- Invoke the selected Reply cap (module docstring). -/
theorem VmEptState.selectedReplyS3 [VxE Z]
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hAT : P0.ArchTotal arI) (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ (a : A) v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hRT : RunTmoPV (L := L) arI V X XL AR Z (fun xe => ¬ Endp.CanBlock false xe))
    {ct cptr len buf lbl p : U64} {g : Bool} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Reply p g) ex args exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool)
    (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl)
      (.Reply p g) blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Reply p g) exs buffer) s res ⦄ := by
  rw [syscall.decode_invocation, q.current, bind_ok]
  dsimp only
  have hpR : p ∈ Z.R := J.slotR q.absSlot q.capAt
  obtain ⟨s1, σ1, Lst1, x, hcur, hk, hs1, hst, J1, eσ1, hslots, _, hni1⟩ := J.restartK hni
  have hct : ct = L.curW s := eq_of_ok_eq (q.current.symm.trans (cur_thread_eq s))
  rw [← hct] at hcur hk hs1 eσ1
  rw [hs1, bind_ok]
  have hcur1 : σ1.curThread = ct.bv := by
    rw [eσ1]; unfold Notif.stsAct; split <;> exact hcur
  have hk1 : σ1.kheap ct.bv = some (.tcb { x with tcbState := .restart }) := by
    rw [eσ1, stsAct_kheap]
    simp [Notif.updK]
  have hcs : σ1.curThread = ct.bv ∧ ∃ xc, σ1.kheap ct.bv = some (.tcb xc) ∧ xc.tcbState = .restart :=
    ⟨hcur1, { x with tcbState := .restart }, hk1, rfl⟩
  refine WP.spec_bind (J1.replyXferV hAT hmax htu hmb hpR g hcs hRT) ?_
  rintro ⟨s2, a2⟩ ⟨z, hz, J2⟩
  apply (WP.spec_ok _).2
  refine Or.inr ⟨.base (.invokeReply p.bv g), ?_, σ1, hst,
    (.ok [], z.2), ?_, Or.inl ⟨rfl, rfl, J2⟩⟩
  · exact (DecOut.of_eq
      (specDec_reply fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl p g exs buffer σ)).liftME
  · rw [← hcur1] at hz
    exact mem_perform_reply (blk := blk) (call := call) (don := don) hz

end

end Fl4Proofs.P3
