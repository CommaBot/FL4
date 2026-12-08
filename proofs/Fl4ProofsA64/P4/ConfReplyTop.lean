/-
P4 (DESIGN.md §9), confidentiality **C3d, the Reply invocation stitched** (`doReplyTransfer sender reply grant`, l4v
`do_reply_transfer_reads_respects`): the Reply object `r` is readable (the replier holds its cap), the sender `p` is readable; the branches are
* `ReplyNone`: no thread is linked to `r`: nothing happens;
* the plain Reply (`ConfReplyXfer`): the caller has no context and `r` is on no stack;
* the Reply that returns the context (`ConfReplySc`): the caller `d` and the context `sc` are readable (policy facts of the partner,
  as `EpPeer` in the IPC tops; there is no `_inv` form of the Reply top yet).
The branches are told apart by the Reply object (the caller and the context come from it), so the runs cannot be split across branches.
**Declared**: a Reply whose caller is not blocked on it is unreachable (the invariant that `reply_tcb` and `blockedOnReply` agree);
scope preconditions are those of the heads (`NoSwitch`, non-sporadic context, `RefillOk`: to be removed by `ConfRefill` / the C3f line).
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfReplySc
import Fl4ProofsA64.P4.ConfFaultReply
import Fl4ProofsA64.P4.ConfSendTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- No thread is linked to the Reply object. -/
def ReplyNone (r : ObjRef) (σ : State Unit) : Prop := ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none

theorem doReplyTransfer_none_out {p r : ObjRef} {g : Bool} {σ : State Unit} (h : ReplyNone r σ) :
    doReplyTransfer (Z := Unit) p r g σ = ({((), σ)}, False) := by
  obtain ⟨y, hy, hn⟩ := h
  unfold doReplyTransfer
  rw [nd_bind_one (getReplyTcb_eq hy), hn]
  simp only [NonDet.maybeM]
  rfl

theorem replyNone_reads_respects (aag : PASA L) (l : L) (p r : ObjRef) (g : Bool) :
    ReadsRespects aag l (ReplyNone r) (doReplyTransfer p r g : SMonad Unit Unit) :=
  ReadsRespects.of_outcome_unit aag l (fun σ => σ) (fun σ h => congrArg Prod.fst (doReplyTransfer_none_out h))
    (fun _ _ hI hA _ _ => ⟨hI, hA⟩)

/-- The covered branches of `doReplyTransfer p r g` without a fault. -/
def ReplyPreNF (aag : PASA L) (p r : ObjRef) (g : Bool) (σ : State Unit) : Prop :=
  ReplyNone r σ ∨ ((∃ d, ReplyHead p r d g σ) ∨
    ∃ i : ObjRef × ObjRef, ReplyScHead p r i.1 i.2 g σ ∧ aag.canRead i.1 ∧ aag.canRead i.2)

/-- The Reply object is the same in both runs. -/
theorem reply_eq_of_obs {aag : PASA L} {l : L} {r : ObjRef} (hr : aag.canRead r) {s t : State Unit} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) {ys yt : Reply} (hs : s.kheap r = some (.reply ys)) (ht : t.kheap r = some (.reply yt)) :
    ys = yt := by
  have c := kheap_eq_of_obs hI hA (Or.inl hr : aag.canRead r ∨ aag.canAffect l r)
  rw [hs, ht] at c
  simpa using c

theorem some_of_head {p r d : ObjRef} {g : Bool} {σ : State Unit} (h : ReplyHead p r d g σ) :
    ∃ y d', σ.kheap r = some (.reply y) ∧ y.replyTcb = some d' := by
  obtain ⟨y, hy, hb⟩ := h.reply
  exact ⟨y, d, hy, hb⟩

theorem some_of_sc {p r d sc : ObjRef} {g : Bool} {σ : State Unit} (h : ReplyScHead p r d sc g σ) :
    ∃ y d', σ.kheap r = some (.reply y) ∧ y.replyTcb = some d' := by
  obtain ⟨y, hy, hb, -⟩ := h.reply
  exact ⟨y, d, hy, hb⟩

theorem none_vs_some {aag : PASA L} {l : L} {r : ObjRef} (hr : aag.canRead r) {s t : State Unit} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (hs : ReplyNone r s) (ht : ∃ y d, t.kheap r = some (.reply y) ∧ y.replyTcb = some d) : False := by
  obtain ⟨ys, hys, hn⟩ := hs
  obtain ⟨yt, d, hyt, hb⟩ := ht
  have := reply_eq_of_obs hr hI hA hys hyt
  rw [← this, hn] at hb
  cases hb

theorem some_vs_none {aag : PASA L} {l : L} {r : ObjRef} (hr : aag.canRead r) {s t : State Unit} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (hs : ∃ y d, s.kheap r = some (.reply y) ∧ y.replyTcb = some d) (ht : ReplyNone r t) : False := by
  obtain ⟨ys, d, hys, hb⟩ := hs
  obtain ⟨yt, hyt, hn⟩ := ht
  have := reply_eq_of_obs hr hI hA hys hyt
  rw [this, hn] at hb
  cases hb

theorem excl_plain_sc {aag : PASA L} {l : L} {p r d d' sc : ObjRef} {g : Bool} (hsc : aag.canRead sc) {s t : State Unit}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : ReplyHead p r d g s) (ht : ReplyScHead p r d' sc g t) : False := by
  obtain ⟨c, n, tl, hct, hl, -⟩ := ht.ctx
  have e := kheap_eq_of_obs hI hA (Or.inl hsc : aag.canRead sc ∨ aag.canAffect l sc)
  rw [hct] at e
  exact hs.unbound sc c n e (by rw [hl]; exact List.mem_cons_self)

theorem excl_sc_plain {aag : PASA L} {l : L} {p r d d' sc : ObjRef} {g : Bool} (hsc : aag.canRead sc) {s t : State Unit}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : ReplyScHead p r d' sc g s) (ht : ReplyHead p r d g t) : False := by
  obtain ⟨c, n, tl, hcs, hl, -⟩ := hs.ctx
  have e := kheap_eq_of_obs hI hA (Or.inl hsc : aag.canRead sc ∨ aag.canAffect l sc)
  rw [hcs] at e
  exact ht.unbound sc c n e.symm (by rw [hl]; exact List.mem_cons_self)

/-- **The Reply invocation without a fault, stitched, respects reads.** -/
theorem doReplyTransfer_nf_reads_respects (aag : PASA L) (l : L) (p r : ObjRef) (g : Bool) (hp : aag.canRead p) (hr : aag.canRead r) :
    ReadsRespects aag l (ReplyPreNF aag p r g) (doReplyTransfer p r g : SMonad Unit Unit) := by
  have plain : ReadsRespects aag l (fun σ => ∃ d, ReplyHead p r d g σ) (doReplyTransfer p r g : SMonad Unit Unit) :=
    ReadsRespects.ex (P := fun d σ => ReplyHead p r d g σ) (fun d => replyPlain_reads_respects aag l p r d g hp)
      (fun s t hI hA d d' hs ht => by
        obtain ⟨ys, hys, hb⟩ := hs.reply
        obtain ⟨yt, hyt, hb'⟩ := ht.reply
        have := reply_eq_of_obs hr hI hA hys hyt
        rw [← this, hb] at hb'
        exact Option.some.inj hb')
  have scr : ReadsRespects aag l (fun σ => ∃ i : ObjRef × ObjRef, ReplyScHead p r i.1 i.2 g σ ∧ aag.canRead i.1 ∧ aag.canRead i.2)
      (doReplyTransfer p r g : SMonad Unit Unit) :=
    ReadsRespects.ex (P := fun (i : ObjRef × ObjRef) σ => ReplyScHead p r i.1 i.2 g σ ∧ aag.canRead i.1 ∧ aag.canRead i.2)
      (fun i => by
        by_cases hd : aag.canRead i.1 ∧ aag.canRead i.2
        · exact (replySc_reads_respects aag l p r i.1 i.2 g hp hd.1 hd.2).of_agree (fun _ x => x.1) (fun _ _ => rfl)
        · intro s t hI hA hs; exact (hd ⟨hs.2.1, hs.2.2⟩).elim)
      (fun s t hI hA i j hs ht => by
        obtain ⟨ys, hys, hb, hsc⟩ := hs.1.reply
        obtain ⟨yt, hyt, hb', hsc'⟩ := ht.1.reply
        have := reply_eq_of_obs hr hI hA hys hyt
        subst this
        exact Prod.ext (Option.some.inj (hb.symm.trans hb')) (Option.some.inj (hsc.symm.trans hsc')))
  have rest : ReadsRespects aag l (fun σ => (∃ d, ReplyHead p r d g σ) ∨
      ∃ i : ObjRef × ObjRef, ReplyScHead p r i.1 i.2 g σ ∧ aag.canRead i.1 ∧ aag.canRead i.2)
      (doReplyTransfer p r g : SMonad Unit Unit) :=
    plain.or scr
      (fun s t hI hA hs ht => by
        obtain ⟨d, hs⟩ := hs
        obtain ⟨i, ht, -, hsc⟩ := ht
        exact excl_plain_sc hsc hI hA hs ht)
      (fun s t hI hA hs ht => by
        obtain ⟨i, hs, -, hsc⟩ := hs
        obtain ⟨d, ht⟩ := ht
        exact excl_sc_plain hsc hI hA hs ht)
  exact (replyNone_reads_respects aag l p r g).or rest
    (fun s t hI hA hs ht => by
      rcases ht with ⟨d, h⟩ | ⟨i, h, -⟩
      · exact none_vs_some hr hI hA hs (some_of_head h)
      · exact none_vs_some hr hI hA hs (some_of_sc h))
    (fun s t hI hA hs ht => by
      rcases hs with ⟨d, h⟩ | ⟨i, h, -⟩
      · exact some_vs_none hr hI hA (some_of_head h) ht
      · exact some_vs_none hr hI hA (some_of_sc h) ht)

/-! ### The fault arm -/

theorem some_of_fault {aag : PASA L} {p r d : ObjRef} {f : Fault} {σ : State Unit} (h : FaultReplyHead aag p r d f σ) :
    ∃ y d', σ.kheap r = some (.reply y) ∧ y.replyTcb = some d' := by
  obtain ⟨y, hy, hb⟩ := h.reply
  exact ⟨y, d, hy, hb⟩

/-- A fault Reply with a readable caller excludes any other branch in the other run: the same Reply object has the same caller, whose fault
field is observed. -/
theorem excl_fault {aag : PASA L} {l : L} {p r d d' : ObjRef} {f : Fault} (hr : aag.canRead r) (hd : aag.canRead d) {s t : State Unit}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : FaultReplyHead aag p r d f s)
    (ht : (∃ y, t.kheap r = some (.reply y) ∧ y.replyTcb = some d') ∧ ∃ x, t.kheap d' = some (.tcb x) ∧ x.tcbFault = none) : False := by
  obtain ⟨ys, hys, hb⟩ := hs.reply
  obtain ⟨⟨yt, hyt, hb'⟩, xt, hxt, hft⟩ := ht
  have := reply_eq_of_obs hr hI hA hys hyt
  rw [← this, hb] at hb'
  obtain rfl := Option.some.inj hb'
  obtain ⟨xs, hxs, -, -, hfs⟩ := hs.caller
  have e := kheap_eq_of_obs hI hA (Or.inl hd : aag.canRead d ∨ aag.canAffect l d)
  rw [hxs, hxt] at e
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at e
  rw [← e, hfs] at hft
  cases hft

/-- The covered branches of `doReplyTransfer p r g`: the non-fault ones and the reply to a fault of a readable caller. **Declared [S]**: a fault Reply whose caller is *not*
readable is not covered (the mixed pair, a plain Reply in one run and a fault Reply in the other, needs only `write_unobs` on the caller's TCB, since every arm writes the
readable Reply object and the unobserved caller's TCB; not written). -/
def ReplyPre (aag : PASA L) (p r : ObjRef) (g : Bool) (σ : State Unit) : Prop :=
  ReplyPreNF aag p r g σ ∨ ∃ i : ObjRef × Fault, FaultReplyHead aag p r i.1 i.2 σ ∧ aag.canRead i.1

/-- **The Reply invocation, stitched (with the fault arm), respects reads.** -/
theorem doReplyTransfer_reads_respects (aag : PASA L) (l : L) (p r : ObjRef) (g : Bool) (hp : aag.canRead p) (hr : aag.canRead r) :
    ReadsRespects aag l (ReplyPre aag p r g) (doReplyTransfer p r g : SMonad Unit Unit) := by
  have flt : ReadsRespects aag l (fun σ => ∃ i : ObjRef × Fault, FaultReplyHead aag p r i.1 i.2 σ ∧ aag.canRead i.1)
      (doReplyTransfer p r g : SMonad Unit Unit) :=
    ReadsRespects.ex (P := fun (i : ObjRef × Fault) σ => FaultReplyHead aag p r i.1 i.2 σ ∧ aag.canRead i.1)
      (fun i => (faultReply_reads_respects aag l p r i.1 i.2 g hp).of_agree (fun _ x => x.1) (fun _ _ => rfl))
      (fun s t hI hA i j hs ht => by
        obtain ⟨ys, hys, hb⟩ := hs.1.reply
        obtain ⟨yt, hyt, hb'⟩ := ht.1.reply
        have := reply_eq_of_obs hr hI hA hys hyt
        subst this
        have e1 : i.1 = j.1 := Option.some.inj (hb.symm.trans hb')
        obtain ⟨xs, hxs, -, -, hfs⟩ := hs.1.caller
        obtain ⟨xt, hxt, -, -, hft⟩ := ht.1.caller
        rw [← e1] at hxt
        have e := kheap_eq_of_obs hI hA (Or.inl hs.2 : aag.canRead i.1 ∨ aag.canAffect l i.1)
        rw [hxs, hxt] at e
        simp only [Option.some.injEq, KernelObject.tcb.injEq] at e
        rw [← e, hfs] at hft
        exact Prod.ext e1 (Option.some.inj hft))
  refine (doReplyTransfer_nf_reads_respects aag l p r g hp hr).or flt ?_ ?_
  · intro s t hI hA hs ⟨i, ht, hd⟩
    rcases hs with hs | ⟨d, hs⟩ | ⟨j, hs, -⟩
    · exact none_vs_some hr hI hA hs (some_of_fault ht)
    · exact excl_fault hr hd hI.symm hA.symm ht ⟨hs.reply.imp fun y h => ⟨h.1, h.2⟩, hs.caller.imp fun x h => ⟨h.1, h.2.2.2⟩⟩
    · exact excl_fault hr hd hI.symm hA.symm ht ⟨hs.reply.imp fun y h => ⟨h.1, h.2.1⟩, hs.caller.imp fun x h => ⟨h.1, h.2.2.2⟩⟩
  · intro s t hI hA ⟨i, hs, hd⟩ ht
    rcases ht with ht | ⟨d, ht⟩ | ⟨j, ht, -⟩
    · exact some_vs_none hr hI hA (some_of_fault hs) ht
    · exact excl_fault hr hd hI hA hs ⟨ht.reply.imp fun y h => ⟨h.1, h.2⟩, ht.caller.imp fun x h => ⟨h.1, h.2.2.2⟩⟩
    · exact excl_fault hr hd hI hA hs ⟨ht.reply.imp fun y h => ⟨h.1, h.2.1⟩, ht.caller.imp fun x h => ⟨h.1, h.2.2.2⟩⟩

end

end Fl4ProofsA64.P4
