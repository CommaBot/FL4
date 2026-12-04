/-
The accepted in-gate ReplyRecv at the actual passing-budget dispatch state.

The shared joint relation supplies the fast-path read bundle. The only extra
entry invariant is [J] `SInvR.RV`, the refill-sum bound. [P] architecture
totality, store extensionality and the one-domain configuration are the
existing concrete fast-path and passing-budget premises.
-/
import Fl4Proofs.P3.VmDispX
import Fl4Proofs.P3.VmKEntry
import Fl4Proofs.P3.XTopJointKEntryRRG

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}

private theorem JAtZB.curW_tcb {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {t : U64} (et : sched.cur_thread st s = ok t) : Z.th t = some .tcb :=
  (J.xtop.curTcb (J.curEq et).1).1

/-- **The receive-side cap typing at a `JAtZB` state** (what P1's
`EntryHyps0.recvOK` gave): every cap the current thread looks up is in a slot
of `Z.th` (`lookup_cap_held`), typed by `JPlaced.typed`. -/
private theorem JAtZB.lkTyped {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (cptr : U64) : cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∀ c, r = .Ok c →
      P1.CapTyped H (P1.Heap.replies H) (P1.Heap.ntfns H) c ⦄ := by
  have htcb := J.curW_tcb (cur_thread_eq (L := L) s)
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  refine WP.spec_mono (lookup_cap_held Z.th s σ J.xtop.rel.2.1.1 J.xtop.rel.2.1.2.1 _ htcb cptr) ?_
  intro r hr c hc
  obtain ⟨y, hy, hcv⟩ := hr c hc
  rw [← hcv]; exact hJ.typed y hy

/-- **`RRSum` at a `JAtZB` state from `RV`** (m66's bridge): a sporadic SC of
`H` is one of `Z.C` (`hscC`), related to a spec SC with its refills
(`ScRelW.strongS`), active (`ScRelW.active_of_rmax`), so `RV`'s
`rsum < 2 ^ 64` is its ring sum. -/
private theorem JAtZB.rrSum {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (hRV : SInvR.RV σ) : P1.RRSum (L := L) (P1.Heap.scs H) s := by
  intro c ⟨z, hz⟩ hsp
  have hcC := J.hscC c z hz
  obtain ⟨Q, R, -, hs⟩ := J.xtop.fin.1.1.1.lists
  obtain ⟨y, n, hk, hW⟩ := hs.scs c hcC
  have hsp' : L.mem s (scW c 64#u64) ≠ 0#u64 := by
    have e : P1.sporA c = scW c 64#u64 := by unfold P1.sporA scW; simp [layout.sc.SPORADIC]
    rw [← e]; exact hsp
  have h1 := hW.strongS hsp'
  have ha := hW.active_of_rmax (hW.spor hsp')
  have hr := (hRV _ y n hk ha).2.2.1
  rw [h1.refills, SInvR.rsum_map] at hr
  rw [amtSum_eq_lsum]; exact hr

/-- The words of a CNode slot of `Z.th` are cap-slot words for P1
(`CapSW`): in `Ω` (an `other` object of `H`), so outside the TCBs and nodes,
and outside the frame words. -/
private theorem JAtZB.capSW {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {p : U64} {n i : Nat} (hth : Z.th p = some (.cnode n)) (hi : i < 2 ^ n) {b : U64}
    (hb : b = slotOf p i ∨ b = core.num.U64.wrapping_add (slotOf p i) 8#u64) :
    P1.CapSW (L := L) (P1.Heap.tcbs H) Cs (P1.Heap.frame H) s b := by
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  have hqi : IsSlotAt Z.th p i := Or.inl ⟨n, hth, hi⟩
  have hv := hqi.val hJ.pl
  have hal := hqi.aligned hJ.pl
  have hp := hJ.cnode p n hth
  have hpa := hJ.heap.align p _ hp
  have hpf := hJ.heap.fits p _ hp
  simp only [P1.HKind.bits] at hpa hpf
  have e32 : 2 ^ (n + 5) = 32 * 2 ^ n := by rw [pow_add]; ring
  have hi1 : 32 * (i + 1) ≤ 2 ^ (n + 5) := by rw [e32]; have : i + 1 ≤ 2 ^ n := hi; omega
  have hbv : b.val % 8 = 0 ∧ p.val ≤ b.val ∧ b.val < p.val + 2 ^ (n + 5) := by
    rcases hb with rfl | rfl
    · refine ⟨by omega, by omega, by omega⟩
    · have e : (core.num.U64.wrapping_add (slotOf p i) 8#u64).val = (slotOf p i).val + 8 := by
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
      rw [e]; refine ⟨by omega, by omega, by omega⟩
  have hΩ : b ∈ P1.Heap.omega H := ⟨hbv.1, p, _, hp, Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)), hbv.2.1, hbv.2.2⟩
  obtain ⟨⟨Q, R, h0⟩, -⟩ := J.blk
  refine ⟨h0.omega b hΩ, fun hf => ?_⟩
  obtain ⟨-, q, k, hq, hk, hin1, hin2⟩ := hf
  have hpq : q ≠ p := fun e => by
    subst e; rw [hp] at hq; cases hq
    rcases hk with h' | ⟨z', h'⟩ | ⟨h', -⟩ <;> cases h'
  obtain ⟨-, hb1, hb2⟩ := hbv
  have hd := hJ.heap.disj q k p _ hq hp hpq
  rw [show (P1.HKind.other (n + 5)).bits = n + 5 from rfl] at hd
  rcases hd with e | e
  · omega
  · omega

/-- **`CnOff` at a `JAtZB` state** (m68's [J] `CnOffAt`, derived): the CNode
caps reachable from the current thread's root are CNodes of `Z.th` with their
radix (`SlotsValid`, `StateRel.ctable`), whose indexed slots
`x &&& mask r < 2 ^ r` are slots of `Z.th` (`JAtZB.capSW`). -/
private theorem JAtZB.cnOff {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {t : U64} (et : sched.cur_thread st s = ok t) :
    P1.CnOff (L := L) (P1.Heap.tcbs H) Cs (P1.Heap.frame H) s t := by
  have htcb := J.curW_tcb et
  have hR := J.xtop.rel.2.1.1
  have hV := J.xtop.rel.2.1.2.1
  intro sl root hsl hroot
  obtain ⟨tcb, c, -, hc, -, hval⟩ := hR.ctable hV htcb
  have hsl' := tcb_slot_spec t layout.tcb.SLOT_CTABLE
  rw [hsl, WP.spec_ok] at hsl'
  rw [hsl', show (layout.tcb.SLOT_CTABLE.bv : BitVec 64) = 0#64 by simp [layout.tcb.SLOT_CTABLE],
    slot_cap_eq, hc] at hroot
  obtain rfl := P1.ok_inj_ff hroot
  refine ⟨fun p r => Z.th p = some (.cnode r.val), fun p r gs g e => ?_, fun p r m x p' r' gs' g' hC hm e => ?_,
    fun p r m x hC hm => ?_⟩
  · subst e; exact hval.1
  · rw [cnSlot_eq, slot_cap_eq] at e
    exact (hV.cnode p r.val hC _ (andMask_lt_pow hm x) _ e).1
  · have hi := andMask_lt_pow hm x
    rw [cnSlot_eq]
    exact ⟨J.capSW hC hi (Or.inl rfl), J.capSW hC hi (Or.inr rfl)⟩

/-- The native fast-path reads follow from the joint base at the dispatch state.
[J] `SInvR.RV` bounds the refill sum. [P] architecture totality supplies
the concrete switch-tail facts. -/
theorem JAtZB.replyRecvPre {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (hAT : P0.ArchTotal arI) (hRV : SInvR.RV σ) : P1.RRPre (L := L) arI s a := by
  have hB := J.blk.bxi
  have hL := J.lkTyped
  have hS := J.rrSum hRV
  have hTail : P1.RRPre5 (L := L) arI s a := P1.rrPre5_of arI hB
    (fun _ _ _ _ _ hct hcaps hchecks => P1.rrPl_lk arI (fun _ h => h) hB hL hct hcaps hchecks) hS hAT
  exact rrPre_of_lk (fun _ h => h) hB hL hS (fun _ hct => J.cnOff hct) hTail

end

section
variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}

/-- An accepted in-gate ReplyRecv has the exact dispatch and finish outcomes of
the slow ReplyRecv. The concrete lookup and acceptance checks are those of
this run. [J] The entry refill-sum invariant transfers to the matched
passing-budget state. [P] `StoreExt`, architecture totality and one domain
are the existing equality and budget premises. -/
theorem VEAnyX.replyRecvAccepted
    {s s' : S} {a a' : A} {σ σb : Fl4Spec.State Unit} {x : Fl4Spec.Tcb}
    (J : VEAnyX (L := L) arI AR s a σb)
    (hStore : P1.StoreExt st) (hAT : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    (hk : σ.kheap σ.curThread = some (.tcb x)) (hRV : SInvR.RV σ)
    (hb : BudgetAt σ σb true)
    (hAccepted : fastpath.reply_recv st arI s a = ok (true, s', a')) :
    ∃ (sd : S) (ad : A),
      syscall.dispatch_syscall st arI s a fl4_abi.syscall.SysReplyRecv = ok (sd, ad) ∧
      syscall.finish st arI sd ad = ok (s', a') := by
  obtain ⟨_, X, XL, Z, H, Cs, Ac, Lst, D, _, JV⟩ := J
  have hRVb := rv_faultIP (BudgetAt.shape27 hnd hk hb).2.1 hRV
  exact P1.rr_same arI hStore hAccepted (JV.1.1.replyRecvPre hAT hRVb)

/-- Reuse a matched slow-path postcondition on the accepted concrete result.
The postcondition can retain the spec witness and its oracle-read evidence. -/
theorem VEAnyX.replyRecvAcceptedPost
    {s s' : S} {a a' : A} {σ σb : Fl4Spec.State Unit} {x : Fl4Spec.Tcb}
    (J : VEAnyX (L := L) arI AR s a σb)
    (hStore : P1.StoreExt st) (hAT : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    (hk : σ.kheap σ.curThread = some (.tcb x)) (hRV : SInvR.RV σ)
    (hb : BudgetAt σ σb true)
    (hAccepted : fastpath.reply_recv st arI s a = ok (true, s', a'))
    {Q : S × A → Prop}
    (hSlow : (do
      let (sd, ad) ← syscall.dispatch_syscall st arI s a fl4_abi.syscall.SysReplyRecv
      syscall.finish st arI sd ad) ⦃ Q ⦄) : Q (s', a') := by
  obtain ⟨sd, ad, hDisp, hFinish⟩ := J.replyRecvAccepted hStore hAT hnd hk hRV hb hAccepted
  simpa only [hDisp, bind_ok, uncurry_apply_pair, hFinish, WP.spec_ok] using hSlow

end

end

end Fl4Proofs.P3
