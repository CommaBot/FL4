/-
P3 (AArch64, delete hooks W3 Reply): **the Reply finaliser hook at a state, receive arm** (`finHookReplyA_recvA`),
and the weak `valid_replies` it and the null-thread arm use.

TEMPORARY [J] premises, to be discharged by the batched record edit #4:
* `hvr` (`StackBlkA`): every reply on a reply stack is blocked on reply;
* `hqd` (`EpQueuedA`): a thread blocked on an endpoint is in its spec queue.
[P] `hCs`, `hmb`, `hmax`, `htu`; [S] `h1`. New module.
-/
import Fl4ProofsA64.P3.ReplyHookRecvA
import Fl4ProofsA64.P3.ReplyHookNoopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
  {J5 J7 : JSlotA S} [J7PpA st J7] {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **Weak `valid_replies`** (TEMPORARY [J]): every reply on a reply stack is blocked on reply. -/
def StackBlkA (st : machine.Store S) [L : LawfulStore st] (C : Set U64) (stack : U64 → List U64) (s : S) : Prop :=
  ∀ sc ∈ C, ∀ r ∈ stack sc, RBlk st s r

/-- A reply that is not blocked on reply is on no spec reply stack. -/
theorem JStage3TA.reply_offStacksA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hvr : StackBlkA st Z.C stack s) {p : U64} (hnb : ¬ RBlk st s p) :
    ∀ q y k, σ.kheap q = some (.schedContext y k) → specPtr p ∉ y.scReplies := by
  intro q y k hq hm
  obtain ⟨c, hc, rfl⟩ := J.scCov q y k hq
  obtain ⟨⟨x, k', hx, hL⟩, -⟩ := J.reply.stackRel c hc
  rw [hq] at hx
  cases hx
  rw [hL, List.mem_map] at hm
  obtain ⟨r, hr, e⟩ := hm
  exact hnb (specPtr_inj e ▸ hvr c hc r hr)

/-- **The Reply finaliser hook at a state, receive arm** (module docstring). -/
theorem finHookReplyA_recvA {ipa : U64} (s0 : S)
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {G : MdbGhostA} {sl : CslotPtr} {p : U64} {g : Bool} {ac : Fl4SpecA64.Cap} {f : Bool}
    (D : DStateA st Z.th OS s σ G)
    (W : DelJWQA st s0 (DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar ipa))) s a σ G)
    (hsl : AbsSlotA Z.th sl) (hc : capA st s (cslotAddrA sl) = .Reply p g)
    (hg : getCap (Z := Unit) sl σ = ({(ac, σ)}, False)) (hac : CapEqA (.Reply p g) ac)
    (hf : f = true ↔ isFinalCap' ac σ) (hft : f = true)
    (h0 : L.mem s (Endp.rTcbA p) ≠ 0#u64)
    (hrecv : L.mem s (Fl4ProofsA64.P1.stA (L.mem s (Endp.rTcbA p))) = sched.TS_BLOCKED_ON_RECV)
    -- TEMPORARY [J] (record edit #4): weak `vr` and blocked ⇒ queued
    (htmp : ∀ (Q : U64 → U64 → List U64) (R : U64 → List U64) (hw : HwRootA) (Ac : Set U64)
      (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (m : McState),
      JStage3TA st AR { Z with G := G, Q := Q, R := R, hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7LA st (J7R2A st ar ipa)) s a σ m → StackBlkA st Z.C stack s ∧ EpQueuedA st Z.T E s σ) :
    objects.finalise_cap st ar s a (.Reply p g) f false ⦃ r =>
      r.1.1 = .Null ∧ CleanCapA r.1.2 ∧ CapWfA r.1.2 ∧
      ∃ σ' G', (∃ d : Bool, (d = true ↔ isFinalCap' ac σ) ∧
          ((absCapA r.1.1, absCapA r.1.2), σ') ∈ (fl4FinaliseCap (Z := Unit) ac d σ).1) ∧
        DStateA st Z.th OS r.2.1 σ' G' ∧ capA st r.2.1 (cslotAddrA sl) = .Reply p g ∧
        (∀ y ∈ OS, y ≠ cslotAddrA sl → capA st r.2.1 y = capA st s y ∨
          (capA st r.2.1 y = .Null ∧ ¬ IsZombieA (capA st s y))) ∧
        WFA (DelJWQA st s0 (DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar ipa))))
          (DelJWQA st s0 (DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st J7R2tA)))
          r.1.1 (cslotAddrA sl) r.2.1 r.2.2 σ' G' ∧
        (RmOKA r.1.1 (cslotAddrA sl) → DelRdXA st ar Z H OS ipa Rv r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ∧
        (∀ q zt k, r.1.1 = .Zombie q zt k → DelRzA st r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ⦄ := by
  subst hft
  have eac : ac = absCapA (.Reply p g) := hac.symm
  obtain ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, m, J⟩, hPA, hZT, hBH, hCT⟩ := W
  obtain ⟨hvr, hqd⟩ := htmp Q R hw Ac Bf stack m J
  have hOSx : cslotAddrA sl ∈ OS := D.mem_slot hsl
  have hH : H p = some .reply := (J.capTy _ hOSx).2.2.1 p g hc
  have hp : p ∈ Rp := J.ipcHeapCov.reply p hH
  have unread : ¬ S1aR2Reads (capability.Cap.Reply p g) := fun h => h
  have hnb : ¬ RBlk st s p := fun h => by
    have := h.blk
    change L.mem s (Fl4ProofsA64.P1.stA (L.mem s (Endp.rTcbA p))) = sched.TS_BLOCKED_ON_REPLY at this
    rw [hrecv] at this
    unfold sched.TS_BLOCKED_ON_RECV sched.TS_BLOCKED_ON_REPLY at this
    simp at this
  have hdet := J.reply_offStacksA hvr hnb
  have ht : L.mem s (Endp.rTcbA p) ∈ Z.T := (J.replyCallerA hH h0).1
  obtain ⟨x, hk, hx⟩ := J.ep.tcb _ ht
  obtain ⟨e', ro, d, hs⟩ := tsCode_three (ts := x.tcbState) (by
    rw [← hx.st, hrecv]; unfold sched.TS_BLOCKED_ON_RECV; rfl)
  obtain ⟨xr, hkr, hrb⟩ := J.ep.reply p hp
  have hback : xr.replyTcb = some (specPtr (L.mem s (Endp.rTcbA p))) := by rw [hrb, optRef_ne h0]
  rw [fin_cap_eq_obj (by simp)]
  have eprog : objects.finalise_cap_object st ar s a (.Reply p g) true = (do
      let (s1, a1) ← ipc.cancel_ipc st ar s a (L.mem s (Endp.rTcbA p))
      ok ((capability.Cap.Null, capability.Cap.Null), s1, a1)) := by
    have et : obj.Reply.tcb st p s = ok (L.mem s (Endp.rTcbA p)) :=
      eq_of_spec_fd (obj.Reply.tcb.spec (L := L) s p)
    have en : obj.Tcb.is_null (L.mem s (Endp.rTcbA p)) = ok false :=
      (eq_of_spec_fd (obj.Tcb.is_null.spec _)).trans (by simp [h0])
    have es : obj.Tcb.state st (L.mem s (Endp.rTcbA p)) s = ok sched.TS_BLOCKED_ON_RECV :=
      (eq_of_spec_fd (obj.Tcb.state.spec (L := L) s _)).trans (congrArg ok hrecv)
    have ne : sched.TS_BLOCKED_ON_RECV ≠ sched.TS_BLOCKED_ON_REPLY := by
      unfold sched.TS_BLOCKED_ON_RECV sched.TS_BLOCKED_ON_REPLY; decide
    simp only [objects.finalise_cap_object, ↓reduceIte, et, en, es, bind_ok, if_neg ne, Bool.false_eq_true]
  rw [eprog]
  refine WP.spec_bind (J.replyRecv_recA (ar := ar) hH h0 hrecv hCs hmb hmax htu hqd) ?_
  rintro ⟨s', a'⟩ ⟨ha, σ', Q', R', hsp, J', k, kb, cpu, F, vc, hz⟩
  dsimp only at ha J' k kb cpu vc hz ⊢
  subst ha
  refine (WP.spec_ok ((capability.Cap.Null, capability.Cap.Null), s', a')).2 ?_
  have caps : ∀ y ∈ OS, capA st s' y = capA st s y := fun y hy => k.capA hy
  have hc' : capA st s' (cslotAddrA sl) = .Reply p g := (caps _ hOSx).trans hc
  have hmem : ((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ') ∈
      (fl4FinaliseCap (Z := Unit) ac true σ).1 := by
    rw [eac]
    simp only [absCapA]
    rw [fl4FinaliseCap_plainA (by intro h; exact h)]
    refine mem_bindA.2 ⟨((), σ'), ?_, rfl⟩
    refine mem_bindA.2 ⟨(some (specPtr (L.mem s (Endp.rTcbA p))), σ), by rw [getReplyTcb_eq hkr, hback]; rfl, ?_⟩
    dsimp only
    refine mem_bindA.2 ⟨(x.tcbState, σ), by rw [getThreadState_eq hk]; rfl, ?_⟩
    dsimp only
    rw [hs]
    dsimp only
    rw [hsp]
    exact rfl
  have D' : DStateA st Z.th OS s' σ' G := DStateA.keepOSA (Z := { Z with G := G, Q := Q', R := R', hw := hw }) D J' k
  -- the reply is still on no stack
  have hdet' : ∀ q y n', σ'.kheap q = some (.schedContext y n') → specPtr p ∉ y.scReplies := by
    intro q y n' hq hm
    obtain ⟨c, hcc, rfl⟩ := J'.scCov q y n' hq
    obtain ⟨⟨x1, k1, hx1, hL⟩, -⟩ := J'.reply.stackRel c hcc
    rw [hq] at hx1
    cases hx1
    obtain ⟨⟨x2, k2, hx2, hL2⟩, -⟩ := J.reply.stackRel c hcc
    exact hdet _ x2 k2 hx2 (by rw [hL2, ← hL]; exact hm)
  have rd : (DelRdA st Rv s' a' σ' G (cslotAddrA sl) ∧ RdThA st OS s' (cslotAddrA sl)) ∧
      J7LA st (J7R2xA st ar ipa (cslotAddrA sl)) { Z with G := G, Q := Q', R := R', hw := hw } H OS s' σ' m := by
    refine ⟨⟨⟨fun r g' h _ => ?_, fun r g' h => (by rw [hc'] at h; cases h),
      fun v h => (by rw [hc'] at h; cases h)⟩, rdThA_of_ne fun t h => by rw [hc'] at h; cases h⟩,
      J'.j7.pinUnreadA (by rw [hc']; exact unread)⟩
    rw [hc'] at h
    cases h
    exact ⟨hdet', hz⟩
  have W' : DelJWQA st s0 (DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st J7R2tA)) s' a' σ' G :=
    ⟨⟨kb.trans hcore.1, cpu.trans hcore.2⟩, ⟨Q', R', hw, Ac, Bf, stack, m, J'.mapJ7A fun _ _ => trivial⟩,
      ParentAdjA.keepOS D.lk k hPA,
      ZombieTcbNoVcpuA.keepA caps J.zombieTcb (fun t ht => vc t (J.tcbs ▸ ht)) hZT,
      bufHold_sameA st hBH caps, ctOff_sameA st hCT kb caps⟩
  exact ⟨rfl, trivial, trivial, σ', G, ⟨true, hf, hmem⟩, D', hc', fun y hy _ => Or.inl (caps y hy),
    ⟨fun h => absurd (Or.inl rfl) h, fun _ => W'⟩, fun _ => ⟨rd.1, m, rd.2⟩, fun _ _ _ h => by cases h⟩

end

end

end Fl4ProofsA64.P3
