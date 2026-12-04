/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **the nested timeout send of a Reply, either endpoint case**, shared by the live
and the faulted Reply arm.

* `validTimeoutHandler_relA`: `valid_timeout_handler` reads `isEpCap` of the related spec cap.
* `JStage3A.replyTmoRtA`: the reply objects' thread words are kept but the caller's (from the Reply's
  narrow write set, live / faulted).
* **`JStage3A.replyTmoA`**: the caller's timeout handler cap is read at the mid state and the endpoint case picked
  (`replyTmoRecvA`: a waiting receiver; `replyTmoBlkA`: idle or waiting senders).

Named premises: [J] `hte` (the caller's timeout handler, if an endpoint cap, names an endpoint of `E`: the scope fact
kernel entry 2 takes in `hsel`; it would come from a record clause scoping the objects named by TCB slot caps);
[P] `hmax`, `htu`, `hconv`, `hCs`, `one`. New module.
-/
import Fl4ProofsA64.P3.Stage3ReplyTmoBlkA
import Fl4ProofsA64.P3.Stage3ReplyLiveKeepFA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `valid_timeout_handler` reads whether the related spec cap is an endpoint cap. -/
theorem validTimeoutHandler_relA {s : S} {t : U64} {h : Fl4SpecA64.Cap}
    (rel : CapRelA (capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER)) h) :
    faults.valid_timeout_handler st s t = ok (isEpCap h) := by
  unfold faults.valid_timeout_handler
  rw [tcb_slot_val, bind_ok, capA_eq, bind_ok]
  have e := rel.2
  generalize capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) = c at e ⊢
  cases c with
  | Endpoint => simp only [CapEqA, absCapA] at e; subst e; rfl
  | PageTable q mm asid va => cases h <;> first | rfl | (cases mm <;> simp [CapEqA, absCapA] at e)
  | _ => cases h <;> first | rfl | (simp [CapEqA, absCapA] at e)

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {J5 : JSlotA S} {R : Set U64 → JSlotA S} {s1 s' : S} {a : A} {σ1 : State Unit} {m : McState}

/-- **The other reply objects' thread words across the live Reply** (module docstring). -/
theorem JStage3A.replyTmoRtA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s1 a σ1 m)
    {r t : U64} (hr : r ∈ Rp) (ht : t ∈ Z.T) (hrw : L.mem s1 (Endp.rTcbA r) = t)
    (w : WritesIn st s1 s' (ReplyNwFA st Z m σ1 s1 Rp r t Bf)) :
    ∀ q ∈ Rp, L.mem s' (Endp.rTcbA q) ≠ L.mem s1 (Endp.rTcbA q) → L.mem s1 (Endp.rTcbA q) = t := by
  intro q hq hne
  by_cases eq : q = r
  · rw [eq]; exact hrw
  refine absurd ?_ hne
  have hP := J.iplaced
  have hrH : ∀ q ∈ Rp, H q = some .reply := fun q hq => J.utIpc.reply q hq
  obtain ⟨q32, -, qfit⟩ := hP.e.rep q hq
  have hv : (Endp.rTcbA q).val = q.val := Endp.rTcbA_val q
  have other : ∀ q' ∈ Rp, q' ≠ q → q'.val + 32 ≤ q.val ∨ q.val + 32 ≤ q'.val := fun q' hq' ne => by
    have := J.sys.ent.heap.disj q' _ q _ (hrH q' hq') (hrH q hq) ne
    simp only [HKind.bits] at this
    omega
  refine w.mem_eq (by unfold Aligned; rw [hv]; omega) ?_
  have hw : IpcObjWA N E Rp (Endp.rTcbA q) := Or.inr (Or.inr ⟨q, hq, by omega, by omega⟩)
  rintro (((c | c | c | c) | c | c) | c)
  · obtain ⟨q', hq', c⟩ := c
    have h2 := replyNextPlaceA (Z := Z) hP.e hq'
    have h3 := replyPrevPlaceA (Z := Z) hP.e hq'
    by_cases e : q' = q
    · subst e
      rcases c with c | c <;> rw [c] at hv <;> omega
    · have := other q' hq' e
      rcases c with c | c <;> rw [c] at hv <;> omega
  · have h2 : (Endp.rTcbA q).val = r.val := by rw [c, Endp.rTcbA_val]
    exact eq (UScalar.eq_of_val_eq (by omega))
  · have h1 := hP.e.rt q hq t ht
    have h2 : (Endp.rTcbA q).val = t.val + 3328 := by rw [c]; exact Endp.val_st (hP.e.tcb t ht)
    omega
  · exact J.ipc_offMwrA hw c
  · obtain ⟨i, c⟩ := c
    have h1 := regIdxA_lt i
    have h2 := hP.e.rt q hq t ht
    rw [c, Endp.regA_val (hP.e.tcb t ht) h1] at hv
    omega
  · exact hP.e.br _ c q hq |> fun h => by omega
  · have h1 := hP.e.rt q hq t ht
    have e : faultA t = wa t 3376#u64 := by unfold faultA; rfl
    rw [c, e, field_val (hP.e.tcb t ht) (by simp)] at hv
    have : (3376#u64 : U64).val = 3376 := by simp
    omega

set_option maxHeartbeats 1000000 in
/-- **The nested timeout send of a Reply** (module docstring). -/
theorem JStage3A.replyTmoA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s1 a σ1 m)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hsw : ∀ u, σ1.schedulerAction ≠ .switchThread u)
    (hcurR : ∀ z, σ1.kheap σ1.curThread = some (.tcb z) → runnable z.tcbState = true)
    {t : U64} (ht : t ∈ Z.T) (hcur : specPtr t ≠ σ1.curThread)
    (hidle : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c)
    {xt0 : Tcb} {rr : ObjRef} (hkt0 : σ1.kheap (specPtr t) = some (.tcb xt0))
    (hst0 : xt0.tcbState = .blockedOnReply rr)
    (hte : ∀ p b r, xt0.tcbTimeoutHandler = .endpointCap p b r → ∃ ep ∈ E, p = specPtr ep)
    {σ0 : State Unit} {Wn : U64 → Prop} {s4 : S} {σ4 : State Unit} {Q : U64 → U64 → List U64}
    {R' : U64 → List U64} {stack' : U64 → List U64} {x : Tcb}
    (MD : ReplyTmoMidA st Z m κ E Rp Bf s1 σ1 σ0 t Wn s4 σ4 Q R' stack' x)
    (wk : NtfnWaitKeepMA (· = specPtr t) Z.T N (L.mem s1) (L.mem s4))
    (hrt : ∀ q ∈ Rp, L.mem s4 (Endp.rTcbA q) ≠ L.mem s1 (Endp.rTcbA q) → L.mem s1 (Endp.rTcbA q) = t)
    {sc : U64} {y : SchedContext} {k : Nat} (badge : U64) (hsc : L.mem s4 (scA t) = sc) (h0 : sc ≠ 0#u64)
    (hy : σ4.kheap (scNameA m sc) = some (.schedContext y k))
    (hep : isEpCap x.tcbTimeoutHandler = true) :
    faults.handle_timeout st ar s4 a t (.Timeout badge) ⦃ o => ∃ σ',
      ((), σ') ∈ (fl4HandleTimeout (Z := Unit) (specPtr t) (.timeout badge.bv) σ4).1 ∧
      ReplyTmoOutA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ n nA m a o.1 o.2 σ' ∧
      Sched.RepEndA σ1 σ' ⦄ := by
  have K04 : SIKXA σ1.idleThread (· = specPtr t) (· = specPtr t) true σ1 σ4 := SIKXA.ofClr MD.keep MD.clr
  have one4 : ∀ z : Tcb, tcbCnodeMap z (tcbCnodeIndex 4) = some z.tcbTimeoutHandler := fun z => by
    simp [tcbCnodeMap, tcbIdx_eq, tcbStage2Slot, tcbHighVSpaceSlot]
  have eto : x.tcbTimeoutHandler = xt0.tcbTimeoutHandler := by
    obtain ⟨z, hz, g⟩ := K04.tcbF hkt0
    rw [MD.kx] at hz
    cases hz
    exact Option.some.inj ((one4 x).symm.trans ((congrFun g.caps (tcbCnodeIndex 4)).trans (one4 xt0)))
  -- the handler cap's slot, kept by the Reply
  have hdth : Z.th t = some .tcb := (J.sr.thT t).2 ht
  have es : slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER = slotAddrA (specPtr t) (BitVec.ofNat 64 4) := by
    rw [slotIdx_addrA]
    unfold layout.tcb.SLOT_TIMEOUT_HANDLER
    rfl
  have hsl : IsSlotA Z.th (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) :=
    ⟨t, Or.inr ⟨hdth, 4, by unfold tcbSlotsA; omega, es⟩⟩
  have keep := slotWordsKeepA J.sr.toSchedSRN J.iplaced.e J.ipcPlace J.slotOffEwA MD.w
    (Fl4ProofsA64.P3.Sched.IrqSlotsKeepA.of_replyFoot J.sr.toSchedSRN J.iplaced.e J.ipcPlace MD.w) _ hsl
  have ecap : capA st s4 (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) =
      capAtA (L.mem s1) (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) := by
    show capAtA (L.mem s4) _ = _
    unfold capAtA
    rw [keep.1, keep.2]
  have rel : CapRelA (capAtA (L.mem s1) (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER)) xt0.tcbTimeoutHandler := by
    obtain ⟨z, hz, h⟩ := J.j.1.st.tcb t hdth
    rw [hkt0] at hz
    cases hz
    obtain ⟨ac, hac, h⟩ := h 4 (by unfold tcbSlotsA; omega)
    rw [one4] at hac
    cases hac
    rw [es]
    exact h
  obtain ⟨p, b, rights, hh⟩ : ∃ p b rights, xt0.tcbTimeoutHandler = .endpointCap p b rights := by
    rw [eto] at hep
    cases h : xt0.tcbTimeoutHandler <;> rw [h] at hep <;> simp [isEpCap] at hep
    exact ⟨_, _, _, rfl⟩
  obtain ⟨ep, he, hpe⟩ := hte _ _ _ hh
  obtain ⟨ep', hbg, sd, rv, g, gr, hc, ha⟩ : ∃ ep' hbg sd rv g gr,
      capAtA (L.mem s1) (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) = .Endpoint ep' hbg sd rv g gr ∧
      xt0.tcbTimeoutHandler = .endpointCap (specPtr ep') hbg.bv (rightsOfA sd rv g gr) := by
    have e := rel.2
    rw [hh] at e ⊢
    generalize capAtA (L.mem s1) (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) = c at e ⊢
    cases c with
    | Endpoint ep' hbg sd rv g gr =>
      refine ⟨ep', hbg, sd, rv, g, gr, rfl, ?_⟩
      simp only [CapEqA, absCapA] at e
      exact e.symm
    | PageTable q mm asid va => cases mm <;> simp [CapEqA, absCapA] at e
    | _ => simp [CapEqA, absCapA] at e
  have eep : ep' = ep := by
    rw [hh] at ha
    injection ha with h1 _ _
    exact specPtr_inj (h1.symm.trans hpe)
  subst ep'
  have hslot : obj.Tcb.slot t layout.tcb.SLOT_TIMEOUT_HANDLER = ok (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) :=
    tcb_slot_val _ _
  have hcap : obj.Slot.cap st (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) s4 = ok (.Endpoint ep hbg sd rv g gr) := by
    rw [capA_eq, ecap, hc]
  have hgc : tcbCnodeMap x (tcbCnodeIndex 4) = some (.endpointCap (specPtr ep) hbg.bv (rightsOfA sd rv g gr)) := by
    rw [one4, eto, ha]
  obtain ⟨xe, hk, rel_e⟩ := MD.ep.ep ep he
  cases xe with
  | idleEP =>
    exact J.replyTmoBlkA hmax hconv hsw ht hcur hidle hkt0 hst0 MD wk badge hslot hcap hgc he hk trivial
  | sendEP q =>
    exact J.replyTmoBlkA hmax hconv hsw ht hcur hidle hkt0 hst0 MD wk badge hslot hcap hgc he hk rfl
  | recvEP q =>
    obtain ⟨-, xs, hne, rfl, -, -⟩ := rel_e
    cases xs with
    | nil => exact absurd rfl hne
    | cons d ds =>
      exact J.replyTmoRecvA hmax htu hconv hCs one hsw hcurR ht hcur hidle hkt0 hst0 MD wk hrt badge hsc h0 hy
        hslot hcap hgc he hk

end

end

end Fl4ProofsA64.P3
