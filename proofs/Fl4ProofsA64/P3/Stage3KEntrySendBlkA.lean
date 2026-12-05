/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 2): **the budget charge's timeout send with no receiver
waiting** (`hSendO` of `kentryChargeIrqSendA` / `kentryChargeRestartSendA`): the timeout handler endpoint is idle or
holds waiting senders, and the current thread blocks on it (Lift 2b's `handle_timeout_blockBA`).

* `JStage3A.ntfnWait_blkFA`, `JStage3A.blkQ_blkXA`: `ntfnWait_blkA` / `blkQ_sendA` with the sender's fault words and
  on `SIKXA`.
* **`JStage3A.chargeSendBlkA`**: `charge_budget_sendFrA` at the record, `end_timeslice` by `end_timeslice_timeoutA` and
  `handle_timeout_blockBA`; `PrioSortedA` of the endpoint queue is read from the record's `ipcSorted`.
* `TimeoutBlkA`, **`JStage3A.checkBudgetSendBlkA`**, **`checkBudgetRestartSendBlkA`**.
* **`kentryChargeIrqSendAllA`**, **`kentryChargeRestartSendAllA`**: `kentryChargeIrqSendA` /
  `kentryChargeRestartSendA` with `hSendO` discharged.

Named premises: `kentryChargeIrqA`'s [J] `T`, `hni`; [P] `hA`, `hCs`, `one`, `hag`, `hmb`, `hLimit`, `hmax`, `htu`,
`hconv`; [J] `hX` (`BufOffXA`). The send condition's handler scope (the current thread's timeout handler is an
endpoint cap on an endpoint of `E`, with a waiting receiver (`TimeoutRecvA`) or not (`TimeoutBlkA`)) is derived from
the record (`JStage3A.tmoSlotA`, `JStage3A.timeoutSelA`; `JStage3A.tmoHandlerEpA` gives Lift 2b's `hte`). New module.
-/
import Fl4ProofsA64.P3.Stage3KEntrySendWireA
import Fl4ProofsA64.P3.Stage3TimeoutSendBlkA
import Fl4ProofsA64.P3.Stage3SendBlkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- **The no-receiver case of the timeout send** at a state: as `TimeoutRecvA`, the endpoint idle or holding waiting
senders. -/
def TimeoutBlkA (Z : XSetsA) (E : Set U64) (s : S) (σ : State Unit) : Prop :=
  ∃ (xt : Tcb) (slot ep hbg : U64) (sd rv g gr : Bool) (xe : Endpoint),
    σ.kheap σ.curThread = some (.tcb xt) ∧ obj.Tcb.slot (L.curW s) layout.tcb.SLOT_TIMEOUT_HANDLER = ok slot ∧
    IsSlotA Z.th slot ∧ capA st s slot = .Endpoint ep hbg sd rv g gr ∧
    tcbCnodeMap xt (tcbCnodeIndex 4) = some (.endpointCap (specPtr ep) hbg.bv (rightsOfA sd rv g gr)) ∧
    ep ∈ E ∧ σ.kheap (specPtr ep) = some (.endpoint xe) ∧ CanBlockA false xe

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {J5 : JSlotA S} {R : Set U64 → JSlotA S} {s s' : S} {a : A} {σ σ' : State Unit}
  {m : McState}

/-- **A TCB's timeout-handler slot from the record** (module docstring): the slot is a typed slot (`thT`), hence in
`OS` (J5); an endpoint handler cap there is the related FL4 `Endpoint` cap (J's `StateRelA`), naming a heap endpoint
(`capTy`), an endpoint of `E` (`ipcHeapCov`). -/
theorem JStage3A.tmoSlotA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st R) s a σ m)
    {t : U64} (ht : t ∈ Z.T) {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y))
    {p : ObjRef} {b : Badge} {r : CapRights} (hh : y.tcbTimeoutHandler = .endpointCap p b r) :
    IsSlotA Z.th (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) ∧ ∃ (ep hbg : U64) (sd rv g gr : Bool),
      capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) = .Endpoint ep hbg sd rv g gr ∧
      y.tcbTimeoutHandler = .endpointCap (specPtr ep) hbg.bv (rightsOfA sd rv g gr) ∧ ep ∈ E := by
  have one4 : tcbCnodeMap y (tcbCnodeIndex 4) = some y.tcbTimeoutHandler := by
    simp [tcbCnodeMap, tcbIdx_eq, tcbStage2Slot, tcbHighVSpaceSlot]
  have hdth : Z.th t = some .tcb := (J.sr.thT t).2 ht
  have es : slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER = slotAddrA (specPtr t) (BitVec.ofNat 64 4) := by
    rw [slotIdx_addrA]
    unfold layout.tcb.SLOT_TIMEOUT_HANDLER
    rfl
  have hsl : IsSlotA Z.th (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) :=
    ⟨t, Or.inr ⟨hdth, 4, by unfold tcbSlotsA; omega, es⟩⟩
  have hOS := J.j5.2.1 _ hsl
  have rel : CapRelA (capAtA (L.mem s) (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER)) y.tcbTimeoutHandler := by
    obtain ⟨z, hz, h⟩ := J.j.1.st.tcb t hdth
    rw [hy] at hz
    cases hz
    obtain ⟨ac, hac, h⟩ := h 4 (by unfold tcbSlotsA; omega)
    rw [one4] at hac
    cases hac
    rw [es]
    exact h
  have e := rel.2
  have hcA : capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) =
      capAtA (L.mem s) (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) := rfl
  generalize hc : capAtA (L.mem s) (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) = c at e hcA
  cases c with
  | Endpoint ep hbg sd rv g gr =>
    simp only [CapEqA, absCapA] at e
    exact ⟨hsl, ep, hbg, sd, rv, g, gr, hcA, e.symm,
      J.ipcHeapCov.ep _ ((J.capTy _ hOS).1 ep hbg sd rv g gr hcA)⟩
  | PageTable q mm asid va => rw [hh] at e; cases mm <;> simp [CapEqA, absCapA] at e
  | _ => rw [hh] at e; simp [CapEqA, absCapA] at e

/-- **A TCB's timeout handler, if an endpoint cap, names an endpoint of `E`** (`tmoSlotA`): Lift 2b's `hte`. -/
theorem JStage3A.tmoHandlerEpA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st R) s a σ m)
    {t : U64} (ht : t ∈ Z.T) {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y)) :
    ∀ p b r, y.tcbTimeoutHandler = .endpointCap p b r → ∃ ep ∈ E, p = specPtr ep := by
  intro p b r hh
  obtain ⟨-, ep, hbg, sd, rv, g, gr, -, e, he⟩ := J.tmoSlotA ht hy hh
  rw [hh] at e
  exact ⟨ep, he, (Cap.endpointCap.inj e).1⟩

set_option maxHeartbeats 1000000 in
/-- **The no-receiver timeout send from the record** (kernel entry 2's `hsel`): when the charge's send condition
holds (`¬ NoTimeoutA`) the current thread's timeout handler is an endpoint cap (`isValidTimeoutHandler` after the
head charge, which keeps the TCB's slots); its slot and endpoint are the record's (`tmoSlotA`, `EpStateRel`), and with
no receiver waiting (`¬ TimeoutRecvA`) the endpoint is idle or holds senders. -/
theorem JStage3A.timeoutSelA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st R) s a σ m)
    (hns : ¬ NoTimeoutA σ.consumedTime σ) (hR : ¬ TimeoutRecvA st Z E s σ) : TimeoutBlkA st Z E s σ := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have hσct : σ.curThread = specPtr (L.curW s) := J.sr.sch.curThread
  obtain ⟨σh, hh, -, xh, yh, nh, hxh, -, hnsa⟩ : ∃ σ1, fl4ChargeHead (Z := Unit) σ.curSc σ.consumedTime σ =
      ({((), σ1)}, False) ∧ schedulable σ.curThread { σ1 with consumedTime := 0 } = true ∧
      ∃ x y n, σ1.kheap σ.curThread = some (.tcb x) ∧ σ1.kheap σ.curSc = some (.schedContext y n) ∧
        ¬ NoSendAtA { σ1 with consumedTime := 0 } σ.curThread y x := by
    unfold NoTimeoutA at hns
    push_neg at hns
    exact hns
  unfold NoSendAtA at hnsa
  push_neg at hnsa
  obtain ⟨-, -, hv⟩ := hnsa
  have F : SchedFrameA σ σh :=
    frame_of_runA (inferInstance : SPresInst (fl4ChargeHead (Z := Unit) σ.curSc σ.consumedTime)).pres hh
  obtain ⟨xt, hkt⟩ := J.sinv.curTcb
  have hmap : tcbCnodeMap xh = tcbCnodeMap xt := by
    rcases F.1.kh σ.curThread with e | ⟨x, x', h1, h2, k⟩ | ⟨o, o', h1, h2, f⟩
    · rw [e, hkt] at hxh
      cases hxh
      rfl
    · rw [hkt] at h1
      cases h1
      rw [hxh] at h2
      cases h2
      exact k.1
    · rw [hkt] at h1
      cases h1
      rcases f with ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
  have one4 : ∀ z : Tcb, tcbCnodeMap z (tcbCnodeIndex 4) = some z.tcbTimeoutHandler := fun z => by
    simp [tcbCnodeMap, tcbIdx_eq, tcbStage2Slot, tcbHighVSpaceSlot]
  have eh : xh.tcbTimeoutHandler = xt.tcbTimeoutHandler :=
    Option.some.inj ((one4 xh).symm.trans ((congrFun hmap _).trans (one4 xt)))
  have hep : isEpCap xt.tcbTimeoutHandler = true := by
    by_contra hc
    apply hv
    have hk' : ({ σh with consumedTime := 0 } : State Unit).kheap σ.curThread = some (.tcb xh) := hxh
    have hval : isValidTimeoutHandler (Z := Unit) σ.curThread { σh with consumedTime := 0 } =
        ({(isEpCap xh.tcbTimeoutHandler, { σh with consumedTime := 0 })}, False) := by
      have hgc0 : getCap (Z := Unit) (getTcbTimeoutHandlerPtr σ.curThread) { σh with consumedTime := 0 } =
          ({(xh.tcbTimeoutHandler, { σh with consumedTime := 0 })}, False) := getCap_tcb_eqA hk' (one4 xh)
      unfold isValidTimeoutHandler
      rw [nd_pure_bindSc, nd_bind_oneSc hgc0]
      rfl
    rw [hval, eh, Bool.eq_false_iff.mpr hc]
  obtain ⟨p, b, rs, hh'⟩ : ∃ p b rs, xt.tcbTimeoutHandler = .endpointCap p b rs := by
    cases h : xt.tcbTimeoutHandler <;> rw [h] at hep <;> simp [isEpCap] at hep
    exact ⟨_, _, _, rfl⟩
  have hkt0 : σ.kheap (specPtr (L.curW s)) = some (.tcb xt) := by rw [← hσct]; exact hkt
  obtain ⟨hsl, ep, hbg, sd, rv, g, gr, hcap, ha, he⟩ := J.tmoSlotA htZ hkt0 hh'
  have hslot : obj.Tcb.slot (L.curW s) layout.tcb.SLOT_TIMEOUT_HANDLER =
      ok (slotIdx (L.curW s) layout.tcb.SLOT_TIMEOUT_HANDLER) := tcb_slot_val _ _
  have hgc : tcbCnodeMap xt (tcbCnodeIndex 4) = some (.endpointCap (specPtr ep) hbg.bv (rightsOfA sd rv g gr)) := by
    rw [one4, ha]
  obtain ⟨xe, hk, rel_e⟩ := J.ep.ep ep he
  cases xe with
  | idleEP => exact ⟨xt, _, ep, hbg, sd, rv, g, gr, .idleEP, hkt, hslot, hsl, hcap, hgc, he, hk, trivial⟩
  | sendEP q => exact ⟨xt, _, ep, hbg, sd, rv, g, gr, .sendEP q, hkt, hslot, hsl, hcap, hgc, he, hk, rfl⟩
  | recvEP q =>
    obtain ⟨-, xs, hne, rfl, -, -⟩ := rel_e
    cases xs with
    | nil => exact absurd rfl hne
    | cons d ds => exact absurd ⟨xt, _, ep, hbg, sd, rv, g, gr, d, _, hkt, hslot, hsl, hcap, hgc, he, hk⟩ hR

/-- **`NtfnWaitKeepMA`** for a blocking send from another state (`s0`), its scheduler words mapped to the record's
(`hmw`), from its write set and the sender's fault words: the threads waiting on a notification are not queued on
the endpoint, so no `Ep` link or block word of theirs is written. -/
theorem JStage3A.ntfnWait_blkGA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
    {Z0 : XSetsA} {s0 : S} {σ0 : State Unit} {t e : U64} (ht : t ∈ Z.T) (he : e ∈ E)
    (hmw : ∀ b, MWrA (st := st) Z0 m σ0 s0 b → MWrA (st := st) Z m σ s b)
    (w : WritesIn st s0 s' (fun b => BlkSendFpA st Z.T (fun σ s => MWrA (st := st) Z0 m σ s) σ0 s0 t e b ∨
      FaultWA t b)) :
    NtfnWaitKeepMA (fun o => o = specPtr t) Z.T N (L.mem s0) (L.mem s') := by
  intro y hy hM hN
  have hP := J.iplaced
  have hya := hP.e.tcb y hy
  have hyt : y ≠ t := fun c => hM (by rw [c])
  have apart : ∀ u ∈ Z.T, u ≠ y → u.val + 4096 ≤ y.val ∨ y.val + 4096 ≤ u.val := fun u hu ne => by
    have := J.sr.place.apart u y .tcb .tcb ((J.sr.thT u).2 hu) ((J.sr.thT y).2 hy) ne
    have hsz : ObjKindA.size .tcb = 4096 := rfl
    omega
  have key : ∀ (K : U64) (b : U64), (K.val = 3336 ∨ K.val = 3496 ∨ K.val = 3504) → b = wa y K → Aligned b →
      L.mem s' b = L.mem s0 b := by
    intro K b hK hb hal
    have hfy := hya.fits
    have hbv : b.val = y.val + K.val := by rw [hb, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have sw : ∀ (k : U64), b.val = t.val + k.val → k.val < 4096 → False := fun k h hk => by
      have := apart t ht hyt.symm
      omega
    refine w.mem_eq hal ?_
    rintro ((c | c | c | c | c | ⟨v, hv, c⟩ | c) | c)
    · exact sw 3328#u64 (by rw [c]; exact Endp.val_st (hP.e.tcb t ht)) (by simp)
    · exact sw 3336#u64 (by rw [c]; exact Endp.val_blk (hP.e.tcb t ht)) (by simp)
    · exact sw 3344#u64 (by rw [c]; exact Endp.val_badge (hP.e.tcb t ht)) (by simp)
    · exact sw 3352#u64 (by rw [c]; exact Endp.val_flags (hP.e.tcb t ht)) (by simp)
    · have := hP.e.et e he y hy; unfold Endp.EW at c; omega
    · have hvT : v ∈ Z.T := by
        rcases hv with rfl | hv
        · exact ht
        · exact hv.1
      have hvy : v ≠ y := by
        rcases hv with rfl | hv
        · exact hyt.symm
        · intro h
          subst h
          rw [hv.2] at hN
          have := hP.ne e hN e he
          omega
      have := apart v hvT hvy
      have := (hP.e.tcb v hvT).fits
      unfold TL at c
      omega
    · rw [hb] at c
      exact J.tcbWord_offMwrA hy (by omega) (by omega) (hmw _ c)
    · obtain ⟨K', hK', e'⟩ := faultWA_eq c
      have hKv : K'.val < 4096 := by rcases hK' with rfl | rfl | rfl | rfl <;> simp
      exact sw K' (by rw [e']; exact field_val (hP.e.tcb t ht) hKv) hKv
  refine ⟨?_, ?_, ?_⟩
  · exact key 3336#u64 _ (by simp) (by unfold Notif.tBlockA; rfl) (Endp.a_blk hya).1
  · exact key 3504#u64 _ (by simp) (by rw [prevEp_eq]) (Endp.a_prev hya).1
  · exact key 3496#u64 _ (by simp) (by rw [nextEp_eq]) (Endp.a_next hya).1

/-- **`NtfnWaitKeepMA`** from the blocking send's write set and the sender's fault words: the threads waiting on a notification are not queued on
the endpoint, so no `Ep` link or block word of theirs is written. -/
theorem JStage3A.ntfnWait_blkFA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
    {t e : U64} (ht : t ∈ Z.T) (he : e ∈ E)
    (w : WritesIn st s s' (fun b => BlkSendFpA st Z.T (fun σ s => MWrA (st := st) Z m σ s) σ s t e b ∨
      FaultWA t b)) :
    NtfnWaitKeepMA (fun o => o = specPtr t) Z.T N (L.mem s) (L.mem s') :=
  J.ntfnWait_blkGA ht he (fun _ h => h) w

/-- **`blkQ_sendA` across an `SIKXA` step** ending with the sender queued on the endpoint it blocks on. -/
theorem JStage3A.blkQ_blkXA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
    {t e : U64} (ht : t ∈ Z.T) (he : e ∈ E)
    {i : ObjRef} {Nq : ObjRef → Prop} {don : Bool} (K : SIKXA i (fun o => o = specPtr t) Nq don σ σ')
    (atT : ∃ (xt : Tcb) (pl : SenderPayload), σ'.kheap (specPtr t) = some (.tcb (blkTcbA xt (specPtr e) pl)))
    (atE : ∃ q, σ'.kheap (specPtr e) = some (.endpoint (.sendEP q)) ∧ specPtr t ∈ q)
    (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (wk : NtfnWaitKeepMA (fun o => o = specPtr t) Z.T N (L.mem s) (L.mem s')) :
    BlkQueuedA Z.T E N (L.mem s') σ' := by
  have kept : ∀ u ∈ Z.T, ∀ y, σ'.kheap (specPtr u) = some (.tcb y) → specPtr u ≠ specPtr t →
      ∃ z, σ.kheap (specPtr u) = some (.tcb z) ∧ z.tcbState = y.tcbState := fun u _ y hy hM => by
    obtain ⟨z, hz, g⟩ := K.tcbB hy
    exact ⟨z, hz, (g.st.resolve_right fun c => hM c.1).symm⟩
  refine ⟨fun u hu y hy p hb => ?_, fun u hu y hy p hp => ?_⟩
  · by_cases hM : specPtr u = specPtr t
    · have eu : u = t := specPtr_inj hM
      subst eu
      obtain ⟨y1, hy1, r'⟩ := E'.tcb u hu
      rw [hy] at hy1; cases hy1
      have hb' := r'.blk p hb
      obtain ⟨xt, pl, atT'⟩ := atT
      rw [atT'] at hy; cases hy
      simp only [blkTcbA, epBlocked, Option.some.injEq] at hb
      subst hb
      have eq : L.mem s' (Notif.tBlockA u) = e := specPtr_inj hb'
      obtain ⟨q, hq, hm⟩ := atE
      exact ⟨by rw [eq]; exact he, _, hq, hm⟩
    · obtain ⟨z, hz, es⟩ := kept u hu y hy hM
      obtain ⟨hE, q, hq, hm⟩ := J.blkQ.ep u hu z hz p (es ▸ hb)
      obtain ⟨q', hq', hmem⟩ := K.epF hq
      obtain ⟨x1, hx1, r⟩ := J.ep.tcb u hu
      obtain ⟨y1, hy1, r'⟩ := E'.tcb u hu
      rw [hz] at hx1; cases hx1
      rw [hy] at hy1; cases hy1
      have eq : L.mem s' (Notif.tBlockA u) = L.mem s (Notif.tBlockA u) :=
        specPtr_inj ((r'.blk p hb).trans (r.blk p (es ▸ hb)).symm)
      exact ⟨by rw [eq]; exact hE, q', hq', hmem _ hm hM⟩
  · have hM : specPtr u ≠ specPtr t := fun c => by
      obtain ⟨xt, pl, atT'⟩ := atT
      rw [c, atT'] at hy
      cases hy
      cases hp
    obtain ⟨z, hz, es⟩ := kept u hu y hy hM
    obtain ⟨hN, z', q, hq, ho, hm⟩ := J.blkQ.ntfn u hu z hz p (es.trans hp)
    exact ⟨by rw [(wk u hu hM hN).1]; exact hN, z', q, K.ntfnF hq, ho, hm⟩

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- **The record across `charge_budget … true` taking the timeout send with no receiver waiting** (module docstring). -/
theorem JStage3A.chargeSendBlkA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (I : CurInvA σ) (Idle : ActIdleA σ)
    (hcore : L.mem s (scCoreA (L.cscW s)) = L.cpu s) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hA : P0.ArchTotal ar) (En : ChargeEntryA st Ac s)
    (hXv7 : ∀ Pt Ub, FrUb st Ub OS s → VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      ∀ b, VsR (L.ksb s) Pt b → ¬ BufW Bf b)
    (used : U64) (hns : ¬ NoTimeoutA used.bv σ)
    {xt : Tcb} (hkt : σ.kheap σ.curThread = some (.tcb xt))
    {slot ep hbg : U64} {sd rv g gr : Bool}
    (hslot : obj.Tcb.slot (L.curW s) layout.tcb.SLOT_TIMEOUT_HANDLER = ok slot) (hsl : IsSlotA Z.th slot)
    (hcap : capA st s slot = .Endpoint ep hbg sd rv g gr)
    (hgc : tcbCnodeMap xt (tcbCnodeIndex 4) = some (.endpointCap (specPtr ep) hbg.bv (rightsOfA sd rv g gr)))
    (he : ep ∈ E) {xe : Endpoint} (hk : σ.kheap (specPtr ep) = some (.endpoint xe)) (hc : CanBlockA false xe) :
    sched.charge_budget st ar s a used true ⦃ r => ∃ τ,
      fl4ChargeBudget (Z := Unit) used.bv true σ = ({((), τ)}, False) ∧ r.2 = a ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m r.1 r.2 τ ∧
      τ.curThread = σ.curThread ∧ ∀ x, τ.kheap τ.curThread = some (.tcb x) → runnable x.tcbState = false ⦄ := by
  have E0 := J.yieldQueueA
  have P := J.budgetPlaceA hcore hni En.act
  set t := L.curW s with ht_def
  have htZ : t ∈ Z.T := J.sr.curT
  have hσct : σ.curThread = specPtr t := J.sr.sch.curThread
  have hkt0 : σ.kheap (specPtr t) = some (.tcb xt) := hσct ▸ hkt
  -- the send condition after the head
  obtain ⟨σh, hh, hsh, xh, yh', nh', hxh, hyh, hnsa⟩ : ∃ σ1, fl4ChargeHead (Z := Unit) σ.curSc used.bv σ =
      ({((), σ1)}, False) ∧ schedulable σ.curThread { σ1 with consumedTime := 0 } = true ∧
      ∃ x y n, σ1.kheap σ.curThread = some (.tcb x) ∧ σ1.kheap σ.curSc = some (.schedContext y n) ∧
        ¬ NoSendAtA { σ1 with consumedTime := 0 } σ.curThread y x := by
    unfold NoTimeoutA at hns
    push_neg at hns
    exact hns
  unfold NoSendAtA at hnsa
  push_neg at hnsa
  obtain ⟨hper, hvm, -⟩ := hnsa
  have hsch : ∀ σ1, fl4ChargeHead (Z := Unit) σ.curSc used.bv σ = ({((), σ1)}, False) →
      schedulable σ.curThread { σ1 with consumedTime := 0 } = true := fun σ1 h1 => by
    have e : σ1 = σh :=
      (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (h1.symm.trans hh)))).2
    rw [e]; exact hsh
  -- the endpoint
  obtain ⟨xt', hkt', -, -⟩ := I.tcb
  have ext : xt' = xt := KernelObject.tcb.inj (Option.some.inj (hkt'.symm.trans hkt))
  subst xt'
  obtain ⟨x0, n0, hx0⟩ := I.sc
  have hctcs : specPtr t ≠ σ.curSc := fun e => by rw [e, hx0] at hkt0; cases hkt0
  have hepcs : specPtr ep ≠ σ.curSc := fun e => by rw [e, hx0] at hk; cases hk
  have hept : specPtr ep ≠ specPtr t := fun e => by rw [e, hkt0] at hk; cases hk
  have hqT : ∀ a ∈ xe.epQueue, ∃ y, σ.kheap a = some (.tcb y) := by
    intro a ha
    obtain ⟨xs, hQ, hxs, -⟩ := (J.ep.at_ep he hk).queue
    rw [hxs] at ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, hy, -⟩ := J.ep.tcb u (hQ.mem u hu)
    exact ⟨y, hy⟩
  have hsortσ : PrioSortedA σ xe.epQueue := J.ipcSorted.1 (specPtr ep) ⟨ep, he, rfl⟩ xe hk
  let M : ObjRef → Prop := fun o => o = specPtr t
  let Nq : ObjRef → Prop := fun _ => False
  let Post : S → State Unit → Prop := fun s3 τ3 =>
    SIKXA σ.idleThread M Nq false σ τ3 ∧
    (SpecSchedA σ τ3 ∧ SSzA σ τ3 ∧ τ3.machineState = σ.machineState) ∧ SchedValidA τ3 ∧
    (∃ (x1 : Tcb) (pl : SenderPayload), τ3.kheap (specPtr t) = some (.tcb (blkTcbA x1 (specPtr ep) pl))) ∧
    (∃ q, τ3.kheap (specPtr ep) = some (.endpoint (.sendEP q)) ∧ specPtr t ∈ q) ∧
    (∀ p, p ≠ specPtr t → ∀ x, σ.kheap p = some (.tcb x) → ∃ y, τ3.kheap p = some (.tcb y) ∧
      y.tcbFault = x.tcbFault) ∧
    EpStateRel Z.T E Rp Bf (L.mem s3) τ3 ∧
    WritesIn st s s3 (fun b => BlkSendFpA st Z.T (fun σ s => MWrA (st := st) Z m σ s) σ s t ep b ∨ FaultWA t b) ∧
    runnable xt.tcbState = true ∧ QBlkA (specPtr '' E) (specPtr '' N) σ τ3 ∧ τ3.consumedTime = 0
  have SEND : ∀ s2 τ (sc : U64) (x : Tcb) (y : SchedContext) (n : Nat), ChargeHeadA st Z m κ used.bv s σ s2 τ →
      sc ∈ Z.C → L.cscW s2 = sc → σ.curSc = scNameA m sc → sc ≠ 0#u64 → L.mem s2 (scA (L.curW s2)) = sc →
      τ.kheap (specPtr (L.curW s2)) = some (.tcb x) → x.tcbSchedContext = some (scNameA m sc) →
      τ.kheap (scNameA m sc) = some (.schedContext y n) →
      sched.end_timeslice st ar s2 a true ⦃ r => r.2 = a ∧ ∃ τ3,
        fl4EndTimeslice (Z := Unit) true τ = ({((), τ3)}, False) ∧
        (∃ Q' R', YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ3) ∧ Post r.1 τ3 ⦄ := by
    intro s2 τ sc x y n CH hsc hcs hσsc sc0 hWordS hkx hBack h2
    obtain ⟨yh, nh, hHead, hτ⟩ := CH.head
    have hct2 : L.curW s2 = t := specPtr_inj (CH.sr.sch.curThread.symm.trans (CH.cur.trans hσct))
    rw [hct2] at hkx hWordS
    have τkh : τ.kheap = Function.update σ.kheap σ.curSc (some (.schedContext yh nh)) := by rw [hτ]; rfl
    have τfar : ∀ p, p ≠ σ.curSc → τ.kheap p = σ.kheap p := fun p hp => by
      rw [τkh, Function.update_of_ne hp]
    have τcsc : τ.kheap σ.curSc = some (.schedContext yh nh) := by rw [τkh, Function.update_self]
    have hkτ : τ.kheap (specPtr t) = some (.tcb xt) := by rw [τfar _ hctcs]; exact hkt0
    have ex : x = xt := KernelObject.tcb.inj (Option.some.inj (hkx.symm.trans hkτ))
    subst x
    rw [← hσsc] at h2
    obtain ⟨ey, en⟩ := KernelObject.schedContext.inj (Option.some.inj (h2.symm.trans τcsc))
    subst y n
    -- the head's state is `σh`
    have eσh : σh = updKSc σ σ.curSc (.schedContext yh nh) :=
      (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hh.symm.trans hHead)))).2
    have exh : xh = xt := by
      rw [eσh, updKSc_kheap, Function.update_of_ne (hσct ▸ hctcs), hkt] at hxh
      exact (KernelObject.tcb.inj (Option.some.inj hxh)).symm
    have eyh : yh' = yh := by
      rw [eσh, updKSc_kheap, Function.update_self] at hyh
      exact (KernelObject.schedContext.inj (Option.some.inj hyh)).1.symm
    subst xh yh'
    -- the SC keep at the head
    obtain ⟨z', hz', hrep', hyf', htcb', hrm', hne'⟩ := CH.keep.1 _ x0 n0 hx0
    rw [τcsc] at hz'
    obtain ⟨e1, e2⟩ := KernelObject.schedContext.inj (Option.some.inj hz')
    subst z' n0
    have hact0 : scActive x0 = true := CH.act x0 nh hx0
    have hScIpc : ScIpcA σ.idleThread false σ.curSc x0 yh :=
      ⟨hyf', hrm', hne' hact0, fun _ => ⟨htcb', hrep'⟩, Or.inl htcb', fun _ => hrep'⟩
    -- the current thread
    have hRunS : schedulable (specPtr t) τ = true := by have := CH.run; rwa [CH.cur, hσct] at this
    obtain ⟨-, nrelτ, xr, hxr, hrunr⟩ := schedulable_actA hRunS
    have exr : xr = xt := KernelObject.tcb.inj (Option.some.inj (hxr.symm.trans hkτ))
    subst xr
    have hnI : specPtr t ≠ σ.idleThread := fun e => by
      obtain ⟨xi, hxi, hsi⟩ := J.sinv.idleTcb
      rw [← e, hkt0] at hxi; cases hxi; rw [hsi] at hrunr; cases hrunr
    have hxsc : xt.tcbSchedContext = some σ.curSc := by rw [hσsc]; exact hBack
    obtain ⟨z0, j0, hz0, ho0⟩ := J.sr.inv.back _ _ _ hkt0 hxsc
    obtain ⟨e3, e4⟩ := KernelObject.schedContext.inj (Option.some.inj (hz0.symm.trans hx0))
    subst z0 j0
    have hcsNI : σ.curSc ≠ idleScPtr := fun e => by
      obtain ⟨xi, yi, ki, -, -, hyi, hti⟩ := J.sinv.idleSc
      rw [← e, hx0] at hyi; cases hyi
      exact hnI (Option.some.inj (ho0.symm.trans hti))
    have hname : scNameA m sc = specPtr sc := by
      have h' := hσsc
      unfold scNameA at h' ⊢
      by_cases hi : specPtr sc = m.idleScOf m.curCore
      · rw [if_pos hi] at h'; exact absurd h' hcsNI
      · rw [if_neg hi]
    -- the scheduler frame and the facts at the head's state
    have FR : SchedFrameA σ τ := by
      rw [hτ]
      exact PreO.trans (SchedFrameA.upd_sc (y' := yh) hx0) (SchedFrameA.of_eq rfl rfl rfl rfl rfl rfl rfl rfl)
    have tw2 : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
        (K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) → L.mem s2 (wa u K) = L.mem s (wa u K) :=
      fun u hu K h1 h2 h3 => CH.frame.wr.mem_eq (field_aligned (J.sr.core.tcbs u hu) h1 h2)
        (tcbNotMWrA J.sr.toSchedSRN hu h1 h3)
    obtain ⟨-, HE2, -, -, -, -⟩ := mcsStepFramesA J.iplaced J.ipcPlace J.sr.toSchedSRN CH.frame FR.2.2
      (fun q' y' k' hy' => by
        obtain ⟨y'', hy'', hr, hyf, -⟩ := CH.keep.1 q' y' k' hy'
        exact ⟨y'', hy'', hr, hyf⟩)
      J.ntfn J.ep J.reply J.mcp J.yieldRel
    have slotK : ∀ y, IsSlotA Z.th y → capAtA (L.mem s2) y = capAtA (L.mem s) y := by
      intro y hy
      obtain ⟨h32, hfit⟩ := IsSlotA.al32 J.sr.place hy
      have al : Aligned y := by unfold Aligned; omega
      have v8 : (wa y 8#u64).val = y.val + 8 := by
        rw [wa_valm]
        have h8 : (8#u64 : U64).val = 8 := by simp
        omega
      have al8 : Aligned (wa y 8#u64) := by unfold Aligned; rw [v8]; omega
      unfold capAtA
      rw [CH.frame.wr.mem_eq al (fun h => J.slot_offStepA hy (le_refl _) (by omega) (Or.inl h)),
        CH.frame.wr.mem_eq al8 (fun h => J.slot_offStepA hy (by omega) (by omega) (Or.inl h))]
    have hSt2 : StateRelA Z.th (L.mem s2) τ := by
      have h := J.j.1.st.congrA (mem' := L.mem s2) fun y hy => slotK y (slotW_isSlot J.sr.place hy)
      refine ⟨fun p r hp => ?_, fun u hu => ?_⟩
      · obtain ⟨cs, h1, h2', h3⟩ := h.cnode p r hp
        have hne : specPtr p ≠ σ.curSc := fun e => by rw [e, hx0] at h1; cases h1
        exact ⟨cs, by rw [τfar _ hne]; exact h1, h2', h3⟩
      · obtain ⟨x1, h1, h2'⟩ := h.tcb u hu
        exact ⟨x1, CH.keep.2 _ _ h1, h2'⟩
    have hV2 : SlotsValidA Z.th (L.mem s2) := fun y hy => by rw [slotK y hy]; exact J.j.1.cv y hy
    have hC2 : BufCover st Z.T Bf s2 τ :=
      BufCover.frameK J.bufCover (fun u hu => by rw [ibWordA_eq]; exact tw2 u hu (3512#u64) (by decide) (by decide) (by decide))
        (fun u hu => by
          show capAtA (L.mem s2) (sbWordA u) = capAtA (L.mem s) (sbWordA u)
          unfold capAtA
          rw [sbWordA8_eq, sbWordA_eq, tw2 u hu (64#u64) (by decide) (by decide) (by decide),
            tw2 u hu (72#u64) (by decide) (by decide) (by decide)])
        (fun u hu => let ⟨x1, hx1, _⟩ := J.ep.tcb u hu; ⟨x1, hx1⟩)
        (fun p x1 hx1 => ⟨x1, CH.keep.2 p x1 hx1, rfl, rfl⟩)
    have hN2 : BufNativeA Z.T (L.mem s2) :=
      J.bufNative.writesIn J.iplaced.e.tcb CH.frame.wr fun u hu K hK =>
        tcbNotMWrA J.sr.toSchedSRN hu (by rcases hK with rfl | rfl <;> decide)
          (by rcases hK with rfl | rfl <;> decide)
    have hkτ' : τ.kheap (specPtr ep) = some (.endpoint xe) := by rw [τfar _ hepcs]; exact hk
    have hsortτ : PrioSortedA τ xe.epQueue := by
      refine hsortσ.imp_of_mem fun {a b} ha hb hab ya yb ea eb => ?_
      have back : ∀ c ∈ xe.epQueue, ∀ y, τ.kheap c = some (.tcb y) → σ.kheap c = some (.tcb y) := fun c hc y hy => by
        obtain ⟨y0, hy0⟩ := hqT c hc
        rwa [τfar c (fun e => by rw [e, hx0] at hy0; cases hy0)] at hy
      exact hab ya yb (back a ha ya ea) (back b hb yb eb)
    have hSnd : SndRunA τ (specPtr t) xt := by
      refine ⟨hrunr, ⟨fun dm pr hm => ?_, nrelτ⟩, fun u hu => ?_, ?_⟩
      · rw [hτ] at hm
        exact P.notReady dm pr (by rw [hσct]; exact hm)
      · rw [hτ] at hu; exact absurd hu (noSwitch u)
      · rw [hτ]; exact hnI
    have hD2 : DonA τ (specPtr t) xt := by
      intro c hc
      rw [hxsc] at hc
      cases hc
      refine ⟨hcsNI, fun y' k' hy' => ?_⟩
      rw [τcsc] at hy'; cases hy'
      rw [htcb', ho0]
    have H2' : SchedSRB st Z m κ s2 τ (specPtr t) := by rw [← hσct, ← CH.cur]; exact CH.sr
    have hcap2 : obj.Slot.cap st slot s2 = ok (.Endpoint ep hbg sd rv g gr) := by
      rw [capA_eq, show capA st s2 slot = capA st s slot from slotK slot hsl, hcap]
    have hgc2 : getCap (Z := Unit) (getTcbTimeoutHandlerPtr (specPtr t)) τ =
        ({(.endpointCap (specPtr ep) hbg.bv (rightsOfA sd rv g gr), τ)}, False) := getCap_tcb_eqA hkτ hgc
    have tail := fun bd : U64 => handle_timeout_blockBA (st := st) (ar := ar) (N := N) a J.ipcPlace J.iplaced.e HE2
      hmax hconv H2' CH.mcp CH.yr htZ hkτ hSnd hslot hcap2 hgc2 he hkτ' hc hsortτ bd
    have G := fun {Pst : S × A → Prop} (TMO : ∀ bd : U64, bd.bv = yh.scBadge →
        faults.handle_timeout st ar s2 a t (.Timeout bd) ⦃ r => Pst r ⦄) =>
      end_timeslice_timeoutA (st := st) (ar := ar) a H2' CH.stq htZ hsc hct2 hcs (CH.csc.trans hσsc) hkτ hvm
        (by rw [← hσsc]; exact τcsc) hper hslot hcap2 hgc2 TMO
    have spec := (G (Pst := fun _ => True) fun bd _ => WP.spec_mono (tail bd) fun _ _ => trivial).2
    refine (G fun bd hBd => WP.spec_mono (tail bd) ?_).1
    rintro ⟨s3, a3⟩ ⟨ha3, hsp, -, B, hQ3, HE3, hw, hz⟩
    let x1 : Tcb := { xt with tcbFault := some (.timeout yh.scBadge) }
    let σ1 := updK τ (specPtr t) (.tcb x1)
    let τ3 := blkSendA σ1 (specPtr t) (specPtr ep) xe x1 (sndPlA hbg.bv g gr false)
    dsimp only at ha3 hsp B hQ3 HE3 hw hz
    rw [hBd] at hsp B hQ3 HE3 hz
    change BlkStepA σ1 τ3 (specPtr t) (specPtr ep) xe x1 (sndPlA hbg.bv g gr false) at B
    change fl4HandleTimeout (Z := Unit) (specPtr t) (.timeout yh.scBadge) τ = ({((), τ3)}, False) at hsp
    change ∃ Q' R', YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ s3 τ3 at hQ3
    change EpStateRel Z.T E Rp Bf (L.mem s3) τ3 at HE3
    change SSzA τ τ3 at hz
    refine ⟨ha3, τ3, spec.trans hsp, hQ3, ?_⟩
    have far1 : ∀ p, p ≠ specPtr t → σ1.kheap p = τ.kheap p := fun p hp => by simp [σ1, updK, hp]
    have hkt1 : σ1.kheap (specPtr t) = some (.tcb x1) := by simp [σ1, updK]
    have hk1 : σ1.kheap (specPtr ep) = some (.endpoint xe) := by rw [far1 _ hept]; exact hkτ'
    have K2 : SIKA σ.idleThread M Nq false σ1 τ3 := B.sika hkt1 hk1 rfl
    have K13 : SIKXA σ.idleThread M Nq false σ τ3 := (SIKXA.headFaultA hx0 hkt0 hScIpc hcsNI hτ _).transS K2
    have mem3 : τ3.machineState = σ.machineState := by
      rw [B.machine]
      show τ.machineState = σ.machineState
      rw [hτ]; rfl
    have SSch : SpecSchedA σ τ3 :=
      (FR.1.trans (SchedFrameA.upd_tcb (x' := x1) hkτ ⟨rfl, rfl, rfl⟩).1).trans (B.specSched hkt1 hk1)
    have SSz3 : SSzA σ τ3 := SSzA.trans FR.2.1 hz
    have rdy : IdleRdyA σ → IdleRdyA τ := fun g z k h => by
      have ht : τ.curTime = σ.curTime := by rw [hτ]; rfl
      rw [ht]
      rw [τkh, Function.update_of_ne (Ne.symm hcsNI)] at h
      exact g z k h
    have SH : ChargeShapeA σ τ :=
      ⟨CH.cur, by rw [hτ]; rfl, CH.csc, by rw [hτ]; rfl, ⟨yh, nh, τkh⟩,
        Or.inl ⟨by rw [hτ]; rfl, by rw [hτ]; rfl, by rw [hτ]; rfl⟩, rdy,
        ⟨by rw [hτ]; rfl, by rw [hτ]; rfl, by rw [hτ]; rfl⟩⟩
    have SV1 : SchedValidA σ1 := Sched.SchedValidA.faultA (J.schedValid.chargeA SH CH.keep FR) hkτ _
    have actT1 : ScActiveAtA σ1 σ.curSc :=
      ⟨yh, nh, by rw [far1 _ hctcs.symm]; exact τcsc, (scActive_of_maxA hrm').trans hact0⟩
    have SV3 : SchedValidA τ3 := B.schedValid SV1 hkt1 hk1 (fun sc' hs' => by
      have e' : sc' = σ.curSc := Option.some.inj (hs'.symm.trans hxsc)
      rw [e']; exact actT1)
    have Qs : QBlkA (specPtr '' E) (specPtr '' N) σ τ3 := by
      have Qh : QKeepA σ τ :=
        (QKeepA.upd hx0 (QObjA.ofSc (y := yh) fun h =>
          ⟨by rwa [hrep'] at h, fun a => (scActive_of_maxA hrm').trans a⟩)).trans (QKeepA.of_kheap τkh ⟨by rw [hτ]; rfl, by rw [hτ]; rfl, by rw [hτ]; rfl⟩)
      have Qf : QKeepA τ σ1 := (QKeepA.upd hkτ (QObjA.ofTcb (y := x1) rfl)).trans (QKeepA.of_kheap rfl ⟨rfl, rfl, rfl⟩)
      have Q01 : QBlkA (specPtr '' E) (specPtr '' N) σ σ1 := QSendA.toBlk J.ipcSorted (Qh.trans Qf).toSend
      have hq1 : ∀ a ∈ xe.epQueue, ∃ y, σ1.kheap a = some (.tcb y) := fun a ha => by
        by_cases e : a = specPtr t
        · exact ⟨x1, by rw [e]; exact hkt1⟩
        · obtain ⟨y, hy⟩ := hqT a ha
          exact ⟨y, by rw [far1 a e, τfar a (fun c => by rw [c, hx0] at hy; cases hy)]; exact hy⟩
      have Q13 := B.qblk Q01.sorted hkt1 hk1 hq1
      exact ⟨Q13.sorted, fun h => Q13.act (Q01.act h), fun p y h => by
        obtain ⟨x, hx, f⟩ := Q13.rt p y h
        obtain ⟨x0', hx0', f0⟩ := Q01.rt p x hx
        exact ⟨x0', hx0', fun h => f (f0 h)⟩, Q01.dom.trans Q13.dom⟩
    have atE3 : ∃ q, τ3.kheap (specPtr ep) = some (.endpoint (.sendEP q)) ∧ specPtr t ∈ q :=
      ⟨_, B.atE, mem_specInsA.2 (Or.inl rfl)⟩
    have fault3 : ∀ p, p ≠ specPtr t → ∀ x', σ.kheap p = some (.tcb x') → ∃ y', τ3.kheap p = some (.tcb y') ∧
        y'.tcbFault = x'.tcbFault := fun p hp x' hx' => by
      have hpcs : p ≠ σ.curSc := fun e => by rw [e, hx0] at hx'; cases hx'
      have hpe : p ≠ specPtr ep := fun e => by rw [e, hk] at hx'; cases hx'
      exact ⟨x', by rw [B.far p hp hpe, far1 p hp, τfar p hpcs]; exact hx', rfl⟩
    -- the write set from the entry state
    have blkBack : ∀ b, BlkSendFpA st Z.T (fun σ s => MWrA (st := st) Z m σ s) τ s2 t ep b →
        BlkSendFpA st Z.T (fun σ s => MWrA (st := st) Z m σ s) σ s t ep b := by
      intro b h
      rcases h with h | h | h | h | h | ⟨v, hv, h⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, ?_, h⟩)))))
        exact hv.imp id fun hv =>
          ⟨hv.1, (tw2 v hv.1 3336#u64 (by decide) (by decide) (by decide)).symm.trans hv.2⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (mwr_back rfl rfl CH.frame.sz CH.frame.wr.1 h))))))
    have w13 : WritesIn st s s3 (fun b =>
        BlkSendFpA st Z.T (fun σ s => MWrA (st := st) Z m σ s) σ s t ep b ∨ FaultWA t b) :=
      (CH.frame.wr.trans hw).mono fun b h => h.elim
        (fun h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
        (fun h => h.elim Or.inr (fun h => Or.inl (blkBack b h)))
    exact ⟨K13, ⟨SSch, SSz3, mem3⟩, SV3, ⟨x1, _, B.atT⟩, atE3, fault3, HE3, w13, hrunr, Qs,
      by rw [K2.frame]; simp [σ1, updK, hτ]⟩
  refine WP.spec_mono (WP.spec_and (charge_budget_sendFrA (ar := ar) E0 I Idle P a hag hMin hLimit used hsch
    (Post := Post) SEND) (J.chargeP1A hA En used true)) ?_
  rintro ⟨s4, a4⟩ ⟨⟨ha4, s2, τ, s3, τ3, τ4, Q3, R3, Q4, -, -, H3, hP3, hres, hcb, H4, hk4, -, -, hm4, -, hc43, -, f4⟩,
    sysl, symL, bxi⟩
  dsimp only at ha4 H4 sysl symL bxi f4
  subst ha4
  obtain ⟨K13, ⟨SS3, SZ3, mem3⟩, SV3, atT3, atE3, fault3, HE3, w13, hrunx, Q13, hc3⟩ := hP3
  have hmem4 : ((), τ4) ∈ (reschedReprogA τ3).1 := by rw [hres]; exact Set.mem_singleton _
  have FR4 := reschedReprog_frameA hmem4
  have Q14 : QBlkA (specPtr '' E) (specPtr '' N) σ τ4 := by
    have Q34 : QBlkA (specPtr '' E) (specPtr '' N) τ3 τ4 := QSendA.toBlk Q13.sorted
      ((show PresR QKeepA reschedReprogA by unfold reschedReprogA; qpres) τ3 _ hmem4).toSend
    exact ⟨Q34.sorted, fun h => Q34.act (Q13.act h), fun p y h => by
      obtain ⟨x, hx, f⟩ := Q34.rt p y h
      obtain ⟨x0', hx0', f0⟩ := Q13.rt p x hx
      exact ⟨x0', hx0', fun h => f (f0 h)⟩, Q13.dom.trans Q34.dom⟩
  have K14 : SIKXA σ.idleThread M Nq false σ τ4 := K13.transS (reschedReprog_sikA hmem4)
  have SS4 : SpecSchedA σ τ4 := SS3.trans FR4.1
  have SZ4 : SSzA σ τ4 := SSzA.trans SZ3 FR4.2.1
  have mem4 : τ4.machineState = σ.machineState := hm4.trans mem3
  have SV4 := reschedReprog_svA SV3 hmem4
  have kb3 : L.ksb s3 = L.ksb s := w13.1
  have w14 : WritesIn st s s4 (fun b =>
      BlkSendFpA st Z.T (fun σ s => MWrA (st := st) Z m σ s) σ s t ep b ∨ FaultWA t b) :=
    (w13.trans f4.wr).mono fun b h => h.elim id fun h =>
      Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl SZ3 kb3 h)))))))
  have w14I : WritesIn st s s4 (fun b => IpcFpA st Z E Rp Bf m σ s b ∨ FaultWA t b) :=
    w14.mono fun b h => h.imp (fun h => by
      have hta := J.iplaced.e.tcb t htZ
      have tw : ∀ (k : Nat), b.val = t.val + k → TWOffN k → IpcFpA st Z E Rp Bf m σ s b := fun k hv hk =>
        Or.inl (Or.inr (Or.inr (Or.inl ⟨t, htZ, Or.inl (twf_ofA k hv hk)⟩)))
      rcases h with c | c | c | c | c | ⟨v, hv, c⟩ | c
      · exact tw 3328 (by rw [c]; exact Endp.val_st hta) (by unfold TWOffN; omega)
      · exact tw 3336 (by rw [c]; exact Endp.val_blk hta) (by unfold TWOffN; omega)
      · exact tw 3344 (by rw [c]; exact Endp.val_badge hta) (by unfold TWOffN; omega)
      · exact tw 3352 (by rw [c]; exact Endp.val_flags hta) (by unfold TWOffN; omega)
      · exact Or.inl (Or.inl ⟨ep, he, c⟩)
      · have hvT : v ∈ Z.T := by
          rcases hv with rfl | hv
          · exact htZ
          · exact hv.1
        exact Or.inl (Or.inr (Or.inr (Or.inl ⟨v, hvT, Or.inr c⟩)))
      · exact Or.inr c) id
  have w14N : WritesIn st s s4 (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b) :=
    w14I.mono fun b h => Or.elim h
      (fun h => Or.elim h (ewrite_stepNA_buf J.sr.core.tcbs) (fun h => Or.inl (Or.inl (Or.inl h))))
      (fun h => Or.inl (Or.inl (Or.inr (faultTcbStepA J.sr.core.tcbs htZ h))))
  have HE4 : EpStateRel Z.T E Rp Bf (L.mem s4) τ4 := by
    obtain ⟨FE, VIEW⟩ := epFrameOfMcsA H3.sched.toSchedSRN J.ipcPlace f4 (by rw [hm4])
    exact HE3.frame J.iplaced.e FE VIEW
  have wk : NtfnWaitKeepMA M Z.T N (L.mem s) (L.mem s4) := J.ntfnWait_blkFA htZ he w14
  -- the mover
  have hnI : specPtr t ≠ σ.idleThread := fun e => by
    obtain ⟨xi, hxi, hsi'⟩ := J.sinv.idleTcb
    rw [← e, hkt0] at hxi; cases hxi; rw [hsi'] at hrunx; cases hrunx
  have notM : ∀ c < fl4A64Platform.numNodes, ¬ M (m.idleThreadOf c) := by
    intro c hc h
    obtain ⟨y1, hy1, hs1⟩ := J.sidle.f3 c hc
    rw [show m.idleThreadOf c = specPtr t from h, hkt0] at hy1; cases hy1; rw [hs1] at hrunx; cases hrunx
  have atT4 : ∃ (x1 : Tcb) (pl : SenderPayload), τ4.kheap (specPtr t) =
      some (.tcb (blkTcbA x1 (specPtr ep) pl)) := by rw [hk4]; exact atT3
  have atE4 : ∃ q, τ4.kheap (specPtr ep) = some (.endpoint (.sendEP q)) ∧ specPtr t ∈ q := by
    rw [hk4]; exact atE3
  have hMs : ∀ u ∈ Z.T, M (specPtr u) → ∀ x, σ.kheap (specPtr u) = some (.tcb x) →
      ∀ p, x.tcbState ≠ .blockedOnNotification p := by
    intro u _ hu x hx p hp
    rw [show specPtr u = specPtr t from hu, hkt0] at hx; cases hx; rw [hp] at hrunx; cases hrunx
  have hMs' : ∀ u ∈ Z.T, M (specPtr u) → ∀ x, τ4.kheap (specPtr u) = some (.tcb x) →
      ∀ p, x.tcbState ≠ .blockedOnNotification p := by
    intro u _ hu x hx p hp
    obtain ⟨x1, pl, h1⟩ := atT4
    rw [show specPtr u = specPtr t from hu, h1] at hx
    cases hx
    cases hp
  have hMq : ∀ y, M y → ∀ dm pr, y ∉ σ.readyQueues dm pr := by
    intro y hy dm pr hm
    rw [show y = specPtr t from hy] at hm
    exact P.notReady dm pr (by rw [hσct]; exact hm)
  have hMv : ∀ u ∈ Z.T, M (specPtr u) → L.mem s (Fl4ProofsA64.P1.stA u) ≠ sched.TS_RUNNING_VM := by
    intro u _ hu h'
    rw [specPtr_inj (show specPtr u = specPtr t from hu)] at h'
    exact En.nvm h'
  have sinv : SInvXA τ4 m fl4A64Platform.numNodes :=
    K14.sinv J.sinv notM (fun h => hnI h.symm) hMq (fun _ h => h.elim) (fun _ h => h.elim) noSwitch
      (fun y hy hr => by rw [show y = specPtr t from hy] at hr; exact I.notRel (by rw [hσct]; exact hr))
      (Or.inr (hc43.trans hc3)) (J.sidle.rdyA J.sinv)
      (by
        have F3 := K13.faultStA J.sinv.faultSt
          (fun p hp x y hx hy => by
            obtain ⟨y', hy', e⟩ := fault3 p hp x hx
            rw [hy] at hy'; cases hy'; exact e)
          (fun p hp y hy hf => by
            obtain ⟨x1, pl, h1⟩ := atT3
            rw [show p = specPtr t from hp, h1] at hy; cases hy
            exact Or.inl ⟨_, _, rfl⟩)
        unfold FaultStOkA at F3 ⊢; rw [hk4]; exact F3)
  have idle : IdleNoFaultA m τ4 := fun c hc => by
    obtain ⟨x, hx, hf⟩ := J.idleNoFault c hc
    obtain ⟨y, hy, e⟩ := fault3 _ (fun e => notM c hc e) x hx
    exact ⟨y, by rw [hk4]; exact hy, e.trans hf⟩
  have cur4 : τ4.curThread = σ.curThread := by rw [K14.frame]
  have nr4 : ∀ x, τ4.kheap τ4.curThread = some (.tcb x) → runnable x.tcbState = false := by
    intro x hx
    obtain ⟨x1, pl, h1⟩ := atT4
    rw [cur4, hσct, h1] at hx
    cases hx
    rfl
  refine ⟨τ4, hcb, rfl, ⟨Q4, R3, Z.curOf, Z.curScOf, ?_⟩, cur4, nr4⟩
  exact J.of_ipcStepUXSA (Q := Q4) (Rl := R3) (curOf := Z.curOf) (curScOf := Z.curScOf) w14N SS4 SZ4 Q14
    (fun x _ => by rw [mem4]) (fun _ _ => rfl) bxi sysl symL
    (J.sys.ent.user.ksb w14.1) (J.j7_stepNUA w14N hXv7 τ4) H4.sched HE4
    (J.ntfn_ipcXMA (w14I.mono fun _ h => h.imp id Or.inl) htZ K14 HE4 wk hMs hMs')
    (J.reply_ipcXA w14I htZ K14) J.deadExt.reply (SIKXA.ipcKeepN K14) idle (J.tw_ipcXA (w14I.mono fun _ h => h.imp id Or.inl) htZ) sinv
    (K14.sidle J.sidle notM (J.sidle.rdyA J.sinv)) (J.runVcpu_ipcXA (w14I.mono fun _ h => h.imp id Or.inl) htZ K14 HE4 hMv) (J.blkQ_blkXA htZ he K14 atT4 atE4 HE4 wk) SV4

end

section rec
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 2000000 in
/-- **`check_budget` at the record on an exhausted head refill taking the timeout send with no receiver
waiting.** -/
theorem JStage3A.checkBudgetSendBlkA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (I : CurInvA σ) (Idle : ActIdleA σ)
    (hcore : L.mem s (scCoreA (L.cscW s)) = L.cpu s) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hA : P0.ArchTotal ar) (En : ChargeEntryA st Ac s) (hX : BufOffXA st Z H OS Pp Tb Lv Bf s)
    (hex : fl4GetScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = ({(false, σ)}, False))
    (hns : ¬ NoTimeoutA σ.consumedTime σ) (hR : TimeoutBlkA st Z E s σ) :
    sched.check_budget st ar s a ⦃ r => ∃ τ, fl4CheckBudget (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ∧ r.1 = false ∧ τ.curThread = σ.curThread ∧
      ∀ x, τ.kheap τ.curThread = some (.tcb x) → runnable x.tcbState = false ⦄ := by
  obtain ⟨xt, slot, ep, hbg, sd, rv, g, gr, xe, hkt, hslot, hsl, hcap, hgc, he, hk, hc⟩ := hR
  exact J.checkBudgetOfChargeA I hMin hex hns fun used hu =>
    J.chargeSendBlkA noSwitch I Idle hcore hni hCs one hag hMin hLimit hmax htu hconv hA En hX used hu hkt hslot
      hsl hcap hgc he hk hc

set_option maxHeartbeats 2000000 in
/-- **`check_budget_restart` at the record taking the timeout send with no receiver waiting.** -/
theorem JStage3A.checkBudgetRestartSendBlkA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (I : CurInvA σ) (Idle : ActIdleA σ)
    (hcore : L.mem s (scCoreA (L.cscW s)) = L.cpu s) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hA : P0.ArchTotal ar) (En : ChargeEntryA st Ac s) (hX : BufOffXA st Z H OS Pp Tb Lv Bf s)
    (hex : fl4GetScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = ({(false, σ)}, False))
    (hns : ¬ NoTimeoutA σ.consumedTime σ) (hR : TimeoutBlkA st Z E s σ) :
    sched.check_budget_restart st ar s a ⦃ r => ∃ τ, fl4CheckBudgetRestart (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ⦄ :=
  J.checkBudgetRestartOfCheckA
    (J.checkBudgetSendBlkA noSwitch I Idle hcore hni hCs one hag hMin hLimit hmax htu hconv hA En hX hex hns hR)

set_option maxHeartbeats 1000000 in
/-- **The interrupt entry's exhausted-budget branch with both timeout send cases** (module docstring). -/
theorem kentryChargeIrqSendAllA {AR' : A → HwRootA → Prop} {Clock : A → MachineState → Prop}
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (T : ∀ s1 a1 σ1, JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s1 a1 σ1 m → EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s1 σ1)
    (hA : P0.ArchTotal ar) (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hX : ∀ s1 a1 σ1, JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
      (J5A st) (J7A st (J7R2A st ar nA)) s1 a1 σ1 m → BufOffXA st Z H OS Pp Tb Lv Bf s1)
     :
    KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ
      (sched.check_budget st ar) fl4CheckBudget := by
  refine kentryChargeIrqSendA noSwitch hni hCs one hag hmb hLimit T hA hmax htu hconv hX
    fun s1 a1 σ1 e1 J1 En1 CI1 Act1 Cl1 hex hns hR => ?_
  have eσ1 : σ1 = fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst ((fl4UpdateTimestamp_eqA σ).symm.trans
      e1)))).2.symm
  have sw1 : ∀ u, σ1.schedulerAction ≠ .switchThread u := by rw [eσ1]; exact noSwitch
  have ni1 : σ1.curSc ≠ idleScPtr → NotIdleScA m σ1.curSc := by rw [eσ1]; exact hni
  have B := J1.timeoutSelA hns hR
  refine WP.spec_mono (J1.checkBudgetSendBlkA sw1 CI1 Act1 (J1.curScOnCoreA hCs one) ni1 hCs one hag (hmb a1)
    (hLimit a1) hmax htu hconv hA En1 (hX s1 a1 σ1 J1) hex hns B) ?_
  rintro r ⟨τ, h, Q, -⟩
  exact ⟨τ, h, Q⟩

set_option maxHeartbeats 1000000 in
/-- **The syscall and fault entries' exhausted-budget branch with both timeout send cases** (module docstring). -/
theorem kentryChargeRestartSendAllA {AR' : A → HwRootA → Prop} {Clock : A → MachineState → Prop}
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (T : ∀ s1 a1 σ1, JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s1 a1 σ1 m → EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s1 σ1)
    (hA : P0.ArchTotal ar) (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hX : ∀ s1 a1 σ1, JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
      (J5A st) (J7A st (J7R2A st ar nA)) s1 a1 σ1 m → BufOffXA st Z H OS Pp Tb Lv Bf s1)
     :
    KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ
      (sched.check_budget_restart st ar) fl4CheckBudgetRestart := by
  refine kentryChargeRestartSendA noSwitch hni hCs one hag hmb hLimit T hA hmax htu hconv hX
    fun s1 a1 σ1 e1 J1 En1 CI1 Act1 Cl1 hex hns hR => ?_
  have eσ1 : σ1 = fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst ((fl4UpdateTimestamp_eqA σ).symm.trans
      e1)))).2.symm
  have sw1 : ∀ u, σ1.schedulerAction ≠ .switchThread u := by rw [eσ1]; exact noSwitch
  have ni1 : σ1.curSc ≠ idleScPtr → NotIdleScA m σ1.curSc := by rw [eσ1]; exact hni
  have B := J1.timeoutSelA hns hR
  exact J1.checkBudgetRestartSendBlkA sw1 CI1 Act1 (J1.curScOnCoreA hCs one) ni1 hCs one hag (hmb a1)
    (hLimit a1) hmax htu hconv hA En1 (hX s1 a1 σ1 J1) hex hns B

end rec

end

end Fl4ProofsA64.P3
