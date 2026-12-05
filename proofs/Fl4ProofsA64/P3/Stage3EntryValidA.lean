/-
P3 (aarch64, A64-P3 Stage-3 integration, hpre): **the validity read of the timeout leaf from the record**
(`EntryValidFromA`, the `send`-free part of `EntryTimeoutFromA`).

`faults.valid_timeout_handler` reads `isEpCap` of the cap in the thread's `SLOT_TIMEOUT_HANDLER` slot, and the spec's
`isValidTimeoutHandler` reads `isEpCap` of the TCB's timeout-handler field. The record relates the two at the state
where the leaf is read (`JStage3A.tmoRelA`: `J.j.1.st.tcb`, as `tmoSlotA`); the prefix frame (`MFrA`) keeps the slot's
two words (TCB words 128 / 136, off the scheduler words) and the TCB's handler field (`SKeepA.tcb`).

* `JStage3A.entryValidA`: the premise `T` of every `can = false` / `NoTimeoutA` consumer, discharged. It is
  recomputed from the record at the state it is read, not carried across a delete/revoke.

No named premise.
-/
import Fl4ProofsA64.P3.Stage3KEntryChargeA
import Fl4ProofsA64.P3.EpBufA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4SpecA64 Fl4Spec Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {J5 : JSlotA S} {R : Set U64 → JSlotA S} {s : S} {a : A} {σ : State Unit}
  {m : McState}

/-- `valid_timeout_handler` reads whether the related spec cap is an endpoint cap (`validTimeoutHandler_relA` of
`P3/Stage3ReplyTmoDispA`, copied: that module is downstream of `Stage3KEntrySendBlkA`). -/
theorem validTimeoutHandler_relA' {s : S} {t : U64} {h : Fl4SpecA64.Cap}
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

/-- **A TCB's timeout-handler slot cap is related to its handler field** (the `rel` of `tmoSlotA`, any cap). -/
theorem JStage3A.tmoRelA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st R) s a σ m)
    {t : U64} (ht : t ∈ Z.T) {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y)) :
    CapRelA (capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER)) y.tcbTimeoutHandler := by
  have one4 : tcbCnodeMap y (tcbCnodeIndex 4) = some y.tcbTimeoutHandler := by
    simp [tcbCnodeMap, tcbIdx_eq, tcbStage2Slot, tcbHighVSpaceSlot]
  have hdth : Z.th t = some .tcb := (J.sr.thT t).2 ht
  have es : slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER = slotAddrA (specPtr t) (BitVec.ofNat 64 4) := by
    rw [slotIdx_addrA]
    unfold layout.tcb.SLOT_TIMEOUT_HANDLER
    rfl
  obtain ⟨z, hz, h⟩ := J.j.1.st.tcb t hdth
  rw [hy] at hz
  cases hz
  obtain ⟨ac, hac, h⟩ := h 4 (by unfold tcbSlotsA; omega)
  rw [one4] at hac
  cases hac
  rw [es]
  exact h

/-- **The slot's two words are kept by the prefix frame**: the timeout-handler slot lies in the TCB's CSpace words
(offsets 128 and 136), off the four scheduler words and the kernel-state / SC footprints. -/
theorem JStage3A.tmoSlotKeepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st R) s a σ m)
    {t : U64} (ht : t ∈ Z.T) {s' : S} {τ : State Unit} (F : MFrA (st := st) Z m s s' σ τ) :
    capA st s' (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) = capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) := by
  have e0 : slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER = wa t 128#u64 := by
    unfold slotIdx layout.tcb.SLOT_TIMEOUT_HANDLER
    congr 1
  have hT := J.sr.core.tcbs t ht
  have h128 : (wa t 128#u64).val = t.val + 128 := field_val hT (by decide)
  have h136 : (wa t 136#u64).val = t.val + 136 := field_val hT (by decide)
  have e8 : wa (wa t 128#u64) 8#u64 = wa t 136#u64 := by
    apply UScalar.eq_of_val_eq
    rw [wa_valm, h128, h136]
    have : t.val + 136 < 2 ^ 64 := by
      have h := (wa t 136#u64).hSize
      rw [h136] at h
      simpa [U64.size_def, U64.numBits] using h
    simp only [show (8#u64).val = 8 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have k0 : L.mem s' (wa t 128#u64) = L.mem s (wa t 128#u64) :=
    F.wr.mem_eq (field_aligned hT (by decide) (by decide))
      (tcbNotMWrA J.sr.toSchedSRN ht (by decide) (by decide))
  have k8 : L.mem s' (wa t 136#u64) = L.mem s (wa t 136#u64) :=
    F.wr.mem_eq (field_aligned hT (by decide) (by decide))
      (tcbNotMWrA J.sr.toSchedSRN ht (by decide) (by decide))
  rw [e0]
  unfold capA
  rw [e8, k0, k8]

/-- **The validity read of the timeout leaf, from the record at the state it is read** (module docstring). -/
theorem JStage3A.entryValidA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st R) s a σ m)
    {Clock : A → MachineState → Prop} : EntryValidFromA (st := st) Z m κ Clock s σ := by
  intro s' a' τ F Hs _ _ _ _ hct _
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have ct : σ.curThread = specPtr (L.curW s) := J.sr.sch.curThread
  have ct' : τ.curThread = specPtr (L.curW s') := Hs.sch.curThread
  have ec : L.curW s' = L.curW s := specPtr_inj (ct'.symm.trans (hct.trans ct))
  rw [ec]
  obtain ⟨x, hx⟩ := J.sinv.curTcb
  have hkx : σ.kheap (specPtr (L.curW s)) = some (.tcb x) := by rw [← ct]; exact hx
  obtain ⟨y, hy, o, rfl⟩ := F.keep.tcb (specPtr (L.curW s)) x hkx
  have one4 : ∀ z : Tcb, tcbCnodeMap z (tcbCnodeIndex 4) = some z.tcbTimeoutHandler := fun z => by
    simp [tcbCnodeMap, tcbIdx_eq, tcbStage2Slot, tcbHighVSpaceSlot]
  have rel := J.tmoRelA htZ hkx
  rw [← J.tmoSlotKeepA htZ F] at rel
  have hv := validTimeoutHandler_relA' (st := st) (s := s') (t := L.curW s) rel
  unfold EntryValidA
  rw [hv]
  refine (WP.spec_ok _).2 ?_
  have hk' : τ.kheap (specPtr (L.curW s)) = some (.tcb { x with tcbSchedContext := o }) := by
    exact hy
  have hgc0 : getCap (Z := Unit) (getTcbTimeoutHandlerPtr (specPtr (L.curW s))) τ =
      ({(x.tcbTimeoutHandler, τ)}, False) := getCap_tcb_eqA hk' (one4 _)
  unfold isValidTimeoutHandler
  rw [nd_pure_bindSc, nd_bind_oneSc hgc0]
  rfl

end

end

end Fl4ProofsA64.P3
