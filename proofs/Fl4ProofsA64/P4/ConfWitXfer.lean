/-
P4 (DESIGN.md §9), confidentiality **C3 witnesses: the register transfer, with the receiver observed and unobserved** (the
`write_unobs` and the `write_same` branches of the proof, both exercised), and a helper to build `ReadsEquiv` / `AffectsEquiv`
for two states that differ only in the heap, outside what the subject reads.

World (`wAag`, `gOf []`: no flow edges): object `0` is `hi`'s, every other object `lo`'s; the subject is `lo` and the sender is the
`lo` thread `1`.
* `transfer_regs_receiver_hi`: the receiver is `hi`'s thread `0`; the two states differ in it; after the transfer they still differ
  there and are `ReadsEquiv` for `lo` (the unobserved branch).
* `transfer_regs_receiver_lo`: the receiver is `lo`'s thread `2` (observed, equal); the two states differ in `hi`'s notification `0`;
  after the transfer the receivers are equal (the same TCB is written, the observed branch), the notifications still differ, and the
  states are `ReadsEquiv` for `lo`.

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfTransfer
import Fl4ProofsA64.P4.ConfWait

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

/-! ### States that differ only in the heap -/

theorem StatesEquivFor.of_kheap {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} (s : State Unit)
    (k : KHeap) (hk : ∀ x, P x → s.kheap x = k x) (ht : ∀ i, s.archState.armAsidTable i = none) :
    StatesEquivFor P Q R S s { s with kheap := k } where
  kheap := hk
  machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  cdt := fun _ _ => rfl
  cdtList := fun _ _ => rfl
  isOriginal := fun _ _ => rfl
  irqStates := fun _ _ => rfl
  irqNode := fun _ _ => rfl
  readyQueues := fun _ _ => rfl
  asids := fun a _ _ => ⟨rfl, fun p hp => by simp [ht] at hp⟩
  hyp := fun x hx => ⟨rfl, rfl, by simp only [hwVcpuOf, vcpuAt]; rw [hk x hx]⟩
  fpu := fun _ _ => rfl
  releaseQueue := rfl

theorem ReadsEquiv.of_kheap {L : Type} (aag : PASA L) (s : State Unit) (k : KHeap) (hk : ∀ x, aag.canRead x → s.kheap x = k x)
    (ht : ∀ i, s.archState.armAsidTable i = none) : ReadsEquiv aag s { s with kheap := k } := by
  refine
    { states := ?_
      curThread := rfl
      curDomain := rfl
      schedulerAction := rfl
      irqState := rfl
      curTime := rfl
      consumedTime := rfl
      domainTime := rfl
      curSc := fun _ => rfl
      workUnits := rfl
      releaseQueue := rfl }
  intro d hd
  exact StatesEquivFor.of_kheap s k (fun x hx => hk x (by
    show SubjectReads aag.policy aag.subject (aag.objAbs x)
    have e : aag.objAbs x = d := hx
    rw [e]; exact hd)) ht

theorem AffectsEquiv.of_kheap {L : Type} (aag : PASA L) (l : L) (s : State Unit) (k : KHeap)
    (hk : ∀ x, aag.canAffect l x → s.kheap x = k x) (ht : ∀ i, s.archState.armAsidTable i = none) :
    AffectsEquiv aag l s { s with kheap := k } :=
  fun hc => StatesEquivFor.of_kheap s k (fun x hx => hk x ⟨hc, hx⟩) ht

/-! ### The world -/

open ExL in
/-- Object `0` is `hi`'s; the sender `1` and the receiver `2` are `lo`'s. -/
def xAag : PASA ExL := wAag (gOf []) ExL.lo

theorem xAag_canRead {x : ObjRef} (h : x ≠ 0) : xAag.canRead x := by
  show SubjectReads (gOf []) ExL.lo (if x = 0 then ExL.hi else ExL.lo)
  rw [if_neg h]; exact SubjectReads.lrefl

theorem xAag_read_ne {x : ObjRef} (h : xAag.canRead x) : x ≠ 0 := fun e => by
  subst e
  have : (ExL.hi) = ExL.lo := exReads (by simpa [xAag, wAag, PAS.canRead] using h)
  cases this

theorem xAag_affect_ne {x : ObjRef} (h : xAag.canAffect ExL.lo x) : x ≠ 0 := xAag_read_ne (by
  obtain ⟨_, h2⟩ := h
  exact h2)

/-- The sender: a default TCB. -/
def tcbS : Tcb := defaultTcb 0
/-- A receiver, with priority `v` (not touched by a transfer: it witnesses that two states differ). -/
def tcbR (v : Priority) : Tcb := { defaultTcb 0 with tcbPriority := v }

/-- `hi`'s thread `0` with priority `v` (the receiver), and the sender `1`. -/
def xH (v : Priority) : State Unit :=
  { exS with kheap := fun x => if x = 1 then some (.tcb tcbS) else if x = 0 then some (.tcb (tcbR v)) else none }

/-- `hi`'s notification `0` in state `o`, the sender `1`, `lo`'s receiver `2`. -/
def xL (o : Notification) : State Unit :=
  { exS with kheap := fun x =>
      if x = 0 then some (.notification o) else if x = 1 then some (.tcb tcbS) else if x = 2 then some (.tcb (tcbR 7)) else none }

theorem xH_kheap_ne (v : Priority) {x : ObjRef} (h : x ≠ 0) :
    (xH v).kheap x = (if x = 1 then some (.tcb tcbS) else none) := by
  unfold xH; dsimp only; split_ifs <;> simp_all

theorem xL_kheap_ne (o : Notification) {x : ObjRef} (h : x ≠ 0) :
    (xL o).kheap x = (if x = 1 then some (.tcb tcbS) else if x = 2 then some (.tcb (tcbR 7)) else none) := by
  unfold xL; dsimp only; rw [if_neg h]

theorem xferTcb_priority (xs xr : Tcb) (b : Badge) : (xferTcb xs xr b).tcbPriority = xr.tcbPriority := by
  unfold xferTcb
  show (copyRegsTcbA xr _ _).tcbPriority = _
  rw [copyRegsTcbA_other]

theorem xH_pre (v : Priority) : TransferRegsPre 1 0 false (xH v) := by
  refine ⟨by decide, tcbS, tcbR v, ?_, ?_, rfl, ?_, Or.inl rfl⟩
  · simp [xH]
  · simp [xH]
  · simp [ipcBufOfA, tcbR, defaultTcb]

theorem xL_pre (o : Notification) : TransferRegsPre 1 2 false (xL o) := by
  refine ⟨by decide, tcbS, tcbR 7, ?_, ?_, rfl, ?_, Or.inl rfl⟩
  · simp [xL]
  · simp [xL]
  · simp [ipcBufOfA, tcbR, defaultTcb]

theorem xAag_hsnd : xAag.canRead 1 := xAag_canRead (by decide)

theorem xAag_affects : xAag.canAffectLabel ExL.lo := ⟨ExL.lo, SubjectAffects.lrefl, SubjectReads.lrefl⟩

/-- **Receiver unobserved** (`hi`'s thread `0`): two states that differ in it; the transfer leaves them differing and `ReadsEquiv`. -/
theorem transfer_regs_receiver_hi :
    ∃ s t s' t' : State Unit, ReadsEquiv xAag s t ∧
      (doIpcTransfer (Z := Unit) 1 none 5 false 0 s).1 = {((), s')} ∧ (doIpcTransfer (Z := Unit) 1 none 5 false 0 t).1 = {((), t')} ∧
      s' ≠ t' ∧ ReadsEquiv xAag s' t' := by
  have hI : ReadsEquiv xAag (xH 7) (xH 9) :=
    ReadsEquiv.of_kheap xAag (xH 7) (xH 9).kheap (fun x hx => by
      have := xAag_read_ne hx
      rw [xH_kheap_ne _ this, xH_kheap_ne _ this]) (fun _ => rfl)
  have hA : AffectsEquiv xAag ExL.lo (xH 7) (xH 9) :=
    AffectsEquiv.of_kheap xAag ExL.lo (xH 7) (xH 9).kheap (fun x hx => by
      have := xAag_affect_ne hx
      rw [xH_kheap_ne _ this, xH_kheap_ne _ this]) (fun _ => rfl)
  obtain ⟨xs7, xr7, hks7, hkr7, he7⟩ := doIpcTransfer_regs_eq none 5 false (xH_pre 7)
  obtain ⟨xs9, xr9, hks9, hkr9, he9⟩ := doIpcTransfer_regs_eq none 5 false (xH_pre 9)
  have hp7 : xr7.tcbPriority = 7 := by simp [xH, tcbR] at hkr7; subst hkr7; rfl
  have hp9 : xr9.tcbPriority = 9 := by simp [xH, tcbR] at hkr9; subst hkr9; rfl
  have R := doIpcTransfer_regs_reads_respects xAag ExL.lo 1 0 none 5 false xAag_hsnd (xH 7) (xH 9) hI hA (xH_pre 7) (xH_pre 9)
    ((), updK (xH 7) 0 (.tcb (xferTcb xs7 xr7 5))) (by rw [he7]; rfl)
    ((), updK (xH 9) 0 (.tcb (xferTcb xs9 xr9 5))) (by rw [he9]; rfl)
  refine ⟨xH 7, xH 9, _, _, hI, by rw [he7], by rw [he9], ?_, R.2.1⟩
  intro h
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  simp [updK] at this
  have hp := congrArg Tcb.tcbPriority this
  rw [xferTcb_priority, xferTcb_priority, hp7, hp9] at hp
  exact absurd hp (by decide)

/-- **Receiver observed** (`lo`'s thread `2`, equal in both states): the same TCB is written, the states differ in `hi`'s notification. -/
theorem transfer_regs_receiver_lo :
    ∃ s t s' t' : State Unit, ReadsEquiv xAag s t ∧
      (doIpcTransfer (Z := Unit) 1 none 5 false 2 s).1 = {((), s')} ∧ (doIpcTransfer (Z := Unit) 1 none 5 false 2 t).1 = {((), t')} ∧
      s'.kheap 2 = t'.kheap 2 ∧ s'.kheap 0 ≠ t'.kheap 0 ∧ ReadsEquiv xAag s' t' := by
  have hI : ReadsEquiv xAag (xL ⟨.idleNtfn, none, none⟩) (xL ⟨.activeNtfn 5, none, none⟩) :=
    ReadsEquiv.of_kheap xAag _ (xL ⟨.activeNtfn 5, none, none⟩).kheap (fun x hx => by
      have := xAag_read_ne hx
      rw [xL_kheap_ne _ this, xL_kheap_ne _ this]) (fun _ => rfl)
  have hA : AffectsEquiv xAag ExL.lo (xL ⟨.idleNtfn, none, none⟩) (xL ⟨.activeNtfn 5, none, none⟩) :=
    AffectsEquiv.of_kheap xAag ExL.lo _ (xL ⟨.activeNtfn 5, none, none⟩).kheap (fun x hx => by
      have := xAag_affect_ne hx
      rw [xL_kheap_ne _ this, xL_kheap_ne _ this]) (fun _ => rfl)
  obtain ⟨xs, xr, hks, hkr, he⟩ := doIpcTransfer_regs_eq none 5 false (xL_pre ⟨.idleNtfn, none, none⟩)
  obtain ⟨xs', xr', hks', hkr', he'⟩ := doIpcTransfer_regs_eq none 5 false (xL_pre ⟨.activeNtfn 5, none, none⟩)
  have hxr : xr = tcbR 7 := by simp [xL] at hkr; exact hkr.symm
  have hxs : xs = tcbS := by simp [xL] at hks; exact hks.symm
  have hxr' : xr' = tcbR 7 := by simp [xL] at hkr'; exact hkr'.symm
  have hxs' : xs' = tcbS := by simp [xL] at hks'; exact hks'.symm
  subst hxr hxs hxr' hxs'
  have R := doIpcTransfer_regs_reads_respects xAag ExL.lo 1 2 none 5 false xAag_hsnd _ _ hI hA (xL_pre _) (xL_pre _)
    _ (by rw [he]; rfl) _ (by rw [he']; rfl)
  refine ⟨_, _, _, _, hI, by rw [he], by rw [he'], ?_, ?_, R.2.1⟩
  · simp [updK]
  · simp [updK, xL]

end

end Fl4ProofsA64.P4
