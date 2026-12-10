/-
P4 (DESIGN.md §9), confidentiality **C5, `replyFromKernel`** (l4v `reply_from_kernel_reads_respects`), on `State Z` for an arbitrary message `(label, msg)`.

`replyFromKernel t (label, msg)` on a thread `t` of the subject's label: the IPC buffer is looked up (`lookupIpcBuffer_eqAD`), the badge register is cleared, `setMrs` writes the registers and, with a buffer, the words of `mrPairs msg`, and the message info is set. Each step has one outcome
(`asUser_writeAD`, `setMrs_eqD`, `zipWithMx_storeD`; the `P3` equations are `State Unit` only, these are the `State Z` forms of the two `set_mrs` ones), so the result is the explicit state `rfkS`: the same TCB rewrites of `t` and, with a buffer, the user memory after storing `mrPairs msg`.
`replyFromKernel_rr`: two related runs stay `ReadsEquiv` / `AffectsEquiv` (the TCB `t` is equal in both: it is the subject's; the buffer words are stored identically: `mrMem_agree`). Single-state premise `RfkPre`: `t` has a TCB and the buffer words are aligned and in a user frame.

No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSysFront
import Fl4ProofsA64.P4.ConfFaultTransfer

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type} {Z : Type} [StateExt Z] [ExtView Z]

theorem zipWithMx_storeD (p : ObjRef) : ∀ (xs : List Nat) (ys : List Word) (σ : State Z),
    (∀ q ∈ xs.zip ys, (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ) →
    Fl4Spec.NonDet.zipWithMx (fun x v => storeWordOffs (Z := Z) p x v) xs ys σ =
      ({((), setUmD σ (mrMem σ.machineState.underlyingMemory p (xs.zip ys)))}, False)
  | [], _, σ, _ => by
    show (pure () : Fl4Spec.NonDet (State Z) Unit) σ = _
    rw [nd_pure_apply']; rfl
  | _ :: _, [], σ, _ => by
    show (pure () : Fl4Spec.NonDet (State Z) Unit) σ = _
    rw [nd_pure_apply']; rfl
  | x :: xs, y :: ys, σ, h => by
    obtain ⟨h1, h2⟩ := h (x, y) (by simp)
    unfold Fl4Spec.NonDet.zipWithMx
    rw [nd_bind_one' (storeWordOffs_eqD σ p x y h1 h2)]
    rw [zipWithMx_storeD p xs ys _ fun q hq => by
      obtain ⟨g1, g2⟩ := h q (by simp [hq]); exact ⟨g1, g2⟩]
    rfl

def rfkLen (buf : Option ObjRef) (msg : List Word) : LengthType :=
  match buf with | none => natToLen (min msg_registers.length msg.length) | some _ => natToLen (min msg.length msgMaxLength)

/-- The state after `setMrs rcv buf ms`: the receiver's registers, and with a buffer the user memory. -/
def mrStateD (σ : State Z) (rcv : ObjRef) (x : Tcb) (buf : Option ObjRef) (ms : List Word) : State Z :=
  setUmD (updK σ rcv (.tcb (withRegs x (mrRegs x.tcbArch.tcbContext.userRegs ms))))
    (match buf with
     | none => σ.machineState.underlyingMemory
     | some p => mrMem σ.machineState.underlyingMemory p (mrPairs ms))

theorem setMrs_eqD {σ : State Z} {rcv : ObjRef} {x : Tcb} (hk : σ.kheap rcv = some (.tcb x)) (buf : Option ObjRef) (ms : List Word)
    (hal : ∀ p, buf = some p → ∀ q ∈ mrPairs ms, (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ) :
    setMrs (Z := Z) rcv buf ms σ =
      ({(rfkLen buf ms, mrStateD σ rcv x buf ms)}, False) := by
  unfold setMrs
  rw [nd_bind_one (Fl4ProofsA64.P3.Notif.getTcb_eq hk), nd_pure_bind', nd_pure_bind']
  erw [nd_bind_one (setObject_eq (o' := .tcb (withRegs x (mrRegs x.tcbArch.tcbContext.userRegs ms))) hk rfl)]
  rw [nd_pure_bind']
  cases buf with
  | none => rfl
  | some p =>
    dsimp only
    rw [nd_bind_one (zipWithMx_storeD p _ _ _ (fun q hq => by
      obtain ⟨g1, g2⟩ := hal p rfl q hq
      exact ⟨g1, inUserFrame_updKD hk (fun _ h => by cases h) _ g2⟩))]
    rfl

/-! ### `replyFromKernel` -/

/-- The thread's TCB after the badge register is cleared. -/
def rfkTcb1 (x : Tcb) : Tcb :=
  { x with tcbArch := archTcbContextSet ⟨x.tcbArch.tcbContext.userFpuState, Function.update x.tcbArch.tcbContext.userRegs badge_register 0⟩ x.tcbArch }

/-- The thread's TCB after the message info register is set (`x2` is the TCB `setMrs` leaves). -/
def rfkTcb3 (x2 : Tcb) (len : LengthType) (label : Data) : Tcb :=
  { x2 with tcbArch := archTcbContextSet ⟨x2.tcbArch.tcbContext.userFpuState,
    Function.update x2.tcbArch.tcbContext.userRegs msg_info_register (messageInfoToData ⟨len, 0, 0, label⟩)⟩ x2.tcbArch }

/-- The state after `replyFromKernel t (label, msg)`. -/
def rfkS (σ : State Z) (t : ObjRef) (x : Tcb) (label : Data) (msg : List Word) : State Z :=
  updK (mrStateD (updK σ t (.tcb (rfkTcb1 x))) t (rfkTcb1 x) (ipcBufOfA true x) msg) t
    (.tcb (rfkTcb3 (withRegs (rfkTcb1 x) (mrRegs (rfkTcb1 x).tcbArch.tcbContext.userRegs msg)) (rfkLen (ipcBufOfA true x) msg) label))

theorem replyFromKernel_eqD {σ : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (label : Data) (msg : List Word)
    (hal : ∀ p, ipcBufOfA true x = some p → ∀ q ∈ mrPairs msg, (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ) :
    replyFromKernel (Z := Z) t (label, msg) σ = ({((), rfkS σ t x label msg)}, False) := by
  unfold replyFromKernel
  rw [nd_pure_bind']
  dsimp only
  rw [nd_bind_one (lookupIpcBuffer_eqAD hk true)]
  rw [nd_bind_one (asUser_writeAD hk (f := setRegister badge_register 0)
    (u := ⟨x.tcbArch.tcbContext.userFpuState, Function.update x.tcbArch.tcbContext.userRegs badge_register 0⟩) rfl)]
  have hk1 : (updK σ t (.tcb (rfkTcb1 x))).kheap t = some (.tcb (rfkTcb1 x)) := by simp [updK]
  have hal1 : ∀ p, ipcBufOfA true x = some p → ∀ q ∈ mrPairs msg,
      (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) (updK σ t (.tcb (rfkTcb1 x))) := fun p hp q hq =>
    ⟨(hal p hp q hq).1, inUserFrame_updKD hk (fun _ h => by cases h) _ (hal p hp q hq).2⟩
  erw [nd_bind_one (setMrs_eqD hk1 (ipcBufOfA true x) msg hal1)]
  have hk2 : (mrStateD (updK σ t (.tcb (rfkTcb1 x))) t (rfkTcb1 x) (ipcBufOfA true x) msg).kheap t =
      some (.tcb (withRegs (rfkTcb1 x) (mrRegs (rfkTcb1 x).tcbArch.tcbContext.userRegs msg))) := by simp [mrStateD, setUmD, updK]
  unfold setMessageInfo
  exact (asUser_writeAD hk2 (f := setRegister msg_info_register (messageInfoToData ⟨rfkLen (ipcBufOfA true x) msg, 0, 0, label⟩))
    (u := ⟨(withRegs (rfkTcb1 x) (mrRegs (rfkTcb1 x).tcbArch.tcbContext.userRegs msg)).tcbArch.tcbContext.userFpuState,
      Function.update (withRegs (rfkTcb1 x) (mrRegs (rfkTcb1 x).tcbArch.tcbContext.userRegs msg)).tcbArch.tcbContext.userRegs msg_info_register
        (messageInfoToData ⟨rfkLen (ipcBufOfA true x) msg, 0, 0, label⟩)⟩) rfl).trans rfl

theorem rfkS_equiv (aag : PASA L) (l : L) {s s' : State Z} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') (t : ObjRef) (x : Tcb)
    (label : Data) (msg : List Word) :
    ReadsEquiv aag (rfkS s t x label msg) (rfkS s' t x label msg) ∧ AffectsEquiv aag l (rfkS s t x label msg) (rfkS s' t x label msg) := by
  unfold rfkS mrStateD
  have hB := hI.write_same t (NonArch.tcb (rfkTcb1 x))
  have hB' := hA.write_same t (NonArch.tcb (rfkTcb1 x))
  have hC := hB.write_same t (NonArch.tcb (withRegs (rfkTcb1 x) (mrRegs (rfkTcb1 x).tcbArch.tcbContext.userRegs msg)))
  have hC' := hB'.write_same t (NonArch.tcb (withRegs (rfkTcb1 x) (mrRegs (rfkTcb1 x).tcbArch.tcbContext.userRegs msg)))
  refine ⟨(hC.setUm_agree _ _ ?_).write_same t (NonArch.tcb _), (hC'.setUm_agree _ _ ?_).write_same t (NonArch.tcb _)⟩
  · intro y hy
    cases ipcBufOfA true x with
    | none => exact mem_eq_of_obs hI hy
    | some p => dsimp only; exact mrMem_agree (R := fun y => aag.canRead y) p (mrPairs msg) (fun y hy => mem_eq_of_obs hI hy) y hy
  · intro hc y hy
    cases ipcBufOfA true x with
    | none => exact (hA hc).machine.1 y hy
    | some p => dsimp only; exact mrMem_agree (R := fun y => SubjectReads aag.policy l (aag.objAbs y)) p (mrPairs msg) (fun y hy => (hA hc).machine.1 y hy) y hy

/-- The single-state precondition: the thread has a TCB, and the buffer words `setMrs` stores are aligned and in a user frame. -/
def RfkPre (t : ObjRef) (msg : List Word) (σ : State Z) : Prop :=
  ∃ x, σ.kheap t = some (.tcb x) ∧ ∀ p, ipcBufOfA true x = some p → ∀ q ∈ mrPairs msg,
    (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ

/-- **`replyFromKernel` respects the equivalence** for a thread of the subject's label. -/
theorem replyFromKernel_rr (aag : PASA L) (l : L) {t : ObjRef} (hown : aag.objAbs t = aag.subject) (label : Data) (msg : List Word)
    {s s' : State Z} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') (hs : RfkPre t msg s) (hs' : RfkPre t msg s') :
    ∀ x ∈ (replyFromKernel t (label, msg) s).1, ∀ y ∈ (replyFromKernel t (label, msg) s').1,
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨xs, hks, hals⟩ := hs
  obtain ⟨xt, hkt, halt⟩ := hs'
  have ex : xt = xs := by
    have := tcb_eq_owned aag l hI hA hown
    rw [hks, hkt] at this
    exact (KernelObject.tcb.inj (Option.some.inj this)).symm
  subst ex
  intro x hx y hy
  rw [replyFromKernel_eqD hks label msg hals] at hx
  rw [replyFromKernel_eqD hkt label msg halt] at hy
  rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  exact rfkS_equiv aag l hI hA t xt label msg

end

end Fl4ProofsA64.P4
