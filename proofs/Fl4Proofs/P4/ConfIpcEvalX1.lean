/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1b, I1a: closed forms of the message side** on any `State Z` (so on `State DetExt`).
P3 already has `lookupIpcBuffer_eq`, `getMessageInfo_eq`, `copyMrs_*`, `loadWordOffs_eq`, `storeWordOffs_eq` for every `Z`
(`EpXferSpec`, `EpBufSpec`). Here are the ones P3 states for `State Unit` only: the register message reads, `getMrs`, `setMrs`
without a buffer, `transferCaps` without caps, and `doIpcTransfer` (both receive-buffer cases in one). No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P3.EpBufSpec
import Fl4Proofs.P3.EpMrs

namespace Fl4Proofs.P4

open Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z]

theorem xie_mapM_load (sb : Word) : ∀ (xs : List Nat) (σ : State Z), (∀ x ∈ xs, (bufAddr sb x).toNat % 8 = 0) →
    NonDet.mapM (loadWordOffs (Z := Z) sb) xs σ =
      ({(xs.map fun k => loadWordAt σ.machineState.underlyingMemory (bufAddr sb k), σ)}, False)
  | [], σ, _ => by
    show (pure [] : NonDet (State Z) (List Word)) σ = _
    rw [nd_pure_apply']; rfl
  | x :: xs, σ, h => by
    unfold NonDet.mapM
    rw [nd_bind_one' (loadWordOffs_eq σ sb x (h x (by simp))),
      nd_bind_one' (xie_mapM_load sb xs σ fun y hy => h y (by simp [hy]))]
    rfl

/-- The message `getMrs` reads: the message registers, then the buffer words. -/
def xie_mrs (regs : Register → Word) (sbo : Option ObjRef) (um : Word → Word8) (len : Nat) : List Word :=
  ((msg_registers.map regs) ++ (match sbo with
    | none => []
    | some sb => (List.range' (msg_registers.length + 1) (msgMaxLength + 1 - (msg_registers.length + 1))).map
        fun k => loadWordAt um (bufAddr sb k))).take len

theorem xie_getMrs {σ : State Z} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (sbo : Option ObjRef) (hal : ∀ sb, sbo = some sb → ∀ k, k < 128 → (bufAddr sb k).toNat % 8 = 0) (mi : MessageInfo) :
    getMrs (Z := Z) t sbo mi σ =
      ({(xie_mrs x.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory (unat mi.miLength), σ)}, False) := by
  unfold getMrs
  rw [nd_bind_one (threadGet_eq _ hk), nd_pure_bind']
  cases sbo with
  | none => dsimp only; rw [nd_pure_bind', nd_pure_apply']; rfl
  | some sb =>
    dsimp only
    rw [nd_bind_one (xie_mapM_load sb _ σ fun k hk' => hal sb rfl k (by
      simp [msg_registers, msgRegisters, msgMaxLength] at hk'; omega))]
    rw [nd_pure_apply']; rfl

theorem xie_setMrs_none {σ : State Z} {rcv : ObjRef} {x : Tcb} (hk : σ.kheap rcv = some (.tcb x)) (ms : List Word) :
    setMrs (Z := Z) rcv none ms σ =
      ({(natToLen (min msg_registers.length ms.length),
        updK σ rcv (.tcb (withRegs x (mrRegs x.tcbArch.tcbContext.userRegs ms))))}, False) := by
  unfold setMrs
  rw [nd_bind_one (getTcb_eq hk), nd_pure_bind', nd_pure_bind']
  erw [nd_bind_one (setObject_eq (o' := .tcb (withRegs x (mrRegs x.tcbArch.tcbContext.userRegs ms))) hk rfl)]
  rw [nd_pure_bind']
  rfl

/-- `transferCaps` with no caps keeps the state, given the receive-slot lookup (trivial without a buffer). -/
theorem xie_transferCaps_nil {σ : State Z} (mi : MessageInfo) (ep : Option ObjRef) (rcv : ObjRef) (rbuf : Option ObjRef)
    (hsl : ∀ rb, rbuf = some rb → ∃ sl, getReceiveSlots (Z := Z) rcv (some rb) σ = ({(sl, σ)}, False)) :
    transferCaps (Z := Z) mi [] ep rcv rbuf σ = ({(⟨mi.miLength, 0, 0, mi.miLabel⟩, σ)}, False) := by
  have h : ∃ sl, getReceiveSlots (Z := Z) rcv rbuf σ = ({(sl, σ)}, False) := by
    cases rbuf with
    | none => exact ⟨[], rfl⟩
    | some rb => exact hsl rb rfl
  obtain ⟨sl, h⟩ := h
  unfold transferCaps
  rw [nd_bind_one h, nd_pure_bind']
  cases rbuf with
  | none => rfl
  | some rb => simp only [transferCapsLoop]; rfl

/-- `doIpcTransfer` for a sender without fault and without extra caps, from the outcome of `copyMrs`. -/
theorem xie_doIpcTransfer {σ : State Z} {snd rcv : ObjRef} {xs xr : Tcb}
    (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr)) (hf : xs.tcbFault = none)
    (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (hcaps : grant = false ∨ ipcBufOf false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
    {mrs : LengthType} {σc : State Z} {xc : Tcb}
    (hcopy : copyMrs (Z := Z) snd (ipcBufOf false xs) rcv (ipcBufOf true xr)
      (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength σ = ({(mrs, σc)}, False))
    (hkc : σc.kheap rcv = some (.tcb xc))
    (hsl : ∀ rb, ipcBufOf true xr = some rb → ∃ sl, getReceiveSlots (Z := Z) rcv (some rb) σc = ({(sl, σc)}, False)) :
    doIpcTransfer (Z := Z) snd ep badge grant rcv σ =
      ({((), updK σc rcv (.tcb (setReg (setReg xc msg_info_register (messageInfoToData
        ⟨mrs, 0, 0, (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLabel⟩))
        badge_register badge)))}, False) := by
  unfold doIpcTransfer
  rw [nd_bind_one (lookupIpcBuffer_eq hkr true), nd_bind_one (threadGet_eq _ hks), hf]
  dsimp only
  rw [nd_bind_one (lookupIpcBuffer_eq hks false)]
  unfold doNormalTransfer
  rw [nd_bind_one (getMessageInfo_eq hks)]
  have hlk : grant = true → NonDetE.catch (lookupExtraCaps (Z := Z) snd (ipcBufOf false xs)
      (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register))) (fun _ => pure []) σ = ({([], σ)}, False) := by
    intro hg
    refine catch_lookupExtraCaps_nil ?_
    rcases hcaps with h | h | h
    · rw [hg] at h; cases h
    · exact Or.inl h
    · exact Or.inr h
  cases grant <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> first | rw [nd_bind_one (hlk rfl)] | rw [nd_pure_bind']
  all_goals
    rw [nd_bind_one hcopy, nd_bind_one (xie_transferCaps_nil _ _ _ _ hsl)]
    unfold setMessageInfo
    rw [nd_bind_one (asUser_setRegister_eq _ _ hkc)]
    rw [asUser_setRegister_eq (x := setReg xc msg_info_register (messageInfoToData
        ⟨mrs, 0, 0, (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLabel⟩)) _ _
        (by simp only [updK_kheap, Function.update_self])]
    simp only [updK, Function.update_idem]

end

end Fl4Proofs.P4
