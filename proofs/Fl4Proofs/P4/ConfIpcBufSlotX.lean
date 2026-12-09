/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2 polish: the transfer with a receive buffer, without the receive-slot
uniqueness premise** (l4v `get_receive_slots_reads_respects`).

`xix_BufPre` asked `getReceiveSlots` to have exactly one outcome that keeps the state (`[S]`). Here that follows from
`PasRefined` of the start state (kept by the register and buffer writes of the copy), the lookup not failing, and the
receive buffer being aligned, not wrapping and readable (`xbs_BufPre`). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcXferX
import Fl4Proofs.P4.ConfIpcCapsX2
import Fl4Proofs.P4.AcSwitch

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xbs_copyRegs_arch (vals : Register → Word) :
    ∀ (rs : List Register) (x : Tcb), copyRegsTcb x vals rs = { x with tcbArch := (copyRegsTcb x vals rs).tcbArch }
  | [], x => rfl
  | r :: rs, x => by
    show copyRegsTcb (setReg x r (vals r)) vals rs = { x with tcbArch := (copyRegsTcb (setReg x r (vals r)) vals rs).tcbArch }
    exact xbs_copyRegs_arch vals rs (setReg x r (vals r))

/-- `PasRefined` is kept by the state after `copyMrs`. -/
theorem xbs_copySt_refined {aag : PASX L} {σ : State DetExt} (hp : PasRefined aag σ) {rcv rb : ObjRef} {xs xr : Tcb}
    (hk : σ.kheap rcv = some (.tcb xr)) : PasRefined aag (xix_copySt σ rcv xs xr rb) := by
  have h1 : PasRefined aag (updK σ rcv (.tcb (xix_xcTcb xs xr))) := by
    have e : xix_xcTcb xs xr = { xr with tcbArch := (xix_xcTcb xs xr).tcbArch } := xbs_copyRegs_arch _ _ _
    rw [e]
    exact hp.of_updTcbArch hk
  unfold xix_copySt
  cases ipcBufOf false xs with
  | none => exact h1
  | some sb => exact h1.of_setUm _

/-- `xix_BufPre` with the receive-slot uniqueness replaced by refinement, no failure and a well-formed receive buffer. -/
def xbs_BufPre (aag : PASX L) (snd rcv : ObjRef) (grant : Bool) (σ : State DetExt) : Prop :=
  PasRefined aag σ ∧ snd ≠ rcv ∧ ∃ xs xr rb, σ.kheap snd = some (.tcb xs) ∧ σ.kheap rcv = some (.tcb xr) ∧ xs.tcbFault = none ∧
    ipcBufOf true xr = some rb ∧
    (grant = false ∨ ipcBufOf false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∧
    (∀ sb, ipcBufOf false xs = some sb → ∀ x ∈ bufIdx (xix_nLen xs),
      (bufAddr sb x).toNat % 8 = 0 ∧ (bufAddr rb x).toNat % 8 = 0 ∧ inUserFrame (bufAddr rb x) σ) ∧
    rb.toNat % 2 ^ msgAlignBits = 0 ∧ rb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ (∀ a ∈ ptrRange rb msgAlignBits, aag.canRead a) ∧
    ¬ (getReceiveSlots (Z := DetExt) rcv (some rb) (xix_copySt σ rcv xs xr rb)).2

theorem xbs_toBufPre {aag : PASX L} (l : L) {snd rcv : ObjRef} {grant : Bool} {σ : State DetExt}
    (hown : aag.objAbs rcv = aag.subject) (h : xbs_BufPre aag snd rcv grant σ) : xix_BufPre snd rcv grant σ := by
  obtain ⟨hp, hne, xs, xr, rb, hks, hkr, hf, hrb, hcaps, hbuf, hal, hnw, hrd, hnf⟩ := h
  exact ⟨hne, xs, xr, rb, hks, hkr, hf, hrb, hcaps, hbuf,
    xcp_getReceiveSlots_one aag l (xbs_copySt_refined hp hkr) hown hal hnw hrd hnf⟩

/-- **The transfer with a receive buffer**, without the receive-slot uniqueness premise. -/
theorem xbs_rr_buf (aag : PASX L) (l : L) (snd rcv : ObjRef) (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (hsnd : aag.canRead snd) (hown : aag.objAbs rcv = aag.subject) :
    ReadsRespectsX aag l (fun s => xbs_BufPre aag snd rcv grant s ∧ xix_BufRead aag snd rcv s)
      (doIpcTransfer snd ep badge grant rcv : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  exact xix_rr_buf aag l snd rcv ep badge grant hsnd hown s t hI hA ⟨xbs_toBufPre l hown hs.1, hs.2⟩
    ⟨xbs_toBufPre l hown ht.1, ht.2⟩ x hx y hy

end

end Fl4Proofs.P4
