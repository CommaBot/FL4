/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: `replyFromKernel` in two runs, a thread without an IPC buffer** (A64 `ConfReplyKernel`,
restricted). The reply clears the badge register, writes the message registers and the message info.
Premises, single-state: [S] the thread is readable; [S] `RfkPreX`: it has a TCB whose IPC-buffer cap slot is empty. A thread with an IPC
buffer is **not covered**. No [J]/[P]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfIpcEvalX1
import Fl4Proofs.P4.ConfInvScX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The TCB after the badge register is cleared. -/
def rfkT1 (x : Tcb) : Tcb := setReg x badge_register 0
/-- The TCB after the message registers. -/
def rfkT2 (x : Tcb) (msg : List Word) : Tcb := withRegs (rfkT1 x) (mrRegs (rfkT1 x).tcbArch.tcbContext.userRegs msg)
/-- The TCB after the message info register. -/
def rfkT3 (x : Tcb) (label : Data) (msg : List Word) : Tcb :=
  setReg (rfkT2 x msg) msg_info_register (messageInfoToData ⟨natToLen (min msg_registers.length msg.length), 0, 0, label⟩)

/-- The state after `replyFromKernel t (label, msg)`. -/
def rfkSX (σ : State DetExt) (t : ObjRef) (x : Tcb) (label : Data) (msg : List Word) : State DetExt :=
  updK (updK (updK σ t (.tcb (rfkT1 x))) t (.tcb (rfkT2 x msg))) t (.tcb (rfkT3 x label msg))

theorem lookupIpcBuffer_noneX {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hb : x.tcbIpcframe = .nullCap) (r : Bool) : (lookupIpcBuffer r t : SMonad DetExt (Option ObjRef)) σ = ({(none, σ)}, False) := by
  have c : (getCap (t, tcbCnodeIndex 2) : SMonad DetExt Cap) σ = ({(.nullCap, σ)}, False) := by
    unfold getCap
    dsimp only
    rw [nd_bind_one (getObject_eq hk)]
    dsimp only
    rw [nd_pure_bind']
    have m : tcbCnodeMap x (tcbCnodeIndex 2) = some .nullCap := by
      unfold tcbCnodeMap
      rw [Function.update_of_ne (show tcbCnodeIndex 2 ≠ tcbCnodeIndex 5 by decide),
        Function.update_of_ne (show tcbCnodeIndex 2 ≠ tcbCnodeIndex 4 by decide),
        Function.update_of_ne (show tcbCnodeIndex 2 ≠ tcbCnodeIndex 3 by decide), Function.update_self, hb]
    rw [m]; rfl
  unfold lookupIpcBuffer
  rw [nd_bind_one (threadGet_eq _ hk), nd_pure_bind', nd_bind_one c]
  rfl

theorem replyFromKernel_eqX {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hb : x.tcbIpcframe = .nullCap) (label : Data) (msg : List Word) :
    (replyFromKernel t (label, msg) : SMonad DetExt Unit) σ = ({((), rfkSX σ t x label msg)}, False) := by
  have k1 : (updK σ t (.tcb (rfkT1 x))).kheap t = some (.tcb (rfkT1 x)) := by simp
  have k2 : (updK (updK σ t (.tcb (rfkT1 x))) t (.tcb (rfkT2 x msg))).kheap t = some (.tcb (rfkT2 x msg)) := by simp
  unfold replyFromKernel
  rw [nd_pure_bind']
  dsimp only
  rw [nd_bind_one (lookupIpcBuffer_noneX hk hb true),
    nd_bind_one (show (asUser t (setRegister badge_register 0) : SMonad DetExt Unit) σ = ({((), updK σ t (.tcb (rfkT1 x)))}, False)
      from asUser_setRegister_eq _ _ hk),
    nd_bind_one (show (setMrs t none msg : SMonad DetExt LengthType) (updK σ t (.tcb (rfkT1 x))) =
      ({(natToLen (min msg_registers.length msg.length), updK (updK σ t (.tcb (rfkT1 x))) t (.tcb (rfkT2 x msg)))}, False)
      from xie_setMrs_none k1 msg)]
  unfold setMessageInfo
  exact asUser_setRegister_eq _ _ k2

/-- [S] The thread has a TCB without an IPC buffer. -/
def RfkPreX (t : ObjRef) (σ : State DetExt) : Prop := ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbIpcframe = .nullCap

theorem rfkSX_equiv {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (p : ObjRef) (x : Tcb) (label : Data) (msg : List Word) :
    ReadsEquivX aag (rfkSX s p x label msg) (rfkSX t p x label msg) ∧
      AffectsEquivX aag l (rfkSX s p x label msg) (rfkSX t p x label msg) := by
  have a := xcb_reads_write hI (p := p) (ko := .tcb (rfkT1 x)) (ko' := .tcb (rfkT1 x)) trivial trivial (fun _ => rfl)
  have a' := xcb_affects_write hA (p := p) (ko := .tcb (rfkT1 x)) (ko' := .tcb (rfkT1 x)) trivial trivial (fun _ => rfl)
  have b := xcb_reads_write a (p := p) (ko := .tcb (rfkT2 x msg)) (ko' := .tcb (rfkT2 x msg)) trivial trivial (fun _ => rfl)
  have b' := xcb_affects_write a' (p := p) (ko := .tcb (rfkT2 x msg)) (ko' := .tcb (rfkT2 x msg)) trivial trivial (fun _ => rfl)
  exact ⟨xcb_reads_write b (p := p) (ko := .tcb (rfkT3 x label msg)) (ko' := .tcb (rfkT3 x label msg)) trivial trivial (fun _ => rfl),
    xcb_affects_write b' (p := p) (ko := .tcb (rfkT3 x label msg)) (ko' := .tcb (rfkT3 x label msg)) trivial trivial (fun _ => rfl)⟩

/-- **`replyFromKernel` respects the equivalence** for a readable thread without an IPC buffer. -/
theorem replyFromKernel_rr (aag : PASX L) (l : L) {p : ObjRef} (hp : aag.canRead p) (label : Data) (msg : List Word)
    {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (hs : RfkPreX p s) (ht : RfkPreX p t)
    {x y : Unit × State DetExt} (hx : x ∈ ((replyFromKernel p (label, msg) : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((replyFromKernel p (label, msg) : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨xs, ks, bs⟩ := hs
  obtain ⟨xt, kt, bt⟩ := ht
  have e := kheap_obsX hI hA (Or.inl hp : aag.canRead p ∨ aag.canAffect l p)
  rw [ks, kt] at e
  obtain rfl : xs = xt := KernelObject.tcb.inj (Option.some.inj e)
  rw [replyFromKernel_eqX ks bs] at hx
  rw [replyFromKernel_eqX kt bt] at hy
  rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  exact rfkSX_equiv hI hA p xs label msg

end

end Fl4Proofs.P4
