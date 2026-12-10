/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: the fault transfer into a receiver with an IPC buffer** (l4v
`do_fault_transfer_reads_respects`; `ConfIpcFaultX2` covered only a receiver without a buffer).

`setMrs` puts the first four words of the fault message in the receiver's registers and the rest in buffer words `5 ..`
(`mrMem` over `mrPairs`); then the message info and the badge are written. One outcome (`xibf_transfer_eq`). The words are a function of the
faulting thread's TCB, which is readable, so both runs store the same bytes and memory stays equal where the subject or `l` reads it.
`xibf_doIpcTransfer_rr` is the same for `doIpcTransfer` on a faulting sender.

Premises (`XibfPre`), all [S]: a timeout fault only for a sender without a scheduling context; each buffer word written is aligned and in a
user frame. No premise on who reads the receive buffer. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcFaultX2
import Fl4Proofs.P3.EpMrs

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- `zipWithMx` of word stores into a buffer. -/
theorem xibf_store (p : ObjRef) : ∀ (xs : List Nat) (ys : List Word) (σ : State DetExt),
    (∀ q ∈ xs.zip ys, (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ) →
    NonDet.zipWithMx (fun x v => storeWordOffs (Z := DetExt) p x v) xs ys σ =
      ({((), setUm σ (mrMem σ.machineState.underlyingMemory p (xs.zip ys)))}, False)
  | [], _, σ, _ => by
    show (pure () : NonDet (State DetExt) Unit) σ = _
    rw [nd_pure_apply']; rfl
  | _ :: _, [], σ, _ => by
    show (pure () : NonDet (State DetExt) Unit) σ = _
    rw [nd_pure_apply']; rfl
  | x :: xs, y :: ys, σ, h => by
    obtain ⟨h1, h2⟩ := h (x, y) (by simp)
    unfold NonDet.zipWithMx
    rw [nd_bind_one' (storeWordOffs_eq σ p x y h1 h2)]
    rw [xibf_store p xs ys _ fun q hq => by
      obtain ⟨g1, g2⟩ := h q (by simp [hq]); exact ⟨g1, (inUserFrame_setUm _ _ _).2 g2⟩]
    rfl

/-- The same stores keep memories that agree on a set agreeing there. -/
theorem xibf_mrMem_agree {R : Word → Prop} (p : Word) : ∀ (ps : List (Nat × Word)) {m m' : Word → Word8},
    xib_AgreeOn R m m' → xib_AgreeOn R (mrMem m p ps) (mrMem m' p ps)
  | [], _, _, h => h
  | (x, v) :: ps, _, _, h => xibf_mrMem_agree p ps (xib_storeMem_agree h (bufAddr p x) v)

/-- The receiver's TCB after the fault message into a buffer. -/
def xibf_tcb (xr xs : Tcb) (f : Fault) (badge : Data) : Tcb :=
  setReg (setReg (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs (xfxMsg f xs).2)) msg_info_register
    (messageInfoToData ⟨natToLen (min (xfxMsg f xs).2.length msgMaxLength), 0, 0, (xfxMsg f xs).1⟩)) badge_register badge

/-- The state after the transfer. -/
def xibf_post (σ : State DetExt) (rcv : ObjRef) (rb : ObjRef) (xr xs : Tcb) (f : Fault) (badge : Data) : State DetExt :=
  setUm (updK σ rcv (.tcb (xibf_tcb xr xs f badge))) (mrMem σ.machineState.underlyingMemory rb (mrPairs (xfxMsg f xs).2))

theorem xibf_transfer_eq {σ : State DetExt} {snd rcv rb : ObjRef} {xs xr : Tcb} (hks : σ.kheap snd = some (.tcb xs))
    (hkr : σ.kheap rcv = some (.tcb xr)) {f : Fault} (hf : xs.tcbFault = some f)
    (ht : ∀ b, f = .timeout b → xs.tcbSchedContext = none)
    (hbuf : ∀ q ∈ mrPairs (xfxMsg f xs).2, (bufAddr rb q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr rb q.1) σ) (badge : Data) :
    doFaultTransfer (Z := DetExt) badge snd rcv (some rb) σ = ({((), xibf_post σ rcv rb xr xs f badge)}, False) := by
  set ms := (xfxMsg f xs).2 with hms
  set x1 := withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms) with hx1
  set um := mrMem σ.machineState.underlyingMemory rb (mrPairs ms) with hum
  have mrs : setMrs (Z := DetExt) rcv (some rb) ms σ =
      ({(natToLen (min ms.length msgMaxLength), setUm (updK σ rcv (.tcb x1)) um)}, False) := by
    unfold setMrs
    rw [nd_bind_one (Fl4Proofs.P3.Notif.getTcb_eq hkr), nd_pure_bind', nd_pure_bind']
    erw [nd_bind_one (setObject_eq (o' := .tcb x1) hkr rfl)]
    rw [nd_pure_bind']
    dsimp only
    rw [nd_bind_one (xibf_store rb _ _ _ (fun q hq => by
      obtain ⟨g1, g2⟩ := hbuf q hq
      exact ⟨g1, inUserFrame_updK hkr (fun _ h => by cases h) _ g2⟩))]
    rfl
  unfold doFaultTransfer
  rw [nd_bind_one (threadGet_eq _ hks), hf]
  dsimp only
  rw [nd_pure_bind', nd_bind_one (xfx_makeMsg hks f ht)]
  show (setMrs rcv (some rb) ms >>= _) σ = _
  rw [nd_bind_one mrs]
  have hkm : (setUm (updK σ rcv (.tcb x1)) um).kheap rcv = some (.tcb x1) := by
    show (updK σ rcv (.tcb x1)).kheap rcv = _
    rw [updK_kheap, Function.update_self]
  unfold setMessageInfo
  rw [nd_bind_one (asUser_setRegister_eq _ _ hkm)]
  rw [asUser_setRegister_eq (x := setReg x1 msg_info_register
    (messageInfoToData ⟨natToLen (min ms.length msgMaxLength), 0, 0, (xfxMsg f xs).1⟩)) _ _
    (by simp only [updK_kheap, Function.update_self])]
  unfold xibf_post xibf_tcb
  rw [← hms, ← hx1, ← hum]
  simp only [updK, setUm, Function.update_idem]

/-- A faulting sender, a receiver, and the buffer words the message needs. -/
def XibfPre (snd rcv rb : ObjRef) (f : Fault) (σ : State DetExt) : Prop :=
  ∃ xs xr, σ.kheap snd = some (.tcb xs) ∧ σ.kheap rcv = some (.tcb xr) ∧ xs.tcbFault = some f ∧
    (∀ b, f = .timeout b → xs.tcbSchedContext = none) ∧
    ∀ q ∈ mrPairs (xfxMsg f xs).2, (bufAddr rb q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr rb q.1) σ

def xibf_step (σ : State DetExt) (snd rcv rb : ObjRef) (f : Fault) (badge : Data) : State DetExt :=
  xibf_post σ rcv rb (xix_tcbD σ rcv) (xix_tcbD σ snd) f badge

theorem xibf_step_equiv {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {snd rcv rb : ObjRef} (hp : aag.canRead snd) {f : Fault} (badge : Data) (hs : XibfPre snd rcv rb f s)
    (ht : XibfPre snd rcv rb f t) :
    ReadsEquivX aag (xibf_step s snd rcv rb f badge) (xibf_step t snd rcv rb f badge) ∧
      AffectsEquivX aag l (xibf_step s snd rcv rb f badge) (xibf_step t snd rcv rb f badge) := by
  obtain ⟨xs, xr, hks, hkr, -⟩ := hs
  obtain ⟨ys, yr, hks', hkr', -⟩ := ht
  have es : ys = xs := (xix_tcb_eq hI hA (Or.inl hp) hks hks').symm
  unfold xibf_step xibf_post
  rw [xix_tcbD_eq hks, xix_tcbD_eq hkr, xix_tcbD_eq hks', xix_tcbD_eq hkr', es]
  have w := xbl_write2 hI hA rcv (a := .tcb (xibf_tcb xr xs f badge)) (b := .tcb (xibf_tcb yr xs f badge)) trivial trivial
    (fun h => by rw [xix_tcb_eq hI hA h hkr hkr'])
  refine ⟨xix_reads_setUm w.1 _ _ fun x hx => ?_, xix_affects_setUm w.2 _ _ fun hc x hx => ?_⟩
  · exact xibf_mrMem_agree (R := fun y => aag.canRead y) rb _ (fun y hy => xix_mem_eq hI hy) x hx
  · exact xibf_mrMem_agree (R := fun y => SubjectReads aag.policy l (aag.objAbs y)) rb _
      (fun y hy => (hA hc).machine.1 y hy) x hx

/-- **The fault transfer into a receive buffer respects the equivalence.** -/
theorem xibf_doFaultTransfer_rr (aag : PASX L) (l : L) (snd rcv rb : ObjRef) (f : Fault) (badge : Data) (hp : aag.canRead snd) :
    ReadsRespectsX aag l (XibfPre snd rcv rb f) (doFaultTransfer badge snd rcv (some rb) : SMonad DetExt Unit) := by
  refine xix_rr_of_step (fun σ => xibf_step σ snd rcv rb f badge) (fun σ h => ?_)
    (fun s t hI hA hs ht => xibf_step_equiv hI hA hp badge hs ht)
  obtain ⟨xs, xr, hks, hkr, hf, htm, hbuf⟩ := h
  rw [xibf_transfer_eq hks hkr hf htm hbuf]
  unfold xibf_step
  rw [xix_tcbD_eq hks, xix_tcbD_eq hkr]

/-- `doIpcTransfer` from a faulting sender into a receiver with a buffer. -/
def XibfIpcPre (snd rcv rb : ObjRef) (f : Fault) (σ : State DetExt) : Prop :=
  XibfPre snd rcv rb f σ ∧ ∀ xr, σ.kheap rcv = some (.tcb xr) → ipcBufOf true xr = some rb

theorem xibf_doIpcTransfer_rr (aag : PASX L) (l : L) (snd rcv rb : ObjRef) (f : Fault) (ep : Option ObjRef) (badge : Badge)
    (grant : Bool) (hp : aag.canRead snd) :
    ReadsRespectsX aag l (XibfIpcPre snd rcv rb f) (doIpcTransfer snd ep badge grant rcv : SMonad DetExt Unit) := by
  refine xix_rr_of_step (fun σ => xibf_step σ snd rcv rb f badge) (fun σ h => ?_)
    (fun s t hI hA hs ht => xibf_step_equiv hI hA hp badge hs.1 ht.1)
  obtain ⟨⟨xs, xr, hks, hkr, hf, htm, hbuf⟩, hrb⟩ := h
  have e : doIpcTransfer (Z := DetExt) snd ep badge grant rcv σ = ({((), xibf_post σ rcv rb xr xs f badge)}, False) := by
    unfold doIpcTransfer
    rw [nd_bind_one (lookupIpcBuffer_eq hkr true), hrb xr hkr, nd_bind_one (threadGet_eq _ hks), hf]
    exact xibf_transfer_eq hks hkr hf htm hbuf badge
  rw [e]
  unfold xibf_step
  rw [xix_tcbD_eq hks, xix_tcbD_eq hkr]

end

end Fl4Proofs.P4
