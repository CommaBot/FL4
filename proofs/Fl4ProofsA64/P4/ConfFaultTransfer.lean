/-
P4 (DESIGN.md §9), confidentiality **C3f, the fault transfer** (l4v `do_fault_transfer_reads_respects`, the fault branch of `do_ipc_transfer`).

`doIpcTransfer snd ep badge grant rcv` for a sender with a fault `f`: `makeFaultMsg f snd` reads the **sender's TCB only** (`makeFaultMsg_eq`: its
registers or fault payload, `faultMsgOf`), `setMrs rcv rbo msg` writes the receiver's TCB and, with an IPC buffer, the words of `mrPairs msg`
(`mrMem`), then the message info and the badge register. The message is a function of the sender's TCB, so in two related runs (the sender
readable: its TCB is equal) the same words are written to the same places: the buffers' contents and readability do not matter
(`mrMem_agree`), and the receiver need only be readable. `doIpcTransfer_fault_reads_respects`: one outcome, `fStep`.

`doIpcTransfer_reads_respects_all`: the whole `doIpcTransfer snd ep badge true rcv`, by the sender's fault (none: `doIpcTransfer_all_reads_respects`;
some: here).

Not covered: a timeout fault of a sender **with** a scheduling context (`makeFaultMsg` reads and writes the SC: `EpFaultTmoA` is the refinement side; the
confidentiality side needs the SC frame lemmas, `ConfSc`, and the donation line). A VGIC maintenance fault is covered with and without an index (the
spec sends `-1` without).
No [J]/[P]/[W] premises beyond the named `hal` of the buffer words: `inUserFrame` of the words written (the same shape as `BufPre`).
-/
import Fl4ProofsA64.P4.ConfExtraAll
import Fl4ProofsA64.P3.EpFaultMoreA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-! ### The fault message as a function of the sender -/

/-- The label and words `makeFaultMsg f` produces for a sender TCB `x` (a timeout is for a sender without SC). -/
def faultMsgOf (x : Tcb) : Fault → Data × List Word
  | .capFault c rp lf => (1, capFaultMsgA (x.tcbArch.tcbContext.userRegs .faultIP) c rp lf)
  | .unknownSyscallException n => (2, usMsgA x.tcbArch.tcbContext.userRegs n)
  | .userException e c => (3, ueMsgA x.tcbArch.tcbContext.userRegs e c)
  | .timeout b => (5, [b])
  | .archFault (.vmFault a d) => (6, vmMsgA (x.tcbArch.tcbContext.userRegs .faultIP) a d)
  | .archFault (.vcpuFault h) => (8, [h])
  | .archFault (.vppiEvent irq) => (9, [ucast 64 irq])
  | .archFault (.vgicMaintenance d) => (7, match d with | none => [-1] | some i => [i])

theorem makeFaultMsg_eq {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) {f : Fault}
    (hto : ∀ b, f = .timeout b → x.tcbSchedContext = none) :
    makeFaultMsg (Z := Unit) f t σ = ({(faultMsgOf x f, σ)}, False) := by
  cases f with
  | capFault c rp lf => exact makeFaultMsg_capA hk c rp lf
  | unknownSyscallException n => exact makeFaultMsg_unknownA hk n
  | userException e c => exact makeFaultMsg_userA hk e c
  | timeout b => exact makeFaultMsg_timeoutNA hk (hto b rfl) b
  | archFault af =>
    cases af with
    | vmFault a d => exact makeFaultMsg_vmA hk a d
    | vcpuFault h => exact makeFaultMsg_vcpuA σ t h
    | vppiEvent irq => exact makeFaultMsg_vppiA σ t irq
    | vgicMaintenance d =>
      cases d with
      | none => rw [makeFaultMsg, makeArchFaultMsg, nd_pure_bind']; rfl
      | some i => exact makeFaultMsg_vgicA σ t i

/-! ### The receiver side -/

theorem mrMem_agree {R : Word → Prop} (p : Word) :
    ∀ (ps : List (Nat × Word)) {m m' : Word → Word8}, AgreeOn R m m' → AgreeOn R (mrMem m p ps) (mrMem m' p ps)
  | [], _, _, h => h
  | (_, _) :: ps, _, _, h => mrMem_agree p ps (storeMem_agree h _ _)

/-- The receiver after the fault message `ms` of label `label` and `n` words, and the badge. -/
def fTcb (xr : Tcb) (ms : List Word) (label badge : Data) (n : Nat) : Tcb :=
  setReg (setReg (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms)) msg_info_register
    (messageInfoToData ⟨natToLen n, 0, 0, label⟩)) badge_register badge

/-- The state after a fault transfer into a receiver without / with an IPC buffer. -/
def fStep (rbo : Option ObjRef) (σ : State Unit) (rcv : ObjRef) (xr : Tcb) (ms : List Word) (label badge : Data) : State Unit :=
  match rbo with
  | none => updK (mrStateNA σ rcv xr ms) rcv (.tcb (fTcb xr ms label badge (min 4 ms.length)))
  | some p => updK (mrState σ rcv xr p ms) rcv (.tcb (fTcb xr ms label badge (min ms.length msgMaxLength)))

theorem fStep_equiv (aag : PASA L) (l : L) {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (rbo : Option ObjRef) (rcv : ObjRef) (xr : Tcb) (ms : List Word) (label badge : Data) :
    ReadsEquiv aag (fStep rbo s rcv xr ms label badge) (fStep rbo t rcv xr ms label badge) ∧
      AffectsEquiv aag l (fStep rbo s rcv xr ms label badge) (fStep rbo t rcv xr ms label badge) := by
  have hB := hI.write_same rcv (NonArch.tcb (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms)))
  have hB' := hA.write_same rcv (NonArch.tcb (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms)))
  cases rbo with
  | none => exact ⟨hB.write_same rcv (NonArch.tcb _), hB'.write_same rcv (NonArch.tcb _)⟩
  | some p =>
    refine ⟨(hB.setUm_agree _ _ ?_).write_same rcv (NonArch.tcb _), (hB'.setUm_agree _ _ ?_).write_same rcv (NonArch.tcb _)⟩
    · intro x hx
      exact mrMem_agree (R := fun y => aag.canRead y) p (mrPairs ms) (fun y hy => mem_eq_of_obs hI hy) x hx
    · intro hc x hx
      exact mrMem_agree (R := fun y => SubjectReads aag.policy l (aag.objAbs y)) p (mrPairs ms)
        (fun y hy => (hA hc).machine.1 y hy) x hx

/-! ### The theorem -/

/-- The per-run precondition of the fault branch: the sender has a fault, a timeout only without SC, and the words `set_mrs` writes to the receiver's
buffer (if any) are aligned and in a user frame. -/
def FaultPre (snd rcv : ObjRef) (σ : State Unit) : Prop :=
  ∃ xs xr f, σ.kheap snd = some (.tcb xs) ∧ σ.kheap rcv = some (.tcb xr) ∧ xs.tcbFault = some f ∧
    (∀ b, f = .timeout b → xs.tcbSchedContext = none) ∧
    ∀ p, ipcBufOfA true xr = some p → ∀ q ∈ mrPairs (faultMsgOf xs f).2,
      (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ

theorem doIpcTransfer_fault_eq {σ : State Unit} {snd rcv : ObjRef} (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    {xs xr : Tcb} {f : Fault} (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr)) (hf : xs.tcbFault = some f)
    (hto : ∀ b, f = .timeout b → xs.tcbSchedContext = none)
    (hal : ∀ p, ipcBufOfA true xr = some p → ∀ q ∈ mrPairs (faultMsgOf xs f).2,
      (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ) :
    doIpcTransfer (Z := Unit) snd ep badge grant rcv σ =
      ({((), fStep (ipcBufOfA true xr) σ rcv xr (faultMsgOf xs f).2 (faultMsgOf xs f).1 badge)}, False) := by
  have hmsg := makeFaultMsg_eq hks hto
  unfold doIpcTransfer
  rw [nd_bind_one (lookupIpcBuffer_eqA hkr true), nd_bind_one (threadGet_eq _ hks), hf]
  dsimp only
  cases hb : ipcBufOfA true xr with
  | none => exact doFaultTransfer_eqNA hks hkr hf hmsg badge
  | some p => exact doFaultTransfer_eqA hks hkr hf hmsg p (hal p hb) badge

/-- **`reads_respects` of the fault branch of `do_ipc_transfer`**: the sender readable (its TCB, hence the message, is equal in two related runs), the
receiver readable. -/
theorem doIpcTransfer_fault_reads_respects (aag : PASA L) (l : L) (snd rcv : ObjRef) (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (hsnd : aag.canRead snd) (hrcv : aag.canRead rcv) :
    ReadsRespects aag l (FaultPre snd rcv) (doIpcTransfer snd ep badge grant rcv : SMonad Unit Unit) := by
  refine ReadsRespects.of_outcome_unit aag l
    (fun s => fStep (ipcBufOfA true (tcbD s rcv)) s rcv (tcbD s rcv)
      (faultMsgOf (tcbD s snd) ((tcbD s snd).tcbFault.getD (.timeout 0))).2
      (faultMsgOf (tcbD s snd) ((tcbD s snd).tcbFault.getD (.timeout 0))).1 badge) (fun s hs => ?_) (fun s t hI hA hs ht => ?_)
  · obtain ⟨xs, xr, f, hks, hkr, hf, hto, hal⟩ := hs
    rw [doIpcTransfer_fault_eq ep badge grant hks hkr hf hto hal, tcbD_eq hks, tcbD_eq hkr, hf]
    rfl
  · obtain ⟨xs, xr, f, hks, hkr, hf, hto, hal⟩ := hs
    obtain ⟨xs', xr', f', hks', hkr', hf', hto', hal'⟩ := ht
    have ex : xs' = xs := by
      have := kheap_eq_of_obs hI hA (Or.inl hsnd : aag.canRead snd ∨ aag.canAffect l snd)
      rw [hks, hks'] at this
      exact (KernelObject.tcb.inj (Option.some.inj this)).symm
    have er : xr' = xr := by
      have := kheap_eq_of_obs hI hA (Or.inl hrcv : aag.canRead rcv ∨ aag.canAffect l rcv)
      rw [hkr, hkr'] at this
      exact (KernelObject.tcb.inj (Option.some.inj this)).symm
    subst ex er
    rw [tcbD_eq hks, tcbD_eq hkr, tcbD_eq hks', tcbD_eq hkr']
    exact fStep_equiv aag l hI hA _ rcv xr' _ _ badge

/-! ### The whole `do_ipc_transfer` -/

theorem rr_or {aag : PASA L} {l : L} {P1 P2 : State Unit → Prop} {m : NonDet (State Unit) Unit}
    (h1 : ReadsRespects aag l P1 m) (h2 : ReadsRespects aag l P2 m)
    (hx : ∀ s t, ReadsEquiv aag s t → AffectsEquiv aag l s t → P1 s → P2 t → False)
    (hy : ∀ s t, ReadsEquiv aag s t → AffectsEquiv aag l s t → P2 s → P1 t → False) :
    ReadsRespects aag l (fun s => P1 s ∨ P2 s) m := by
  intro s t hI hA hs ht x hx' y hy'
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · exact h1 s t hI hA hs ht x hx' y hy'
  · exact (hx s t hI hA hs ht).elim
  · exact (hy s t hI hA hs ht).elim
  · exact h2 s t hI hA hs ht x hx' y hy'

/-- **`reads_respects` of `do_ipc_transfer` with `grant = true`, whatever the sender's fault**: without a fault, any extra caps
(`doIpcTransfer_all_reads_respects`); with a fault, the fault transfer. Sender and receiver the subject's own. -/
theorem doIpcTransfer_reads_respects_all (aag : PASA L) (l : L) (snd rcv : ObjRef) (ep : Option ObjRef) (badge : Badge)
    (hsndO : aag.objAbs snd = aag.subject) (hown : aag.objAbs rcv = aag.subject) :
    ReadsRespects aag l (fun s => (PasRefined aag s ∧ XPre snd rcv s ∧ BufRead aag snd rcv s) ∨ FaultPre snd rcv s)
      (doIpcTransfer snd ep badge true rcv : SMonad Unit Unit) := by
  have hsnd : aag.canRead snd := canRead_of_owned hsndO
  have noF : ∀ {s : State Unit}, (PasRefined aag s ∧ XPre snd rcv s ∧ BufRead aag snd rcv s) → ∃ xs, s.kheap snd = some (.tcb xs) ∧ xs.tcbFault = none :=
    fun {s} h => by obtain ⟨-, ⟨-, xs, xr, rb, sb, hks, -, hf, -⟩, -⟩ := h; exact ⟨xs, hks, hf⟩
  have isF : ∀ {s : State Unit}, FaultPre snd rcv s → ∃ xs f, s.kheap snd = some (.tcb xs) ∧ xs.tcbFault = some f :=
    fun {s} h => by obtain ⟨xs, xr, f, hks, -, hf, -⟩ := h; exact ⟨xs, f, hks, hf⟩
  have mix : ∀ s t : State Unit, ReadsEquiv aag s t → AffectsEquiv aag l s t → (∃ xs, s.kheap snd = some (.tcb xs) ∧ xs.tcbFault = none) →
      (∃ xs f, t.kheap snd = some (.tcb xs) ∧ xs.tcbFault = some f) → False := by
    intro s t hI hA ⟨xs, hs, hf⟩ ⟨xs', f, ht, hf'⟩
    have := kheap_eq_of_obs hI hA (Or.inl hsnd : aag.canRead snd ∨ aag.canAffect l snd)
    rw [hs, ht] at this
    obtain rfl := KernelObject.tcb.inj (Option.some.inj this)
    rw [hf] at hf'; cases hf'
  refine rr_or (doIpcTransfer_all_reads_respects aag l snd rcv ep badge hsndO hown)
    (doIpcTransfer_fault_reads_respects aag l snd rcv ep badge true hsnd (canRead_of_owned hown))
    (fun s t hI hA h1 h2 => mix s t hI hA (noF h1) (isF h2))
    (fun s t hI hA h2 h1 => mix t s (ReadsEquiv.symm hI) (hA.symm) (noF h1) (isF h2))

end

end Fl4ProofsA64.P4
