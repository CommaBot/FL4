/-
P4 (DESIGN.md §9), confidentiality **C3f, the fault transfer** (l4v `do_fault_transfer_reads_respects`, the fault branch of `do_ipc_transfer`).

`doIpcTransfer snd ep badge grant rcv` for a sender with a fault `f`: `makeFaultMsg f snd` reads the **sender's TCB only** (`makeFaultMsg_eq`: its
registers or fault payload, `faultMsgOf`), `setMrs rcv rbo msg` writes the receiver's TCB and, with an IPC buffer, the words of `mrPairs msg`
(`mrMem`), then the message info and the badge register. The message is a function of the sender's TCB, so in two related runs (the sender
readable: its TCB is equal) the same words are written to the same places: the buffers' contents and readability do not matter
(`mrMem_agree`), and the receiver need only be readable. `doIpcTransfer_fault_reads_respects`: one outcome, `fStep`.

`doIpcTransfer_reads_respects`: **the one transfer theorem**, the whole `doIpcTransfer snd ep badge grant rcv` for every `grant` and every sender fault,
by four slices told apart by the sender's and receiver's TCBs (`xferCls`): register transfer, buffered transfer, buffered transfer with extra caps,
fault transfer (here).

Not covered: a timeout fault of a sender **with** a scheduling context (`makeFaultMsg` reads and writes the SC: `EpFaultTmoA` is the refinement side; the
confidentiality side needs the SC frame lemmas, `ConfSc`, and the donation line). A VGIC maintenance fault is covered with and without an index (the
spec sends `-1` without).
No [J]/[P]/[W] premises beyond the buffer-word clause of `FaultPre`: the words `set_mrs` writes are aligned and in a user frame (the same shape as `BufPre`).
-/
import Fl4ProofsA64.P4.ConfExtraAll
import Fl4ProofsA64.P4.ConfTransfer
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

/-! ### The register transfer when the sender has a buffer and extra caps (the lookup runs, its result is dropped) -/

/-- A receiver without IPC buffer, a sender with one, `grant = true`: `lookupExtraCaps` runs (one outcome, whatever caps), `transferCaps` into no buffer
drops them: the register transfer.

*Trade-off in the precondition.* The slice asks for the **one outcome** of the lookup (`∃ caps, catch … σ = ({(caps, σ)}, False)`), so it needs neither
`PasRefined` nor `BufRead` and matches `TransferRegsPre`, the other register slice, which also assumes neither. The weaker "the lookup does not fail" (as `XPre`)
would give the one outcome by `NdSim.one` of `lookupExtraCaps_sim`, but only with `PasRefined`, an owned sender and the sender's buffer facts (`BufRead`) in
the precondition; nothing in the proof of this slice needs them, so the stronger-looking but assumption-free form is kept. -/
def TransferRegsLkPre (snd rcv : ObjRef) (σ : State Unit) : Prop :=
  snd ≠ rcv ∧ ∃ xs xr sb caps, σ.kheap snd = some (.tcb xs) ∧ σ.kheap rcv = some (.tcb xr) ∧ xs.tcbFault = none ∧
    ipcBufOfA true xr = none ∧ ipcBufOfA false xs = some sb ∧
    Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Unit) snd (some sb) (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)))
      (fun _ => pure []) σ = ({(caps, σ)}, False)

theorem doIpcTransfer_regsLk_eq {σ : State Unit} {snd rcv : ObjRef} (ep : Option ObjRef) (badge : Badge) (h : TransferRegsLkPre snd rcv σ) :
    ∃ xs xr, σ.kheap snd = some (.tcb xs) ∧ σ.kheap rcv = some (.tcb xr) ∧
      doIpcTransfer (Z := Unit) snd ep badge true rcv σ = ({((), updK σ rcv (.tcb (xferTcb xs xr badge)))}, False) := by
  obtain ⟨hne, xs, xr, sb, caps, hks, hkr, hf, hnb, hsb, hcl⟩ := h
  refine ⟨xs, xr, hks, hkr, ?_⟩
  have hcopy := copyMrs_noRecvBufA (σ := σ) hne hks hkr (some sb)
    (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength
  have hkc : (updK σ rcv (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs
      (msg_registers.take (unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength))))).kheap rcv =
      some (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs
        (msg_registers.take (unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength)))) := by
    rw [updK_kheap, Function.update_self]
  have htc : ∀ (τ : State Unit) (mi : MessageInfo), transferCaps (Z := Unit) mi caps ep rcv none τ =
      ({(⟨mi.miLength, 0, 0, mi.miLabel⟩, τ)}, False) := by
    intro τ mi
    unfold transferCaps
    rw [nd_bind_one (show getReceiveSlots (Z := Unit) rcv none τ = ({([], τ)}, False) from rfl), nd_pure_bind']
    rfl
  unfold doIpcTransfer
  rw [nd_bind_one (lookupIpcBuffer_eqA hkr true), nd_bind_one (threadGet_eq _ hks), hf]
  dsimp only
  rw [nd_bind_one (lookupIpcBuffer_eqA hks false)]
  unfold doNormalTransfer
  rw [nd_bind_one (getMessageInfo_eqA hks)]
  rw [hnb, hsb]
  simp only [↓reduceIte]
  rw [nd_bind_one hcl, nd_bind_one hcopy, nd_bind_one (htc _ _)]
  unfold setMessageInfo
  rw [nd_bind_one (asUser_setRegister_eq _ _ hkc)]
  rw [asUser_setRegister_eq (x := setReg (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs
      (msg_registers.take (unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength))) msg_info_register
      (messageInfoToData ⟨min (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength
        (natToLen ((msg_registers.take (unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength)).length +
          ([] : List Word).length)), 0, 0, (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLabel⟩)) _ _
    (by simp only [updK_kheap, Function.update_self])]
  simp only [updK, Function.update_idem]
  rfl

/-- The register transfers: a receiver without IPC buffer, whatever the sender's buffer and extra caps (`doIpcTransfer_regs_eq`,
`doIpcTransfer_regsLk_eq`: one and the same outcome). -/
def RegsPre (snd rcv : ObjRef) (grant : Bool) (σ : State Unit) : Prop :=
  TransferRegsPre snd rcv grant σ ∨ (grant = true ∧ TransferRegsLkPre snd rcv σ)

theorem doIpcTransfer_regs_all_reads_respects (aag : PASA L) (l : L) (snd rcv : ObjRef) (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (hsnd : aag.canRead snd) :
    ReadsRespects aag l (RegsPre snd rcv grant) (doIpcTransfer snd ep badge grant rcv : SMonad Unit Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (fun s => updK s rcv (xferObj snd rcv badge s)) (fun s hs => ?_)
    (fun s t hI hA _ _ => writeStep_equiv aag l rcv (xferObj snd rcv badge) (fun s => NonArch.tcb _)
      (fun s t hI hA hobs => ?_) s t hI hA)
  · have key : ∃ xs xr, s.kheap snd = some (.tcb xs) ∧ s.kheap rcv = some (.tcb xr) ∧
        doIpcTransfer (Z := Unit) snd ep badge grant rcv s = ({((), updK s rcv (.tcb (xferTcb xs xr badge)))}, False) := by
      rcases hs with hs | ⟨hg, hs⟩
      · exact doIpcTransfer_regs_eq ep badge grant hs
      · subst hg; exact doIpcTransfer_regsLk_eq ep badge hs
    obtain ⟨xs, xr, hks, hkr, he⟩ := key
    rw [he]
    have : xferObj snd rcv badge s = .tcb (xferTcb xs xr badge) := by
      unfold xferObj tcbOf; rw [hks, hkr]; rfl
    rw [this]
  · have e1 := kheap_eq_of_obs hI hA (Or.inl hsnd : aag.canRead snd ∨ aag.canAffect l snd)
    have e2 := kheap_eq_of_obs hI hA hobs
    unfold xferObj tcbOf
    rw [e1, e2]

/-! ### The whole `do_ipc_transfer`: one theorem for every `grant` and every sender fault -/

/-- The class of a transfer state, a function of the sender's and the receiver's TCBs: `0` a register transfer (receiver without IPC buffer),
`1` a buffered transfer without extra-cap lookup, `2` a buffered transfer with extra caps, `3` a fault transfer. -/
def xferCls (snd rcv : ObjRef) (grant : Bool) (s : State Unit) : Nat :=
  if (tcbD s snd).tcbFault ≠ none then 3
  else if ipcBufOfA true (tcbD s rcv) = none then 0
  else if grant = true ∧ ipcBufOfA false (tcbD s snd) ≠ none ∧
      unat (dataToMessageInfo ((tcbD s snd).tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps ≠ 0 then 2
  else 1

/-- The precondition of the transfer theorem: one case per class, each the precondition of its slice. -/
def TransferPre (aag : PASA L) (snd rcv : ObjRef) (grant : Bool) (s : State Unit) : Prop :=
  RegsPre snd rcv grant s ∨
  (PasRefined aag s ∧ BufPre snd rcv grant s ∧ BufRead aag snd rcv s) ∨
  (grant = true ∧ PasRefined aag s ∧ XPre snd rcv s ∧ BufRead aag snd rcv s ∧
    ∃ xs, s.kheap snd = some (.tcb xs) ∧ unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps ≠ 0) ∨
  FaultPre snd rcv s

/-- Every case has the sender's and the receiver's TCB, and fixes the class. -/
theorem TransferPre.cls (aag : PASA L) {snd rcv : ObjRef} {grant : Bool} {s : State Unit} (h : TransferPre aag snd rcv grant s) :
    ∃ xs xr, s.kheap snd = some (.tcb xs) ∧ s.kheap rcv = some (.tcb xr) ∧
      ((RegsPre snd rcv grant s ∧ xferCls snd rcv grant s = 0) ∨
       ((PasRefined aag s ∧ BufPre snd rcv grant s ∧ BufRead aag snd rcv s) ∧ xferCls snd rcv grant s = 1) ∨
       ((grant = true ∧ PasRefined aag s ∧ XPre snd rcv s ∧ BufRead aag snd rcv s ∧
          ∃ xs, s.kheap snd = some (.tcb xs) ∧ unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps ≠ 0) ∧
          xferCls snd rcv grant s = 2) ∨
       (FaultPre snd rcv s ∧ xferCls snd rcv grant s = 3)) := by
  rcases h with h | h | h | h
  · rcases h with h' | ⟨hg, h'⟩
    · obtain ⟨-, xs, xr, hks, hkr, hf, hnb, -⟩ := id h'
      refine ⟨xs, xr, hks, hkr, Or.inl ⟨Or.inl h', ?_⟩⟩
      simp [xferCls, tcbD_eq hks, tcbD_eq hkr, hf, hnb]
    · obtain ⟨-, xs, xr, sb, caps, hks, hkr, hf, hnb, -⟩ := id h'
      refine ⟨xs, xr, hks, hkr, Or.inl ⟨Or.inr ⟨hg, h'⟩, ?_⟩⟩
      simp [xferCls, tcbD_eq hks, tcbD_eq hkr, hf, hnb]
  · obtain ⟨-, ⟨-, xs, xr, rb, hks, hkr, hf, hrb, hcaps, -⟩, -⟩ := id h
    refine ⟨xs, xr, hks, hkr, Or.inr (Or.inl ⟨h, ?_⟩)⟩
    rcases hcaps with hc | hc | hc <;> simp [xferCls, tcbD_eq hks, tcbD_eq hkr, hf, hrb, hc]
  · obtain ⟨hg, -, ⟨-, xs, xr, rb, sb, hks, hkr, hf, hrb, hsb, -⟩, -, xs', hks', hnz⟩ := id h
    refine ⟨xs, xr, hks, hkr, Or.inr (Or.inr (Or.inl ⟨h, ?_⟩))⟩
    rw [hks] at hks'; obtain rfl := KernelObject.tcb.inj (Option.some.inj hks')
    simp [xferCls, tcbD_eq hks, tcbD_eq hkr, hf, hrb, hg, hsb, hnz]
  · obtain ⟨xs, xr, f, hks, hkr, hf, -⟩ := id h
    refine ⟨xs, xr, hks, hkr, Or.inr (Or.inr (Or.inr ⟨h, ?_⟩))⟩
    simp [xferCls, tcbD_eq hks, hf]

/-- **`reads_respects` of `do_ipc_transfer`: the one transfer theorem**, for every `grant` and every sender fault. Sender and receiver the subject's
own. Four cases, each a slice proved above, told apart by the sender's and receiver's TCBs (equal in two related runs): a register transfer
(`doIpcTransfer_regs_all_reads_respects`: a receiver without buffer; the extra-cap lookup, if any, runs and its result is dropped), a buffered transfer without extra caps (`doIpcTransfer_buf_reads_respects`), a buffered transfer with extra
caps, unwrapped or copied (`doIpcTransfer_all_reads_respects`), a fault transfer (`doIpcTransfer_fault_reads_respects`). -/
theorem doIpcTransfer_reads_respects (aag : PASA L) (l : L) (snd rcv : ObjRef) (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (hsndO : aag.objAbs snd = aag.subject) (hown : aag.objAbs rcv = aag.subject) :
    ReadsRespects aag l (TransferPre aag snd rcv grant) (doIpcTransfer snd ep badge grant rcv : SMonad Unit Unit) := by
  have hsnd : aag.canRead snd := canRead_of_owned hsndO
  have hrcv : aag.canRead rcv := canRead_of_owned hown
  have hR := doIpcTransfer_regs_all_reads_respects aag l snd rcv ep badge grant hsnd
  have hB := doIpcTransfer_buf_reads_respects (Z := Unit) aag l snd rcv ep badge grant hsnd hown
  have hF := doIpcTransfer_fault_reads_respects aag l snd rcv ep badge grant hsnd hrcv
  intro s t hI hA hs ht x hx y hy
  obtain ⟨xs, xr, hks, hkr, hcs⟩ := hs.cls aag
  obtain ⟨xs', xr', hks', hkr', hct⟩ := ht.cls aag
  have hxs : tcbD s snd = tcbD t snd := by
    have := kheap_eq_of_obs hI hA (Or.inl hsnd : aag.canRead snd ∨ aag.canAffect l snd)
    rw [tcbD_eq hks, tcbD_eq hks']
    rw [hks, hks'] at this
    exact KernelObject.tcb.inj (Option.some.inj this)
  have hxr : tcbD s rcv = tcbD t rcv := by
    have := kheap_eq_of_obs hI hA (Or.inl hrcv : aag.canRead rcv ∨ aag.canAffect l rcv)
    rw [tcbD_eq hkr, tcbD_eq hkr']
    rw [hkr, hkr'] at this
    exact KernelObject.tcb.inj (Option.some.inj this)
  have hc : xferCls snd rcv grant s = xferCls snd rcv grant t := by unfold xferCls; rw [hxs, hxr]
  rcases hcs with ⟨hs, c1⟩ | ⟨hs, c1⟩ | ⟨hs, c1⟩ | ⟨hs, c1⟩ <;> rcases hct with ⟨ht, c2⟩ | ⟨ht, c2⟩ | ⟨ht, c2⟩ | ⟨ht, c2⟩
  all_goals first
    | exact hR s t hI hA hs ht x hx y hy
    | exact hB s t hI hA hs ht x hx y hy
    | exact hF s t hI hA hs ht x hx y hy
    | (obtain ⟨hg, hs'⟩ := hs; obtain ⟨-, ht'⟩ := ht; subst hg
       exact doIpcTransfer_all_reads_respects aag l snd rcv ep badge hsndO hown s t hI hA
         ⟨hs'.1, hs'.2.1, hs'.2.2.1⟩ ⟨ht'.1, ht'.2.1, ht'.2.2.1⟩ x hx y hy)
    | (exfalso; omega)

end

end Fl4ProofsA64.P4
