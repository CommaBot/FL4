/-
P4 (DESIGN.md §9), confidentiality **C3a, the message transfer with a receive buffer** (l4v `do_ipc_transfer_reads_respects`, the
`copy_mrs` buffer words), no extra capabilities.

`doIpcTransfer snd ep badge grant rcv` for a sender without a fault, a receiver of the subject's label with an IPC buffer `rb`, the
sender's buffer `sb` (if any) readable by the subject, and no extra caps looked up: copies the message registers into the receiver's TCB,
the words `5 ..` through the buffers (`copyBufMemA`), writes the message info and the badge. One outcome (`doIpcTransfer_xferAD`); in two
related runs the sender's data (registers, message info, buffer words) is the same because the subject reads it, so the same TCB is
written and the same bytes are stored; the memory agrees on the readable addresses (`copyBufMemA_agree`) and on the addresses the observer
`l` reads.

Preconditions (`BufPre`, per run): as `doIpcTransfer_xferAD` and `copyMrs_bufsAD` (alignment of the buffer words, the receive buffer in a user
frame, one outcome of `getReceiveSlots` at the post-copy state, whose result is unused without extra caps). `BufRead` (per run): the
buffers do not wrap and are readable by the subject; `BufRead.of_state` derives it from `PasRefined`, the receiver being the subject's, the
sender readable, every TCB's buffer address aligned, no frame wrapping, and the receiver's frame base aligned (`hpal`, cap validity, the one
fact `PasRefined` cannot give; via `lookupIpcBuffer_recv_buf` and `lookupIpcBuffer_send_buf`). Hypotheses of the theorem: the receiver is
the subject's (`hown`), the sender readable (`hsnd`). **Note**: `bufStep_equiv` reads only the sender half of `BufRead` (the receiver's buffer words are written, not read); the receive half (aligned, not wrapping, readable; `hpal` `[P]`: the receiver's frame base is aligned, cap validity, not derivable from `PasRefined`, `CapWfA` or `IpcBufAlignA`) is used by `getReceiveSlots_one`, which turns "`getReceiveSlots` does not fail at the post-copy state" (`BufPre`) into one value.

Not covered: extra capabilities (`transferCaps` with slots), the fault transfer. One named premise: `hpal` `[P]` (above); no [J]/[W].
-/
import Fl4ProofsA64.P4.ConfInvGenLemmas
import Fl4ProofsA64.P4.ConfBufCopy
import Fl4ProofsA64.P4.ConfStep
import Fl4ProofsA64.P4.ConfIpcBufRead

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-! ### `setUmD` and the equivalences -/

theorem ReadsEquiv.setUm_agree {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) (um um' : Word → Word8)
    (hag : ∀ x, aag.canRead x → um x = um' x) : ReadsEquiv aag (setUmD s um) (setUmD t um') :=
  { h with
    states := fun d hd =>
      { (h.states d hd) with
        machine := ⟨fun x hx => hag x (by
          show SubjectReads aag.policy aag.subject (aag.objAbs x)
          have e : aag.objAbs x = d := hx
          rw [e]; exact hd), (h.states d hd).machine.2⟩ } }

theorem AffectsEquiv.setUm_agree {aag : PASA L} {l : L} {s t : State Z} (h : AffectsEquiv aag l s t) (um um' : Word → Word8)
    (hag : aag.canAffectLabel l → ∀ x, SubjectReads aag.policy l (aag.objAbs x) → um x = um' x) :
    AffectsEquiv aag l (setUmD s um) (setUmD t um') :=
  fun hc =>
    { (h hc) with machine := ⟨fun x hx => hag hc x hx, (h hc).machine.2⟩ }

/-! ### The transfer, as a function of the state -/

def nLen (xs : Tcb) : LengthType := (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength

def xcTcb (xs xr : Tcb) : Tcb := copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs (msg_registers.take (unat (nLen xs)))

/-- The state after `copy_mrs` (registers into the receiver's TCB, then the buffer words). -/
def copySt (σ : State Z) (rcv : ObjRef) (xs xr : Tcb) (rb : ObjRef) : State Z :=
  match ipcBufOfA false xs with
  | none => updK σ rcv (.tcb (xcTcb xs xr))
  | some sb => setUmD (updK σ rcv (.tcb (xcTcb xs xr))) (copyBufMemA σ.machineState.underlyingMemory sb rb (bufIdxA (nLen xs)))

def mrsOf (xs : Tcb) : Option ObjRef → LengthType
  | none => min (nLen xs) (natToLen ((msg_registers.take (unat (nLen xs))).length + ([] : List Word).length))
  | some _ => min (nLen xs) (natToLen ((msg_registers.take (unat (nLen xs))).length + ((bufIdxA (nLen xs)).map fun _ => ()).length))

def finalTcb (xs xr : Tcb) (badge : Badge) : Tcb :=
  setReg (setReg (xcTcb xs xr) msg_info_register (messageInfoToData
    ⟨mrsOf xs (ipcBufOfA false xs), 0, 0, (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLabel⟩))
    badge_register badge

def bufStep (σ : State Z) (rcv : ObjRef) (xs xr : Tcb) (rb : ObjRef) (badge : Badge) : State Z :=
  updK (copySt σ rcv xs xr rb) rcv (.tcb (finalTcb xs xr badge))

/-- The per-run precondition. -/
def BufPre (snd rcv : ObjRef) (grant : Bool) (σ : State Z) : Prop :=
  snd ≠ rcv ∧ ∃ xs xr rb, σ.kheap snd = some (.tcb xs) ∧ σ.kheap rcv = some (.tcb xr) ∧ xs.tcbFault = none ∧
    ipcBufOfA true xr = some rb ∧
    (grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∧
    (∀ sb, ipcBufOfA false xs = some sb → ∀ x ∈ bufIdxA (nLen xs),
      (bufAddr sb x).toNat % 8 = 0 ∧ (bufAddr rb x).toNat % 8 = 0 ∧ inUserFrame (bufAddr rb x) σ) ∧
    ¬ (getReceiveSlots (Z := Z) rcv (some rb) (copySt σ rcv xs xr rb)).2

theorem doIpcTransfer_buf_eq {σ : State Z} {snd rcv : ObjRef} (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    {xs xr : Tcb} {rb : ObjRef} (hne : snd ≠ rcv) (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr))
    (hf : xs.tcbFault = none) (hrb : ipcBufOfA true xr = some rb)
    (hcaps : grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
    (hbuf : ∀ sb, ipcBufOfA false xs = some sb → ∀ x ∈ bufIdxA (nLen xs),
      (bufAddr sb x).toNat % 8 = 0 ∧ (bufAddr rb x).toNat % 8 = 0 ∧ inUserFrame (bufAddr rb x) σ)
    {sl : List CslotPtr} (hsl : getReceiveSlots (Z := Z) rcv (some rb) (copySt σ rcv xs xr rb) =
      ({(sl, copySt σ rcv xs xr rb)}, False)) :
    doIpcTransfer (Z := Z) snd ep badge grant rcv σ = ({((), bufStep σ rcv xs xr rb badge)}, False) := by
  have hkc : (copySt σ rcv xs xr rb).kheap rcv = some (.tcb (xcTcb xs xr)) := by
    unfold copySt
    cases ipcBufOfA false xs <;> simp [setUmD, updK_kheap, Function.update_self]
  have hcopy : copyMrs (Z := Z) snd (ipcBufOfA false xs) rcv (ipcBufOfA true xr) (nLen xs) σ =
      ({(mrsOf xs (ipcBufOfA false xs), copySt σ rcv xs xr rb)}, False) := by
    rw [hrb]
    cases hsb : ipcBufOfA false xs with
    | none =>
      have := copyMrs_noSendBufAD (σ := σ) hne hks hkr (some rb) (nLen xs)
      unfold copySt mrsOf xcTcb
      rw [hsb]
      exact this
    | some sb =>
      have := copyMrs_bufsAD (σ := σ) hne hks hkr sb rb (nLen xs) (hbuf sb hsb)
      unfold copySt mrsOf xcTcb
      rw [hsb]
      exact this
  have := doIpcTransfer_xferAD (σ := σ) (snd := snd) (rcv := rcv) hks hkr hf ep badge grant hcaps hcopy hkc
    (fun rb' h => by rw [hrb] at h; cases h; exact ⟨sl, hsl⟩)
  rw [this]
  rfl

/-! ### `reads_respects` -/

/-- The buffers are readable by the subject and do not wrap (the receive buffer: `lookupIpcBuffer_recv_buf`; the sender's: see the header). -/
def BufRead {L : Type} (aag : PASA L) (snd rcv : ObjRef) (σ : State Z) : Prop :=
  ∀ xs xr rb, σ.kheap snd = some (.tcb xs) → σ.kheap rcv = some (.tcb xr) → ipcBufOfA true xr = some rb →
    (rb.toNat % 2 ^ msgAlignBits = 0 ∧ rb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ∀ a ∈ ptrRange rb msgAlignBits, aag.canRead a) ∧
    ∀ sb, ipcBufOfA false xs = some sb → sb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ∀ a ∈ ptrRange sb msgAlignBits, aag.canRead a

def tcbD (σ : State Z) (p : ObjRef) : Tcb := Option.getD (tcbOf σ p) default

theorem bufStep_equiv (aag : PASA L) (l : L) {s t : State Z} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (rcv : ObjRef) (xs xr : Tcb) (rb : ObjRef) (badge : Badge)
    (hsrd : ∀ sb, ipcBufOfA false xs = some sb → sb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ∀ a ∈ ptrRange sb msgAlignBits, aag.canRead a) :
    ReadsEquiv aag (bufStep s rcv xs xr rb badge) (bufStep t rcv xs xr rb badge) ∧
      AffectsEquiv aag l (bufStep s rcv xs xr rb badge) (bufStep t rcv xs xr rb badge) := by
  unfold bufStep copySt
  cases hsb : ipcBufOfA false xs with
  | none =>
    exact ⟨(hI.write_same rcv (NonArch.tcb _)).write_same rcv (NonArch.tcb _),
      (hA.write_same rcv (NonArch.tcb _)).write_same rcv (NonArch.tcb _)⟩
  | some sb =>
    obtain ⟨hnw, hrd⟩ := hsrd sb hsb
    have hwords : ∀ x ∈ bufIdxA (nLen xs), x < 128 := bufIdxA_lt (miLength_le _)
    have hB := hI.write_same rcv (NonArch.tcb (xcTcb xs xr))
    have hB' := hA.write_same rcv (NonArch.tcb (xcTcb xs xr))
    refine ⟨((hB.setUm_agree _ _ ?_).write_same rcv (NonArch.tcb _)), ?_⟩
    · intro x hx
      exact copyBufMemA_agree (R := fun y => aag.canRead y) sb rb (bufIdxA (nLen xs)) (fun y hy => mem_eq_of_obs hI hy)
        (fun y hy i hi => bufWord_readable hnw hrd (hwords y hy) hi) x hx
    · refine ((hB'.setUm_agree _ _ ?_).write_same rcv (NonArch.tcb _))
      intro hc x hx
      exact copyBufMemA_agree (R := fun y => aag.canRead y ∨ SubjectReads aag.policy l (aag.objAbs y)) sb rb (bufIdxA (nLen xs))
        (fun y hy => by
          rcases hy with hy | hy
          · exact mem_eq_of_obs hI hy
          · exact (hA hc).machine.1 y hy)
        (fun y hy i hi => Or.inl (bufWord_readable hnw hrd (hwords y hy) hi)) x (Or.inr hx)

theorem TcbPolEq.setReg' (x : Tcb) (r : Register) (v : Word) : TcbPolEq x (setReg x r v) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TcbPolEq.trans' {x y z : Tcb} (h1 : TcbPolEq x y) (h2 : TcbPolEq y z) : TcbPolEq x z :=
  ⟨h2.slots.trans h1.slots, h2.state.trans h1.state, h2.bound.trans h1.bound, h2.vcpu.trans h1.vcpu, h2.run.trans h1.run,
    h2.sc.trans h1.sc, h2.dom.trans h1.dom⟩

theorem TcbPolEq.copyRegs (vals : Register → Word) : ∀ (rs : List Register) (x : Tcb), TcbPolEq x (copyRegsTcbA x vals rs)
  | [], x => TcbPolEq.refl x
  | r :: rs, x => (TcbPolEq.setReg' x r (vals r)).trans' (TcbPolEq.copyRegs vals rs _)

/-- The post-copy state is `PasRefined`: the copy changes a TCB's registers and the memory only. -/
theorem PasRefined.of_copySt {aag : PASA L} {σ : State Z} (hp : PasRefined aag σ) {rcv : ObjRef} {xs xr : Tcb} {rb : ObjRef}
    (hkr : σ.kheap rcv = some (.tcb xr)) : PasRefined aag (copySt σ rcv xs xr rb) := by
  have h1 : PasRefined aag (updK σ rcv (.tcb (xcTcb xs xr))) :=
    PasRefined.of_tcbPol hp hkr (TcbPolEq.sub (TcbPolEq.copyRegs _ _ xr))
  unfold copySt
  cases ipcBufOfA false xs with
  | none => exact h1
  | some sb => exact PasRefined.of_sameHeap h1 rfl rfl rfl (fun s s' h => CdtEdgeOk.old h1 h rfl rfl)

/-- **`reads_respects` of the transfer with a receive buffer** (no extra capabilities). `hsnd`: the sender is readable; `hown`: the
receiver is the subject's own. -/
theorem doIpcTransfer_buf_reads_respects (aag : PASA L) (l : L) (snd rcv : ObjRef) (ep : Option ObjRef) (badge : Badge)
    (grant : Bool) (hsnd : aag.canRead snd) (hown : aag.objAbs rcv = aag.subject) :
    ReadsRespects aag l (fun s => PasRefined aag s ∧ BufPre snd rcv grant s ∧ BufRead aag snd rcv s)
      (doIpcTransfer snd ep badge grant rcv : SMonad Z Unit) := by
  have hrcv : aag.canRead rcv := canRead_of_owned hown
  refine ReadsRespects.of_outcome_unit aag l
    (fun s => bufStep s rcv (tcbD s snd) (tcbD s rcv) (Option.getD (ipcBufOfA true (tcbD s rcv)) 0) badge) (fun s hs => ?_)
    (fun s t hI hA hs ht => ?_)
  · obtain ⟨hp, ⟨hne, xs, xr, rb, hks, hkr, hf, hrb, hcaps, hbuf, hnf⟩, hrd⟩ := hs
    obtain ⟨hal', hnw', hrd'⟩ := (hrd xs xr rb hks hkr hrb).1
    obtain ⟨sl, hsl⟩ := getReceiveSlots_one aag l (hp.of_copySt hkr) hown hal' hnw' hrd' hnf
    have e1 : tcbD s snd = xs := by unfold tcbD tcbOf; rw [hks]; rfl
    have e2 : tcbD s rcv = xr := by unfold tcbD tcbOf; rw [hkr]; rfl
    rw [e1, e2, hrb]
    simp only [Option.getD_some]
    rw [doIpcTransfer_buf_eq ep badge grant hne hks hkr hf hrb hcaps hbuf hsl]
  · obtain ⟨-, ⟨hne, xs, xr, rb, hks, hkr, hf, hrb, hcaps, hbuf, hnf⟩, hrd⟩ := hs
    obtain ⟨-, ⟨hne', xs', xr', rb', hks', hkr', hf', hrb', hcaps', hbuf', hnf'⟩, hrd'⟩ := ht
    have ex : xs' = xs := by
      have := kheap_eq_of_obs hI hA (Or.inl hsnd : aag.canRead snd ∨ aag.canAffect l snd)
      rw [hks, hks'] at this
      exact (KernelObject.tcb.inj (Option.some.inj this)).symm
    have er : xr' = xr := by
      have := kheap_eq_of_obs hI hA (Or.inl hrcv : aag.canRead rcv ∨ aag.canAffect l rcv)
      rw [hkr, hkr'] at this
      exact (KernelObject.tcb.inj (Option.some.inj this)).symm
    subst ex er
    have erb : rb' = rb := by rw [hrb] at hrb'; exact (Option.some.inj hrb').symm
    subst erb
    have e1 : tcbD s snd = xs' := by unfold tcbD tcbOf; rw [hks]; rfl
    have e2 : tcbD s rcv = xr' := by unfold tcbD tcbOf; rw [hkr]; rfl
    have e1' : tcbD t snd = xs' := by unfold tcbD tcbOf; rw [hks']; rfl
    have e2' : tcbD t rcv = xr' := by unfold tcbD tcbOf; rw [hkr']; rfl
    rw [e1, e2, e1', e2', hrb]
    simp only [Option.getD_some]
    exact bufStep_equiv aag l hI hA rcv xs' xr' rb' badge ((hrd xs' xr' rb' hks hkr hrb).2)

/-- `BufRead` from the state: the receiver is the subject's, the sender readable, every TCB's buffer address aligned (`IpcBufAlignA`),
no frame wraps, and the receiver's frame base is aligned (`hpal`, cap validity). -/
theorem BufRead.of_state {aag : PASA L} {snd rcv : ObjRef} {σ : State Z} (hp : PasRefined aag σ) (hown : aag.objAbs rcv = aag.subject)
    (hsnd : aag.canRead snd)
    (hal : ∀ t x, σ.kheap t = some (.tcb x) → x.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0)
    (hnw : ∀ t x p R sz dev md, σ.kheap t = some (.tcb x) → x.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
      p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)
    (hpal : ∀ x p R sz dev md, σ.kheap rcv = some (.tcb x) → x.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
      p.toNat % 2 ^ msgAlignBits = 0) :
    BufRead aag snd rcv σ := by
  intro xs xr rb hks hkr hrb
  refine ⟨?_, fun sb hsb => ?_⟩
  · have h : ((some rb : Option ObjRef), σ) ∈ ((lookupIpcBuffer true rcv : SMonad Z (Option ObjRef)) σ).1 := by
      rw [lookupIpcBuffer_eqAD hkr true, hrb]; rfl
    obtain ⟨hal', hnw', hrd⟩ := lookupIpcBuffer_recv_buf hp hown h hkr (hal _ _ hkr) (fun p R sz dev md => hnw _ _ p R sz dev md hkr)
      (fun p R sz dev md => hpal _ p R sz dev md hkr) rb rfl
    exact ⟨hal', hnw', hrd⟩
  · have h : ((some sb : Option ObjRef), σ) ∈ ((lookupIpcBuffer false snd : SMonad Z (Option ObjRef)) σ).1 := by
      rw [lookupIpcBuffer_eqAD hks false, hsb]; rfl
    exact lookupIpcBuffer_send_buf hp hsnd h hks (hal _ _ hks) (fun p R sz dev md => hnw _ _ p R sz dev md hks) sb rfl

end

end Fl4ProofsA64.P4
