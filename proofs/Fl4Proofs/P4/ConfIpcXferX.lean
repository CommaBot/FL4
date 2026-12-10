/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1b, I2: `doIpcTransfer` respects the equivalence** (l4v `do_ipc_transfer_reads_respects`;
port of the A64 `ConfStep`, `ConfTransfer`, `ConfTransferBuf`), for a sender without fault and without extra caps: registers only
(`xix_RegsPre`), or with a receive buffer (`xix_BufPre`, `xix_BufRead`).
[S] `xix_BufPre` asks the receive-slot lookup to have one outcome that keeps the state (the slots are unused without caps); it
goes away with the lookup line. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcBufX
import Fl4Proofs.P4.ConfIpcEvalX1
import Fl4Proofs.P4.ConfBaseX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- `ReadsRespectsX` of a computation with one outcome `((), step s)` under `P`. -/
theorem xix_rr_of_step {aag : PASX L} {l : L} {P : State DetExt → Prop} {f : NonDet (State DetExt) Unit}
    (step : State DetExt → State DetExt) (hout : ∀ s, P s → (f s).1 = {((), step s)})
    (hstep : ∀ s t, ReadsEquivX aag s t → AffectsEquivX aag l s t → P s → P t →
      ReadsEquivX aag (step s) (step t) ∧ AffectsEquivX aag l (step s) (step t)) : ReadsRespectsX aag l P f := by
  intro s t hI hA hs ht x hx y hy
  rw [hout s hs] at hx
  rw [hout t ht] at hy
  have hx' := Set.mem_singleton_iff.mp hx
  have hy' := Set.mem_singleton_iff.mp hy
  subst hx' hy'
  exact ⟨rfl, hstep s t hI hA hs ht⟩

theorem xix_kheap_eq {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {p : ObjRef} (hp : aag.canRead p ∨ aag.canAffect l p) : s.kheap p = t.kheap p := by
  rcases hp with h | h
  · exact (hI.states _ h).kheap p rfl
  · exact (hA h.1).kheap p h.2

theorem xix_mem_eq {aag : PASX L} {s t : State DetExt} (hI : ReadsEquivX aag s t) {x : ObjRef} (h : aag.canRead x) :
    s.machineState.underlyingMemory x = t.machineState.underlyingMemory x := (hI.states _ h).machine.1 x rfl

theorem xix_canRead_of_owned {aag : PASX L} {p : ObjRef} (h : aag.objAbs p = aag.subject) : aag.canRead p := by
  show SubjectReads aag.policy aag.subject (aag.objAbs p)
  rw [h]; exact SubjectReads.lrefl

/-- Both runs write at `p` the object `obj` picks from the state; `obj` agrees when `p` is observed. -/
theorem xix_write_step {aag : PASX L} {l : L} {p : ObjRef} (obj : State DetExt → KernelObject) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (hs : NonArchObj (obj s)) (ht : NonArchObj (obj t))
    (hobs : aag.canRead p ∨ aag.canAffect l p → obj s = obj t) :
    ReadsEquivX aag (updK s p (obj s)) (updK t p (obj t)) ∧ AffectsEquivX aag l (updK s p (obj s)) (updK t p (obj t)) :=
  ⟨xcb_reads_write hI hs ht fun h => hobs (Or.inl h), xcb_affects_write hA hs ht fun h => hobs (Or.inr h)⟩

/-! ### Registers only -/

/-- Different TCBs, a sender without fault, a receiver without IPC buffer, no extra caps. -/
def xix_RegsPre (snd rcv : ObjRef) (grant : Bool) (σ : State DetExt) : Prop :=
  snd ≠ rcv ∧ ∃ xs xr, σ.kheap snd = some (.tcb xs) ∧ σ.kheap rcv = some (.tcb xr) ∧ xs.tcbFault = none ∧
    ipcBufOf true xr = none ∧
    (grant = false ∨ ipcBufOf false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)

theorem xix_regs_eq {σ : State DetExt} {snd rcv : ObjRef} (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (h : xix_RegsPre snd rcv grant σ) :
    ∃ xs xr, σ.kheap snd = some (.tcb xs) ∧ σ.kheap rcv = some (.tcb xr) ∧
      doIpcTransfer (Z := DetExt) snd ep badge grant rcv σ = ({((), updK σ rcv (.tcb (xferTcb xr xs badge)))}, False) := by
  obtain ⟨hne, xs, xr, hks, hkr, hf, hnb, hcaps⟩ := h
  refine ⟨xs, xr, hks, hkr, ?_⟩
  have hcopy := copyMrs_noRecvBuf (Z := DetExt) (σ := σ) hne hks hkr (ipcBufOf false xs)
    (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength
  rw [xie_doIpcTransfer hks hkr hf ep badge grant hcaps (by rw [hnb]; exact hcopy)
    (by rw [updK_kheap, Function.update_self]) (fun rb h => by rw [hnb] at h; cases h)]
  simp only [updK, Function.update_idem]
  rfl

/-- The TCB at `p`, or the default. -/
def xix_tcbD (σ : State DetExt) (p : ObjRef) : Tcb := Option.getD (tcbOf σ p) (defaultTcb 0)

theorem xix_tcbD_eq {σ : State DetExt} {p : ObjRef} {x : Tcb} (h : σ.kheap p = some (.tcb x)) : xix_tcbD σ p = x := by
  unfold xix_tcbD tcbOf; rw [h]; rfl

/-- The TCB at an observed address is the same in the two runs. -/
theorem xix_tcb_eq {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {p : ObjRef} (hp : aag.canRead p ∨ aag.canAffect l p) {x y : Tcb} (hx : s.kheap p = some (.tcb x))
    (hy : t.kheap p = some (.tcb y)) : x = y := by
  have := xix_kheap_eq hI hA hp
  rw [hx, hy] at this
  exact KernelObject.tcb.inj (Option.some.inj this)

/-- **The register transfer respects the equivalence**; the sender is readable. -/
theorem xix_rr_regs (aag : PASX L) (l : L) (snd rcv : ObjRef) (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (hsnd : aag.canRead snd) :
    ReadsRespectsX aag l (xix_RegsPre snd rcv grant) (doIpcTransfer snd ep badge grant rcv : SMonad DetExt Unit) := by
  refine xix_rr_of_step (fun s => updK s rcv (.tcb (xferTcb (xix_tcbD s rcv) (xix_tcbD s snd) badge))) (fun s hs => ?_)
    (fun s t hI hA hs ht => ?_)
  · obtain ⟨xs, xr, hks, hkr, he⟩ := xix_regs_eq ep badge grant hs
    rw [he, xix_tcbD_eq hks, xix_tcbD_eq hkr]
  · obtain ⟨-, xs, xr, hks, hkr, -⟩ := hs
    obtain ⟨-, ys, yr, gks, gkr, -⟩ := ht
    refine xix_write_step (fun s => .tcb (xferTcb (xix_tcbD s rcv) (xix_tcbD s snd) badge)) hI hA trivial trivial fun hobs => ?_
    have es := xix_tcb_eq hI hA (Or.inl hsnd) hks gks
    have er := xix_tcb_eq hI hA hobs hkr gkr
    show KernelObject.tcb _ = KernelObject.tcb _
    rw [xix_tcbD_eq hks, xix_tcbD_eq hkr, xix_tcbD_eq gks, xix_tcbD_eq gkr, es, er]

/-! ### With a receive buffer -/

def xix_nLen (xs : Tcb) : LengthType := (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength

def xix_xcTcb (xs xr : Tcb) : Tcb := copyRegsTcb xr xs.tcbArch.tcbContext.userRegs (msg_registers.take (unat (xix_nLen xs)))

/-- The state after `copyMrs`: the registers into the receiver's TCB, then the buffer words. -/
def xix_copySt (σ : State DetExt) (rcv : ObjRef) (xs xr : Tcb) (rb : ObjRef) : State DetExt :=
  match ipcBufOf false xs with
  | none => updK σ rcv (.tcb (xix_xcTcb xs xr))
  | some sb => setUm (updK σ rcv (.tcb (xix_xcTcb xs xr))) (copyBufMem σ.machineState.underlyingMemory sb rb (bufIdx (xix_nLen xs)))

def xix_mrsOf (xs : Tcb) : Option ObjRef → LengthType
  | none => min (xix_nLen xs) (natToLen ((msg_registers.take (unat (xix_nLen xs))).length + ([] : List Word).length))
  | some _ => min (xix_nLen xs)
      (natToLen ((msg_registers.take (unat (xix_nLen xs))).length + ((bufIdx (xix_nLen xs)).map fun _ => ()).length))

def xix_finalTcb (xs xr : Tcb) (badge : Badge) : Tcb :=
  setReg (setReg (xix_xcTcb xs xr) msg_info_register (messageInfoToData
    ⟨xix_mrsOf xs (ipcBufOf false xs), 0, 0, (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLabel⟩))
    badge_register badge

def xix_bufStep (σ : State DetExt) (rcv : ObjRef) (xs xr : Tcb) (rb : ObjRef) (badge : Badge) : State DetExt :=
  updK (xix_copySt σ rcv xs xr rb) rcv (.tcb (xix_finalTcb xs xr badge))

/-- The per-run precondition; the last conjunct is the [S] receive-slot lookup. -/
def xix_BufPre (snd rcv : ObjRef) (grant : Bool) (σ : State DetExt) : Prop :=
  snd ≠ rcv ∧ ∃ xs xr rb, σ.kheap snd = some (.tcb xs) ∧ σ.kheap rcv = some (.tcb xr) ∧ xs.tcbFault = none ∧
    ipcBufOf true xr = some rb ∧
    (grant = false ∨ ipcBufOf false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∧
    (∀ sb, ipcBufOf false xs = some sb → ∀ x ∈ bufIdx (xix_nLen xs),
      (bufAddr sb x).toNat % 8 = 0 ∧ (bufAddr rb x).toNat % 8 = 0 ∧ inUserFrame (bufAddr rb x) σ) ∧
    ∃ sl, getReceiveSlots (Z := DetExt) rcv (some rb) (xix_copySt σ rcv xs xr rb) = ({(sl, xix_copySt σ rcv xs xr rb)}, False)

theorem xix_buf_eq {σ : State DetExt} {snd rcv : ObjRef} (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (h : xix_BufPre snd rcv grant σ) :
    ∃ xs xr rb, σ.kheap snd = some (.tcb xs) ∧ σ.kheap rcv = some (.tcb xr) ∧ ipcBufOf true xr = some rb ∧
      doIpcTransfer (Z := DetExt) snd ep badge grant rcv σ = ({((), xix_bufStep σ rcv xs xr rb badge)}, False) := by
  obtain ⟨hne, xs, xr, rb, hks, hkr, hf, hrb, hcaps, hbuf, sl, hsl⟩ := h
  refine ⟨xs, xr, rb, hks, hkr, hrb, ?_⟩
  have hkc : (xix_copySt σ rcv xs xr rb).kheap rcv = some (.tcb (xix_xcTcb xs xr)) := by
    unfold xix_copySt
    cases ipcBufOf false xs <;> simp [setUm, updK_kheap, Function.update_self]
  have hcopy : copyMrs (Z := DetExt) snd (ipcBufOf false xs) rcv (ipcBufOf true xr) (xix_nLen xs) σ =
      ({(xix_mrsOf xs (ipcBufOf false xs), xix_copySt σ rcv xs xr rb)}, False) := by
    rw [hrb]
    cases hsb : ipcBufOf false xs with
    | none =>
      unfold xix_copySt xix_mrsOf xix_xcTcb
      rw [hsb]
      exact copyMrs_noSendBuf (Z := DetExt) (σ := σ) hne hks hkr (some rb) (xix_nLen xs)
    | some sb =>
      unfold xix_copySt xix_mrsOf xix_xcTcb
      rw [hsb]
      exact copyMrs_bufs (Z := DetExt) (σ := σ) hne hks hkr sb rb (xix_nLen xs) (hbuf sb hsb)
  rw [xie_doIpcTransfer hks hkr hf ep badge grant hcaps hcopy hkc
    (fun rb' h => by rw [hrb] at h; cases h; exact ⟨sl, hsl⟩)]
  rfl

theorem xix_reads_setUm {aag : PASX L} {s t : State DetExt} (h : ReadsEquivX aag s t) (um um' : Word → Word8)
    (hag : ∀ x, aag.canRead x → um x = um' x) : ReadsEquivX aag (setUm s um) (setUm t um') :=
  { h with
    states := fun d hd =>
      { (h.states d hd) with
        machine := ⟨fun x hx => hag x (by
          show SubjectReads aag.policy aag.subject (aag.objAbs x)
          have e : aag.objAbs x = d := hx
          rw [e]; exact hd), (h.states d hd).machine.2⟩ } }

theorem xix_affects_setUm {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t) (um um' : Word → Word8)
    (hag : aag.canAffectLabel l → ∀ x, SubjectReads aag.policy l (aag.objAbs x) → um x = um' x) :
    AffectsEquivX aag l (setUm s um) (setUm t um') :=
  fun hc => { (h hc) with machine := ⟨fun x hx => hag hc x hx, (h hc).machine.2⟩ }

/-- Both buffers do not wrap and are readable by the subject. -/
def xix_BufRead (aag : PASX L) (snd rcv : ObjRef) (σ : State DetExt) : Prop :=
  ∀ xs xr rb, σ.kheap snd = some (.tcb xs) → σ.kheap rcv = some (.tcb xr) → ipcBufOf true xr = some rb →
    ∀ sb, ipcBufOf false xs = some sb → sb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ∀ a ∈ ptrRange sb msgAlignBits, aag.canRead a

theorem xix_bufStep_equiv {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (rcv : ObjRef) (xs xr : Tcb) (rb : ObjRef) (badge : Badge)
    (hsrd : ∀ sb, ipcBufOf false xs = some sb → sb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ∀ a ∈ ptrRange sb msgAlignBits, aag.canRead a) :
    ReadsEquivX aag (xix_bufStep s rcv xs xr rb badge) (xix_bufStep t rcv xs xr rb badge) ∧
      AffectsEquivX aag l (xix_bufStep s rcv xs xr rb badge) (xix_bufStep t rcv xs xr rb badge) := by
  have w : ∀ {a b : State DetExt} (x : Tcb), ReadsEquivX aag a b → AffectsEquivX aag l a b →
      ReadsEquivX aag (updK a rcv (.tcb x)) (updK b rcv (.tcb x)) ∧
        AffectsEquivX aag l (updK a rcv (.tcb x)) (updK b rcv (.tcb x)) :=
    fun x hi ha => xix_write_step (fun _ => .tcb x) hi ha trivial trivial fun _ => rfl
  unfold xix_bufStep xix_copySt
  cases hsb : ipcBufOf false xs with
  | none =>
    obtain ⟨a, b⟩ := w (xix_xcTcb xs xr) hI hA
    exact w _ a b
  | some sb =>
    obtain ⟨hnw, hrd⟩ := hsrd sb hsb
    have hwords : ∀ x ∈ bufIdx (xix_nLen xs), x < 128 := xib_bufIdx_lt (xib_miLength_le _)
    obtain ⟨a, b⟩ := w (xix_xcTcb xs xr) hI hA
    refine w _ (xix_reads_setUm a _ _ fun x hx => ?_) (xix_affects_setUm b _ _ fun hc x hx => ?_)
    · exact xib_copyBufMem_agree (R := fun y => aag.canRead y) sb rb (bufIdx (xix_nLen xs)) (fun y hy => xix_mem_eq hI hy)
        (fun y hy i hi => xib_bufWord_readable hnw hrd (hwords y hy) hi) x hx
    · exact xib_copyBufMem_agree (R := fun y => aag.canRead y ∨ SubjectReads aag.policy l (aag.objAbs y)) sb rb
        (bufIdx (xix_nLen xs))
        (fun y hy => by
          rcases hy with hy | hy
          · exact xix_mem_eq hI hy
          · exact (hA hc).machine.1 y hy)
        (fun y hy i hi => Or.inl (xib_bufWord_readable hnw hrd (hwords y hy) hi)) x (Or.inr hx)

/-- **The transfer with a receive buffer respects the equivalence**; the sender is readable, the receiver the subject's own. -/
theorem xix_rr_buf (aag : PASX L) (l : L) (snd rcv : ObjRef) (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (hsnd : aag.canRead snd) (hown : aag.objAbs rcv = aag.subject) :
    ReadsRespectsX aag l (fun s => xix_BufPre snd rcv grant s ∧ xix_BufRead aag snd rcv s)
      (doIpcTransfer snd ep badge grant rcv : SMonad DetExt Unit) := by
  refine xix_rr_of_step
    (fun s => xix_bufStep s rcv (xix_tcbD s snd) (xix_tcbD s rcv) (Option.getD (ipcBufOf true (xix_tcbD s rcv)) 0) badge)
    (fun s hs => ?_) (fun s t hI hA hs ht => ?_)
  · obtain ⟨xs, xr, rb, hks, hkr, hrb, he⟩ := xix_buf_eq ep badge grant hs.1
    rw [he, xix_tcbD_eq hks, xix_tcbD_eq hkr, hrb]
    rfl
  · obtain ⟨⟨-, xs, xr, rb, hks, hkr, -, hrb, -⟩, hrd⟩ := hs
    obtain ⟨⟨-, ys, yr, rb', gks, gkr, -⟩, -⟩ := ht
    have es := xix_tcb_eq hI hA (Or.inl hsnd) hks gks
    have er := xix_tcb_eq hI hA (Or.inl (xix_canRead_of_owned hown)) hkr gkr
    rw [xix_tcbD_eq hks, xix_tcbD_eq hkr, xix_tcbD_eq gks, xix_tcbD_eq gkr, ← es, ← er, hrb]
    exact xix_bufStep_equiv hI hA rcv xs xr rb badge (hrd xs xr rb hks hkr hrb)

/-- `xix_BufRead` from the state: the sender is readable, its buffer address aligned and its buffer frame does not wrap. -/
theorem xix_BufRead_of_state {aag : PASX L} {snd rcv : ObjRef} {σ : State DetExt} (hp : PasRefined aag σ) (hsnd : aag.canRead snd)
    (hal : ∀ x, σ.kheap snd = some (.tcb x) → x.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0)
    (hnw : ∀ x dev p R mt sz md, σ.kheap snd = some (.tcb x) → x.tcbIpcframe = .archObjectCap (.pageCap dev p R mt sz md) →
      p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64) : xix_BufRead aag snd rcv σ := by
  intro xs _ _ hks _ _ sb hsb
  have h : ((some sb : Option ObjRef), σ) ∈ ((lookupIpcBuffer false snd : SMonad DetExt (Option ObjRef)) σ).1 := by
    rw [lookupIpcBuffer_eq hks false, hsb]; rfl
  obtain ⟨-, hr⟩ := xib_lookup_read false hp h hks (hal _ hks) (fun dev p R mt sz md => hnw _ dev p R mt sz md hks)
  obtain ⟨hnw', -, hrd⟩ := hr sb rfl
  exact ⟨hnw', xib_buf_canRead hsnd hrd⟩

end

end Fl4Proofs.P4
