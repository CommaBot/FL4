/-
P4 (DESIGN.md §9), confidentiality **C3x-A, the transfer with extra caps that are all unwrapped** (l4v `do_ipc_transfer`, `grant = true`).

`doIpcTransfer snd ep badge true rcv` for a sender without a fault, both IPC buffers present, and extra caps `caps` all of which are
endpoint caps to the message's own endpoint (unwrapped into badge words; `transferCapsLoop`'s unwrap branch, `loop_unwrap_eq`): one outcome,
`extraStep`: the registers and buffer words copied as in `bufStep`, then the badge words stored in the receiver's buffer, the message info
recording the number of extra caps and which were unwrapped.

The caps come from `lookupExtraCaps` (read-only, deterministic: `lookupExtraCaps_sim`); `ExtraPre` gives them as the one outcome of the
lookup in each run. Not covered: a cap that is copied (`deriveCap` + `capInsert`, C3x-B).

No [J]/[P]/[W] premises beyond the facts of `BufPre`/`BufRead`.
-/
import Fl4ProofsA64.P4.ConfInvGenLemmas
import Fl4ProofsA64.P4.ConfExtraLoop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- The state after `do_ipc_transfer` with unwrapped extra caps. -/
def extraStep (σ : State Z) (rcv : ObjRef) (xs xr : Tcb) (rb sb : ObjRef) (caps : List (Cap × CslotPtr)) (badge : Badge) :
    State Z :=
  updK (setUmD (copySt σ rcv xs xr rb) (badgeMem (copySt σ rcv xs xr rb).machineState.underlyingMemory rb 0 caps)) rcv
    (.tcb (setReg (setReg (xcTcb xs xr) msg_info_register (messageInfoToData
      ⟨mrsOf xs (some sb), (miLoop 0 caps ⟨nLen xs, 0, 0, (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLabel⟩).miExtraCaps,
        (miLoop 0 caps ⟨nLen xs, 0, 0, (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLabel⟩).miCapsUnwrapped,
        (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLabel⟩)) badge_register badge))

theorem doIpcTransfer_extra_eq {σ : State Z} {snd rcv : ObjRef} (ep : Option ObjRef) (badge : Badge)
    {xs xr : Tcb} {rb sb : ObjRef} {caps : List (Cap × CslotPtr)} {sl : List CslotPtr}
    (hne : snd ≠ rcv) (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr)) (hf : xs.tcbFault = none)
    (hrb : ipcBufOfA true xr = some rb) (hsb : ipcBufOfA false xs = some sb)
    (hbuf : ∀ x ∈ bufIdxA (nLen xs), (bufAddr sb x).toNat % 8 = 0 ∧ (bufAddr rb x).toNat % 8 = 0 ∧ inUserFrame (bufAddr rb x) σ)
    (hcl : Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Z) snd (some sb) (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)))
      (fun _ => pure []) σ = ({(caps, σ)}, False))
    (hun : ∀ c ∈ caps, isEpCap c.1 ∧ ep = some (objRefOf c.1))
    (hbw : ∀ i, i < caps.length → (bufAddr rb (bufferCptrIndex + 0 + i)).toNat % 8 = 0 ∧
      inUserFrame (bufAddr rb (bufferCptrIndex + 0 + i)) σ)
    (hsl : getReceiveSlots (Z := Z) rcv (some rb) (copySt σ rcv xs xr rb) = ({(sl, copySt σ rcv xs xr rb)}, False)) :
    doIpcTransfer (Z := Z) snd ep badge true rcv σ = ({((), extraStep σ rcv xs xr rb sb caps badge)}, False) := by
  have hkc : (copySt σ rcv xs xr rb).kheap rcv = some (.tcb (xcTcb xs xr)) := by
    unfold copySt
    rw [hsb]
    simp [setUmD, updK_kheap, Function.update_self]
  have hcopy : copyMrs (Z := Z) snd (some sb) rcv (some rb) (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength σ =
      ({(mrsOf xs (some sb), copySt σ rcv xs xr rb)}, False) := by
    have := copyMrs_bufsAD (σ := σ) hne hks hkr sb rb (nLen xs) (fun x hx => by
      obtain ⟨a1, a2, a3⟩ := hbuf x hx
      exact ⟨a1, a2, a3⟩)
    unfold copySt mrsOf xcTcb
    rw [hsb]
    exact this
  have hbw' : ∀ i, i < caps.length → (bufAddr rb (bufferCptrIndex + 0 + i)).toNat % 8 = 0 ∧
      inUserFrame (bufAddr rb (bufferCptrIndex + 0 + i)) (copySt σ rcv xs xr rb) := by
    intro i hi
    obtain ⟨a1, a2⟩ := hbw i hi
    refine ⟨a1, ?_⟩
    unfold copySt
    rw [hsb]
    exact inUserFrame_updKD hkr (fun _ h => by cases h) _ a2
  have htc : transferCaps (Z := Z) (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)) caps ep rcv (some rb)
      (copySt σ rcv xs xr rb) =
      ({(miLoop 0 caps ⟨nLen xs, 0, 0, (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLabel⟩,
        setUmD (copySt σ rcv xs xr rb) (badgeMem (copySt σ rcv xs xr rb).machineState.underlyingMemory rb 0 caps))}, False) := by
    unfold transferCaps
    rw [nd_bind_one hsl, nd_pure_bind']
    exact loop_unwrap_eq ep rb caps 0 sl _ _ hun hbw'
  unfold doIpcTransfer
  rw [nd_bind_one (lookupIpcBuffer_eqAD hkr true), nd_bind_one (threadGet_eq _ hks), hf]
  dsimp only
  rw [nd_bind_one (lookupIpcBuffer_eqAD hks false)]
  unfold doNormalTransfer
  rw [nd_bind_one (getMessageInfo_eqAD hks)]
  rw [hsb, hrb]
  simp only [↓reduceIte]
  rw [nd_bind_one hcl, nd_bind_one hcopy, nd_bind_one htc]
  unfold setMessageInfo
  have hkc2 : (setUmD (copySt σ rcv xs xr rb) (badgeMem (copySt σ rcv xs xr rb).machineState.underlyingMemory rb 0 caps)).kheap rcv =
      some (.tcb (xcTcb xs xr)) := hkc
  rw [nd_bind_one (asUser_setRegister_eq _ _ hkc2)]
  rw [asUser_setRegister_eq (x := setReg (xcTcb xs xr) msg_info_register (messageInfoToData
      ⟨mrsOf xs (some sb), (miLoop 0 caps ⟨nLen xs, 0, 0, (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLabel⟩).miExtraCaps,
        (miLoop 0 caps ⟨nLen xs, 0, 0, (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLabel⟩).miCapsUnwrapped,
        (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLabel⟩)) _ _
    (by simp only [updK_kheap, Function.update_self])]
  simp only [updK, Function.update_idem]
  rfl

/-! ### `reads_respects` -/

/-- The state after `copy_mrs` is equivalent in two related runs (the part of `bufStep_equiv` before the last TCB write). -/
theorem copySt_equiv (aag : PASA L) (l : L) {s t : State Z} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (rcv : ObjRef) (xs xr : Tcb) (rb sb : ObjRef) (hsb : ipcBufOfA false xs = some sb)
    (hsrd : sb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ∀ a ∈ ptrRange sb msgAlignBits, aag.canRead a) :
    ReadsEquiv aag (copySt s rcv xs xr rb) (copySt t rcv xs xr rb) ∧ AffectsEquiv aag l (copySt s rcv xs xr rb) (copySt t rcv xs xr rb) := by
  unfold copySt
  rw [hsb]
  obtain ⟨hnw, hrd⟩ := hsrd
  have hwords : ∀ x ∈ bufIdxA (nLen xs), x < 128 := bufIdxA_lt (miLength_le _)
  have hB := hI.write_same rcv (NonArch.tcb (xcTcb xs xr))
  have hB' := hA.write_same rcv (NonArch.tcb (xcTcb xs xr))
  refine ⟨hB.setUm_agree _ _ ?_, hB'.setUm_agree _ _ ?_⟩
  · intro x hx
    exact copyBufMemA_agree (R := fun y => aag.canRead y) sb rb (bufIdxA (nLen xs)) (fun y hy => mem_eq_of_obs hI hy)
      (fun y hy i hi => bufWord_readable hnw hrd (hwords y hy) hi) x hx
  · intro hc x hx
    exact copyBufMemA_agree (R := fun y => aag.canRead y ∨ SubjectReads aag.policy l (aag.objAbs y)) sb rb (bufIdxA (nLen xs))
      (fun y hy => by
        rcases hy with hy | hy
        · exact mem_eq_of_obs hI hy
        · exact (hA hc).machine.1 y hy)
      (fun y hy i hi => Or.inl (bufWord_readable hnw hrd (hwords y hy) hi)) x (Or.inr hx)

/-- The badge words stored on top of two equivalent states keep them equivalent. -/
theorem extraStep_equiv (aag : PASA L) (l : L) {s t : State Z} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (rcv : ObjRef) (xs xr : Tcb) (rb sb : ObjRef) (caps : List (Cap × CslotPtr)) (badge : Badge) (hsb : ipcBufOfA false xs = some sb)
    (hsrd : sb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ∀ a ∈ ptrRange sb msgAlignBits, aag.canRead a) :
    ReadsEquiv aag (extraStep s rcv xs xr rb sb caps badge) (extraStep t rcv xs xr rb sb caps badge) ∧
      AffectsEquiv aag l (extraStep s rcv xs xr rb sb caps badge) (extraStep t rcv xs xr rb sb caps badge) := by
  obtain ⟨hI1, hA1⟩ := copySt_equiv aag l hI hA rcv xs xr rb sb hsb hsrd
  unfold extraStep
  refine ⟨((hI1.setUm_agree _ _ ?_).write_same rcv (NonArch.tcb _)), ((hA1.setUm_agree _ _ ?_).write_same rcv (NonArch.tcb _))⟩
  · intro x hx
    exact badgeMem_agree (R := fun y => aag.canRead y) (fun y hy => mem_eq_of_obs hI1 hy) rb caps 0 x hx
  · intro hc x hx
    exact badgeMem_agree (R := fun y => aag.canRead y ∨ SubjectReads aag.policy l (aag.objAbs y))
      (fun y hy => by
        rcases hy with hy | hy
        · exact mem_eq_of_obs hI1 hy
        · exact ((hA1 hc).machine.1 y hy)) rb caps 0 x (Or.inr hx)

/-! ### The theorem -/

/-- The extra caps the sender's buffer names, looked up (the one outcome, `epsilon` when there is none). -/
def capsOfS (snd : ObjRef) (s : State Z) : List (Cap × CslotPtr) :=
  Classical.epsilon (fun caps => Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Z) snd (ipcBufOfA false (tcbD s snd))
    (dataToMessageInfo ((tcbD s snd).tcbArch.tcbContext.userRegs msg_info_register))) (fun _ => pure []) s = ({(caps, s)}, False))

/-- The per-run precondition with the looked-up caps given (the strong form; `ExtraPre` asks only that the lookup does not fail). -/
def ExtraPreS (snd rcv : ObjRef) (ep : Option ObjRef) (σ : State Z) : Prop :=
  snd ≠ rcv ∧ ∃ xs xr rb sb caps, σ.kheap snd = some (.tcb xs) ∧ σ.kheap rcv = some (.tcb xr) ∧ xs.tcbFault = none ∧
    ipcBufOfA true xr = some rb ∧ ipcBufOfA false xs = some sb ∧ sb.toNat % 2 ^ msgAlignBits = 0 ∧
    (∀ x ∈ bufIdxA (nLen xs), (bufAddr sb x).toNat % 8 = 0 ∧ (bufAddr rb x).toNat % 8 = 0 ∧ inUserFrame (bufAddr rb x) σ) ∧
    Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Z) snd (some sb) (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)))
      (fun _ => pure []) σ = ({(caps, σ)}, False) ∧
    (∀ c ∈ caps, isEpCap c.1 ∧ ep = some (objRefOf c.1)) ∧
    (∀ i, i < caps.length → (bufAddr rb (bufferCptrIndex + 0 + i)).toNat % 8 = 0 ∧
      inUserFrame (bufAddr rb (bufferCptrIndex + 0 + i)) σ) ∧
    ¬ (getReceiveSlots (Z := Z) rcv (some rb) (copySt σ rcv xs xr rb)).2

theorem tcbD_eq {s : State Z} {p : ObjRef} {x : Tcb} (h : s.kheap p = some (.tcb x)) : tcbD s p = x := by
  unfold tcbD tcbOf; rw [h]; rfl

theorem capsOfS_eq {snd : ObjRef} {s : State Z} {xs : Tcb} {sb : ObjRef} {caps : List (Cap × CslotPtr)}
    (hks : s.kheap snd = some (.tcb xs)) (hsb : ipcBufOfA false xs = some sb)
    (hcl : Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Z) snd (some sb) (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)))
      (fun _ => pure []) s = ({(caps, s)}, False)) : capsOfS snd s = caps := by
  have h2 : Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Z) snd (ipcBufOfA false (tcbD s snd))
      (dataToMessageInfo ((tcbD s snd).tcbArch.tcbContext.userRegs msg_info_register))) (fun _ => pure []) s = ({(caps, s)}, False) := by
    rw [tcbD_eq hks, hsb]; exact hcl
  have h1 := Classical.epsilon_spec (p := fun c => Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Z) snd (ipcBufOfA false (tcbD s snd))
      (dataToMessageInfo ((tcbD s snd).tcbArch.tcbContext.userRegs msg_info_register))) (fun _ => pure []) s = ({(c, s)}, False))
    ⟨caps, h2⟩
  unfold capsOfS
  have h5 := h1.symm.trans h2
  have h6 := (Prod.mk.inj h5).1
  have h7 := Set.singleton_eq_singleton_iff.mp h6
  exact (Prod.mk.inj h7).1

/-- **`reads_respects` of `do_ipc_transfer` with extra caps that are all unwrapped.** The sender and the receiver are the subject's own
(the extra-cap lookup needs an owned sender, as l4v's `lookup_extra_caps_rev` needs `is_subject`); `BufRead` gives the buffers'
readability. -/
theorem doIpcTransfer_extra_reads_respects_strong (aag : PASA L) (l : L) (snd rcv : ObjRef) (ep : Option ObjRef) (badge : Badge)
    (hsndO : aag.objAbs snd = aag.subject) (hown : aag.objAbs rcv = aag.subject) :
    ReadsRespects aag l (fun s => PasRefined aag s ∧ ExtraPreS snd rcv ep s ∧ BufRead aag snd rcv s)
      (doIpcTransfer snd ep badge true rcv : SMonad Z Unit) := by
  have hsnd : aag.canRead snd := canRead_of_owned hsndO
  have hrcv : aag.canRead rcv := canRead_of_owned hown
  refine ReadsRespects.of_outcome_unit aag l
    (fun s => extraStep s rcv (tcbD s snd) (tcbD s rcv) (Option.getD (ipcBufOfA true (tcbD s rcv)) 0)
      (Option.getD (ipcBufOfA false (tcbD s snd)) 0) (capsOfS snd s) badge) (fun s hs => ?_) (fun s t hI hA hs ht => ?_)
  · obtain ⟨hp, ⟨hne, xs, xr, rb, sb, caps, hks, hkr, hf, hrb, hsb, hsal, hbuf, hcl, hun, hbw, hnf⟩, hrd⟩ := hs
    obtain ⟨hal', hnw', hrd'⟩ := (hrd xs xr rb hks hkr hrb).1
    obtain ⟨sl, hsl⟩ := getReceiveSlots_one aag l (hp.of_copySt hkr) hown hal' hnw' hrd' hnf
    rw [tcbD_eq hks, tcbD_eq hkr, hrb, hsb, capsOfS_eq hks hsb hcl]
    simp only [Option.getD_some]
    rw [doIpcTransfer_extra_eq ep badge hne hks hkr hf hrb hsb hbuf hcl hun hbw hsl]
  · obtain ⟨hp, ⟨hne, xs, xr, rb, sb, caps, hks, hkr, hf, hrb, hsb, hsal, hbuf, hcl, hun, hbw, hnf⟩, hrd⟩ := hs
    obtain ⟨-, ⟨hne', xs', xr', rb', sb', caps', hks', hkr', hf', hrb', hsb', hsal', hbuf', hcl', hun', hbw', hnf'⟩, hrd'⟩ := ht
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
    have esb : sb' = sb := by rw [hsb] at hsb'; exact (Option.some.inj hsb').symm
    subst erb esb
    obtain ⟨hnw, hrdb⟩ := (hrd xs' xr' rb' hks hkr hrb).2 sb' hsb
    have hsim : NdSim (Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Z) snd (some sb') (dataToMessageInfo (xs'.tcbArch.tcbContext.userRegs msg_info_register)))
        (fun _ => pure []) : SMonad Z (List (Cap × CslotPtr))) s t :=
      NdSim.catch (lookupExtraCaps_sim aag l hp hI hA hsndO _ (miExtraCaps_le _)
        (fun b hb => by obtain rfl := Option.some.inj hb; exact ⟨hsal, hnw, hrdb⟩)) (fun _ _ => NdSim.pure _ s t)
    have hmem := (hsim.2.1 (caps, s) (by rw [hcl]; rfl)).2
    rw [hcl'] at hmem
    have hcc : caps' = caps := (Prod.mk.inj (Set.mem_singleton_iff.mp hmem)).1.symm
    subst hcc
    rw [tcbD_eq hks, tcbD_eq hkr, tcbD_eq hks', tcbD_eq hkr', hrb, hsb, capsOfS_eq hks hsb hcl, capsOfS_eq hks' hsb hcl']
    simp only [Option.getD_some]
    exact extraStep_equiv aag l hI hA rcv xs' xr' rb' sb' caps' badge hsb ⟨hnw, hrdb⟩

/-- The per-run precondition of the transfer with unwrapped extra caps: the lookup of the extra caps and the receive-slot lookup do not
fail, and whatever caps the lookup returns are all unwrapped with their badge words in a user frame. -/
def ExtraPre (snd rcv : ObjRef) (ep : Option ObjRef) (σ : State Z) : Prop :=
  snd ≠ rcv ∧ ∃ xs xr rb sb, σ.kheap snd = some (.tcb xs) ∧ σ.kheap rcv = some (.tcb xr) ∧ xs.tcbFault = none ∧
    ipcBufOfA true xr = some rb ∧ ipcBufOfA false xs = some sb ∧ sb.toNat % 2 ^ msgAlignBits = 0 ∧
    (∀ x ∈ bufIdxA (nLen xs), (bufAddr sb x).toNat % 8 = 0 ∧ (bufAddr rb x).toNat % 8 = 0 ∧ inUserFrame (bufAddr rb x) σ) ∧
    ¬ (Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Z) snd (some sb) (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)))
      (fun _ => pure []) σ).2 ∧
    (∀ caps, Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Z) snd (some sb) (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)))
      (fun _ => pure []) σ = ({(caps, σ)}, False) →
      (∀ c ∈ caps, isEpCap c.1 ∧ ep = some (objRefOf c.1)) ∧
      (∀ i, i < caps.length → (bufAddr rb (bufferCptrIndex + 0 + i)).toNat % 8 = 0 ∧
        inUserFrame (bufAddr rb (bufferCptrIndex + 0 + i)) σ)) ∧
    ¬ (getReceiveSlots (Z := Z) rcv (some rb) (copySt σ rcv xs xr rb)).2

theorem ExtraPre.strong (aag : PASA L) (l : L) {snd rcv : ObjRef} {ep : Option ObjRef} {s : State Z} (hp : PasRefined aag s)
    (hsndO : aag.objAbs snd = aag.subject) (h : ExtraPre snd rcv ep s) (hrd : BufRead aag snd rcv s) : ExtraPreS snd rcv ep s := by
  obtain ⟨hne, xs, xr, rb, sb, hks, hkr, hf, hrb, hsb, hsal, hbuf, hnf, hex, hnfs⟩ := h
  obtain ⟨hnw, hrdb⟩ := (hrd xs xr rb hks hkr hrb).2 sb hsb
  have hsim : NdSim (Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Z) snd (some sb)
      (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register))) (fun _ => pure []) : SMonad Z (List (Cap × CslotPtr))) s s :=
    NdSim.catch (lookupExtraCaps_sim aag l hp (ReadsEquiv.refl aag s) (AffectsEquiv.refl aag l s) hsndO _ (miExtraCaps_le _)
      (fun b hb => by obtain rfl := Option.some.inj hb; exact ⟨hsal, hnw, hrdb⟩)) (fun _ _ => NdSim.pure _ s s)
  obtain ⟨caps, hcl⟩ := NdSim.one hsim hnf
  obtain ⟨hun, hbw⟩ := hex caps hcl
  exact ⟨hne, xs, xr, rb, sb, caps, hks, hkr, hf, hrb, hsb, hsal, hbuf, hcl, hun, hbw, hnfs⟩

theorem doIpcTransfer_extra_reads_respects (aag : PASA L) (l : L) (snd rcv : ObjRef) (ep : Option ObjRef) (badge : Badge)
    (hsndO : aag.objAbs snd = aag.subject) (hown : aag.objAbs rcv = aag.subject) :
    ReadsRespects aag l (fun s => PasRefined aag s ∧ ExtraPre snd rcv ep s ∧ BufRead aag snd rcv s)
      (doIpcTransfer snd ep badge true rcv : SMonad Z Unit) :=
  EquivValid.mono (doIpcTransfer_extra_reads_respects_strong aag l snd rcv ep badge hsndO hown)
    (fun s hs => ⟨hs.1, ExtraPre.strong aag l hs.1 hsndO hs.2.1 hs.2.2, hs.2.2⟩)

end

end Fl4ProofsA64.P4
