/-
P4 (DESIGN.md §9), confidentiality **C3x, `do_ipc_transfer` with arbitrary extra caps** (l4v `do_ipc_transfer_reads_respects`, `grant = true`).

`doIpcTransfer snd ep badge true rcv` for owned sender and receiver (the sender must be the subject's own: `lookupExtraCaps_sim`), no fault, both
IPC buffers present, whatever extra caps the sender's buffer names (unwrapped into badge words, or copied by `deriveCap` + `capInsert`):
the prefix (`getMessageInfo`, `lookupExtraCaps`, `copyMrs`) has one outcome in each run (`doIpcTransfer_pre_eq`: the state `copySt`), then
`transferCaps` (`transferCaps_rr`) and the tail `xtail` (`setMessageInfo`, the badge register: the receiver is readable, so both runs write
the same TCB object, or neither runs: `xtail_rr`).

Named facts beyond `BufPre`/`BufRead`: the sender buffer's alignment, tagged `[P]` in `XPre` (twin of `hpal`); the owned slots of the caps come from `lookupExtraCaps_owned`, and their number (at most
three) from `mapME` preserving length (`lookupExtraCaps_len`) and `miExtraCaps_le`.
-/
import Fl4ProofsA64.P4.ConfTransferCaps
import Fl4ProofsA64.P4.ConfExtraTransfer
import Fl4ProofsA64.P4.AcLookupS3b

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The tail of `do_normal_transfer`: the message info with the transferred counts, then the badge register. -/
def xtail (rcv : ObjRef) (xs : Tcb) (sb : ObjRef) (mi : MessageInfo) (badge : Badge) (mi' : MessageInfo) : SMonad Unit Unit :=
  setMessageInfo rcv ⟨mrsOf xs (some sb), mi'.miExtraCaps, mi'.miCapsUnwrapped, mi.miLabel⟩ >>= fun _ =>
    asUser rcv (setRegister badge_register badge)

theorem xtail_eq {σ : State Unit} {rcv : ObjRef} {a : Tcb} (xs : Tcb) (sb : ObjRef) (mi : MessageInfo) (badge : Badge) (mi' : MessageInfo)
    (hk : σ.kheap rcv = some (.tcb a)) :
    xtail rcv xs sb mi badge mi' σ = ({((), updK σ rcv (.tcb (setReg (setReg a msg_info_register
      (messageInfoToData ⟨mrsOf xs (some sb), mi'.miExtraCaps, mi'.miCapsUnwrapped, mi.miLabel⟩)) badge_register badge)))}, False) := by
  unfold xtail setMessageInfo
  rw [nd_bind_one (asUser_setRegister_eq _ _ hk)]
  rw [asUser_setRegister_eq (x := setReg a msg_info_register (messageInfoToData ⟨mrsOf xs (some sb), mi'.miExtraCaps, mi'.miCapsUnwrapped, mi.miLabel⟩)) _ _
    (by simp only [updK_kheap, Function.update_self])]
  simp only [updK, Function.update_idem]

theorem asUser_none {σ : State Unit} {p : ObjRef} (h : ∀ x, σ.kheap p ≠ some (.tcb x)) {α : Type} (m : UserMonad α) :
    ∀ r, r ∉ (asUser (Z := Unit) p m σ).1 := by
  intro r hr
  unfold asUser at hr
  obtain ⟨y, hy, -⟩ := hr
  have hg : (NonDet.getsThe (getTcb (Z := Unit) p) σ).1 = ∅ := by
    unfold NonDet.getsThe getTcb readObject
    rcases hk : σ.kheap p with _ | k
    · simp [NonDet.assertOpt, NonDet.fail]
    · cases k <;> first | exact absurd hk (h _) | simp [NonDet.assertOpt, NonDet.fail]
  rw [hg] at hy
  exact hy

theorem xtail_rr (aag : PASA L) (l : L) (rcv : ObjRef) (hrcv : aag.canRead rcv) (xs : Tcb) (sb : ObjRef) (mi : MessageInfo) (badge : Badge)
    (mi' : MessageInfo) : ReadsRespects aag l (fun _ => True) (xtail rcv xs sb mi badge mi') := by
  intro s t hI hA _ _ x hx y hy
  by_cases hs : ∃ a, s.kheap rcv = some (.tcb a)
  · obtain ⟨a, hk⟩ := hs
    have hkt : t.kheap rcv = some (.tcb a) := (kheap_eq_of_obs hI hA (Or.inl hrcv)) ▸ hk
    rw [xtail_eq xs sb mi badge mi' hk] at hx
    rw [xtail_eq xs sb mi badge mi' hkt] at hy
    obtain rfl := Set.mem_singleton_iff.mp hx
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨rfl, hI.write_same rcv (NonArch.tcb _), hA.write_same rcv (NonArch.tcb _)⟩
  · exfalso
    push_neg at hs
    unfold xtail setMessageInfo at hx
    obtain ⟨z, hz, -⟩ := hx
    exact asUser_none hs _ z hz

theorem mapM_length {S α β : Type} (f : α → NonDet S β) :
    ∀ (l : List α) (s : S) (y : List β × S), y ∈ (NonDet.mapM f l s).1 → y.1.length = l.length
  | [], s, y, hy => by
    have : y = ([], s) := hy
    subst this; rfl
  | a :: rest, s, y, hy => by
    unfold NonDet.mapM at hy
    obtain ⟨x1, hx1, x2h⟩ := hy
    obtain ⟨x2, hx2, hx3⟩ := x2h
    have : y = (x1.1 :: x2.1, x2.2) := hx3
    subst this
    simp [mapM_length f rest x1.2 x2 hx2]

theorem mapME_length {α β ε : Type} (f : α → NonDetE (State Unit) ε β) :
    ∀ (l : List α) (σ : State Unit) (y : Except ε (List β) × State Unit), y ∈ ((NonDetE.mapME f l : NonDetE (State Unit) ε (List β)) σ).1 →
      ∀ cs, y.1 = Except.ok cs → cs.length = l.length
  | [], σ, y, hy, cs, hcs => by
    unfold NonDetE.mapME at hy
    have e : y = (Except.ok [], σ) := hy
    subst e
    have : cs = [] := by simpa using hcs.symm
    subst this; rfl
  | a :: rest, σ, y, hy, cs, hcs => by
    unfold NonDetE.mapME at hy
    rcases bindE_mem hy with ⟨b, s1, h1, h2⟩ | ⟨er, s1, h1, h2⟩
    swap
    · rw [h2] at hcs; simp at hcs
    rcases bindE_mem h2 with ⟨bs, s2, h3, h4⟩ | ⟨er, s2, h3, h4⟩
    swap
    · rw [h4] at hcs; simp at hcs
    have e3 : y = (Except.ok (b :: bs), s2) := h4
    rw [e3] at hcs
    have ecs : cs = b :: bs := by simpa using hcs.symm
    subst ecs
    simpa using mapME_length f rest s1 _ h3 bs rfl

set_option linter.constructorNameAsVariable false in
theorem lookupExtraCaps_len {snd sb : ObjRef} {mi : MessageInfo} {σ s' : State Unit} {caps : List (Cap × CslotPtr)}
    (h : (Except.ok caps, s') ∈ ((lookupExtraCaps (Z := Unit) snd (some sb) mi : FMonad Unit (List (Cap × CslotPtr))) σ).1) :
    caps.length ≤ unat mi.miExtraCaps := by
  unfold lookupExtraCaps at h
  rcases bindE_mem h with ⟨cptrs, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  swap
  · exact absurd (Prod.mk.inj h2).1 (by simp)
  obtain ⟨a, s2, ha, e2⟩ := liftE_mem h1
  have e3 : cptrs = a := Except.ok.inj (Prod.mk.inj e2).1
  subst e3
  have ha' : (cptrs, s2) ∈ ((NonDet.liftM (List.map dataToCptr) (NonDet.mapM (loadWordOffs sb)
      (List.range' bufferCptrIndex (bufferCptrIndex + unat mi.miExtraCaps - bufferCptrIndex))) : SMonad Unit (List CapRef)) σ).1 := ha
  obtain ⟨y, hy, hp⟩ := ha'
  have hp' : (cptrs, s2) = (List.map dataToCptr y.1, y.2) := hp
  generalize hl0 : List.range' bufferCptrIndex (bufferCptrIndex + unat mi.miExtraCaps - bufferCptrIndex) = l0 at hy
  have hl := mapM_length _ l0 σ y hy
  rw [← hl0] at hl
  have hc := mapME_length _ cptrs s1 _ h2 caps rfl
  rw [(Prod.mk.inj hp').1] at hc
  simp only [List.length_map, hl, List.length_range'] at hc
  omega

/-- The extra caps found by the lookup belong to the subject, and there are at most as many as the message names. -/
theorem caps_facts (aag : PASA L) {s : State Unit} (hp : PasRefined aag s) {snd : ObjRef} (hsndO : aag.objAbs snd = aag.subject)
    {sb : ObjRef} {mi : MessageInfo} {caps : List (Cap × CslotPtr)}
    (hcl : Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Unit) snd (some sb) mi) (fun _ => pure []) s = ({(caps, s)}, False)) :
    (∀ e ∈ caps, aag.objAbs e.2.1 = aag.subject) ∧ caps.length ≤ unat mi.miExtraCaps := by
  have hm : (caps, s) ∈ (Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Unit) snd (some sb) mi) (fun _ => pure []) s).1 := by
    rw [hcl]; rfl
  unfold Fl4Spec.NonDetE.catch at hm
  obtain ⟨⟨r, s1⟩, hr, hm2⟩ := hm
  cases r with
  | error e =>
    have : caps = [] := (Prod.mk.inj hm2).1
    subst this
    exact ⟨fun e he => by simp at he, by simp⟩
  | ok a =>
    have h0 : (caps, s) = (a, s1) := hm2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    exact ⟨fun e he => (lookupExtraCaps_owned (aag := aag) hp hsndO hr).2 e he |>.1, lookupExtraCaps_len hr⟩

theorem doIpcTransfer_pre_eq {σ : State Unit} {snd rcv : ObjRef} (ep : Option ObjRef) (badge : Badge)
    {xs xr : Tcb} {rb sb : ObjRef} {caps : List (Cap × CslotPtr)}
    (hne : snd ≠ rcv) (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr)) (hf : xs.tcbFault = none)
    (hrb : ipcBufOfA true xr = some rb) (hsb : ipcBufOfA false xs = some sb)
    (hbuf : ∀ x ∈ bufIdxA (nLen xs), (bufAddr sb x).toNat % 8 = 0 ∧ (bufAddr rb x).toNat % 8 = 0 ∧ inUserFrame (bufAddr rb x) σ)
    (hcl : Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Unit) snd (some sb) (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)))
      (fun _ => pure []) σ = ({(caps, σ)}, False)) :
    doIpcTransfer (Z := Unit) snd ep badge true rcv σ =
      (transferCaps (Z := Unit) (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)) caps ep rcv (some rb) >>=
        xtail rcv xs sb (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)) badge) (copySt σ rcv xs xr rb) := by
  have hcopy : copyMrs (Z := Unit) snd (some sb) rcv (some rb) (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength σ =
      ({(mrsOf xs (some sb), copySt σ rcv xs xr rb)}, False) := by
    have := copyMrs_bufsA (σ := σ) hne hks hkr sb rb (nLen xs) (fun x hx => by
      obtain ⟨a1, a2, a3⟩ := hbuf x hx
      exact ⟨a1, a2, a3⟩)
    unfold copySt mrsOf xcTcb
    rw [hsb]
    exact this
  unfold doIpcTransfer
  rw [nd_bind_one (lookupIpcBuffer_eqA hkr true), nd_bind_one (threadGet_eq _ hks), hf]
  dsimp only
  rw [nd_bind_one (lookupIpcBuffer_eqA hks false)]
  unfold doNormalTransfer
  rw [nd_bind_one (getMessageInfo_eqA hks)]
  rw [hsb, hrb]
  simp only [↓reduceIte]
  rw [nd_bind_one hcl, nd_bind_one hcopy]
  rfl

/-- The per-run precondition: the extra-cap lookup does not fail, and whatever caps it returns have their badge words in a user frame.
**`[P]`**: the sender's buffer is aligned to its size (`sb % 2 ^ msgAlignBits = 0`), the sender-side twin of `hpal` (the base of the frame
named by the sender's `tcbIpcframe` is aligned: cap validity, not derivable from `PasRefined`; `ipcBuf_aligned` turns it into this). -/
def XPre (snd rcv : ObjRef) (σ : State Unit) : Prop :=
  snd ≠ rcv ∧ ∃ xs xr rb sb, σ.kheap snd = some (.tcb xs) ∧ σ.kheap rcv = some (.tcb xr) ∧ xs.tcbFault = none ∧
    ipcBufOfA true xr = some rb ∧ ipcBufOfA false xs = some sb ∧ sb.toNat % 2 ^ msgAlignBits = 0 ∧
    (∀ x ∈ bufIdxA (nLen xs), (bufAddr sb x).toNat % 8 = 0 ∧ (bufAddr rb x).toNat % 8 = 0 ∧ inUserFrame (bufAddr rb x) σ) ∧
    ¬ (Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Unit) snd (some sb) (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)))
      (fun _ => pure []) σ).2 ∧
    (∀ caps, Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Unit) snd (some sb) (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)))
      (fun _ => pure []) σ = ({(caps, σ)}, False) →
      ∀ i, i < caps.length → inUserFrame (bufAddr rb (bufferCptrIndex + 0 + i)) σ)

/-- The strong form of `XPre`, with the looked-up caps given. -/
def XPreS (snd rcv : ObjRef) (σ : State Unit) : Prop :=
  snd ≠ rcv ∧ ∃ xs xr rb sb caps, σ.kheap snd = some (.tcb xs) ∧ σ.kheap rcv = some (.tcb xr) ∧ xs.tcbFault = none ∧
    ipcBufOfA true xr = some rb ∧ ipcBufOfA false xs = some sb ∧ sb.toNat % 2 ^ msgAlignBits = 0 ∧
    (∀ x ∈ bufIdxA (nLen xs), (bufAddr sb x).toNat % 8 = 0 ∧ (bufAddr rb x).toNat % 8 = 0 ∧ inUserFrame (bufAddr rb x) σ) ∧
    Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Unit) snd (some sb) (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)))
      (fun _ => pure []) σ = ({(caps, σ)}, False) ∧
    ∀ i, i < caps.length → inUserFrame (bufAddr rb (bufferCptrIndex + 0 + i)) σ

theorem XPre.strong (aag : PASA L) (l : L) {snd rcv : ObjRef} {s : State Unit} (hp : PasRefined aag s)
    (hsndO : aag.objAbs snd = aag.subject) (h : XPre snd rcv s) (hrd : BufRead aag snd rcv s) : XPreS snd rcv s := by
  obtain ⟨hne, xs, xr, rb, sb, hks, hkr, hf, hrb, hsb, hsal, hbuf, hnf, hex⟩ := h
  obtain ⟨hnw, hrdb⟩ := (hrd xs xr rb hks hkr hrb).2 sb hsb
  have hsim : NdSim (Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Unit) snd (some sb)
      (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register))) (fun _ => pure []) : SMonad Unit (List (Cap × CslotPtr))) s s :=
    NdSim.catch (lookupExtraCaps_sim aag l hp (ReadsEquiv.refl aag s) (AffectsEquiv.refl aag l s) hsndO _ (miExtraCaps_le _)
      (fun b hb => by obtain rfl := Option.some.inj hb; exact ⟨hsal, hnw, hrdb⟩)) (fun _ _ => NdSim.pure _ s s)
  obtain ⟨caps, hcl⟩ := NdSim.one hsim hnf
  have hbw := hex caps hcl
  exact ⟨hne, xs, xr, rb, sb, caps, hks, hkr, hf, hrb, hsb, hsal, hbuf, hcl, hbw⟩

/-- **`reads_respects` of `do_ipc_transfer` with arbitrary extra caps** (unwrapped or copied). -/
theorem doIpcTransfer_all_reads_respects_strong (aag : PASA L) (l : L) (snd rcv : ObjRef) (ep : Option ObjRef) (badge : Badge)
    (hsndO : aag.objAbs snd = aag.subject) (hown : aag.objAbs rcv = aag.subject) :
    ReadsRespects aag l (fun s => PasRefined aag s ∧ XPreS snd rcv s ∧ BufRead aag snd rcv s)
      (doIpcTransfer snd ep badge true rcv : SMonad Unit Unit) := by
  have hsnd : aag.canRead snd := canRead_of_owned hsndO
  have hrcv : aag.canRead rcv := canRead_of_owned hown
  intro s t hI hA hs ht x hx y hy
  obtain ⟨hp, ⟨hne, xs, xr, rb, sb, caps, hks, hkr, hf, hrb, hsb, hsal, hbuf, hcl, hbw⟩, hrd⟩ := hs
  obtain ⟨hpt, ⟨-, xs', xr', rb', sb', caps', hks', hkr', hf', hrb', hsb', hsal', hbuf', hcl', hbw'⟩, hrd'⟩ := ht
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
  obtain ⟨⟨hal', hnw', hrd'⟩, -⟩ := hrd xs' xr' rb' hks hkr hrb
  obtain ⟨hnw, hrdb⟩ := (hrd xs' xr' rb' hks hkr hrb).2 sb' hsb
  have hsim : NdSim (Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Unit) snd (some sb') (dataToMessageInfo (xs'.tcbArch.tcbContext.userRegs msg_info_register)))
      (fun _ => pure []) : SMonad Unit (List (Cap × CslotPtr))) s t :=
    NdSim.catch (lookupExtraCaps_sim aag l hp hI hA hsndO _ (miExtraCaps_le _)
      (fun b hb => by obtain rfl := Option.some.inj hb; exact ⟨hsal, hnw, hrdb⟩)) (fun _ _ => NdSim.pure _ s t)
  have hmem := (hsim.2.1 (caps, s) (by rw [hcl]; rfl)).2
  rw [hcl'] at hmem
  have hcc : caps' = caps := (Prod.mk.inj (Set.mem_singleton_iff.mp hmem)).1.symm
  subst hcc
  obtain ⟨hc, hlen⟩ := caps_facts aag hp hsndO hcl
  have hn : caps'.length ≤ 3 := le_trans hlen (miExtraCaps_le _)
  have hbwc : ∀ σ' : State Unit, σ'.kheap rcv = some (.tcb xr') → (∀ i, i < caps'.length → inUserFrame (bufAddr rb' (bufferCptrIndex + 0 + i)) σ') →
      ∀ i, i < caps'.length → inUserFrame (bufAddr rb' (bufferCptrIndex + 0 + i)) (copySt σ' rcv xs' xr' rb') := by
    intro σ' hk h i hi
    unfold copySt
    rw [hsb]
    exact inUserFrame_updK hk (fun _ h => by cases h) _ (h i hi)
  rw [doIpcTransfer_pre_eq ep badge hne hks hkr hf hrb hsb hbuf hcl] at hx
  rw [doIpcTransfer_pre_eq ep badge hne hks' hkr' hf' hrb' hsb' hbuf' hcl'] at hy
  obtain ⟨hI1, hA1⟩ := copySt_equiv aag l hI hA rcv xs' xr' rb' sb' hsb ⟨hnw, hrdb⟩
  have hrr := EquivValid.mono (EquivValid.bind (B := AffectsEquiv aag l) (Pg := fun _ _ => True) (Q := fun _ => True)
    (fun mi' => xtail_rr aag l rcv hrcv xs' sb' (dataToMessageInfo (xs'.tcbArch.tcbContext.userRegs msg_info_register)) badge mi')
    (transferCaps_rr aag l ep rb' rcv hown hal' hnw' hrd' (dataToMessageInfo (xs'.tcbArch.tcbContext.userRegs msg_info_register)) caps' hn hc)
    (fun _ _ _ _ => trivial))
    (fun (σ : State Unit) (h : PasRefined aag σ ∧ ∀ i, i < caps'.length → inUserFrame (bufAddr rb' (bufferCptrIndex + 0 + i)) σ) => ⟨h, trivial⟩)
  exact hrr _ _ hI1 hA1 ⟨hp.of_copySt hkr, hbwc s hkr hbw⟩ ⟨hpt.of_copySt hkr', hbwc t hkr' hbw'⟩ x hx y hy

/-- The theorem with the weak precondition `XPre` (the lookups do not fail). -/
theorem doIpcTransfer_all_reads_respects (aag : PASA L) (l : L) (snd rcv : ObjRef) (ep : Option ObjRef) (badge : Badge)
    (hsndO : aag.objAbs snd = aag.subject) (hown : aag.objAbs rcv = aag.subject) :
    ReadsRespects aag l (fun s => PasRefined aag s ∧ XPre snd rcv s ∧ BufRead aag snd rcv s)
      (doIpcTransfer snd ep badge true rcv : SMonad Unit Unit) :=
  EquivValid.mono (doIpcTransfer_all_reads_respects_strong aag l snd rcv ep badge hsndO hown)
    (fun s hs => ⟨hs.1, XPre.strong aag l hs.1 hsndO hs.2.1 hs.2.2, hs.2.2⟩)

end

end Fl4ProofsA64.P4
