/-
P3 (aarch64, A64-P3-IPC gen 9, ruling item 1): **FL4's `do_ipc_transfer` against l4v `do_ipc_transfer`** for a sender
without a fault and no extra caps to look up, with or without IPC buffers (x86 `P3/EpXfer`'s
`do_ipc_transfer_regs` and `P3/EpXferBuf2`'s `do_ipc_transfer_buf` in one statement, on gen 8's `copy_mrs_relA`).

* Spec side (x86 `EpXferSpec` / `EpBufSpec`): `getExtraCptrs_nilA`, `runE_liftE_bindA`, `catch_lookupExtraCaps_nilA`
  (no extra caps), `transferCaps_nilA` (no caps: the receive-slot lookup's result is unused, one outcome),
  **`doIpcTransfer_xferA`** (one outcome from `copy_mrs`'s and the receive-slot lookup's).
* **The receive-slot lookup** (x86 `EpBufMapHyps.recvSlots`, a premise there): `loadCapTransfer_eqA`,
  `emptyOnFailure_oneA`, **`getReceiveSlots_oneA`** — l4v `get_receive_slots t (Some rb)` has one outcome and keeps
  the state, at any state `StateRelA`-related with `SlotsValidA` (from `LookupA`'s walk and `FrontEndExtraA`'s
  `lookup_slot_refinesA`, through FL4's total lookups); **`StateRelA.xferA`** / `slotsValid_xferA`: `StateRelA` across the copy (the
  receiver's user context and words off the cap words of the slots).
* FL4: `and127A`, `to_word_specA`, `set_msg_info_specA`, `lookup_extra_caps_noneA`, `transfer_caps_noextraA`,
  `copy_mrs_anyA` (`copy_mrs` with or without a receive buffer), **`do_ipc_transfer_relA`**: both buffer lookups
  through **`lookup_buf_full`** (`BufCover`; no x86 `EpBufHyps` / `EpBufMapHyps` premise), the relation and `SR` kept,
  one spec outcome, only the receiver's registers and the tracked buffer words written.

Hypotheses (case / placement, no named premise): `EPlaced`, `PlaceA` / `StateRelA` / `SlotsValidA` (`JAtZA` fields),
`BufCover` (gen 4 placement), the TCBs of `th` and `T`, `snd ≠ rcv`, the sender without fault, no extra caps (`hcaps`,
x86's), `hu` (the receive buffer's words in user frames, gen 8's `copy_mrs_relA` case hypothesis), `hoff` (no IPC
write is a cap word of a slot: the `FootA` disjointness the join supplies for `JAtZAX.of_writesIn`).
-/
import Fl4ProofsA64.P3.EpCopyMrsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

noncomputable section

/-! ## The spec's transfer -/

section Spec
open Fl4SpecA64

theorem getExtraCptrs_nilA {σ : State Unit} {sbuf : Option ObjRef} {mi : MessageInfo}
    (h : sbuf = none ∨ unat mi.miExtraCaps = 0) : getExtraCptrs (Z := Unit) sbuf mi σ = ({([], σ)}, False) := by
  rcases h with rfl | h
  · rfl
  · cases sbuf with
    | none => rfl
    | some b =>
      unfold getExtraCptrs
      dsimp only
      rw [h, Nat.add_zero, Nat.sub_self]
      unfold Fl4Spec.NonDet.liftM
      exact nd_bind_one' (show Fl4Spec.NonDet.mapM (loadWordOffs (Z := Unit) b) [] σ = ({([], σ)}, False) from rfl) _

theorem runE_liftE_bindA {ε α β : Type} {m : Fl4Spec.NonDet (State Unit) α}
    {f : α → Fl4Spec.NonDetE (State Unit) ε β} {s : State Unit} {a : α}
    (h : m s = ({(a, s)}, False)) : ExceptT.run (Fl4Spec.NonDetE.liftE m >>= f) s = ExceptT.run (f a) s := by
  show Fl4Spec.NonDet.bind (Fl4Spec.NonDet.bind m (fun a => Fl4Spec.NonDet.pure (Except.ok a)))
    (ExceptT.bindCont f) s = _
  rw [nd_bind_one' (show Fl4Spec.NonDet.bind m (fun a => Fl4Spec.NonDet.pure (Except.ok a)) s =
    ({(Except.ok a, s)}, False) by rw [nd_bind_one' h]; rfl)]
  rfl

theorem catch_lookupExtraCaps_nilA {σ : State Unit} {snd : ObjRef} {sbuf : Option ObjRef} {mi : MessageInfo}
    (h : sbuf = none ∨ unat mi.miExtraCaps = 0) :
    Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Unit) snd sbuf mi) (fun _ => pure []) σ = ({([], σ)}, False) := by
  have hg := getExtraCptrs_nilA (σ := σ) h
  unfold Fl4Spec.NonDetE.catch lookupExtraCaps
  rw [nd_bind_one' (show ExceptT.run (Fl4Spec.NonDetE.liftE (getExtraCptrs sbuf mi) >>= fun cptrs =>
      Fl4Spec.NonDetE.mapME (fun cptr => capFaultOnFailure (ofBl cptr) false (lookupCapAndSlot snd cptr)) cptrs) σ =
      ({(Except.ok [], σ)}, False) by rw [runE_liftE_bindA hg]; rfl)]
  rfl

/-- `transfer_caps` without caps: the message info with no caps, the state kept (x86 `transferCaps_noRecvBuf` /
`transferCaps_recvBuf`). -/
theorem transferCaps_nilA {σ : State Unit} (mi : MessageInfo) (ep : Option ObjRef) (rcv : ObjRef)
    (rbo : Option ObjRef)
    (hsl : ∀ rb, rbo = some rb → ∃ sl, getReceiveSlots (Z := Unit) rcv (some rb) σ = ({(sl, σ)}, False)) :
    transferCaps (Z := Unit) mi [] ep rcv rbo σ = ({(⟨mi.miLength, 0, 0, mi.miLabel⟩, σ)}, False) := by
  cases rbo with
  | none =>
    unfold transferCaps
    rw [nd_bind_one (show getReceiveSlots (Z := Unit) rcv none σ = ({([], σ)}, False) from rfl), nd_pure_bind']
    rfl
  | some rb =>
    obtain ⟨sl, hs⟩ := hsl rb rfl
    unfold transferCaps
    rw [nd_bind_one hs, nd_pure_bind']
    rfl

/-- **`do_ipc_transfer`** of a sender without fault and no extra caps (x86 `doIpcTransfer_regs` /
`doIpcTransfer_recvBuf`): one outcome, from `copy_mrs`'s and the receive-slot lookup's. -/
theorem doIpcTransfer_xferA {σ : State Unit} {snd rcv : ObjRef} {xs xr : Tcb}
    (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr)) (hf : xs.tcbFault = none)
    (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (hcaps : grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
    {mrs : LengthType} {σc : State Unit} {xc : Tcb}
    (hcopy : copyMrs (Z := Unit) snd (ipcBufOfA false xs) rcv (ipcBufOfA true xr)
      (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength σ = ({(mrs, σc)}, False))
    (hkc : σc.kheap rcv = some (.tcb xc))
    (hsl : ∀ rb, ipcBufOfA true xr = some rb →
      ∃ sl, getReceiveSlots (Z := Unit) rcv (some rb) σc = ({(sl, σc)}, False)) :
    doIpcTransfer (Z := Unit) snd ep badge grant rcv σ =
      ({((), updK σc rcv (.tcb (setReg (setReg xc msg_info_register (messageInfoToData
        ⟨mrs, 0, 0, (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLabel⟩))
        badge_register badge)))}, False) := by
  unfold doIpcTransfer
  rw [nd_bind_one (lookupIpcBuffer_eqA hkr true), nd_bind_one (threadGet_eq _ hks), hf]
  dsimp only
  rw [nd_bind_one (lookupIpcBuffer_eqA hks false)]
  unfold doNormalTransfer
  rw [nd_bind_one (getMessageInfo_eqA hks)]
  have hlk : grant = true → Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Unit) snd (ipcBufOfA false xs)
      (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register))) (fun _ => pure []) σ =
      ({([], σ)}, False) := by
    intro hg
    refine catch_lookupExtraCaps_nilA ?_
    rcases hcaps with h | h | h
    · rw [hg] at h; cases h
    · exact Or.inl h
    · exact Or.inr h
  cases grant <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first | rw [nd_bind_one (hlk rfl)] | rw [nd_pure_bind']
  all_goals
    rw [nd_bind_one hcopy, nd_bind_one (transferCaps_nilA _ _ _ _ hsl)]
    unfold setMessageInfo
    rw [nd_bind_one (asUser_setRegister_eq _ _ hkc)]
    rw [asUser_setRegister_eq (x := setReg xc msg_info_register (messageInfoToData
        ⟨mrs, 0, 0, (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLabel⟩)) _ _
        (by simp only [updK_kheap, Function.update_self])]
    simp only [updK, Function.update_idem]

/-- A TCB that differs from `x` in its user context only stays so after a register write. -/
theorem setReg_withA {x y : Tcb} (h : y = { x with tcbArch := y.tcbArch }) (r : Register) (v : Word) :
    setReg y r v = { x with tcbArch := (setReg y r v).tcbArch } :=
  calc setReg y r v = setReg { x with tcbArch := y.tcbArch } r v := by rw [← h]
    _ = _ := rfl

end Spec

/-! ## The receive-slot lookup -/

section Slots
open Fl4SpecA64

theorem dmo_loadWord_eqA (σ : State Unit) (a : Word) (h : a.toNat % 8 = 0) :
    doMachineOp (Z := Unit) (loadWord a) σ = ({(loadWordAtA σ.machineState.underlyingMemory a, σ)}, False) := by
  unfold doMachineOp
  rw [nd_gets_bindA, loadWord_eqA _ _ h, nd_bind_singleA (selectF_oneA _ σ)]
  dsimp only
  rw [nd_modify_bindA]
  rfl

/-- The spec's cap-transfer words: words 125–127 of the receive buffer (x86 `loadCapTransfer_eq`). -/
theorem loadCapTransfer_eqA {σ : State Unit} {rb : Word} (hal : ∀ k, k < 128 → (bufAddr rb k).toNat % 8 = 0) :
    loadCapTransfer (Z := Unit) rb σ =
      ({(⟨dataToCptr (loadWordAt σ.machineState.underlyingMemory (bufAddr rb 125)),
          dataToCptr (loadWordAt σ.machineState.underlyingMemory (bufAddr rb 126)),
          loadWordAt σ.machineState.underlyingMemory (bufAddr rb 127)⟩, σ)}, False) := by
  unfold loadCapTransfer captransferFromWords
  rw [nd_pure_bind']
  have e0 : rb + BitVec.ofNat 64 (msgMaxLength + msgMaxExtraCaps + 2) * BitVec.ofNat 64 wordSize =
      bufAddr rb 125 := by
    unfold bufAddr; congr 1
  have e1 : bufAddr rb 125 + BitVec.ofNat 64 wordSize = bufAddr rb 126 := by
    unfold bufAddr; rw [BitVec.add_assoc]; congr 1
  have e2 : bufAddr rb 125 + 2 * BitVec.ofNat 64 wordSize = bufAddr rb 127 := by
    unfold bufAddr; rw [BitVec.add_assoc]; congr 1
  rw [e0, e1, e2, nd_bind_one (dmo_loadWord_eqA σ _ (hal 125 (by omega))),
    nd_bind_one (dmo_loadWord_eqA σ _ (hal 126 (by omega))), nd_bind_one (dmo_loadWord_eqA σ _ (hal 127 (by omega)))]
  rfl

/-- `empty_on_failure` of a computation with one outcome that keeps the state. -/
theorem emptyOnFailure_oneA {α F : Type} {m : Fl4Spec.NonDetE (State Unit) F (List α)} {σ : State Unit}
    (h : ∃ e, m.run σ = ({(e, σ)}, False)) : ∃ l, emptyOnFailure (Z := Unit) m σ = ({(l, σ)}, False) := by
  obtain ⟨e, he⟩ := h
  unfold emptyOnFailure Fl4Spec.NonDetE.catch
  rw [nd_bind_one' he]
  cases e <;> exact ⟨_, rfl⟩

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **l4v `get_receive_slots t (Some rb)` has one outcome and keeps the state** (x86 `EpBufMapHyps.recvSlots`, a
premise there), at a state `StateRelA`-related with `SlotsValidA`: the root lookup (`lookup_slot_refinesA`), the
target slot (`lookup_slot_for_cnode_op_refinesA`) and the slot's cap (`StateRelA.slot_capA`) each have one outcome. -/
theorem getReceiveSlots_oneA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (s : S) (σ : State Unit)
    (hR : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) {t : U64} (ht : th t = some .tcb)
    {rb : Word} (hal : (bufAddr rb 0).toNat % 8 = 0) :
    ∃ sl, getReceiveSlots (Z := Unit) (specPtr t) (some rb) σ = ({(sl, σ)}, False) := by
  have hal' : ∀ k, k < 128 → (bufAddr rb k).toNat % 8 = 0 := fun k hk => bufAddr_align hal k hk
  simp only [getReceiveSlots]
  rw [nd_bind_one (loadCapTransfer_eqA hal')]
  apply emptyOnFailure_oneA
  dsimp only
  obtain ⟨r0, -, e0, he0, hrel0⟩ := spec_existsA (lookup_slot_refinesA th s σ hR hV t ht
    ⟨loadWordAt σ.machineState.underlyingMemory (bufAddr rb 125)⟩)
  have he0' : (lookupSlotForThread (Z := Unit) (specPtr t)
      (dataToCptr (loadWordAt σ.machineState.underlyingMemory (bufAddr rb 125)))).run σ = ({(e0, σ)}, False) := he0
  generalize loadWordAt σ.machineState.underlyingMemory (bufAddr rb 125) = w5 at he0' ⊢
  generalize loadWordAt σ.machineState.underlyingMemory (bufAddr rb 126) = w6
  generalize loadWordAt σ.machineState.underlyingMemory (bufAddr rb 127) = w7
  cases e0 with
  | error lf =>
    have h1 : (lookupCap (Z := Unit) (specPtr t) (dataToCptr w5)).run σ = ({(.error lf, σ)}, False) := by
      unfold lookupCap; exact run_bind_errorA he0' _
    have hu1 : (unifyFailure (Z := Unit) (lookupCap (Z := Unit) (specPtr t) (dataToCptr w5))).run σ =
        ({(.error (), σ)}, False) := by
      unfold unifyFailure; rw [run_handleE_errA h1]; rfl
    exact ⟨_, run_bind_errorA hu1 _⟩
  | ok v =>
    obtain ⟨sl, rest⟩ := v
    obtain ⟨p, hp1, hp, -⟩ := hrel0.2
    obtain ⟨a, hca, hg⟩ := hR.slot_capA hp1 hp
    have hcv : CapValidA th (capAtA (L.mem s) (cslotAddrA sl)) := hV _ (AbsSlotA.isSlot hPl ⟨p, hp1, Or.inl hp⟩)
    have h1 : (lookupCap (Z := Unit) (specPtr t) (dataToCptr w5)).run σ = ({(.ok a, σ)}, False) := by
      unfold lookupCap; rw [run_bind_okA he0']; exact run_liftEA hg
    have hu1 : (unifyFailure (Z := Unit) (lookupCap (Z := Unit) (specPtr t) (dataToCptr w5))).run σ =
        ({(.ok a, σ)}, False) := run_handleE_okA h1
    rw [run_bind_okA hu1]
    try dsimp only
    obtain ⟨r1, -, e1, he1, hrel1⟩ := spec_existsA (lookup_slot_for_cnode_op_refinesA th s σ hR hV false _ a hca hcv
      ⟨w6⟩ ⟨w7⟩)
    have he1' : (lookupTargetSlot (Z := Unit) a (dataToCptr w6) (unat w7)).run σ = ({(e1, σ)}, False) := he1
    cases e1 with
    | error e' =>
      have hu2 : (unifyFailure (Z := Unit) (lookupTargetSlot (Z := Unit) a (dataToCptr w6) (unat w7))).run σ =
          ({(.error (), σ)}, False) := by
        unfold unifyFailure; rw [run_handleE_errA he1']; rfl
      exact ⟨_, run_bind_errorA hu2 _⟩
    | ok sl2 =>
      cases r1 with
      | Err _ => exact hrel1.elim
      | Ok _ =>
        obtain ⟨-, p2, h21, h22, -⟩ := hrel1
        obtain ⟨a2, -, hg2⟩ := hR.slot_capA h21 h22
        have hu2 : (unifyFailure (Z := Unit) (lookupTargetSlot (Z := Unit) a (dataToCptr w6) (unat w7))).run σ =
            ({(.ok sl2, σ)}, False) := run_handleE_okA he1'
        rw [run_bind_okA hu2]
        try dsimp only
        rw [run_bind_okA (run_liftEA hg2)]
        try dsimp only
        unfold Fl4Spec.NonDetE.whenE
        by_cases hn : a2 = .nullCap
        · rw [if_neg (fun h => h hn)]
          exact ⟨_, (run_bind_okA (show (pure () : Fl4Spec.NonDetE (State Unit) Unit Unit).run σ =
            ({(.ok (), σ)}, False) from rfl) _).trans rfl⟩
        · rw [if_pos hn]
          exact ⟨_, run_bind_errorA (run_throwErrorA _ σ) _⟩

end Slots

/-! ## `StateRelA` across the copy -/

section Frame
open Fl4SpecA64

/-- **`StateRelA` across a step that changes a TCB's user context only and no cap word of a slot.** -/
theorem _root_.Fl4ProofsA64.P3.StateRelA.xferA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) {mem mem' : U64 → U64}
    {σ σ' : State Unit} (hR : StateRelA th mem σ)
    (hc : ∀ y, IsSlotA th y → mem' y = mem y ∧
      mem' (core.num.U64.wrapping_add y 8#u64) = mem (core.num.U64.wrapping_add y 8#u64))
    {p : ObjRef} {x y : Tcb} (hk : σ.kheap p = some (.tcb x)) (hy : y = { x with tcbArch := y.tcbArch })
    (hσ : σ'.kheap = Function.update σ.kheap p (some (.tcb y))) : StateRelA th mem' σ' := by
  have hR' : StateRelA th mem' σ := hR.congrA fun z hz => by
    obtain ⟨h1, h2⟩ := hc z (slotW_isSlot hPl hz)
    unfold capAtA; rw [h1, h2]
  refine ⟨fun q r hq => ?_, fun t ht => ?_⟩
  · obtain ⟨cs, h1, h2, h3⟩ := hR'.cnode q r hq
    have hne : specPtr q ≠ p := fun e => by rw [e, hk] at h1; cases h1
    exact ⟨cs, by rw [hσ, Function.update_of_ne hne, h1], h2, h3⟩
  · obtain ⟨z, h1, h2⟩ := hR'.tcb t ht
    by_cases e : specPtr t = p
    · rw [e, hk] at h1
      cases h1
      refine ⟨y, by rw [hσ, e, Function.update_self], fun i hi => ?_⟩
      rw [hy]; exact h2 i hi
    · exact ⟨z, by rw [hσ, Function.update_of_ne e, h1], h2⟩

theorem slotsValid_xferA {th : TypedHeapA} {mem mem' : U64 → U64}
    (hV : SlotsValidA th mem)
    (hc : ∀ y, IsSlotA th y → mem' y = mem y ∧
      mem' (core.num.U64.wrapping_add y 8#u64) = mem (core.num.U64.wrapping_add y 8#u64)) :
    SlotsValidA th mem' := fun y hy => by
  have h := hV y hy
  obtain ⟨h1, h2⟩ := hc y hy
  unfold capAtA at h ⊢; rw [h1, h2]; exact h

/-- A word no IPC write touches is neither a message register of the receiver nor a tracked buffer word. -/
theorem not_rcv_bufA {T E R : Set U64} {Bf : Set (U64 × Word)} {rcv b : U64} (hr : rcv ∈ T) (hra : TcbAddr rcv)
    (h : ¬ EWrite T E R Bf b) : ¬ RcvMRA rcv b ∧ ¬ BufW Bf b := by
  refine ⟨fun ⟨r, _, hv⟩ => h ?_, fun hb => h (Or.inr (Or.inr (Or.inr hb)))⟩
  have e : b = regA rcv (regIdxA r) := UScalar.eq_of_val_eq hv
  exact Or.inr (Or.inr (Or.inl ⟨rcv, hr, Or.inl (by rw [e]; exact twf_reg hra r)⟩))

end Frame

/-! ## FL4's transfer -/

section Fl4
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem and127A {n : U64} (hn : n.val < 128) : (n &&& 127#u64).bv = n.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [UScalar.bv_and, BitVec.toNat_and]
  have : (UScalar.bv (127#u64 : U64)).toNat = 2 ^ 7 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt hn

/-- `to_word` of a message info without caps (x86 `to_word_spec`). -/
theorem to_word_specA (lab n : U64) (hn : n.val < 128) :
    msginfo.MessageInfo.to_word { label := lab, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n } ⦃ v =>
      v.bv = Fl4SpecA64.messageInfoToData ⟨n.bv, 0, 0, lab.bv &&& Fl4SpecA64.mask Fl4SpecA64.msgLabelBits⟩ ⦄ := by
  unfold msginfo.MessageInfo.to_word
  step*
  simp only [Fl4SpecA64.messageInfoToData, mask52A]
  have h8 : i8.bv = n.bv := i8_post1.trans ((UScalar.bv_and n 127#u64).symm.trans (and127A hn))
  have z : UScalar.bv (0#u64 : U64) = 0#64 := rfl
  simp only [UScalar.bv_or, i7_post1, i4_post1, i6_post1, i5_post1, i3_post1, i2_post1, i1_post1, i_post1, h8, z,
    BitVec.zero_and, BitVec.zero_shiftLeft, BitVec.or_zero]
  have z7 : ((0 : BitVec 64) <<< 7) = 0 := by decide
  have z9 : ((0 : BitVec 64) <<< 9) = 0 := by decide
  have o : ∀ x : BitVec 64, (x ||| (0 : BitVec 64)) = x := fun x => by simp
  rw [z7, z9, o, o]
  rfl

/-- `set_msg_info` of a message info without caps (x86 `set_msg_info_spec`). -/
theorem set_msg_info_specA (s : S) (t : obj.Tcb) (lab n : U64) (hn : n.val < 128) :
    msg.set_msg_info st s t { label := lab, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n } ⦃ s' =>
      ∃ v : U64, s' = L.wr s (regA t layout.reg.MSG_INFO) v ∧
        v.bv = Fl4SpecA64.messageInfoToData ⟨n.bv, 0, 0, lab.bv &&& Fl4SpecA64.mask Fl4SpecA64.msgLabelBits⟩ ⦄ := by
  unfold msg.set_msg_info
  refine WP.spec_bind (to_word_specA lab n hn) ?_
  rintro v hv
  rw [set_reg_eqA, WP.spec_ok]
  exact ⟨v, rfl, hv⟩

/-- `lookup_extra_caps` with no buffer or no extra caps finds none (x86 `lookup_extra_caps_none`). -/
theorem lookup_extra_caps_noneA (s : S) (t buf : U64) (info : msginfo.MessageInfo)
    (h : buf = 0#u64 ∨ info.extra_caps = 0#u64) :
    ipc.lookup_extra_caps st s t buf info ⦃ r => r = .Ok ipc.NO_EXTRA_CAPS ⦄ := by
  unfold ipc.lookup_extra_caps
  by_cases hb : buf = 0#u64
  · simp [hb]
  · simp only [hb, ↓reduceIte]
    have he : info.extra_caps = 0#u64 := h.resolve_left hb
    unfold ipc.lookup_extra_caps_loop
    apply loop.spec_decr_nat (measure := fun _ => 0) (inv := fun x => x.1 = ipc.NO_EXTRA_CAPS)
    · rintro ⟨caps, i⟩ hc
      simp only at hc
      subst hc
      unfold ipc.lookup_extra_caps_loop.body
      have : ¬ i < info.extra_caps := by rw [he]; intro h'; have := (gt_iff_val).1 h'; simp at this
      simp [this]
    · rfl

/-- `transfer_caps` without extra caps: the message info with no caps, the state unchanged (x86
`transfer_caps_noextra`). -/
theorem transfer_caps_noextraA (s : S) (info : msginfo.MessageInfo) (ep : U64) (receiver : obj.Tcb) (rb : U64) :
    ipc.transfer_caps st s info ipc.NO_EXTRA_CAPS ep receiver rb ⦃ r =>
      r = ({ label := info.label, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := info.length }, s) ⦄ := by
  unfold ipc.transfer_caps msginfo.MessageInfo.new
  rw [bind_ok, exAtA_idx0, bind_ok, exAtA_none 0 (by omega)]
  simp [obj.Slot.is_null]

variable {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}

open Fl4SpecA64 in
/-- **`copy_mrs` with or without a receive buffer** (`copy_mrs_relA`, or the first loop only). -/
theorem copy_mrs_anyA (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S) (σ : State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T)
    (hne : snd ≠ rcv) {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr)) {rbw : U64} {rbo : Option ObjRef}
    (hrw : (rbo = none ∧ rbw = 0#u64) ∨ (∃ br ∈ Bf, rbo = some br.2 ∧ rbw = br.1 ∧ br.1 ≠ 0#u64))
    (hu : ∀ rp, rbo = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ) {sw : U64} {sb : Option ObjRef}
    (hsw : (sb = none ∧ sw = 0#u64) ∨ (∃ bs ∈ Bf, sb = some bs.2 ∧ sw = bs.1 ∧ bs.1 ≠ 0#u64))
    (n : U64) (hn : n.val ≤ 120) :
    msg.copy_mrs st s snd sw rcv rbw n ⦃ r => ∃ σc, copyMrs (Z := Unit) (specPtr snd) sb (specPtr rcv) rbo
        n.bv σ = ({(r.1.bv, σc)}, False) ∧
      σc.kheap = Function.update σ.kheap (specPtr rcv) (some (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs
        (msg_registers.take n.val)))) ∧
      EpStateRel T E R Bf (L.mem r.2) σc ∧ SR r.2 σc ∧
      Agree (L.mem s) (L.mem r.2) (fun b => ¬ RcvMRA rcv b ∧ ¬ BufW Bf b) ∧ r.1.val ≤ 120 ∧
      WritesIn st s r.2 (EWrite T E R Bf) ∧ EpStep σ σc ⦄ := by
  rcases hrw with ⟨rfl, rfl⟩ | ⟨br, hbr, rfl, rfl, hbr0⟩
  · have hne' : specPtr snd ≠ specPtr rcv := fun h => hne (specPtr_inj h)
    refine WP.spec_mono (copy_mrs_norecvA (L := L) hP s hs hr hne sw n) ?_
    rintro ⟨i, s1⟩ ⟨hi, hregs, hag, hw⟩
    obtain ⟨hR1, hS1⟩ := loop0_relA hO hP hR hSR hs hr hks hkr n.val hregs hag hw
    have hun : unat n.bv = n.val := rfl
    refine ⟨updK σ (specPtr rcv) (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs (msg_registers.take n.val))),
      ?_, rfl, hR1, hS1, hag.mono fun b hb => hb.1, by show i.val ≤ 120; have : i.val = min n.val 4 := hi; omega, hw,
      (copyRegs_step hkr _ _).1⟩
    rw [copyMrs_noRecvBufA hne' hks hkr _ _, hun]
    congr
    exact (xfer_lenA (by rw [hi]; rfl)).symm
  · exact copy_mrs_relA hO hP s σ hR hSR hs hr hne hks hkr hbr hbr0 (hu _ rfl) hsw n hn

/-- The lookup of a TCB's buffer, as the case split `copy_mrs` takes. -/
theorem buf_caseA {w : U64} {o : Option Fl4SpecA64.ObjRef} (h0 : w = 0#u64 ↔ o = none)
    (hm : ∀ sb, o = some sb → (w, sb) ∈ Bf) :
    (o = none ∧ w = 0#u64) ∨ (∃ bs ∈ Bf, o = some bs.2 ∧ w = bs.1 ∧ bs.1 ≠ 0#u64) := by
  cases h : o with
  | none => exact Or.inl ⟨rfl, h0.2 h⟩
  | some sb =>
    exact Or.inr ⟨(w, sb), hm sb h, rfl, rfl, fun e => by have := h0.1 e; rw [h] at this; cases this⟩

variable {A : Type} {ar : machine.Arch A}

open Fl4SpecA64 in
/-- **FL4's `do_ipc_transfer` refines l4v `do_ipc_transfer`** for a sender without fault and no extra caps, with or
without IPC buffers (x86 `do_ipc_transfer_regs` / `do_ipc_transfer_buf`; module docstring): one spec outcome, the
relation and `SR` kept, only the receiver's registers and tracked buffer words written, the receiver changed in its
user context only. -/
theorem do_ipc_transfer_relA (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) {th : TypedHeapA} {kb : U64}
    (hPl : PlaceA th kb) (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (hC : BufCover st T Bf s σ)
    (hNative : BufNativeA T (L.mem s))
    {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T) (hne : snd ≠ rcv) (hts : th snd = some .tcb)
    (htr : th rcv = some .tcb) {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr)) (hf : xs.tcbFault = none)
    (hu : ∀ rp, ipcBufOfA true xr = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hoff : ∀ y, IsSlotA th y → ¬ EWrite T E R Bf y ∧ ¬ EWrite T E R Bf (core.num.U64.wrapping_add y 8#u64))
    (ep badge : U64) (grant : Bool)
    (hcaps : grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
    (epo : Option ObjRef) :
    ipc.do_ipc_transfer st ar s a snd ep badge grant rcv ⦃ s' => ∃ σ',
      doIpcTransfer (Z := Unit) (specPtr snd) epo badge.bv grant (specPtr rcv) σ = ({((), σ')}, False) ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧
      Agree (L.mem s) (L.mem s') (fun b => ¬ RcvRegA rcv b ∧ ¬ BufW Bf b) ∧ WritesIn st s s' (EWrite T E R Bf) ∧
      EpStep σ σ' ∧ (∀ p, p ≠ specPtr rcv → σ'.kheap p = σ.kheap p) ∧
      ∃ x', σ'.kheap (specPtr rcv) = some (.tcb x') ∧ x' = { xr with tcbArch := x'.tcbArch } ⦄ := by
  have hra := hP.tcb rcv hr
  have hxs := hR.at_tcb hs hks
  have hwmi : (L.mem s (regWA snd layout.reg.MSG_INFO)).bv = xs.tcbArch.tcbContext.userRegs msg_info_register := by
    rw [← regIdxA_msgInfo]; exact hxs.regs _
  unfold ipc.do_ipc_transfer
  refine WP.spec_bind (lookup_buf_full s σ hSt htr hr hkr hC hNative true) ?_
  rintro rbw ⟨hrw0, hrwB⟩
  step with obj.Tcb.fault_type.spec as ⟨ft, hft⟩
  have hft0 : ft = fl4_abi.consts.fault.NullFault := by
    rw [hft, hxs.fault0.2 hf]; unfold fl4_abi.consts.fault.NullFault; rfl
  rw [if_pos hft0]
  refine WP.spec_bind (lookup_buf_full s σ hSt hts hs hks hC hNative false) ?_
  rintro sw ⟨hsw0, hswB⟩
  unfold ipc.do_normal_transfer
  refine WP.spec_bind (msg_info_specA (L := L) s snd) ?_
  rintro tag ⟨hlab, hlen, hext, hle⟩
  have hex : (if grant = true then (do
        let r ← ipc.lookup_extra_caps st s snd sw tag
        match r with
        | core.result.Result.Ok e => ok e
        | core.result.Result.Err _ => ok ipc.NO_EXTRA_CAPS)
      else ok ipc.NO_EXTRA_CAPS) ⦃ e => e = ipc.NO_EXTRA_CAPS ⦄ := by
    cases grant with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      have hc : sw = 0#u64 ∨ tag.extra_caps = 0#u64 := by
        rcases hcaps with h | h | h
        · cases h
        · exact Or.inl (hsw0.2 h)
        · right
          have h' : tag.extra_caps.bv.toNat = 0 := by rw [hext, hwmi]; exact h
          exact UScalar.eq_of_val_eq h'
      refine WP.spec_bind (lookup_extra_caps_noneA s snd sw tag hc) ?_
      rintro r rfl
      simp
  refine WP.spec_bind hex ?_
  rintro extra rfl
  refine WP.spec_bind (copy_mrs_anyA hO hP s σ hR hSR hs hr hne hks hkr (buf_caseA hrw0 hrwB) hu
    (buf_caseA hsw0 hswB) tag.length hle) ?_
  rintro ⟨n, s1⟩ ⟨σc, hcopy, hkcf, hRc, hSc, hAc, hn, hWc, hEc⟩
  simp only at hcopy hkcf hRc hSc hAc hn hWc
  set x1 := copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs (msg_registers.take tag.length.val) with hx1
  have hkc : σc.kheap (specPtr rcv) = some (.tcb x1) := by rw [hkcf]; simp
  refine WP.spec_bind (transfer_caps_noextraA s1 tag ep rcv rbw) ?_
  rintro ⟨out, s2⟩ hout
  simp only [Prod.mk.injEq] at hout
  obtain ⟨rfl, h2⟩ := hout
  subst s2
  show (do
    let s3 ← msg.set_msg_info st s1 rcv
      { label := tag.label, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n }
    obj.Tcb.set_reg st rcv s3 layout.reg.BADGE badge) ⦃ _ ⦄
  refine WP.spec_bind (set_msg_info_specA s1 rcv tag.label n (by omega)) ?_
  rintro s3 ⟨v, hs3, hv⟩
  rw [set_reg_eqA, WP.spec_ok]
  subst hs3
  -- the receive slots, at the state after the copy
  have hmem : ∀ y, IsSlotA th y → L.mem s1 y = L.mem s y ∧
      L.mem s1 (core.num.U64.wrapping_add y 8#u64) = L.mem s (core.num.U64.wrapping_add y 8#u64) := by
    intro y hy
    have hal : Aligned y := by have := (IsSlotA.al32 hPl hy).1; unfold Aligned; omega
    exact ⟨hAc y hal (not_rcv_bufA hr hra (hoff y hy).1),
      hAc _ (wa_al hal (by simp)) (not_rcv_bufA hr hra (hoff y hy).2)⟩
  have hStc : StateRelA th (L.mem s1) σc := hSt.xferA hPl hmem hkr (copyRegsTcbA_other _ _ _) hkcf
  have hVc : SlotsValidA th (L.mem s1) := slotsValid_xferA hV hmem
  have hsl : ∀ rb, ipcBufOfA true xr = some rb →
      ∃ sl, getReceiveSlots (Z := Unit) (specPtr rcv) (some rb) σc = ({(sl, σc)}, False) := by
    intro rb hrb
    have hm := hrwB rb hrb
    exact getReceiveSlots_oneA hPl s1 σc hStc hVc htr (hR.buf (rbw, rb) hm 0#u64 (by decide)).2
  -- the spec
  have hlenw : tag.length.bv = (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength := by
    rw [hlen, hwmi]
  rw [hlenw] at hcopy
  have hspec := doIpcTransfer_xferA hks hkr hf epo badge.bv grant hcaps hcopy hkc hsl
  -- the two register writes
  obtain ⟨hR2, hW2, hS2⟩ := write_reg_rel hP s1 _ hRc hr hkc msg_info_register v
  rw [regIdxA_msgInfo] at hR2 hW2
  have hkc2 : (updK σc (specPtr rcv) (.tcb (setReg x1 msg_info_register v.bv))).kheap (specPtr rcv) =
      some (.tcb (setReg x1 msg_info_register v.bv)) := by simp
  obtain ⟨hR3, hW3, hS3⟩ := write_reg_rel hP _ _ hR2 hr hkc2 badge_register badge
  rw [regIdxA_badge] at hR3 hW3
  have hSR2 := hO.stable _ _ _ _ hSc hW2 hS2 (NoBlockE.tcbK hkc _ rfl rfl)
  have hSR3 := hO.stable _ _ _ _ hSR2 hW3 hS3 (NoBlockE.tcbK hkc2 _ rfl rfl)
  have hvx : v.bv = messageInfoToData ⟨n.bv, 0, 0,
      (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLabel⟩ := by
    rw [hv]; congr 2; rw [hlab, hwmi]; rfl
  have hfin : updK (updK σc (specPtr rcv) (.tcb (setReg x1 msg_info_register v.bv))) (specPtr rcv)
      (.tcb (setReg (setReg x1 msg_info_register v.bv) badge_register badge.bv)) =
      updK σc (specPtr rcv) (.tcb (setReg (setReg x1 msg_info_register (messageInfoToData
        ⟨n.bv, 0, 0, (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLabel⟩))
        badge_register badge.bv)) := by
    simp only [updK, Function.update_idem]; rw [hvx]
  rw [hfin] at hR3 hSR3 hS3
  refine ⟨_, hspec, hR3, hSR3, ?_, (hWc.trans (hW2.trans hW3)).mono fun b h => by
      rcases h with h | h | h <;> exact h, hEc.trans (hS2.trans hS3), ?_, ?_⟩
  · intro b hb hn'
    have hn1 : ¬ RcvMRA rcv b := fun ⟨r, _, h⟩ => hn'.1 ⟨r, h⟩
    rw [← regIdxA_badge, ← regIdxA_msgInfo,
      rd_wr_ne (a_reg hra badge_register).1 hb (fun h => hn'.1 ⟨badge_register, by rw [← h]⟩),
      rd_wr_ne (a_reg hra msg_info_register).1 hb (fun h => hn'.1 ⟨msg_info_register, by rw [← h]⟩)]
    exact hAc b hb ⟨hn1, hn'.2⟩
  · intro p hp
    rw [updK_kheap, Function.update_of_ne hp, hkcf, Function.update_of_ne hp]
  · exact ⟨_, by rw [updK_kheap, Function.update_self],
      setReg_withA (setReg_withA (copyRegsTcbA_other xr _ _) _ _) _ _⟩

end Fl4

end

end Fl4ProofsA64.P3.Endp
