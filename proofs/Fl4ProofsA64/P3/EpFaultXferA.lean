/-
P3 (aarch64, A64-P3-IPC gen 10, ruling item 2): **FL4's `do_fault_transfer` and the fault branch of
`do_ipc_transfer`** (x86 `P3/EpFault`'s `do_fault_transfer_full` / `_gen`, `P3/EpFaultMore`'s `FaultOK` /
`do_fault_transfer_rel` / `do_ipc_transfer_fault` and `P3/EpFaultNone`'s twins, one proof for both receivers).

* `set_mr_writesA`, **`MsgLawA.withW`**: the message invariant with the writes kept in `EWrite` (`WritesIn`).
* `faultTcbA`; **`do_fault_transfer_tailA`**: after `set_mrs_fault` has written `ms` under a state `σm` (the spec's
  state after `set_mrs`), the label (the fault type word), `set_msg_info` and the badge give
  `updK σm rcv (faultTcbA …)`, `EpStateRel ∧ SR` kept.
* **`do_fault_transfer_msgA`**: one fault message (`make_fault_msg`'s outcome, the arm's `set_mrs_fault` on every
  `MsgLawA`), with or without a receive buffer, against l4v `do_fault_transfer` (`doFaultTransfer_eqA` / `_eqNA`).
* **`FaultOKA`** (case selectors) and **`do_fault_transfer_relA`**: every fault kind but a timeout of a sender with
  an SC (`EpFaultTmoA`) and a VGIC maintenance fault without an index (FL4 differs from seL4, see `EpFaultMoreA`).
* **`do_ipc_transfer_faultA`** (the fault branch) and **`do_ipc_transfer_anyA`** (both branches of
  `do_ipc_transfer`, gen 9's `do_ipc_transfer_relA` for the other): one spec outcome, the post of
  `do_ipc_transfer_relA`.

Hypotheses: as `do_ipc_transfer_relA` (`PlaceA` / `StateRelA` / `BufCover` for the receive-buffer lookup, `hu`), the
sender's fault and `FaultOKA` (case selectors). No named premise.
-/
import Fl4ProofsA64.P3.EpFaultMoreA
import Fl4ProofsA64.P3.EpXferA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

noncomputable section

section Fl4
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}

/-- `set_mr` writes inside `EWrite` (the receiver's registers or a tracked buffer word). -/
theorem set_mr_writesA (hP : EPlaced T E R Bf) {rcv : U64} (hr : rcv ∈ T) {buf : U64}
    (hbw : buf = 0#u64 ∨ ∃ bp ∈ Bf, buf = bp.1) (s : S) (i : U64) (hi : i.val < 120) (v : U64) :
    ∃ r, msg.set_mr st s rcv buf i v = ok r ∧ WritesIn st s r.2 (EWrite T E R Bf) := by
  have hra := hP.tcb rcv hr
  by_cases h4 : i.val < 4
  · refine ⟨_, set_mr_reg s rcv buf i v h4, ?_⟩
    have ha := a_reg hra (mrIdx i.val)
    exact (writesIn_wr ha.1).mono fun b e => by
      rw [e]; exact Or.inr (Or.inr (Or.inl ⟨rcv, hr, Or.inl (twf_reg hra _)⟩))
  · rcases hbw with rfl | ⟨bp, hb, rfl⟩
    · exact ⟨_, set_mr_nobuf s rcv i v (by omega), WritesIn.refl _ _⟩
    · by_cases hb0 : bp.1 = 0#u64
      · rw [hb0]; exact ⟨_, set_mr_nobuf s rcv i v (by omega), WritesIn.refl _ _⟩
      · refine ⟨_, set_mr_buf s rcv bp.1 i v (by omega) hb0, ?_⟩
        have hk : (core.num.U64.wrapping_add i 1#u64).val < 128 := by
          simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
        have hw : BufW Bf (bufW bp.1 (core.num.U64.wrapping_add i 1#u64)) := ⟨bp, hb, _, hk, rfl⟩
        exact (writesIn_wr (hP.balign _ hw)).mono fun b e => by rw [e]; exact Or.inr (Or.inr (Or.inr hw))

/-- A message invariant with the writes kept in `EWrite` since its start. -/
theorem MsgLawA.withW (hP : EPlaced T E R Bf) {I : S → List Fl4SpecA64.Word → Prop} {rcv buf : U64}
    {g : Nat → Nat} {s : S} (hM : MsgLawA st Bf I rcv buf g s) (hr : rcv ∈ T)
    (hbw : buf = 0#u64 ∨ ∃ bp ∈ Bf, buf = bp.1) :
    MsgLawA st Bf (fun s' ms => I s' ms ∧ WritesIn st s s' (EWrite T E R Bf)) rcv buf g s := by
  refine ⟨fun s' ms hI i hi hi' v => ?_, fun hb s' ms ys hI h4 => ⟨hM.ext hb s' ms ys hI.1 h4, hI.2⟩,
    ⟨hM.start, WritesIn.refl _ _⟩, fun s' ms hI => hM.agree s' ms hI.1⟩
  obtain ⟨r, he, hw⟩ := set_mr_writesA (L := L) hP hr hbw s' i hi' v
  have h := hM.set s' ms hI.1 i hi hi' v
  rw [he, WP.spec_ok] at h ⊢
  exact ⟨h.1, h.2, hI.2.trans1 hw⟩

open Fl4SpecA64 in
/-- The receiver after a fault message `ms` of label `label` and length `n` and the badge `b`. -/
def faultTcbA (xr : Tcb) (ms : List Word) (label : Data) (n : Nat) (b : Word) : Tcb :=
  setReg (setReg (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms)) msg_info_register
    (messageInfoToData ⟨natToLen n, 0, 0, label⟩)) badge_register b

theorem faultTcbA_with (xr : Fl4SpecA64.Tcb) (ms : List Fl4SpecA64.Word) (label : Fl4SpecA64.Data) (n : Nat)
    (b : Fl4SpecA64.Word) : faultTcbA xr ms label n b = { xr with tcbArch := (faultTcbA xr ms label n b).tcbArch } :=
  setReg_withA (setReg_withA rfl _ _) _ _

variable {A : Type} {ar : machine.Arch A}

open Fl4SpecA64 in
/-- **The tail of `do_fault_transfer`** (x86 `do_fault_transfer_full`): after `set_mrs_fault` has written `ms`
(length `n`) under the spec state `σm`, the label and the badge. -/
theorem do_fault_transfer_tailA (hO : SchedOpsE0A st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S) (a : A)
    {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T) (hne : snd ≠ rcv) {Q : S → Prop} {σm : State Unit} {xr : Tcb}
    {ms : List Word}
    (hkσm : σm.kheap (specPtr rcv) = some (.tcb (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms))))
    {label : Data}
    (hlab : (L.mem s (tFaultA snd)).bv &&& mask msgLabelBits = label) {n : Nat} (hn : n < 128) {buf : U64}
    (hset : faults.set_mrs_fault st ar s a snd rcv buf ⦃ r => r.1.val = n ∧ EpStateRel T E R Bf (L.mem r.2) σm ∧
      SR r.2 σm ∧ ∃ s0, Q s0 ∧ L.mem s0 (tFaultA snd) = L.mem s (tFaultA snd) ∧
        Agree (L.mem s0) (L.mem r.2) (fun b => ¬ RcvRegA rcv b ∧ ¬ BufW Bf b) ∧
        WritesIn st s0 r.2 (EWrite T E R Bf) ⦄) (badge : U64) :
    ipc.do_fault_transfer st ar s a badge snd rcv buf ⦃ s' =>
      EpStateRel T E R Bf (L.mem s') (updK σm (specPtr rcv) (.tcb (faultTcbA xr ms label n badge.bv))) ∧
      SR s' (updK σm (specPtr rcv) (.tcb (faultTcbA xr ms label n badge.bv))) ∧
      (∃ s0, Q s0 ∧ Agree (L.mem s0) (L.mem s') (fun b => ¬ RcvRegA rcv b ∧ ¬ BufW Bf b) ∧
        WritesIn st s0 s' (EWrite T E R Bf)) ∧
      EpStep σm (updK σm (specPtr rcv) (.tcb (faultTcbA xr ms label n badge.bv))) ⦄ := by
  have hra := hP.tcb rcv hr
  have hsa := hP.tcb snd hs
  unfold ipc.do_fault_transfer
  refine WP.spec_bind hset ?_
  rintro ⟨sent, s1⟩ ⟨hn1, hR1, hS1, s0, hQ, h0f, hA1, hW1⟩
  step with obj.Tcb.fault_type.spec as ⟨ft, hft⟩
  rw [snd_word_eqA hP hs hr hne hA1 (a_fault hsa), h0f] at hft
  subst hft
  unfold msginfo.MessageInfo.new
  rw [bind_ok]
  refine WP.spec_bind (set_msg_info_specA s1 rcv _ sent (by have : sent.val = n := hn1; omega)) ?_
  rintro s2 ⟨v, rfl, hv⟩
  rw [set_reg_eqA, WP.spec_ok]
  obtain ⟨hR2, hW2, hS2⟩ := write_reg_rel hP s1 _ hR1 hr hkσm msg_info_register v
  rw [regIdxA_msgInfo] at hR2 hW2
  have hk2 : (updK σm (specPtr rcv) (.tcb (setReg (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms))
      msg_info_register v.bv))).kheap (specPtr rcv) =
      some (.tcb (setReg (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms)) msg_info_register v.bv)) := by
    simp
  obtain ⟨hR3, hW3, hS3⟩ := write_reg_rel hP _ _ hR2 hr hk2 badge_register badge
  rw [regIdxA_badge] at hR3 hW3
  have hSR2 := hO.stable _ _ _ _ hS1 hW2 hS2 (NoBlockE.tcbK hkσm _ rfl rfl)
  have hSR3 := hO.stable _ _ _ _ hSR2 hW3 hS3 (NoBlockE.tcbK hk2 _ rfl rfl)
  have hvx : v.bv = messageInfoToData ⟨natToLen n, 0, 0, label⟩ := by
    rw [hv, hlab, bv_ofNat_valA sent hn1]; rfl
  have hfin : updK (updK σm (specPtr rcv) (.tcb (setReg (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms))
      msg_info_register v.bv))) (specPtr rcv) (.tcb (setReg (setReg (withRegs xr
      (mrRegs xr.tcbArch.tcbContext.userRegs ms)) msg_info_register v.bv) badge_register badge.bv)) =
      updK σm (specPtr rcv) (.tcb (faultTcbA xr ms label n badge.bv)) := by
    simp only [updK, Function.update_idem, faultTcbA]; rw [hvx]
  rw [hfin] at hR3 hSR3 hS3
  refine ⟨hR3, hSR3, ⟨s0, hQ, ?_, (hW1.trans (hW2.trans hW3)).mono fun b h => by rcases h with h | h | h <;> exact h⟩,
    hS2.trans hS3⟩
  intro b hb hn'
  rw [← regIdxA_badge, ← regIdxA_msgInfo,
    rd_wr_ne (a_reg hra badge_register).1 hb (fun h => hn'.1 ⟨badge_register, by rw [← h]⟩),
    rd_wr_ne (a_reg hra msg_info_register).1 hb (fun h => hn'.1 ⟨msg_info_register, by rw [← h]⟩)]
  exact hA1 b hb hn'

/-- The post of a transfer to `rcv` from `(s, σ)` (`do_ipc_transfer_relA`'s). -/
def XferPostA (T E R : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (SR : S → Fl4SpecA64.State Unit → Prop) (s : S)
    (σ : Fl4SpecA64.State Unit) (rcv : U64) (xr : Fl4SpecA64.Tcb) (s' : S) (σ' : Fl4SpecA64.State Unit) : Prop :=
  EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧
    Agree (L.mem s) (L.mem s') (fun b => ¬ RcvRegA rcv b ∧ ¬ BufW Bf b) ∧ WritesIn st s s' (EWrite T E R Bf) ∧
    EpStep σ σ' ∧ (∀ p, p ≠ specPtr rcv → σ'.kheap p = σ.kheap p) ∧
    ∃ x', σ'.kheap (specPtr rcv) = some (.tcb x') ∧ x' = { xr with tcbArch := x'.tcbArch }

open Fl4SpecA64 in
/-- **`do_fault_transfer` of one fault message** (x86 `do_fault_transfer_gen` and its no-buffer twin): with or
without a receive buffer, l4v `do_fault_transfer`'s one outcome. -/
theorem do_fault_transfer_msgA (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S) (a : A)
    (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {snd rcv : U64} (hs : snd ∈ T)
    (hr : rcv ∈ T) (hne : snd ≠ rcv) {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr)) {f : Fault} (hf : xs.tcbFault = some f) {label : Data}
    {ms : List Word} (hmsg : makeFaultMsg (Z := Unit) f (specPtr snd) σ = ({((label, ms), σ)}, False))
    (hlen : ms.length ≤ 120) (hlab : (L.mem s (tFaultA snd)).bv &&& mask msgLabelBits = label)
    {rbw : U64} {rbo : Option ObjRef}
    (hrw : (rbo = none ∧ rbw = 0#u64) ∨ (∃ br ∈ Bf, rbo = some br.2 ∧ rbw = br.1 ∧ br.1 ≠ 0#u64))
    (harm : ∀ (I : S → List Word → Prop) (g : Nat → Nat), MsgLawA st Bf I rcv rbw g s →
      faults.set_mrs_fault st ar s a snd rcv rbw ⦃ r => r.1.val = g ms.length ∧ I r.2 ms ⦄)
    (hu : ∀ rp, rbo = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ) (badge : U64) :
    ipc.do_fault_transfer st ar s a badge snd rcv rbw ⦃ s' => ∃ σ',
      doFaultTransfer (Z := Unit) badge.bv (specPtr snd) (specPtr rcv) rbo σ = ({((), σ')}, False) ∧
      XferPostA (L := L) T E R Bf SR s σ rcv xr s' σ' ⦄ := by
  rcases hrw with ⟨rfl, rfl⟩ | ⟨br, hbr, rfl, rfl, hbr0⟩
  · have hM := (msgLaw_nobuf (L := L) hO.to0 hP hR hSR hr hkr).withW hP hr (Or.inl rfl)
    refine WP.spec_mono (do_fault_transfer_tailA (Q := fun s0 => s0 = s) (σm := mrStateNA σ (specPtr rcv) xr ms) hO.to0 hP s a hs hr hne
      (mrStateNA_kheap _ _ _ _) hlab (n := min ms.length 4) (by omega)
      (WP.spec_mono (harm _ _ hM) fun r ⟨h1, h2, h3⟩ => ⟨h1, h2.1, h2.2.1, s, rfl, rfl, h2.2.2, h3⟩) badge) ?_
    rintro s' ⟨h1, h2, ⟨_, rfl, h3, h4⟩, h5⟩
    refine ⟨_, ?_, h1, h2, h3, h4, (show EpStep σ (mrStateNA σ (specPtr rcv) xr ms) from EpStep.tcb hkr xr.tcbState _).trans h5, fun q hq => ?_,
      _, by rw [updK_kheap, Function.update_self], faultTcbA_with _ _ _ _ _⟩
    · rw [doFaultTransfer_eqNA hks hkr hf hmsg badge.bv, Nat.min_comm]; rfl
    · rw [updK_kheap, Function.update_of_ne hq]; unfold mrStateNA; rw [updK_kheap, Function.update_of_ne hq]
  · have hM := (msgLaw_buf (L := L) hO.to0 hP hR hSR hr hkr hbr hbr0).withW hP hr (Or.inr ⟨br, hbr, rfl⟩)
    have hal : ∀ q ∈ mrPairs ms, (bufAddr br.2 q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr br.2 q.1) σ := by
      intro q hq
      have := (List.of_mem_zip hq).1
      simp at this
      exact ⟨bufAddr_align (hR.buf br hbr 0#u64 (by decide)).2 _ (by omega), hu _ rfl _ (by omega)⟩
    refine WP.spec_mono (do_fault_transfer_tailA (Q := fun s0 => s0 = s) (σm := mrState σ (specPtr rcv) xr br.2 ms) hO.to0 hP s a hs hr hne
      (mrState_kheap _ _ _ _ _) hlab (n := ms.length) (by omega)
      (WP.spec_mono (harm _ _ hM) fun r ⟨h1, h2, h3⟩ => ⟨h1, h2.1, h2.2.1, s, rfl, rfl, h2.2.2, h3⟩) badge) ?_
    rintro s' ⟨h1, h2, ⟨_, rfl, h3, h4⟩, h5⟩
    refine ⟨_, ?_, h1, h2, h3, h4, (show EpStep σ (mrState σ (specPtr rcv) xr br.2 ms) from
      (EpStep.tcb hkr xr.tcbState _).trans (EpStep.setUmA _ _)).trans h5,
      fun q hq => ?_, _, by rw [updK_kheap, Function.update_self], faultTcbA_with _ _ _ _ _⟩
    · rw [doFaultTransfer_eqA hks hkr hf hmsg br.2 hal badge.bv,
        Nat.min_eq_left (show ms.length ≤ msgMaxLength by unfold msgMaxLength; omega)]
      rfl
    · rw [updK_kheap, Function.update_of_ne hq]
      show (updK σ (specPtr rcv) _).kheap q = _
      rw [updK_kheap, Function.update_of_ne hq]

/-- The fault kinds whose transfer is proved here (case selectors, x86 `FaultOK`): an unknown syscall of a sender
not trapping syscalls or into a receiver without a buffer; a timeout of a sender without SC (the SC case is
`EpFaultTmoA`); a VGIC maintenance fault with an index (without one, FL4 sends no word: seL4 and l4v send `-1`). -/
def FaultOKA (s : S) (snd : U64) (rbo : Option Fl4SpecA64.ObjRef) (x : Fl4SpecA64.Tcb) : Fl4SpecA64.Fault → Prop
  | .unknownSyscallException _ =>
      rbo = none ∨ (L.mem s (tTflA snd) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64
  | .timeout _ => x.tcbSchedContext = none ∧ L.mem s (scA snd) = 0#u64
  | .archFault (.vgicMaintenance none) => False
  | _ => True

open Fl4SpecA64 in
/-- **`do_fault_transfer`** of every fault in `FaultOKA` (x86 `do_fault_transfer_rel`), with or without a receive
buffer. -/
theorem do_fault_transfer_relA (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S) (a : A)
    (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {snd rcv : U64} (hs : snd ∈ T)
    (hr : rcv ∈ T) (hne : snd ≠ rcv) {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr)) {f : Fault} (hf : xs.tcbFault = some f)
    {rbw : U64} {rbo : Option ObjRef} (hok : FaultOKA (L := L) s snd rbo xs f)
    (hrw : (rbo = none ∧ rbw = 0#u64) ∨ (∃ br ∈ Bf, rbo = some br.2 ∧ rbw = br.1 ∧ br.1 ≠ 0#u64))
    (hu : ∀ rp, rbo = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ) (badge : U64) :
    ipc.do_fault_transfer st ar s a badge snd rcv rbw ⦃ s' => ∃ σ',
      doFaultTransfer (Z := Unit) badge.bv (specPtr snd) (specPtr rcv) rbo σ = ({((), σ')}, False) ∧
      XferPostA (L := L) T E R Bf SR s σ rcv xr s' σ' ⦄ := by
  have hfr := (hR.at_tcb hs hks).faultR
  unfold FaultRel at hfr
  rw [hf] at hfr
  have go := fun {label : Data} {ms : List Word}
      (hmsg : makeFaultMsg (Z := Unit) f (specPtr snd) σ = ({((label, ms), σ)}, False)) (hlen : ms.length ≤ 120)
      (hlab : (L.mem s (tFaultA snd)).bv &&& mask msgLabelBits = label)
      (harm : ∀ (I : S → List Word → Prop) (g : Nat → Nat), MsgLawA st Bf I rcv rbw g s →
        faults.set_mrs_fault st ar s a snd rcv rbw ⦃ r => r.1.val = g ms.length ∧ I r.2 ms ⦄) =>
    do_fault_transfer_msgA (ar := ar) hO hP s a σ hR hSR hs hr hne hks hkr hf hmsg hlen hlab hrw harm hu badge
  cases f with
  | capFault c rp lf =>
    exact go (makeFaultMsg_capA hks c rp lf)
      (by cases lf <;> simp [capFaultMsgA, msgFromLookupFailure]) (by rw [hfr.1, mask52A]; decide)
      fun I g hM => set_mrs_fault_capA hP s a σ hR hs hr hne hks hf hM.set hM.start hM.agree
  | unknownSyscallException n =>
    have htr : TrapOffA (L := L) s snd rbw := by
      rcases hok with h | h
      · left; rcases hrw with ⟨_, h2⟩ | ⟨br, _, h1, _, _⟩
        · exact h2
        · rw [h] at h1; cases h1
      · exact Or.inr h
    exact go (makeFaultMsg_unknownA hks n) (by simp [usMsgA, syscallMessage, Register.x0ToX7])
      (by rw [hfr.1, mask52A]; decide)
      fun I g hM => set_mrs_fault_unknownA hP s a σ hR hs hr hne hks hf hM htr
  | userException e c =>
    exact go (makeFaultMsg_userA hks e c) (by simp [ueMsgA, exceptionMessage]) (by rw [hfr.1, mask52A]; decide)
      fun I g hM => set_mrs_fault_userA hP s a σ hR hs hr hne hks hf hM
  | timeout b =>
    exact go (makeFaultMsg_timeoutNA hks hok.1 b) (by simp) (by rw [hfr.1, mask52A]; decide)
      fun I g hM => set_mrs_fault_timeoutNA hP s a σ hR hs hks hf hok.2 hM
  | archFault af =>
    cases af with
    | vmFault va d =>
      exact go (makeFaultMsg_vmA hks va d) (by rw [hfr.2.2]; simp [vmMsgA]) (by rw [hfr.1, mask52A]; decide)
        fun I g hM => set_mrs_fault_vmA hP s a σ hR hs hks hf hM
    | vcpuFault h =>
      exact go (makeFaultMsg_vcpuA σ _ h) (by simp) (by rw [hfr.1, mask52A]; decide)
        fun I g hM => set_mrs_fault_vcpuA s a σ hR hs hks hf hM
    | vppiEvent irq =>
      exact go (makeFaultMsg_vppiA σ _ irq) (by simp) (by rw [hfr.1, mask52A]; decide)
        fun I g hM => set_mrs_fault_vppiA s a σ hR hs hks hf hM
    | vgicMaintenance o =>
      cases o with
      | none => exact (show False from hok).elim
      | some i =>
        exact go (makeFaultMsg_vgicA σ _ i) (by simp) (by rw [hfr.1, mask52A]; decide)
          fun I g hM => set_mrs_fault_vgicA s a σ hR hs hks hf hM

open Fl4SpecA64 in
/-- **`do_ipc_transfer` of a faulted sender refines l4v `do_ipc_transfer`** (x86 `do_ipc_transfer_fault`, both
receivers): its `do_fault_transfer` branch. -/
theorem do_ipc_transfer_faultA (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) {th : TypedHeapA}
    (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hC : BufCover st T Bf s σ)
    (hNative : BufNativeA T (L.mem s))
    {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T) (hne : snd ≠ rcv) (htr : th rcv = some .tcb)
    {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs)) (hkr : σ.kheap (specPtr rcv) = some (.tcb xr))
    {f : Fault} (hf : xs.tcbFault = some f) (hok : FaultOKA (L := L) s snd (ipcBufOfA true xr) xs f)
    (hu : ∀ rp, ipcBufOfA true xr = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (ep badge : U64) (grant : Bool) (epo : Option ObjRef) :
    ipc.do_ipc_transfer st ar s a snd ep badge grant rcv ⦃ s' => ∃ σ',
      doIpcTransfer (Z := Unit) (specPtr snd) epo badge.bv grant (specPtr rcv) σ = ({((), σ')}, False) ∧
      XferPostA (L := L) T E R Bf SR s σ rcv xr s' σ' ⦄ := by
  have hxs := hR.at_tcb hs hks
  have hspec : doIpcTransfer (Z := Unit) (specPtr snd) epo badge.bv grant (specPtr rcv) σ =
      doFaultTransfer (Z := Unit) badge.bv (specPtr snd) (specPtr rcv) (ipcBufOfA true xr) σ := by
    unfold doIpcTransfer
    rw [nd_bind_one (lookupIpcBuffer_eqA hkr true), nd_bind_one (threadGet_eq _ hks), hf]
  unfold ipc.do_ipc_transfer
  refine WP.spec_bind (lookup_buf_full s σ hSt htr hr hkr hC hNative true) ?_
  rintro rbw ⟨hrw0, hrwB⟩
  step with obj.Tcb.fault_type.spec as ⟨ft, hft⟩
  have hft0 : ¬ ft = fl4_abi.consts.fault.NullFault := by
    intro h
    have : L.mem s (tFaultA snd) = 0#u64 := by rw [← hft, h]; unfold fl4_abi.consts.fault.NullFault; rfl
    rw [hxs.fault0.1 this] at hf; cases hf
  rw [if_neg hft0]
  refine WP.spec_mono (do_fault_transfer_relA hO hP s a σ hR hSR hs hr hne hks hkr hf hok
    (buf_caseA hrw0 hrwB) hu badge) ?_
  rintro s' ⟨σ', h1, h2⟩
  exact ⟨σ', hspec.trans h1, h2⟩

open Fl4SpecA64 in
/-- **FL4's `do_ipc_transfer` refines l4v `do_ipc_transfer`, both branches** (gen 9's `do_ipc_transfer_relA` for a
sender without fault, `do_ipc_transfer_faultA` for a faulted one). -/
theorem do_ipc_transfer_anyA (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) {th : TypedHeapA} {kb : U64}
    (hPl : PlaceA th kb) (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (hC : BufCover st T Bf s σ)
    (hNative : BufNativeA T (L.mem s))
    {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T) (hne : snd ≠ rcv) (hts : th snd = some .tcb)
    (htr : th rcv = some .tcb) {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr))
    (hu : ∀ rp, ipcBufOfA true xr = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hoff : ∀ y, IsSlotA th y → ¬ EWrite T E R Bf y ∧ ¬ EWrite T E R Bf (core.num.U64.wrapping_add y 8#u64))
    (ep badge : U64) (grant : Bool)
    (hcase : (xs.tcbFault = none ∧ (grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ f, xs.tcbFault = some f ∧ FaultOKA (L := L) s snd (ipcBufOfA true xr) xs f)
    (epo : Option ObjRef) :
    ipc.do_ipc_transfer st ar s a snd ep badge grant rcv ⦃ s' => ∃ σ',
      doIpcTransfer (Z := Unit) (specPtr snd) epo badge.bv grant (specPtr rcv) σ = ({((), σ')}, False) ∧
      XferPostA (L := L) T E R Bf SR s σ rcv xr s' σ' ⦄ := by
  rcases hcase with ⟨hf, hcaps⟩ | ⟨f, hf, hok⟩
  · exact do_ipc_transfer_relA hO hP hPl s a σ hR hSR hSt hV hC hNative hs hr hne hts htr hks hkr hf hu hoff ep badge grant
      hcaps epo
  · exact do_ipc_transfer_faultA hO hP s a σ hR hSR hSt hC hNative hs hr hne htr hks hkr hf hok hu ep badge grant epo

end Fl4

end

end Fl4ProofsA64.P3.Endp
