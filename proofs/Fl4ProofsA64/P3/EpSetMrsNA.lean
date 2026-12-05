/-
P3 (aarch64, A64-P3-IPC gen 9, ruling item 2): **messages into a receiver without an IPC buffer** (x86
`P3/EpFaultNone`'s `mrStateN` / `MrInvN` / `set_mr_invN`, ported to the A64 `EpStateRel` shapes) and **l4v
`do_fault_transfer`** with a given fault message (x86 `EpFault.doFaultTransfer_eq` / `EpFaultNone.doFaultTransfer_eqN`).

* Spec side: `mrStateNA` (the state after l4v `set_mrs rcv None ms`: the first four words to the message registers,
  the rest dropped), **`setMrs_eqNA`** (one outcome, length `min 4 |ms|`), `mrStateNA_nil`, `mrRegs_append_geA`,
  `mrStateNA_append_ge`, `mrStateNA_snoc_lt`; **`doFaultTransfer_eqNA`** (no receive buffer) and
  **`doFaultTransfer_eqA`** (with one, on `EpBufA.setMrs_eq`'s `mrState`), each from `make_fault_msg`'s outcome.
* FL4: **`MrInvNA`** (x86 `MrInvN`: related to `mrStateNA` of the words written so far, `SR`, nothing changed but the
  receiver's registers and the tracked buffer words), `MrInvNA.nil`, `MrInvNA.append_ge`, **`set_mr_invNA`** (FL4's
  `set_mr` with `buf = 0`: an inline register for `i < 4`, nothing past them, the count `min (i + 1) 4`).

The callers (`set_mrs_fault`'s per-fault messages, `do_fault_transfer`) take `MrInvNA` (no buffer) or gen 7's `MrInvA`
(a tracked buffer) as their loop invariant. Hypotheses: `EPlaced`, `rcv ∈ T`, the length bound; the interface
`SchedOpsEA`. No named premise.
-/
import Fl4ProofsA64.P3.EpXferA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

noncomputable section

/-! ## The spec's `set_mrs rcv None` and `do_fault_transfer` -/

section Spec
open Fl4SpecA64

/-- The state after `set_mrs rcv None ms` (x86 `mrStateN`). -/
def mrStateNA (σ : State Unit) (rcv : ObjRef) (x : Tcb) (ms : List Word) : State Unit :=
  updK σ rcv (.tcb (withRegs x (mrRegs x.tcbArch.tcbContext.userRegs ms)))

/-- **`set_mrs` without an IPC buffer** (x86 `setMrs_eqN`): one outcome, no failure. -/
theorem setMrs_eqNA {σ : State Unit} {rcv : ObjRef} {x : Tcb} (hk : σ.kheap rcv = some (.tcb x))
    (ms : List Word) :
    setMrs (Z := Unit) rcv none ms σ = ({(natToLen (min 4 ms.length), mrStateNA σ rcv x ms)}, False) := by
  unfold setMrs
  rw [nd_bind_one (getTcb_eq hk), nd_pure_bind', nd_pure_bind']
  erw [nd_bind_one (setObject_eq (o' := .tcb (withRegs x (mrRegs x.tcbArch.tcbContext.userRegs ms))) hk rfl)]
  rw [nd_pure_bind']
  rfl

theorem mrStateNA_kheap (σ : State Unit) (rcv : ObjRef) (x : Tcb) (ms : List Word) :
    (mrStateNA σ rcv x ms).kheap rcv = some (.tcb (withRegs x (mrRegs x.tcbArch.tcbContext.userRegs ms))) := by
  unfold mrStateNA; rw [updK_kheap, Function.update_self]

theorem mrStateNA_nil {σ : State Unit} {rcv : ObjRef} {x : Tcb} (hk : σ.kheap rcv = some (.tcb x)) :
    mrStateNA σ rcv x [] = σ := by
  have h1 : mrRegs x.tcbArch.tcbContext.userRegs [] = x.tcbArch.tcbContext.userRegs := by
    funext reg; simp [mrRegs]
  have h2 : withRegs x x.tcbArch.tcbContext.userRegs = x := rfl
  unfold mrStateNA
  rw [h1, h2, updK_selfA hk]

theorem mrRegs_append_geA (ctx : Register → Word) (ms : List Word) (h : 4 ≤ ms.length) :
    ∀ ys : List Word, mrRegs ctx (ms ++ ys) = mrRegs ctx ms := by
  intro ys
  induction ys using List.reverseRecOn with
  | nil => simp
  | append_singleton ys y ih =>
    rw [← List.append_assoc, mrRegs_snoc_ge _ _ _ (by simp; omega), ih]

theorem mrStateNA_append_ge (σ : State Unit) (rcv : ObjRef) (x : Tcb) (ms ys : List Word) (h : 4 ≤ ms.length) :
    mrStateNA σ rcv x (ms ++ ys) = mrStateNA σ rcv x ms := by
  unfold mrStateNA; rw [mrRegs_append_geA _ _ h]

theorem mrStateNA_snoc_lt (σ : State Unit) (rcv : ObjRef) (x : Tcb) (ms : List Word) (v : Word) (k : Nat)
    (hk : k = ms.length) (h : ms.length < 4) :
    updK (mrStateNA σ rcv x ms) rcv
      (.tcb (setReg (withRegs x (mrRegs x.tcbArch.tcbContext.userRegs ms)) (mrIdx k) v)) =
    mrStateNA σ rcv x (ms ++ [v]) := by
  subst hk
  unfold mrStateNA
  rw [mrRegs_snoc_lt _ _ _ h, setReg_withRegsA]
  simp only [updK, Function.update_idem]

/-- **`do_fault_transfer` into a receiver without an IPC buffer**, given the fault message (x86
`doFaultTransfer_eqN`). -/
theorem doFaultTransfer_eqNA {σ σm : State Unit} {snd rcv : ObjRef} {xs xr : Tcb}
    (hks : σ.kheap snd = some (.tcb xs)) (hkr : σm.kheap rcv = some (.tcb xr)) {f : Fault}
    (hf : xs.tcbFault = some f) {label : Data} {ms : List Word}
    (hmsg : makeFaultMsg (Z := Unit) f snd σ = ({((label, ms), σm)}, False)) (badge : Data) :
    doFaultTransfer (Z := Unit) badge snd rcv none σ =
      ({((), updK (mrStateNA σm rcv xr ms) rcv (.tcb (setReg (setReg
        (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms)) msg_info_register
        (messageInfoToData ⟨natToLen (min 4 ms.length), 0, 0, label⟩)) badge_register badge)))}, False) := by
  unfold doFaultTransfer
  rw [nd_bind_one (threadGet_eq _ hks), hf]
  dsimp only
  rw [nd_pure_bind', nd_bind_one hmsg]
  dsimp only
  rw [nd_bind_one (setMrs_eqNA hkr ms)]
  unfold setMessageInfo
  rw [nd_bind_one (asUser_setRegister_eq _ _ (mrStateNA_kheap σm rcv xr ms)), asUser_setRegister_eq (x := setReg
    (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms)) msg_info_register
    (messageInfoToData ⟨natToLen (min 4 ms.length), 0, 0, label⟩)) _ _
    (by simp only [updK_kheap, Function.update_self])]
  simp only [updK, Function.update_idem]

/-- **`do_fault_transfer` into a receiver with an IPC buffer**, given the fault message (x86 `doFaultTransfer_eq`). -/
theorem doFaultTransfer_eqA {σ σm : State Unit} {snd rcv : ObjRef} {xs xr : Tcb}
    (hks : σ.kheap snd = some (.tcb xs)) (hkr : σm.kheap rcv = some (.tcb xr)) {f : Fault}
    (hf : xs.tcbFault = some f) {label : Data} {ms : List Word}
    (hmsg : makeFaultMsg (Z := Unit) f snd σ = ({((label, ms), σm)}, False)) (p : ObjRef)
    (hal : ∀ q ∈ mrPairs ms, (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σm) (badge : Data) :
    doFaultTransfer (Z := Unit) badge snd rcv (some p) σ =
      ({((), updK (mrState σm rcv xr p ms) rcv (.tcb (setReg (setReg
        (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms)) msg_info_register
        (messageInfoToData ⟨natToLen (min ms.length msgMaxLength), 0, 0, label⟩)) badge_register badge)))}, False) := by
  unfold doFaultTransfer
  rw [nd_bind_one (threadGet_eq _ hks), hf]
  dsimp only
  rw [nd_pure_bind', nd_bind_one hmsg]
  dsimp only
  rw [nd_bind_one (setMrs_eq hkr p ms hal)]
  unfold setMessageInfo
  rw [nd_bind_one (asUser_setRegister_eq _ _ (mrState_kheap σm rcv xr p ms)), asUser_setRegister_eq (x := setReg
    (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms)) msg_info_register
    (messageInfoToData ⟨natToLen (min ms.length msgMaxLength), 0, 0, label⟩)) _ _
    (by simp only [updK_kheap, Function.update_self])]
  simp only [updK, Function.update_idem]

end Spec

/-! ## FL4's `set_mr` without a buffer -/

section Fl4
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}

/-- The invariant of a message being written to a receiver without a buffer (x86 `MrInvN`). -/
def MrInvNA (T E R : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (SR : S → Fl4SpecA64.State Unit → Prop) (s0 : S)
    (σ0 : Fl4SpecA64.State Unit) (rcv : U64) (x0 : Fl4SpecA64.Tcb) (s : S) (ms : List Fl4SpecA64.Word) : Prop :=
  EpStateRel T E R Bf (L.mem s) (mrStateNA σ0 (specPtr rcv) x0 ms) ∧ SR s (mrStateNA σ0 (specPtr rcv) x0 ms) ∧
    Agree (L.mem s0) (L.mem s) (fun b => ¬ RcvRegA rcv b ∧ ¬ BufW Bf b)

theorem MrInvNA.nil {s0 : S} {σ0 : Fl4SpecA64.State Unit} (hR : EpStateRel T E R Bf (L.mem s0) σ0)
    (hSR : SR s0 σ0) {rcv : U64} {x0 : Fl4SpecA64.Tcb} (hk0 : σ0.kheap (specPtr rcv) = some (.tcb x0)) :
    MrInvNA (L := L) T E R Bf SR s0 σ0 rcv x0 s0 [] := by
  unfold MrInvNA; rw [mrStateNA_nil hk0]; exact ⟨hR, hSR, Agree.rfl'⟩

theorem MrInvNA.append_ge {s0 : S} {σ0 : Fl4SpecA64.State Unit} {rcv : U64} {x0 : Fl4SpecA64.Tcb} {s : S}
    {ms : List Fl4SpecA64.Word} (hI : MrInvNA (L := L) T E R Bf SR s0 σ0 rcv x0 s ms) (h : 4 ≤ ms.length)
    (ys : List Fl4SpecA64.Word) : MrInvNA (L := L) T E R Bf SR s0 σ0 rcv x0 s (ms ++ ys) := by
  unfold MrInvNA at hI ⊢; rw [mrStateNA_append_ge _ _ _ _ _ h]; exact hI

/-- **`set_mr` of the next message word, without a buffer** (x86 `set_mr_invN`): an inline register for `i < 4`,
nothing written past them; the count is `min (i + 1) 4`. -/
theorem set_mr_invNA (hO : SchedOpsE0A st T E R Bf SR) (hP : EPlaced T E R Bf) {s0 : S}
    {σ0 : Fl4SpecA64.State Unit} {rcv : U64} (hr : rcv ∈ T) {x0 : Fl4SpecA64.Tcb} {s : S}
    {ms : List Fl4SpecA64.Word} (hI : MrInvNA (L := L) T E R Bf SR s0 σ0 rcv x0 s ms) (i : U64)
    (hi : i.val = ms.length) (v : U64) :
    msg.set_mr st s rcv 0#u64 i v ⦃ r => r.1.val = min (i.val + 1) 4 ∧
      MrInvNA (L := L) T E R Bf SR s0 σ0 rcv x0 r.2 (ms ++ [v.bv]) ⦄ := by
  have hra := hP.tcb rcv hr
  by_cases h4 : i.val < 4
  · rw [set_mr_reg s rcv 0#u64 i v h4, WP.spec_ok]
    have hks := mrStateNA_kheap σ0 (specPtr rcv) x0 ms
    obtain ⟨hR1, hW1, hS1⟩ := write_reg_rel hP s _ hI.1 hr hks (mrIdx i.val) v
    have hSR1 := hO.stable _ _ _ _ hI.2.1 hW1 hS1 (NoBlockE.tcbK hks _ rfl rfl)
    rw [mrStateNA_snoc_lt _ _ _ _ _ i.val hi (by omega)] at hR1 hSR1
    have ha := a_reg hra (mrIdx i.val)
    refine ⟨?_, hR1, hSR1, fun b hb hn =>
      (agree_wr (L := L) (s := s) (v := v) ha.1 b hb (fun h => hn.1 ⟨_, h⟩)).trans (hI.2.2 b hb hn)⟩
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  · rw [set_mr_nobuf s rcv i v (by omega), WP.spec_ok]
    have hN : msg.N_MSG_REGISTERS.val = 4 := by unfold msg.N_MSG_REGISTERS; rfl
    exact ⟨by rw [hN]; omega, hI.append_ge (by omega) _⟩

end Fl4

end

end Fl4ProofsA64.P3.Endp
