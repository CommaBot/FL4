/-
P3 (aarch64, A64-P3-IPC gen 10, ruling item 1): **the other arms of `set_mrs_fault`** (x86 `P3/EpFaultUs`'s
`set_mrs_fault_unknown`, `P3/EpFaultMore`'s `copy_mrs_fault_rel` / `set_mrs_fault_user` / `_timeout` / `_vm` and
`P3/EpFaultNone`'s `…N` twins, ported once for both receivers on gen 9's `SetMrLawA`).

* **`MsgLawA I rcv buf g s`**: `SetMrLawA` with the start `I s []`, the sender-side agreement, and (no buffer) the
  extension past the four inline registers; instances **`msgLaw_buf`** (`MrInvA`) and **`msgLaw_nobuf`** (`MrInvNA`).
* Spec: `mapM_getRegisterA`, `asUser_read_eqA`; the messages `usMsgA` / `ueMsgA` / `vmMsgA` and
  `makeFaultMsg_unknownA` / `_userA` / `_timeoutNA` (no SC) / `_vmA` / `_vcpuA` / `_vppiA` / `_vgicA` (valid index).
* FL4: `SetMrLawA.regs` / `.bufs` (one `set_mr` as the register / buffer write `copy_mrs_fault` does),
  **`copy_mrs_fault_genA`** (both loops, any register list whose FL4 slice is its `regIdxA` image), and the arms
  **`set_mrs_fault_unknownA`**, **`_userA`**, **`_timeoutNA`**, **`_vmA`**, **`_vcpuA`**, **`_vppiA`**, **`_vgicA`**:
  l4v's `make_fault_msg` words written under `I`, count `g |msg|`.

Case selectors (no named premise): the arm's fault; `unknownSyscall`: `buf = 0 ∨` the sender's `TRAP_SYSCALLS` flag
clear (`TrapOffA`: FL4's l4h trap extension, not in the spec, `Ext/Tcb` item 3); timeout: no SC (`scA snd = 0`; the SC
case is `EpFaultTmoA`); VGIC maintenance: a valid index (**the invalid-index arm is false**: FL4 sends no word, seL4
`Arch_setMRs_fault` and l4v send `-1`; reported, not proved). The debug arm is unreachable (`FaultRel'` has no type 4).
-/
import Fl4ProofsA64.P3.EpFaultCapA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

noncomputable section

section Spec
open Fl4SpecA64

theorem mapM_getRegisterA (uc : UserContext) : ∀ rs : List Register,
    Fl4Spec.NonDet.mapM getRegister rs uc = ({(rs.map uc.userRegs, uc)}, False)
  | [] => rfl
  | r :: rs => by
    unfold Fl4Spec.NonDet.mapM
    rw [nd_bind_one' (show getRegister r uc = ({(uc.userRegs r, uc)}, False) from rfl),
      nd_bind_one' (mapM_getRegisterA uc rs)]
    rfl

/-- `as_user` of a computation that only reads the user context (x86 `asUser_read_eq`). -/
theorem asUser_read_eqA {α : Type} {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    {f : UserMonad α} {a : α}
    (hf : f (archTcbContextGet x.tcbArch) = ({(a, archTcbContextGet x.tcbArch)}, False)) :
    asUser (Z := Unit) t f σ = ({(a, σ)}, False) := by
  unfold asUser
  rw [nd_bind_singleA (getTcb_oneA hk), nd_pure_bindA]
  rw [nd_bind_singleA (show Fl4Spec.NonDet.selectF (σ := State Unit) (f (archTcbContextGet x.tcbArch)) σ =
      ({((a, archTcbContextGet x.tcbArch), σ)}, False) by
    rw [hf]; simp only [Fl4Spec.NonDet.selectF]
    ext ⟨a', b⟩ <;> simp)]
  dsimp only
  rw [nd_pure_bindA]
  have hx : ({ x with tcbArch := archTcbContextSet (archTcbContextGet x.tcbArch) x.tcbArch } : Tcb) = x := rfl
  rw [hx, nd_bind_singleA (setObject_selfA hk)]
  rfl

/-- The fault message of an unknown-syscall fault (l4v `make_fault_msg`). -/
def usMsgA (regs : Register → Word) (n : Word) : List Word := syscallMessage.map regs ++ [n]

theorem makeFaultMsg_unknownA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (n : Word) :
    makeFaultMsg (Z := Unit) (.unknownSyscallException n) t σ =
      ({((2, usMsgA x.tcbArch.tcbContext.userRegs n), σ)}, False) := by
  rw [makeFaultMsg, nd_bind_one (asUser_read_eqA hk (mapM_getRegisterA _ _))]
  rfl

/-- The fault message of a user exception. -/
def ueMsgA (regs : Register → Word) (e c : Word) : List Word := exceptionMessage.map regs ++ [e, c]

theorem makeFaultMsg_userA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (e c : Word) :
    makeFaultMsg (Z := Unit) (.userException e c) t σ =
      ({((3, ueMsgA x.tcbArch.tcbContext.userRegs e c), σ)}, False) := by
  rw [makeFaultMsg, nd_bind_one (asUser_read_eqA hk (mapM_getRegisterA _ _))]
  rfl

theorem makeFaultMsg_timeoutNA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hsc : x.tcbSchedContext = none) (b : Word) :
    makeFaultMsg (Z := Unit) (.timeout b) t σ = ({((5, [b]), σ)}, False) := by
  rw [makeFaultMsg]
  show (Fl4Spec.NonDet.getsThe _ >>= _) σ = _
  rw [nd_bind_one (getTcb_eq hk), hsc]
  rfl

/-- The fault message of a VM fault. -/
def vmMsgA (pc a : Word) (d : List Word) : List Word := pc :: a :: d

theorem makeFaultMsg_vmA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (a : VSpaceRef) (d : List Word) :
    makeFaultMsg (Z := Unit) (.archFault (.vmFault a d)) t σ =
      ({((6, vmMsgA (x.tcbArch.tcbContext.userRegs .faultIP) a d), σ)}, False) := by
  rw [makeFaultMsg, makeArchFaultMsg]
  rw [show getRestartPC = getRegister .faultIP from rfl, nd_bind_one (asUser_getRegister_eqA hk .faultIP)]
  rfl

theorem makeFaultMsg_vcpuA (σ : State Unit) (t : ObjRef) (h : Data) :
    makeFaultMsg (Z := Unit) (.archFault (.vcpuFault h)) t σ = ({((8, [h]), σ)}, False) := rfl

theorem makeFaultMsg_vppiA (σ : State Unit) (t : ObjRef) (irq : Irq) :
    makeFaultMsg (Z := Unit) (.archFault (.vppiEvent irq)) t σ = ({((9, [ucast 64 irq]), σ)}, False) := rfl

theorem makeFaultMsg_vgicA (σ : State Unit) (t : ObjRef) (i : Data) :
    makeFaultMsg (Z := Unit) (.archFault (.vgicMaintenance (some i))) t σ = ({((7, [i]), σ)}, False) := by
  rw [makeFaultMsg, makeArchFaultMsg, nd_pure_bind']
  rfl

end Spec

/-! ## FL4's register lists -/

theorem syscall_slice_valA :
    (Array.to_slice faults.SYSCALL_MESSAGE).val = Fl4SpecA64.syscallMessage.map regIdxA := by
  unfold faults.SYSCALL_MESSAGE layout.reg.X0 layout.reg.X1 layout.reg.X2 layout.reg.X3 layout.reg.X4
    layout.reg.X5 layout.reg.X6 layout.reg.X7 layout.reg.FAULT_IP layout.reg.SP_EL0 layout.reg.ELR_EL1
    layout.reg.SPSR_EL1
  rfl

theorem exc_slice_valA :
    (Array.to_slice faults.EXCEPTION_MESSAGE).val = Fl4SpecA64.exceptionMessage.map regIdxA := by
  unfold faults.EXCEPTION_MESSAGE layout.reg.FAULT_IP layout.reg.SP_EL0 layout.reg.SPSR_EL1
  rfl

theorem us_lt_iffA {a b : Usize} : a < b ↔ a.val < b.val := by simp [UScalar.lt_equiv]

theorem cast_usA (i : Usize) (h : i.val < 2 ^ 32) : (UScalar.cast .U64 i).val = i.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)

theorem take_succ_mapA {α β : Type} (f : α → β) (l : List α) (k : Nat) (hk : k < l.length) :
    (l.take (k + 1)).map f = (l.take k).map f ++ [f l[k]] := by
  simp only [List.take_succ, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append, List.map_cons,
    List.map_nil]

section Fl4
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}

/-- `set_mr` of an inline register, as the register write `copy_mrs_fault` does. -/
theorem SetMrLawA.regs {I : S → List Fl4SpecA64.Word → Prop} {rcv buf : U64} {g : Nat → Nat}
    (hset : SetMrLawA st I rcv buf g) {s : S} {ms : List Fl4SpecA64.Word} (hI : I s ms) (i : U64)
    (hi : i.val = ms.length) (h4 : i.val < 4) (v : U64) :
    I (L.wr s (regA rcv (regIdxA (mrIdx i.val))) v) (ms ++ [v.bv]) := by
  have h := hset s ms hI i hi (by omega) v
  rw [set_mr_reg s rcv buf i v h4, WP.spec_ok] at h
  exact h.2

/-- `set_mr` past the inline registers, as the buffer write `copy_mrs_fault` does. -/
theorem SetMrLawA.bufs {I : S → List Fl4SpecA64.Word → Prop} {rcv buf : U64} {g : Nat → Nat}
    (hset : SetMrLawA st I rcv buf g) (hb : buf ≠ 0#u64) {s : S} {ms : List Fl4SpecA64.Word} (hI : I s ms) (i : U64)
    (hi : i.val = ms.length) (h4 : 4 ≤ i.val) (h120 : i.val < 120) (v : U64) :
    I (L.wr s (bufW buf (core.num.U64.wrapping_add i 1#u64)) v) (ms ++ [v.bv]) := by
  have h := hset s ms hI i hi h120 v
  rw [set_mr_buf s rcv buf i v h4 hb, WP.spec_ok] at h
  exact h.2

variable (st Bf) in
/-- The law of a message invariant `I` from the state `s` (gen 10): `SetMrLawA`, the start, the sender side kept,
and (no buffer) nothing past the four inline registers. -/
structure MsgLawA (I : S → List Fl4SpecA64.Word → Prop) (rcv buf : U64) (g : Nat → Nat) (s : S) : Prop where
  set : SetMrLawA st I rcv buf g
  ext : buf = 0#u64 → ∀ s' ms ys, I s' ms → 4 ≤ ms.length → I s' (ms ++ ys)
  start : I s []
  agree : ∀ s' ms, I s' ms → Agree (L.mem s) (L.mem s') (fun b => ¬ RcvRegA rcv b ∧ ¬ BufW Bf b)

theorem msgLaw_buf (hO : SchedOpsE0A st T E R Bf SR) (hP : EPlaced T E R Bf) {s : S} {σ : Fl4SpecA64.State Unit}
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {rcv : U64} (hr : rcv ∈ T) {xr : Fl4SpecA64.Tcb}
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr)) {bp : U64 × Fl4SpecA64.Word} (hb : bp ∈ Bf) (hb0 : bp.1 ≠ 0#u64) :
    MsgLawA st Bf (MrInvA (L := L) T E R Bf SR s σ rcv xr bp.2) rcv bp.1 id s :=
  ⟨setMrLaw_buf hO hP hr xr hb hb0, fun h => absurd h hb0, MrInvA.nil hkr bp.2 hR hSR, fun _ _ hI => hI.2.2⟩

theorem msgLaw_nobuf (hO : SchedOpsE0A st T E R Bf SR) (hP : EPlaced T E R Bf) {s : S} {σ : Fl4SpecA64.State Unit}
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {rcv : U64} (hr : rcv ∈ T) {xr : Fl4SpecA64.Tcb}
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr)) :
    MsgLawA st Bf (MrInvNA (L := L) T E R Bf SR s σ rcv xr) rcv 0#u64 (fun n => min n 4) s :=
  ⟨setMrLaw_nobuf hO hP hr xr, fun _ _ _ ys hI h => hI.append_ge h ys, MrInvNA.nil hR hSR hkr,
    fun _ _ hI => hI.2.2⟩

variable {I : S → List Fl4SpecA64.Word → Prop} {buf : U64} {g : Nat → Nat}

/-- The first loop of `copy_mrs_fault` (x86 `copy_mrs_fault_loop0_rel`): message words `0 .. min |rl| 4`. -/
theorem copy_mrs_fault_loop0_genA (hP : EPlaced T E R Bf) {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T)
    (hne : snd ≠ rcv) {s0 : S} (hM : MsgLawA st Bf I rcv buf g s0) {regs : Fl4SpecA64.Register → Fl4SpecA64.Word}
    (hreg : ∀ r, (L.mem s0 (regA snd (regIdxA r))).bv = regs r) {sl : Slice U64} {rl : List Fl4SpecA64.Register}
    (hsl : sl.val = rl.map regIdxA) (hn : rl.length ≤ 120) :
    faults.copy_mrs_fault_loop0 st s0 snd rcv sl 0#usize ⦃ r =>
      r.2.val = min rl.length 4 ∧ I r.1 ((rl.take r.2.val).map regs) ⦄ := by
  have hN : msg.N_MSG_REGISTERS.val = 4 := by unfold msg.N_MSG_REGISTERS; rfl
  have hlen : (Slice.len sl).val = rl.length := by simp [Slice.len, hsl]
  have hsa := hP.tcb snd hs
  unfold faults.copy_mrs_fault_loop0
  apply loop.spec_decr_nat (measure := fun x => 4 - x.2.val)
    (inv := fun x => x.2.val ≤ min rl.length 4 ∧ I x.1 ((rl.take x.2.val).map regs))
  · rintro ⟨s', i⟩ ⟨hi4, hI⟩
    unfold faults.copy_mrs_fault_loop0.body
    simp only at hi4 hI ⊢
    by_cases h1 : i < Slice.len sl
    · have hin : i.val < rl.length := by have := us_lt_iffA.1 h1; omega
      simp only [h1, ↓reduceIte]
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = i.val := by rw [hi2]; exact cast_usA i (by omega)
      by_cases h2 : i2 < msg.N_MSG_REGISTERS
      · have hi : i.val < 4 := by have := (gt_iff_val).1 h2; omega
        simp only [h2, ↓reduceIte]
        step as ⟨r, hr'⟩
        rw [tcb_reg_eqA, bind_ok]
        step as ⟨i4, hi4'⟩
        have hi4v : i4.val = i.val := by rw [hi4']; exact cast_usA i (by omega)
        rw [msg_register_regIdxA (show i4.val < 4 by omega), bind_ok, set_reg_eqA, bind_ok]
        have hlen' : ((rl.take i.val).map regs).length = i.val := by simp; omega
        have hI1 := hM.set.regs hI i4 (by rw [hi4v, hlen']) (by omega) (L.mem s' (regWA snd r))
        step as ⟨i6, hi6⟩
        have hi6v : i6.val = i.val + 1 := by simpa using hi6
        have hr2 : r = regIdxA (rl[i.val]'hin) := by rw [hr']; simp [hsl]
        have hvb : (L.mem s' (regWA snd r)).bv = regs (rl[i.val]'hin) := by
          rw [hr2, ← regA_eq_regWA, snd_word_eqA hP hs hr hne (hM.agree _ _ hI) (a_reg hsa _), hreg]
        refine ⟨by omega, ?_, by omega⟩
        rw [hi6v, take_succ_mapA regs rl i.val hin, ← hvb]
        exact hI1
      · simp only [h2, ↓reduceIte, WP.spec_ok]
        have hi : i.val = 4 := by
          have h2' : ¬ i.val < 4 := fun h => h2 ((gt_iff_val).2 (by rw [hN]; omega))
          omega
        exact ⟨by omega, hI⟩
    · simp only [h1, ↓reduceIte, WP.spec_ok]
      have : ¬ i.val < rl.length := fun h => h1 (us_lt_iffA.2 (by omega))
      exact ⟨by omega, hI⟩
  · refine ⟨by simp, ?_⟩
    simpa using hM.start

/-- The second loop of `copy_mrs_fault` (x86 `copy_mrs_fault_loop1_rel`): message words `4 .. |rl|`, in the buffer. -/
theorem copy_mrs_fault_loop1_genA (hP : EPlaced T E R Bf) {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T)
    (hne : snd ≠ rcv) {s0 : S} (hM : MsgLawA st Bf I rcv buf g s0) (hb : buf ≠ 0#u64)
    {regs : Fl4SpecA64.Register → Fl4SpecA64.Word} (hreg : ∀ r, (L.mem s0 (regA snd (regIdxA r))).bv = regs r)
    {sl : Slice U64} {rl : List Fl4SpecA64.Register} (hsl : sl.val = rl.map regIdxA) (hn : rl.length ≤ 120)
    (s1 : S) (i0 : Usize) (hi0 : i0.val = min rl.length 4) (hI : I s1 ((rl.take i0.val).map regs)) :
    faults.copy_mrs_fault_loop1 st s1 snd sl buf i0 ⦃ s2 => I s2 (rl.map regs) ⦄ := by
  have hlen : (Slice.len sl).val = rl.length := by simp [Slice.len, hsl]
  have hsa := hP.tcb snd hs
  unfold faults.copy_mrs_fault_loop1
  apply loop.spec_decr_nat (measure := fun x => rl.length - x.2.val)
    (inv := fun x => min rl.length 4 ≤ x.2.val ∧ x.2.val ≤ rl.length ∧ I x.1 ((rl.take x.2.val).map regs))
  · rintro ⟨s', i⟩ ⟨h4, hle, hI'⟩
    unfold faults.copy_mrs_fault_loop1.body
    simp only at h4 hle hI' ⊢
    by_cases h1 : i < Slice.len sl
    · have hi : i.val < rl.length := by have := us_lt_iffA.1 h1; omega
      simp only [h1, ↓reduceIte]
      step as ⟨r, hr'⟩
      rw [tcb_reg_eqA, bind_ok]
      step as ⟨i3, hi3⟩
      have h3v : i3.val = i.val := by rw [hi3]; exact cast_usA i (by omega)
      step as ⟨i4, hi4⟩
      subst hi4
      rw [buf_set_eq, bind_ok]
      have hlen' : ((rl.take i.val).map regs).length = i.val := by simp; omega
      have hI3 := hM.set.bufs hb hI' i3 (by rw [h3v, hlen']) (by omega) (by omega) (L.mem s' (regWA snd r))
      step as ⟨i5, hi5⟩
      have hi5v : i5.val = i.val + 1 := by simpa using hi5
      have hr2 : r = regIdxA (rl[i.val]'hi) := by rw [hr']; simp [hsl]
      have hvb : (L.mem s' (regWA snd r)).bv = regs (rl[i.val]'hi) := by
        rw [hr2, ← regA_eq_regWA, snd_word_eqA hP hs hr hne (hM.agree _ _ hI') (a_reg hsa _), hreg]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hi5v, take_succ_mapA regs rl i.val hi, ← hvb]
      exact hI3
    · simp only [h1, ↓reduceIte, WP.spec_ok]
      have hi : i.val = rl.length := by
        have : ¬ i.val < rl.length := fun h => h1 (us_lt_iffA.2 (by omega))
        omega
      rw [hi, List.take_of_length_le (le_refl _)] at hI'
      exact hI'
  · simp only [hi0]
    exact ⟨le_refl _, by omega, hi0 ▸ hI⟩

/-- **`copy_mrs_fault`** of the sender's registers `rl` (x86 `copy_mrs_fault_rel` and its no-buffer twin):
message words `0 .. |rl|` under `I`. -/
theorem copy_mrs_fault_genA (hP : EPlaced T E R Bf) {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T)
    (hne : snd ≠ rcv) {s : S} (hM : MsgLawA st Bf I rcv buf g s) {regs : Fl4SpecA64.Register → Fl4SpecA64.Word}
    (hreg : ∀ r, (L.mem s (regA snd (regIdxA r))).bv = regs r) {sl : Slice U64} {rl : List Fl4SpecA64.Register}
    (hsl : sl.val = rl.map regIdxA) (hn : rl.length ≤ 120) :
    faults.copy_mrs_fault st s snd rcv sl buf ⦃ s2 => I s2 (rl.map regs) ⦄ := by
  unfold faults.copy_mrs_fault
  refine WP.spec_bind (copy_mrs_fault_loop0_genA hP hs hr hne hM hreg hsl hn) ?_
  rintro ⟨s1, i⟩ ⟨hi, hI⟩
  by_cases hb : buf = 0#u64
  · have hb' : (buf != 0#u64) = false := by simp [hb]
    simp only [hb', Bool.false_eq_true, ↓reduceIte]
    show (ok s1 : Result S) ⦃ fun s2 => I s2 (rl.map regs) ⦄
    rw [WP.spec_ok]
    rw [hi] at hI
    by_cases h4 : rl.length ≤ 4
    · rw [Nat.min_eq_left h4, List.take_of_length_le (le_refl _)] at hI; exact hI
    · rw [Nat.min_eq_right (by omega)] at hI
      have := hM.ext hb _ _ ((rl.drop 4).map regs) hI (by simp; omega)
      rw [← List.map_append, List.take_append_drop] at this
      exact this
  · have hb' : (buf != 0#u64) = true := by simpa using hb
    simp only [hb', ↓reduceIte]
    exact copy_mrs_fault_loop1_genA hP hs hr hne hM hb hreg hsl hn s1 i hi hI

/-! ## The arms of `set_mrs_fault` -/

/-- The sender's TCB flags word (`tcb::FLAGS`, `+3456`). -/
def tTflA (t : U64) : U64 := core.num.U64.wrapping_add t 3456#u64

theorem tcb_flags_eqA (s : S) (t : U64) : obj.Tcb.flags st t s ⦃ v => v = L.mem s (tTflA t) ⦄ := by
  unfold obj.Tcb.flags; step*; simp_all [tTflA]

/-- The sender's flags word while the message is written. -/
theorem snd_flags_eqA {s0 s : S} (hP : EPlaced T E R Bf) {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T)
    (hne : snd ≠ rcv) (hA : Agree (L.mem s0) (L.mem s) (fun b => ¬ RcvRegA rcv b ∧ ¬ BufW Bf b)) :
    L.mem s (tTflA snd) = L.mem s0 (tTflA snd) := by
  have hsa := hP.tcb snd hs
  have hv : (tTflA snd).val = snd.val + 3456 := tw_val hsa (by decide)
  have := hsa.align; have := hsa.fits
  refine hA _ (by unfold Aligned; rw [hv]; omega) ⟨?_, ?_⟩
  · rintro ⟨r', hr'⟩
    have := tcb_disj hP hr hs hne
    rw [regA_val (hP.tcb rcv hr) (regIdxA_lt r')] at hr'; have := regIdxA_lt r'; omega
  · rintro ⟨wp, hw, k, hk, he⟩
    have := hP.bt _ ⟨wp, hw, k, hk, he⟩ snd hs; omega

/-- The case selector of an unknown-syscall fault: no receive buffer, or the sender's `TRAP_SYSCALLS` flag clear
(FL4's l4h trap extension writes 24 more words and latches `FAULT_W1`; the spec has no such flag). -/
def TrapOffA (s : S) (snd buf : U64) : Prop :=
  buf = 0#u64 ∨ (L.mem s (tTflA snd) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64

theorem trap_extra_mrs_offA (s : S) (snd buf n : U64)
    (h : buf = 0#u64 ∨ (L.mem s (tTflA snd) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64) :
    faults.trap_extra_mrs st s snd buf n = ok (n, s) := by
  unfold faults.trap_extra_mrs
  by_cases hb : buf = 0#u64
  · rw [if_pos hb]
  · rw [if_neg hb]
    by_cases hn : (n != faults.TRAP_EXTRA_FIRST) = true
    · rw [if_pos hn]
    · rw [if_neg hn]
      rw [eq_of_spec_fd (tcb_flags_eqA (L := L) s snd)]
      simp only [lift, bind_ok, h.resolve_left hb, ↓reduceIte]

variable {A : Type} {ar : machine.Arch A}

open Fl4SpecA64 in
/-- **`set_mrs_fault` of an unknown-syscall fault** (x86 `set_mrs_fault_unknown`). -/
theorem set_mrs_fault_unknownA (hP : EPlaced T E R Bf) (s : S) (a : A) (σ : State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T) (hne : snd ≠ rcv)
    {xs : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs)) {n : Word}
    (hf : xs.tcbFault = some (.unknownSyscallException n)) (hM : MsgLawA st Bf I rcv buf g s)
    (htr : TrapOffA (L := L) s snd buf) :
    faults.set_mrs_fault st ar s a snd rcv buf ⦃ r =>
      r.1.val = g (usMsgA xs.tcbArch.tcbContext.userRegs n).length ∧
      I r.2 (usMsgA xs.tcbArch.tcbContext.userRegs n) ⦄ := by
  have hxs := hR.at_tcb hs hks
  have hfr := hxs.faultR
  unfold FaultRel at hfr
  rw [hf] at hfr
  obtain ⟨hty, hw0⟩ := hfr
  unfold faults.set_mrs_fault
  step with obj.Tcb.fault_type.spec as ⟨ty, hty'⟩
  step with obj.Tcb.fault_w0.spec as ⟨w0, hw0'⟩
  step with obj.Tcb.fault_w1.spec as ⟨w1, hw1'⟩
  step with obj.Tcb.fault_w2.spec as ⟨w2, hw2'⟩
  rw [tcb_reg_eqA, bind_ok]
  subst hty' hw0' hw1' hw2'
  rw [hty, if_neg (by unfold fl4_abi.consts.fault.CapFault; decide),
    if_pos (by unfold fl4_abi.consts.fault.UnknownSyscall; rfl)]
  simp only [lift, bind_ok]
  refine WP.spec_bind (copy_mrs_fault_genA hP hs hr hne hM (fun r => hxs.regs r) syscall_slice_valA
    (by decide)) ?_
  rintro s2 hI2
  refine WP.spec_bind (hM.set _ _ hI2 12#u64 (by simp [syscallMessage, Register.x0ToX7]) (by decide)
    (L.mem s (tFw0A snd))) ?_
  rintro ⟨k, s3⟩ ⟨hk, hI3⟩
  rw [hw0] at hI3
  show (faults.trap_extra_mrs st s3 snd buf k) ⦃ _ ⦄
  rw [trap_extra_mrs_offA s3 snd buf k (htr.imp id fun h => by rw [snd_flags_eqA hP hs hr hne (hM.agree _ _ hI3)]; exact h),
    WP.spec_ok]
  refine ⟨?_, hI3⟩
  rw [hk]; rfl

open Fl4SpecA64 in
/-- **`set_mrs_fault` of a user exception** (x86 `set_mrs_fault_user`). -/
theorem set_mrs_fault_userA (hP : EPlaced T E R Bf) (s : S) (a : A) (σ : State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T) (hne : snd ≠ rcv)
    {xs : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs)) {e c : Word}
    (hf : xs.tcbFault = some (.userException e c)) (hM : MsgLawA st Bf I rcv buf g s) :
    faults.set_mrs_fault st ar s a snd rcv buf ⦃ r =>
      r.1.val = g (ueMsgA xs.tcbArch.tcbContext.userRegs e c).length ∧
      I r.2 (ueMsgA xs.tcbArch.tcbContext.userRegs e c) ⦄ := by
  have hxs := hR.at_tcb hs hks
  have hfr := hxs.faultR
  unfold FaultRel at hfr
  rw [hf] at hfr
  obtain ⟨hty, hw0, hw1⟩ := hfr
  unfold faults.set_mrs_fault
  step with obj.Tcb.fault_type.spec as ⟨ty, hty'⟩
  step with obj.Tcb.fault_w0.spec as ⟨w0, hw0'⟩
  step with obj.Tcb.fault_w1.spec as ⟨w1, hw1'⟩
  step with obj.Tcb.fault_w2.spec as ⟨w2, hw2'⟩
  rw [tcb_reg_eqA, bind_ok]
  subst hty' hw0' hw1' hw2'
  rw [hty, if_neg (by unfold fl4_abi.consts.fault.CapFault; decide),
    if_neg (by unfold fl4_abi.consts.fault.UnknownSyscall; decide),
    if_pos (by unfold fl4_abi.consts.fault.UserException; rfl)]
  simp only [lift, bind_ok]
  refine WP.spec_bind (copy_mrs_fault_genA hP hs hr hne hM (fun r => hxs.regs r) exc_slice_valA
    (by decide)) ?_
  rintro s2 hI2
  refine WP.spec_bind (hM.set _ _ hI2 3#u64 (by simp [exceptionMessage]) (by decide) (L.mem s (tFw0A snd))) ?_
  rintro ⟨k3, s3⟩ ⟨-, hI3⟩
  refine WP.spec_mono (hM.set _ _ hI3 4#u64 (by simp [exceptionMessage]) (by decide) (L.mem s (tFw1A snd))) ?_
  rintro ⟨k4, s4⟩ ⟨hk4, hI4⟩
  rw [hw0, hw1, List.append_assoc] at hI4
  exact ⟨by rw [hk4]; rfl, hI4⟩

open Fl4SpecA64 in
/-- The timeout arm of `set_mrs_fault`, by the sender's SC word (shared by `set_mrs_fault_timeoutNA` and
`EpFaultTmoA`). -/
theorem set_mrs_fault_tmo_specA (s : S) (a : A) {snd rcv buf : U64} {P : U64 × S → Prop}
    (hty : L.mem s (tFaultA snd) = 5#u64)
    (h0 : L.mem s (scA snd) = 0#u64 → msg.set_mr st s rcv buf 0#u64 (L.mem s (tFw0A snd)) ⦃ P ⦄)
    (h1 : L.mem s (scA snd) ≠ 0#u64 → (do
        let (consumed, s1) ← schedcontext.update_consumed st ar s a (L.mem s (scA snd))
        let (len, s2) ← msg.set_mr st s1 rcv buf 0#u64 (L.mem s (tFw0A snd))
        msg.set_mr st s2 rcv buf len consumed) ⦃ P ⦄) :
    faults.set_mrs_fault st ar s a snd rcv buf ⦃ P ⦄ := by
  unfold faults.set_mrs_fault
  step with obj.Tcb.fault_type.spec as ⟨ty, hty'⟩
  step with obj.Tcb.fault_w0.spec as ⟨w0, hw0'⟩
  step with obj.Tcb.fault_w1.spec as ⟨w1, hw1'⟩
  step with obj.Tcb.fault_w2.spec as ⟨w2, hw2'⟩
  rw [tcb_reg_eqA, bind_ok]
  subst hty' hw0' hw1' hw2'
  rw [hty, if_neg (by unfold fl4_abi.consts.fault.CapFault; decide),
    if_neg (by unfold fl4_abi.consts.fault.UnknownSyscall; decide),
    if_neg (by unfold fl4_abi.consts.fault.UserException; decide),
    if_pos (by unfold fl4_abi.consts.fault.Timeout; rfl)]
  step with obj.Tcb.sc.spec as ⟨i, hi⟩
  subst hi
  rw [eq_of_spec_fd (obj.Sc.is_null.spec _), bind_ok]
  by_cases hz : L.mem s (scA snd) = 0#u64
  · simp only [hz, decide_true, ↓reduceIte]
    exact h0 hz
  · simp only [decide_eq_false hz, Bool.false_eq_true, ↓reduceIte]
    exact h1 hz

open Fl4SpecA64 in
/-- **`set_mrs_fault` of a timeout fault of a sender without SC** (x86 `set_mrs_fault_timeout`). -/
theorem set_mrs_fault_timeoutNA (hP : EPlaced T E R Bf) (s : S) (a : A) (σ : State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) {snd rcv : U64} (hs : snd ∈ T)
    {xs : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs)) {b : Word}
    (hf : xs.tcbFault = some (.timeout b)) (hsc : L.mem s (scA snd) = 0#u64) (hM : MsgLawA st Bf I rcv buf g s) :
    faults.set_mrs_fault st ar s a snd rcv buf ⦃ r => r.1.val = g [b].length ∧ I r.2 [b] ⦄ := by
  have hxs := hR.at_tcb hs hks
  have hfr := hxs.faultR
  unfold FaultRel at hfr
  rw [hf] at hfr
  obtain ⟨hty, hw0⟩ := hfr
  refine set_mrs_fault_tmo_specA s a hty (fun _ => ?_) (fun h => absurd hsc h)
  refine WP.spec_mono (hM.set _ _ hM.start 0#u64 rfl (by decide) (L.mem s (tFw0A snd))) ?_
  rintro ⟨k, s1⟩ ⟨hk, hI⟩
  rw [hw0, List.nil_append] at hI
  exact ⟨by rw [hk]; rfl, hI⟩

open Fl4SpecA64 in
/-- **`set_mrs_fault` of a VM fault** (x86 `set_mrs_fault_vm`). -/
theorem set_mrs_fault_vmA (hP : EPlaced T E R Bf) (s : S) (a : A) (σ : State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) {snd rcv : U64} (hs : snd ∈ T)
    {xs : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs)) {va : VSpaceRef} {d : List Word}
    (hf : xs.tcbFault = some (.archFault (.vmFault va d))) (hM : MsgLawA st Bf I rcv buf g s) :
    faults.set_mrs_fault st ar s a snd rcv buf ⦃ r =>
      r.1.val = g (vmMsgA (xs.tcbArch.tcbContext.userRegs .faultIP) va d).length ∧
      I r.2 (vmMsgA (xs.tcbArch.tcbContext.userRegs .faultIP) va d) ⦄ := by
  have hxs := hR.at_tcb hs hks
  have hfr := hxs.faultR
  unfold FaultRel at hfr
  rw [hf] at hfr
  obtain ⟨hty, hw0, hd⟩ := hfr
  have hpc : (L.mem s (regWA snd layout.reg.FAULT_IP)).bv = xs.tcbArch.tcbContext.userRegs .faultIP := by
    rw [← regIdxA_faultIP]; exact hxs.regs _
  unfold faults.set_mrs_fault
  step with obj.Tcb.fault_type.spec as ⟨ty, hty'⟩
  step with obj.Tcb.fault_w0.spec as ⟨w0, hw0'⟩
  step with obj.Tcb.fault_w1.spec as ⟨w1, hw1'⟩
  step with obj.Tcb.fault_w2.spec as ⟨w2, hw2'⟩
  rw [tcb_reg_eqA, bind_ok]
  subst hty' hw0' hw1' hw2'
  rw [hty, if_neg (by unfold fl4_abi.consts.fault.CapFault; decide),
    if_neg (by unfold fl4_abi.consts.fault.UnknownSyscall; decide),
    if_neg (by unfold fl4_abi.consts.fault.UserException; decide),
    if_neg (by unfold fl4_abi.consts.fault.Timeout; decide),
    if_neg (by unfold fl4_abi.consts.fault.DebugException; decide),
    if_pos (by unfold fl4_abi.consts.fault.VMFault; rfl)]
  refine WP.spec_bind (hM.set _ _ hM.start 0#u64 rfl (by decide) _) ?_
  rintro ⟨_, s1⟩ ⟨-, hI1⟩
  refine WP.spec_bind (hM.set _ _ hI1 1#u64 rfl (by decide) _) ?_
  rintro ⟨_, s2⟩ ⟨-, hI2⟩
  refine WP.spec_bind (hM.set _ _ hI2 2#u64 rfl (by decide) _) ?_
  rintro ⟨_, s3⟩ ⟨-, hI3⟩
  refine WP.spec_mono (hM.set _ _ hI3 3#u64 rfl (by decide) _) ?_
  rintro ⟨k, s4⟩ ⟨hk, hI4⟩
  have hl : [(L.mem s (regWA snd layout.reg.FAULT_IP)).bv] ++ [(L.mem s (tFw0A snd)).bv] ++
      [(L.mem s (tFw2A snd)).bv] ++ [(L.mem s (tFw1A snd)).bv] =
      vmMsgA (xs.tcbArch.tcbContext.userRegs .faultIP) va d := by
    rw [hpc, hw0, hd]; rfl
  rw [List.nil_append, hl] at hI4
  exact ⟨by rw [hk, ← hl]; rfl, hI4⟩

open Fl4SpecA64 in
/-- The arms writing the one word `w0` at index 0 (`VCPUFault`, `VPPIEvent`, `VGICMaintenance` with an index). -/
theorem set_mr_w0A {s : S} (hM : MsgLawA st Bf I rcv buf g s) {snd : U64} {w : Word}
    (hw : (L.mem s (tFw0A snd)).bv = w) :
    msg.set_mr st s rcv buf 0#u64 (L.mem s (tFw0A snd)) ⦃ r => r.1.val = g [w].length ∧ I r.2 [w] ⦄ :=
  WP.spec_mono (hM.set _ _ hM.start 0#u64 rfl (by decide) _) fun _ ⟨hk, hI⟩ => by
    rw [List.nil_append, hw] at hI; exact ⟨by rw [hk]; rfl, hI⟩

open Fl4SpecA64 in
/-- **`set_mrs_fault` of a VCPU fault**. -/
theorem set_mrs_fault_vcpuA (s : S) (a : A) (σ : State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) {snd rcv : U64} (hs : snd ∈ T)
    {xs : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs)) {h : Data}
    (hf : xs.tcbFault = some (.archFault (.vcpuFault h))) (hM : MsgLawA st Bf I rcv buf g s) :
    faults.set_mrs_fault st ar s a snd rcv buf ⦃ r => r.1.val = g [h].length ∧ I r.2 [h] ⦄ := by
  have hfr := (hR.at_tcb hs hks).faultR
  unfold FaultRel at hfr
  rw [hf] at hfr
  obtain ⟨hty, hw0⟩ := hfr
  unfold faults.set_mrs_fault
  step with obj.Tcb.fault_type.spec as ⟨ty, hty'⟩
  step with obj.Tcb.fault_w0.spec as ⟨w0, hw0'⟩
  step with obj.Tcb.fault_w1.spec as ⟨w1, hw1'⟩
  step with obj.Tcb.fault_w2.spec as ⟨w2, hw2'⟩
  rw [tcb_reg_eqA, bind_ok]
  subst hty' hw0' hw1' hw2'
  rw [hty, if_neg (by unfold fl4_abi.consts.fault.CapFault; decide),
    if_neg (by unfold fl4_abi.consts.fault.UnknownSyscall; decide),
    if_neg (by unfold fl4_abi.consts.fault.UserException; decide),
    if_neg (by unfold fl4_abi.consts.fault.Timeout; decide),
    if_neg (by unfold fl4_abi.consts.fault.DebugException; decide),
    if_neg (by unfold fl4_abi.consts.fault.VMFault; decide),
    if_pos (by unfold fl4_abi.consts.fault.VCPUFault; rfl)]
  exact set_mr_w0A hM hw0

open Fl4SpecA64 in
/-- **`set_mrs_fault` of a VGIC maintenance fault with a valid index**. -/
theorem set_mrs_fault_vgicA (s : S) (a : A) (σ : State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) {snd rcv : U64} (hs : snd ∈ T)
    {xs : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs)) {i : Data}
    (hf : xs.tcbFault = some (.archFault (.vgicMaintenance (some i)))) (hM : MsgLawA st Bf I rcv buf g s) :
    faults.set_mrs_fault st ar s a snd rcv buf ⦃ r => r.1.val = g [i].length ∧ I r.2 [i] ⦄ := by
  have hfr := (hR.at_tcb hs hks).faultR
  unfold FaultRel at hfr
  rw [hf] at hfr
  obtain ⟨hty, hw1, hw0⟩ := hfr
  unfold faults.set_mrs_fault
  step with obj.Tcb.fault_type.spec as ⟨ty, hty'⟩
  step with obj.Tcb.fault_w0.spec as ⟨w0, hw0'⟩
  step with obj.Tcb.fault_w1.spec as ⟨w1, hw1'⟩
  step with obj.Tcb.fault_w2.spec as ⟨w2, hw2'⟩
  rw [tcb_reg_eqA, bind_ok]
  subst hty' hw0' hw1' hw2'
  rw [hty, if_neg (by unfold fl4_abi.consts.fault.CapFault; decide),
    if_neg (by unfold fl4_abi.consts.fault.UnknownSyscall; decide),
    if_neg (by unfold fl4_abi.consts.fault.UserException; decide),
    if_neg (by unfold fl4_abi.consts.fault.Timeout; decide),
    if_neg (by unfold fl4_abi.consts.fault.DebugException; decide),
    if_neg (by unfold fl4_abi.consts.fault.VMFault; decide),
    if_neg (by unfold fl4_abi.consts.fault.VCPUFault; decide),
    if_pos (by unfold fl4_abi.consts.fault.VGICMaintenance; rfl), hw1]
  simp only [show ((1#u64 : U64) != 0#u64) = true by decide, ↓reduceIte]
  exact set_mr_w0A hM hw0

open Fl4SpecA64 in
/-- **`set_mrs_fault` of a virtual PPI event**. -/
theorem set_mrs_fault_vppiA (s : S) (a : A) (σ : State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) {snd rcv : U64} (hs : snd ∈ T)
    {xs : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs)) {irq : Irq}
    (hf : xs.tcbFault = some (.archFault (.vppiEvent irq))) (hM : MsgLawA st Bf I rcv buf g s) :
    faults.set_mrs_fault st ar s a snd rcv buf ⦃ r =>
      r.1.val = g [ucast 64 irq].length ∧ I r.2 [ucast 64 irq] ⦄ := by
  have hfr := (hR.at_tcb hs hks).faultR
  unfold FaultRel at hfr
  rw [hf] at hfr
  obtain ⟨hty, hw0⟩ := hfr
  have hw : (L.mem s (tFw0A snd)).bv = ucast 64 irq := by
    apply BitVec.eq_of_toNat_eq
    have hlt : irq.toNat < 2 ^ 13 := irq.isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    exact hw0
  unfold faults.set_mrs_fault
  step with obj.Tcb.fault_type.spec as ⟨ty, hty'⟩
  step with obj.Tcb.fault_w0.spec as ⟨w0, hw0'⟩
  step with obj.Tcb.fault_w1.spec as ⟨w1, hw1'⟩
  step with obj.Tcb.fault_w2.spec as ⟨w2, hw2'⟩
  rw [tcb_reg_eqA, bind_ok]
  subst hty' hw0' hw1' hw2'
  rw [hty, if_neg (by unfold fl4_abi.consts.fault.CapFault; decide),
    if_neg (by unfold fl4_abi.consts.fault.UnknownSyscall; decide),
    if_neg (by unfold fl4_abi.consts.fault.UserException; decide),
    if_neg (by unfold fl4_abi.consts.fault.Timeout; decide),
    if_neg (by unfold fl4_abi.consts.fault.DebugException; decide),
    if_neg (by unfold fl4_abi.consts.fault.VMFault; decide),
    if_neg (by unfold fl4_abi.consts.fault.VCPUFault; decide),
    if_neg (by unfold fl4_abi.consts.fault.VGICMaintenance; decide),
    if_pos (by unfold fl4_abi.consts.fault.VPPIEvent; rfl)]
  exact set_mr_w0A hM hw

end Fl4

end

end Fl4ProofsA64.P3.Endp
