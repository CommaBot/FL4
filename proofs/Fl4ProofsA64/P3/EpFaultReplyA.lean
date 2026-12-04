/-
P3 (AArch64): **the handler's reply to a fault** — FL4's `faults::handle_fault_reply` against l4v's
`handle_fault_reply` applied to the replier's message (x86 `P3/IpcFaultReply`).

* `copy_mrs_fault_reply_relA`: the receiver's registers get the sanitised message words (registers first, then the
  replier's IPC buffer), and only those register words are written (`RcvRegsW`).
* `handle_fault_reply_regsA`: the program result and the spec's payload (`getMessageInfo`, `lookupIpcBuffer`,
  `getMrs`, `handleFaultReply`) agree on the restart flag, and on the new state: the receiver's `tcbArch` only.

Case selectors (no named premise), each needed because FL4 and the l4v port differ outside them:
* [S] the receiver has no VCPU: FL4's `sanitise_vcpu_spsr` is not l4v's `sanitise_register True`.
* [S] UnknownSyscall: the reply is shorter than `TRAP_FULL_LENGTH`, or the fault was not sent in the long form
  (`fault_w1 = 0`): FL4's trap-syscalls extension writes more registers.
* [S] Timeout: the reply has at most 12 words: FL4's `TIMEOUT_REPLY_MESSAGE` (seL4 C's order) and the port's
  `timeoutMessage` (`X0 .. X30` in order) agree on the first 12 registers only.
The debug fault is unreachable (`FaultRel'` has no type 4).
-/
import Fl4ProofsA64.P3.EpSendRecvA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

noncomputable section

section Spec
open Fl4SpecA64

/-- The receiver with the register writes `l`, in order. -/
def faultRegsA (x : Tcb) (l : List (Register × Word)) : Tcb := l.foldl (fun y p => setReg y p.1 p.2) x

/-- The same writes on a user context. -/
def faultUcA (u : UserContext) (l : List (Register × Word)) : UserContext := l.foldl (fun v p => setRegUc v p.1 p.2) u

/-- The writes of a fault reply: each register of `rl` with the sanitised message word. -/
def faultPairsA (rl : List Register) (V : List Word) : List (Register × Word) :=
  (rl.zip V).map fun p => (p.1, sanitiseRegister false p.1 p.2)

theorem faultRegsA_eq : ∀ (l : List (Register × Word)) (x : Tcb),
    faultRegsA x l = { x with tcbArch := archTcbContextSet (faultUcA x.tcbArch.tcbContext l) x.tcbArch }
  | [], x => rfl
  | p :: l, x => by
    show faultRegsA (setReg x p.1 p.2) l = _
    rw [faultRegsA_eq l]
    rfl

theorem faultRegsA_arch (l : List (Register × Word)) (x : Tcb) :
    faultRegsA x l = { x with tcbArch := (faultRegsA x l).tcbArch } := by rw [faultRegsA_eq]

theorem faultRegsA_take_succ (x : Tcb) (l : List (Register × Word)) (i : Nat) (hi : i < l.length) :
    faultRegsA x (l.take (i + 1)) = setReg (faultRegsA x (l.take i)) l[i].1 l[i].2 := by
  rw [List.take_succ_eq_append_getElem hi]
  unfold faultRegsA
  rw [List.foldl_append]
  rfl

theorem zipWithMx_setRegA (b : Bool) : ∀ (rl : List Register) (V : List Word) (u : UserContext),
    Fl4Spec.NonDet.zipWithMx (fun r v => setRegister r <| sanitiseRegister b r v) rl V u =
      ({((), faultUcA u ((rl.zip V).map fun p => (p.1, sanitiseRegister b p.1 p.2)))}, False)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | r :: rl, v :: V, u => by
    unfold Fl4Spec.NonDet.zipWithMx
    rw [nd_bind_one' (show setRegister r (sanitiseRegister b r v) u =
      ({((), setRegUc u r (sanitiseRegister b r v))}, False) from rfl), zipWithMx_setRegA b rl V]
    rfl

/-- `as_user` of a deterministic computation on the user context. -/
theorem asUser_writeA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    {f : UserMonad Unit} {u : UserContext} (hf : f (archTcbContextGet x.tcbArch) = ({((), u)}, False)) :
    asUser (Z := Unit) t f σ = ({((), updK σ t (.tcb { x with tcbArch := archTcbContextSet u x.tcbArch }))}, False) := by
  unfold asUser
  show (Fl4Spec.NonDet.getsThe _ >>= _) σ = _
  rw [nd_bind_one (getTcb_eq hk)]
  show ((pure _ : Fl4Spec.NonDet (State Unit) UserContext) >>= _) σ = _
  rw [nd_pure_bind']
  show (Fl4Spec.NonDet.selectF _ >>= _) σ = _
  rw [nd_bind_one (show Fl4Spec.NonDet.selectF (σ := State Unit) (f (archTcbContextGet x.tcbArch)) σ =
      ({(((), u), σ)}, False) by
    rw [hf]; simp only [Fl4Spec.NonDet.selectF]
    ext ⟨a', c⟩ <;> simp)]
  show ((pure _ : Fl4Spec.NonDet (State Unit) Tcb) >>= _) σ = _
  rw [nd_pure_bind']
  exact (nd_bind_one (setObject_eq (o' := KernelObject.tcb { x with tcbArch := archTcbContextSet u x.tcbArch })
    hk rfl) _).trans rfl

/-- l4v `handle_fault_reply`'s register arm, for a receiver without a VCPU. -/
theorem hfr_zipA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hv : x.tcbArch.tcbVcpu = none) (rl : List Register) (V : List Word) (label : Data) :
    (do
      let g ← archGetSanitiseRegisterInfo t
      asUser (Z := Unit) t <| Fl4Spec.NonDet.zipWithMx
        (fun r v => setRegister r <| sanitiseRegister g r v) rl V
      return decide (label = 0) : SMonad Unit Bool) σ =
      ({(decide (label = 0), updK σ t (.tcb (faultRegsA x (faultPairsA rl V))))}, False) := by
  have hg : archGetSanitiseRegisterInfo (Z := Unit) t σ = ({(false, σ)}, False) := by
    unfold archGetSanitiseRegisterInfo
    rw [nd_bind_singleA (show archThreadGet (Z := Unit) ArchTcb.tcbVcpu t σ = ({(none, σ)}, False) by
      unfold archThreadGet
      rw [nd_bind_singleA (getTcb_oneA hk)]
      show _ = _
      rw [← hv]; rfl)]
    rfl
  rw [nd_bind_singleA hg, nd_bind_one (asUser_writeA hk (zipWithMx_setRegA false rl V _)), faultRegsA_eq]
  rfl

theorem zip_takeA {α β : Type} (n : Nat) : ∀ (l : List α) (m : List β), m.length ≤ n → l.zip m = (l.take n).zip m := by
  induction n with
  | zero => intro l m h; cases m with
    | nil => simp
    | cons _ _ => simp at h
  | succ n ih =>
    intro l m h
    cases l with
    | nil => simp
    | cons a l => cases m with
      | nil => simp
      | cons b m => simp only [List.take_succ_cons, List.zip_cons_cons]; rw [ih l m (by simpa using h)]

/-- FL4's `TIMEOUT_REPLY_MESSAGE` as l4v registers (seL4 C's order). -/
def fl4TimeoutMessage : List Register :=
  [.faultIP, .spEl0, .spsrEl1, .x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x16, .x17, .x18, .x29, .x30,
    .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28]

theorem timeout_take12A : timeoutMessage.take 12 = fl4TimeoutMessage.take 12 := by decide

end Spec

theorem timeout_slice_valA :
    (Array.to_slice faults.TIMEOUT_REPLY_MESSAGE).val = fl4TimeoutMessage.map regIdxA := by
  unfold faults.TIMEOUT_REPLY_MESSAGE layout.reg.X0 layout.reg.X1 layout.reg.X2 layout.reg.X3 layout.reg.X4
    layout.reg.X5 layout.reg.X6 layout.reg.X7 layout.reg.X8 layout.reg.X9 layout.reg.X10 layout.reg.X11
    layout.reg.X12 layout.reg.X13 layout.reg.X14 layout.reg.X15 layout.reg.X16 layout.reg.X17 layout.reg.X18
    layout.reg.X19 layout.reg.X20 layout.reg.X21 layout.reg.X22 layout.reg.X23 layout.reg.X24 layout.reg.X25
    layout.reg.X26 layout.reg.X27 layout.reg.X28 layout.reg.X29 layout.reg.X30 layout.reg.FAULT_IP
    layout.reg.SP_EL0 layout.reg.SPSR_EL1
  rfl

/-- The receiver's register words of `rl`. -/
def RcvRegsW (rcv : U64) (rl : List Fl4SpecA64.Register) (b : U64) : Prop := ∃ r ∈ rl, b = regA rcv (regIdxA r)

/-- The receiver's VCPU word (`tcb::VCPU`). -/
def tVcpuA (t : U64) : U64 := core.num.U64.wrapping_add t 3664#u64

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {SR : S → Fl4SpecA64.State Unit → Prop}

/-- FL4's `sanitise_for_tcb` of a thread without a VCPU is l4v's `sanitise_register False`. -/
theorem sanitise_for_tcb_offA (s : S) (t v : U64) (r : Fl4SpecA64.Register) (h0 : L.mem s (tVcpuA t) = 0#u64) :
    ∃ w : U64, regs.sanitise_for_tcb st s t (regIdxA r) v = ok w ∧ w.bv = Fl4SpecA64.sanitiseRegister false r v.bv := by
  have hsan : ∃ w : U64, regs.sanitise (regIdxA r) v = ok w ∧ w.bv = Fl4SpecA64.sanitiseRegister false r v.bv := by
    have hiff : regIdxA r = layout.reg.SPSR_EL1 ↔ r = .spsrEl1 := by
      have hs : layout.reg.SPSR_EL1 = regIdxA .spsrEl1 := by unfold layout.reg.SPSR_EL1; rfl
      rw [hs]
      exact ⟨fun h => regIdxA_inj (congrArg UScalar.val h), fun h => by rw [h]⟩
    unfold regs.sanitise
    by_cases h : r = .spsrEl1
    · rw [if_pos (hiff.2 h)]
      have hf : regs.PSTATE_FLAGS = 4026531840#u64 := by unfold regs.PSTATE_FLAGS; rfl
      have hu : regs.PSTATE_USER = ok 320#u64 := by
        unfold regs.PSTATE_USER
        obtain ⟨i, hi, hiv⟩ := spec_existsA (show (1#u64 <<< 6#i32) ⦃ i => i.bv = 64#64 ⦄ by
          step as ⟨i, _, h2⟩; rw [h2]; rfl)
        obtain ⟨j, hj, hjv⟩ := spec_existsA (show (1#u64 <<< 8#i32) ⦃ i => i.bv = 256#64 ⦄ by
          step as ⟨i, _, h2⟩; rw [h2]; rfl)
        rw [hi, bind_ok, hj, bind_ok]
        congr 1
        apply UScalar.eq_of_val_eq
        show (i.bv ||| j.bv).toNat = 320
        rw [hiv, hjv]; rfl
      simp only [lift, bind_ok, hf, hu]
      refine ⟨_, rfl, ?_⟩
      subst h
      rfl
    · rw [if_neg (fun e => h (hiff.1 e))]
      refine ⟨v, rfl, ?_⟩
      cases r <;> first | rfl | exact absurd rfl h
  obtain ⟨w, hw, hb⟩ := hsan
  refine ⟨w, ?_, hb⟩
  unfold regs.sanitise_for_tcb
  by_cases h : regIdxA r = layout.reg.SPSR_EL1
  · rw [if_pos h, eq_of_spec_fd (vcpu.bound.spec (L := L) s t)]
    simp only [bind_ok]
    rw [show L.mem s (core.num.U64.wrapping_add t 3664#u64) = 0#u64 from h0]
    simpa using hw
  · rw [if_neg h]; exact hw

/-- The loop invariant of `copy_mrs_fault_reply`: the first `i` writes of `ps` done from `s0`. -/
def FrInvA (T E R : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (SR : S → Fl4SpecA64.State Unit → Prop) (s0 : S)
    (σ : Fl4SpecA64.State Unit) (rcv : U64) (xr : Fl4SpecA64.Tcb) (rl : List Fl4SpecA64.Register)
    (ps : List (Fl4SpecA64.Register × Fl4SpecA64.Word)) (i : Nat) (s : S) : Prop :=
  EpStateRel T E R Bf (L.mem s) (updK σ (specPtr rcv) (.tcb (faultRegsA xr (ps.take i)))) ∧
    SR s (updK σ (specPtr rcv) (.tcb (faultRegsA xr (ps.take i)))) ∧
    WritesIn st s0 s (RcvRegsW rcv rl) ∧ WritesIn st s0 s (EWrite T E R Bf)

theorem FrInvA.init {s : S} {σ : Fl4SpecA64.State Unit} (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {rcv : U64} {xr : Fl4SpecA64.Tcb} (hkr : σ.kheap (specPtr rcv) = some (.tcb xr))
    (rl : List Fl4SpecA64.Register) (ps : List (Fl4SpecA64.Register × Fl4SpecA64.Word)) :
    FrInvA (L := L) T E R Bf SR s σ rcv xr rl ps 0 s := by
  have h : updK σ (specPtr rcv) (.tcb (faultRegsA xr (ps.take 0))) = σ := updK_selfA hkr
  unfold FrInvA
  rw [h]
  exact ⟨hR, hSR, WritesIn.refl _ _, WritesIn.refl _ _⟩

theorem FrInvA.step (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) {s0 s : S}
    {σ : Fl4SpecA64.State Unit} {rcv : U64} (hr : rcv ∈ T) {xr : Fl4SpecA64.Tcb} {rl : List Fl4SpecA64.Register}
    {ps : List (Fl4SpecA64.Register × Fl4SpecA64.Word)} {i : Nat} (h : FrInvA (L := L) T E R Bf SR s0 σ rcv xr rl ps i s)
    (hi : i < ps.length) (hm : ps[i].1 ∈ rl) {w : U64} (hw : w.bv = ps[i].2) :
    FrInvA (L := L) T E R Bf SR s0 σ rcv xr rl ps (i + 1) (L.wr s (regA rcv (regIdxA ps[i].1)) w) := by
  obtain ⟨hR, hSR, hW, hE⟩ := h
  have hta := hP.tcb rcv hr
  have hk : (updK σ (specPtr rcv) (.tcb (faultRegsA xr (ps.take i)))).kheap (specPtr rcv) =
      some (.tcb (faultRegsA xr (ps.take i))) := by simp
  obtain ⟨hR1, hW1, hS1⟩ := write_reg_rel hP s _ hR hr hk ps[i].1 w
  have hupd : updK (updK σ (specPtr rcv) (.tcb (faultRegsA xr (ps.take i)))) (specPtr rcv)
        (.tcb (setReg (faultRegsA xr (ps.take i)) ps[i].1 w.bv)) =
      updK σ (specPtr rcv) (.tcb (faultRegsA xr (ps.take (i + 1)))) := by
    rw [faultRegsA_take_succ xr ps i hi, hw]
    unfold updK
    simp only [Function.update_idem]
  have hN : Fl4ProofsA64.P3.Endp.NoBlockE (updK σ (specPtr rcv) (.tcb (faultRegsA xr (ps.take i))))
      (updK (updK σ (specPtr rcv) (.tcb (faultRegsA xr (ps.take i)))) (specPtr rcv)
        (.tcb (setReg (faultRegsA xr (ps.take i)) ps[i].1 w.bv))) :=
    NoBlockE.tcbK hk _ rfl rfl
  have hS' := hO.stable _ _ _ _ hSR hW1 hS1 hN
  rw [hupd] at hR1 hS'
  have hn : WritesIn st s (L.wr s (regA rcv (regIdxA ps[i].1)) w) (RcvRegsW rcv rl) :=
    (writesIn_wr (a_reg hta ps[i].1).1).mono fun c hc => ⟨_, hm, hc⟩
  exact ⟨hR1, hS', (hW.trans hn).mono fun _ h => h.elim id id, (hE.trans hW1).mono fun _ h => h.elim id id⟩

/-- The receiver's VCPU word and fault words are not register words. -/
theorem rcvRegs_keepA (hP : EPlaced T E R Bf) {rcv : U64} (hr : rcv ∈ T) {rl : List Fl4SpecA64.Register} {s s' : S}
    (hW : WritesIn st s s' (RcvRegsW rcv rl)) {K : U64} (hK : K.val < 4096) (hK8 : K.val % 8 = 0)
    (hoff : K.val < 256 ∨ 552 ≤ K.val) :
    L.mem s' (core.num.U64.wrapping_add rcv K) = L.mem s (core.num.U64.wrapping_add rcv K) := by
  have hta := hP.tcb rcv hr
  refine hW.2.2 _ (field_aligned hta hK hK8) ?_
  rintro ⟨r, -, e⟩
  have h1 := congrArg UScalar.val e
  have hfit := hta.fits
  rw [wadd_valA rcv K.val (by omega) K rfl, regA_val hta (regIdxA_lt r)] at h1
  have := regIdxA_lt r
  omega

/-- The data the two loops need: the replier's message `V` and the pair list. -/
structure FrDataA (rl : List Fl4SpecA64.Register) (V : List Fl4SpecA64.Word) (n : Nat) : Prop where
  nrl : n ≤ rl.length
  small : rl.length < 64

theorem faultPairsA_get {rl : List Fl4SpecA64.Register} {V : List Fl4SpecA64.Word} {i : Nat} (h1 : i < rl.length)
    (h2 : i < V.length) : ∃ h : i < (faultPairsA rl V).length,
      (faultPairsA rl V)[i] = (rl[i], Fl4SpecA64.sanitiseRegister false rl[i] V[i]) := by
  have h : i < (faultPairsA rl V).length := by simp [faultPairsA]; omega
  exact ⟨h, by simp [faultPairsA]⟩

/-- One sanitised register write of the loops, from the message word `v`. -/
theorem FrInvA.write (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) {s0 s : S}
    {σ : Fl4SpecA64.State Unit} {rcv : U64} (hr : rcv ∈ T) {xr : Fl4SpecA64.Tcb} {rl : List Fl4SpecA64.Register}
    {V : List Fl4SpecA64.Word} {i : Nat}
    (h : FrInvA (L := L) T E R Bf SR s0 σ rcv xr rl (faultPairsA rl V) i s) (hi : i < rl.length) (hiV : i < V.length)
    (hv0 : L.mem s0 (tVcpuA rcv) = 0#u64) {v : U64} (hv : v.bv = V[i]) :
    ∃ w : U64, regs.sanitise_for_tcb st s rcv (regIdxA rl[i]) v = ok w ∧
      FrInvA (L := L) T E R Bf SR s0 σ rcv xr rl (faultPairsA rl V) (i + 1) (L.wr s (regA rcv (regIdxA rl[i])) w) := by
  have h0 : L.mem s (tVcpuA rcv) = 0#u64 :=
    (rcvRegs_keepA hP hr h.2.2.1 (K := 3664#u64) (by simp) (by simp) (by simp)).trans hv0
  obtain ⟨w, hw, hb⟩ := sanitise_for_tcb_offA (L := L) s rcv v rl[i] h0
  obtain ⟨hlt, hp⟩ := faultPairsA_get hi hiV
  have hs := FrInvA.step hO hP hr h hlt (by rw [hp]; exact List.getElem_mem _) (w := w)
    (by rw [hp, hb, hv])
  rw [hp] at hs
  exact ⟨w, hw, hs⟩

/-- **`copy_mrs_fault_reply`** (x86 `cmfr_top`): the first `n = min len |rl|` registers of `rl` get the sanitised
words of the replier's message `V` (l4v `get_mrs`); without a replier buffer, the first `min n 4`. -/
theorem copy_mrs_fault_reply_relA (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) {th : TypedHeapA}
    (s : S) (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hC : BufCover st T Bf s σ) (hNative : BufNativeA T (L.mem s))
    {rcv snd : U64} (hr : rcv ∈ T) (hs : snd ∈ T) (hne : snd ≠ rcv) (hts : th snd = some .tcb)
    {xs xr : Fl4SpecA64.Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr)) (hv0 : L.mem s (tVcpuA rcv) = 0#u64)
    {sl : Slice U64} {rl : List Fl4SpecA64.Register} (hsl : sl.val = rl.map regIdxA) (hn : rl.length < 64)
    (len : U64) (hlen : len.val ≤ 120) :
    faults.copy_mrs_fault_reply st s snd rcv sl len ⦃ s' =>
      EpStateRel T E R Bf (L.mem s') (updK σ (specPtr rcv) (.tcb (faultRegsA xr (faultPairsA rl
          (specMrsA xs.tcbArch.tcbContext.userRegs (ipcBufOfA false xs) σ.machineState.underlyingMemory len.val))))) ∧
        SR s' (updK σ (specPtr rcv) (.tcb (faultRegsA xr (faultPairsA rl
          (specMrsA xs.tcbArch.tcbContext.userRegs (ipcBufOfA false xs) σ.machineState.underlyingMemory len.val))))) ∧
        WritesIn st s s' (RcvRegsW rcv rl) ∧ WritesIn st s s' (EWrite T E R Bf) ⦄ := by
  set V := specMrsA xs.tcbArch.tcbContext.userRegs (ipcBufOfA false xs) σ.machineState.underlyingMemory len.val with hV
  set ps := faultPairsA rl V with hpsdef
  have hslen : (Slice.len sl).val = rl.length := by simp [Slice.len, hsl]
  have hcast : (UScalar.cast .U64 (Slice.len sl)).val = rl.length := by
    rw [cast_usA _ (by omega), hslen]
  have hN : msg.N_MSG_REGISTERS.val = 4 := by unfold msg.N_MSG_REGISTERS; rfl
  set m := min len.val rl.length with hm
  have hps : ps.length = min rl.length V.length := by simp [ps, faultPairsA]
  have hVlen : V.length = min len.val (match ipcBufOfA false xs with | none => 4 | some _ => 120) :=
    specMrsA_length _ _ _ _
  have hsndx : ∀ (i : Nat) (s' : S), FrInvA (L := L) T E R Bf SR s σ rcv xr rl ps i s' →
      TcbRelE R (L.mem s') snd xs := fun i s' hI => by
    refine hI.1.at_tcb hs ?_
    have : specPtr snd ≠ specPtr rcv := fun h => hne (specPtr_inj h)
    simpa [this] using hks
  -- the end: `i` writes done and `ps` has no more than `i`
  have fin : ∀ (i : Nat) (s' : S), FrInvA (L := L) T E R Bf SR s σ rcv xr rl ps i s' → ps.length ≤ i →
      EpStateRel T E R Bf (L.mem s') (updK σ (specPtr rcv) (.tcb (faultRegsA xr ps))) ∧
        SR s' (updK σ (specPtr rcv) (.tcb (faultRegsA xr ps))) ∧
        WritesIn st s s' (RcvRegsW rcv rl) ∧ WritesIn st s s' (EWrite T E R Bf) := fun i s' hI hle => by
    unfold FrInvA at hI
    rwa [List.take_of_length_le hle] at hI
  unfold faults.copy_mrs_fault_reply
  simp only [lift, bind_ok]
  have hnn : ∃ nn : Usize, (if len < UScalar.cast .U64 (Slice.len sl) then ok (UScalar.cast .Usize len)
      else ok (Slice.len sl) : Result Usize) = ok nn ∧ nn.val = m := by
    by_cases h : len < UScalar.cast .U64 (Slice.len sl)
    · have h' : len.val < rl.length := by rw [← hcast]; exact (UScalar.lt_equiv _ _).1 h
      refine ⟨_, if_pos h, ?_⟩
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by
        have : (2 : Nat) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) (by
          rcases System.Platform.numBits_eq with h | h <;> simp [h])
        omega)]
      omega
    · have h' : ¬ len.val < rl.length := fun e => h ((UScalar.lt_equiv _ _).2 (by rw [hcast]; exact e))
      exact ⟨_, if_neg h, by rw [hslen]; omega⟩
  obtain ⟨nn, hnn1, hnn2⟩ := hnn
  rw [hnn1, bind_ok]
  have hmV : ∀ i, i < m → i < 4 → i < V.length := fun i h1 h4 => by
    rw [hVlen]; cases ipcBufOfA false xs <;> simp only <;> omega
  have L0 : faults.copy_mrs_fault_reply_loop0 st s snd rcv sl nn 0#usize ⦃ r =>
      r.2.val = min m 4 ∧ FrInvA (L := L) T E R Bf SR s σ rcv xr rl ps r.2.val r.1 ⦄ := by
    unfold faults.copy_mrs_fault_reply_loop0
    apply loop.spec_decr_nat (measure := fun x => 4 - x.2.val)
      (inv := fun x => x.2.val ≤ min m 4 ∧ FrInvA (L := L) T E R Bf SR s σ rcv xr rl ps x.2.val x.1)
    · rintro ⟨s', i⟩ ⟨hi4, hI⟩
      unfold faults.copy_mrs_fault_reply_loop0.body
      simp only at hi4 hI ⊢
      by_cases h1 : i < nn
      · have him : i.val < m := by have := us_lt_iffA.1 h1; omega
        have hil : i.val < rl.length := by omega
        have h1' : i < Slice.len sl := us_lt_iffA.2 (by omega)
        simp only [h1, h1', ↓reduceIte, lift, bind_ok]
        have hi2v : (UScalar.cast .U64 i).val = i.val := cast_usA i (by omega)
        by_cases h2 : UScalar.cast .U64 i < msg.N_MSG_REGISTERS
        · have h4 : i.val < 4 := by have := (gt_iff_val).1 h2; omega
          simp only [h2, ↓reduceIte]
          step as ⟨r, hr'⟩
          have hr2 : r = regIdxA (rl[i.val]'hil) := by rw [hr']; simp [hsl]
          rw [msg_register_regIdxA (show (UScalar.cast .U64 i).val < 4 by omega), bind_ok, tcb_reg_eqA, bind_ok]
          have hiV := hmV i.val him h4
          have hvb : (L.mem s' (regWA snd (regIdxA (Fl4SpecA64.msgRegisters.getD (UScalar.cast .U64 i).val .x5)))).bv =
              V[i.val] := by
            rw [← regA_eq_regWA, (hsndx _ _ hI).regs, hi2v]
            have := (specMrsA_lo xs.tcbArch.tcbContext.userRegs (ipcBufOfA false xs)
              σ.machineState.underlyingMemory len.val i.val h4 (by omega)).2
            rw [← hV, getElem!_pos V _ hiV] at this
            exact this.symm
          obtain ⟨w, hw, hI1⟩ := FrInvA.write hO hP hr hI hil hiV hv0 hvb
          rw [hr2, hw, bind_ok, set_reg_eqA, bind_ok]
          step as ⟨i6, hi6⟩
          have hi6v : i6.val = i.val + 1 := by simpa using hi6
          refine ⟨by omega, ?_, by omega⟩
          rw [hi6v]; exact hI1
        · simp only [h2, ↓reduceIte, WP.spec_ok]
          have : ¬ i.val < 4 := fun h => h2 ((gt_iff_val).2 (by rw [hN]; omega))
          exact ⟨by omega, hI⟩
      · simp only [h1, ↓reduceIte, WP.spec_ok]
        have : ¬ i.val < m := fun h => h1 (us_lt_iffA.2 (by omega))
        exact ⟨by omega, hI⟩
    · exact ⟨by simp, FrInvA.init hR hSR hkr rl ps⟩
  refine WP.spec_bind L0 ?_
  rintro ⟨s1, i2⟩ ⟨hi2, hI⟩
  have hi2 : i2.val = min m 4 := hi2
  have hI : FrInvA (L := L) T E R Bf SR s σ rcv xr rl ps i2.val s1 := hI
  show (if i2 < nn then (do
      let buf ← msg.lookup_ipc_buffer st s1 false snd
      if (buf != 0#u64) = true then faults.copy_mrs_fault_reply_loop1 st s1 rcv sl nn i2 buf else ok s1 : Result S)
    else ok s1) ⦃ _ ⦄
  by_cases h2 : i2 < nn
  · have h2' : i2.val < m := by have := us_lt_iffA.1 h2; omega
    have hi24 : i2.val = 4 := by omega
    rw [if_pos h2]
    rw [lookup_ipc_buffer_sameA (ibSame_ewA hP hI.2.2.2 hs)]
    refine WP.spec_bind (lookup_buf_full s σ hSt hts hs hks hC hNative false) ?_
    rintro buf ⟨hz, hmem⟩
    rcases buf_caseA hz hmem with ⟨hnone, rfl⟩ | ⟨bp, hbp, hsb, rfl, hb0⟩
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine fin i2.val s1 hI ?_
      rw [hps, hVlen, hnone]; simp only; omega
    · have hb' : (bp.1 != 0#u64) = true := by simpa using hb0
      simp only [hb', ↓reduceIte]
      have hVl : V.length = min len.val 120 := by rw [hVlen, hsb]
      unfold faults.copy_mrs_fault_reply_loop1
      apply loop.spec_decr_nat (measure := fun x => m - x.2.val)
        (inv := fun x => 4 ≤ x.2.val ∧ x.2.val ≤ m ∧ FrInvA (L := L) T E R Bf SR s σ rcv xr rl ps x.2.val x.1)
      · rintro ⟨s', i⟩ ⟨h4, hle, hI'⟩
        unfold faults.copy_mrs_fault_reply_loop1.body
        simp only at h4 hle hI' ⊢
        by_cases h1 : i < nn
        · have him : i.val < m := by have := us_lt_iffA.1 h1; omega
          have hil : i.val < rl.length := by omega
          have h1' : i < Slice.len sl := us_lt_iffA.2 (by omega)
          simp only [h1, h1', ↓reduceIte]
          step as ⟨r, hr'⟩
          have hr2 : r = regIdxA (rl[i.val]'hil) := by rw [hr']; simp [hsl]
          simp only [lift, bind_ok]
          have hi2v : (UScalar.cast .U64 i).val = i.val := cast_usA i (by omega)
          have h3v : (core.num.U64.wrapping_add (UScalar.cast .U64 i) 1#u64).val = i.val + 1 := by
            rw [wadd_valA _ 1 (by omega) _ rfl, hi2v]
          rw [buf_get_eqA, bind_ok]
          have hiV : i.val < V.length := by omega
          have hvb : (L.mem s' (bufWA bp.1 (core.num.U64.wrapping_add (UScalar.cast .U64 i) 1#u64))).bv =
              V[i.val] := by
            rw [← bufW_eq_bufWA, (hI'.1.buf bp hbp _ (by omega)).1, h3v]
            show loadWordAt σ.machineState.underlyingMemory (bufAddr bp.2 (i.val + 1)) = _
            have := (specMrsA_hi xs.tcbArch.tcbContext.userRegs bp.2 σ.machineState.underlyingMemory len.val i.val h4
              (by omega) (by omega)).2
            rw [← hsb, ← hV, getElem!_pos V _ hiV] at this
            exact this.symm
          obtain ⟨w, hw, hI1⟩ := FrInvA.write hO hP hr hI' hil hiV hv0 hvb
          rw [hr2, hw, bind_ok, set_reg_eqA, bind_ok]
          step as ⟨i5, hi5⟩
          have hi5v : i5.val = i.val + 1 := by simpa using hi5
          refine ⟨by omega, by omega, ?_, by omega⟩
          rw [hi5v]; exact hI1
        · simp only [h1, ↓reduceIte, WP.spec_ok]
          have : ¬ i.val < m := fun h => h1 (us_lt_iffA.2 (by omega))
          refine fin i.val s' hI' ?_
          rw [hps]; omega
      · exact ⟨by omega, by omega, hI⟩
  · rw [if_neg h2, WP.spec_ok]
    have : ¬ i2.val < m := fun h => h2 (us_lt_iffA.2 (by omega))
    refine fin i2.val s1 hI ?_
    rw [hps]; omega

theorem trap_full_lengthA : faults.TRAP_FULL_LENGTH = ok 37#u64 := by
  unfold faults.TRAP_FULL_LENGTH faults.TRAP_EXTRA_FIRST
  simp only [lift, bind_ok]
  have h : (UScalar.cast .U64 (Slice.len (Array.to_slice faults.TRAP_EXTRA_MESSAGE))).val = 24 := by
    rw [cast_usA _ (by simp [faults.TRAP_EXTRA_MESSAGE])]
    simp [faults.TRAP_EXTRA_MESSAGE]
  obtain ⟨z, hz, hzv⟩ := spec_existsA (U64.add_spec (x := 13#u64)
    (y := UScalar.cast .U64 (Slice.len (Array.to_slice faults.TRAP_EXTRA_MESSAGE))) (by
      rw [h]; simp [U64.max_def, U64.numBits]))
  rw [hz]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hzv, h]; rfl

/-- The selectors of a fault reply (module docstring): the receiver's VCPU, FL4's long-form unknown syscall, and the
timeout reply's register order. `len` is the reply's message length. -/
structure FaultReplyOKA (s : S) (rcv : U64) (len : Nat) (x : Fl4SpecA64.Tcb) (f : Fl4SpecA64.Fault) : Prop where
  vcpu : x.tcbArch.tcbVcpu = none ∧ L.mem s (tVcpuA rcv) = 0#u64
  trap : (∃ n, f = .unknownSyscallException n) → len < 37 ∨ L.mem s (tFw1A rcv) = 0#u64
  tmo : (∃ b, f = .timeout b) → len ≤ 12

/-- l4v's payload of a fault reply: the replier's message, then `handle_fault_reply`. -/
def faultPayloadA (sender receiver : Fl4SpecA64.ObjRef) (fault : Fl4SpecA64.Fault) :
    Fl4SpecA64.SMonad Unit Bool := do
  let mi ← Fl4SpecA64.getMessageInfo sender
  let buf ← Fl4SpecA64.lookupIpcBuffer false sender
  let mrs ← Fl4SpecA64.getMrs sender buf mi
  Fl4SpecA64.handleFaultReply fault receiver mi.miLabel mrs

/-- **`handle_fault_reply` refines l4v's payload**: same restart flag; the spec changes the receiver's `tcbArch`
only; FL4 writes only registers of the receiver, and `a` is unchanged. -/
theorem handle_fault_reply_regsA {A : Type} {ar : machine.Arch A} (hO : SchedOpsEA st T E R Bf SR)
    (hP : EPlaced T E R Bf) {th : TypedHeapA} (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) (hSt : StateRelA th (L.mem s) σ)
    (hC : BufCover st T Bf s σ) (hNative : BufNativeA T (L.mem s))
    {rcv snd : U64} (hr : rcv ∈ T) (hs : snd ∈ T) (hne : snd ≠ rcv) (hts : th snd = some .tcb)
    {xs xr : Fl4SpecA64.Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr)) {f : Fl4SpecA64.Fault} (hf : xr.tcbFault = some f)
    (hok : FaultReplyOKA (L := L) s rcv
      (Fl4SpecA64.unat (Fl4SpecA64.dataToMessageInfo
        (xs.tcbArch.tcbContext.userRegs Fl4SpecA64.msg_info_register)).miLength) xr f) :
    faults.handle_fault_reply st ar s a rcv snd ⦃ res => res.2.2 = a ∧ ∃ x',
      (∃ uc, x' = { xr with tcbArch := Fl4SpecA64.archTcbContextSet uc xr.tcbArch }) ∧
      faultPayloadA (specPtr snd) (specPtr rcv) f σ = ({(res.1, updK σ (specPtr rcv) (.tcb x'))}, False) ∧
      EpStateRel T E R Bf (L.mem res.2.1) (updK σ (specPtr rcv) (.tcb x')) ∧
      SR res.2.1 (updK σ (specPtr rcv) (.tcb x')) ∧
      WritesIn st s res.2.1 (fun b => ∃ r : Fl4SpecA64.Register, b = regA rcv (regIdxA r)) ∧
      WritesIn st s res.2.1 (EWrite T E R Bf) ⦄ := by
  have hxs := hR.at_tcb hs hks
  have hxr := hR.at_tcb hr hkr
  set w := xs.tcbArch.tcbContext.userRegs Fl4SpecA64.msg_info_register with hwdef
  set V := specMrsA xs.tcbArch.tcbContext.userRegs (ipcBufOfA false xs) σ.machineState.underlyingMemory
    (Fl4SpecA64.unat (Fl4SpecA64.dataToMessageInfo w).miLength) with hVdef
  have hwmi : (L.mem s (regWA snd layout.reg.MSG_INFO)).bv = w := by
    have h : layout.reg.MSG_INFO = regIdxA Fl4SpecA64.msg_info_register := by
      unfold layout.reg.MSG_INFO layout.reg.X1; rfl
    rw [← regA_eq_regWA, h]; exact hxs.regs _
  have hpay : ∀ (res : Bool) (σ' : Fl4SpecA64.State Unit),
      Fl4SpecA64.handleFaultReply f (specPtr rcv) (Fl4SpecA64.dataToMessageInfo w).miLabel V σ =
        ({(res, σ')}, False) →
      faultPayloadA (specPtr snd) (specPtr rcv) f σ = ({(res, σ')}, False) := by
    intro res σ' h
    have h1 : Fl4SpecA64.getMessageInfo (Z := Unit) (specPtr snd) σ =
        ({(Fl4SpecA64.dataToMessageInfo w, σ)}, False) := by
      unfold Fl4SpecA64.getMessageInfo
      rw [nd_bind_singleA (asUser_getRegister_eqA hks _)]
      rfl
    unfold faultPayloadA
    rw [nd_bind_singleA h1, nd_bind_singleA (show Fl4SpecA64.lookupIpcBuffer (Z := Unit) false (specPtr snd) σ =
        ({(ipcBufOfA false xs, σ)}, False) from lookupIpcBuffer_eqA hks false),
      nd_bind_singleA (getMrs_eqA hks (ipcBufOfA false xs) (fun sb hsb k hk => by
        obtain ⟨w', hz, hmem⟩ := spec_existsA (lookup_buf_full s σ hSt hts hs hks hC hNative false)
        obtain ⟨-, hmem⟩ := hmem
        have hbp := hmem sb hsb
        exact bufAddr_align (hR.buf (w', sb) hbp 0#u64 (by decide)).2 k hk) _)]
    exact h
  have idle : (res : Bool) → Fl4SpecA64.handleFaultReply f (specPtr rcv)
        (Fl4SpecA64.dataToMessageInfo w).miLabel V σ = ({(res, σ)}, False) →
      ∃ x', (∃ uc, x' = { xr with tcbArch := Fl4SpecA64.archTcbContextSet uc xr.tcbArch }) ∧
        faultPayloadA (specPtr snd) (specPtr rcv) f σ = ({(res, updK σ (specPtr rcv) (.tcb x'))}, False) ∧
        EpStateRel T E R Bf (L.mem s) (updK σ (specPtr rcv) (.tcb x')) ∧
        SR s (updK σ (specPtr rcv) (.tcb x')) ∧
        WritesIn st s s (fun b => ∃ r : Fl4SpecA64.Register, b = regA rcv (regIdxA r)) ∧
        WritesIn st s s (EWrite T E R Bf) := fun res h => by
    refine ⟨xr, ⟨xr.tcbArch.tcbContext, rfl⟩, ?_⟩
    rw [updK_selfA hkr]
    exact ⟨hpay res σ h, hR, hSR, WritesIn.refl _ _, WritesIn.refl _ _⟩
  have hfr := hxr.faultR
  unfold FaultRel at hfr
  rw [hf] at hfr
  unfold faults.handle_fault_reply
  refine WP.spec_bind (msg_info_specA (L := L) s snd) ?_
  rintro tag ⟨hlab, hlen, -, hle⟩
  rw [hwmi] at hlab hlen
  have hlab0 : decide (tag.label = 0#u64) = decide ((Fl4SpecA64.dataToMessageInfo w).miLabel = 0) := by
    have hml : (Fl4SpecA64.dataToMessageInfo w).miLabel = tag.label.bv := by
      show (w >>> 12) &&& Fl4SpecA64.mask Fl4SpecA64.msgLabelBits = _
      rw [label_maskA, ← hlab]
    refine decide_eq_decide.2 ⟨fun h => ?_, fun h => ?_⟩
    · rw [hml, h]; rfl
    · apply UScalar.eq_of_val_eq
      show tag.label.bv.toNat = 0
      rw [← hml, h]; rfl
  have hlv : tag.length.val = Fl4SpecA64.unat (Fl4SpecA64.dataToMessageInfo w).miLength := by
    show tag.length.bv.toNat = _; rw [hlen]
  step with obj.Tcb.fault_type.spec as ⟨ty, hty⟩
  -- the register arms: `rl'` is FL4's list, `rl` l4v's
  have copy : ∀ (sl : Slice U64) (rl rl' : List Fl4SpecA64.Register), sl.val = rl'.map regIdxA → rl'.length < 64 →
      faultPairsA rl V = faultPairsA rl' V →
      (Fl4SpecA64.handleFaultReply f (specPtr rcv) (Fl4SpecA64.dataToMessageInfo w).miLabel V σ =
        ({(decide ((Fl4SpecA64.dataToMessageInfo w).miLabel = 0),
          updK σ (specPtr rcv) (.tcb (faultRegsA xr (faultPairsA rl V))))}, False)) →
      faults.copy_mrs_fault_reply st s snd rcv sl tag.length ⦃ s2 =>
        ∃ x', (∃ uc, x' = { xr with tcbArch := Fl4SpecA64.archTcbContextSet uc xr.tcbArch }) ∧
          faultPayloadA (specPtr snd) (specPtr rcv) f σ =
            ({(decide (tag.label = 0#u64), updK σ (specPtr rcv) (.tcb x'))}, False) ∧
          EpStateRel T E R Bf (L.mem s2) (updK σ (specPtr rcv) (.tcb x')) ∧
          SR s2 (updK σ (specPtr rcv) (.tcb x')) ∧
          WritesIn st s s2 (fun b => ∃ r : Fl4SpecA64.Register, b = regA rcv (regIdxA r)) ∧
          WritesIn st s s2 (EWrite T E R Bf) ⦄ := by
    intro sl rl rl' hsl hl heq hspec
    refine WP.spec_mono (copy_mrs_fault_reply_relA (L := L) hO hP s σ hR hSR hSt hC hNative hr hs hne hts hks hkr
      hok.vcpu.2 hsl hl tag.length hle) ?_
    intro s2 h
    rw [hlv, ← hVdef, ← heq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨_, ⟨_, faultRegsA_eq _ _⟩, by rw [hlab0]; exact hpay _ _ hspec, h1, h2,
      h3.mono fun b hb => ?_, h4⟩
    obtain ⟨r, -, e⟩ := hb
    exact ⟨r, e⟩
  have hspecR : ∀ rl : List Fl4SpecA64.Register,
      (do
        let g ← Fl4SpecA64.archGetSanitiseRegisterInfo (specPtr rcv)
        Fl4SpecA64.asUser (Z := Unit) (specPtr rcv) <| Fl4Spec.NonDet.zipWithMx
          (fun r v => Fl4SpecA64.setRegister r <| Fl4SpecA64.sanitiseRegister g r v) rl V
        return decide ((Fl4SpecA64.dataToMessageInfo w).miLabel = 0) : Fl4SpecA64.SMonad Unit Bool) σ =
      ({(decide ((Fl4SpecA64.dataToMessageInfo w).miLabel = 0),
        updK σ (specPtr rcv) (.tcb (faultRegsA xr (faultPairsA rl V))))}, False) :=
    fun rl => hfr_zipA hkr hok.vcpu.1 rl V _
  cases f with
  | capFault c rp lf =>
    obtain ⟨h1, -⟩ := hfr
    rw [hty, h1, if_pos (by unfold fl4_abi.consts.fault.CapFault; rfl), WP.spec_ok]
    exact ⟨rfl, idle true rfl⟩
  | unknownSyscallException n =>
    obtain ⟨h1, -⟩ := hfr
    rw [hty, h1, if_neg (by unfold fl4_abi.consts.fault.CapFault; decide),
      if_pos (by unfold fl4_abi.consts.fault.UnknownSyscall; rfl)]
    simp only [lift, bind_ok]
    refine WP.spec_bind (copy _ _ _ syscall_slice_valA (by decide) rfl (hspecR _)) ?_
    rintro s2 ⟨x', hx', hp, h1', h2', h3', h4'⟩
    have htrap : faults.trap_extra_reply st s2 snd rcv tag.length = ok s2 := by
      unfold faults.trap_extra_reply
      rw [trap_full_lengthA, bind_ok]
      by_cases hl : tag.length < 37#u64
      · rw [if_pos hl]
      · rw [if_neg hl]
        have h0 : L.mem s (tFw1A rcv) = 0#u64 := by
          rcases hok.trap ⟨n, rfl⟩ with h | h
          · exact absurd ((UScalar.lt_equiv _ _).2 (by rw [hlv]; exact h)) hl
          · exact h
        have h0' : L.mem s2 (tFw1A rcv) = 0#u64 := by
          have hta := hP.tcb rcv hr
          rw [← h0]
          refine h3'.2.2 _ (a_fw1 hta).1 ?_
          rintro ⟨r, e⟩
          have h5 := congrArg UScalar.val e
          rw [val_fw1 hta, regA_val hta (regIdxA_lt r)] at h5
          have := regIdxA_lt r
          omega
        rw [eq_of_spec_fd (obj.Tcb.fault_w1.spec (st := st) s2 rcv), bind_ok, if_pos (show _ = 0#u64 from h0')]
    rw [htrap, bind_ok, WP.spec_ok]
    exact ⟨rfl, x', hx', hp, h1', h2', h3', h4'⟩
  | userException e c =>
    obtain ⟨h1, -⟩ := hfr
    rw [hty, h1, if_neg (by unfold fl4_abi.consts.fault.CapFault; decide),
      if_neg (by unfold fl4_abi.consts.fault.UnknownSyscall; decide),
      if_pos (by unfold fl4_abi.consts.fault.UserException; rfl)]
    simp only [lift, bind_ok]
    refine WP.spec_bind (copy _ _ _ exc_slice_valA (by decide) rfl (hspecR _)) ?_
    intro s2 h
    rw [WP.spec_ok]
    exact ⟨rfl, h⟩
  | timeout b =>
    obtain ⟨h1, -⟩ := hfr
    rw [hty, h1, if_neg (by unfold fl4_abi.consts.fault.CapFault; decide),
      if_neg (by unfold fl4_abi.consts.fault.UnknownSyscall; decide),
      if_neg (by unfold fl4_abi.consts.fault.UserException; decide),
      if_pos (by unfold fl4_abi.consts.fault.Timeout; rfl)]
    simp only [lift, bind_ok]
    have h12 : V.length ≤ 12 :=
      le_trans (hVdef ▸ specMrsA_len_le _ _ _ _) (hok.tmo ⟨b, rfl⟩)
    have heq : faultPairsA Fl4SpecA64.timeoutMessage V = faultPairsA fl4TimeoutMessage V := by
      unfold faultPairsA
      rw [zip_takeA 12 Fl4SpecA64.timeoutMessage V h12, zip_takeA 12 fl4TimeoutMessage V h12, timeout_take12A]
    refine WP.spec_bind (copy _ _ _ timeout_slice_valA (by decide) heq (hspecR _)) ?_
    intro s2 h
    rw [WP.spec_ok]
    exact ⟨rfl, h⟩
  | archFault af =>
    have hdo : ∀ k : U64, ty = k → k ≠ fl4_abi.consts.fault.CapFault → k ≠ fl4_abi.consts.fault.UnknownSyscall →
        k ≠ fl4_abi.consts.fault.UserException → k ≠ fl4_abi.consts.fault.Timeout →
        k ≠ fl4_abi.consts.fault.DebugException →
        (if ty = fl4_abi.consts.fault.CapFault then ok (true, s, a)
          else if ty = fl4_abi.consts.fault.UnknownSyscall then
            (do
              let s1 ← lift (Array.to_slice faults.SYSCALL_MESSAGE)
              let s2 ← faults.copy_mrs_fault_reply st s snd rcv s1 tag.length
              let s3 ← faults.trap_extra_reply st s2 snd rcv tag.length
              ok (decide (tag.label = 0#u64), s3, a))
          else if ty = fl4_abi.consts.fault.UserException then
            (do
              let s1 ← lift (Array.to_slice faults.EXCEPTION_MESSAGE)
              let s2 ← faults.copy_mrs_fault_reply st s snd rcv s1 tag.length
              ok (decide (tag.label = 0#u64), s2, a))
          else if ty = fl4_abi.consts.fault.Timeout then
            (do
              let s1 ← lift (Array.to_slice faults.TIMEOUT_REPLY_MESSAGE)
              let s2 ← faults.copy_mrs_fault_reply st s snd rcv s1 tag.length
              ok (decide (tag.label = 0#u64), s2, a))
          else if ty = fl4_abi.consts.fault.DebugException then
            (do
              let i ← obj.Tcb.fault_w0 st rcv s
              if i != debug.SINGLE_STEP
              then ok (decide (tag.label = 0#u64), s, a)
              else
                let n_instrs ←
                  if tag.length < 1#u64
                  then ok 1#u64
                  else
                    do
                    let i1 ← msg.msg_register 0#u64
                    obj.Tcb.reg st snd s i1
                let (_, s1, a1) ← debug.configure_single_stepping st ar s a rcv 0#u64 n_instrs true
                ok (decide (tag.label = 0#u64), s1, a1))
          else ok (true, s, a)) = ok (true, s, a) := by
      intro k hk h1 h2 h3 h4 h5
      subst hk
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
    have hk : ty = L.mem s (tFaultA rcv) := hty
    have h6 : L.mem s (tFaultA rcv) = 6#u64 ∨ L.mem s (tFaultA rcv) = 7#u64 ∨ L.mem s (tFaultA rcv) = 8#u64 ∨
        L.mem s (tFaultA rcv) = 9#u64 := by
      cases af with
      | vmFault va d => exact Or.inl hfr.1
      | vgicMaintenance o => exact Or.inr (Or.inl hfr.1)
      | vcpuFault h => exact Or.inr (Or.inr (Or.inl hfr.1))
      | vppiEvent irq => exact Or.inr (Or.inr (Or.inr hfr.1))
    have hgo : ∀ k : U64, ty = k → (k = 6#u64 ∨ k = 7#u64 ∨ k = 8#u64 ∨ k = 9#u64) →
        k ≠ fl4_abi.consts.fault.CapFault ∧ k ≠ fl4_abi.consts.fault.UnknownSyscall ∧
        k ≠ fl4_abi.consts.fault.UserException ∧ k ≠ fl4_abi.consts.fault.Timeout ∧
        k ≠ fl4_abi.consts.fault.DebugException := by
      intro k _ h
      unfold fl4_abi.consts.fault.CapFault fl4_abi.consts.fault.UnknownSyscall fl4_abi.consts.fault.UserException
        fl4_abi.consts.fault.Timeout fl4_abi.consts.fault.DebugException
      rcases h with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨n1, n2, n3, n4, n5⟩ := hgo ty rfl (by rw [hk]; exact h6)
    rw [hdo ty rfl n1 n2 n3 n4 n5, WP.spec_ok]
    exact ⟨rfl, idle true rfl⟩

end

end

end Fl4ProofsA64.P3.Endp
