/-
P3 (aarch64, A64-P3 S3 gen 16, ruling 17:32Z item 1): **the invocation's extra caps, label and argument words** —
the A64 port of x86's `P3/FrontEndExtra` (with the pieces of x86's `IpcGrant` / `Lookup` / `EpXferSpec` /
`IpcFaultReply` it stands on, which the A64 line did not have yet).

`handle_invocation` reads the message info (`msg_info`), the IPC buffer and the extra caps (`lookup_extra_caps`); the
spec's `handle_invocation` reads `getMessageInfo`, `lookupIpcBuffer`, `lookupExtraCaps` and `getMrs`.

* Spec side: `loadWordOffs_eqA`, `mapM_loadA`, `getExtraCptrs_someA` (the buffer words, aligned), `getMessageInfo_eqA`
  (`asUser getRegister` keeps the state), `getMrs_eqA` / `specMrsA` (x86 `getMrs_eq` / `specMrs`), `fl4GetMr_eqA`,
  the `handleE` / `mapME` one-outcome lemmas.
* **`lookup_slot_refinesA`** (x86 `lookup_slot_refines`): FL4's `lookup_slot` of a TCB of `th` against l4v
  `lookup_slot_for_thread` at `to_bl cptr` (`resolve_address_bits_refinesA` from the TCB's CTable slot).
* **`ExtraOKA`** (x86 `ExtraOK`): FL4's extra-slot array against the spec's extra caps, slot by slot (`SrcOKA`: a CNode
  slot of `th` whose cap is `CapRelA`-related to the spec's), zero past the end. **Parametric in `CapRelA`**: nothing
  here matches on a cap constructor (in particular not on `ExtArchCap`), so the Stage-2 frame caps of ExtVsA do not
  interact.
* **`lookup_extra_relA`** (x86 `lookup_extra_rel`): `lookup_extra_caps` against `lookupExtraCaps`: both succeed with
  `ExtraOKA`, or both fault with the same cap fault (`CapFaultCorrA`).
* **`ExtraOKA.rel1` → `ExtraRelA`, `.rel2` → `ExtraRel2A`, `.relS` → `ExtraSRelA`, `.xc` → `XcRelA`** (x86 `ExtraOK.rel1`
  …; `ExtraSRelA` / `XcRelA` are the A64 forms of x86's `ExtraSRel` / `XcRel`), so the decode tops' extra-cap case
  hypotheses (`cnode_decode_refinesA`'s `ExtraRel2A`) follow from the lookups.
* **`JAtZA.frontJ`** (label words agree; both lookups succeeding give `ExtraOKA`), **`JAtZA.extraJ`** (both succeed or
  both fault, `CapFaultCorrA`), **`JAtZA.argsJ`** (the spec's `getMrs` words are FL4's `syscall_arg`s, `msgLenA` of
  them, and the first five are `fl4GetMr`'s: `ArgRelA`), so `cnode_decode_refinesA`'s `hargs` follows.

Case hypotheses (not named premises): x86 reads the current thread's registers and IPC buffer through its IPC relation
(`XTopAt.irelK`, `lookup_buf_full`, `BufCover`); A64's `JAtZA` has no IPC relation yet (S4), so the `J` theorems take
the two views explicitly: **`RegViewA`** (the current TCB's message-info and message registers are the spec TCB's) and
**`BufViewA`** (FL4's buffer word `buf` is 0 exactly when the spec has no buffer, else its 128 words are the spec's
aligned buffer words). When the IPC relation enters `JAtZA` both become projections of it. The conversions take
`PlaceA` (for `IsSlotA`) and **`hnz`** (no slot of `th` is at address 0: x86 has it from `Placed`, A64's `PlaceA` does
not carry it). No named premise; no existing statement changed. New module.

**Decode-site hypotheses, for the premise accounting** (gen 17, ruling 17:58Z; AGENTS.md "named premises"): these are
not named premises of the refinement but case hypotheses of the decode-site theorems, listed here so the accounting is
transparent.
* **`RegViewA`** [J-side, decode-site] (`JAtZA.curViewA`, `frontJ`, `extraJ`, `argsJ`, and P3/CnodeFrontA's
  `cnode_decode_frontA`): x86's `XTopAt.irelK` register half. Discharged when S4's unified IPC relation enters
  `JAtZA` (a TCB's message-info / message registers are the spec TCB's `userRegs`).
* **`BufViewA`** [J-side, decode-site] (`lookup_extra_relA`, `frontJ`, `extraJ`, `argsJ`, `syscall_arg_relA`,
  `cnode_decode_frontA`): x86's `lookup_buf_full` / `BufCover`. Discharged when S4's IPC relation enters `JAtZA` (the
  IPC-buffer words of every TCB).
* **`hnz`** (`ExtraOKA.rel1` / `rel2` / `relS` / `xc`, `cnode_decode_frontA`): stays on the four conversions for now;
  folded into `PlaceA` at the `par/a64-p3del` merge.
-/
import Fl4ProofsA64.P3.CnodeRotA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec's monad -/

section nd
variable {σ α β ε : Type}

theorem nd_gets_bindA (g : σ → α) (f : α → Fl4Spec.NonDet σ β) (s : σ) :
    (Fl4Spec.NonDet.gets g >>= f) s = f (g s) s :=
  nd_bind_singleA (m := Fl4Spec.NonDet.gets g) (s := s) (a := g s) rfl f

theorem nd_modify_bindA (g : σ → σ) (f : Unit → Fl4Spec.NonDet σ β) (s : σ) :
    (Fl4Spec.NonDet.modify g >>= f) s = f () (g s) :=
  nd_bind_oneA (m := Fl4Spec.NonDet.modify g) (s := s) (s' := g s) (a := ()) rfl f

theorem assert_trueA {P : Prop} (h : P) (s : σ) : Fl4Spec.NonDet.assert P s = ({((), s)}, False) := by
  simp [Fl4Spec.NonDet.assert, h]

theorem selectF_oneA (a : α) (s : σ) :
    Fl4Spec.NonDet.selectF (σ := σ) (({a} : Set α), False) s = ({(a, s)}, False) := by
  unfold Fl4Spec.NonDet.selectF
  ext ⟨x, y⟩ <;> simp [and_comm]

theorem run_handleE_okA {ε' : Type} {m : Fl4Spec.NonDetE σ ε α} {h : ε → Fl4Spec.NonDetE σ ε' α} {s : σ} {a : α}
    (hm : m.run s = ({(.ok a, s)}, False)) : (Fl4Spec.NonDetE.handleE m h).run s = ({(.ok a, s)}, False) := by
  unfold Fl4Spec.NonDetE.handleE
  rw [ExceptT.run_mk]
  show (ExceptT.run m >>= _) s = _
  rw [nd_bind_singleA hm]; rfl

theorem run_handleE_errA {ε' : Type} {m : Fl4Spec.NonDetE σ ε α} {h : ε → Fl4Spec.NonDetE σ ε' α} {s : σ} {e : ε}
    (hm : m.run s = ({(.error e, s)}, False)) : (Fl4Spec.NonDetE.handleE m h).run s = (h e).run s := by
  unfold Fl4Spec.NonDetE.handleE
  rw [ExceptT.run_mk]
  show (ExceptT.run m >>= _) s = _
  rw [nd_bind_singleA hm]

variable {f : α → Fl4Spec.NonDetE σ ε β} {s : σ}

theorem mapME_cons_okA {a : α} {xs : List α} {b : β} {bs : List β}
    (hf : (f a).run s = ({(.ok b, s)}, False)) (hr : (Fl4Spec.NonDetE.mapME f xs).run s = ({(.ok bs, s)}, False)) :
    (Fl4Spec.NonDetE.mapME f (a :: xs)).run s = ({(.ok (b :: bs), s)}, False) := by
  unfold Fl4Spec.NonDetE.mapME
  rw [run_bind_okA hf, run_bind_okA hr]; rfl

theorem mapME_cons_tail_errA {a : α} {xs : List α} {b : β} {e : ε}
    (hf : (f a).run s = ({(.ok b, s)}, False)) (hr : (Fl4Spec.NonDetE.mapME f xs).run s = ({(.error e, s)}, False)) :
    (Fl4Spec.NonDetE.mapME f (a :: xs)).run s = ({(.error e, s)}, False) := by
  unfold Fl4Spec.NonDetE.mapME
  rw [run_bind_okA hf, run_bind_errorA hr]

theorem mapME_cons_errA {a : α} {xs : List α} {e : ε} (hf : (f a).run s = ({(.error e, s)}, False)) :
    (Fl4Spec.NonDetE.mapME f (a :: xs)).run s = ({(.error e, s)}, False) := by
  unfold Fl4Spec.NonDetE.mapME
  rw [run_bind_errorA hf]

end nd

/-! ## The spec's reads -/

section spec
open Fl4SpecA64

/-- The word l4v's `loadWord` reads at `p` (x86 `loadWordAt`). -/
def loadWordAtA (um : Word → Word8) (p : Word) : Word :=
  wordRcat ((intUpto 0 7).map fun i => um (p + (7 - BitVec.ofInt 64 i)))

/-- Word `x` of the buffer at `p` (x86 `bufAddr`). -/
def bufAddrA (p : Word) (x : Nat) : Word := p + BitVec.ofNat 64 (x * wordSize)

theorem aligned_maskA {a : Word} (h : a.toNat % 8 = 0) : a &&& mask 3 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (mask 3 : Word).toNat = 2 ^ 3 - 1 from by decide, Nat.and_two_pow_sub_one_eq_mod]
  simpa using h

theorem loadWord_eqA (ms : MachineState) (a : Word) (h : a.toNat % 8 = 0) :
    loadWord a ms = ({(loadWordAtA ms.underlyingMemory a, ms)}, False) := by
  unfold loadWord
  rw [nd_gets_bindA, nd_bind_singleA (assert_trueA (aligned_maskA h) ms)]
  rfl

theorem loadWordOffs_eqA (σ : State Unit) (p : ObjRef) (x : Nat) (h : (bufAddrA p x).toNat % 8 = 0) :
    loadWordOffs (Z := Unit) p x σ = ({(loadWordAtA σ.machineState.underlyingMemory (bufAddrA p x), σ)}, False) := by
  unfold loadWordOffs doMachineOp
  unfold bufAddrA at h ⊢
  rw [nd_gets_bindA, loadWord_eqA _ _ h, nd_bind_singleA (selectF_oneA _ σ)]
  dsimp only
  rw [nd_modify_bindA]
  rfl

theorem mapM_loadA (sb : Word) : ∀ (xs : List Nat) (σ : State Unit), (∀ x ∈ xs, (bufAddrA sb x).toNat % 8 = 0) →
    Fl4Spec.NonDet.mapM (loadWordOffs (Z := Unit) sb) xs σ =
      ({(xs.map fun k => loadWordAtA σ.machineState.underlyingMemory (bufAddrA sb k), σ)}, False)
  | [], σ, _ => rfl
  | x :: xs, σ, h => by
    unfold Fl4Spec.NonDet.mapM
    rw [nd_bind_singleA' (loadWordOffs_eqA σ sb x (h x (by simp))),
      nd_bind_singleA' (mapM_loadA sb xs σ fun y hy => h y (by simp [hy]))]
    rfl

/-- The spec's extra cap pointers: words `122 ..` of the sender's buffer (x86 `xCptrs`). -/
def xCptrsA (um : Word → Word8) (sb : Word) (n : Nat) : List CapRef :=
  (List.range' 122 n).map (fun k => dataToCptr (loadWordAtA um (bufAddrA sb k)))

/-- The spec's lookup of one extra cap (x86 `xLook`). -/
abbrev xLookA (t : ObjRef) (cptr : CapRef) : Fl4Spec.NonDetE (State Unit) Fault (Cap × CslotPtr) :=
  capFaultOnFailure (Z := Unit) (ofBl cptr) false (lookupCapAndSlot t cptr)

theorem getExtraCptrs_someA {σ : State Unit} {sb : Word} {mi : MessageInfo} (h3 : unat mi.miExtraCaps ≤ 3)
    (hal : ∀ k, k < 128 → (bufAddrA sb k).toNat % 8 = 0) :
    getExtraCptrs (Z := Unit) (some sb) mi σ =
      ({(xCptrsA σ.machineState.underlyingMemory sb (unat mi.miExtraCaps), σ)}, False) := by
  unfold getExtraCptrs
  dsimp only
  rw [show bufferCptrIndex + unat mi.miExtraCaps - bufferCptrIndex = unat mi.miExtraCaps by omega]
  unfold Fl4Spec.NonDet.liftM
  rw [nd_bind_singleA' (mapM_loadA sb _ σ fun k hk => hal k (by
    simp [List.mem_range'] at hk; unfold bufferCptrIndex msgMaxLength at hk; omega))]
  simp [xCptrsA, bufferCptrIndex, msgMaxLength, Fl4Spec.NonDet.pure]

theorem getTcb_oneA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    Fl4Spec.NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(x, σ)}, False) := by
  simp [Fl4Spec.NonDet.getsThe, getTcb, readObject, hk, Fl4Spec.NonDet.assertOpt]; rfl

theorem threadGet_eqA {γ : Type} {σ : State Unit} {t : ObjRef} {x : Tcb} (f : Tcb → γ)
    (hk : σ.kheap t = some (.tcb x)) : threadGet (Z := Unit) f t σ = ({(f x, σ)}, False) := by
  unfold threadGet
  rw [nd_bind_singleA (getTcb_oneA hk)]; rfl

theorem setObject_selfA {σ : State Unit} {t : ObjRef} {o : KernelObject} (hk : σ.kheap t = some o) :
    setObject (Z := Unit) t o σ = ({((), σ)}, False) := by
  have ho : getObject (Z := Unit) t σ = ({(o, σ)}, False) := by
    show Fl4Spec.NonDet.assertOpt (σ.kheap t) σ = _
    rw [hk]; rfl
  unfold setObject
  rw [nd_bind_singleA ho, nd_bind_singleA (assert_trueA (P := aType o = aType o) rfl σ),
    nd_bind_singleA (show Fl4Spec.NonDet.get σ = ({(σ, σ)}, False) from rfl)]
  show ({((), { σ with kheap := Function.update σ.kheap t (some o) })}, False) = _
  rw [← hk, Function.update_eq_self]

theorem asUser_getRegister_eqA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (r : Register) : asUser (Z := Unit) t (getRegister r) σ = ({(x.tcbArch.tcbContext.userRegs r, σ)}, False) := by
  unfold asUser
  rw [nd_bind_singleA (getTcb_oneA hk), nd_pure_bindA]
  rw [nd_bind_singleA (show Fl4Spec.NonDet.selectF (σ := State Unit) (getRegister r (archTcbContextGet x.tcbArch)) σ =
      ({((x.tcbArch.tcbContext.userRegs r, archTcbContextGet x.tcbArch), σ)}, False) by
    simp only [Fl4Spec.NonDet.selectF, getRegister, Fl4Spec.NonDet.gets]
    ext ⟨a, b⟩ <;> simp [archTcbContextGet])]
  dsimp only
  rw [nd_pure_bindA]
  have hx : ({ x with tcbArch := archTcbContextSet (archTcbContextGet x.tcbArch) x.tcbArch } : Tcb) = x := rfl
  rw [hx, nd_bind_singleA (setObject_selfA hk)]
  rfl

theorem getMessageInfo_eqA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    getMessageInfo (Z := Unit) t σ =
      ({(dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register), σ)}, False) := by
  unfold getMessageInfo
  rw [nd_bind_singleA (asUser_getRegister_eqA hk _)]; rfl

/-- The spec's argument word `i` (`fl4GetMr`, and `getMrs`' entry `i`; x86 `specArg`). -/
def specArgA (regs : Register → Word) (sbo : Option ObjRef) (um : Word → Word8) (i : Nat) : Word :=
  if i < 4 then regs (msgRegisters.getD i .x5) else match sbo with
    | none => 0
    | some sb => loadWordAtA um (bufAddrA sb (i + 1))

theorem fl4GetMr_eqA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (sbo : Option ObjRef) (hal : ∀ sb, sbo = some sb → ∀ k, k < 128 → (bufAddrA sb k).toNat % 8 = 0)
    (i : Nat) (hi : i < 127) :
    fl4GetMr (Z := Unit) t sbo i σ =
      ({(specArgA x.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory i, σ)}, False) := by
  unfold fl4GetMr
  rw [nd_bind_singleA (threadGet_eqA _ hk)]
  try dsimp only
  by_cases h4 : i < msgRegisters.length
  · rw [dif_pos h4]
    have : i < 4 := by simpa [msgRegisters, Register.x2ToX5] using h4
    unfold specArgA; rw [if_pos this, List.getD_eq_getElem _ _ h4]; rfl
  · rw [dif_neg h4]
    have : ¬ i < 4 := by simpa [msgRegisters, Register.x2ToX5] using h4
    unfold specArgA; rw [if_neg this]
    cases sbo with
    | none => rfl
    | some sb => exact loadWordOffs_eqA σ sb (i + 1) (hal sb rfl (i + 1) (by omega))

/-- l4v `get_mrs`' result (x86 `specMrs`): the message registers, then the buffer words 5..120, the first `len`. -/
def specMrsA (regs : Register → Word) (sbo : Option ObjRef) (um : Word → Word8) (len : Nat) : List Word :=
  ((msg_registers.map regs) ++ (match sbo with
    | none => []
    | some sb => (List.range' 5 116).map fun k => loadWordAtA um (bufAddrA sb k))).take len

theorem getMrs_eqA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (sbo : Option ObjRef) (hal : ∀ sb, sbo = some sb → ∀ k, k < 128 → (bufAddrA sb k).toNat % 8 = 0)
    (mi : MessageInfo) :
    getMrs (Z := Unit) t sbo mi σ =
      ({(specMrsA x.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory (unat mi.miLength), σ)},
        False) := by
  unfold getMrs
  rw [nd_bind_singleA (threadGet_eqA _ hk), nd_pure_bindA]
  cases sbo with
  | none => dsimp only; rw [nd_pure_bindA]; rfl
  | some sb =>
    dsimp only
    rw [nd_bind_singleA (mapM_loadA sb _ σ fun k hk' => hal sb rfl k (by
      simp [msg_registers, msgRegisters, Register.x2ToX5, msgMaxLength] at hk'; omega))]
    rfl

theorem specMrsA_lo (regs : Register → Word) (sbo : Option ObjRef) (um : Word → Word8) (len i : Nat) (hi : i < 4)
    (hil : i < len) : i < (specMrsA regs sbo um len).length ∧
      (specMrsA regs sbo um len)[i]! = regs (msgRegisters.getD i .x5) := by
  have hlt : i < (specMrsA regs sbo um len).length := by
    unfold specMrsA; rw [List.length_take]; simp [msg_registers, msgRegisters, Register.x2ToX5]; omega
  refine ⟨hlt, ?_⟩
  rw [getElem!_pos _ i hlt]
  unfold specMrsA
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp [List.getElem_append_left, msg_registers, msgRegisters, Register.x2ToX5]

theorem specMrsA_hi (regs : Register → Word) (sb : ObjRef) (um : Word → Word8) (len i : Nat) (hi : 4 ≤ i)
    (hil : i < len) (h120 : i < 120) : i < (specMrsA regs (some sb) um len).length ∧
      (specMrsA regs (some sb) um len)[i]! = loadWordAtA um (bufAddrA sb (i + 1)) := by
  have hlt : i < (specMrsA regs (some sb) um len).length := by
    unfold specMrsA; rw [List.length_take]; simp [msg_registers, msgRegisters, Register.x2ToX5]; omega
  refine ⟨hlt, ?_⟩
  rw [getElem!_pos _ i hlt]
  unfold specMrsA
  simp only [List.getElem_take, List.getElem_append, msg_registers, msgRegisters, Register.x2ToX5, List.length_map,
    List.length_cons, List.length_nil]
  rw [dif_neg (by omega)]
  simp only [List.getElem_map, List.getElem_range']
  congr 2
  omega

theorem specMrsA_len_le (regs : Register → Word) (sbo : Option ObjRef) (um : Word → Word8) (len : Nat) :
    (specMrsA regs sbo um len).length ≤ len := by
  unfold specMrsA; rw [List.length_take]; omega

theorem specMrsA_len_none (regs : Register → Word) (um : Word → Word8) (len : Nat) :
    (specMrsA regs none um len).length ≤ 4 := by
  unfold specMrsA; rw [List.length_take]; simp [msg_registers, msgRegisters, Register.x2ToX5]

theorem specMrsA_length (regs : Register → Word) (sbo : Option ObjRef) (um : Word → Word8) (len : Nat) :
    (specMrsA regs sbo um len).length = min len (match sbo with | none => 4 | some _ => 120) := by
  unfold specMrsA
  cases sbo <;> simp [msg_registers, msgRegisters, Register.x2ToX5] <;> omega

theorem specMrsA_get (regs : Register → Word) (sbo : Option ObjRef) (um : Word → Word8) (len i : Nat)
    (hl : len ≤ 120) (hi : i < (specMrsA regs sbo um len).length) :
    (specMrsA regs sbo um len)[i]! = specArgA regs sbo um i := by
  have hil : i < len := lt_of_lt_of_le hi (specMrsA_len_le _ _ _ _)
  unfold specArgA
  by_cases h4 : i < 4
  · rw [if_pos h4]; exact (specMrsA_lo regs sbo um len i h4 hil).2
  · rw [if_neg h4]
    cases sbo with
    | none => exact absurd (lt_of_lt_of_le hi (specMrsA_len_none _ _ _)) h4
    | some sb => exact (specMrsA_hi regs sb um len i (by omega) hil (by omega)).2

theorem mask7A : (mask 7 : BitVec 64) = 127#64 := by decide
theorem mask2A : (mask 2 : BitVec 64) = 3#64 := by decide
theorem mask52A : (mask msgLabelBits : BitVec 64) = 4503599627370495#64 := by
  unfold msgLabelBits; decide

/-- The label field of a message-info word has its 52 bits (x86 `label_mask`). -/
theorem label_maskA (w : Word) : (w >>> 12) &&& mask msgLabelBits = w >>> 12 := by
  rw [mask52A]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (4503599627370495#64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ushiftRight]
  refine Nat.mod_eq_of_lt ?_
  have := w.isLt
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem extra_le3A (w : Word) : ((dataToMessageInfo w).miExtraCaps).toNat ≤ 3 := by
  show ((w >>> 7) &&& mask 2).toNat ≤ 3
  rw [BitVec.toNat_and]
  exact (Nat.and_le_right).trans (by decide)

theorem ofBl_toBlA (w : BitVec 64) : (ofBl (toBl w) : BitVec 64) = w := by
  rw [toBl_bitsOfA, ofBl_bitsOfA _ _ (le_refl _), Nat.mod_eq_of_lt w.isLt]; simp

/-- `lookup_slot_for_thread` from the TCB's CTable (one outcome). -/
theorem lookupSlotForThread_eqA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (cref : CapRef) : (lookupSlotForThread (Z := Unit) t cref).run σ = (resolveAddressBits' (Z := Unit) (x.tcbCtable, cref)).run σ := by
  unfold lookupSlotForThread resolveAddressBits
  rw [run_bind_okA (run_liftEA (getTcb_oneA hk))]

theorem lcs_okA {σ : State Unit} {t : ObjRef} {cptr : CapRef} {sl : CslotPtr} {rest : CapRef} {a : Cap} (x : ObjRef)
    (h : (lookupSlotForThread (Z := Unit) t cptr).run σ = ({(.ok (sl, rest), σ)}, False))
    (hg : getCap (Z := Unit) sl σ = ({(a, σ)}, False)) :
    (capFaultOnFailure (Z := Unit) x false (lookupCapAndSlot t cptr)).run σ = ({(.ok (a, sl), σ)}, False) := by
  unfold capFaultOnFailure
  apply run_handleE_okA
  unfold lookupCapAndSlot
  rw [run_bind_okA h]
  dsimp only
  rw [run_bind_okA (run_liftEA hg)]; rfl

theorem lcs_errA {σ : State Unit} {t : ObjRef} {cptr : CapRef} {lf : LookupFailure} (x : ObjRef)
    (h : (lookupSlotForThread (Z := Unit) t cptr).run σ = ({(.error lf, σ)}, False)) :
    (capFaultOnFailure (Z := Unit) x false (lookupCapAndSlot t cptr)).run σ =
      ({(.error (.capFault x false lf), σ)}, False) := by
  unfold capFaultOnFailure
  rw [run_handleE_errA]
  · rfl
  unfold lookupCapAndSlot
  rw [run_bind_errorA h]

end spec

/-! ## FL4's reads -/

section fl4
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- FL4's register word `r` of TCB `t` (`obj::Tcb::reg`). -/
def regWA (t r : U64) : U64 := wa (wa t layout.tcb.REGS) (core.num.U64.wrapping_mul r 8#u64)

/-- FL4's IPC-buffer word `k` at `buf` (`msg::buf_get`; x86 `fl4BufA`). -/
def bufWA (buf k : U64) : U64 := wa buf (core.num.U64.wrapping_mul k 8#u64)

theorem tcb_reg_eqA (s : S) (t r : U64) : obj.Tcb.reg st t s r = ok (L.mem s (regWA t r)) := by
  unfold obj.Tcb.reg regWA; simp only [lift, bind_ok, L.read_eq]

theorem buf_get_eqA (s : S) (buf k : U64) : msg.buf_get st s buf k = ok (L.mem s (bufWA buf k)) := by
  unfold msg.buf_get bufWA; simp only [lift, bind_ok, L.read_eq]

theorem buf_caps_eqA : msg.BUF_CAPS = ok 122#u64 := by
  unfold msg.BUF_CAPS msg.BUF_USER_DATA msg.MSG_MAX_LENGTH
  obtain ⟨z, hz, hzv⟩ := spec_existsA (U64.add_spec (x := 1#u64) (y := 120#u64) (by scalar_tac))
  rw [hz]; simp only [bind_ok]
  obtain ⟨z2, hz2, hzv2⟩ := spec_existsA (U64.add_spec (x := z) (y := 1#u64) (by scalar_tac))
  rw [hz2]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hzv2, hzv]; rfl

theorem tcb_slot0A (t : U64) : obj.Tcb.slot t layout.tcb.SLOT_CTABLE = ok t := by
  unfold obj.Tcb.slot
  simp only [lift, bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, layout.tcb.SLOT_CTABLE, U64.size_def,
    U64.numBits] <;> scalar_tac

/-- `msg_info`: the message info, as l4v's `data_to_message_info` (x86 `msg_info_spec`). -/
theorem msg_info_specA (s : S) (t : U64) :
    msg.msg_info st s t ⦃ mi => mi.label.bv = (L.mem s (regWA t layout.reg.MSG_INFO)).bv >>> 12 ∧
      mi.length.bv = (Fl4SpecA64.dataToMessageInfo (L.mem s (regWA t layout.reg.MSG_INFO)).bv).miLength ∧
      mi.extra_caps.bv = (Fl4SpecA64.dataToMessageInfo (L.mem s (regWA t layout.reg.MSG_INFO)).bv).miExtraCaps ∧
      mi.length.val ≤ 120 ⦄ := by
  unfold msg.msg_info
  rw [tcb_reg_eqA, bind_ok]
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  generalize L.mem s (regWA t layout.reg.MSG_INFO) = w
  step as ⟨i, hi1, hi2⟩
  step as ⟨i1, hi11, hi12⟩
  step as ⟨i2, hi2', hi2b⟩
  step as ⟨i3, hi31, hi32⟩
  step as ⟨i4, hi4, hi4b⟩
  step as ⟨i5, hi5, hi5b⟩
  have hl : i5.bv = w.bv &&& Fl4SpecA64.mask 7 := by rw [mask7A]; exact hi5b
  have hx : i4.bv = (Fl4SpecA64.dataToMessageInfo w.bv).miExtraCaps := by
    show _ = (w.bv >>> 7) &&& Fl4SpecA64.mask 2
    rw [mask2A, ← hi32]; exact hi4b
  have hmax : fl4_abi.consts.MSG_MAX_LENGTH.val = 120 := by unfold fl4_abi.consts.MSG_MAX_LENGTH; rfl
  have hspecL : (Fl4SpecA64.dataToMessageInfo w.bv).miLength = if i5.bv > 120 then 120 else i5.bv := by
    show (let v := _; if v > 120 then 120 else v) = _
    simp only [hl]
  by_cases hc : i5 > fl4_abi.consts.MSG_MAX_LENGTH
  · simp only [hc, ↓reduceIte, WP.spec_ok]
    have hc' : i5.bv > 120 := by
      rw [gt_iff_val, hmax] at hc
      show (120 : BitVec 64).toNat < i5.bv.toNat
      simpa using hc
    refine ⟨hi2, ?_, hx, by rw [hmax]⟩
    rw [hspecL, if_pos hc']; unfold fl4_abi.consts.MSG_MAX_LENGTH; rfl
  · simp only [hc, ↓reduceIte, WP.spec_ok]
    have hc' : ¬ i5.bv > 120 := by
      rw [gt_iff_val, hmax] at hc
      show ¬ (120 : BitVec 64).toNat < i5.bv.toNat
      simpa using hc
    refine ⟨hi2, ?_, hx, ?_⟩
    · rw [hspecL, if_neg hc']
    · rw [gt_iff_val, hmax] at hc; omega

end fl4

/-! ## The thread's CSpace lookup -/

section look
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem tcbCnodeMap_ctableA (x : Fl4SpecA64.Tcb) :
    Fl4SpecA64.tcbCnodeMap x (Fl4SpecA64.tcbCnodeIndex 0) = some x.tcbCtable := by
  simp [Fl4SpecA64.tcbCnodeMap, tcbIdx_eq, Fl4SpecA64.tcbStage2Slot, Fl4SpecA64.tcbHighVSpaceSlot]

/-- The root CNode cap of a TCB of `th` (x86 `StateRel.ctable`): FL4's CTable slot is the TCB's address. -/
theorem StateRelA.ctableA {th : TypedHeapA} {mem : U64 → U64} {σ : Fl4SpecA64.State Unit}
    (hR : StateRelA th mem σ) (hV : SlotsValidA th mem) {t : U64} (ht : th t = some .tcb) :
    ∃ x, σ.kheap (specPtr t) = some (.tcb x) ∧ CapRelA (capAtA mem t) x.tcbCtable ∧ CapValidA th (capAtA mem t) := by
  obtain ⟨x, hk, hs⟩ := hR.tcb t ht
  have e : slotAddrA (specPtr t) (BitVec.ofNat 64 0) = t := by
    rw [slotAddrA_sp]; apply UScalar.eq_of_val_eq; simp
  obtain ⟨a, ha, hca⟩ := hs 0 (by decide)
  rw [tcbCnodeMap_ctableA] at ha
  cases ha
  rw [e] at hca
  refine ⟨x, hk, hca, hV _ ⟨t, Or.inr ⟨ht, 0, by decide, e.symm⟩⟩⟩

/-- **FL4's `lookup_slot` refines l4v `lookup_slot_for_thread`** at `to_bl cptr`, for a TCB of `th` (x86
`lookup_slot_refines`). -/
theorem lookup_slot_refinesA (th : TypedHeapA) (s : S) (σ : Fl4SpecA64.State Unit)
    (hR : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (t : U64) (ht : th t = some .tcb) (cptr : U64) :
    cspace.lookup_slot st s t cptr ⦃ r =>
      SingleA ((Fl4SpecA64.lookupSlotForThread (Z := Unit) (specPtr t) (Fl4SpecA64.toBl cptr.bv)).run σ) σ
        (WalkRelA th (L.mem s) (capAtA (L.mem s) t) r) ⦄ := by
  obtain ⟨x, hk, hc, hcv⟩ := hR.ctableA hV ht
  rw [lookupSlotForThread_eqA hk, toBl_bitsOfA]
  unfold cspace.lookup_slot
  rw [tcb_slot0A, bind_ok, W7.R.ST.capA_eq, bind_ok]
  have h := resolve_address_bits_refinesA th s σ hR hV _ _ hc hcv cptr cspace.WORD_BITS (by simp [cspace.WORD_BITS])
  have e : cspace.WORD_BITS.val = 64 := by simp [cspace.WORD_BITS]
  rw [e] at h
  exact h

end look

/-! ## The extra caps -/

section extra
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- Slot `j` of the extra caps (x86 `exAt`). -/
def exAtA (extra : Aeneas.Std.Array obj.Slot 3#usize) (j : Nat) : U64 := extra.val.getD j 0#u64

theorem index_exAtA (extra : Aeneas.Std.Array obj.Slot 3#usize) (i : Usize) (hi : i.val < 3) :
    Aeneas.Std.Array.index_usize extra i = ok (exAtA extra i.val) := by
  have hl : extra.val.length = 3 := by simpa using extra.property
  unfold Aeneas.Std.Array.index_usize exAtA
  have : extra[i]? = some (extra.val[i.val]'(by omega)) := by
    simp [Aeneas.Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega : i.val < extra.val.length)]
  rw [this, List.getD_eq_getElem _ _ (by omega)]

theorem exAtA_idx0 (e : Aeneas.Std.Array obj.Slot 3#usize) : Aeneas.Std.Array.index_usize e 0#usize = ok (exAtA e 0) := by
  rw [index_exAtA e 0#usize (by simp)]; rfl

theorem exAtA_idx1 (e : Aeneas.Std.Array obj.Slot 3#usize) : Aeneas.Std.Array.index_usize e 1#usize = ok (exAtA e 1) := by
  rw [index_exAtA e 1#usize (by simp)]; rfl

theorem exAtA_idx2 (e : Aeneas.Std.Array obj.Slot 3#usize) : Aeneas.Std.Array.index_usize e 2#usize = ok (exAtA e 2) := by
  rw [index_exAtA e 2#usize (by simp)]; rfl

theorem cast_us_valA (i : U64) (h : i.val < 3) : (UScalar.cast .Usize i).val = i.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt ?_
  rw [UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega

theorem exAtA_none (j : Nat) (hj : j < 3) : exAtA ipc.NO_EXTRA_CAPS j = 0#u64 := by
  unfold exAtA ipc.NO_EXTRA_CAPS
  interval_cases j <;> rfl

theorem exAtA_set (extra : Aeneas.Std.Array obj.Slot 3#usize) (i : Usize) (x : U64) (j : Nat) :
    exAtA (extra.set i x) j = if i.val = j ∧ j < 3 then x else exAtA extra j := by
  have hl : extra.val.length = 3 := by simpa using extra.property
  unfold exAtA
  rw [Aeneas.Std.Array.set_val_eq]
  by_cases h : i.val = j
  · subst h
    by_cases h3 : i.val < 3
    · rw [if_pos ⟨rfl, h3⟩, List.getD_eq_getElem _ _ (by simp; omega)]; simp
    · rw [if_neg (fun h => h3 h.2), List.getD_eq_default _ _ (by simp; omega),
        List.getD_eq_default _ _ (by omega)]
  · rw [if_neg (fun h' => h h'.1)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

/-- A source of the extra caps (x86 `SrcOK`, parametric in `CapRelA`): a slot of a CNode of `th` whose cap is related to
the spec's. -/
def SrcOKA (th : TypedHeapA) (m : U64 → U64) (x : U64) (y : Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr) : Prop :=
  ∃ ps, th ps = some (.cnode y.2.2.length) ∧ y.2.1 = specPtr ps ∧ x = cslotAddrA y.2 ∧ CapRelA (capAtA m x) y.1

/-- **FL4's extra-slot array and the spec's extra caps** (module docstring; x86 `ExtraOK`). -/
def ExtraOKA (th : TypedHeapA) (m : U64 → U64) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (caps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) : Prop :=
  caps.length ≤ 3 ∧ (∀ j (hj : j < caps.length), SrcOKA th m (exAtA extra j) caps[j]) ∧
    ∀ j, caps.length ≤ j → j < 3 → exAtA extra j = 0#u64

theorem extraOK_noneA (th : TypedHeapA) (m : U64 → U64) : ExtraOKA th m ipc.NO_EXTRA_CAPS [] :=
  ⟨by simp, fun j hj => by simp at hj, fun j _ hj3 => exAtA_none j hj3⟩

/-- FL4's and the spec's cap fault (x86 `CapFaultCorr`). -/
def CapFaultCorrA (f : error.Fault) (f' : Fl4SpecA64.Fault) : Prop :=
  ∃ (a : U64) (rp : Bool) (lf : error.LookupFault) (lf' : Fl4SpecA64.LookupFailure),
    f = .Cap a rp lf ∧ f' = .capFault a.bv rp lf' ∧ LookupFaultRelA lf lf'

set_option maxHeartbeats 4000000 in
/-- **`lookup_extra_caps`' loop refines the spec's lookups** of the extra caps (x86 `lookup_extra_loop`). -/
theorem lookup_extra_loopA {th : TypedHeapA} {s : S} {σ : Fl4SpecA64.State Unit}
    (hR : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) {t : U64} (ht : th t = some .tcb)
    {sbw : U64} {sb : Fl4SpecA64.Word}
    (hm : ∀ k : U64, k.val < 128 →
      (L.mem s (bufWA sbw k)).bv = loadWordAtA σ.machineState.underlyingMemory (bufAddrA sb k.val))
    (n : U64) (hn : n.val ≤ 3) :
    ipc.lookup_extra_caps_loop st s t sbw ipc.NO_EXTRA_CAPS n 0#u64 ⦃ r => match r with
      | .Ok e => ∃ caps, (Fl4Spec.NonDetE.mapME (xLookA (specPtr t))
          (xCptrsA σ.machineState.underlyingMemory sb n.val)).run σ = ({(.ok caps, σ)}, False) ∧
          ExtraOKA th (L.mem s) e caps
      | .Err f => ∃ e', (Fl4Spec.NonDetE.mapME (xLookA (specPtr t))
          (xCptrsA σ.machineState.underlyingMemory sb n.val)).run σ = ({(.error e', σ)}, False) ∧
          CapFaultCorrA f e' ⦄ := by
  set cp := xCptrsA σ.machineState.underlyingMemory sb n.val with hcp
  have hcpl : cp.length = n.val := by simp [hcp, xCptrsA]
  unfold ipc.lookup_extra_caps_loop
  refine loop.spec_decr_nat (fun x => 3 - x.2.val)
    (fun x => x.2.val ≤ n.val ∧ ∃ acc : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr), acc.length = x.2.val ∧
      (∀ j (hj : j < acc.length), SrcOKA th (L.mem s) (exAtA x.1 j) acc[j]) ∧
      (∀ j, x.2.val ≤ j → j < 3 → exAtA x.1 j = 0#u64) ∧
      (∀ res, (Fl4Spec.NonDetE.mapME (xLookA (specPtr t)) (cp.drop x.2.val)).run σ = ({(.ok res, σ)}, False) →
        (Fl4Spec.NonDetE.mapME (xLookA (specPtr t)) cp).run σ = ({(.ok (acc ++ res), σ)}, False)) ∧
      (∀ e, (Fl4Spec.NonDetE.mapME (xLookA (specPtr t)) (cp.drop x.2.val)).run σ = ({(.error e, σ)}, False) →
        (Fl4Spec.NonDetE.mapME (xLookA (specPtr t)) cp).run σ = ({(.error e, σ)}, False))) _ _ _ (fun x hx => ?_) ?_
  · obtain ⟨arr, i⟩ := x
    obtain ⟨hi, acc, hacc, hsrc, hz, hok, herr⟩ := hx
    dsimp only at hi hacc hsrc hz hok herr ⊢
    unfold ipc.lookup_extra_caps_loop.body
    by_cases hin : i < n
    · have hin' : i.val < n.val := by scalar_tac
      have hi3 : i < 3#u64 := by scalar_tac
      rw [if_pos hin, if_pos hi3, buf_caps_eqA]
      simp only [lift, bind_ok]
      have hk : (wa 122#u64 i).val = 122 + i.val := by
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
      have hw : (L.mem s (bufWA sbw (wa 122#u64 i))).bv =
          loadWordAtA σ.machineState.underlyingMemory (bufAddrA sb (122 + i.val)) := by
        rw [← hk]; exact hm _ (by rw [hk]; omega)
      have hdrop : cp.drop i.val = Fl4SpecA64.dataToCptr (loadWordAtA σ.machineState.underlyingMemory
          (bufAddrA sb (122 + i.val))) :: cp.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]
        simp [hcp, xCptrsA, List.getElem_range']
      rw [buf_get_eqA, bind_ok]
      refine WP.spec_bind (lookup_slot_refinesA th s σ hR hV t ht _) ?_
      rintro r ⟨e, he, hrel, hsok⟩
      have he' : (Fl4SpecA64.lookupSlotForThread (Z := Unit) (specPtr t)
          (Fl4SpecA64.dataToCptr (loadWordAtA σ.machineState.underlyingMemory (bufAddrA sb (122 + i.val))))).run σ =
          ({(e, σ)}, False) := by
        rw [← hw]; exact he
      cases r with
      | Ok r1 =>
        cases e with
        | error _ => exact hrel.elim
        | ok v =>
          obtain ⟨sl, rest⟩ := v
          obtain ⟨hsl, -⟩ := hrel
          obtain ⟨p, hp1, hp, -⟩ := hsok
          obtain ⟨a, hca, hg⟩ := hR.slot_capA hp1 hp
          have hel := lcs_okA (Fl4SpecA64.ofBl (Fl4SpecA64.dataToCptr (loadWordAtA σ.machineState.underlyingMemory
            (bufAddrA sb (122 + i.val))))) he' hg
          simp only [lift, bind_ok]
          obtain ⟨a', ha', ha'v⟩ := spec_existsA (Aeneas.Std.Array.update_spec arr (UScalar.cast .Usize i) r1.slot
            (by have hl : arr.val.length = 3 := by simpa using arr.property
                rw [cast_us_valA i (by omega)]; simp [Aeneas.Std.Array.length, hl]; omega))
          rw [ha']
          simp only [bind_ok]
          obtain ⟨i4, h4e, h4v⟩ := spec_existsA (U64.add_spec (x := i) (y := 1#u64) (by scalar_tac))
          rw [h4e, bind_ok, WP.spec_ok]
          have hi4 : i4.val = i.val + 1 := by simpa using h4v
          subst ha'v
          have hex : ∀ j, exAtA (arr.set (UScalar.cast .Usize i) r1.slot) j =
              if i.val = j ∧ j < 3 then r1.slot else exAtA arr j := fun j => by
            rw [exAtA_set, cast_us_valA i (by omega)]
          refine ⟨⟨by rw [hi4]; omega, acc ++ [(a, sl)], by simp [hacc, hi4], fun j hj => ?_, fun j hj hj3 => ?_,
            fun res hres => ?_, fun e hres => ?_⟩, by rw [hi4]; omega⟩
          · by_cases hji : j < acc.length
            · rw [List.getElem_append_left hji, hex, if_neg (fun h => by omega)]
              exact hsrc j hji
            · have hje : j = acc.length := by simp at hj; omega
              subst hje
              rw [List.getElem_append_right (by omega)]
              simp only [Nat.sub_self, List.getElem_cons_zero]
              rw [hex, if_pos ⟨hacc.symm, by omega⟩]
              exact ⟨p, hp, hp1, hsl, by rw [hsl]; exact hca⟩
          · rw [hex, if_neg (fun h => by rw [hi4] at hj; omega)]
            exact hz j (by rw [hi4] at hj; omega) hj3
          · rw [hi4] at hres
            have := hok ((a, sl) :: res) (by rw [hdrop]; exact mapME_cons_okA hel hres)
            simpa using this
          · rw [hi4] at hres
            exact herr e (by rw [hdrop]; exact mapME_cons_tail_errA hel hres)
      | Err lf =>
        cases e with
        | ok _ => exact hrel.elim
        | error lf' =>
          simp only [WP.spec_ok]
          refine ⟨_, herr _ (by rw [hdrop]; exact mapME_cons_errA (lcs_errA _ he')), _, false, lf, lf', rfl, ?_,
            hrel⟩
          rw [← hw]
          unfold Fl4SpecA64.dataToCptr
          rw [ofBl_toBlA]
    · rw [if_neg hin, WP.spec_ok]
      have hieq : i.val = n.val := by have : ¬ i.val < n.val := fun h => hin (by scalar_tac); omega
      refine ⟨acc, ?_, by omega, fun j hj => hsrc j hj, fun j hj hj3 => hz j (by omega) hj3⟩
      have := hok [] (by rw [hieq, ← hcpl, List.drop_length]; rfl)
      simpa using this
  · refine ⟨by simp, [], rfl, fun j hj => by simp at hj, fun j _ hj3 => exAtA_none j hj3, fun res h => by simpa using h,
      fun e h => by simpa using h⟩

/-- **The IPC-buffer view** (module docstring): FL4's buffer word `buf` is 0 exactly when the spec has none; else its
first 128 words are the spec's buffer words, aligned. -/
def BufViewA (mem : U64 → U64) (um : Fl4SpecA64.Word → Fl4SpecA64.Word8) (buf : U64)
    (buffer : Option Fl4SpecA64.ObjRef) : Prop :=
  (buf = 0#u64 ↔ buffer = none) ∧ ∀ sb, buffer = some sb → ∀ k : U64, k.val < 128 →
    (mem (bufWA buf k)).bv = loadWordAtA um (bufAddrA sb k.val) ∧ (bufAddrA sb k.val).toNat % 8 = 0

theorem BufViewA.al {mem : U64 → U64} {um : Fl4SpecA64.Word → Fl4SpecA64.Word8} {buf : U64}
    {buffer : Option Fl4SpecA64.ObjRef} (h : BufViewA mem um buf buffer) :
    ∀ sb, buffer = some sb → ∀ k, k < 128 → (bufAddrA sb k).toNat % 8 = 0 := fun sb hs k hk => by
  have hv : (⟨BitVec.ofNat 64 k⟩ : U64).val = k := by
    show (BitVec.ofNat 64 k).toNat = k; simp; omega
  have h' := (h.2 sb hs ⟨BitVec.ofNat 64 k⟩ (by rw [hv]; omega)).2
  rw [hv] at h'; exact h'

set_option maxHeartbeats 4000000 in
/-- **`lookup_extra_caps` refines `lookup_extra_caps`**, both outcomes (x86 `lookup_extra_rel`): the extra caps
related (`ExtraOKA`) or the same cap fault (`CapFaultCorrA`). -/
theorem lookup_extra_relA {th : TypedHeapA} {s : S} {σ : Fl4SpecA64.State Unit}
    (hR : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) {t : U64} (ht : th t = some .tcb)
    (sbw : U64) (sbo : Option Fl4SpecA64.ObjRef) (hBV : BufViewA (L.mem s) σ.machineState.underlyingMemory sbw sbo)
    (info : msginfo.MessageInfo) (mi : Fl4SpecA64.MessageInfo)
    (hn : info.extra_caps.val = Fl4SpecA64.unat mi.miExtraCaps) (hn3 : info.extra_caps.val ≤ 3) :
    ipc.lookup_extra_caps st s t sbw info ⦃ r => match r with
      | .Ok e => ∃ caps, (Fl4SpecA64.lookupExtraCaps (Z := Unit) (specPtr t) sbo mi).run σ = ({(.ok caps, σ)}, False) ∧
          ExtraOKA th (L.mem s) e caps
      | .Err f => ∃ f', (Fl4SpecA64.lookupExtraCaps (Z := Unit) (specPtr t) sbo mi).run σ =
          ({(.error f', σ)}, False) ∧ CapFaultCorrA f f' ⦄ := by
  unfold ipc.lookup_extra_caps
  by_cases h0 : sbw = 0#u64
  · rw [if_pos h0, WP.spec_ok]
    refine ⟨[], ?_, extraOK_noneA th _⟩
    have hn' : sbo = none := hBV.1.mp h0
    subst hn'
    unfold Fl4SpecA64.lookupExtraCaps
    rw [run_bind_okA (run_liftEA (show Fl4SpecA64.getExtraCptrs (Z := Unit) none mi σ = ({([], σ)}, False) from rfl))]
    rfl
  · rw [if_neg h0]
    obtain ⟨sb, rfl⟩ : ∃ sb, sbo = some sb := by
      cases e : sbo with
      | none => exact absurd (hBV.1.mpr e) h0
      | some sb => exact ⟨sb, rfl⟩
    have hge := getExtraCptrs_someA (σ := σ) (sb := sb) (mi := mi) (by omega) (hBV.al sb rfl)
    rw [← hn] at hge
    refine WP.spec_mono (lookup_extra_loopA hR hV ht (fun k hk => (hBV.2 sb rfl k hk).1) info.extra_caps hn3) ?_
    intro r hr
    have hrun : ∀ res, (Fl4Spec.NonDetE.mapME (xLookA (specPtr t))
        (xCptrsA σ.machineState.underlyingMemory sb info.extra_caps.val)).run σ = res →
        (Fl4SpecA64.lookupExtraCaps (Z := Unit) (specPtr t) (some sb) mi).run σ = res := by
      intro res h
      unfold Fl4SpecA64.lookupExtraCaps
      rw [run_bind_okA (run_liftEA hge)]; exact h
    cases r with
    | Ok e =>
      obtain ⟨caps, hc, hok⟩ := hr
      exact ⟨caps, hrun _ hc, hok⟩
    | Err f =>
      obtain ⟨e', he, hf⟩ := hr
      exact ⟨e', hrun _ he, hf⟩

end extra

/-! ## `ExtraOKA` as the decodes' extra-cap relations -/

section conv
variable {th : TypedHeapA} {kb : U64} {m : U64 → U64} {e : Aeneas.Std.Array obj.Slot 3#usize}
  {caps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)}

/-- The first extra cap with its slot (x86 `ExtraSRel`): none, or the cap of a slot of a CNode of `th`. -/
def ExtraSRelA (th : TypedHeapA) (mem : U64 → U64) (x0 : U64) (cps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) :
    Prop :=
  (x0 = 0#u64 ∧ cps = []) ∨
  (x0 ≠ 0#u64 ∧ ∃ ps idxs rest, th ps = some (.cnode idxs.length) ∧ x0 = cslotAddrA (specPtr ps, idxs) ∧
    cps = (absCapA (capAtA mem x0), (specPtr ps, idxs)) :: rest)

/-- FL4's extra slots `x0 x1 x2` against the spec's extra caps (x86 `XcRel`): in order, `0` past the end; each a CNode
slot of `th` whose cap is the spec's. -/
def XcRelA (th : TypedHeapA) (mem : U64 → U64) (x0 x1 x2 : U64)
    (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) : Prop :=
  excaps.length ≤ 3 ∧ ∀ (i : Nat) (x : U64), [x0, x1, x2][i]? = some x →
    (x = 0#u64 ↔ excaps.length ≤ i) ∧ ∀ y, excaps[i]? = some y →
      x = cslotAddrA y.2 ∧ y.1 = absCapA (capAtA mem x) ∧ ∃ ps, th ps = some (.cnode y.2.2.length) ∧ y.2.1 = specPtr ps

/-- A source slot of `ExtraOKA` (x86 `srcOK_facts`). -/
theorem srcOK_factsA (hP : PlaceA th kb) (hnz : ∀ y, IsSlotA th y → y ≠ 0#u64) {x : U64}
    {y : Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr} (h : SrcOKA th m x y) :
    x ≠ 0#u64 ∧ IsSlotA th x ∧ x = cslotAddrA y.2 ∧ CapRelA (capAtA m x) y.1 ∧
      ∃ ps, th ps = some (.cnode y.2.2.length) ∧ y.2.1 = specPtr ps := by
  obtain ⟨ps, hth, hy1, hx, hcr⟩ := h
  have hS : IsSlotA th x := by rw [hx]; exact AbsSlotA.isSlot hP ⟨ps, hy1, Or.inl hth⟩
  exact ⟨hnz x hS, hS, hx, hcr, ps, hth, hy1⟩

theorem ExtraOKA.rel1 (hP : PlaceA th kb) (hnz : ∀ y, IsSlotA th y → y ≠ 0#u64) (h : ExtraOKA th m e caps) :
    ExtraRelA th m (exAtA e 0) (caps.map Prod.fst) := by
  obtain ⟨-, hs, hz⟩ := h
  cases caps with
  | nil => exact Or.inl ⟨hz 0 (by simp) (by omega), rfl⟩
  | cons y rest =>
    obtain ⟨hne, hS, -, hcr, -⟩ := srcOK_factsA hP hnz (hs 0 (by simp))
    exact Or.inr ⟨hne, hS, y.1, rest.map Prod.fst, hcr, rfl⟩

theorem ExtraOKA.rel2 (hP : PlaceA th kb) (hnz : ∀ y, IsSlotA th y → y ≠ 0#u64) (h : ExtraOKA th m e caps) :
    ExtraRel2A th m (exAtA e 0) (exAtA e 1) (caps.map Prod.fst) := by
  obtain ⟨-, hs, hz⟩ := h
  cases caps with
  | nil => exact Or.inl ⟨hz 0 (by simp) (by omega), rfl⟩
  | cons y rest =>
    obtain ⟨hne, hS, -, hcr, -⟩ := srcOK_factsA hP hnz (hs 0 (by simp))
    refine Or.inr ⟨hne, hS, y.1, hcr, ?_⟩
    cases rest with
    | nil => exact Or.inl ⟨hz 1 (by simp) (by omega), rfl⟩
    | cons y' rest' =>
      obtain ⟨hne', hS', -, hcr', -⟩ := srcOK_factsA hP hnz (hs 1 (by simp))
      exact Or.inr ⟨hne', hS', y'.1, rest'.map Prod.fst, hcr', rfl⟩

theorem ExtraOKA.relS (hP : PlaceA th kb) (hnz : ∀ y, IsSlotA th y → y ≠ 0#u64) (h : ExtraOKA th m e caps) :
    ExtraSRelA th m (exAtA e 0) caps := by
  obtain ⟨-, hs, hz⟩ := h
  cases caps with
  | nil => exact Or.inl ⟨hz 0 (by simp) (by omega), rfl⟩
  | cons y rest =>
    have h0 := hs 0 (by simp)
    obtain ⟨hne, -, -, -⟩ := srcOK_factsA hP hnz h0
    obtain ⟨ps, hth, hy1, hx, hcr⟩ := h0
    obtain ⟨y1, y2a, y2b⟩ := y
    simp only [List.getElem_cons_zero] at hth hy1 hx hcr
    subst hy1
    refine Or.inr ⟨hne, ps, y2b, rest, hth, hx, ?_⟩
    rw [hcr.2]

theorem ExtraOKA.xc (hP : PlaceA th kb) (hnz : ∀ y, IsSlotA th y → y ≠ 0#u64) (h : ExtraOKA th m e caps) :
    XcRelA th m (exAtA e 0) (exAtA e 1) (exAtA e 2) caps := by
  obtain ⟨hl, hs, hz⟩ := h
  suffices H : ∀ i < 3, (exAtA e i = 0#u64 ↔ caps.length ≤ i) ∧ ∀ y, caps[i]? = some y →
      exAtA e i = cslotAddrA y.2 ∧ y.1 = absCapA (capAtA m (exAtA e i)) ∧
        ∃ ps, th ps = some (.cnode y.2.2.length) ∧ y.2.1 = specPtr ps by
    refine ⟨hl, fun i x hx => ?_⟩
    rcases i with _ | _ | _ | i
    all_goals simp at hx
    all_goals (subst hx; exact H _ (by omega))
  intro i hi
  by_cases hlt : i < caps.length
  · obtain ⟨hne, -, hxa, hcr, hps⟩ := srcOK_factsA hP hnz (hs i hlt)
    refine ⟨⟨fun h0 => absurd h0 hne, fun h => by omega⟩, fun y hy => ?_⟩
    rw [List.getElem?_eq_getElem hlt] at hy
    cases hy
    exact ⟨hxa, hcr.2.symm, hps⟩
  · refine ⟨⟨fun _ => by omega, fun _ => hz i (by omega) hi⟩, fun y hy => ?_⟩
    rw [List.getElem?_eq_none (by omega)] at hy; cases hy

end conv

/-! ## The front end at `J` -/

section front
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The register view** (module docstring): the current TCB's message-info register and message registers are the
spec TCB's. -/
def RegViewA (mem : U64 → U64) (σ : Fl4SpecA64.State Unit) (t : U64) : Prop :=
  ∀ x, σ.kheap (specPtr t) = some (.tcb x) →
    (mem (regWA t layout.reg.MSG_INFO)).bv = x.tcbArch.tcbContext.userRegs Fl4SpecA64.msg_info_register ∧
    ∀ i r : U64, i.val < 4 → msg.msg_register i = ok r →
      (mem (regWA t r)).bv = x.tcbArch.tcbContext.userRegs (Fl4SpecA64.msgRegisters.getD i.val .x5)

/-- The current thread at `J`: a spec TCB, a TCB of `th`, with the register view's message-info word. -/
theorem JAtZA.curViewA (J : JAtZA (L := L) AR Z s a σ m) (hRV : RegViewA (L.mem s) σ (L.curW s)) :
    ∃ xs, σ.kheap (specPtr (L.curW s)) = some (.tcb xs) ∧ Z.th (L.curW s) = some .tcb ∧
      (L.mem s (regWA (L.curW s) layout.reg.MSG_INFO)).bv =
        xs.tcbArch.tcbContext.userRegs Fl4SpecA64.msg_info_register ∧
      ∀ i r : U64, i.val < 4 → msg.msg_register i = ok r →
        (L.mem s (regWA (L.curW s) r)).bv = xs.tcbArch.tcbContext.userRegs (Fl4SpecA64.msgRegisters.getD i.val .x5) := by
  have hT : L.curW s ∈ Z.T := J.curT _ J.sch.cpuCs
  obtain ⟨xs, hks, -, -⟩ := J.sch.tcb _ hT
  exact ⟨xs, hks, (J.thT _).2 hT, (hRV xs hks).1, (hRV xs hks).2⟩

theorem single_fstA {α : Type} {x y : α} {σ : Fl4SpecA64.State Unit}
    (h : (({(x, σ)} : Set (α × Fl4SpecA64.State Unit)), False) = ({(y, σ)}, False)) : x = y :=
  congrArg Prod.fst (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst h))

set_option maxHeartbeats 4000000 in
/-- **The front end at `J`** (x86 `JAtZB.frontJ`): the label words agree, and when both lookups of the extra caps
succeed, FL4's extra-slot array is the spec's extra caps (`ExtraOKA`). -/
theorem JAtZA.frontJ (J : JAtZA (L := L) AR Z s a σ m) (hRV : RegViewA (L.mem s) σ (L.curW s))
    {info : msginfo.MessageInfo} (hinfo : msg.msg_info st s (L.curW s) = ok info)
    {mi : Fl4SpecA64.MessageInfo}
    (hmi : Fl4SpecA64.getMessageInfo (Z := Unit) (specPtr (L.curW s)) σ = ({(mi, σ)}, False))
    {buf : U64} {buffer : Option Fl4SpecA64.ObjRef}
    (hBV : BufViewA (L.mem s) σ.machineState.underlyingMemory buf buffer)
    {r2 : core.result.Result (Aeneas.Std.Array obj.Slot 3#usize) error.Fault}
    (hr2 : ipc.lookup_extra_caps st s (L.curW s) buf info = ok r2)
    {er : Except Fl4SpecA64.Fault (List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))}
    (her : (Fl4SpecA64.lookupExtraCaps (Z := Unit) (specPtr (L.curW s)) buffer mi).run σ = ({(er, σ)}, False)) :
    info.label.bv = mi.miLabel ∧
    ∀ e exs, r2 = .Ok e → er = .ok exs → ExtraOKA Z.th (L.mem s) e exs := by
  obtain ⟨xs, hks, ht, hmw, -⟩ := J.curViewA hRV
  have hmi' := single_fstA (hmi.symm.trans (getMessageInfo_eqA hks))
  subst hmi'
  have hm := msg_info_specA (L := L) s (L.curW s)
  rw [hinfo, WP.spec_ok] at hm
  obtain ⟨hlab, -, hext, -⟩ := hm
  refine ⟨?_, ?_⟩
  · show info.label.bv = (xs.tcbArch.tcbContext.userRegs Fl4SpecA64.msg_info_register >>> 12) &&&
      Fl4SpecA64.mask Fl4SpecA64.msgLabelBits
    rw [label_maskA, hlab, hmw]
  intro e exs h1 h2
  subst h1 h2
  have hlk := lookup_extra_relA J.st J.cv ht buf buffer hBV info
    (Fl4SpecA64.dataToMessageInfo (xs.tcbArch.tcbContext.userRegs Fl4SpecA64.msg_info_register))
    (by show info.extra_caps.bv.toNat = _; rw [hext, hmw])
    (by show info.extra_caps.bv.toNat ≤ 3; rw [hext, hmw]; exact extra_le3A _)
  rw [hr2, WP.spec_ok] at hlk
  obtain ⟨caps, hc, hok⟩ := hlk
  have e2 := single_fstA (her.symm.trans hc)
  cases e2
  exact hok

set_option maxHeartbeats 4000000 in
/-- **The extra caps' lookups at `J`** (x86 `JAtZB.extraJ`): FL4's and the spec's both succeed, or both fault with the
same cap fault (`CapFaultCorrA`). -/
theorem JAtZA.extraJ (J : JAtZA (L := L) AR Z s a σ m) (hRV : RegViewA (L.mem s) σ (L.curW s))
    {info : msginfo.MessageInfo} (hinfo : msg.msg_info st s (L.curW s) = ok info)
    {mi : Fl4SpecA64.MessageInfo}
    (hmi : Fl4SpecA64.getMessageInfo (Z := Unit) (specPtr (L.curW s)) σ = ({(mi, σ)}, False))
    {buf : U64} {buffer : Option Fl4SpecA64.ObjRef}
    (hBV : BufViewA (L.mem s) σ.machineState.underlyingMemory buf buffer)
    {r2 : core.result.Result (Aeneas.Std.Array obj.Slot 3#usize) error.Fault}
    (hr2 : ipc.lookup_extra_caps st s (L.curW s) buf info = ok r2)
    {er : Except Fl4SpecA64.Fault (List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))}
    (her : (Fl4SpecA64.lookupExtraCaps (Z := Unit) (specPtr (L.curW s)) buffer mi).run σ = ({(er, σ)}, False)) :
    (∃ e exs, r2 = .Ok e ∧ er = .ok exs) ∨ (∃ f f', r2 = .Err f ∧ er = .error f' ∧ CapFaultCorrA f f') := by
  obtain ⟨xs, hks, ht, hmw, -⟩ := J.curViewA hRV
  have hmi' := single_fstA (hmi.symm.trans (getMessageInfo_eqA hks))
  subst hmi'
  have hm := msg_info_specA (L := L) s (L.curW s)
  rw [hinfo, WP.spec_ok] at hm
  obtain ⟨-, -, hext, -⟩ := hm
  have hlk := lookup_extra_relA J.st J.cv ht buf buffer hBV info
    (Fl4SpecA64.dataToMessageInfo (xs.tcbArch.tcbContext.userRegs Fl4SpecA64.msg_info_register))
    (by show info.extra_caps.bv.toNat = _; rw [hext, hmw])
    (by show info.extra_caps.bv.toNat ≤ 3; rw [hext, hmw]; exact extra_le3A _)
  rw [hr2, WP.spec_ok] at hlk
  cases r2 with
  | Ok e =>
    obtain ⟨caps, hc, -⟩ := hlk
    exact Or.inl ⟨e, caps, rfl, single_fstA (her.symm.trans hc)⟩
  | Err f =>
    obtain ⟨f', hc, hf⟩ := hlk
    exact Or.inr ⟨f, f', rfl, single_fstA (her.symm.trans hc), hf⟩

/-- FL4's message length after the IPC-buffer check (`handle_invocation`; x86 `msgLen`). -/
def msgLenA (info : msginfo.MessageInfo) (buf : U64) : U64 :=
  if info.length > msg.N_MSG_REGISTERS then (if buf = 0#u64 then msg.N_MSG_REGISTERS else info.length)
  else info.length

/-- The first `k` argument words are `fl4GetMr`'s (x86 `ArgRel`). -/
def ArgRelA (s : S) (σ : Fl4SpecA64.State Unit) (ct buf : U64) (buffer : Option Fl4SpecA64.ObjRef) (k : Nat) : Prop :=
  ∀ i : U64, i.val < k → ∃ x, msg.syscall_arg st s ct buf i = ok x ∧
    Fl4SpecA64.fl4GetMr (Z := Unit) (specPtr ct) buffer i.val σ = ({(x.bv, σ)}, False)

theorem msg_register_okA (i : U64) : ∃ r, msg.msg_register i = ok r := by
  unfold msg.msg_register
  by_cases h0 : i = 0#u64
  · rw [if_pos h0]; exact ⟨_, rfl⟩
  rw [if_neg h0]
  by_cases h1 : i = 1#u64
  · rw [if_pos h1]; exact ⟨_, rfl⟩
  rw [if_neg h1]
  by_cases h2 : i = 2#u64
  · rw [if_pos h2]; exact ⟨_, rfl⟩
  rw [if_neg h2]; exact ⟨_, rfl⟩

/-- One argument word (x86 `syscall_arg_rel`). -/
theorem syscall_arg_relA {um : Fl4SpecA64.Word → Fl4SpecA64.Word8} {regs : Fl4SpecA64.Register → Fl4SpecA64.Word}
    {ct buf : U64} {sbo : Option Fl4SpecA64.ObjRef}
    (hmr : ∀ i r : U64, i.val < 4 → msg.msg_register i = ok r →
      (L.mem s (regWA ct r)).bv = regs (Fl4SpecA64.msgRegisters.getD i.val .x5))
    (hBV : BufViewA (L.mem s) um buf sbo) (i : U64) (hi : i.val < 127) :
    ∃ x, msg.syscall_arg st s ct buf i = ok x ∧ x.bv = specArgA regs sbo um i.val := by
  have hN : msg.N_MSG_REGISTERS.val = 4 := by simp [msg.N_MSG_REGISTERS]
  unfold msg.syscall_arg
  by_cases h4 : i < msg.N_MSG_REGISTERS
  · have hi4' : i.val < msg.N_MSG_REGISTERS.val := by scalar_tac
    have hi4 : i.val < 4 := by omega
    rw [if_pos h4]
    obtain ⟨r, hr⟩ := msg_register_okA i
    rw [hr, bind_ok, tcb_reg_eqA]
    refine ⟨_, rfl, ?_⟩
    rw [hmr i r hi4 hr]
    unfold specArgA; rw [if_pos hi4]
  · have hi4 : ¬ i.val < 4 := by
      intro h; apply h4; have : i.val < msg.N_MSG_REGISTERS.val := by omega
      scalar_tac
    rw [if_neg h4]
    by_cases h0 : buf = 0#u64
    · have hn := hBV.1.mp h0
      subst hn
      simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨0#u64, rfl, ?_⟩
      unfold specArgA; rw [if_neg hi4]; rfl
    · obtain ⟨sb, rfl⟩ : ∃ sb, sbo = some sb := by
        cases e : sbo with
        | none => exact absurd (hBV.1.mpr e) h0
        | some sb => exact ⟨sb, rfl⟩
      have hb : (buf != 0#u64) = true := by simpa using h0
      rw [if_pos hb]
      simp only [lift, bind_ok]
      have hk : (wa i 1#u64).val = i.val + 1 := by
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
      rw [buf_get_eqA]
      refine ⟨_, rfl, ?_⟩
      rw [(hBV.2 sb rfl _ (by rw [hk]; omega)).1]
      unfold specArgA; rw [if_neg hi4]; dsimp only; rw [hk]

set_option maxHeartbeats 4000000 in
/-- **The argument words at `J`** (x86 `JAtZB.argsJ`): the spec's `getMrs` words are FL4's `syscall_arg`s, `msgLenA`
of them, and the first five arguments are `fl4GetMr`'s (`ArgRelA`, also past the message length). -/
theorem JAtZA.argsJ (J : JAtZA (L := L) AR Z s a σ m) (hRV : RegViewA (L.mem s) σ (L.curW s))
    {info : msginfo.MessageInfo} (hinfo : msg.msg_info st s (L.curW s) = ok info)
    {mi : Fl4SpecA64.MessageInfo}
    (hmi : Fl4SpecA64.getMessageInfo (Z := Unit) (specPtr (L.curW s)) σ = ({(mi, σ)}, False))
    {buf : U64} {buffer : Option Fl4SpecA64.ObjRef}
    (hBV : BufViewA (L.mem s) σ.machineState.underlyingMemory buf buffer)
    {argsU : List U64}
    (hmrs : Fl4SpecA64.getMrs (Z := Unit) (specPtr (L.curW s)) buffer mi σ = ({(argsU.map UScalar.bv, σ)}, False)) :
    (msgLenA info buf).val = argsU.length ∧
    (∀ (i : U64) x, argsU[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x) ∧
    ArgRelA (st := st) s σ (L.curW s) buf buffer 5 := by
  obtain ⟨xs, hks, -, hmw, hmr⟩ := J.curViewA hRV
  have hmi' := single_fstA (hmi.symm.trans (getMessageInfo_eqA hks))
  subst hmi'
  have hm := msg_info_specA (L := L) s (L.curW s)
  rw [hinfo, WP.spec_ok] at hm
  obtain ⟨-, hlen, -, hle⟩ := hm
  have hal := hBV.al
  set regs := xs.tcbArch.tcbContext.userRegs
  set um := σ.machineState.underlyingMemory
  set len := Fl4SpecA64.unat (Fl4SpecA64.dataToMessageInfo (regs Fl4SpecA64.msg_info_register)).miLength with hlen'
  have hlv : info.length.val = len := by
    show info.length.bv.toNat = _; rw [hlen, hmw]
  have hV : argsU.map UScalar.bv = specMrsA regs buffer um len :=
    single_fstA (hmrs.symm.trans (getMrs_eqA hks _ hal _))
  have hL : argsU.length = (specMrsA regs buffer um len).length := by
    rw [← hV, List.length_map]
  have hrel := syscall_arg_relA (L := L) (st := st) (s := s) (regs := regs) hmr hBV
  refine ⟨?_, fun i x hx => ?_, fun i hi => ?_⟩
  · rw [hL, specMrsA_length]
    have hN : msg.N_MSG_REGISTERS.val = 4 := by simp [msg.N_MSG_REGISTERS]
    unfold msgLenA
    by_cases hgt : info.length > msg.N_MSG_REGISTERS
    · have hgt0 : msg.N_MSG_REGISTERS.val < info.length.val := by scalar_tac
      rw [if_pos hgt]
      by_cases h0 : buf = 0#u64
      · rw [if_pos h0, hN, hBV.1.mp h0]; (try simp only); omega
      · rw [if_neg h0]
        cases e : buffer with
        | none => exact absurd (hBV.1.mpr e) h0
        | some _ => (try simp only); omega
    · have hle' : info.length.val ≤ 4 := by
        have : ¬ msg.N_MSG_REGISTERS.val < info.length.val := fun h => hgt (by scalar_tac)
        omega
      rw [if_neg hgt]
      cases buffer <;> (try simp only) <;> omega
  · have hlt : i.val < argsU.length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hx; cases hx
    have hx' : argsU[i.val] = x := by rw [List.getElem?_eq_getElem hlt] at hx; cases hx; rfl
    have h120 : argsU.length ≤ 120 := by
      rw [hL]; exact le_trans (specMrsA_len_le _ _ _ _) (by omega)
    obtain ⟨y, hy, hyv⟩ := hrel i (by omega)
    have hg := specMrsA_get regs buffer um len i.val (by omega) (by rw [← hL]; exact hlt)
    have hm : (argsU.map UScalar.bv)[i.val]! = x.bv := by
      rw [getElem!_pos _ i.val (by simpa using hlt)]; simp [hx']
    rw [hV] at hm
    rw [hy]; congr 1
    apply UScalar.eq_of_val_eq
    show y.bv.toNat = x.bv.toNat
    rw [hyv, ← hg, hm]
  · obtain ⟨y, hy, hyv⟩ := hrel i (by omega)
    refine ⟨y, hy, ?_⟩
    rw [fl4GetMr_eqA hks _ hal i.val (by omega), hyv]

end front

end

end Fl4ProofsA64.P3
