/-
P3 (aarch64, A64-P3 Stage-3 integration step 1; Architect's ruling on the `w1` user bytes): **the abstract state at
`w1` with the root task's user words as its byte memory**, and the root IPC buffer as the tracked buffer `Bf`.

S3's `w1SA` keeps `initASt`'s byte memory (`initUnderlyingMemory`, all zero) and does not depend on the concrete user
words `uw` of A64-Boot's `w1M`; `EpStateRel.buf` relates a tracked buffer's words to the spec's bytes. The ruling
parameterises the spec memory by `uw` (the buffer is **not** ruled zero):

* **`withUmA σ um`**: `σ` with its byte memory `um`; **`userBytesA uw`** (byte `a % 8` of the word
  `uw (fl4Ptr (a - a % 8))`, little-endian, as AArch64 `storeWord` lays it out); **`w1SUA … uw`**
  `= {w1SA … with machineState.underlyingMemory := userBytesA uw}`.
* **`loadWordAt_userBytesA`**: at an aligned spec address `q`, l4v's `loadWord` of `userBytesA uw` is `uw (fl4Ptr q)`.
* Congruence under the memory field (none of these reads `underlyingMemory`): **`SpecSameA_withUmA`**
  (hence **`JAtZAX_withUmA`** by `JAtZAX.of_spec`), **`JEntA_withUmA`**, **`SInvXA_withUmA`** (`SInvXA.of_spec`),
  **`SpecVsA_withUmA`** (`SpecVsA.of_same`), **`HwTieA_withUmA`**; **`w1_jEntA_exU`**: `w1_jEntA_ex` at `w1SUA`.
* **The root buffer** **`w1BfA`** `= {(bwv IPb, specPtr (bwv IPb))}`: **`w1_bufRelA`** (`EpStateRel.buf` at `w1M` and
  `w1SUA`: each of the 128 words is `uw` of it, by `w1M_root`'s user-frame arm), **`w1_lookup_rtA`** (FL4's
  `lookup_ipc_buffer` of the root TCB is `bwv IPb`), **`ipcBufOfA_rootA`** (the spec's is `specPtr (bwv IPb)`),
  **`w1_bufCoverA`** (`BufCover` at `w1`: the idle TCBs' buffer caps are null), and the buffer clauses of `EPlaced`
  (**`w1Bf_align`**, **`w1Bf_tcb`**, **`w1Bf_inj`**).

Premises: none. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.JEntW1A
import Fl4ProofsA64.P3.FrameA
import Fl4ProofsA64.P3.EpBufA
import Fl4ProofsA64.P3.UnmapDecJA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Endp

noncomputable section

/-! ## The spec state with a byte memory -/

/-- **`σ` with its byte memory `um`** (module docstring). -/
def withUmA (σ : Fl4SpecA64.State Unit) (um : Fl4SpecA64.Word → Fl4SpecA64.Word8) : Fl4SpecA64.State Unit :=
  { σ with machineState.underlyingMemory := um }

/-- **The user words as bytes** (module docstring): byte `a % 8` of the FL4 word holding spec address `a`. -/
def userBytesA (uw : U64 → U64) (a : Fl4SpecA64.Word) : Fl4SpecA64.Word8 :=
  if UTb ≤ (fl4Ptr a).val ∧ (fl4Ptr a).val < UTb + 1048576 then 0 else
  ((uw (fl4Ptr (a - BitVec.ofNat 64 (a.toNat % 8)))).bv >>> (8 * (a.toNat % 8))).setWidth 8

/-- **The abstract state at `w1` with the user words `uw`** (module docstring; the Architect's ruling). -/
def w1SUA (kb ib : U64) (nc : Nat) (now mt sl : U64) (uw : U64 → U64) : Fl4SpecA64.State Unit :=
  { w1SA kb ib nc now mt sl with machineState.underlyingMemory := userBytesA uw }

theorem w1SUA_eq (kb ib : U64) (nc : Nat) (now mt sl : U64) (uw : U64 → U64) :
    w1SUA kb ib nc now mt sl uw = withUmA (w1SA kb ib nc now mt sl) (userBytesA uw) := rfl

/-- **The free RAM untyped is zero** (ruling 21:51Z item 3, J10 `SpecZeroFreeA` at `w1SUA`): A64-Boot's RAM untyped
`[UTb, UTb + 2^20)` is all free at `w1`. -/
theorem userBytesA_ut (uw : U64 → U64) {a : Fl4SpecA64.Word} (h1 : UTb ≤ (fl4Ptr a).val)
    (h2 : (fl4Ptr a).val < UTb + 1048576) : userBytesA uw a = 0 := by
  unfold userBytesA; rw [if_pos ⟨h1, h2⟩]

theorem fl4Ptr_add_val {q c : Fl4SpecA64.Word} (h : (fl4Ptr q).val + c.toNat < 2 ^ 64) :
    (fl4Ptr (q + c)).val = (fl4Ptr q).val + c.toNat := by
  rw [fl4Ptr_def, fl4Ptr_def] at *
  have e : q + c - pptrShiftA = q - pptrShiftA + c := by abel
  have h' : (q - pptrShiftA).toNat + c.toNat < 2 ^ 64 := h
  change (q + c - pptrShiftA).toNat = (q - pptrShiftA).toNat + c.toNat
  rw [e, BitVec.toNat_add, Nat.mod_eq_of_lt h']

theorem userBytesA_at (uw : U64 → U64) {q c : Fl4SpecA64.Word} (hq : q.toNat % 8 = 0) (hc : c.toNat < 8)
    (hU : (fl4Ptr q).val + 8 ≤ UTb ∨ UTb + 1048576 ≤ (fl4Ptr q).val) (hw : (fl4Ptr q).val + 8 < 2 ^ 64) :
    userBytesA uw (q + c) = ((uw (fl4Ptr q)).bv >>> (8 * c.toNat)).setWidth 8 := by
  have hv := fl4Ptr_add_val (q := q) (c := c) (by omega)
  have h1 : (q + c).toNat % 8 = c.toNat := by
    rw [BitVec.toNat_add]; have := q.isLt; omega
  have h2 : q + c - BitVec.ofNat 64 c.toNat = q := by
    have e : BitVec.ofNat 64 c.toNat = c := by simp
    rw [e, BitVec.add_sub_cancel]
  unfold userBytesA; rw [if_neg (by omega), h1, h2]

/-- **l4v's `loadWord` of the user bytes** (module docstring). -/
theorem loadWordAt_userBytesA (uw : U64 → U64) {q : Fl4SpecA64.Word} (hq : q.toNat % 8 = 0)
    (hU : (fl4Ptr q).val + 8 ≤ UTb ∨ UTb + 1048576 ≤ (fl4Ptr q).val) (hw : (fl4Ptr q).val + 8 < 2 ^ 64) :
    loadWordAt (userBytesA uw) q = (uw (fl4Ptr q)).bv := by
  have key : ∀ i ∈ Fl4SpecA64.intUpto 0 7, userBytesA uw (q + (7 - BitVec.ofInt 64 i)) =
      ((uw (fl4Ptr q)).bv >>> (8 * (7 - BitVec.ofInt 64 i).toNat)).setWidth 8 := by
    intro i hi
    rw [intUpto_07] at hi
    refine userBytesA_at uw hq ?_ hU hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold loadWordAt
  rw [List.map_congr_left key]
  generalize (uw (fl4Ptr q)).bv = v
  rw [intUpto_07]
  have e0 : (7 - BitVec.ofInt 64 (0 : Int)).toNat = 7 := by decide
  have e1 : (7 - BitVec.ofInt 64 (1 : Int)).toNat = 6 := by decide
  have e2 : (7 - BitVec.ofInt 64 (2 : Int)).toNat = 5 := by decide
  have e3 : (7 - BitVec.ofInt 64 (3 : Int)).toNat = 4 := by decide
  have e4 : (7 - BitVec.ofInt 64 (4 : Int)).toNat = 3 := by decide
  have e5 : (7 - BitVec.ofInt 64 (5 : Int)).toNat = 2 := by decide
  have e6 : (7 - BitVec.ofInt 64 (6 : Int)).toNat = 1 := by decide
  have e7 : (7 - BitVec.ofInt 64 (7 : Int)).toNat = 0 := by decide
  simp only [List.map_cons, List.map_nil, e0, e1, e2, e3, e4, e5, e6, e7]
  unfold Fl4SpecA64.wordRcat
  simp only [List.foldl_cons, List.foldl_nil]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

/-! ## Congruence under the byte memory -/

section Cong
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- The byte memory is outside every related object and global (`SpecSameA`). -/
theorem SpecSameA_withUmA (Z : XSetsA) (m : Fl4SpecA64.McState) (σ : Fl4SpecA64.State Unit)
    (um : Fl4SpecA64.Word → Fl4SpecA64.Word8) : SpecSameA Z m σ (withUmA σ um) where
  cur := rfl
  idle := rfl
  csc := rfl
  act := rfl
  time := rfl
  irqS := rfl
  irqN := rfl
  rq := rfl
  rls := rfl
  cons := rfl
  repr := rfl
  dom := rfl
  domT := rfl
  asid := rfl
  vcur := rfl
  domk := DomKeepA.ofKey rfl
  kh _ _ := rfl
  ext _ _ h _ := h
  cdt := rfl
  orig := rfl

theorem JAtZAX_withUmA {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} (J : JAtZAX (L := L) AR Z s a σ m) (um : Fl4SpecA64.Word → Fl4SpecA64.Word8) :
    JAtZAX (L := L) AR Z s a (withUmA σ um) m :=
  JAtZAX.of_spec J (SpecSameA_withUmA Z m σ um)

theorem JEntA_withUmA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (um : Fl4SpecA64.Word → Fl4SpecA64.Word8) :
    JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a (withUmA σ um) m :=
  { J with
    j := JAtZAX_withUmA J.j um
    tabInj := J.tabInj }

end Cong

theorem SInvXA_withUmA {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {n : Nat} (h : SInvXA σ m n)
    (um : Fl4SpecA64.Word → Fl4SpecA64.Word8) : SInvXA (withUmA σ um) m n :=
  SInvXA.of_spec h ⟨fun _ _ _ => Iff.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨h.irqN.node, h.irqN.slot, h.irqN.ref⟩

theorem SpecVsA_withUmA {σ : Fl4SpecA64.State Unit} (h : SpecVsA σ) (um : Fl4SpecA64.Word → Fl4SpecA64.Word8) :
    SpecVsA (withUmA σ um) :=
  SpecVsA.of_same h ⟨rfl, fun _ _ _ => Iff.rfl⟩

theorem HwTieA_withUmA {Z : XSetsA} {s2 : Option HwRootA} {σ : Fl4SpecA64.State Unit} (h : HwTieA Z s2 σ)
    (um : Fl4SpecA64.Word → Fl4SpecA64.Word8) : HwTieA Z s2 (withUmA σ um) :=
  HwTieA.of_spec h rfl rfl rfl (vspaceForAsid_congrA rfl rfl) (fun _ => rfl)

/-- **`w1_jEntA_ex` at `w1SUA`** (module docstring). -/
theorem w1_jEntA_exU {A : Type} (AR : A → HwRootA → Prop) {a : A} (r now mt sl : U64) (uw : U64 → U64)
    (s2 : Option HwRootA) (hAR : AR a bootHwA) :
    JEntA (L := bL) AR (w1ZA 18446603337294938112#u64 18446603338368679936#u64 128) (w1H 18446603337294938112#u64 18446603338368679936#u64 128)
      (w1OS 18446603337294938112#u64 18446603338368679936#u64 128) w1U (w1H 18446603337294938112#u64 18446603338368679936#u64 128).scs
      (Fl4ProofsA64.P2.BootEpB.w1Pp 18446603337294938112#u64 18446603338368679936#u64 128 r now mt sl uw) w1Tb w1Lv
      (18446603338368679936#u64 : U64).val ((18446603338368679936#u64 : U64).val + 128 * 8192)
      (w1S 18446603337294938112#u64 18446603338368679936#u64 128 r now mt sl uw) a
      (w1SUA 18446603337294938112#u64 18446603338368679936#u64 128 now mt sl uw) (w1MA 18446603338368679936#u64 128) ∧
    SInvXA (w1SUA 18446603337294938112#u64 18446603338368679936#u64 128 now mt sl uw) (w1MA 18446603338368679936#u64 128) 128 ∧
    SpecVsA (w1SUA 18446603337294938112#u64 18446603338368679936#u64 128 now mt sl uw) ∧
    HwTieA (w1ZA 18446603337294938112#u64 18446603338368679936#u64 128) s2 (w1SUA 18446603337294938112#u64 18446603338368679936#u64 128 now mt sl uw) := by
  obtain ⟨h1, h2, h3, h4⟩ := w1_jEntA_ex AR r now mt sl uw s2 hAR
  rw [w1SUA_eq]
  exact ⟨JEntA_withUmA h1 _, SInvXA_withUmA h2 _, SpecVsA_withUmA h3 _, HwTieA_withUmA h4 _⟩

/-! ## The root IPC buffer -/

/-- **The tracked buffers at `w1`** (module docstring): the root TCB's IPC buffer. -/
def w1BfA : Set (U64 × Fl4SpecA64.Word) := {(bwv IPb, specPtr (bwv IPb))}

theorem waV {a b : U64} (h : a.val + b.val < 2 ^ 64) : (core.num.U64.wrapping_add a b).val = a.val + b.val := by
  simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega

theorem bufW_valA {b k : U64} (h : b.val + 8 * k.val < 2 ^ 64) : (bufW b k).val = b.val + 8 * k.val := by
  unfold bufW
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  have := k.hBounds
  omega

theorem bufAddr_specPtrA {b k : U64} (h : b.val + 8 * k.val < 2 ^ 64) :
    bufAddr (specPtr b) k.val = specPtr (bufW b k) := by
  apply BitVec.eq_of_toNat_eq
  unfold bufAddr
  rw [BitVec.toNat_add, specPtr_toNat, specPtr_toNat, BitVec.toNat_ofNat, bufW_valA h]
  simp only [Fl4SpecA64.wordSize]
  omega

section Boot
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw

theorem bufW_ipb {k : U64} (hk : k.val < 128) : (bufW (bwv IPb) k).val = IPb + 8 * k.val := by
  rw [bufW_valA (by rw [vIP]; omega), vIP]

/-- The root IPC buffer's words are user words of `w1M`. -/
theorem w1M_ipbA (P : BootLay1 kb ib nc) {k : U64} (hk : k.val < 128) :
    w1M kb ib nc r now mt sl uw (bufW (bwv IPb) k) = uw (bufW (bwv IPb) k) := by
  rw [w1M_root P (o := 401408 + 8 * k.val) (by omega) (by rw [bufW_ipb hk]; omega)]
  unfold rootW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

/-- **`EpStateRel.buf` at `w1`** (module docstring): the root buffer's words against `userBytesA uw`. -/
theorem w1_bufRelA (P : BootLay1 kb ib nc) : ∀ bp ∈ w1BfA, ∀ k : U64, k.val < 128 →
    ((w1S kb ib nc r now mt sl uw).m (bufW bp.1 k)).bv =
      loadWordAt (w1SUA kb ib nc now mt sl uw).machineState.underlyingMemory (bufAddr bp.2 k.val) ∧
      (bufAddr bp.2 k.val).toNat % 8 = 0 := by
  intro bp hbp k hk
  obtain rfl : bp = (bwv IPb, specPtr (bwv IPb)) := hbp
  have hv := bufW_ipb hk
  have ha : bufAddr (specPtr (bwv IPb)) k.val = specPtr (bufW (bwv IPb) k) :=
    bufAddr_specPtrA (by rw [vIP]; omega)
  have hal : (specPtr (bufW (bwv IPb) k)).toNat % 8 = 0 := by rw [specPtr_toNat, hv]; omega
  dsimp only
  rw [ha]
  refine ⟨?_, hal⟩
  rw [w1S_m (a := bufW (bwv IPb) k) (by show (bufW (bwv IPb) k).val % 8 = 0; rw [hv]; omega)]
  show _ = loadWordAt (userBytesA uw) _
  have hU : (fl4Ptr (specPtr (bufW (bwv IPb) k))).val + 8 ≤ UTb ∨
      UTb + 1048576 ≤ (fl4Ptr (specPtr (bufW (bwv IPb) k))).val := by
    rw [fl4Ptr_specPtr, hv]; omega
  have hw : (fl4Ptr (specPtr (bufW (bwv IPb) k))).val + 8 < 2 ^ 64 := by rw [fl4Ptr_specPtr, hv]; omega
  rw [loadWordAt_userBytesA uw hal hU hw, fl4Ptr_specPtr, w1M_ipbA P hk]

/-- **FL4's IPC-buffer lookup of the root TCB at `w1`** (module docstring). -/
theorem w1_lookup_rtA (P : BootLay1 kb ib nc) (b : Bool) :
    msg.lookup_ipc_buffer bst S1 b (bwv RTb) = ok (bwv IPb) := by
  have hm : obj.Tcb.ipc_buffer bst (bwv RTb) S1 = ok (bwv 4198400) := by
    rw [ipc_buffer_word]
    congr 1
    exact (w1_tR P (K := 3512#u64) (by simp)).trans (by simp [rtW])
  have hc : obj.Slot.cap bst (slotAddrA (specPtr (bwv RTb)) (BitVec.ofNat 64 2)) S1 = ok (rtCapA 2) := by
    rw [Fl4ProofsA64.P1.W7.R.ST.capA_eq]
    congr 1
    exact rt_capA P (by decide)
  unfold msg.lookup_ipc_buffer
  have hr2 : rtCapA 2 = .Frame (bwv IPb) .Small 3#u64 false false false 0#u64 (bwv 0) := by simp [rtCapA]
  rw [hm, bind_ok, tcb_slot_bufferA, bind_ok, hc, bind_ok, hr2]
  simp only [capability.FrameSize.bits, capability.VM_READ_WRITE, lift, bind_ok, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨v, hv, hP⟩ := spec_existsA (m := (do
      let i1 ← 1#u64 <<< (12#u64 &&& 63#u64)
      ok (core.num.U64.wrapping_add (bwv IPb) (bwv 4198400 &&& core.num.U64.wrapping_sub i1 1#u64)) : Result U64))
    (P := fun w => w = bwv IPb) (by
      step*
      apply UScalar.eq_of_val_eq
      simp_all [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]
      rw [vIP, BootWit.wv (n := 4198400) (by norm_num)]
      decide)
  first
  | (rw [hv, hP])
  | (simp only [] at hv ⊢; rw [hv, hP])
  | (simp at hv ⊢; done)

/-- **The spec's IPC buffer of the root TCB** (module docstring). -/
theorem ipcBufOfA_rootA (b : Bool) : ipcBufOfA b rootTcbA = some (specPtr (bwv IPb)) := by
  have e : (BitVec.ofNat 64 4198400 &&& Fl4SpecA64.mask (Fl4SpecA64.pageBitsForSize .armSmallPage) :
      Fl4SpecA64.Word) = 0 := by decide
  have hr : Fl4SpecA64.vmReadWrite ⊆ vmRightsOfA 3#u64 := vmRightsOfA_rw rfl
  unfold ipcBufOfA
  simp only [rootTcbA, rtCapA, absCapA, absFrameE, frameSizeOfA, if_neg (show (2 : Nat) ≠ 0 by decide),
    if_neg (show (2 : Nat) ≠ 1 by decide), if_pos rfl, Bool.false_eq_true, ↓reduceIte]
  rw [if_pos (Or.inl hr), e]
  simp

/-- **`BufCover` at `w1`** (module docstring). -/
theorem w1_bufCoverA (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) :
    BufCover bst (w1H kb ib nc).tcbs w1BfA S1 (w1SUA kb ib nc now mt sl uw) := by
  intro t ht x b sb w hk hb hw
  rcases w1T P ht with hi | rfl
  · obtain ⟨c, hc, rfl⟩ := bootT_of hL hi
    obtain ⟨x', hk', hn⟩ := (w1SA_cs (now := now) (mt := mt) (sl := sl) hL hK P).idle c hc
    have hx : x' = x := by
      have e : (w1SA kb ib nc now mt sl).kheap (specPtr (idleTA ib c)) = some (.tcb x) := hk
      rw [hk'] at e; cases e; rfl
    subst hx
    have h2 := hn 2 (by decide)
    rw [tcbCnodeMap_twoA] at h2
    unfold ipcBufOfA at hb
    rw [Option.some.inj h2] at hb
    simp at hb
  · have e : (w1SA kb ib nc now mt sl).kheap (specPtr (bwv RTb)) = some (.tcb x) := hk
    change w1KA kb ib nc now mt sl (specPtr (bwv RTb)) = _ at e
    rw [w1KA_rt] at e
    cases e
    rw [ipcBufOfA_rootA] at hb
    cases hb
    rw [w1_lookup_rtA P] at hw
    have hw' : bwv IPb = w := by simpa using hw
    subst hw'
    refine ⟨rfl, fun e => ?_⟩
    have := congrArg UScalar.val e
    rw [vIP] at this
    simp at this

/-- The root buffer's words are aligned (`EPlaced.balign`). -/
theorem w1Bf_align : ∀ a, BufW w1BfA a → Aligned a := by
  rintro a ⟨bp, hbp, k, hk, rfl⟩
  obtain rfl : bp = (bwv IPb, specPtr (bwv IPb)) := hbp
  show (bufW (bwv IPb) k).val % 8 = 0
  rw [bufW_ipb hk]; omega

/-- The root buffer is off every TCB of `w1` (`EPlaced.bt`). -/
theorem w1Bf_tcb (hL : BootLayA ib nc) (P : BootLay1 kb ib nc) :
    ∀ a, BufW w1BfA a → ∀ t ∈ (w1H kb ib nc).tcbs, a.val < t.val ∨ t.val + 4096 ≤ a.val := by
  rintro a ⟨bp, hbp, k, hk, rfl⟩ t ht
  obtain rfl : bp = (bwv IPb, specPtr (bwv IPb)) := hbp
  rw [bufW_ipb hk]
  rcases w1T P ht with hi | rfl
  · obtain ⟨c, hc, rfl⟩ := bootT_of hL hi
    have := idleTA_val' hL hc; have := P.ibR
    right; omega
  · left; rw [vRT]; omega

/-- Distinct words of the root buffer are distinct on both sides (`EPlaced.binj`). -/
theorem w1Bf_inj : ∀ bp ∈ w1BfA, ∀ bq ∈ w1BfA, ∀ k k' : U64, k.val < 128 → k'.val < 128 →
    (bufW bp.1 k = bufW bq.1 k' ↔ bufAddr bp.2 k.val = bufAddr bq.2 k'.val) := by
  intro bp hbp bq hbq k k' hk hk'
  obtain rfl : bp = (bwv IPb, specPtr (bwv IPb)) := hbp
  obtain rfl : bq = (bwv IPb, specPtr (bwv IPb)) := hbq
  dsimp only
  rw [bufAddr_specPtrA (by rw [vIP]; omega), bufAddr_specPtrA (by rw [vIP]; omega), specPtr_iff]

end Boot

end

end Fl4ProofsA64.P3
