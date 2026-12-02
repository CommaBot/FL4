/-
P3 (aarch64, A64-P3-IPC gen 4): **the IPC-buffer half** of the endpoint leaves — the A64 port of x86's `P3/EpBytes`,
the store half of `P3/EpBufSpec`, the buffer half of `P3/EpMrs` (`setMrs_eq`) and `P3/IpcBuf`'s `lookup_buf_full` /
`BufCover`, so that FrontEndExtraA's decode-site view `BufViewA` follows from `EpStateRel` (`lookup_buf_view`).

* Spec bytes (x86 `EpBytes`, verbatim on `Fl4SpecA64`): `storeMem` (AArch64 `storeWord` on the byte memory),
  `load_store_same`, `load_store_other`.
* Spec stores (x86 `EpBufSpec`): `setUm`, `storeWord_eq`, `storeWordOffs_eq`, `inUserFrame_updK`.
* **`setMrs_eq`** (x86 `EpMrs.setMrs_eq`): l4v `set_mrs rcv (Some p) ms` on a TCB, aligned buffer words in user frames,
  has the one outcome `mrState` (registers `mrRegs`, buffer `mrMem` of `mrPairs`), not failing.
* The spec's buffer lookup: `ipcBufOfA` (l4v AArch64 `lookup_ipc_buffer` as a function of the TCB: slot 2's frame cap,
  **not device** (the AArch64 spec's `frameCap … false` pattern; x86's `ipcBufOf` did not test it, whence x86's
  `IpcBufCapOK.dev`), read-write, or read-only for a sender), **`lookupIpcBuffer_eqA`** (one outcome).
* FL4's lookup: **`lookup_buf_none`**: FL4's `msg::lookup_ipc_buffer` of a TCB of `th` returns 0 whenever the spec finds
  no buffer (from `StateRelA`'s slot 2 and `absCapA`: the same frame / device / rights tests).
* **`BufCover`** (x86 `IpcBuf.BufCover`; ghost placement of `Bf`): for a TCB of `T` whose spec buffer is `sb`, the
  word FL4's lookup returns is tracked with it, `(w, sb) ∈ Bf`, and is nonzero. (x86 derives "nonzero" from
  `IpcBufCapOK`'s `p ≠ 0` and `SlotsValid`'s frame alignment; A64's `CapValidA` / `CapWfA` carry neither, so it is
  part of the placement; see the handoff.)
* **`lookup_buf_full`** (x86 `lookup_buf_full`): FL4's word is 0 exactly when the spec finds no buffer, and is tracked
  with the spec's buffer otherwise; **`lookup_buf_view`**: hence `BufViewA` (FrontEndExtraA's decode-site view) at
  FL4's lookup and the spec's (`EpStateRel.bufView`, `bufViewA_none`).

Hypotheses: `StateRelA`, `th t = some .tcb`, `t ∈ T`, `BufCover` (placement), `BufNativeA`, alignment / `inUserFrame` of the stored
words (case hypotheses of `setMrs_eq`, as x86). No named premise.
-/
import Fl4ProofsA64.P3.EpMrsA
import Mathlib.Tactic.IntervalCases
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp

noncomputable section

/-! ## The bytes (x86 `EpBytes`) -/

section Bytes
open Fl4SpecA64

/-- The byte memory after AArch64 `storeWord p w`. -/
def storeMem (um : Word → Word8) (p w : Word) : Word → Word8 :=
  (intUpto 0 7).foldl
    (fun m i => Function.update m (p + BitVec.ofInt 64 i) ((wordRsplit w : List Word8).getD (7 - i.toNat) 0)) um

theorem intUpto_07 : intUpto 0 7 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide

theorem wordRsplit_eq (w : Word) : (wordRsplit w : List Word8) =
    [(w >>> 56).setWidth 8, (w >>> 48).setWidth 8, (w >>> 40).setWidth 8, (w >>> 32).setWidth 8,
     (w >>> 24).setWidth 8, (w >>> 16).setWidth 8, (w >>> 8).setWidth 8, (w >>> 0).setWidth 8] := by
  unfold wordRsplit
  rw [show (64 + 8 - 1) / 8 = 8 from rfl, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  rfl

theorem load_store_same (um : Word → Word8) (p w : Word) : loadWordAt (storeMem um p w) p = w := by
  unfold storeMem loadWordAt
  rw [intUpto_07, wordRsplit_eq]
  simp (config := { decide := true }) only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil,
    Function.update_apply, add_right_inj, ↓reduceIte]
  simp only [Int.reduceToNat, Nat.reduceSub, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some]
  unfold wordRcat
  simp only [List.foldl_cons, List.foldl_nil]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem addr_ne {p q x y : Word} (hp : p.toNat % 8 = 0) (hq : q.toNat % 8 = 0) (hne : q ≠ p)
    (hx : x.toNat < 8) (hy : y.toNat < 8) : q + x ≠ p + y := by
  intro e
  have h := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, BitVec.toNat_add] at h
  have h1 := p.isLt; have h2 := q.isLt
  have h3 : q.toNat + x.toNat < 2 ^ 64 := by omega
  have h4 : p.toNat + y.toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4] at h
  exact hne (BitVec.eq_of_toNat_eq (by omega))

theorem storeMem_other (um : Word → Word8) (p w a : Word) (h : ∀ y : Word, y.toNat < 8 → a ≠ p + y) :
    storeMem um p w a = um a := by
  unfold storeMem
  rw [intUpto_07]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [Function.update_of_ne (h _ (by decide)), Function.update_of_ne (h _ (by decide)),
    Function.update_of_ne (h _ (by decide)), Function.update_of_ne (h _ (by decide)),
    Function.update_of_ne (h _ (by decide)), Function.update_of_ne (h _ (by decide)),
    Function.update_of_ne (h _ (by decide)), Function.update_of_ne (h _ (by decide))]

theorem load_store_other (um : Word → Word8) {p q : Word} (w : Word) (hp : p.toNat % 8 = 0) (hq : q.toNat % 8 = 0)
    (hne : q ≠ p) : loadWordAt (storeMem um p w) q = loadWordAt um q := by
  unfold loadWordAt
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [intUpto_07] at hi
  refine storeMem_other um p w _ fun y hy => addr_ne hp hq hne ?_ hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Bytes

/-! ## The spec's stores (x86 `EpBufSpec`) and `set_mrs` (x86 `EpMrs`) -/

section Stores
open Fl4SpecA64 Fl4ProofsA64.P3.Notif

/-- The state with user memory `um`. -/
def setUm (σ : State Unit) (um : Word → Word8) : State Unit :=
  { σ with machineState := { σ.machineState with underlyingMemory := um } }

theorem storeWord_eq (ms : MachineState) (a w : Word) (h : a.toNat % 8 = 0) :
    storeWord a w ms = ({((), { ms with underlyingMemory := storeMem ms.underlyingMemory a w })}, False) := by
  unfold storeWord
  rw [nd_bind_one (assert_trueA (aligned_maskA h) ms)]
  rfl

theorem storeWordOffs_eq (σ : State Unit) (p : ObjRef) (x : Nat) (v : Word) (h : (bufAddr p x).toNat % 8 = 0)
    (hu : inUserFrame (bufAddr p x) σ) :
    storeWordOffs (Z := Unit) p x v σ = ({((), setUm σ (storeMem σ.machineState.underlyingMemory (bufAddr p x) v))},
      False) := by
  unfold storeWordOffs doMachineOp
  unfold bufAddr at h hu ⊢
  rw [nd_bind_one (show (Fl4Spec.NonDet.get : Fl4Spec.NonDet (State Unit) (State Unit)) σ = ({(σ, σ)}, False) from rfl),
    nd_bind_one (assert_trueA hu σ), nd_gets_bind, storeWord_eq _ _ _ h, nd_bind_one (selectF_oneA _ σ)]
  dsimp only
  rw [nd_bind_one (show Fl4Spec.NonDet.modify (fun state : State Unit => _) σ = _ from rfl)]
  rfl

/-- A user frame stays one when a kernel object is replaced by one of the same kind (here: anything that is not a
data page). -/
theorem inUserFrame_updK {σ : State Unit} {p : ObjRef} {o o' : KernelObject} (hk : σ.kheap p = some o)
    (ho : ∀ sz, o ≠ .archObj (.dataPage false sz)) (a : Word) (h : inUserFrame a σ) : inUserFrame a (updK σ p o') := by
  obtain ⟨sz, hsz⟩ := h
  refine ⟨sz, ?_⟩
  have hne : (a &&& ~~~(mask (pageBitsForSize sz))) ≠ p := by
    intro e; rw [e, hk] at hsz; cases hsz; exact ho sz rfl
  simp [updK, hne, hsz]

/-- User memory after storing `ps` into the buffer at `p`. -/
def mrMem (um : Word → Word8) (p : Word) : List (Nat × Word) → (Word → Word8)
  | [] => um
  | (x, v) :: ps => mrMem (storeMem um (bufAddr p x) v) p ps

/-- The state after `set_mrs rcv (Some p) ms`. -/
def mrState (σ : State Unit) (rcv : ObjRef) (x : Tcb) (p : ObjRef) (ms : List Word) : State Unit :=
  setUm (updK σ rcv (.tcb (withRegs x (mrRegs x.tcbArch.tcbContext.userRegs ms))))
    (mrMem σ.machineState.underlyingMemory p (mrPairs ms))

theorem mrMem_snoc (um : Word → Word8) (p : Word) :
    ∀ (ps : List (Nat × Word)) (x : Nat) (v : Word), mrMem um p (ps ++ [(x, v)]) = storeMem (mrMem um p ps) (bufAddr p x) v
  | [], x, v => rfl
  | (y, w) :: ps, x, v => mrMem_snoc _ p ps x v

theorem zipWithMx_store (p : ObjRef) : ∀ (xs : List Nat) (ys : List Word) (σ : State Unit),
    (∀ q ∈ xs.zip ys, (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ) →
    Fl4Spec.NonDet.zipWithMx (fun x v => storeWordOffs (Z := Unit) p x v) xs ys σ =
      ({((), setUm σ (mrMem σ.machineState.underlyingMemory p (xs.zip ys)))}, False)
  | [], _, σ, _ => by
    show (pure () : Fl4Spec.NonDet (State Unit) Unit) σ = _
    rw [nd_pure_apply']; rfl
  | _ :: _, [], σ, _ => by
    show (pure () : Fl4Spec.NonDet (State Unit) Unit) σ = _
    rw [nd_pure_apply']; rfl
  | x :: xs, y :: ys, σ, h => by
    obtain ⟨h1, h2⟩ := h (x, y) (by simp)
    unfold Fl4Spec.NonDet.zipWithMx
    rw [nd_bind_one' (storeWordOffs_eq σ p x y h1 h2)]
    rw [zipWithMx_store p xs ys _ fun q hq => by
      obtain ⟨g1, g2⟩ := h q (by simp [hq]); exact ⟨g1, g2⟩]
    rfl

/-- **`set_mrs` with an IPC buffer** (x86 `setMrs_eq`): one outcome, no failure. -/
theorem setMrs_eq {σ : State Unit} {rcv : ObjRef} {x : Tcb} (hk : σ.kheap rcv = some (.tcb x)) (p : ObjRef)
    (ms : List Word) (hal : ∀ q ∈ mrPairs ms, (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ) :
    setMrs (Z := Unit) rcv (some p) ms σ = ({(natToLen (min ms.length msgMaxLength), mrState σ rcv x p ms)}, False) := by
  unfold setMrs
  rw [nd_bind_one (getTcb_eq hk), nd_pure_bind', nd_pure_bind']
  erw [nd_bind_one (setObject_eq (o' := .tcb (withRegs x (mrRegs x.tcbArch.tcbContext.userRegs ms))) hk rfl)]
  rw [nd_pure_bind']
  dsimp only
  rw [nd_bind_one (zipWithMx_store p _ _ _ (fun q hq => by
    obtain ⟨g1, g2⟩ := hal q hq
    exact ⟨g1, inUserFrame_updK hk (fun _ h => by cases h) _ g2⟩))]
  rfl

end Stores

/-! ## The buffer lookup (x86 `IpcBuf`) -/

section SpecLookup
open Fl4SpecA64 Fl4ProofsA64.P3.Notif Classical

/-- **The spec's IPC buffer of a TCB** (l4v AArch64 `lookup_ipc_buffer`, as a function of the TCB: slot 2). -/
def ipcBufOfA (b : Bool) (x : Tcb) : Option ObjRef :=
  match x.tcbIpcframe with
  | .archObjectCap (.frameCap p R vms false _) =>
      if vmReadWrite ⊆ R ∨ vmReadOnly ⊆ R ∧ ¬b = true then some (p + (x.tcbIpcBuffer &&& mask (pageBitsForSize vms)))
      else none
  | _ => none

theorem tcbCnodeMap_twoA (x : Tcb) : tcbCnodeMap x (tcbCnodeIndex 2) = some x.tcbIpcframe := by
  simp [tcbCnodeMap, tcbIdx_eq, tcbStage2Slot, tcbHighVSpaceSlot]

/-- `get_cap` of a TCB slot, one outcome. -/
theorem getCap_tcb_eqA {σ : State Unit} {t : ObjRef} {x : Tcb} {idx : List Bool} {c : Cap}
    (hk : σ.kheap t = some (.tcb x)) (hc : tcbCnodeMap x idx = some c) :
    getCap (Z := Unit) (t, idx) σ = ({(c, σ)}, False) := by
  unfold getCap
  dsimp only
  rw [nd_bind_one (getObject_eq hk)]
  dsimp only
  erw [nd_pure_bind']
  show Fl4Spec.NonDet.assertOpt (tcbCnodeMap x idx) σ = _
  rw [hc]; rfl

/-- **l4v `lookup_ipc_buffer` has one outcome**, `ipcBufOfA`. -/
theorem lookupIpcBuffer_eqA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (b : Bool) :
    lookupIpcBuffer (Z := Unit) b t σ = ({(ipcBufOfA b x, σ)}, False) := by
  unfold lookupIpcBuffer
  rw [nd_bind_one (threadGet_eq _ hk), nd_pure_bind', nd_bind_one (getCap_tcb_eqA hk (tcbCnodeMap_twoA x))]
  unfold ipcBufOfA
  cases hc : x.tcbIpcframe <;> try rfl
  rename_i a
  cases a <;> try rfl
  rename_i p R vms d md
  cases d <;> try rfl
  dsimp only
  split_ifs <;> rfl

end SpecLookup

section Lookup
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Classical
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem tcb_slot_bufferA (t : U64) :
    obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok (slotAddrA (specPtr t) (BitVec.ofNat 64 2)) := by
  rw [slotAddrA_sp]
  unfold obj.Tcb.slot
  simp only [lift, bind_ok]
  congr 1
  rw [UScalar.eq_equiv_bv_eq]
  simp [layout.cte.SIZE, layout.tcb.SLOT_BUFFER]

theorem ipc_buffer_okA (s : S) (t : U64) : obj.Tcb.ipc_buffer st t s ⦃ _ => True ⦄ := by
  unfold obj.Tcb.ipc_buffer layout.tcb.IPC_BUFFER; step*

theorem frame_off_okA (sz : capability.FrameSize) (p w : U64) :
    (do
      let bits ← capability.FrameSize.bits sz
      let i ← lift (bits &&& 63#u64)
      let i1 ← 1#u64 <<< i
      let i2 ← lift (core.num.U64.wrapping_sub i1 1#u64)
      let i3 ← lift (w &&& i2)
      ok (core.num.U64.wrapping_add p i3)) ⦃ _ => True ⦄ := by
  cases sz <;> simp only [capability.FrameSize.bits, bind_ok] <;> step*

theorem vmRightsOfA_ro {r : U64} (h : r.val = 2 ∨ r.val = 3) : Fl4SpecA64.vmReadOnly ⊆ vmRightsOfA r := by
  unfold vmRightsOfA Fl4SpecA64.vmReadOnly Fl4SpecA64.vmReadWrite
  rcases h with h | h <;> simp [h, Set.subset_def]

theorem vmRightsOfA_rw {r : U64} (h : r.val = 3) : Fl4SpecA64.vmReadWrite ⊆ vmRightsOfA r := by
  unfold vmRightsOfA; simp [h]

/-- A TCB's IPC-buffer frame cap is native. FL4 clears `is_ept` when deriving the cap for this slot. -/
def BufNativeA (T : Set U64) (mem : U64 → U64) : Prop :=
  ∀ t ∈ T, match capAtA mem (slotAddrA (specPtr t) (BitVec.ofNat 64 2)) with
    | .Frame _ _ _ _ _ ept _ _ => ept = false
    | _ => True

theorem bufSlot_eqA (t : U64) : slotAddrA (specPtr t) (BitVec.ofNat 64 2) = sbWordA t := by
  have h := tcb_slot_bufferA t
  have h' : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok (sbWordA t) := by
    simp [obj.Tcb.slot, lift, sbWordA]
  exact ok_inj_ff (h.symm.trans h')

/-- Keeping the two cap words of slot 2 keeps its native-frame invariant. -/
theorem BufNativeA.frame {T : Set U64} {mem mem' : U64 → U64} (h : BufNativeA T mem)
    (hcap : ∀ t ∈ T, mem' (sbWordA t) = mem (sbWordA t) ∧
      mem' (core.num.U64.wrapping_add (sbWordA t) 8#u64) =
        mem (core.num.U64.wrapping_add (sbWordA t) 8#u64)) :
    BufNativeA T mem' := by
  intro t ht
  obtain ⟨h0, h8⟩ := hcap t ht
  have hn := h t ht
  rw [bufSlot_eqA] at hn ⊢
  unfold capAtA at hn ⊢
  rw [h0, h8]
  exact hn

/-- **FL4's buffer word is 0 when the spec finds no buffer** (the frame / device / rights tests of both lookups agree
through `absCapA`). -/
theorem lookup_buf_none {th : TypedHeapA} {T : Set U64} (s : S) (σ : Fl4SpecA64.State Unit) (hR : StateRelA th (L.mem s) σ)
    (hNative : BufNativeA T (L.mem s)) {t : U64} (ht : th t = some .tcb) (htT : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) (b : Bool) :
    msg.lookup_ipc_buffer st s b t ⦃ w => ipcBufOfA b x = none → w = 0#u64 ⦄ := by
  obtain ⟨x', hk', hs⟩ := hR.tcb t ht
  rw [hk] at hk'; cases hk'
  obtain ⟨ac, hac, hca⟩ := hs 2 (by decide)
  rw [tcbCnodeMap_twoA] at hac
  cases hac
  obtain ⟨-, hab⟩ := hca
  unfold msg.lookup_ipc_buffer
  refine WP.spec_bind (ipc_buffer_okA s t) fun wv _ => ?_
  rw [tcb_slot_bufferA, bind_ok, Fl4ProofsA64.P1.W7.R.ST.capA_eq, bind_ok]
  have hz : (ok 0#u64 : Result U64) ⦃ w => ipcBufOfA b x = none → w = 0#u64 ⦄ := by
    rw [WP.spec_ok]; exact fun _ => rfl
  have hsm : ∀ sz p, ipcBufOfA b x ≠ none → (do
      let bits ← capability.FrameSize.bits sz
      let i ← lift (bits &&& 63#u64)
      let i1 ← 1#u64 <<< i
      let i2 ← lift (core.num.U64.wrapping_sub i1 1#u64)
      let i3 ← lift (wv &&& i2)
      ok (core.num.U64.wrapping_add p i3)) ⦃ w => ipcBufOfA b x = none → w = 0#u64 ⦄ :=
    fun sz p hn => WP.spec_mono (frame_off_okA sz p wv) fun _ _ h => absurd h hn
  replace hab : absCapA (Fl4ProofsA64.P1.W7.R.ST.capA st s (slotAddrA (specPtr t) (BitVec.ofNat 64 2))) =
    x.tcbIpcframe := hab
  have hNativeT := hNative t htT
  rw [capAtA_eq] at hNativeT
  generalize Fl4ProofsA64.P1.W7.R.ST.capA st s (slotAddrA (specPtr t) (BitVec.ofNat 64 2)) = c at hab hNativeT ⊢
  cases c with
  | Frame p sz r dev m ept asid va =>
    have hept : ept = false := hNativeT
    subst ept
    simp only [absCapA, absFrameE, Bool.false_eq_true, ↓reduceIte] at hab
    cases dev with
    | true => simp only [↓reduceIte]; exact hz
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsp : ipcBufOfA b x = if Fl4SpecA64.vmReadWrite ⊆ vmRightsOfA r ∨
          Fl4SpecA64.vmReadOnly ⊆ vmRightsOfA r ∧ ¬ b = true then some (specPtr p + (x.tcbIpcBuffer &&&
            Fl4SpecA64.mask (Fl4SpecA64.pageBitsForSize (frameSizeOfA sz)))) else none := by
        unfold ipcBufOfA; rw [← hab]
      by_cases h3 : r = capability.VM_READ_WRITE
      · rw [if_pos h3]
        have hr3 : r.val = 3 := by rw [h3]; unfold capability.VM_READ_WRITE; rfl
        exact hsm sz p (by rw [hsp, if_pos (Or.inl (vmRightsOfA_rw hr3))]; simp)
      · rw [if_neg h3]
        cases b with
        | true => simp only [↓reduceIte]; exact hz
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : r = capability.VM_READ_ONLY
          · rw [if_pos h2]
            have hr2 : r.val = 2 := by rw [h2]; unfold capability.VM_READ_ONLY; rfl
            exact hsm sz p (by rw [hsp, if_pos (Or.inr ⟨vmRightsOfA_ro (Or.inl hr2), by simp⟩)]; simp)
          · rw [if_neg h2]; exact hz
  | _ => exact hz

end Lookup

section Cover
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **The tracked buffers cover the IPC buffers** (x86 `IpcBuf.BufCover`; a ghost-set placement fact of `Bf`, as
`EPlaced`): for a TCB of `T` whose spec buffer (for `b`) is `sb`, the word FL4's lookup returns is tracked with it and
is not 0. -/
def BufCover (T : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (s : S) (σ : Fl4SpecA64.State Unit) : Prop :=
  ∀ t ∈ T, ∀ x b sb w, σ.kheap (specPtr t) = some (.tcb x) → ipcBufOfA b x = some sb →
    msg.lookup_ipc_buffer st s b t = ok w → (w, sb) ∈ Bf ∧ w ≠ 0#u64

variable {st}

/-- **`lookup_buf_full`** (x86's): FL4's buffer word is 0 exactly when the spec finds no buffer, and otherwise tracked
with the spec's buffer. -/
theorem lookup_buf_full {th : TypedHeapA} {T : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : StateRelA th (L.mem s) σ) {t : U64} (ht : th t = some .tcb) (htT : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) (hC : BufCover st T Bf s σ) (hNative : BufNativeA T (L.mem s)) (b : Bool) :
    msg.lookup_ipc_buffer st s b t ⦃ w => (w = 0#u64 ↔ ipcBufOfA b x = none) ∧
      ∀ sb, ipcBufOfA b x = some sb → (w, sb) ∈ Bf ⦄ := by
  obtain ⟨w, hw, hP⟩ := spec_existsA (lookup_buf_none s σ hR hNative ht htT hk b)
  rw [hw, WP.spec_ok]
  cases ho : ipcBufOfA b x with
  | none => exact ⟨⟨fun _ => rfl, fun _ => hP ho⟩, fun _ h => by cases h⟩
  | some sb =>
    obtain ⟨hm, h0⟩ := hC t htT x b sb w hk ho hw
    exact ⟨⟨fun e => absurd e h0, fun e => by cases e⟩, fun sb' e => by cases e; exact hm⟩

/-- **`BufViewA` from the endpoint relation** (FrontEndExtraA's decode-site view, gen 2 open item): at FL4's lookup
of a TCB of `T` and the spec's (`lookupIpcBuffer_eqA`). -/
theorem lookup_buf_view {th : TypedHeapA} {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : StateRelA th (L.mem s) σ) (hE : EpStateRel T E R Bf (L.mem s) σ) {t : U64}
    (ht : th t = some .tcb) (htT : t ∈ T) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hC : BufCover st T Bf s σ) (hNative : BufNativeA T (L.mem s)) (b : Bool) :
    msg.lookup_ipc_buffer st s b t ⦃ w => BufViewA (L.mem s) σ.machineState.underlyingMemory w (ipcBufOfA b x) ⦄ := by
  refine WP.spec_mono (lookup_buf_full s σ hR ht htT hk hC hNative b) fun w ⟨hz, hm⟩ => ?_
  cases ho : ipcBufOfA b x with
  | none => rw [hz.2 ho]; exact bufViewA_none _ _
  | some sb => exact hE.bufView (hm sb ho) (fun e => by have := hz.1 e; rw [ho] at this; cases this)

end Cover

end

end Fl4ProofsA64.P3.Endp
