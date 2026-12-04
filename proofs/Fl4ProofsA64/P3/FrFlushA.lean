/-
P3 (aarch64, A64-P3 S3 gen 34, ruling 02:48Z item 1): **the frame cache-maintenance labels and the frame top with
them** — FL4's `decode_page_flush` (`crates/fl4-core/src/arch/aarch64/vspace.rs` 884–921, and `ept.rs` 338–368
`ept::flush_frame` for a Stage-2 frame) against the spec's decoders the dispatcher `fl4ArchDecodeInvocation` picks at
the frame cache labels (`Fl4SpecA64/Ext/Invocation`): a plain frame whose ASID names no root or a Stage-1 root,
FL4's EL1 `decodeFl4FrInvFlush` (`Ext/VSpace` item 3); a plain frame whose ASID names an FL4 root,
`decodeExtPageFlushAt .high`; a Stage-2 frame, `decodeExtPageFlushAt .stage2` (`Ext/Stage2`). The outcome is
`P3/VsTopPtA`'s `VsTopPostA`. The x86 counterpart is `XTopJointVsMap`'s frame top (x86 has no frame cache labels; the
shape is gen 33's `P3/VsFlushA`).

* **The labels**: **`labNA_frFlA`** (FL4's 51..54 are l4v's page flush labels, `Invalidate_Data` exactly 52),
  **`is_inv_frA`**, **`decode_frame_flA`** (`decode_frame` at 51..54 is `decode_page_flush`).
* **FL4's front** (**`flTailF`**: `decode_page_flush` after the checks, verbatim; **`page_flush_frontA`**: the length,
  ASID 0, `end <= start` and page-size checks for any postcondition), **`frame_root_s1A`** / **`_hiA`** / **`_s2A`** /
  **`_errA`** (FL4's `frame_root` by the raw entry's tag), **`ept_find_errE`**.
* **The spec's decoders**: the dispatcher's arms **`dec_frFlS1A`** / **`dec_frFlHiA`** / **`dec_frFlS2A`**; the runs of
  `decodeFl4FrInvFlush` (**`frFl_truncA`** / **`_illA`** / **`_leA`** / **`_szA`** / **`_bodyA`** to the tail
  **`frFlTailA`**, **`frFlTail_errA`** / **`_okA`**, the frame tail `fl4FrFlushFrame`'s **`frFF_noneA`** / **`_misA`** /
  **`_rightsA`** / **`_okA`**) and of `decodeExtPageFlushAt` (**`exFl_*A`**, the tail **`exFlTailA`** with its
  descriptor part **`exFFA`**); **`run_liftME_congrA`**.
* **The front adapters**: **`frontS1A`**, **`frontExA`** (FL4's front against each decoder's).
* **The mapping checks**: **`mapped_entry_s1A`** (FL4's `mapped_entry` in l4v's tables against `lookupFramePte` and
  `fl4FrFlushFrame`'s check), **`extMatchE`** (`extMappedEntry` from a related lookup position, FL4's three checks),
  **`mapped_entry_hiE`** (from a window root: below level-0 index 256 the walk stops, `ExtVsRelA.wlo`; at 511 the
  window's walk), the rights at a related slot (**`rightsHiE`**, **`rightsS2E`**, **`s2_rights_ofE`**).
* **The performs**: **`perfPgFl_memA`** (l4v's `pageFlush`), **`perfExtFl_memA`** (the Ext `.flush`).
* **The arms**: **`fl_s1JA`** (no root / a Stage-1 root: `frame_root`'s Stage-1 branch, `mapped_entry` against
  `lookupFramePte`, the EL1 rights check, the restart, `ArchKeepsA.cacheOp`, l4v's `perform_flush`), **`fl_hiJA`** (a
  high window: `frame_root`'s `ROOT_HIGH` branch, the window walk), **`fl_hiS2JA`** (a plain frame on a Stage-2 ASID:
  `frame_root` `InvalidRoot` against `findExtRoot .high`), **`fl_s2JA`** (a Stage-2 frame: `ept::flush_frame` against
  `decodeExtPageFlushAt .stage2`; a device frame restarts with nothing to flush, the spec's `vspaceNothing`).
* **`fr_flushJA`**: FL4's `decode_page_flush` against the dispatcher at 51..54, every frame cap.
* **`decInv_frame_jA`** (moved from `P3/VsTopFrA`): the frame top, now with the cache labels.

**The unmapped frame's ASID** (ruling 02:48Z F4): FL4's `decode_page_flush` reads only `f.asid`; `CapWfA`'s frame
arm now carries `mapped = false → asid = 0` (`P3/CapRelA`), so an ASID-0 test is the spec's unmapped test.

Named premises: `ArchKeepsA` [P], `S2IpaE` [P] (as the map / unmap tops). Decode-site hypotheses (standing):
`RsSiteA`, the front end's `hlen` / `hargs`, `TabOffA`, `ExtTabOffA`, `FrPlA`, `NoExtXA`. **Changed statement**:
`decInv_frame_jA`'s case selector `hLbl` narrows to the labels 55..57 (`lbl.val ≤ 54 ∨ 57 < lbl.val`; was
`lbl.val ≤ 50 ∨ 57 < lbl.val`); module `VsTopFrA` → `FrFlushA`. No new named premise.
-/
import Fl4ProofsA64.P3.ExtMapFrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The labels -/

section lbl
open Fl4SpecA64

set_option maxRecDepth 8000 in
/-- FL4's frame cache labels 51..54: l4v's page flush labels, `Invalidate_Data` exactly at 52, neither FL4-Ext frame
label. -/
theorem labNA_frFlA : ∀ n, 51 ≤ n → n ≤ 54 →
    isPageFlushLabel (specInvA (labNA n)) = true ∧
    (labelToFlushType (specLabelWord (labNA n)) = .invalidate ↔ n = 52) ∧
    labNA n ≠ .ext .armPageDeriveSubframe ∧ labNA n ≠ .ext .armPageTestAndClearAccessed := by
  intro n h1 h2
  unfold labelToFlushType
  rw [invType_specA]
  interval_cases n <;> decide

end lbl

section fl4lbl
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {s : S} {a : A}

theorem is_inv_frA {lbl : U64} (hl : 51 ≤ lbl.val ∧ lbl.val ≤ 54) :
    vspace.is_invalidate lbl = ok (decide (lbl.val = 52)) := by
  have v52 : fl4_abi.label.ARMPageInvalidate_Data.val = 52 := by simp [fl4_abi.label.ARMPageInvalidate_Data]
  have v43 : fl4_abi.label.ARMVSpaceInvalidate_Data.val = 43 := by simp [fl4_abi.label.ARMVSpaceInvalidate_Data]
  unfold vspace.is_invalidate
  by_cases h : lbl.val = 52
  · rw [if_pos (UScalar.eq_of_val_eq (by rw [h, v52])), decide_eq_true h]
  · rw [if_neg (fun e => h (by rw [e, v52])), decide_eq_false h]
    congr 1
    exact decide_eq_false (fun e => by rw [e, v43] at hl; omega)

/-- FL4's `decode_frame` at a frame cache label is `decode_page_flush`. -/
theorem decode_frame_flA (ar : machine.Arch A) (lbl length : U64) (slot : obj.Slot) (fp rt asid va : U64)
    (sz : capability.FrameSize) (d mp e call : Bool) (buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (h : 51 ≤ lbl.val ∧ lbl.val ≤ 54) :
    vspace.decode_frame st ar s a lbl length slot (.Frame fp sz rt d mp e asid va) call buf ex =
      vspace.decode_page_flush st ar s a lbl length
        { ptr := fp, size := sz, rights := rt, is_device := d, mapped := mp, is_ept := e, asid := asid, vaddr := va }
        buf := by
  have v49 : fl4_abi.label.ARMPageMap.val = 49 := by simp [fl4_abi.label.ARMPageMap]
  have v50 : fl4_abi.label.ARMPageUnmap.val = 50 := by simp [fl4_abi.label.ARMPageUnmap]
  have v51 : fl4_abi.label.ARMPageClean_Data.val = 51 := by simp [fl4_abi.label.ARMPageClean_Data]
  have v52 : fl4_abi.label.ARMPageInvalidate_Data.val = 52 := by simp [fl4_abi.label.ARMPageInvalidate_Data]
  have v53 : fl4_abi.label.ARMPageCleanInvalidate_Data.val = 53 := by
    simp [fl4_abi.label.ARMPageCleanInvalidate_Data]
  have v54 : fl4_abi.label.ARMPageUnify_Instruction.val = 54 := by simp [fl4_abi.label.ARMPageUnify_Instruction]
  have h49 : lbl ≠ fl4_abi.label.ARMPageMap := fun e => by rw [e, v49] at h; omega
  have h50 : lbl ≠ fl4_abi.label.ARMPageUnmap := fun e => by rw [e, v50] at h; omega
  have hc : vspace.is_cache_label lbl = ok true := by
    unfold vspace.is_cache_label
    by_cases e1 : lbl = fl4_abi.label.ARMPageClean_Data
    · rw [if_pos e1]
    rw [if_neg e1]
    by_cases e2 : lbl = fl4_abi.label.ARMPageInvalidate_Data
    · rw [if_pos e2]
    rw [if_neg e2]
    by_cases e3 : lbl = fl4_abi.label.ARMPageCleanInvalidate_Data
    · rw [if_pos e3]
    rw [if_neg e3]
    have n1 : lbl.val ≠ 51 := fun x => e1 (UScalar.eq_of_val_eq (by rw [x, v51]))
    have n2 : lbl.val ≠ 52 := fun x => e2 (UScalar.eq_of_val_eq (by rw [x, v52]))
    have n3 : lbl.val ≠ 53 := fun x => e3 (UScalar.eq_of_val_eq (by rw [x, v53]))
    have e4 : lbl = fl4_abi.label.ARMPageUnify_Instruction := UScalar.eq_of_val_eq (by rw [v54]; omega)
    congr 1
    exact decide_eq_true e4
  unfold vspace.decode_frame vspace.as_frame
  simp only [cur_thread_ok, bind_ok, h49, h50, hc, ↓reduceIte]

end fl4lbl

/-! ## FL4's front -/

section front
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {s : S} {a : A}

/-- FL4's frame view of a `Cap::Frame` (`as_frame`). -/
abbrev frCapA (fp : U64) (sz : capability.FrameSize) (rt : U64) (dev mp e : Bool) (asid va : U64) : vspace.FrameCap :=
  { ptr := fp, size := sz, rights := rt, is_device := dev, mapped := mp, is_ept := e, asid := asid, vaddr := va }

/-- **`decode_page_flush` after its checks** (Funs `vspace.decode_page_flush`, verbatim; module docstring). -/
def flTailF (st : machine.Store S) (ar : machine.Arch A) (s : S) (a : A) (lbl : U64) (f : vspace.FrameCap)
    (ct start «end» : U64) : Result ((core.result.Result Unit error.Exc) × S × A) :=
  if f.is_ept
  then do
    let i2 ← vspace.page_cache_op lbl
    let b ← vspace.is_invalidate lbl
    ept.flush_frame st ar s a i2 b f.asid f.vaddr f.ptr f.size f.is_device start «end»
  else do
    let r ← vspace.frame_root st s f.asid
    match r with
    | core.result.Result.Ok r1 =>
      let (root, cache_root) := r1
      let o ← vspace.mapped_entry st s f root
      match o with
      | none => let r2 ← error.invalid_cap Unit 0#u64
                ok (r2, s, a)
      | some x =>
        let b ← vspace.is_invalidate lbl
        if b
        then
          let i2 ← st.read s x.slot
          let i3 ← vspace.rights_of i2
          if i3 != capability.VM_READ_WRITE
          then let r2 ← error.illegal Unit
               ok (r2, s, a)
          else
            let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
            let i4 ← layout.paddr f.ptr
            let pstart ← lift (core.num.U64.wrapping_add i4 start)
            let i5 ← vspace.page_cache_op lbl
            let i6 ← lift (core.num.U64.wrapping_add f.vaddr start)
            let i7 ← «end» - start
            let a1 ← ar.cache_op a i5 cache_root f.asid i6 i7 pstart
            ok (core.result.Result.Ok (), s1, a1)
        else
          let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
          let i2 ← layout.paddr f.ptr
          let pstart ← lift (core.num.U64.wrapping_add i2 start)
          let i3 ← vspace.page_cache_op lbl
          let i4 ← lift (core.num.U64.wrapping_add f.vaddr start)
          let i5 ← «end» - start
          let a1 ← ar.cache_op a i3 cache_root f.asid i4 i5 pstart
          ok (core.result.Result.Ok (), s1, a1)
    | core.result.Result.Err lf =>
      ok (core.result.Result.Err (error.Exc.Sys (error.SysError.FailedLookup false lf)), s, a)

theorem one_shl_valA {k : U64} (hk : k.val < 64) : (⟨(1#u64 : U64).bv <<< k.val⟩ : U64).val = 2 ^ k.val := by
  have hp : 2 ^ k.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  show ((1#u64 : U64).bv <<< k.val).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  show 1 * 2 ^ k.val % 2 ^ 64 = _
  rw [Nat.one_mul, Nat.mod_eq_of_lt hp]

set_option maxHeartbeats 1000000 in
/-- **FL4's front checks** (module docstring), for any postcondition. -/
theorem page_flush_frontA {ar : machine.Arch A} {P : core.result.Result Unit error.Exc × S × A → Prop}
    (lbl length buf : U64) (f : vspace.FrameCap) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (htr : args.length < 2 → P (.Err (.Sys .TruncatedMessage), s, a))
    (hil : 2 ≤ args.length → f.asid = 0#u64 → P (.Err (.Sys .IllegalOperation), s, a))
    (hle : ∀ a0 a1 r, args = a0 :: a1 :: r → f.asid ≠ 0#u64 → a1 ≤ a0 →
      P (.Err (.Sys (.InvalidArgument 1#u64)), s, a))
    (hsz : ∀ a0 a1 r, args = a0 :: a1 :: r → f.asid ≠ 0#u64 → ¬ a1 ≤ a0 →
      (2 ^ (psA f.size).val ≤ a0.val ∨ 2 ^ (psA f.size).val < a1.val) →
      P (.Err (.Sys (.InvalidArgument 0#u64)), s, a))
    (hk : ∀ a0 a1 r, args = a0 :: a1 :: r → f.asid ≠ 0#u64 → ¬ a1 ≤ a0 → a0.val < 2 ^ (psA f.size).val →
      a1.val ≤ 2 ^ (psA f.size).val → flTailF st ar s a lbl f (L.curW s) a0 a1 ⦃ P ⦄) :
    vspace.decode_page_flush st ar s a lbl length f buf ⦃ P ⦄ := by
  unfold vspace.decode_page_flush
  rw [cur_thread_ok, bind_ok]
  by_cases h2 : length < 2#u64
  · rw [if_pos h2]
    simp only [error.truncated, bind_ok, WP.spec_ok]
    have : length.val < 2 := by scalar_tac
    exact htr (by omega)
  rw [if_neg h2]
  have h2' : 2 ≤ args.length := by
    have : ¬ length.val < 2 := fun h => h2 (by scalar_tac)
    omega
  by_cases h0 : f.asid = 0#u64
  · rw [if_pos h0]
    simp only [error.illegal, bind_ok, WP.spec_ok]
    exact hil h2' h0
  rw [if_neg h0]
  obtain ⟨a0, a1, r', rfl⟩ : ∃ a0 a1 r', args = a0 :: a1 :: r' := by
    match args, h2' with
    | a0 :: a1 :: r', _ => exact ⟨_, _, _, rfl⟩
  rw [hargs 0#u64 a0 (by simp), bind_ok, hargs 1#u64 a1 (by simp), bind_ok]
  by_cases h3 : a1 ≤ a0
  · rw [if_pos h3]
    simp only [error.invalid_arg, bind_ok, WP.spec_ok]
    exact hle a0 a1 r' rfl h0 h3
  rw [if_neg h3, page_shift_eqA, bind_ok]
  have hs64 : (psA f.size).val < 64 := by rcases psA_valA f.size with h | h | h <;> omega
  have e63 : (psA f.size &&& 63#u64) = psA f.size :=
    UScalar.eq_of_val_eq (by
      rw [and_maskA (psA f.size) 6 _ rfl]; exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega))
  rw [show (lift (psA f.size &&& 63#u64) : Result U64) = ok (psA f.size) by rw [e63]; rfl, bind_ok,
    CapRt.shl_u64_eq 1#u64 (psA f.size) hs64, bind_ok]
  have hsv := one_shl_valA hs64
  generalize (⟨(1#u64 : U64).bv <<< (psA f.size).val⟩ : U64) = SZ at hsv
  by_cases h5 : a0 ≥ SZ
  · rw [if_pos h5]
    simp only [error.invalid_arg, bind_ok, WP.spec_ok]
    have : SZ.val ≤ a0.val := h5
    exact hsz a0 a1 r' rfl h0 h3 (Or.inl (by omega))
  rw [if_neg h5]
  by_cases h6 : a1 > SZ
  · rw [if_pos h6]
    simp only [error.invalid_arg, bind_ok, WP.spec_ok]
    have : SZ.val < a1.val := h6
    exact hsz a0 a1 r' rfl h0 h3 (Or.inr (by omega))
  rw [if_neg h6]
  have h5' : ¬ SZ.val ≤ a0.val := h5
  have h6' : ¬ SZ.val < a1.val := h6
  exact hk a0 a1 r' rfl h0 h3 (by omega) (by omega)

/-! ### `frame_root` -/

theorem frame_root_s1A {asid w : U64} (h : vspace.find_asid_raw st s asid = ok (.Ok w)) (ht : tagA w = 0) :
    vspace.frame_root st s asid = ok (.Ok (w, w)) := by
  unfold vspace.frame_root
  rw [h, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, rtag, rs1, rhigh]
  rw [(tag_iffA w).2 ht, if_pos rfl]

theorem frame_root_hiA {asid w : U64} (h : vspace.find_asid_raw st s asid = ok (.Ok w)) (ht : tagA w = 2) :
    vspace.frame_root st s asid = ok (.Ok (untagA w, 0#u64)) := by
  unfold vspace.frame_root
  rw [h, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, rtag, rs1, rhigh]
  rw [if_neg (fun e => by rw [(tagNE w 0 0#u64 rfl).1 e] at ht; cases ht), if_pos ((tagNE w 2 2#u64 rfl).2 ht),
    untagE]

theorem frame_root_s2A {asid w : U64} (h : vspace.find_asid_raw st s asid = ok (.Ok w)) (ht : tagA w = 1) :
    vspace.frame_root st s asid = ok (.Err .InvalidRoot) := by
  unfold vspace.frame_root
  rw [h, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, rtag, rs1, rhigh]
  rw [if_neg (fun e => by rw [(tagNE w 0 0#u64 rfl).1 e] at ht; cases ht),
    if_neg (fun e => by rw [(tagNE w 2 2#u64 rfl).1 e] at ht; cases ht)]

theorem frame_root_errA {asid : U64} {e : error.LookupFault} (h : vspace.find_asid_raw st s asid = ok (.Err e)) :
    vspace.frame_root st s asid = ok (.Err e) := by
  unfold vspace.frame_root
  rw [h, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    bind_tc_ok]

/-- `ept::find`'s errors are `InvalidRoot`. -/
theorem ept_find_errE {asid : U64} (h16 : asid.val < 65536) :
    ept.find st s asid ⦃ r => ∀ e, r = .Err e → e = .InvalidRoot ⦄ := by
  unfold ept.find
  refine WP.spec_bind (find_asid_raw_errA s h16) fun r hr => ?_
  rcases r with w | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
    split
    · exact (WP.spec_ok _).2 fun e h => by injection h with h; exact h.symm
    · exact (WP.spec_ok _).2 fun e h => by cases h
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok, WP.spec_ok]
    intro e' h
    injection h with h
    subst h
    exact hr _ rfl

end front

/-! ## The spec's decoders -/

section spec
open Fl4Spec Fl4SpecA64

theorem run_bind_congrA {σ ε α β : Type} {m m' : NonDetE σ ε α} {s : σ} (h : m.run s = m'.run s)
    (f : α → NonDetE σ ε β) : (m >>= f).run s = (m' >>= f).run s := by
  rw [ExceptT.run_bind, ExceptT.run_bind]
  show NonDet.bind _ _ s = NonDet.bind _ _ s
  rw [ndBindA, ndBindA, h]

/-- `liftME` of two decoders with the same run. -/
theorem run_liftME_congrA {α β : Type} {f : α → β} {m m' : NonDetE (State Unit) SyscallError α}
    {σ : State Unit} (h : m.run σ = m'.run σ) : (NonDetE.liftME f m).run σ = (NonDetE.liftME f m').run σ := by
  unfold NonDetE.liftME
  exact run_bind_congrA h _

variable (calling : Bool) (xSlot : CapRef) (cte : CslotPtr) (exs : List (Cap × CslotPtr)) {σ : State Unit}

/-- **The dispatcher on a plain frame with no FL4 root** (module docstring). -/
theorem dec_frFlS1A (args : List Data) (l : Fl4Label)
    (hf : isPageFlushLabel (invocationType (specLabelWord l)) = true) (hd : l ≠ .ext .armPageDeriveSubframe)
    (ht : l ≠ .ext .armPageTestAndClearAccessed) (p : ObjRef) (R : CapRights) (sz : VMPageSize) (dev : Bool)
    (md : Option (Asid × VSpaceRef))
    (hk : ∀ asid v, md = some (asid, v) → asidRootKind σ asid = none ∨ asidRootKind σ asid = some .stage1) :
    (fl4ArchDecodeInvocation (Z := Unit) calling l args xSlot cte (.frameCap p R sz dev md) exs).run σ =
      (NonDetE.liftME Fl4ArchInvocation.spec
        (decodeFl4FrInvFlush (specLabelWord l) args cte (.frameCap p R sz dev md) exs)).run σ := by
  unfold fl4ArchDecodeInvocation
  dsimp only
  rw [if_neg hd, if_neg ht, if_pos hf]
  cases md with
  | none =>
    simp only [NonDetE.returnOk, ndE_pure_bindA]
  | some x =>
    obtain ⟨asid, v⟩ := x
    refine (run_bind_okD (run_liftE_stD (extKindOfAsid_noneA (hk asid v rfl))) _).trans ?_
    rfl

/-- **The dispatcher on a plain frame whose ASID names an FL4 root** (module docstring). -/
theorem dec_frFlHiA (args : List Data) (l : Fl4Label)
    (hf : isPageFlushLabel (invocationType (specLabelWord l)) = true) (hd : l ≠ .ext .armPageDeriveSubframe)
    (ht : l ≠ .ext .armPageTestAndClearAccessed) (p : ObjRef) (R : CapRights) (sz : VMPageSize) (dev : Bool)
    (md : Option (Asid × VSpaceRef)) (asid : Asid) (v : VSpaceRef) (hmd : md = some (asid, v)) {k : ExtRootKind}
    (hk : asidRootKind σ asid = some k) (hk1 : k ≠ .stage1) :
    (fl4ArchDecodeInvocation (Z := Unit) calling l args xSlot cte (.frameCap p R sz dev md) exs).run σ =
      (NonDetE.liftME Fl4ArchInvocation.extVSpace (decodeExtPageFlushAt .high (specLabelWord l) args p sz dev md)).run σ := by
  subst hmd
  unfold fl4ArchDecodeInvocation
  dsimp only
  rw [if_neg hd, if_neg ht, if_pos hf]
  refine (run_bind_okD (run_liftE_stD (extKindOfAsid_someA hk hk1)) _).trans ?_
  rfl

/-- **The dispatcher on a Stage-2 frame** (module docstring). -/
theorem dec_frFlS2A (args : List Data) (l : Fl4Label)
    (hf : isPageFlushLabel (invocationType (specLabelWord l)) = true) (hd : l ≠ .ext .armPageDeriveSubframe)
    (ht : l ≠ .ext .armPageTestAndClearAccessed) (p : ObjRef) (R : CapRights) (sz : VMPageSize) (dev : Bool)
    (md : Option (Asid × VSpaceRef)) :
    fl4ArchDecodeInvocation (Z := Unit) calling l args xSlot cte (.ext (.stage2FrameCap p R sz dev md)) exs =
      NonDetE.liftME Fl4ArchInvocation.extVSpace (decodeExtPageFlushAt .stage2 (specLabelWord l) args p sz dev md) := by
  unfold fl4ArchDecodeInvocation
  dsimp only
  rw [if_neg hd, if_neg ht, if_pos hf]
  rfl

/-! ### `decodeFl4FrInvFlush` -/

/-- `decodeFl4FrInvFlush` after its checks (module docstring). -/
def frFlTailA (lab a0 a1 : Data) (p : ObjRef) (pgsz : VMPageSize) (v : VSpaceRef) (asid : Asid) :
    SEMonad Unit ArchInvocation := do
  let vspace ← lookupErrorOnFailure false <| findVspaceForAsid asid
  let frameInfo ← NonDetE.liftE (NonDet.gets fun s : State Unit => lookupFramePte vspace v (ptesOf s))
  fl4FrFlushFrame lab a0 a1 p pgsz v vspace asid frameInfo

theorem frFl_truncA (lab : Data) (args : List Data) (p : ObjRef) (R : CapRights) (pgsz : VMPageSize) (dev : Bool)
    (md : Option (Asid × VSpaceRef)) (h : ¬ args.length > 1) :
    (decodeFl4FrInvFlush (Z := Unit) lab args cte (.frameCap p R pgsz dev md) exs).run σ =
      ({(.error .truncatedMessage, σ)}, False) := by
  simp only [decodeFl4FrInvFlush, if_neg h]; rfl

theorem frFl_illA (lab a0 a1 : Data) (r : List Data) (p : ObjRef) (R : CapRights) (pgsz : VMPageSize) (dev : Bool)
    (md : Option (Asid × VSpaceRef)) (h : ∀ asid v, md = some (asid, v) → asid = 0) :
    (decodeFl4FrInvFlush (Z := Unit) lab (a0 :: a1 :: r) cte (.frameCap p R pgsz dev md) exs).run σ =
      ({(.error .illegalOperation, σ)}, False) := by
  cases md with
  | none =>
    simp only [decodeFl4FrInvFlush, List.length_cons, gt_iff_lt, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ,
      ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]
    rfl
  | some x =>
    obtain ⟨asid, v⟩ := x
    obtain rfl := h asid v rfl
    simp only [decodeFl4FrInvFlush, List.length_cons, gt_iff_lt, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ,
      ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]
    rfl

theorem frFl_leA (lab a0 a1 : Data) (r : List Data) (p : ObjRef) (R : CapRights) (pgsz : VMPageSize) (dev : Bool)
    (asid : Asid) (v : VSpaceRef) (hz : asid ≠ 0) (h : a1 ≤ a0) :
    (decodeFl4FrInvFlush (Z := Unit) lab (a0 :: a1 :: r) cte (.frameCap p R pgsz dev (some (asid, v))) exs).run σ =
      ({(.error (.invalidArgument 1), σ)}, False) := by
  simp only [decodeFl4FrInvFlush, List.length_cons, gt_iff_lt, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, the, hz, NonDetE.returnOk, ndE_pure_bindA,
    NonDetE.whenE, h, NonDetE.throwError, ndE_throw_bindA]
  rfl

theorem frFl_szA (lab a0 a1 : Data) (r : List Data) (p : ObjRef) (R : CapRights) (pgsz : VMPageSize) (dev : Bool)
    (asid : Asid) (v : VSpaceRef) (hz : asid ≠ 0) (h1 : ¬ a1 ≤ a0)
    (h2 : a0 ≥ (1 : Word) <<< pageBitsForSize pgsz ∨ a1 > (1 : Word) <<< pageBitsForSize pgsz) :
    (decodeFl4FrInvFlush (Z := Unit) lab (a0 :: a1 :: r) cte (.frameCap p R pgsz dev (some (asid, v))) exs).run σ =
      ({(.error (.invalidArgument 0), σ)}, False) := by
  simp only [decodeFl4FrInvFlush, List.length_cons, gt_iff_lt, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, the, hz, NonDetE.returnOk, ndE_pure_bindA,
    NonDetE.whenE, h1, h2, NonDetE.throwError, ndE_throw_bindA]
  rfl

theorem frFl_bodyA (lab a0 a1 : Data) (r : List Data) (p : ObjRef) (R : CapRights) (pgsz : VMPageSize) (dev : Bool)
    (asid : Asid) (v : VSpaceRef) (hz : asid ≠ 0) (h1 : ¬ a1 ≤ a0)
    (h2 : ¬ (a0 ≥ (1 : Word) <<< pageBitsForSize pgsz ∨ a1 > (1 : Word) <<< pageBitsForSize pgsz)) :
    (decodeFl4FrInvFlush (Z := Unit) lab (a0 :: a1 :: r) cte (.frameCap p R pgsz dev (some (asid, v))) exs).run σ =
      (frFlTailA lab a0 a1 p pgsz v asid).run σ := by
  simp only [decodeFl4FrInvFlush, List.length_cons, gt_iff_lt, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, the, hz, NonDetE.returnOk, ndE_pure_bindA,
    NonDetE.whenE, h1, h2, frFlTailA]
  try rfl

theorem frFlTail_errA {lab a0 a1 : Data} {p : ObjRef} {pgsz : VMPageSize} {v : VSpaceRef} {asid : Asid}
    (h : (findVspaceForAsid (Z := Unit) asid).run σ = ({(.error .invalidRoot, σ)}, False)) :
    (frFlTailA lab a0 a1 p pgsz v asid).run σ = ({(.error (.failedLookup false .invalidRoot), σ)}, False) := by
  unfold frFlTailA
  exact run_bind_errorA (lefo_errA h) _

theorem frFlTail_okA {lab a0 a1 : Data} {p : ObjRef} {pgsz : VMPageSize} {v : VSpaceRef} {asid : Asid} {w : ObjRef}
    (h : (lookupErrorOnFailure (Z := Unit) false (findVspaceForAsid asid)).run σ = ({(.ok w, σ)}, False)) :
    (frFlTailA lab a0 a1 p pgsz v asid).run σ =
      (fl4FrFlushFrame (Z := Unit) lab a0 a1 p pgsz v w asid (lookupFramePte w v (ptesOf σ))).run σ := by
  unfold frFlTailA
  rw [run_bind_okA h]
  exact run_bind_okA (liftE_runA (m := NonDet.gets _) rfl) _

section ff
variable {lab st en : Data} {p : ObjRef} {pgsz : VMPageSize} {v : VSpaceRef} {vs : ObjRef} {asid : Asid}

theorem frFF_noneA : (fl4FrFlushFrame (Z := Unit) lab st en p pgsz v vs asid none).run σ =
    ({(.error (.invalidCapability 0), σ)}, False) := rfl

theorem frFF_misA {sz : VMPageSize} {pte : PTE} (h : ¬ (sz = pgsz ∧ pteBaseAddr pte = addrFromPPtr p)) :
    (fl4FrFlushFrame (Z := Unit) lab st en p pgsz v vs asid (some (sz, pte))).run σ =
      ({(.error (.invalidCapability 0), σ)}, False) := by
  unfold fl4FrFlushFrame
  dsimp only
  rw [if_neg h]
  rfl

theorem frFF_rightsA {sz : VMPageSize} {pte : PTE} (h1 : sz = pgsz ∧ pteBaseAddr pte = addrFromPPtr p)
    (h2 : labelToFlushType lab = .invalidate ∧ pte.pteRights ≠ vmReadWrite) :
    (fl4FrFlushFrame (Z := Unit) lab st en p pgsz v vs asid (some (sz, pte))).run σ =
      ({(.error .illegalOperation, σ)}, False) := by
  unfold fl4FrFlushFrame
  dsimp only
  rw [if_pos h1, if_pos h2]
  rfl

theorem frFF_okA {sz : VMPageSize} {pte : PTE} (h1 : sz = pgsz ∧ pteBaseAddr pte = addrFromPPtr p)
    (h2 : ¬ (labelToFlushType lab = .invalidate ∧ pte.pteRights ≠ vmReadWrite)) :
    (fl4FrFlushFrame (Z := Unit) lab st en p pgsz v vs asid (some (sz, pte))).run σ =
      ({(.ok (.invokePage (.pageFlush (labelToFlushType lab) (v + st) (v + en - 1) (addrFromPPtr p + st) vs asid)),
        σ)}, False) := by
  unfold fl4FrFlushFrame
  dsimp only
  rw [if_pos h1, if_neg h2]
  rfl

end ff

/-! ### `decodeExtPageFlushAt` -/

/-- The descriptor part of `decodeExtPageFlushAt` (module docstring). -/
def exFFA (k : ExtRootKind) (lab a0 a1 : Data) (p : ObjRef) (dev : Bool) (asid : Asid) (va : VSpaceRef)
    (r : ObjRef) : Option (ExtPos × PTE) → SEMonad Unit ExtVSpaceInvocation
  | none => NonDetE.throwError (.invalidCapability 0)
  | some (_, pte) => do
    NonDetE.whenE (labelToFlushType lab = .invalidate ∧ pte.pteRights ≠ vmReadWrite) <|
      NonDetE.throwError .illegalOperation
    if k = .stage2 ∧ dev then NonDetE.returnOk (.flush .vspaceNothing)
    else NonDetE.returnOk <| .flush <|
      .vspaceFlush (labelToFlushType lab) (va + a0) (va + a1 - 1) (addrFromPPtr p + a0) r asid

/-- `decodeExtPageFlushAt` after its checks (module docstring). -/
def exFlTailA (k : ExtRootKind) (lab a0 a1 : Data) (p : ObjRef) (sz : VMPageSize) (dev : Bool) (asid : Asid)
    (va : VSpaceRef) : SEMonad Unit ExtVSpaceInvocation := do
  let r ← lookupErrorOnFailure false <| findExtRoot k asid
  let me ← NonDetE.liftE <| NonDet.gets fun s : State Unit =>
    if extVaOk k va then extMappedEntry s k r p sz va else none
  exFFA k lab a0 a1 p dev asid va r me

variable {k : ExtRootKind}

theorem exFl_truncA (lab : Data) (args : List Data) (p : ObjRef) (sz : VMPageSize) (dev : Bool)
    (md : Option (Asid × VSpaceRef)) (h : args.length < 2) :
    (decodeExtPageFlushAt (Z := Unit) k lab args p sz dev md).run σ = ({(.error .truncatedMessage, σ)}, False) := by
  simp only [decodeExtPageFlushAt, NonDetE.whenE, h, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]
  rfl

theorem exFl_illA (lab a0 a1 : Data) (r : List Data) (p : ObjRef) (sz : VMPageSize) (dev : Bool)
    (md : Option (Asid × VSpaceRef)) (h : ∀ asid v, md = some (asid, v) → asid = 0) :
    (decodeExtPageFlushAt (Z := Unit) k lab (a0 :: a1 :: r) p sz dev md).run σ =
      ({(.error .illegalOperation, σ)}, False) := by
  have hl : ¬ (a0 :: a1 :: r).length < 2 := by simp
  cases md with
  | none =>
    simp only [decodeExtPageFlushAt, NonDetE.whenE, hl, ↓reduceIte, ndE_pure_bindA, NonDetE.throwError,
      ndE_throw_bindA]
    rfl
  | some x =>
    obtain ⟨asid, v⟩ := x
    obtain rfl := h asid v rfl
    simp only [decodeExtPageFlushAt, NonDetE.whenE, hl, ↓reduceIte, ndE_pure_bindA, NonDetE.throwError,
      ndE_throw_bindA]
    rfl

theorem exFl_leA (lab a0 a1 : Data) (r : List Data) (p : ObjRef) (sz : VMPageSize) (dev : Bool)
    (asid : Asid) (v : VSpaceRef) (hz : asid ≠ 0) (h : a1 ≤ a0) :
    (decodeExtPageFlushAt (Z := Unit) k lab (a0 :: a1 :: r) p sz dev (some (asid, v))).run σ =
      ({(.error (.invalidArgument 1), σ)}, False) := by
  have hl : ¬ (a0 :: a1 :: r).length < 2 := by simp
  simp only [decodeExtPageFlushAt, NonDetE.whenE, hl, ↓reduceIte, ndE_pure_bindA, hz, NonDetE.returnOk,
    List.getElem?_cons_zero, List.getElem?_cons_succ, the, h, NonDetE.throwError, ndE_throw_bindA]
  rfl

theorem exFl_szA (lab a0 a1 : Data) (r : List Data) (p : ObjRef) (sz : VMPageSize) (dev : Bool)
    (asid : Asid) (v : VSpaceRef) (hz : asid ≠ 0) (h1 : ¬ a1 ≤ a0)
    (h2 : a0 ≥ (1 : Word) <<< pageBitsForSize sz ∨ a1 > (1 : Word) <<< pageBitsForSize sz) :
    (decodeExtPageFlushAt (Z := Unit) k lab (a0 :: a1 :: r) p sz dev (some (asid, v))).run σ =
      ({(.error (.invalidArgument 0), σ)}, False) := by
  have hl : ¬ (a0 :: a1 :: r).length < 2 := by simp
  simp only [decodeExtPageFlushAt, NonDetE.whenE, hl, ↓reduceIte, ndE_pure_bindA, hz, NonDetE.returnOk,
    List.getElem?_cons_zero, List.getElem?_cons_succ, the, h1, h2, NonDetE.throwError, ndE_throw_bindA]
  rfl

theorem exFl_bodyA (lab a0 a1 : Data) (r : List Data) (p : ObjRef) (sz : VMPageSize) (dev : Bool)
    (asid : Asid) (v : VSpaceRef) (hz : asid ≠ 0) (h1 : ¬ a1 ≤ a0)
    (h2 : ¬ (a0 ≥ (1 : Word) <<< pageBitsForSize sz ∨ a1 > (1 : Word) <<< pageBitsForSize sz)) :
    (decodeExtPageFlushAt (Z := Unit) k lab (a0 :: a1 :: r) p sz dev (some (asid, v))).run σ =
      (exFlTailA k lab a0 a1 p sz dev asid v).run σ := by
  have hl : ¬ (a0 :: a1 :: r).length < 2 := by simp
  simp only [decodeExtPageFlushAt, NonDetE.whenE, hl, ↓reduceIte, ndE_pure_bindA, hz, NonDetE.returnOk,
    List.getElem?_cons_zero, List.getElem?_cons_succ, the, h1, h2, exFlTailA]
  try rfl

theorem exFlTail_errA {lab a0 a1 : Data} {p : ObjRef} {sz : VMPageSize} {dev : Bool} {asid : Asid} {v : VSpaceRef}
    {e : LookupFailure} (h : extRootResX σ k asid = .error e) :
    (exFlTailA k lab a0 a1 p sz dev asid v).run σ = ({(.error (.failedLookup false e), σ)}, False) := by
  unfold exFlTailA
  exact run_bind_errorA (lefo_errA (by rw [findExtRoot_runX, h])) _

theorem exFlTail_okA {lab a0 a1 : Data} {p : ObjRef} {sz : VMPageSize} {dev : Bool} {asid : Asid} {v : VSpaceRef}
    {r : ObjRef} (h : extRootResX σ k asid = .ok r) :
    (exFlTailA k lab a0 a1 p sz dev asid v).run σ =
      (exFFA k lab a0 a1 p dev asid v r (if extVaOk k v then extMappedEntry σ k r p sz v else none)).run σ := by
  unfold exFlTailA
  rw [run_bind_okA (lefo_okA (by rw [findExtRoot_runX, h]))]
  exact run_bind_okA (liftE_runA (m := NonDet.gets _) rfl) _

section eff
variable {lab a0 a1 : Data} {p : ObjRef} {dev : Bool} {asid : Asid} {va : VSpaceRef} {r : ObjRef}

theorem exFF_noneA : (exFFA k lab a0 a1 p dev asid va r none).run σ =
    ({(.error (.invalidCapability 0), σ)}, False) := rfl

theorem exFF_rightsA {pos : ExtPos} {pte : PTE}
    (h : labelToFlushType lab = .invalidate ∧ pte.pteRights ≠ vmReadWrite) :
    (exFFA k lab a0 a1 p dev asid va r (some (pos, pte))).run σ = ({(.error .illegalOperation, σ)}, False) := by
  simp only [exFFA, NonDetE.whenE, if_pos h, NonDetE.throwError, ndE_throw_bindA]
  rfl

theorem exFF_okA {pos : ExtPos} {pte : PTE}
    (h : ¬ (labelToFlushType lab = .invalidate ∧ pte.pteRights ≠ vmReadWrite)) (hk : ¬ (k = .stage2 ∧ dev = true)) :
    (exFFA k lab a0 a1 p dev asid va r (some (pos, pte))).run σ =
      ({(.ok (.flush (.vspaceFlush (labelToFlushType lab) (va + a0) (va + a1 - 1) (addrFromPPtr p + a0) r asid)),
        σ)}, False) := by
  simp only [exFFA, NonDetE.whenE, if_neg h, ndE_pure_bindA, if_neg hk]
  rfl

theorem exFF_nothingA {pos : ExtPos} {pte : PTE}
    (h : ¬ (labelToFlushType lab = .invalidate ∧ pte.pteRights ≠ vmReadWrite)) (hk : k = .stage2 ∧ dev = true) :
    (exFFA k lab a0 a1 p dev asid va r (some (pos, pte))).run σ = ({(.ok (.flush .vspaceNothing), σ)}, False) := by
  simp only [exFFA, NonDetE.whenE, if_neg h, ndE_pure_bindA, if_pos hk]
  rfl

end eff

/-! ### The performs -/

theorem perfVsInv_okA (iv : VSpaceInvocation) : NdOkA MsA (performVspaceInvocation (Z := Unit) iv) := by
  unfold performVspaceInvocation
  cases iv with
  | vspaceNothing => exact NdOkA.pure msA_refl _
  | vspaceFlush t vs ve ps sp asd => exact performFlush_okA t vs ve ps sp asd

/-- l4v's page flush has an outcome `[]` changing only the machine state. -/
theorem perfPgFl_memA (t : FlushType) (vs ve : VSpaceRef) (ps : Paddr) (sp : ObjRef) (asd : Asid)
    (σ1 : State Unit) :
    ∃ σ', (([] : List Data), σ') ∈ (performPageInvocation (Z := Unit) (.pageFlush t vs ve ps sp asd) σ1).1 ∧
      MsA σ1 σ' := by
  obtain ⟨-, ⟨⟨⟨⟩, σ'⟩, hx⟩, hq⟩ := performFlush_okA t vs ve ps sp asd σ1
  exact ⟨σ', mem_bind_ndD hx rfl, hq _ hx⟩

/-- The Ext cache invocation has an outcome `[]` changing only the machine state. -/
theorem perfExtFl_memA (iv : VSpaceInvocation) (σ1 : State Unit) :
    ∃ σ', (([] : List Data), σ') ∈ (performExtVSpace (Z := Unit) (.flush iv) σ1).1 ∧ MsA σ1 σ' := by
  obtain ⟨-, ⟨⟨⟨⟩, σ'⟩, hx⟩, hq⟩ := perfVsInv_okA iv σ1
  exact ⟨σ', mem_bind_ndD hx rfl, hq _ hx⟩

/-! ### Small facts -/

theorem pgSzA (sz : capability.FrameSize) :
    ((1 : BitVec 64) <<< pageBitsForSize (frameSizeOfA sz)).toNat = 2 ^ (psA sz).val := by
  rw [pbfs_eqA]; cases sz <;> decide

theorem pgSz_iffA (sz : capability.FrameSize) (x : U64) :
    (x.bv ≥ (1 : BitVec 64) <<< pageBitsForSize (frameSizeOfA sz) ↔ 2 ^ (psA sz).val ≤ x.val) ∧
    (x.bv > (1 : BitVec 64) <<< pageBitsForSize (frameSizeOfA sz) ↔ 2 ^ (psA sz).val < x.val) := by
  refine ⟨?_, ?_⟩
  · rw [ge_iff_le, BitVec.le_def, pgSzA]; exact Iff.rfl
  · rw [gt_iff_lt, BitVec.lt_def, pgSzA]; exact Iff.rfl

theorem asidOf_ne0A {asid : U64} (h16 : asid.val < 65536) (h0 : asid ≠ 0#u64) : asidOfA asid ≠ 0 := fun h => by
  apply h0
  apply UScalar.eq_of_val_eq
  have e := congrArg BitVec.toNat h
  simp only [asidOfA, BitVec.toNat_ofNat] at e
  rw [Nat.mod_eq_of_lt (by omega)] at e
  rw [e]; rfl

theorem asidOf_zeroA {asid : U64} (h0 : asid = 0#u64) : asidOfA asid = 0 := by
  subst h0; rfl

/-- l4v's base check is the pointer check. -/
theorem base_iffA (pte : PTE) (p : ObjRef) : pteBaseAddr pte = addrFromPPtr p ↔ pptrFromPte pte = p := by
  unfold pptrFromPte ptrFromPAddr addrFromPPtr
  constructor
  · intro h; rw [h, BitVec.sub_add_cancel]
  · intro h; rw [← h, BitVec.add_sub_cancel]

theorem vmsz_iffA {l : Nat} (hl : l ≤ 2) (sz : capability.FrameSize) :
    vmsizeOfLevel (lvA l) = frameSizeOfA sz ↔ 12 + 9 * l = (psA sz).val := by
  interval_cases l <;> cases sz <;> decide

end spec

/-! ## The front adapters -/

section adapt
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {OS : Set U64} {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit}
  {s : S} {a : A}

theorem mapD_trueA {f : vspace.FrameCap} (hmz : f.mapped = false → f.asid.val = 0) (h0 : f.asid ≠ 0#u64) :
    mapDataA f.mapped f.asid f.vaddr = some (asidOfA f.asid, f.vaddr.bv) := by
  cases hm : f.mapped
  · exact absurd (UScalar.eq_of_val_eq (hmz hm)) h0
  · rfl

theorem mapD_zeroA {f : vspace.FrameCap} (h0 : f.asid = 0#u64) :
    ∀ asid v, mapDataA f.mapped f.asid f.vaddr = some (asid, v) → asid = 0 := fun asid v h => by
  unfold mapDataA at h
  split at h
  · cases h; exact asidOf_zeroA h0
  · cases h

set_option maxHeartbeats 1000000 in
/-- **FL4's front against `decodeFl4FrInvFlush`'s** (module docstring). -/
theorem frontS1A {ar : machine.Arch A} (lbl length buf : U64) (f : vspace.FrameCap) (h16 : f.asid.val < 65536)
    (hmz : f.mapped = false → f.asid.val = 0) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (lab : Fl4SpecA64.Data) (R : Fl4SpecA64.CapRights) (cte : Fl4SpecA64.CslotPtr)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (hk : ∀ a0 a1 : U64, ¬ a1 ≤ a0 → f.asid ≠ 0#u64 → a0.val < 2 ^ (psA f.size).val →
      a1.val ≤ 2 ^ (psA f.size).val → flTailF st ar s a lbl f (L.curW s) a0 a1 ⦃ res => VsTopPostA (L := L) AR Z OS m σ
        ((Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.spec (frFlTailA lab a0.bv a1.bv (specPtr f.ptr)
          (frameSizeOfA f.size) f.vaddr.bv (asidOfA f.asid))).run σ) s a res ⦄) :
    vspace.decode_page_flush st ar s a lbl length f buf ⦃ res => VsTopPostA (L := L) AR Z OS m σ
      ((Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.spec (Fl4SpecA64.decodeFl4FrInvFlush (Z := Unit) lab
        (args.map UScalar.bv) cte (.frameCap (specPtr f.ptr) R (frameSizeOfA f.size) f.is_device
          (mapDataA f.mapped f.asid f.vaddr)) exs)).run σ) s a res ⦄ := by
  refine page_flush_frontA lbl length buf f args hlen hargs ?_ ?_ ?_ ?_ ?_
  · intro h
    exact ⟨rfl, rfl, _, run_liftME_errA (frFl_truncA cte exs _ _ _ _ _ _ _ (by simp only [List.length_map]; omega)),
      Or.inl trivial⟩
  · intro h2 h0
    obtain ⟨a0, a1, r', rfl⟩ : ∃ a0 a1 r', args = a0 :: a1 :: r' := by
      match args, h2 with
      | a0 :: a1 :: r', _ => exact ⟨_, _, _, rfl⟩
    exact ⟨rfl, rfl, _, run_liftME_errA (frFl_illA cte exs _ _ _ _ _ _ _ _ _ (mapD_zeroA h0)), Or.inl trivial⟩
  · rintro a0 a1 r' rfl h0 h3
    rw [mapD_trueA hmz h0]
    exact ⟨rfl, rfl, _, run_liftME_errA (frFl_leA cte exs _ _ _ _ _ _ _ _ _ _ (asidOf_ne0A h16 h0) h3), Or.inl rfl⟩
  · rintro a0 a1 r' rfl h0 h3 h4
    rw [mapD_trueA hmz h0]
    have hp := pgSz_iffA f.size
    exact ⟨rfl, rfl, _, run_liftME_errA (frFl_szA cte exs _ _ _ _ _ _ _ _ _ _ (asidOf_ne0A h16 h0) h3
      (h4.imp (hp a0).1.2 (hp a1).2.2)), Or.inl rfl⟩
  · rintro a0 a1 r' rfl h0 h3 h4 h5
    rw [mapD_trueA hmz h0]
    have hp := pgSz_iffA f.size
    simp only [List.map_cons]
    rw [run_liftME_congrA (frFl_bodyA cte exs _ _ _ _ _ _ _ _ _ _ (asidOf_ne0A h16 h0) h3
      (fun h => h.elim (fun h' => absurd ((hp a0).1.1 h') (by omega)) (fun h' => absurd ((hp a1).2.1 h') (by omega))))]
    exact hk a0 a1 h3 h0 h4 h5

set_option maxHeartbeats 1000000 in
/-- **FL4's front against `decodeExtPageFlushAt`'s** (module docstring). -/
theorem frontExA {ar : machine.Arch A} (k : Fl4SpecA64.ExtRootKind) (lbl length buf : U64) (f : vspace.FrameCap)
    (h16 : f.asid.val < 65536) (hmz : f.mapped = false → f.asid.val = 0) (args : List U64)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (lab : Fl4SpecA64.Data)
    (hk : ∀ a0 a1 : U64, ¬ a1 ≤ a0 → f.asid ≠ 0#u64 → a0.val < 2 ^ (psA f.size).val →
      a1.val ≤ 2 ^ (psA f.size).val → flTailF st ar s a lbl f (L.curW s) a0 a1 ⦃ res => VsTopPostA (L := L) AR Z OS m σ
        ((Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.extVSpace (exFlTailA k lab a0.bv a1.bv (specPtr f.ptr)
          (frameSizeOfA f.size) f.is_device (asidOfA f.asid) f.vaddr.bv)).run σ) s a res ⦄) :
    vspace.decode_page_flush st ar s a lbl length f buf ⦃ res => VsTopPostA (L := L) AR Z OS m σ
      ((Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.extVSpace (Fl4SpecA64.decodeExtPageFlushAt (Z := Unit) k
        lab (args.map UScalar.bv) (specPtr f.ptr) (frameSizeOfA f.size) f.is_device
          (mapDataA f.mapped f.asid f.vaddr))).run σ) s a res ⦄ := by
  refine page_flush_frontA lbl length buf f args hlen hargs ?_ ?_ ?_ ?_ ?_
  · intro h
    exact ⟨rfl, rfl, _, run_liftME_errA (exFl_truncA _ _ _ _ _ _ (by simp only [List.length_map]; omega)),
      Or.inl trivial⟩
  · intro h2 h0
    obtain ⟨a0, a1, r', rfl⟩ : ∃ a0 a1 r', args = a0 :: a1 :: r' := by
      match args, h2 with
      | a0 :: a1 :: r', _ => exact ⟨_, _, _, rfl⟩
    exact ⟨rfl, rfl, _, run_liftME_errA (exFl_illA _ _ _ _ _ _ _ _ (mapD_zeroA h0)), Or.inl trivial⟩
  · rintro a0 a1 r' rfl h0 h3
    rw [mapD_trueA hmz h0]
    exact ⟨rfl, rfl, _, run_liftME_errA (exFl_leA _ _ _ _ _ _ _ _ _ (asidOf_ne0A h16 h0) h3), Or.inl rfl⟩
  · rintro a0 a1 r' rfl h0 h3 h4
    rw [mapD_trueA hmz h0]
    have hp := pgSz_iffA f.size
    exact ⟨rfl, rfl, _, run_liftME_errA (exFl_szA _ _ _ _ _ _ _ _ _ (asidOf_ne0A h16 h0) h3
      (h4.imp (hp a0).1.2 (hp a1).2.2)), Or.inl rfl⟩
  · rintro a0 a1 r' rfl h0 h3 h4 h5
    rw [mapD_trueA hmz h0]
    have hp := pgSz_iffA f.size
    simp only [List.map_cons]
    rw [run_liftME_congrA (exFl_bodyA _ _ _ _ _ _ _ _ _ (asidOf_ne0A h16 h0) h3
      (fun h => h.elim (fun h' => absurd ((hp a0).1.1 h') (by omega)) (fun h' => absurd ((hp a1).2.1 h') (by omega))))]
    exact hk a0 a1 h3 h0 h4 h5

end adapt

/-! ## The mapping checks and the rights -/

section me
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

/-- What `mapped_entry` in l4v's tables says (module docstring). -/
abbrev MeS1A (σ : Fl4SpecA64.State Unit) (mem : U64 → U64) (w : U64) (f : vspace.FrameCap) :
    Option vspace.PtSlot → Prop
  | none => ∀ sz pte, Fl4SpecA64.lookupFramePte (specPtr w) f.vaddr.bv (Fl4SpecA64.ptesOf σ) = some (sz, pte) →
      ¬ (sz = frameSizeOfA f.size ∧ Fl4SpecA64.pteBaseAddr pte = Fl4SpecA64.addrFromPPtr (specPtr f.ptr))
  | some lu => ∃ pte, Fl4SpecA64.lookupFramePte (specPtr w) f.vaddr.bv (Fl4SpecA64.ptesOf σ) =
      some (frameSizeOfA f.size, pte) ∧ Fl4SpecA64.pteBaseAddr pte = Fl4SpecA64.addrFromPPtr (specPtr f.ptr) ∧
      (pte.pteRights = Fl4SpecA64.vmReadWrite ↔ apA (mem lu.slot) = 1)

set_option maxHeartbeats 2000000 in
/-- **FL4's `mapped_entry` in l4v's tables** (module docstring). -/
theorem mapped_entry_s1A {s : S} (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) {w : U64} (hw : w ∈ Tb)
    (h0 : Lv w = 0) (hreach : VsReachA Pp Tb Y (L.mem s) (L.ksb s) w) (f : vspace.FrameCap) :
    vspace.mapped_entry st s f w ⦃ o => MeS1A σ (L.mem s) w f o ⦄ := by
  unfold vspace.mapped_entry
  refine WP.spec_bind (lookup_pt_slotA R hw h0 hreach f.vaddr) fun lu ⟨p, hp, l, hl3, hsh, hlv, hsl, _, hLs, hreachP⟩ => ?_
  rw [L.read_eq, bind_ok, page_shift_eqA, bind_ok]
  obtain ⟨tq, hkq, htq, hrq⟩ := R.pt p hp
  have hidx := idxA_lt f.vaddr lu.shift
  have hpte := ptesOf_atA hkq (ptT := Fl4SpecA64.levelType (lvA l))
    (by rw [htq, levelType_lvA hl3]; congr 1; omega) (R.al_mod hp) hidx
  rw [← hsl] at hpte
  have hpre : PteRelA Tb Lv (Lv p) (L.mem s lu.slot) (Fl4SpecA64.ptApply tq (idxA f.vaddr lu.shift).bv) := by
    rw [hsl]; exact hrq hreachP _ hidx
  generalize Fl4SpecA64.ptApply tq (idxA f.vaddr lu.shift).bv = pte at hpte hpre
  have hLF := lookupFramePte_atA hLs hpte
  have hm := pageMatchA hpre f.ptr
  have hfound : ∀ sz' pte', Fl4SpecA64.lookupFramePte (specPtr w) f.vaddr.bv (Fl4SpecA64.ptesOf σ) = some (sz', pte') →
      sz' = frameSizeOfA f.size ∧ Fl4SpecA64.pteBaseAddr pte' = Fl4SpecA64.addrFromPPtr (specPtr f.ptr) →
      lu.shift = psA f.size ∧ pte.isPagePTE = true ∧ Fl4SpecA64.pptrFromPte pte = specPtr f.ptr := by
    intro sz' pte' hL hc'
    obtain ⟨hsz, hb⟩ := hc'
    rw [hLF] at hL
    by_cases hc : pte.isPagePTE = true ∧ lvA l ≤ 2
    · rw [if_pos hc] at hL
      simp only [Option.some.injEq, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      have hl2 : l ≤ 2 := (lvA_le2 hl3).1 hc.2
      refine ⟨UScalar.eq_of_val_eq ?_, hc.1, (base_iffA _ _).1 hb⟩
      rw [hsh]; exact (vmsz_iffA hl2 f.size).1 hsz
    · rw [if_neg hc] at hL; cases hL
  by_cases hs : lu.shift = psA f.size
  swap
  · rw [if_pos (bne_iff_ne.2 hs)]
    refine (WP.spec_ok _).2 ?_
    intro sz' pte' hL hc
    exact hs (hfound sz' pte' hL hc).1
  rw [if_neg (by rw [hs, bne_self_eq_false]; exact Bool.false_ne_true),
    is_page_shA (k := Lv p) (by rw [hsh]; omega) (by omega), bind_ok]
  by_cases hb : isPageA (L.mem s lu.slot) (Lv p) = true
  swap
  · rw [if_neg hb]
    refine (WP.spec_ok _).2 ?_
    intro sz' pte' hL hc
    obtain ⟨-, h1, h2⟩ := hfound sz' pte' hL hc
    exact hb (hm.1 ⟨h1, h2⟩).1
  rw [if_pos hb, page_base_shA (k := Lv p) (by rw [hsh]; unfold shiftA; omega), bind_ok,
    show layout.paddr f.ptr = ok (core.num.U64.wrapping_sub f.ptr layout.PPTR_BASE) from rfl, bind_ok]
  by_cases hq : (⟨pageBaseA (L.mem s lu.slot) (Lv p)⟩ : U64) = core.num.U64.wrapping_sub f.ptr layout.PPTR_BASE
  swap
  · rw [if_pos (bne_iff_ne.2 hq)]
    refine (WP.spec_ok _).2 ?_
    intro sz' pte' hL hc
    obtain ⟨-, h1, h2⟩ := hfound sz' pte' hL hc
    exact hq (hm.1 ⟨h1, h2⟩).2
  rw [if_neg (by rw [hq, bne_self_eq_false]; exact Bool.false_ne_true)]
  obtain ⟨hpg, hpp⟩ := hm.2 ⟨hb, hq⟩
  have hl2 : l ≤ 2 := by
    have h1 := psA_valA f.size
    have h' := congrArg UScalar.val hs
    rw [hsh] at h'
    omega
  have hsz : Fl4SpecA64.vmsizeOfLevel (lvA l) = frameSizeOfA f.size :=
    (vmsz_iffA hl2 f.size).2 (by rw [← hsh, hs])
  refine (WP.spec_ok _).2 ⟨pte, ?_, (base_iffA _ _).2 hpp, ?_⟩
  · rw [hLF, if_pos ⟨hpg, (lvA_le2 hl3).2 hl2⟩, hsz]
  · cases pte with
    | invalidPTE => simp [Fl4SpecA64.PTE.isPagePTE] at hpg
    | pageTablePTE _ => simp [Fl4SpecA64.PTE.isPagePTE] at hpg
    | pagePTE pa sm at' rt =>
      obtain ⟨-, -, -, -, -, -, -, hrt, -⟩ := hpre
      show rt = _ ↔ _
      rw [hrt]; exact pteRights_rwA _

/-- **`extMappedEntry` from a related lookup position: FL4's three checks** (module docstring). -/
theorem extMatchE {G : U64 → Nat → Prop} {Top : U64 → Fl4SpecA64.ExtSlot → Nat → Prop} {mem : U64 → U64}
    (hG : GoodTabE G mem σ) (hTo : TopOkE G Top mem σ) {k : Fl4SpecA64.ExtRootKind} {r : Fl4SpecA64.ObjRef}
    {va : U64} {W : Fl4SpecA64.ExtPos} (hW : Fl4SpecA64.extLookupSlot σ k.geom r va.bv = W) {lsh lsl : U64}
    (hp : WkPostE G Top W (lsh, lsl)) (ptr : U64) (sz : capability.FrameSize) :
    Fl4SpecA64.extMappedEntry σ k r (specPtr ptr) (frameSizeOfA sz) va.bv =
      if lsh = psA sz ∧ isPgE (mem lsl) lsh.val = true ∧
          (⟨baseShE (mem lsl) lsh.val⟩ : U64) = core.num.U64.wrapping_sub ptr layout.PPTR_BASE
      then some (W, Fl4SpecA64.ExtSlot.read σ W.slot) else none := by
  obtain ⟨hWs, hsr⟩ := hp
  simp only at hWs hsr
  obtain ⟨-, -, hd⟩ := descAtE hG hTo hsr
  rw [hWs] at hd
  have hm := pageMatchE hd ptr
  unfold Fl4SpecA64.extMappedEntry
  dsimp only
  rw [hW]
  by_cases hc : lsh = psA sz ∧ isPgE (mem lsl) lsh.val = true ∧
      (⟨baseShE (mem lsl) lsh.val⟩ : U64) = core.num.U64.wrapping_sub ptr layout.PPTR_BASE
  · rw [if_pos hc, if_pos ⟨by rw [hWs, hc.1, pbfs_eqA], (hm.2 hc.2).1, (hm.2 hc.2).2⟩]
  · rw [if_neg hc, if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hc ⟨UScalar.eq_of_val_eq (by rw [← hWs, h1, pbfs_eqA]), hm.1 ⟨h2, h3⟩⟩

/-- A window-walk slot's rights (module docstring). -/
theorem rightsHiE {mem : U64 → U64} {ksb : U64} (R : VsRelA Pp Tb Lv X Y mem ksb σ) {x : U64}
    {sl : Fl4SpecA64.ExtSlot} {sh : Nat} (h : SlotRelE (G1ReachE Pp Tb Y Lv mem ksb) (TopHiReachE Pp Y mem ksb) x sl sh)
    (hp : (Fl4SpecA64.ExtSlot.read σ sl).isPagePTE = true) :
    ((Fl4SpecA64.ExtSlot.read σ sl).pteRights = Fl4SpecA64.vmReadWrite ↔ apA (mem x) = 1) := by
  rcases h with ⟨t, i, ⟨⟨ht, h1, -⟩, hreach⟩, hi, rfl, rfl⟩ | ⟨y, j, hy, hact, hj, rfl, rfl, -⟩
  · obtain ⟨pt, hk, hty, he⟩ := R.pt t ht
    have h3 := R.lv t ht
    have hty' : Fl4SpecA64.ptType pt = .normalPtT := by rw [hty]; unfold ptTyA; rw [if_neg (by omega)]
    rw [readPtE hk hty' (R.al_mod ht) hi] at hp ⊢
    have hr := he hreach i hi
    generalize Fl4SpecA64.ptApply pt i.bv = pte at hp hr ⊢
    cases pte with
    | invalidPTE => simp [Fl4SpecA64.PTE.isPagePTE] at hp
    | pageTablePTE _ => simp [Fl4SpecA64.PTE.isPagePTE] at hp
    | pagePTE pa sm at' rt =>
      obtain ⟨-, -, -, -, -, -, -, hrt, -⟩ := hr
      show rt = _ ↔ _
      rw [hrt]; exact pteRights_rwA _
  · obtain ⟨l1, hk, he⟩ := R.high y hy
    have e2 : Fl4SpecA64.ExtSlot.read σ (.root (specPtr y) j.val) = l1 ⟨j.val, hj⟩ := by
      rw [readRootE hk]
      show (if h : j.val < 512 then l1 ⟨j.val, h⟩ else .invalidPTE) = _
      rw [dif_pos hj]
    rw [e2] at hp ⊢
    have hr := he hact j hj
    generalize l1 ⟨j.val, hj⟩ = pte at hp hr ⊢
    cases pte with
    | invalidPTE => simp [Fl4SpecA64.PTE.isPagePTE] at hp
    | pageTablePTE _ => simp [Fl4SpecA64.PTE.isPagePTE] at hp
    | pagePTE pa sm at' rt =>
      obtain ⟨-, -, -, -, -, -, -, hrt, -⟩ := hr
      show rt = _ ↔ _
      rw [hrt]; exact pteRights_rwA _

theorem s2Rights_rwE (w : U64) : s2RightsE w = Fl4SpecA64.vmReadWrite ↔ apA w = 3 := by
  unfold s2RightsE
  by_cases h3 : apA w = 3
  · rw [if_pos h3]; exact iff_of_true rfl h3
  · rw [if_neg h3]
    refine iff_of_false (fun h => ?_) h3
    have hw : Fl4SpecA64.Rights.allowWrite ∈ Fl4SpecA64.vmReadWrite := by simp [Fl4SpecA64.vmReadWrite]
    rw [← h] at hw
    split at hw <;> simp [Fl4SpecA64.vmReadOnly, Fl4SpecA64.vmKernelOnly] at hw

/-- A Stage-2 walk slot's rights (module docstring). -/
theorem rightsS2E {mem : U64 → U64} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) {x : U64}
    {sl : Fl4SpecA64.ExtSlot} {sh : Nat} (h : SlotRelE (G2ReachE Pp X T2 Sh2 mem σ) (TopS2ReachE Pp X σ) x sl sh)
    (hp : (Fl4SpecA64.ExtSlot.read σ sl).isPagePTE = true) :
    ((Fl4SpecA64.ExtSlot.read σ sl).pteRights = Fl4SpecA64.vmReadWrite ↔ apA (mem x) = 3) := by
  rcases h with ⟨t, i, ⟨⟨ht, -⟩, hreach⟩, hi, rfl, rfl⟩ | ⟨r, j, hr, hact, hj, rfl, rfl, -⟩
  · obtain ⟨pt, hk, hty, he⟩ := E.s2pt t ht
    rw [readPtE hk hty (Nat.mod_eq_zero_of_dvd (E.tal t ht)) hi] at hp ⊢
    have hr := (he hreach i hi).2
    generalize Fl4SpecA64.ptApply pt i.bv = pte at hp hr ⊢
    cases pte with
    | invalidPTE => simp [Fl4SpecA64.PTE.isPagePTE] at hp
    | pageTablePTE _ => simp [Fl4SpecA64.PTE.isPagePTE] at hp
    | pagePTE pa sm at' rt =>
      obtain ⟨-, hrt, -⟩ := hr
      show rt = _ ↔ _
      rw [hrt]; exact s2Rights_rwE _
  · obtain ⟨-, -, h1k, -, -⟩ := s2GeomNumE
    have hj1 : j.val < 1024 := by omega
    obtain ⟨es, hk, he⟩ := E.s2root r hr
    have e2 : Fl4SpecA64.ExtSlot.read σ (.root (specPtr r) j.val) = es ⟨j.val, hj1⟩ := by
      rw [readRootE hk]
      show (if h : j.val < 1024 then es ⟨j.val, h⟩ else .invalidPTE) = _
      rw [dif_pos hj1]
    rw [e2] at hp ⊢
    have hr' := (he hact j hj1 hj).2
    generalize es ⟨j.val, hj1⟩ = pte at hp hr' ⊢
    cases pte with
    | invalidPTE => simp [Fl4SpecA64.PTE.isPagePTE] at hp
    | pageTablePTE _ => simp [Fl4SpecA64.PTE.isPagePTE] at hp
    | pagePTE pa sm at' rt =>
      obtain ⟨-, hrt, -⟩ := hr'
      show rt = _ ↔ _
      rw [hrt]; exact s2Rights_rwE _

/-- FL4's `s2_rights_of` is read-write iff `S2AP` is 3. -/
theorem s2_rights_ofE (e : U64) : ∃ r, ept.s2_rights_of e = ok r ∧ (r = capability.VM_READ_WRITE ↔ apA e = 3) := by
  have hs : (e >>> 6#i32) ⦃ t => t.val = e.val >>> 6 ⦄ := by
    step as ⟨t', h1, h2⟩
    simpa using h1
  obtain ⟨t, ht, htv⟩ := spec_ex_fd hs
  have hv : (t &&& 3#u64).val = apA e := by
    rw [and3_valA, htv, Nat.shiftRight_eq_div_pow]; rfl
  have h13 : capability.VM_READ_ONLY ≠ capability.VM_READ_WRITE := by
    unfold capability.VM_READ_ONLY capability.VM_READ_WRITE; decide
  have h12 : capability.VM_KERNEL_ONLY ≠ capability.VM_READ_WRITE := by
    unfold capability.VM_KERNEL_ONLY capability.VM_READ_WRITE; decide
  unfold ept.s2_rights_of
  rw [ht, bind_ok]
  simp only [lift, bind_ok]
  by_cases h1 : apA e = 3
  · rw [if_pos (UScalar.eq_of_val_eq (by rw [hv, h1]; rfl))]
    exact ⟨_, rfl, iff_of_true rfl h1⟩
  · rw [if_neg (fun h => h1 (by rw [← hv, h]; rfl))]
    split
    · exact ⟨_, rfl, iff_of_false h13 h1⟩
    · exact ⟨_, rfl, iff_of_false h12 h1⟩

/-- What `mapped_entry` from an FL4 root says (module docstring). -/
abbrev MeExA (σ : Fl4SpecA64.State Unit) (k : Fl4SpecA64.ExtRootKind) (mem : U64 → U64) (r : Fl4SpecA64.ObjRef)
    (f : vspace.FrameCap) (Q : U64 → Prop) : Option vspace.PtSlot → Prop
  | none => (if Fl4SpecA64.extVaOk k f.vaddr.bv then Fl4SpecA64.extMappedEntry σ k r (specPtr f.ptr)
      (frameSizeOfA f.size) f.vaddr.bv else none) = none
  | some lu => ∃ pos pte, (if Fl4SpecA64.extVaOk k f.vaddr.bv then Fl4SpecA64.extMappedEntry σ k r (specPtr f.ptr)
      (frameSizeOfA f.size) f.vaddr.bv else none) = some (pos, pte) ∧
      (pte.pteRights = Fl4SpecA64.vmReadWrite ↔ Q (mem lu.slot))

set_option maxHeartbeats 4000000 in
/-- **FL4's `mapped_entry` from a high window** (module docstring). -/
theorem mapped_entry_hiE {s : S} (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ) {y : U64} (hy : y ∈ Y)
    (hact : ActiveHighRootA (L.mem s) (L.ksb s) Pp y) (f : vspace.FrameCap) (hva : VaOkE f.vaddr) :
    vspace.mapped_entry st s f y ⦃ o => MeExA σ .high (L.mem s) (specPtr y) f (fun w => apA w = 1) o ⦄ := by
  unfold vspace.mapped_entry
  rcases vaIdxE hva with hlo | hhi
  · have hne : (39#u64 : U64) ≠ psA f.size := fun e => by
      have h39 : (psA f.size).val = 39 := by rw [← e]; rfl
      rcases psA_valA f.size with h | h | h <;> omega
    rw [lookup_l0_zeroE (E.wlo _ hy _ hlo), bind_ok, L.read_eq, bind_ok, page_shift_eqA, bind_ok]
    dsimp only
    rw [if_pos (bne_iff_ne.2 hne)]
    exact (WP.spec_ok _).2 (if_neg (extVaOk_loE hlo))
  obtain ⟨hb0, hb1, htab⟩ := E.wl0 _ hy
  have hP0 : True → (L.mem s (peAF y (idxA f.vaddr 39#u64)) &&& 3#u64) = 3#u64 ∧
      ∀ s1 l1 : U64, s1.val = 30 → l1.val = 2 →
        WkE (G1ReachE Pp Tb Y Lv (L.mem s) (L.ksb s)) (TopHiReachE Pp Y (L.mem s) (L.ksb s)) σ f.vaddr
        (Fl4SpecA64.extLookupSlot σ Fl4SpecA64.ExtRootKind.high.geom (specPtr y) f.vaddr.bv)
        (s1, peAF (dTabA (L.mem s (peAF y (idxA f.vaddr 39#u64)))) (idxA f.vaddr s1), l1) := fun _ => by
    rw [hhi]
    refine ⟨(and3_bitsA _).2 ⟨hb0, hb1⟩, fun s1 l1 hs1 hl1 => ⟨Fl4SpecA64.extTopPos Fl4SpecA64.ExtRootKind.high.geom
      (specPtr y) f.vaddr.bv, by rw [hl1]; rfl, hs1.symm, Or.inr ⟨y, idxA f.vaddr s1, hy, hact, idxA_lt _ _,
        by rw [htab], ?_, rfl⟩⟩⟩
    show Fl4SpecA64.ExtSlot.root _ ((f.vaddr.bv.toNat >>> 30) % (511 + 1)) = _
    rw [idxA_val, hs1, Nat.shiftRight_eq_div_pow]
    rfl
  obtain ⟨⟨lsh, lsl⟩, hlu, hpost⟩ := spec_ex_fd (lookup_loopE (st := st) R.goodE (topOkHiE R) f.vaddr _ True _ hP0
    39#u64 _ 3#u64 (Or.inr ⟨trivial, rfl⟩))
  have hlk : vspace.lookup_pt_slot st s y f.vaddr = ok { slot := lsl, shift := lsh } := by
    unfold vspace.lookup_pt_slot
    rw [show vspace.TOP_LEVEL_SHIFT = 39#u64 by unfold vspace.TOP_LEVEL_SHIFT; rfl, entry_addr_eqA _ _ _ (by simp),
      bind_ok, hlu, bind_ok]
    all_goals rfl
  rw [hlk, bind_ok, L.read_eq, bind_ok, page_shift_eqA, bind_ok]
  dsimp only
  have hme := extMatchE (k := .high) (r := specPtr y) (va := f.vaddr) R.goodE (topOkHiE R) rfl hpost f.ptr f.size
  have hok := extVaOk_hiE hhi
  obtain ⟨hWs, hsr⟩ := hpost
  simp only at hWs hsr
  obtain ⟨h12, h39, hd⟩ := descAtE R.goodE (topOkHiE R) hsr
  rw [hWs] at h12 h39 hd
  by_cases hs : lsh = psA f.size
  swap
  · rw [if_pos (bne_iff_ne.2 hs)]
    exact (WP.spec_ok _).2 (by show _ = none; rw [if_pos hok, hme, if_neg (fun h => hs h.1)])
  rw [if_neg (by rw [hs, bne_self_eq_false]; exact Bool.false_ne_true), is_pageE, bind_ok]
  by_cases hb : isPgE (L.mem s lsl) lsh.val = true
  swap
  · rw [if_neg hb]
    exact (WP.spec_ok _).2 (by show _ = none; rw [if_pos hok, hme, if_neg (fun h => hb h.2.1)])
  rw [if_pos hb, page_baseE _ _ (by omega), bind_ok,
    show layout.paddr f.ptr = ok (core.num.U64.wrapping_sub f.ptr layout.PPTR_BASE) from rfl, bind_ok]
  by_cases hq : (⟨baseShE (L.mem s lsl) lsh.val⟩ : U64) = core.num.U64.wrapping_sub f.ptr layout.PPTR_BASE
  swap
  · rw [if_pos (bne_iff_ne.2 hq)]
    exact (WP.spec_ok _).2 (by show _ = none; rw [if_pos hok, hme, if_neg (fun h => hq h.2.2)])
  rw [if_neg (by rw [hq, bne_self_eq_false]; exact Bool.false_ne_true)]
  have hpg := ((pageMatchE hd f.ptr).2 ⟨hb, hq⟩).1
  exact (WP.spec_ok _).2 ⟨_, _, by rw [if_pos hok, hme, if_pos ⟨hs, hb, hq⟩], rightsHiE R hsr hpg⟩

end me

/-! ## The arms -/

section arms
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}
variable {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}

set_option maxHeartbeats 4000000 in
/-- **No root or a Stage-1 root** (module docstring). -/
theorem fl_s1JA {ar : machine.Arch A} (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTr : TreeA st OS Z.G.chains Z.G.par s) (lbl : U64) (hl : 51 ≤ lbl.val ∧ lbl.val ≤ 54)
    (f : vspace.FrameCap) (hfe : f.is_ept = false) (h16 : f.asid.val < 65536)
    (hk : Fl4SpecA64.asidRootKind σ (asidOfA f.asid) = none ∨
      Fl4SpecA64.asidRootKind σ (asidOfA f.asid) = some .stage1) (a0 a1 : U64) (h3 : ¬ a1 ≤ a0) :
    flTailF st ar s a lbl f (L.curW s) a0 a1 ⦃ res => VsTopPostA (L := L) AR Z OS m σ
      ((Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.spec (frFlTailA (Fl4SpecA64.specLabelWord (labNA lbl.val))
        a0.bv a1.bv (specPtr f.ptr) (frameSizeOfA f.size) f.vaddr.bv (asidOfA f.asid))).run σ) s a res ⦄ := by
  have R := E.j.1.vs
  have hX := E.j.2.2.1.obj
  have hS1 : ∀ r, Fl4SpecA64.vspaceForAsid (asidOfA f.asid) σ = some r → Fl4SpecA64.rootKindAt σ r = .stage1 :=
    fun r hv => by
      rcases hk with h | h <;> rw [asidRootKind_ofE hv] at h
      · cases h
      · exact Option.some.inj h
  unfold flTailF
  rw [if_neg (by rw [hfe]; exact Bool.false_ne_true)]
  obtain ⟨r, hr, hrel, herr⟩ := spec_ex_fd (WP.spec_and (find_asid_rawA (st := st) R h16)
    (find_asid_raw_errA (st := st) s h16))
  rcases r with w | e
  · obtain ⟨hTag, hwT, hw0, hv⟩ := raw_s1A R hX hS1 hrel
    rw [frame_root_s1A hr hTag, bind_ok]
    dsimp only
    have hrun : (Fl4SpecA64.lookupErrorOnFailure (Z := Unit) false (Fl4SpecA64.findVspaceForAsid (asidOfA f.asid))).run σ =
        ({(.ok (specPtr w), σ)}, False) := lefo_okA (findVs_runA hv (hS1 _ hv))
    have hT2 := frFlTail_okA (lab := Fl4SpecA64.specLabelWord (labNA lbl.val)) (a0 := a0.bv) (a1 := a1.bv)
      (p := specPtr f.ptr) (pgsz := frameSizeOfA f.size) (v := f.vaddr.bv) hrun
    refine WP.spec_bind (mapped_entry_s1A R hwT hw0 (vsReachA_of_vspaceForAsid R hX hwT hv) f) fun o ho => ?_
    rcases o with _ | lu
    · simp only [error.invalid_cap, bind_ok, WP.spec_ok]
      refine ⟨rfl, rfl, .invalidCapability 0, run_liftME_errA (hT2.trans ?_), Or.inr ⟨0#u64, rfl, rfl⟩⟩
      cases hL : Fl4SpecA64.lookupFramePte (specPtr w) f.vaddr.bv (Fl4SpecA64.ptesOf σ) with
      | none => exact frFF_noneA
      | some x =>
        obtain ⟨sz', pte'⟩ := x
        exact frFF_misA (ho sz' pte' hL)
    obtain ⟨pte, hL, hbase, hrw⟩ := ho
    rw [hL] at hT2
    dsimp only
    rw [is_inv_frA hl, bind_ok]
    obtain ⟨x, hkx, hst, hset, J1, T1, C1⟩ := restart_onlyJA E RS hTr
    obtain ⟨c, hc⟩ := page_cache_op_okA lbl
    obtain ⟨d, hd, -⟩ := spec_ex_fd (U64.sub_spec (x := a1) (y := a0) (by scalar_tac))
    have hinvI := (labNA_frFlA lbl.val hl.1 hl.2).2.1
    obtain ⟨σ', hp', hms⟩ := perfPgFl_memA (Fl4SpecA64.labelToFlushType (Fl4SpecA64.specLabelWord (labNA lbl.val)))
      (f.vaddr.bv + a0.bv) (f.vaddr.bv + a1.bv - 1) (Fl4SpecA64.addrFromPPtr (specPtr f.ptr) + a0.bv) (specPtr w)
      (asidOfA f.asid) (stUpdA σ σ.curThread x .restart)
    have hTC : CarryA Z (L.mem s) σ → CarryA Z (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) σ' :=
      fun C => (C1 C).of_tyA (TyKeepA.of_kheap (by obtain ⟨ms, rfl⟩ := hms; rfl))
    have hpa : layout.paddr f.ptr = ok (core.num.U64.wrapping_sub f.ptr layout.PPTR_BASE) := rfl
    by_cases hinv : lbl.val = 52
    · rw [if_pos (decide_eq_true hinv)]
      obtain ⟨r, hr', hriff⟩ := rights_ofA (L.mem s lu.slot)
      rw [L.read_eq, bind_ok, hr', bind_ok]
      by_cases hrr : r = capability.VM_READ_WRITE
      · rw [if_neg (show ¬ ((r != capability.VM_READ_WRITE) = true) by
          rw [hrr, bne_self_eq_false]; exact Bool.false_ne_true), hst, bind_ok, hpa, bind_ok]
        simp only [lift, bind_ok, hc, hd]
        exact WP.spec_bind (K.cacheOp a Z.hw _ _ _ _ _ _ J1.1.ar) fun a' ha' => (WP.spec_ok _).2
          ⟨_, okD_memA (run_liftME_okA (hT2.trans (frFF_okA ⟨rfl, hbase⟩
            (fun h => h.2 (hrw.2 (hriff.1 hrr)))))), _, hset, σ', [], mem_archPgA hp', Z, rfl, rfl,
            (J1.of_arA ha').of_msA hms, T1, hTC⟩
      · rw [if_pos (bne_iff_ne.2 hrr)]
        simp only [error.illegal, bind_ok, WP.spec_ok]
        exact ⟨rfl, rfl, .illegalOperation, run_liftME_errA (hT2.trans (frFF_rightsA ⟨rfl, hbase⟩
          ⟨hinvI.2 hinv, fun h => hrr (hriff.2 (hrw.1 h))⟩)), Or.inl trivial⟩
    · rw [if_neg (by simpa using hinv), hst, bind_ok, hpa, bind_ok]
      simp only [lift, bind_ok, hc, hd]
      exact WP.spec_bind (K.cacheOp a Z.hw _ _ _ _ _ _ J1.1.ar) fun a' ha' => (WP.spec_ok _).2
        ⟨_, okD_memA (run_liftME_okA (hT2.trans (frFF_okA ⟨rfl, hbase⟩ (fun h => hinv (hinvI.1 h.1))))), _, hset,
          σ', [], mem_archPgA hp', Z, rfl, rfl, (J1.of_arA ha').of_msA hms, T1, hTC⟩
  · rw [frame_root_errA hr, bind_ok]
    dsimp only
    obtain rfl := herr e rfl
    have hn : Fl4SpecA64.vspaceForAsid (asidOfA f.asid) σ = none := hrel
    exact (WP.spec_ok _).2 ⟨rfl, rfl, .failedLookup false .invalidRoot,
      run_liftME_errA (frFlTail_errA (findVs_noneA hn)), Or.inl ⟨rfl, trivial⟩⟩

set_option maxHeartbeats 4000000 in
/-- **A high window** (module docstring). -/
theorem fl_hiJA {ar : machine.Arch A} (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTr : TreeA st OS Z.G.chains Z.G.par s) (lbl : U64) (hl : 51 ≤ lbl.val ∧ lbl.val ≤ 54)
    (f : vspace.FrameCap) (hfe : f.is_ept = false) (h16 : f.asid.val < 65536)
    (hk : Fl4SpecA64.asidRootKind σ (asidOfA f.asid) = some .high) (hva : VaOkE f.vaddr) (a0 a1 : U64)
    (h3 : ¬ a1 ≤ a0) :
    flTailF st ar s a lbl f (L.curW s) a0 a1 ⦃ res => VsTopPostA (L := L) AR Z OS m σ
      ((Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.extVSpace (exFlTailA .high
        (Fl4SpecA64.specLabelWord (labNA lbl.val)) a0.bv a1.bv (specPtr f.ptr) (frameSizeOfA f.size) f.is_device
        (asidOfA f.asid) f.vaddr.bv)).run σ) s a res ⦄ := by
  have R := E.j.1.vs
  have EX := E.j.1.ext
  have hX := E.j.2.2.1.obj
  unfold flTailF
  rw [if_neg (by rw [hfe]; exact Bool.false_ne_true)]
  obtain ⟨r, hr, hrel⟩ := spec_ex_fd (find_asid_rawA (st := st) R h16)
  obtain ⟨y0, hv0, hk0⟩ := asidRootKind_someX hk
  rcases r with w | e
  swap
  · have hn : Fl4SpecA64.vspaceForAsid (asidOfA f.asid) σ = none := hrel
    rw [hn] at hv0; cases hv0
  obtain ⟨hv, hkind⟩ := rawKindE R hX hrel
  have hv' : Fl4SpecA64.vspaceForAsid (asidOfA f.asid) σ = some (specPtr (untagA w)) := hv
  rw [hv'] at hv0
  cases hv0
  rcases hkind with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨ht2, hy, -⟩
  · rw [h] at hk0; cases hk0
  · rw [h] at hk0; cases hk0
  rw [frame_root_hiA hr ht2, bind_ok]
  dsimp only
  have hT2 := exFlTail_okA (k := .high) (lab := Fl4SpecA64.specLabelWord (labNA lbl.val)) (a0 := a0.bv)
    (a1 := a1.bv) (p := specPtr f.ptr) (sz := frameSizeOfA f.size) (dev := f.is_device) (v := f.vaddr.bv)
    (extRootResX_okX hv' hk0)
  refine WP.spec_bind (mapped_entry_hiE R EX hy (activeHighRootA_of_vspaceForAsid R hX hy hv') f hva) fun o ho => ?_
  rcases o with _ | lu
  · simp only [error.invalid_cap, bind_ok, WP.spec_ok]
    exact ⟨rfl, rfl, .invalidCapability 0, run_liftME_errA (hT2.trans (by rw [show _ = none from ho]; exact exFF_noneA)),
      Or.inr ⟨0#u64, rfl, rfl⟩⟩
  obtain ⟨pos, pte, hme, hrw⟩ := ho
  rw [hme] at hT2
  dsimp only
  rw [is_inv_frA hl, bind_ok]
  obtain ⟨x, hkx, hst, hset, J1, T1, C1⟩ := restart_onlyJA E RS hTr
  obtain ⟨c, hc⟩ := page_cache_op_okA lbl
  obtain ⟨d, hd, -⟩ := spec_ex_fd (U64.sub_spec (x := a1) (y := a0) (by scalar_tac))
  have hinvI := (labNA_frFlA lbl.val hl.1 hl.2).2.1
  obtain ⟨σ', hp', hms⟩ := perfExtFl_memA (.vspaceFlush (Fl4SpecA64.labelToFlushType
    (Fl4SpecA64.specLabelWord (labNA lbl.val))) (f.vaddr.bv + a0.bv) (f.vaddr.bv + a1.bv - 1)
    (Fl4SpecA64.addrFromPPtr (specPtr f.ptr) + a0.bv) (specPtr (untagA w)) (asidOfA f.asid))
    (stUpdA σ σ.curThread x .restart)
  have hTC : CarryA Z (L.mem s) σ → CarryA Z (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) σ' :=
    fun C => (C1 C).of_tyA (TyKeepA.of_kheap (by obtain ⟨ms, rfl⟩ := hms; rfl))
  have hpa : layout.paddr f.ptr = ok (core.num.U64.wrapping_sub f.ptr layout.PPTR_BASE) := rfl
  have hk2 : ¬ (Fl4SpecA64.ExtRootKind.high = .stage2 ∧ f.is_device = true) := fun h => by cases h.1
  by_cases hinv : lbl.val = 52
  · rw [if_pos (decide_eq_true hinv)]
    obtain ⟨r, hr', hriff⟩ := rights_ofA (L.mem s lu.slot)
    rw [L.read_eq, bind_ok, hr', bind_ok]
    by_cases hrr : r = capability.VM_READ_WRITE
    · rw [if_neg (show ¬ ((r != capability.VM_READ_WRITE) = true) by
        rw [hrr, bne_self_eq_false]; exact Bool.false_ne_true), hst, bind_ok, hpa, bind_ok]
      simp only [lift, bind_ok, hc, hd]
      exact WP.spec_bind (K.cacheOp a Z.hw _ _ _ _ _ _ J1.1.ar) fun a' ha' => (WP.spec_ok _).2
        ⟨_, okD_memA (run_liftME_okA (hT2.trans (exFF_okA (fun h => h.2 (hrw.2 (hriff.1 hrr))) hk2))), _, hset, σ',
          [], mem_archExtA hp', Z, rfl, rfl, (J1.of_arA ha').of_msA hms, T1, hTC⟩
    · rw [if_pos (bne_iff_ne.2 hrr)]
      simp only [error.illegal, bind_ok, WP.spec_ok]
      exact ⟨rfl, rfl, .illegalOperation, run_liftME_errA (hT2.trans (exFF_rightsA
        ⟨hinvI.2 hinv, fun h => hrr (hriff.2 (hrw.1 h))⟩)), Or.inl trivial⟩
  · rw [if_neg (by simpa using hinv), hst, bind_ok, hpa, bind_ok]
    simp only [lift, bind_ok, hc, hd]
    exact WP.spec_bind (K.cacheOp a Z.hw _ _ _ _ _ _ J1.1.ar) fun a' ha' => (WP.spec_ok _).2
      ⟨_, okD_memA (run_liftME_okA (hT2.trans (exFF_okA (fun h => hinv (hinvI.1 h.1)) hk2))), _, hset,
        σ', [], mem_archExtA hp', Z, rfl, rfl, (J1.of_arA ha').of_msA hms, T1, hTC⟩

/-- **A plain frame on a Stage-2 ASID** (module docstring). -/
theorem fl_hiS2JA {ar : machine.Arch A} (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (lbl : U64)
    (f : vspace.FrameCap) (hfe : f.is_ept = false) (h16 : f.asid.val < 65536)
    (hk : Fl4SpecA64.asidRootKind σ (asidOfA f.asid) = some .stage2) (a0 a1 : U64) :
    flTailF st ar s a lbl f (L.curW s) a0 a1 ⦃ res => VsTopPostA (L := L) AR Z OS m σ
      ((Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.extVSpace (exFlTailA .high
        (Fl4SpecA64.specLabelWord (labNA lbl.val)) a0.bv a1.bv (specPtr f.ptr) (frameSizeOfA f.size) f.is_device
        (asidOfA f.asid) f.vaddr.bv)).run σ) s a res ⦄ := by
  have R := E.j.1.vs
  have hX := E.j.2.2.1.obj
  unfold flTailF
  rw [if_neg (by rw [hfe]; exact Bool.false_ne_true)]
  obtain ⟨r, hr, hrel⟩ := spec_ex_fd (find_asid_rawA (st := st) R h16)
  obtain ⟨y0, hv0, hk0⟩ := asidRootKind_someX hk
  rcases r with w | e
  swap
  · have hn : Fl4SpecA64.vspaceForAsid (asidOfA f.asid) σ = none := hrel
    rw [hn] at hv0; cases hv0
  obtain ⟨hv, hkind⟩ := rawKindE R hX hrel
  have hv' : Fl4SpecA64.vspaceForAsid (asidOfA f.asid) σ = some (specPtr (untagA w)) := hv
  rw [hv'] at hv0
  cases hv0
  rcases hkind with ⟨-, h⟩ | ⟨ht1, -, -⟩ | ⟨-, -, h⟩
  · rw [h] at hk0; cases hk0
  · rw [frame_root_s2A hr ht1, bind_ok]
    dsimp only
    exact (WP.spec_ok _).2 ⟨rfl, rfl, .failedLookup false .invalidRoot,
      run_liftME_errA (exFlTail_errA (extRootResX_errX hv' (by rw [hk0]; exact fun h => by cases h))),
      Or.inl ⟨rfl, trivial⟩⟩
  · rw [h] at hk0; cases hk0

set_option maxHeartbeats 4000000 in
/-- **A Stage-2 frame** (module docstring). -/
theorem fl_s2JA {ar : machine.Arch A} (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTr : TreeA st OS Z.G.chains Z.G.par s) (hIpa : S2IpaE ar a) (lbl : U64) (hl : 51 ≤ lbl.val ∧ lbl.val ≤ 54)
    (f : vspace.FrameCap) (hfe : f.is_ept = true) (h16 : f.asid.val < 65536) (a0 a1 : U64) (h3 : ¬ a1 ≤ a0) :
    flTailF st ar s a lbl f (L.curW s) a0 a1 ⦃ res => VsTopPostA (L := L) AR Z OS m σ
      ((Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.extVSpace (exFlTailA .stage2
        (Fl4SpecA64.specLabelWord (labNA lbl.val)) a0.bv a1.bv (specPtr f.ptr) (frameSizeOfA f.size) f.is_device
        (asidOfA f.asid) f.vaddr.bv)).run σ) s a res ⦄ := by
  have R := E.j.1.vs
  have EX := E.j.1.ext
  have hX := E.j.2.2.1.obj
  unfold flTailF
  rw [if_pos hfe]
  obtain ⟨c, hc⟩ := page_cache_op_okA lbl
  rw [hc, bind_ok, is_inv_frA hl, bind_ok]
  obtain ⟨r, hr, ⟨hok, herr⟩, herr2⟩ := spec_ex_fd (WP.spec_and (ept_findE (st := st) R hX h16)
    (ept_find_errE (st := st) (s := s) h16))
  unfold ept.flush_frame
  rw [hr, bind_ok]
  rcases r with w | e
  swap
  · obtain rfl := herr2 e rfl
    simp only [core.result.Result.map_err, ept.flush_frame.closure.Insts.CoreOpsFunctionFnOnceTupleLookupFaultExc,
      ept.flush_frame.closure.Insts.CoreOpsFunctionFnOnceTupleLookupFaultExc.call_once, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok, WP.spec_ok]
    exact ⟨rfl, rfl, .failedLookup false .invalidRoot, run_liftME_errA (exFlTail_errA (herr _ rfl)),
      Or.inl ⟨rfl, trivial⟩⟩
  simp only [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨hwX, hres⟩ := hok w rfl
  obtain ⟨n, hn, hnv⟩ := hIpa
  obtain ⟨g, kk, hg, hkk, hmk, h64, hts, hrem, htop⟩ := s2StartE hnv
  rw [hn, bind_ok]
  obtain ⟨hj, hsl⟩ := htop f.vaddr w
  obtain ⟨⟨lsh, lsl⟩, hlu, hpost⟩ := spec_ex_fd (lookup_loopE (st := st) EX.goodE (topOkS2E EX) f.vaddr
    (Fl4SpecA64.extLookupSlot σ Fl4SpecA64.s2Geom (specPtr w) f.vaddr.bv) False 0#u64 (fun h => h.elim) g.top_shift
    (peAF w (idxME f.vaddr g.top_shift kk)) (core.num.U64.wrapping_sub g.levels 1#u64)
    (Or.inl ⟨Fl4SpecA64.extTopPos Fl4SpecA64.s2Geom (specPtr w) f.vaddr.bv, by rw [hrem]; rfl, hts.symm,
      Or.inr ⟨w, _, hwX, activeS2RootA_of_vspaceForAsid R hwX (extRootResX_okE hres).1, hj, rfl, hsl, rfl⟩⟩))
  have hlk : ept.lookup_slot st s w f.vaddr n = ok { slot := lsl, shift := lsh } := by
    unfold ept.lookup_slot
    rw [hg, bind_ok, ept_entry_addrE _ _ _ _ h64 hmk, bind_ok]
    simp only [lift, bind_ok]
    rw [ept_lookup_loopE, hlu, bind_ok]
    all_goals rfl
  rw [hlk, bind_ok, L.read_eq, bind_ok, frameBitsE, bind_ok]
  dsimp only
  have hT2 := exFlTail_okA (k := .stage2) (lab := Fl4SpecA64.specLabelWord (labNA lbl.val)) (a0 := a0.bv)
    (a1 := a1.bv) (p := specPtr f.ptr) (sz := frameSizeOfA f.size) (dev := f.is_device) (v := f.vaddr.bv) hres
  have hok2 : Fl4SpecA64.extVaOk .stage2 f.vaddr.bv := Or.inl (fun h => by cases h)
  have hme := extMatchE (k := .stage2) (r := specPtr w) (va := f.vaddr) EX.goodE (topOkS2E EX) rfl hpost f.ptr f.size
  rw [if_pos hok2, hme] at hT2
  obtain ⟨hWs, hsr⟩ := hpost
  simp only at hWs hsr
  obtain ⟨h12, h39, hd⟩ := descAtE EX.goodE (topOkS2E EX) hsr
  rw [hWs] at h12 h39 hd
  by_cases hs : lsh = psA f.size
  swap
  · rw [if_pos (bne_iff_ne.2 hs)]
    simp only [error.invalid_cap, bind_ok, WP.spec_ok]
    exact ⟨rfl, rfl, .invalidCapability 0,
      run_liftME_errA (hT2.trans (by rw [if_neg (fun h => hs h.1)]; exact exFF_noneA)), Or.inr ⟨0#u64, rfl, rfl⟩⟩
  rw [if_neg (by rw [hs, bne_self_eq_false]; exact Bool.false_ne_true), ept_is_leafE, is_pageE, bind_ok]
  by_cases hb : isPgE (L.mem s lsl) lsh.val = true
  swap
  · rw [if_neg hb]
    simp only [error.invalid_cap, bind_ok, WP.spec_ok]
    exact ⟨rfl, rfl, .invalidCapability 0,
      run_liftME_errA (hT2.trans (by rw [if_neg (fun h => hb h.2.1)]; exact exFF_noneA)), Or.inr ⟨0#u64, rfl, rfl⟩⟩
  rw [if_pos hb, ept_leaf_baseE, page_baseE _ _ (by omega), bind_ok,
    show layout.paddr f.ptr = ok (core.num.U64.wrapping_sub f.ptr layout.PPTR_BASE) from rfl, bind_ok]
  by_cases hq : (⟨baseShE (L.mem s lsl) lsh.val⟩ : U64) = core.num.U64.wrapping_sub f.ptr layout.PPTR_BASE
  swap
  · rw [if_pos (bne_iff_ne.2 hq)]
    simp only [error.invalid_cap, bind_ok, WP.spec_ok]
    exact ⟨rfl, rfl, .invalidCapability 0,
      run_liftME_errA (hT2.trans (by rw [if_neg (fun h => hq h.2.2)]; exact exFF_noneA)), Or.inr ⟨0#u64, rfl, rfl⟩⟩
  rw [if_neg (by rw [hq, bne_self_eq_false]; exact Bool.false_ne_true)]
  rw [if_pos ⟨hs, hb, hq⟩] at hT2
  have hpg := ((pageMatchE hd f.ptr).2 ⟨hb, hq⟩).1
  have hrw := rightsS2E EX hsr hpg
  obtain ⟨x, hkx, hst, hset, J1, T1, C1⟩ := restart_onlyJA E RS hTr
  obtain ⟨d, hd', -⟩ := spec_ex_fd (U64.sub_spec (x := a1) (y := a0) (by scalar_tac))
  have hinvI := (labNA_frFlA lbl.val hl.1 hl.2).2.1
  have hTC : ∀ σ', MsA (stUpdA σ σ.curThread x .restart) σ' → CarryA Z (L.mem s) σ →
      CarryA Z (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) σ' :=
    fun σ' hms C => (C1 C).of_tyA (TyKeepA.of_kheap (by obtain ⟨ms, rfl⟩ := hms; rfl))
  obtain ⟨σn, hpn, hmsn⟩ := perfExtFl_memA .vspaceNothing (stUpdA σ σ.curThread x .restart)
  obtain ⟨σf, hpf, hmsf⟩ := perfExtFl_memA (.vspaceFlush (Fl4SpecA64.labelToFlushType
    (Fl4SpecA64.specLabelWord (labNA lbl.val))) (f.vaddr.bv + a0.bv) (f.vaddr.bv + a1.bv - 1)
    (Fl4SpecA64.addrFromPPtr (specPtr f.ptr) + a0.bv) (specPtr w) (asidOfA f.asid))
    (stUpdA σ σ.curThread x .restart)
  by_cases hinv : lbl.val = 52
  · rw [if_pos (decide_eq_true hinv)]
    obtain ⟨r, hr', hriff⟩ := s2_rights_ofE (L.mem s lsl)
    rw [hr', bind_ok]
    by_cases hrr : r = capability.VM_READ_WRITE
    · have HR : ¬ (Fl4SpecA64.labelToFlushType (Fl4SpecA64.specLabelWord (labNA lbl.val)) = .invalidate ∧
          (Fl4SpecA64.ExtSlot.read σ (Fl4SpecA64.extLookupSlot σ Fl4SpecA64.s2Geom (specPtr w)
            f.vaddr.bv).slot).pteRights ≠ Fl4SpecA64.vmReadWrite) := fun h => h.2 (hrw.2 (hriff.1 hrr))
      rw [if_neg (show ¬ ((r != capability.VM_READ_WRITE) = true) by
        rw [hrr, bne_self_eq_false]; exact Bool.false_ne_true), cur_thread_ok, bind_ok, hst, bind_ok]
      by_cases hdev : f.is_device = true
      · rw [if_pos hdev]
        exact (WP.spec_ok _).2 ⟨_, okD_memA (run_liftME_okA (hT2.trans (exFF_nothingA HR ⟨rfl, hdev⟩))), _, hset,
          σn, [], mem_archExtA hpn, Z, rfl, rfl, J1.of_msA hmsn, T1, hTC σn hmsn⟩
      · rw [if_neg hdev]
        simp only [lift, bind_ok, hd']
        exact WP.spec_bind (K.cacheOp a Z.hw _ _ _ _ _ _ J1.1.ar) fun a' ha' => (WP.spec_ok _).2
          ⟨_, okD_memA (run_liftME_okA (hT2.trans (exFF_okA HR (fun h => hdev h.2)))), _, hset, σf, [],
            mem_archExtA hpf, Z, rfl, rfl, (J1.of_arA ha').of_msA hmsf, T1, hTC σf hmsf⟩
    · rw [if_pos (bne_iff_ne.2 hrr)]
      simp only [error.illegal, bind_ok, WP.spec_ok]
      exact ⟨rfl, rfl, .illegalOperation, run_liftME_errA (hT2.trans (exFF_rightsA
        ⟨hinvI.2 hinv, fun h => hrr (hriff.2 (hrw.1 h))⟩)), Or.inl trivial⟩
  · have HR : ¬ (Fl4SpecA64.labelToFlushType (Fl4SpecA64.specLabelWord (labNA lbl.val)) = .invalidate ∧
        (Fl4SpecA64.ExtSlot.read σ (Fl4SpecA64.extLookupSlot σ Fl4SpecA64.s2Geom (specPtr w)
          f.vaddr.bv).slot).pteRights ≠ Fl4SpecA64.vmReadWrite) := fun h => hinv (hinvI.1 h.1)
    rw [if_neg (by simpa using hinv), cur_thread_ok, bind_ok, hst, bind_ok]
    by_cases hdev : f.is_device = true
    · rw [if_pos hdev]
      exact (WP.spec_ok _).2 ⟨_, okD_memA (run_liftME_okA (hT2.trans (exFF_nothingA HR ⟨rfl, hdev⟩))), _, hset,
        σn, [], mem_archExtA hpn, Z, rfl, rfl, J1.of_msA hmsn, T1, hTC σn hmsn⟩
    · rw [if_neg hdev]
      simp only [lift, bind_ok, hd']
      exact WP.spec_bind (K.cacheOp a Z.hw _ _ _ _ _ _ J1.1.ar) fun a' ha' => (WP.spec_ok _).2
        ⟨_, okD_memA (run_liftME_okA (hT2.trans (exFF_okA HR (fun h => hdev h.2)))), _, hset, σf, [],
          mem_archExtA hpf, Z, rfl, rfl, (J1.of_arA ha').of_msA hmsf, T1, hTC σf hmsf⟩

set_option maxHeartbeats 2000000 in
/-- **`decode_page_flush` against the dispatcher at the frame cache labels** (module docstring). -/
theorem fr_flushJA {ar : machine.Arch A} (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTr : TreeA st OS Z.G.chains Z.G.par s) (hIpa : S2IpaE ar a) (cte : Fl4SpecA64.CslotPtr)
    (hab : AbsSlotA Z.th cte) (fp rt asid va : U64) (sz : capability.FrameSize) (dev mp e : Bool)
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp e asid va)
    (lbl : U64) (hl : 51 ≤ lbl.val ∧ lbl.val ≤ 54) (length buf : U64) (args : List U64)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (calling : Bool) (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) :
    vspace.decode_page_flush st ar s a lbl length
        { ptr := fp, size := sz, rights := rt, is_device := dev, mapped := mp, is_ept := e, asid := asid, vaddr := va }
        buf ⦃ res => VsTopPostA (L := L) AR Z OS m σ ((Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling
          (labNA lbl.val) (args.map UScalar.bv) xSlot cte
          (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) exs).run σ) s a res ⦄ := by
  obtain ⟨c0, -, hrel0⟩ := StateRelA.getAbsA E.j.1.st hab
  rw [hcap] at hrel0
  obtain ⟨⟨-, -, ⟨h16a, hmz, _, _⟩, -⟩, -⟩ := hrel0
  have h16 : asid.val < 65536 := lt_of_lt_of_eq h16a (by norm_num)
  obtain ⟨hfl, -, hd, ht⟩ := labNA_frFlA lbl.val hl.1 hl.2
  have hf : Fl4SpecA64.isPageFlushLabel (Fl4SpecA64.invocationType (Fl4SpecA64.specLabelWord (labNA lbl.val))) =
      true := by rw [invType_specA]; exact hfl
  cases e with
  | true =>
    rw [show absFrameE true (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va) =
      .ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) from rfl,
      dec_frFlS2A calling xSlot cte exs _ _ hf hd ht]
    exact frontExA (f := frCapA fp sz rt dev mp true asid va) .stage2 lbl length buf h16 hmz args hlen hargs _ fun a0 a1 h3 _ _ _ =>
        fl_s2JA K E RS hTr hIpa lbl hl _ rfl h16 a0 a1 h3
  | false =>
    rw [show absFrameE false (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va) =
      .frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va) from rfl]
    cases mp with
    | false =>
      rw [dec_frFlS1A calling xSlot cte exs _ _ hf hd ht _ _ _ _ _ (fun _ _ h => by cases h)]
      exact frontS1A (f := frCapA fp sz rt dev false false asid va) lbl length buf h16 hmz args hlen hargs _ _ cte exs
        fun a0 a1 _ h0 _ _ => absurd (UScalar.eq_of_val_eq (hmz rfl)) h0
    | true =>
      have hmd : mapDataA true asid va = some (asidOfA asid, va.bv) := rfl
      rcases hk : Fl4SpecA64.asidRootKind σ (asidOfA asid) with _ | k
      · rw [dec_frFlS1A calling xSlot cte exs _ _ hf hd ht _ _ _ _ _
          (fun _ _ h => by rw [hmd] at h; cases h; exact Or.inl hk)]
        exact frontS1A (f := frCapA fp sz rt dev true false asid va) lbl length buf h16 hmz args hlen hargs _ _ cte exs
          fun a0 a1 h3 _ _ _ => fl_s1JA K E RS hTr lbl hl _ rfl h16 (Or.inl hk) a0 a1 h3
      cases k with
      | stage1 =>
        rw [dec_frFlS1A calling xSlot cte exs _ _ hf hd ht _ _ _ _ _
          (fun _ _ h => by rw [hmd] at h; cases h; exact Or.inr hk)]
        exact frontS1A (f := frCapA fp sz rt dev true false asid va) lbl length buf h16 hmz args hlen hargs _ _ cte exs
          fun a0 a1 h3 _ _ _ => fl_s1JA K E RS hTr lbl hl _ rfl h16 (Or.inr hk) a0 a1 h3
      | stage2 =>
        rw [dec_frFlHiA calling xSlot cte exs _ _ hf hd ht _ _ _ _ _ _ _ hmd hk (fun h => by cases h)]
        exact frontExA (f := frCapA fp sz rt dev true false asid va) .high lbl length buf h16 hmz args hlen hargs _
          fun a0 a1 _ _ _ _ => fl_hiS2JA E lbl _ rfl h16 hk a0 a1
      | high =>
        have hva : VaOkE va := E.j.1.vaOkE (hab.isSlot E.j.1.place) hcap
        rw [dec_frFlHiA calling xSlot cte exs _ _ hf hd ht _ _ _ _ _ _ _ hmd hk (fun h => by cases h)]
        exact frontExA (f := frCapA fp sz rt dev true false asid va) .high lbl length buf h16 hmz args hlen hargs _
          fun a0 a1 h3 _ _ _ => fl_hiJA K E RS hTr lbl hl _ rfl h16 hk hva a0 a1 h3

set_option maxHeartbeats 4000000 in
/-- **The frame cap-kind top** (module docstring; ruling 01:37Z item 2, S3 gen 34 ruling 02:48Z item 1, moved from
`P3/VsTopFrA`; S3 gen 39d: Stage-2, `ArmHighVSpace`, and `is_ept` frames lifted via `page_map_all_jA`, retiring
`NoExtXA` and `e = false` in `hMap`): `decode_invocation` on a `Cap::Frame` at `ARMPageMap`, `ARMPageUnmap`, the cache
labels 51..54 (`fr_flushJA`) and every label outside 49..57, against `fl4ArchDecodeInvocation` at FL4's label, with
`VsTopPostA`; the case selectors `hLbl` (not 55..57) and `hMap` (`FrPlA`). -/
theorem decInv_frame_jA {ar : machine.Arch A} (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s)) (hIpa : S2IpaE ar a)
    (hTr : TreeA st OS Z.G.chains Z.G.par s) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (hos : cslotAddrA cte ∈ OS)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev mp e : Bool)
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp e asid va)
    (lbl length buf : U64) (block call cd fpb calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize ex 0#usize = ok x0)
    (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst))
    (hLbl : lbl.val ≤ 54 ∨ 57 < lbl.val)
    (hMap : lbl = fl4_abi.label.ARMPageMap → FrPlA sz fp mp asid) :
    syscall.decode_invocation st ar s a lbl length (cslotAddrA cte) (.Frame fp sz rt dev mp e asid va) block call cd
        fpb buf ex ⦃ res => VsTopPostA (L := L) AR Z OS m σ ((Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling
          (Fl4SpecA64.fl4LabelOf lbl.bv) (args.map UScalar.bv) xSlot cte
          (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) exs).run σ) s a res ⦄ := by
  rw [decInv_frameA]
  by_cases h49 : lbl = fl4_abi.label.ARMPageMap
  · subst h49
    have hlab : Fl4SpecA64.fl4LabelOf fl4_abi.label.ARMPageMap.bv = Fl4SpecA64.archL .armPageMap := by
      rw [fl4LabelOf_bvA, show fl4_abi.label.ARMPageMap.val = 49 by simp [fl4_abi.label.ARMPageMap]]; rfl
    rw [hlab]
    exact page_map_all_jA K E RS hTO hEO hK hT hIpa hTr hnul cte hab hos fp rt asid va sz dev mp e hcap (hMap rfl)
      length buf call calling ex args hlen hargs x0 hx0 xSlot exs hex
  by_cases h50 : lbl = fl4_abi.label.ARMPageUnmap
  · subst h50
    have hlab : Fl4SpecA64.fl4LabelOf fl4_abi.label.ARMPageUnmap.bv = Fl4SpecA64.archL .armPageUnmap := by
      rw [fl4LabelOf_bvA, show fl4_abi.label.ARMPageUnmap.val = 50 by simp [fl4_abi.label.ARMPageUnmap]]; rfl
    rw [hlab]
    cases mp
    · cases e
      · obtain ⟨hD, x, -, hset, hrest⟩ := page_unmapU_decJA (ar := ar) E RS length buf call calling ex
          (args.map UScalar.bv) xSlot exs cte hab fp rt asid va sz dev hcap
        obtain ⟨s3, σ3, hdec, hp, J3, T3, C3⟩ := hrest hTr hnul
        rw [hdec]
        exact (WP.spec_ok _).2 ⟨_, okD_memA hD, _, hset, σ3, [], mem_archPgA hp, Z, rfl, rfl, J3, T3, C3⟩
      · obtain ⟨hD, x, -, hset, hrest⟩ := page_unmapS2U_decJA (ar := ar) E RS length buf call calling ex
          (args.map UScalar.bv) xSlot exs cte hab fp rt asid va sz dev hcap
        obtain ⟨s3, σ3, hdec, hp, J3, T3, C3⟩ := hrest hTr hnul
        rw [hdec]
        exact (WP.spec_ok _).2 ⟨_, okD_memA hD, _, hset, σ3, [], mem_archExtA hp, Z, rfl, rfl, J3, T3, C3⟩
    rw [show mapDataA true asid va = some (BitVec.ofNat 16 asid.val, va.bv) from rfl]
    by_cases h0 : asid = 0#u64
    · subst h0
      cases e
      · obtain ⟨hD, x, -, hset, hrest⟩ := page_unmapZ_decJA (ar := ar) E RS length buf call calling ex
          (args.map UScalar.bv) xSlot exs cte hab fp rt va sz dev hcap
        obtain ⟨s3, σ3, hdec, hp, J3, T3, C3⟩ := hrest hTr hnul
        rw [hdec]
        exact (WP.spec_ok _).2 ⟨_, okD_memA hD, _, hset, σ3, [], mem_archPgA hp, Z, rfl, rfl, J3, T3, C3⟩
      · obtain ⟨hD, x, -, hset, hrest⟩ := page_unmapS2Z_decJA (ar := ar) E RS length buf call calling ex
          (args.map UScalar.bv) xSlot exs cte hab fp rt va sz dev hcap
        obtain ⟨s3, σ3, hdec, hp, J3, T3, C3⟩ := hrest hTr hnul
        rw [hdec]
        exact (WP.spec_ok _).2 ⟨_, okD_memA hD, _, hset, σ3, [], mem_archExtA hp, Z, rfl, rfl, J3, T3, C3⟩
    cases e
    · rcases hk : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) with _ | k
      · obtain ⟨hD, x, -, hset, hrest⟩ := page_unmapS1_decJA K E RS hTO hK hT length buf call calling ex
          (args.map UScalar.bv) xSlot exs cte hab fp rt asid va sz dev h0 hcap (Or.inl hk)
        obtain ⟨s3, σ3, fa, hdec, hp, hJ, T3, C3⟩ := hrest hTr hnul
        rw [hdec]
        exact vsTop_ofFaA hD hset (mem_archPgA hp) hJ T3 C3
      by_cases hk1 : k = .stage1
      · subst hk1
        obtain ⟨hD, x, -, hset, hrest⟩ := page_unmapS1_decJA K E RS hTO hK hT length buf call calling ex
          (args.map UScalar.bv) xSlot exs cte hab fp rt asid va sz dev h0 hcap (Or.inr hk)
        obtain ⟨s3, σ3, fa, hdec, hp, hJ, T3, C3⟩ := hrest hTr hnul
        rw [hdec]
        exact vsTop_ofFaA hD hset (mem_archPgA hp) hJ T3 C3
      obtain ⟨hD, x, -, hset, hrest⟩ := page_unmap_decJA K E RS hTO hEO hK hT hIpa length buf call calling ex
        (args.map UScalar.bv) xSlot exs cte hab fp rt asid va sz dev false h0 hcap k (fun _ => ⟨hk, hk1⟩)
        (fun h => by cases h)
      obtain ⟨s3, σ3, fa, hdec, hp, hJ, T3, C3⟩ := hrest hTr hnul
      rw [hdec]
      exact vsTop_ofFaA hD hset (mem_archExtA hp) hJ T3 C3
    · obtain ⟨hD, x, -, hset, hrest⟩ := page_unmap_decJA K E RS hTO hEO hK hT hIpa length buf call calling ex
        (args.map UScalar.bv) xSlot exs cte hab fp rt asid va sz dev true h0 hcap .stage2 (fun h => by cases h)
        (fun _ => rfl)
      obtain ⟨s3, σ3, fa, hdec, hp, hJ, T3, C3⟩ := hrest hTr hnul
      rw [hdec]
      exact vsTop_ofFaA hD hset (mem_archExtA hp) hJ T3 C3
  by_cases hfl : 51 ≤ lbl.val ∧ lbl.val ≤ 54
  · rw [decode_frame_flA ar lbl length _ fp rt asid va sz dev mp e call buf ex hfl, fl4LabelOf_bvA]
    exact fr_flushJA K E RS hTr hIpa cte hab fp rt asid va sz dev mp e hcap lbl hfl length buf args hlen hargs
      calling xSlot exs
  have hv49 : lbl.val ≠ 49 := fun e => h49 (UScalar.eq_of_val_eq (by rw [e]; simp [fl4_abi.label.ARMPageMap]))
  have hv50 : lbl.val ≠ 50 := fun e => h50 (UScalar.eq_of_val_eq (by rw [e]; simp [fl4_abi.label.ARMPageUnmap]))
  have hv : lbl.val < 49 ∨ 57 < lbl.val := by omega
  rw [decode_frame_otherA lbl length _ buf ex fp rt asid va sz dev mp e call hv]
  rw [dec_frOtherA calling _ xSlot cte exs _
    (by rw [fl4LabelOf_bvA]; exact labNA_neA (fun n hn => (labNA_tabA n hn).2.2.2.2.1) (by decide) (by omega))
    (by rw [fl4LabelOf_bvA]; exact labNA_neA (fun n hn => (labNA_tabA n hn).2.2.2.2.2.1) (by decide) (by omega))
    (by rw [fl4LabelOf_bvA]; exact flush_ofNA (by omega))
    (by rw [fl4LabelOf_bvA]; exact labNA_neA (fun n hn => (labNA_tabA n hn).2.2.1) (by decide) hv49)
    (by rw [fl4LabelOf_bvA]; exact labNA_neA (fun n hn => (labNA_tabA n hn).2.2.2.1) (by decide) hv50)
    (by rw [fl4LabelOf_bvA]; exact labNA_neA (fun n hn => (labNA_tabA n hn).2.2.2.2.2.2) (by decide) (by omega))]
  exact (WP.spec_ok _).2 ⟨rfl, rfl, .illegalOperation, rfl, Or.inl trivial⟩

end arms

end

end Fl4ProofsA64.P3
