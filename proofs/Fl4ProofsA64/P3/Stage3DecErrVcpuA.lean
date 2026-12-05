/-
P3 (aarch64, A64-P3 Stage 3 assembly): **`DecErrSpecPA` for VCPU caps** (all labels, and the unknown label).

A decode `Err` of `vcpu.decode` is the spec's error. `ARMVCPUInjectIRQ` / `ReadReg` / `WriteReg` / `AckVPPI` come from
S4's `Err` arms (`vcpu_*_jA`); `SetTCB`, `ReadState`, `WriteState` and `Run` are walked on FL4's checks (their S4
theorems ask the global `FrameMemRelA`). `WriteState` / `Run` read the VGIC part of the user frame before any stall,
so the entry-state window premise is enough (`read_vgic_frame_localA`).

Named premises (**`DecErrSpecPA.vcpu`**), all S4's, none new:
* [P] `VcpuPlatAgreeA`, `VcpuArchKeepsA`; [S] `numNodes = 1`, `hCs`, `hCsN`.
* [S] `hNoS2`: the first extra cap is no Stage-2-mapped frame (`JSyscallA.vcpuDecodeA`'s).
* [S] `hAgreeWS` / `hAgreeRun`: `FrameInputAgreeA` on the 1 KiB input window when the mask is non-zero.

New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrBaseA
import Fl4ProofsA64.P3.Stage3T3ArmsVcpu2A
import Fl4ProofsA64.P3.Stage3VcpuBridgeA
import Fl4ProofsA64.P3.VcpuTopA
import Fl4ProofsA64.P3.Stage3DecErrMiscA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4ProofsA64.P3.Vcpu
  Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The VCPU caps. -/
def VcpuCapA : capability.Cap → Prop
  | .Vcpu _ => True
  | _ => False

/-- The spec decoder `d` errs with an error related to FL4's `x`. -/
def VcErrA {α : Type} (σ : State Unit) (x : error.Exc) (d : SEMonad Unit α) : Prop :=
  ∃ e', d.run σ = ({(.error e', σ)}, False) ∧ VsErrRelA x e'

theorem vcErr_ofA {α : Type} {σ : State Unit} {x y : error.Exc} {d : SEMonad Unit α} {e' : SyscallError}
    (hx : x = y) (hr : VsErrRelA y e') (hd : d.run σ = ({(.error e', σ)}, False)) : VcErrA σ x d :=
  ⟨e', hd, hx ▸ hr⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {s s' : S} {a a' a1 : A} {σ : State Unit} {x y : error.Exc}

/-- `smSize` at the width of `U64.bv`. -/
abbrev smSizeU : BitVec UScalarTy.U64.numBits := smSize

private theorem errInj0 {s1 : S}
    (h : (ok (core.result.Result.Err y, s1, a1) : Result (core.result.Result Unit error.Exc × S × A)) =
      ok (.Err x, s', a')) : x = y := by
  have := (Prod.mk.inj (okinj h)).1
  injection this with h'
  exact h'.symm

/-- `errInjA h`: the `Err` payload of `h`, also when the error is built by `error.truncated` etc. -/
local macro "errInjA " h:term:max : term => `(by
  first
  | exact errInj0 $h
  | (have h' := $h; simp only [error.truncated, error.invalid_arg, error.invalid_cap, error.illegal, error.range, bind_ok] at h'; exact errInj0 h'))

private theorem noOkA {s1 : S}
    (h : (ok (core.result.Result.Ok (), s1, a1) : Result (core.result.Result Unit error.Exc × S × A)) =
      ok (.Err x, s', a')) : False := by
  cases (Prod.mk.inj (okinj h)).1

private theorem truncA {α : Type} {d : SEMonad Unit α} (hx : x = .Sys .TruncatedMessage)
    (hd : d.run σ = ({(.error .truncatedMessage, σ)}, False)) : VcErrA σ x d :=
  by refine vcErr_ofA hx ?_ hd; exact Or.inl trivial

private theorem illA {α : Type} {d : SEMonad Unit α} (hx : x = .Sys .IllegalOperation)
    (hd : d.run σ = ({(.error .illegalOperation, σ)}, False)) : VcErrA σ x d :=
  by refine vcErr_ofA hx ?_ hd; exact Or.inl trivial

private theorem invArgA {α : Type} {d : SEMonad Unit α} (k : U64) (n : Nat) (hn : k.val = n)
    (hx : x = .Sys (.InvalidArgument k))
    (hd : d.run σ = ({(.error (.invalidArgument n), σ)}, False)) : VcErrA σ x d := by
  subst hn; refine vcErr_ofA hx ?_ (by exact hd); exact Or.inl rfl

private theorem invCapA {α : Type} {d : SEMonad Unit α} (hx : x = .Sys (.InvalidCapability 1#u64))
    (hd : d.run σ = ({(.error (.invalidCapability 1), σ)}, False)) : VcErrA σ x d :=
  vcErr_ofA hx (Or.inr ⟨1#u64, rfl, rfl⟩) hd

/-! ## `SetTCB` -/

set_option maxHeartbeats 2000000 in
theorem vcpuSetTcb.decErrA {vc : U64} {ex : Array obj.Slot 3#usize} {th : TypedHeapA} {kb : U64}
    (hPl : PlaceA th kb) {extras : List (Cap × CslotPtr)} (hEx : ExtraOKA th (L.mem s) ex extras)
    (h : vcpu.decode_set_tcb st ar s a vc ex = ok (.Err x, s', a')) :
    VcErrA σ x (decodeVcpuSetTcb (Z := Unit) (.vcpuCap (specPtr vc)) extras) := by
  unfold vcpu.decode_set_tcb at h
  rw [exAtA_idx0, bind_ok, show obj.Slot.is_null (exAtA ex 0) = ok (decide (exAtA ex 0 = 0#u64)) by
    unfold obj.Slot.is_null; rfl, bind_ok] at h
  cases extras with
  | nil =>
    have h0 : exAtA ex 0 = 0#u64 := hEx.2.2 0 (by simp) (by decide)
    rw [if_pos (by simp [h0])] at h
    exact truncA (errInjA h) rfl
  | cons ep rest =>
    obtain ⟨hne, -, -, hcr, -⟩ := srcOK_factsA hPl (hEx.2.1 0 (by simp))
    rw [if_neg (by simp [hne]), show obj.Slot.cap st (exAtA ex 0) s = ok (capAtA (L.mem s) (exAtA ex 0)) by
      rw [Fl4ProofsA64.P1.W7.R.ST.capA_eq, ← capAtA_eq], bind_ok] at h
    simp only [List.getElem_cons_zero] at hcr
    obtain ⟨hwf, habs⟩ := hcr
    have ill : x = .Sys .IllegalOperation → (∀ t, ep.1 ≠ .threadCap t) →
        VcErrA σ x (decodeVcpuSetTcb (Z := Unit) (.vcpuCap (specPtr vc)) (ep :: rest)) := by
      intro hx hnt
      refine illA hx ?_
      rcases ep with ⟨ep1, ep2⟩
      unfold decodeVcpuSetTcb
      cases hep : ep1 with
      | threadCap t => exact absurd hep (hnt t)
      | _ => rfl
    cases hc : capAtA (L.mem s) (exAtA ex 0) with
    | Thread ptr =>
      rw [hc] at h; dsimp only at h
      exfalso
      repeat (first | (with_reducible exact (noOkA h).elim) | (rw [if_pos rfl] at h) | (rw [if_neg Bool.false_ne_true] at h) | (dsimp only [Bool.false_eq_true, eq_self, ↓reduceIte] at h) | (rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec, bind_ok] at h) | (refine (bind_eq_ok h).elim fun p hp => ?_; obtain ⟨-, h⟩ := hp; (try obtain ⟨_, _⟩ := p)))
      exact noOkA h
    | PageTable p m asid va =>
      rw [hc] at h habs; dsimp only at h
      refine ill (errInjA h) fun t e => ?_
      cases m
      · rw [e] at habs; cases habs
      · rw [e] at habs; cases habs
    | _ =>
      rw [hc] at h habs hwf; dsimp only at h
      first
      | exact False.elim hwf
      | exact ill (errInjA h) fun t e => by rw [e] at habs; cases habs

/-! ## The user window -/

private theorem frameSzA (sz : capability.FrameSize) :
    ∃ bits : U64, capability.FrameSize.bits sz = ok bits ∧ 12 ≤ bits.val ∧ bits.val < 64 ∧
      bits &&& 63#u64 = bits ∧ (1 : Word) <<< pageBitsForSize (frameSizeOfA sz) = (1#u64 : U64).bv <<< bits.val ∧
      ((1#u64 : U64).bv <<< bits.val).toNat = 2 ^ bits.val := by
  cases sz <;> exact ⟨_, rfl, by decide, by decide, u64_eq_of_bv_eq (by decide), by decide, by decide⟩

/-- FL4's window checks on a frame of size `2 ^ bits`: an `Err` is `InvalidArgument 0` exactly where the spec's
`stateWindow` is empty, and otherwise comes from the rest `K`, with the window inside the frame. -/
private theorem windowErrA {off bits : U64} (hb : bits.val < 64)
    (hs : ((1#u64 : U64).bv <<< bits.val).toNat = 2 ^ bits.val)
    {K : Result (core.result.Result Unit error.Exc × S × A)}
    (h : (do
      let i4 ← lift (bits &&& 63#u64)
      let size1 ← 1#u64 <<< i4
      let i5 ← lift (off &&& 63#u64)
      if i5 != 0#u64 then do
        let r ← error.invalid_arg Unit 0#u64
        ok (r, s, a)
      else if off >= size1 then do
        let r ← error.invalid_arg Unit 0#u64
        ok (r, s, a)
      else do
        let i6 ← size1 - off
        if i6 < fl4_abi.consts.vcpu_state_mask.SIZE then do
          let r ← error.invalid_arg Unit 0#u64
          ok (r, s, a)
        else K) = ok (.Err x, s', a'))
    (hand : bits &&& 63#u64 = bits) :
    (x = .Sys (.InvalidArgument 0#u64) ∧
      (off.bv &&& 63 ≠ 0 ∨ off.bv ≥ (1#u64 : U64).bv <<< bits.val ∨ (1 : Word) <<< bits.val - off.bv < smSize)) ∨
    (¬ (off.bv &&& 63 ≠ 0 ∨ off.bv ≥ (1#u64 : U64).bv <<< bits.val ∨ (1 : Word) <<< bits.val - off.bv < smSize) ∧
      off.val % 8 = 0 ∧ off.val + 1024 ≤ 2 ^ bits.val ∧ K = ok (.Err x, s', a')) := by
  rw [lift_ok, bind_ok, hand, u64_shl_u64_ok hb, bind_ok, lift_ok, bind_ok] at h
  set size1 : U64 := ⟨(1#u64 : U64).bv <<< bits.val⟩ with hsz
  have hsv : size1.val = 2 ^ bits.val := hs
  change _ ∨ (¬ (off.bv &&& 63 ≠ 0 ∨ off.bv ≥ size1.bv ∨ size1.bv - off.bv < smSizeU) ∧ _)
  change (x = _ ∧ (off.bv &&& 63 ≠ 0 ∨ off.bv ≥ size1.bv ∨ size1.bv - off.bv < smSizeU)) ∨ _
  by_cases h63 : (off &&& 63#u64 != 0#u64) = true
  · rw [if_pos h63] at h
    exact Or.inl ⟨errInjA h, Or.inl fun e => by
      have : off &&& 63#u64 = 0#u64 := u64_eq_of_bv_eq e
      simp [this] at h63⟩
  rw [if_neg h63] at h
  have h630 : off &&& 63#u64 = 0#u64 := by by_contra hne; exact h63 (bne_iff_ne.2 hne)
  by_cases hge : off >= size1
  · rw [if_pos hge] at h; exact Or.inl ⟨errInjA h, Or.inr (Or.inl hge)⟩
  rw [if_neg hge] at h
  have hlt : off.val < size1.val := by have : ¬ size1.val ≤ off.val := hge; omega
  rw [show size1 - off = ok ⟨BitVec.ofNat 64 (size1.val - off.val)⟩ by
    change UScalar.sub size1 off = _; unfold UScalar.sub
    rw [if_neg (Nat.not_lt.mpr (Nat.le_of_lt hlt))]
    congr 1, bind_ok] at h
  have hsub : (⟨BitVec.ofNat 64 (size1.val - off.val)⟩ : U64).val = size1.val - off.val := by
    change (BitVec.ofNat 64 _).toNat = _
    have : size1.val < 2 ^ 64 := size1.bv.isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hsbv : (size1.bv - off.bv).toNat = size1.val - off.val := by
    rw [BitVec.toNat_sub_of_le (by exact Nat.le_of_lt hlt)]; rfl
  have hc : fl4_abi.consts.vcpu_state_mask.SIZE.val = 1024 := by
    unfold fl4_abi.consts.vcpu_state_mask.SIZE; rfl
  have hsm : smSize.toNat = 1024 := rfl
  have hsmU : smSizeU.toNat = 1024 := rfl
  by_cases hsmall : (⟨BitVec.ofNat 64 (size1.val - off.val)⟩ : U64) < fl4_abi.consts.vcpu_state_mask.SIZE
  · rw [if_pos hsmall] at h
    refine Or.inl ⟨errInjA h, Or.inr (Or.inr ?_)⟩
    change (size1.bv - off.bv).toNat < smSizeU.toNat
    have : (⟨BitVec.ofNat 64 (size1.val - off.val)⟩ : U64).val < fl4_abi.consts.vcpu_state_mask.SIZE.val := hsmall
    omega
  rw [if_neg hsmall] at h
  have hbig : 1024 ≤ size1.val - off.val := by
    have : ¬ (⟨BitVec.ofNat 64 (size1.val - off.val)⟩ : U64).val < fl4_abi.consts.vcpu_state_mask.SIZE.val := hsmall
    omega
  have h64 : off.val % 64 = 0 := by
    have hv : (off &&& 63#u64).val = 0 := by rw [h630]; rfl
    change off.val &&& 63 = 0 at hv
    have h6 := Nat.and_two_pow_sub_one_eq_mod off.val 6
    simp only [Nat.reducePow, Nat.reduceSub] at h6; omega
  refine Or.inr ⟨?_, by omega, by omega, h⟩
  rintro (e | e | e)
  · exact e (by have := congrArg UScalar.bv h630; exact this)
  · exact hge e
  · have : (size1.bv - off.bv).toNat < smSizeU.toNat := e
    omega

/-- The VGIC read of a RAM frame's window refines `readVgicFrame` (S4's `read_vgic_frame_localA`, its window facts from
the record). -/
private theorem vgicNoneA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {nA : U64} {m : McState}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {y ptr off bits : U64} {sz : capability.FrameSize} {rt : U64} {mp ept : Bool} {asid va : U64}
    (hy : y ∈ OS) (hc : capA st s y = .Frame ptr sz rt false mp ept asid va)
    (hbits : capability.FrameSize.bits sz = ok bits) (h12 : 12 ≤ bits.val)
    (hoff8 : off.val % 8 = 0) (hoff : off.val + 1024 ≤ 2 ^ bits.val)
    (hAg : FrameInputAgreeA st s σ (wa ptr off)) {lrs : U64} (hlrs : lrs = ⟨BitVec.ofNat 64 fl4NumLrs⟩)
    {b : Bool} (hbv : b = fl4GicV3) {res} (hr : vcpu.read_vgic_frame st s (wa ptr off) lrs b = ok res)
    (hn : res = none) :
    specPtr (wa ptr off) = specPtr ptr + off.bv ∧ readVgicFrame (specPtr (wa ptr off)) σ = ({(none, σ)}, False) := by
  have J3 := J.toJStage3A
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits7, KLv, W⟩ := J7A.unp J3.j7
  have hH : H ptr = some (.other bits.val) := W.cc.fo y hy ptr sz rt mp ept asid va hc bits hbits
  have hfit : ptr.val + 2 ^ bits.val ≤ 2 ^ 64 := by
    have := J3.sys.ent.heap.fits ptr _ hH; simpa [HKind.bits] using this
  have hal : ptr.val % 2 ^ bits.val = 0 := by
    have := J3.sys.ent.heap.align ptr _ hH; simpa [HKind.bits] using this
  have hal8 : ptr.val % 8 = 0 := by
    have h8 : 8 ∣ 2 ^ bits.val := ⟨2 ^ (bits.val - 3), by
      rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; omega⟩
    exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans h8 (Nat.dvd_iff_mod_eq_zero.mpr hal))
  have hfr : (wa ptr off).val = ptr.val + off.val := by
    rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
  have hffit : (wa ptr off).val + 1024 ≤ 2 ^ 64 := by omega
  have hfal : Aligned (wa ptr off) := by show (wa ptr off).val % 8 = 0; rw [hfr]; omega
  have hks : ∀ k < 128, ¬ ((L.ksb s).val ≤ (wa (wa ptr off) ⟨BitVec.ofNat 64 (8 * k)⟩).val ∧
      (wa (wa ptr off) ⟨BitVec.ofNat 64 (8 * k)⟩).val < (L.ksb s).val + ksSizeA) := by
    intro k hk
    have hw : (wa (wa ptr off) ⟨BitVec.ofNat 64 (8 * k)⟩).val = (wa ptr off).val + 8 * k := by
      rw [wa_valP]
      have hk8 : (⟨BitVec.ofNat 64 (8 * k)⟩ : U64).val = 8 * k := by
        change (BitVec.ofNat 64 (8 * k)).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hk8]; exact Nat.mod_eq_of_lt (by omega)
    have hwal : Aligned (wa (wa ptr off) ⟨BitVec.ofNat 64 (8 * k)⟩) := by
      show (wa (wa ptr off) ⟨BitVec.ofNat 64 (8 * k)⟩).val % 8 = 0; rw [hw, hfr]; omega
    have hU := W.fu y hy ptr sz rt mp ept asid va hc bits hbits _ hwal (by omega) (by omega)
    rcases W.col.kb.ksU _ hU with h | h <;> (unfold ksSizeA; omega)
  have K := read_vgic_frame_localA (st := st) (Z := Z) (σ := σ) hffit hfal hAg hks
  rw [← hlrs, ← hbv, hr, WP.spec_ok, hn] at K
  have hsp : specPtr (wa ptr off) = specPtr ptr + off.bv := by
    have hb : (wa ptr off).bv = ptr.bv + off.bv := by
      apply BitVec.eq_of_toNat_eq
      change (wa ptr off).val = (ptr.bv + off.bv).toNat
      rw [hfr, BitVec.toNat_add]; exact (Nat.mod_eq_of_lt (by omega : ptr.val + off.val < 2 ^ 64)).symm
    unfold specPtr; rw [hb, BitVec.add_assoc, BitVec.add_comm off.bv pptrShiftA, ← BitVec.add_assoc]
  exact ⟨hsp, K⟩

/-! ## `ReadState` / `WriteState` -/

section record
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
  {κ : U64 → U64} {n : Nat} {nA : U64} {m : McState}

set_option maxHeartbeats 2000000 in
theorem vcpuXfer.decErrA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hP : VcpuPlatAgreeA ar) {vc length buf : U64} {ex : Array obj.Slot 3#usize} {tf : Bool}
    {args : List U64} (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) w, args[i.val]? = some w → msg.syscall_arg st s (L.curW s) buf i = ok w)
    {extras : List (Cap × CslotPtr)} (hEx : ExtraOKA Z.th (L.mem s) ex extras)
    (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS)
    (hNoS2 : ∀ p sz r d mp ept asid va, capA st s (exAtA ex 0) = .Frame p sz r d mp ept asid va → ept = false)
    (hAg : tf = false → ∀ p sz r mp ept asid va off mask,
      capA st s (exAtA ex 0) = .Frame p sz r false mp ept asid va →
      args[0]? = some off → args[1]? = some mask → mask ≠ 0#u64 → FrameInputAgreeA st s σ (wa p off))
    (h : vcpu.decode_state_transfer st ar s a vc length buf ex tf = ok (.Err x, s', a')) :
    VcErrA σ x (decodeVcpuStateTransfer (Z := Unit) (specPtr vc) (args.map UScalar.bv) extras tf) := by
  unfold vcpu.decode_state_transfer at h
  by_cases hlen2 : length < 2#u64
  · rw [if_pos hlen2] at h
    refine truncA (errInjA h) ?_
    have hlt : (args.map UScalar.bv).length < 2 := by rw [List.length_map, ← hlen]; exact hlen2
    unfold decodeVcpuStateTransfer; exact ndE_whenE_true (Or.inl hlt) _ _ _
  rw [if_neg hlen2] at h
  have hge2 : 2 ≤ args.length := by have : ¬ length.val < 2 := hlen2; omega
  rw [exAtA_idx0, bind_ok, show obj.Slot.is_null (exAtA ex 0) = ok (decide (exAtA ex 0 = 0#u64)) by
    unfold obj.Slot.is_null; rfl, bind_ok] at h
  cases extras with
  | nil =>
    have h0 : exAtA ex 0 = 0#u64 := hEx.2.2 0 (by simp) (by decide)
    rw [if_pos (by simp [h0])] at h
    refine truncA (errInjA h) ?_
    unfold decodeVcpuStateTransfer; exact ndE_whenE_true (Or.inr rfl) _ _ _
  | cons ep rest =>
    obtain ⟨hne, -, -, hcr, -⟩ := srcOK_factsA J.j.1.place (hEx.2.1 0 (by simp))
    simp only [List.getElem_cons_zero] at hcr
    have hmem : exAtA ex 0 ∈ ex.val := by
      have hl : ex.val.length = 3 := by simpa using ex.property
      unfold exAtA; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have hos := hext _ hmem hne
    rw [if_neg (by simp [hne])] at h
    obtain ⟨off, mask, tl, rfl⟩ : ∃ off mask tl, args = off :: mask :: tl := by
      match args, hge2 with
      | off :: mask :: tl, _ => exact ⟨off, mask, tl, rfl⟩
    rw [show sched.cur_thread st s = ok (L.curW s) from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok,
      hargs 0#u64 off (by simp), bind_ok, hargs 1#u64 mask (by simp), bind_ok,
      sm_all_ok, bind_ok, lift_ok, bind_ok, lift_ok, bind_ok] at h
    have hnt : ¬ (((off :: mask :: tl).map UScalar.bv).length < 2 ∨ ep :: rest = []) := by simp
    by_cases hbad : (mask &&& ~~~63#u64 != 0#u64) = true
    · rw [if_pos hbad] at h
      refine invArgA 1#u64 1 rfl (errInjA h) ?_
      have : mask.bv &&& ~~~smAll ≠ 0 := fun e => by
        have h0 : mask &&& ~~~63#u64 = 0#u64 := u64_eq_of_bv_eq (by unfold smAll at e; exact e)
        rw [h0] at hbad; exact absurd hbad (by decide)
      unfold decodeVcpuStateTransfer
      rw [ndE_whenE_false hnt]
      exact ndE_whenE_true (by simpa [the] using this) _ _ _
    rw [if_neg hbad] at h
    have hokm : ¬ (mask.bv &&& ~~~smAll ≠ 0) :=
      fun hne => hbad (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
    rw [show obj.Slot.cap st (exAtA ex 0) s = ok (capAtA (L.mem s) (exAtA ex 0)) by
      rw [Fl4ProofsA64.P1.W7.R.ST.capA_eq, ← capAtA_eq], bind_ok] at h
    have noCap : x = .Sys (.InvalidCapability 1#u64) →
        (frameRightsDev ep.1 = none ∨ stateWindow ep.1 off.bv = none) →
        VcErrA σ x (decodeVcpuStateTransfer (Z := Unit) (specPtr vc) ((off :: mask :: tl).map UScalar.bv)
          (ep :: rest) tf) := by
      intro hx hnone
      refine invCapA hx ?_
      unfold decodeVcpuStateTransfer
      rw [ndE_whenE_false hnt, ndE_whenE_false (by simpa [the] using hokm)]
      simp only [List.map_cons, List.getElem?_cons_zero, the]
      rcases hnone with h | h <;> simp [h] <;> rfl
    obtain ⟨hwf, habs⟩ := hcr
    cases hc : capAtA (L.mem s) (exAtA ex 0) with
    | Frame ptr sz rt dev mp ept asid va =>
      have hc' : capA st s (exAtA ex 0) = .Frame ptr sz rt dev mp ept asid va := hc
      obtain rfl : ept = false := hNoS2 _ _ _ _ _ _ _ _ hc'
      rw [hc] at h habs; dsimp only at h
      have hep : ep.1 = .archObjectCap (.frameCap (specPtr ptr) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (mapDataA mp asid va)) := by rw [← habs]; rfl
      have hfrd : frameRightsDev ep.1 = some (vmRightsOfA rt, dev) := by rw [hep]; rfl
      set sw : Option ObjRef :=
        if off.bv &&& 63 ≠ 0 ∨ off.bv ≥ (1 : Word) <<< pageBitsForSize (frameSizeOfA sz) ∨
           (1 : Word) <<< pageBitsForSize (frameSizeOfA sz) - off.bv < smSize
        then none else some (specPtr ptr + off.bv) with hswd
      have hsw : stateWindow ep.1 off.bv = some sw := by
        rw [hep]; unfold stateWindow; dsimp only [sw]; split_ifs <;> rfl
      have capErr : x = .Sys (.InvalidCapability 1#u64) →
          (dev ∨ vmRightsOfA rt = vmKernelOnly ∨ (tf = true ∧ vmRightsOfA rt ≠ vmReadWrite)) →
          VcErrA σ x (decodeVcpuStateTransfer (Z := Unit) (specPtr vc) ((off :: mask :: tl).map UScalar.bv)
            (ep :: rest) tf) := by
        intro hx hb
        refine invCapA hx ?_
        unfold decodeVcpuStateTransfer
        rw [ndE_whenE_false hnt, ndE_whenE_false (by simpa [the] using hokm)]
        simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, the, hfrd, hsw]
        unfold NonDetE.whenE; rw [if_pos hb]; exact ndE_throw_bind _ _ _
      cases dev with
      | true => rw [if_pos rfl] at h; exact capErr (errInjA h) (Or.inl rfl)
      | false =>
      rw [if_neg Bool.false_ne_true] at h
      have hwf' : 1 ≤ rt.val ∧ rt.val ≤ 3 := by rw [hc] at hwf; exact ⟨hwf.1, hwf.2.1⟩
      have hr : rt.val = 1 ∨ rt.val = 2 ∨ rt.val = 3 := by omega
      have hko : vmRightsOfA rt = vmKernelOnly ↔ rt = capability.VM_KERNEL_ONLY := by
        constructor
        · intro e
          rcases hr with h1 | h2 | h3
          · exact UScalar.eq_of_val_eq (by simp [h1, capability.VM_KERNEL_ONLY])
          · have := (Set.ext_iff.1 e .allowRead).1 (by simp [vmRightsOfA, vmReadOnly, h2])
            simp [vmKernelOnly] at this
          · have := (Set.ext_iff.1 e .allowRead).1 (by simp [vmRightsOfA, vmReadWrite, h3])
            simp [vmKernelOnly] at this
        · intro e; subst e; simp [vmRightsOfA, capability.VM_KERNEL_ONLY]
      have hrw : vmRightsOfA rt = vmReadWrite ↔ rt = capability.VM_READ_WRITE := by
        constructor
        · intro e
          rcases hr with h1 | h2 | h3
          · have := (Set.ext_iff.1 e .allowWrite).2 (by simp [vmReadWrite])
            simp [vmRightsOfA, vmKernelOnly, h1] at this
          · have := (Set.ext_iff.1 e .allowWrite).2 (by simp [vmReadWrite])
            simp [vmRightsOfA, vmReadOnly, h2] at this
          · exact UScalar.eq_of_val_eq (by simp [h3, capability.VM_READ_WRITE])
        · intro e; subst e; simp [vmRightsOfA, capability.VM_READ_WRITE]
      by_cases hk : rt = capability.VM_KERNEL_ONLY
      · rw [if_pos hk] at h; exact capErr (errInjA h) (Or.inr (Or.inl (hko.2 hk)))
      rw [if_neg hk] at h
      obtain ⟨bits, hbits, h12, h64, hand, hpb, hnat⟩ := frameSzA sz
      -- the part after the rights checks
      have body : (tf = true → vmRightsOfA rt = vmReadWrite) → (do
            let i3 ← capability.FrameSize.bits sz
            let i4 ← lift (i3 &&& 63#u64)
            let size1 ← 1#u64 <<< i4
            let i5 ← lift (off &&& 63#u64)
            if i5 != 0#u64 then do
              let r ← error.invalid_arg Unit 0#u64
              ok (r, s, a)
            else if off >= size1 then do
              let r ← error.invalid_arg Unit 0#u64
              ok (r, s, a)
            else do
              let i6 ← size1 - off
              if i6 < fl4_abi.consts.vcpu_state_mask.SIZE then do
                let r ← error.invalid_arg Unit 0#u64
                ok (r, s, a)
              else do
                let frame ← lift (wa ptr off)
                let lrs ← vcpu.num_lrs ar a
                let i7 ← ar.vcpu_gic_version a
                let a1 := Array.repeat 16#usize 0#u64
                if tf then do
                  let (s2, a2) ← vcpu.stall_vcpu st ar s a vc
                  let s3 ← sched.set_thread_state st s2 (L.curW s) sched.TS_RESTART
                  if tf then do
                    let s4 ← vcpu.read_state_to_frame st ar s3 a2 vc frame mask
                    ok (core.result.Result.Ok (), s4, a2)
                  else do
                    let s4 ← vcpu.write_state_from_frame st ar s3 a2 vc frame mask (0#u64, a1)
                    ok (core.result.Result.Ok (), s4, a2)
                else do
                  let i8 ← fl4_abi.consts.vcpu_state_mask.VGIC
                  let i9 ← fl4_abi.consts.vcpu_state_mask.VGIC_LR
                  let i10 ← lift (i8 ||| i9)
                  let i11 ← lift (mask &&& i10)
                  if i11 != 0#u64 then do
                    let o ← vcpu.read_vgic_frame st s frame lrs (i7 = 3#u64)
                    match o with
                    | none => do
                      let r ← error.invalid_arg Unit 1#u64
                      ok (r, s, a)
                    | some v => do
                      let (s2, a2) ← vcpu.stall_vcpu st ar s a vc
                      let s3 ← sched.set_thread_state st s2 (L.curW s) sched.TS_RESTART
                      if tf then do
                        let s4 ← vcpu.read_state_to_frame st ar s3 a2 vc frame mask
                        ok (core.result.Result.Ok (), s4, a2)
                      else do
                        let s4 ← vcpu.write_state_from_frame st ar s3 a2 vc frame mask v
                        ok (core.result.Result.Ok (), s4, a2)
                  else do
                    let (s2, a2) ← vcpu.stall_vcpu st ar s a vc
                    let s3 ← sched.set_thread_state st s2 (L.curW s) sched.TS_RESTART
                    if tf then do
                      let s4 ← vcpu.read_state_to_frame st ar s3 a2 vc frame mask
                      ok (core.result.Result.Ok (), s4, a2)
                    else do
                      let s4 ← vcpu.write_state_from_frame st ar s3 a2 vc frame mask (0#u64, a1)
                      ok (core.result.Result.Ok (), s4, a2)) = ok (.Err x, s', a') →
          VcErrA σ x (decodeVcpuStateTransfer (Z := Unit) (specPtr vc) ((off :: mask :: tl).map UScalar.bv)
            (ep :: rest) tf) := by
        intro hrok h
        have hncap : ¬ (false = true ∨ vmRightsOfA rt = vmKernelOnly ∨ (tf = true ∧ vmRightsOfA rt ≠ vmReadWrite)) := by
          rintro (e | e | e)
          · exact Bool.false_ne_true e
          · exact hk (hko.1 e)
          · exact e.2 (hrok e.1)
        rw [hbits, bind_ok] at h
        have spec : VcErrA σ x ((match (generalizing := false) sw with
              | none => NonDetE.throwError (.invalidArgument 0)
              | some frame =>
                if ¬ tf = true ∧ mask.bv &&& (smVgic ||| smVgicLr) ≠ 0 then do
                  let vg ← NonDetE.liftE <| readVgicFrame (Z := Unit) frame
                  match vg with
                  | some vg => NonDetE.returnOk (.stateTransfer (specPtr vc) frame mask.bv tf vg)
                  | none => NonDetE.throwError (.invalidArgument 1)
                else NonDetE.returnOk (.stateTransfer (specPtr vc) frame mask.bv tf (0, [])) :
              SEMonad Unit Fl4VcpuInvocation)) →
            VcErrA σ x (decodeVcpuStateTransfer (Z := Unit) (specPtr vc) ((off :: mask :: tl).map UScalar.bv)
              (ep :: rest) tf) := by
          rintro ⟨e', hr, hv⟩
          refine ⟨e', ?_, hv⟩
          unfold decodeVcpuStateTransfer
          rw [ndE_whenE_false hnt, ndE_whenE_false (by simpa [the] using hokm)]
          simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, the, hfrd, hsw]
          unfold NonDetE.whenE; rw [if_neg hncap, ndE_pure_bindA]
          exact hr
        apply spec
        rcases windowErrA h64 hnat h hand with ⟨hx, hb⟩ | ⟨hok, h8, hfit, h⟩
        · have : sw = none := by rw [hswd, hpb]; erw [if_pos hb]
          rw [this]; exact invArgA 0#u64 0 rfl hx rfl
        have : sw = some (specPtr ptr + off.bv) := by rw [hswd, hpb]; erw [if_neg hok]
        rw [this]; dsimp only
        rw [lift_ok, bind_ok, vcpu_num_lrs_eqA hP a, bind_ok] at h
        obtain ⟨g, hg, hgv⟩ := hP.gic a
        rw [hg, bind_ok] at h
        cases tf with
        | true =>
          exfalso
          rw [if_pos rfl] at h
          repeat (first | (with_reducible exact (noOkA h).elim) | (rw [if_pos rfl] at h) | (rw [if_neg Bool.false_ne_true] at h) | (dsimp only [Bool.false_eq_true, eq_self, ↓reduceIte] at h) | (rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec, bind_ok] at h) | (refine (bind_eq_ok h).elim fun p hp => ?_; obtain ⟨-, h⟩ := hp; (try obtain ⟨_, _⟩ := p)))
          try simp only [↓reduceIte] at h
          repeat (first | (with_reducible exact (noOkA h).elim) | (rw [if_pos rfl] at h) | (rw [if_neg Bool.false_ne_true] at h) | (dsimp only [Bool.false_eq_true, eq_self, ↓reduceIte] at h) | (rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec, bind_ok] at h) | (refine (bind_eq_ok h).elim fun p hp => ?_; obtain ⟨-, h⟩ := hp; (try obtain ⟨_, _⟩ := p)))
          all_goals (first | (dsimp only [Bool.false_eq_true, eq_self, ↓reduceIte] at h; exact noOkA h) | exact noOkA h)
        | false =>
        rw [if_neg Bool.false_ne_true, sm_vgic_ok, bind_ok, sm_vgic_lr_ok, bind_ok, lift_ok, bind_ok, lift_ok,
          bind_ok] at h
        by_cases hvg : (mask &&& (8#u64 ||| 32#u64) != 0#u64) = true
        swap
        · exfalso
          rw [if_neg hvg] at h
          repeat (first | (with_reducible exact (noOkA h).elim) | (rw [if_pos rfl] at h) | (rw [if_neg Bool.false_ne_true] at h) | (dsimp only [Bool.false_eq_true, eq_self, ↓reduceIte] at h) | (rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec, bind_ok] at h) | (refine (bind_eq_ok h).elim fun p hp => ?_; obtain ⟨-, h⟩ := hp; (try obtain ⟨_, _⟩ := p)))
          try simp only [Bool.false_eq_true, ↓reduceIte] at h
          repeat (first | (with_reducible exact (noOkA h).elim) | (rw [if_pos rfl] at h) | (rw [if_neg Bool.false_ne_true] at h) | (dsimp only [Bool.false_eq_true, eq_self, ↓reduceIte] at h) | (rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec, bind_ok] at h) | (refine (bind_eq_ok h).elim fun p hp => ?_; obtain ⟨-, h⟩ := hp; (try obtain ⟨_, _⟩ := p)))
          all_goals (first | (dsimp only [Bool.false_eq_true, eq_self, ↓reduceIte] at h; exact noOkA h) | exact noOkA h)
        rw [if_pos hvg] at h
        have hvgb : mask.bv &&& (smVgic ||| smVgicLr) ≠ 0 := fun e => by
          have : mask &&& (8#u64 ||| 32#u64) = 0#u64 := u64_eq_of_bv_eq e
          simp [this] at hvg
        have hmnz : mask ≠ 0#u64 := fun e => by subst e; exact hvgb (by decide)
        obtain ⟨res, hres, h⟩ := bind_eq_ok h
        cases res with
        | some v =>
          exfalso
          dsimp only at h
          repeat (first | (with_reducible exact (noOkA h).elim) | (rw [if_pos rfl] at h) | (rw [if_neg Bool.false_ne_true] at h) | (dsimp only [Bool.false_eq_true, eq_self, ↓reduceIte] at h) | (rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec, bind_ok] at h) | (refine (bind_eq_ok h).elim fun p hp => ?_; obtain ⟨-, h⟩ := hp; (try obtain ⟨_, _⟩ := p)))
          try simp only [Bool.false_eq_true, ↓reduceIte] at h
          repeat (first | (with_reducible exact (noOkA h).elim) | (rw [if_pos rfl] at h) | (rw [if_neg Bool.false_ne_true] at h) | (dsimp only [Bool.false_eq_true, eq_self, ↓reduceIte] at h) | (rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec, bind_ok] at h) | (refine (bind_eq_ok h).elim fun p hp => ?_; obtain ⟨-, h⟩ := hp; (try obtain ⟨_, _⟩ := p)))
          all_goals (first | (dsimp only [Bool.false_eq_true, eq_self, ↓reduceIte] at h; exact noOkA h) | exact noOkA h)
        | none =>
          obtain ⟨hsp, hread⟩ := vgicNoneA J hos hc' hbits h12 h8 hfit
            (hAg rfl _ _ _ _ _ _ _ off mask hc' rfl rfl hmnz) rfl hgv hres rfl
          rw [hsp] at hread
          refine invArgA 1#u64 1 rfl (errInjA h) ?_
          rw [if_pos ⟨by decide, hvgb⟩, ndE_liftE_bind _ _ _ _ none hread]; rfl
      cases tf with
      | false =>
        rw [if_neg Bool.false_ne_true] at h
        exact body (fun e => (Bool.false_ne_true e).elim) h
      | true =>
        rw [if_pos rfl] at h
        by_cases hnrw : (rt != capability.VM_READ_WRITE) = true
        · rw [if_pos hnrw] at h
          exact capErr (errInjA h) (Or.inr (Or.inr ⟨rfl, fun e => (bne_iff_ne.1 hnrw) (hrw.1 e)⟩))
        · rw [if_neg hnrw] at h
          exact body (fun _ => hrw.2 (by by_contra e; exact hnrw (bne_iff_ne.2 e))) h
    | PageTable p mp asid va =>
      rw [hc] at h habs; dsimp only at h
      cases mp
      · exact noCap (errInjA h) (Or.inl (by rw [← habs]; rfl))
      · cases hep : ep.1 with
        | archObjectCap ac =>
          cases ac with
          | pageTableCap _ _ _ => exact noCap (errInjA h) (Or.inl (by rw [hep]; rfl))
          | _ => rw [hep] at habs; cases habs
        | _ => rw [hep] at habs; cases habs
    | _ =>
      rw [hc] at h habs hwf; dsimp only at h
      first
      | exact False.elim hwf
      | exact noCap (errInjA h) (Or.inl (by rw [← habs]; rfl))

/-! ## `Run` -/

set_option maxHeartbeats 2000000 in
theorem vcpuRun.decErrA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hP : VcpuPlatAgreeA ar) {Ub : Set U64} {vc length buf : U64} {call : Bool}
    (C : VcpuDecCtxA (L := L) (ar := ar) AR Z H OS U Ac Pp Tb Ub Lv ia ie s a σ m vc)
    {args : List U64} (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) w, args[i.val]? = some w → msg.syscall_arg st s (L.curW s) buf i = ok w)
    (hAg : ∀ p sz r mp ept asid va off mask,
      capA st s (sbWordA (L.curW s)) = .Frame p sz r false mp ept asid va →
      args[0]? = some off → args[1]? = some mask → mask ≠ 0#u64 → FrameInputAgreeA st s σ (wa p off))
    (h : vcpu.decode_run st ar s a vc length call buf = ok (.Err x, s', a')) :
    VcErrA σ x (decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) call) := by
  unfold vcpu.decode_run at h
  cases call with
  | false =>
    rw [if_neg Bool.false_ne_true] at h
    refine illA (errInjA h) ?_
    unfold decodeVcpuRun NonDetE.unlessE; rw [if_neg Bool.false_ne_true]; exact ndE_throw_bind _ _ _
  | true =>
  rw [if_pos rfl] at h
  by_cases hlt3 : length < 3#u64
  · rw [if_pos hlt3] at h
    refine truncA (errInjA h) ?_
    have hl : (args.map UScalar.bv).length < 3 := by rw [List.length_map, ← hlen]; exact hlt3
    unfold decodeVcpuRun NonDetE.unlessE; rw [if_pos rfl, ndE_pure_bindA]
    exact ndE_whenE_true hl _ _ _
  rw [if_neg hlt3] at h
  have hge3 : 3 ≤ args.length := by change ¬ length.val < 3 at hlt3; omega
  obtain ⟨a0, a1, a2, tl, rfl⟩ : ∃ a0 a1 a2 tl, args = a0 :: a1 :: a2 :: tl := by
    match args, hge3 with
    | a0 :: a1 :: a2 :: tl, _ => exact ⟨a0, a1, a2, tl, rfl⟩
  have ha0 := hargs 0#u64 a0 (by simp)
  have ha1 := hargs 1#u64 a1 (by simp)
  have ha2 := hargs 2#u64 a2 (by simp)
  rw [show sched.cur_thread st s = ok (L.curW s) from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok,
    ha0, bind_ok, ha1, bind_ok, ha2, bind_ok, sm_all_ok, bind_ok, lift_ok, bind_ok, lift_ok, bind_ok] at h
  set ct := L.curW s with hctd
  have hcurT : ct ∈ Z.T := C.E.j.1.curT (L.cpu s) C.E.j.1.sch.cpuCs
  have hct : σ.curThread = specPtr ct := C.E.j.1.sch.curThread
  have hsmAll : smAll = (63#u64).bv := rfl
  have pre : (decodeVcpuRun (Z := Unit) (specPtr vc) ((a0 :: a1 :: a2 :: tl).map UScalar.bv) true).run σ =
      ((do NonDetE.whenE (a1.bv &&& ~~~smAll ≠ 0) <| NonDetE.throwError (.invalidArgument 1)
           NonDetE.whenE (a2.bv &&& ~~~smAll ≠ 0) <| NonDetE.throwError (.invalidArgument 2)
           let buf ← NonDetE.liftE <| getCap (specPtr ct, tcbCnodeIndex 2)
           match frameRightsDev buf, stateWindow buf a0.bv with
           | some (R, dev), some w => do
             NonDetE.whenE (dev ∨ R ≠ vmReadWrite) <| NonDetE.throwError .illegalOperation
             match w with
             | none => NonDetE.throwError (.invalidArgument 0)
             | some frame => do
               let v ← NonDetE.liftE <| getVcpu (specPtr vc)
               let ctVcpu ← NonDetE.liftE <| archThreadGet ArchTcb.tcbVcpu (specPtr ct)
               NonDetE.whenE (v.vcpuTcb = none ∨ v.vcpuTcb = some (specPtr ct) ∨ ctVcpu ≠ none) <|
                 NonDetE.throwError .illegalOperation
               NonDetE.whenE (v.vcpuExt.runCaller ≠ none) <| NonDetE.throwError .deleteFirst
               if a1.bv &&& (smVgic ||| smVgicLr) ≠ 0 then do
                 let vg ← NonDetE.liftE <| readVgicFrame frame
                 match vg with
                 | some vg => NonDetE.returnOk (.run (specPtr vc) (specPtr ct) frame a0.bv a1.bv a2.bv vg)
                 | none => NonDetE.throwError (.invalidArgument 1)
               else NonDetE.returnOk (.run (specPtr vc) (specPtr ct) frame a0.bv a1.bv a2.bv (0, []))
           | _, _ => NonDetE.throwError .illegalOperation : SEMonad Unit Fl4VcpuInvocation)).run σ := by
    unfold decodeVcpuRun
    rw [NonDetE.unlessE, if_pos rfl, ndE_pure_bindA,
        NonDetE.whenE, if_neg (by rw [List.length_map, ← hlen]; exact hlt3), ndE_pure_bindA]
    unfold NonDetE.liftE
    change ((NonDet.gets (fun s : State Unit => s.curThread) >>= fun t => NonDet.pure (Except.ok t)) >>= _) σ = _
    rw [nd_bind_assocSc, nd_bind_oneSc (m := NonDet.gets _) rfl, nd_bind_oneSc (m := NonDet.pure _) rfl]
    dsimp only [ExceptT.bindCont]
    rw [hct]
    simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, the]; rfl
  by_cases hm1 : (a1 &&& ~~~63#u64 != 0#u64) = true
  · rw [if_pos hm1] at h
    refine invArgA 1#u64 1 rfl (errInjA h) ?_
    have : a1.bv &&& ~~~smAll ≠ 0 := fun e => by
      rw [hsmAll] at e
      have h0 : a1 &&& ~~~63#u64 = 0#u64 := u64_eq_of_bv_eq e
      rw [h0] at hm1; revert hm1; decide
    rw [pre]; exact ndE_whenE_true this _ _ _
  rw [if_neg hm1, lift_ok, bind_ok, lift_ok, bind_ok] at h
  have hm10 : ¬ (a1.bv &&& ~~~smAll ≠ 0) := fun e => hm1 (bne_iff_ne.2 fun e' => e (by
    rw [hsmAll]; exact congrArg UScalar.bv e'))
  by_cases hm2 : (a2 &&& ~~~63#u64 != 0#u64) = true
  · rw [if_pos hm2] at h
    refine invArgA 2#u64 2 rfl (errInjA h) ?_
    have : a2.bv &&& ~~~smAll ≠ 0 := fun e => by
      rw [hsmAll] at e
      have h0 : a2 &&& ~~~63#u64 = 0#u64 := u64_eq_of_bv_eq e
      rw [h0] at hm2; revert hm2; decide
    rw [pre, NonDetE.whenE, if_neg hm10, ndE_pure_bindA]
    exact ndE_whenE_true this _ _ _
  rw [if_neg hm2] at h
  have hm20 : ¬ (a2.bv &&& ~~~smAll ≠ 0) := fun e => hm2 (bne_iff_ne.2 fun e' => e (by
    rw [hsmAll]; exact congrArg UScalar.bv e'))
  rw [show obj.Tcb.slot ct layout.tcb.SLOT_BUFFER = ok (sbWordA ct) by
      simp [obj.Tcb.slot, lift, sbWordA, layout.tcb.SLOT_BUFFER, layout.cte.SIZE], bind_ok,
    show obj.Slot.cap st (sbWordA ct) s = ok (capAtA (L.mem s) (sbWordA ct)) by
      rw [Fl4ProofsA64.P1.W7.R.ST.capA_eq, ← capAtA_eq], bind_ok] at h
  obtain ⟨xct, hkct, hslots⟩ := C.E.j.1.st.tcb ct ((C.E.j.1.thT ct).2 hcurT)
  have hsr := hslots 2 (by unfold tcbSlotsA; decide)
  have hsbeq : slotAddrA (specPtr ct) (BitVec.ofNat 64 2) = sbWordA ct := bufSlot_eqA ct
  have hmap : tcbCnodeMap xct (tcbCnodeIndex 2) = some xct.tcbIpcframe := by
    unfold tcbCnodeMap tcbCnodeIndex; rfl
  rw [hsbeq] at hsr
  have hrel : CapRelA (capAtA (L.mem s) (sbWordA ct)) xct.tcbIpcframe := by simpa [SlotRelA, hmap] using hsr
  have hsbOS : sbWordA ct ∈ OS :=
    C.hsub (sbWordA ct) ⟨ct, Or.inr ⟨(C.E.j.1.thT ct).2 hcurT, 2, by unfold tcbSlotsA; decide, hsbeq.symm⟩⟩
  have preB : (decodeVcpuRun (Z := Unit) (specPtr vc) ((a0 :: a1 :: a2 :: tl).map UScalar.bv) true).run σ =
      ((match frameRightsDev xct.tcbIpcframe, stateWindow xct.tcbIpcframe a0.bv with
        | some (R, dev), some w => do
          NonDetE.whenE (dev ∨ R ≠ vmReadWrite) <| NonDetE.throwError .illegalOperation
          match w with
          | none => NonDetE.throwError (.invalidArgument 0)
          | some frame => do
            let v ← NonDetE.liftE <| getVcpu (specPtr vc)
            let ctVcpu ← NonDetE.liftE <| archThreadGet ArchTcb.tcbVcpu (specPtr ct)
            NonDetE.whenE (v.vcpuTcb = none ∨ v.vcpuTcb = some (specPtr ct) ∨ ctVcpu ≠ none) <|
              NonDetE.throwError .illegalOperation
            NonDetE.whenE (v.vcpuExt.runCaller ≠ none) <| NonDetE.throwError .deleteFirst
            if a1.bv &&& (smVgic ||| smVgicLr) ≠ 0 then do
              let vg ← NonDetE.liftE <| readVgicFrame frame
              match vg with
              | some vg => NonDetE.returnOk (.run (specPtr vc) (specPtr ct) frame a0.bv a1.bv a2.bv vg)
              | none => NonDetE.throwError (.invalidArgument 1)
            else NonDetE.returnOk (.run (specPtr vc) (specPtr ct) frame a0.bv a1.bv a2.bv (0, []))
        | _, _ => NonDetE.throwError .illegalOperation : SEMonad Unit Fl4VcpuInvocation)).run σ := by
    rw [pre, NonDetE.whenE, if_neg hm10, ndE_pure_bindA, NonDetE.whenE, if_neg hm20, ndE_pure_bindA]
    unfold NonDetE.liftE
    change ((getCap (specPtr ct, tcbCnodeIndex 2) >>= fun c => NonDet.pure (Except.ok c)) >>= _) σ = _
    rw [nd_bind_assocSc, nd_bind_oneSc (getCap_tcbIpcframe_runA hkct), nd_bind_oneSc (m := NonDet.pure _) rfl]; rfl
  have illBuf : x = .Sys .IllegalOperation → (∀ p r sz d mp, xct.tcbIpcframe ≠ .archObjectCap (.frameCap p r sz d mp)) →
      VcErrA σ x (decodeVcpuRun (Z := Unit) (specPtr vc) ((a0 :: a1 :: a2 :: tl).map UScalar.bv) true) := by
    intro hx hnf
    refine illA hx ?_
    rw [preB]
    cases hf : xct.tcbIpcframe with
    | archObjectCap ac =>
      cases ac with
      | frameCap p r sz d mp => exact absurd hf (hnf p r sz d mp)
      | _ => rfl
    | _ => rfl
  obtain ⟨hwf, habs⟩ := hrel
  cases hc : capAtA (L.mem s) (sbWordA ct) with
  | Frame ptr sz rt dev mp ept asid va =>
    have hc' : capA st s (sbWordA ct) = .Frame ptr sz rt dev mp ept asid va := hc
    obtain rfl : ept = false := by
      have hbn := J.bufNative ct hcurT
      rw [bufSlot_eqA ct, hc] at hbn; exact hbn
    rw [hc] at h habs; dsimp only at h
    have hbuf : xct.tcbIpcframe = .archObjectCap (.frameCap (specPtr ptr) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (mapDataA mp asid va)) := by rw [← habs]; rfl
    cases dev with
    | true =>
      rw [if_pos rfl] at h
      refine illA (errInjA h) ?_
      rw [preB, hbuf]; unfold frameRightsDev stateWindow; dsimp only
      split_ifs <;> exact ndE_whenE_true (Or.inl rfl) _ _ _
    | false =>
    rw [if_neg Bool.false_ne_true] at h
    by_cases hrw : (rt != capability.VM_READ_WRITE) = true
    · rw [if_pos hrw] at h
      refine illA (errInjA h) ?_
      have hne : vmRightsOfA rt ≠ vmReadWrite := by
        have hne : rt ≠ capability.VM_READ_WRITE := bne_iff_ne.1 hrw
        rw [hc] at hwf; unfold CapWfA at hwf
        unfold capability.VM_READ_WRITE at hne
        intro e
        have h0 : rt.val = 3 := by
          rcases hwf with ⟨h1, h2, -⟩
          have : rt.val = 1 ∨ rt.val = 2 ∨ rt.val = 3 := by omega
          rcases this with h | h | h
          · have haw := (Set.ext_iff.1 e .allowWrite).2 (by simp [vmReadWrite]); simp [vmRightsOfA, vmKernelOnly, h] at haw
          · have haw := (Set.ext_iff.1 e .allowWrite).2 (by simp [vmReadWrite]); simp [vmRightsOfA, vmReadOnly, h] at haw
          · exact h
        exact hne (UScalar.eq_of_val_eq h0)
      rw [preB, hbuf]; unfold frameRightsDev stateWindow; dsimp only
      split_ifs <;> exact ndE_whenE_true (Or.inr hne) _ _ _
    rw [if_neg hrw] at h
    have hr : vmRightsOfA rt = vmReadWrite := by
      have : rt = capability.VM_READ_WRITE := by by_contra e; exact hrw (bne_iff_ne.2 e)
      rw [this]; unfold vmRightsOfA capability.VM_READ_WRITE vmReadWrite; rfl
    obtain ⟨bits, hbits, h12, h64, hand, hpb, hnat⟩ := frameSzA sz
    rw [hbits, bind_ok] at h
    rcases windowErrA h64 hnat h hand with ⟨hx, hb⟩ | ⟨hok, h8, hfit, h⟩
    · refine invArgA 0#u64 0 rfl hx ?_
      rw [preB, hbuf]; unfold frameRightsDev stateWindow; dsimp only
      rw [hpb]; erw [if_pos hb]; dsimp only
      unfold NonDetE.whenE; rw [if_neg (by simp [hr])]
      change ((NonDet.pure (Except.ok ())) >>= _) σ = _
      rw [nd_bind_oneSc (m := NonDet.pure (Except.ok ())) rfl]; rfl
    rw [show vcpu.TCB = 0#u64 by unfold vcpu.TCB; rfl, lift_ok, bind_ok,
      show wa vc 0#u64 = vc by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds],
      L.read_eq, bind_ok] at h
    set vt := L.mem s vc with hvtd
    obtain ⟨v0, hkv, hvt, hrc⟩ := C.hV.core.obj vc C.hvc
    obtain ⟨xct', hkct', htv, -⟩ := C.hV.core.tcb ct hcurT
    rw [hkct] at hkct'; cases hkct'
    have preV : (decodeVcpuRun (Z := Unit) (specPtr vc) ((a0 :: a1 :: a2 :: tl).map UScalar.bv) true).run σ =
        ((do NonDetE.whenE (v0.vcpuTcb = none ∨ v0.vcpuTcb = some (specPtr ct) ∨ xct.tcbArch.tcbVcpu ≠ none) <|
               NonDetE.throwError .illegalOperation
             NonDetE.whenE (v0.vcpuExt.runCaller ≠ none) <| NonDetE.throwError .deleteFirst
             if a1.bv &&& (smVgic ||| smVgicLr) ≠ 0 then do
               let vg ← NonDetE.liftE <| readVgicFrame (specPtr ptr + a0.bv)
               match vg with
               | some vg => NonDetE.returnOk (.run (specPtr vc) (specPtr ct) (specPtr ptr + a0.bv) a0.bv a1.bv a2.bv vg)
               | none => NonDetE.throwError (.invalidArgument 1)
             else NonDetE.returnOk (.run (specPtr vc) (specPtr ct) (specPtr ptr + a0.bv) a0.bv a1.bv a2.bv (0, [])) :
          SEMonad Unit Fl4VcpuInvocation)).run σ := by
      rw [preB, hbuf]; unfold frameRightsDev stateWindow; dsimp only
      rw [hpb]; erw [if_neg hok]; dsimp only
      rw [NonDetE.whenE, if_neg (by simp [hr]), ndE_pure_bindA]
      unfold NonDetE.liftE
      change ((getVcpu (specPtr vc) >>= fun v => NonDet.pure (Except.ok v)) >>= _) σ = _
      rw [nd_bind_assocSc, nd_bind_oneSc (getVcpu_eqA hkv), nd_bind_oneSc (m := NonDet.pure _) rfl]
      change ((archThreadGet ArchTcb.tcbVcpu (specPtr ct) >>= fun tv => NonDet.pure (Except.ok tv)) >>= _) σ = _
      rw [nd_bind_assocSc, nd_bind_oneSc (archThreadGet_eqA _ hkct), nd_bind_oneSc (m := NonDet.pure _) rfl]; rfl
    have ill : x = .Sys .IllegalOperation →
        (v0.vcpuTcb = none ∨ v0.vcpuTcb = some (specPtr ct) ∨ xct.tcbArch.tcbVcpu ≠ none) →
        VcErrA σ x (decodeVcpuRun (Z := Unit) (specPtr vc) ((a0 :: a1 :: a2 :: tl).map UScalar.bv) true) := by
      intro hx hb
      refine illA hx ?_
      rw [preV]; exact ndE_whenE_true hb _ _ _
    by_cases hvt0 : vt = 0#u64
    · rw [if_pos hvt0] at h
      refine ill (errInjA h) (Or.inl ?_)
      rw [hvt]; change optRefA vt = _; rw [hvt0]; rfl
    rw [if_neg hvt0] at h
    by_cases hvtc : vt = ct
    · rw [if_pos hvtc] at h
      refine ill (errInjA h) (Or.inr (Or.inl ?_))
      rw [hvt]; change optRefA vt = _; rw [hvtc]; unfold optRefA; rw [if_neg (by rw [← hvtc]; exact hvt0)]
    rw [if_neg hvtc, show vcpu.bound st s ct = ok (L.mem s (wa ct 3664#u64)) by
      unfold vcpu.bound
      rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec, bind_ok, lift_ok, bind_ok, L.read_eq],
      bind_ok] at h
    have hsvt : v0.vcpuTcb = some (specPtr vt) := by
      rw [hvt]; change optRefA vt = _; unfold optRefA; rw [if_neg hvt0]
    have hne1 : v0.vcpuTcb ≠ none := by rw [hsvt]; simp
    have hne2 : v0.vcpuTcb ≠ some (specPtr ct) := by
      rw [hsvt]; intro e
      exact hvtc (specPtr_inj (Option.some.inj e))
    by_cases hb : (L.mem s (wa ct 3664#u64) != 0#u64) = true
    · rw [if_pos hb] at h
      refine ill (errInjA h) (Or.inr (Or.inr ?_))
      rw [htv]; unfold optRefA; rw [if_neg (bne_iff_ne.1 hb)]; simp
    rw [if_neg hb, show vcpu.RUN_CALLER = 24#u64 by unfold vcpu.RUN_CALLER; rfl, lift_ok, bind_ok, L.read_eq,
      bind_ok] at h
    have hb0 : L.mem s (wa ct 3664#u64) = 0#u64 := by by_contra e; exact hb (bne_iff_ne.2 e)
    have hn3 : ¬ (v0.vcpuTcb = none ∨ v0.vcpuTcb = some (specPtr ct) ∨ xct.tcbArch.tcbVcpu ≠ none) := by
      rintro (e | e | e)
      · exact hne1 e
      · exact hne2 e
      · exact e (by rw [htv, hb0]; rfl)
    by_cases hrcn : (L.mem s (wa vc 24#u64) != 0#u64) = true
    · rw [if_pos hrcn] at h
      refine vcErr_ofA (e' := .deleteFirst) (errInjA h) ?_ ?_
      · exact Or.inl trivial
      have : v0.vcpuExt.runCaller ≠ none := by
        rw [hrc]; unfold optRefA; rw [if_neg (bne_iff_ne.1 hrcn)]; simp
      rw [preV, NonDetE.whenE, if_neg hn3, ndE_pure_bindA]
      exact ndE_whenE_true this _ _ _
    rw [if_neg hrcn] at h
    have hrc0 : v0.vcpuExt.runCaller = none := by
      rw [hrc, show L.mem s (wa vc 24#u64) = 0#u64 by by_contra e; exact hrcn (bne_iff_ne.2 e)]; rfl
    rw [lift_ok, bind_ok, vcpu_num_lrs_eqA hP a, bind_ok] at h
    obtain ⟨g, hg, hgv⟩ := hP.gic a
    rw [hg, bind_ok, sm_vgic_ok, bind_ok, sm_vgic_lr_ok, bind_ok, lift_ok, bind_ok, lift_ok, bind_ok] at h
    by_cases hvg : (a1 &&& (8#u64 ||| 32#u64) != 0#u64) = true
    swap
    · exfalso
      rw [if_neg hvg] at h
      repeat (first | (with_reducible exact (noOkA h).elim) | (rw [if_pos rfl] at h) | (rw [if_neg Bool.false_ne_true] at h) | (dsimp only [Bool.false_eq_true, eq_self, ↓reduceIte] at h) | (rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec, bind_ok] at h) | (refine (bind_eq_ok h).elim fun p hp => ?_; obtain ⟨-, h⟩ := hp; (try obtain ⟨_, _⟩ := p)))
      all_goals (first | (dsimp only [Bool.false_eq_true, eq_self, ↓reduceIte] at h; exact noOkA h) | exact noOkA h)
    rw [if_pos hvg] at h
    have hvgb : a1.bv &&& (smVgic ||| smVgicLr) ≠ 0 := fun e => by
      have : a1 &&& (8#u64 ||| 32#u64) = 0#u64 := u64_eq_of_bv_eq e
      simp [this] at hvg
    have hmnz : a1 ≠ 0#u64 := fun e => by subst e; exact hvgb (by decide)
    obtain ⟨res, hres, h⟩ := bind_eq_ok h
    cases res with
    | some v =>
      exfalso
      dsimp only at h
      repeat (first | (with_reducible exact (noOkA h).elim) | (rw [if_pos rfl] at h) | (rw [if_neg Bool.false_ne_true] at h) | (dsimp only [Bool.false_eq_true, eq_self, ↓reduceIte] at h) | (rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec, bind_ok] at h) | (refine (bind_eq_ok h).elim fun p hp => ?_; obtain ⟨-, h⟩ := hp; (try obtain ⟨_, _⟩ := p)))
      all_goals (first | (dsimp only [Bool.false_eq_true, eq_self, ↓reduceIte] at h; exact noOkA h) | exact noOkA h)
    | none =>
      obtain ⟨hsp, hread⟩ := vgicNoneA J hsbOS hc' hbits h12 h8 hfit
        (hAg _ _ _ _ _ _ _ a0 a1 hc' rfl rfl hmnz) rfl hgv hres rfl
      rw [hsp] at hread
      refine invArgA 1#u64 1 rfl (errInjA h) ?_
      rw [preV, NonDetE.whenE, if_neg hn3, ndE_pure_bindA, NonDetE.whenE,
        if_neg (show ¬ v0.vcpuExt.runCaller ≠ none from fun e => e hrc0), ndE_pure_bindA,
        if_pos hvgb, ndE_liftE_bind _ _ _ _ none hread]; rfl
  | _ =>
    rw [hc] at h habs hwf; dsimp only at h
    first
    | exact False.elim hwf
    | (refine illBuf (errInjA h) fun p r sz d mp e => ?_
       rw [e] at habs; cases habs)
    | (rename_i p mp asid va
       refine illBuf (errInjA h) fun p r sz d mp' e => ?_
       rw [e] at habs
       cases mp <;> cases habs)

/-! ## The piece -/

set_option maxHeartbeats 16000000 in
/-- **`DecErrSpecPA` for VCPU caps** (module docstring). -/
theorem DecErrSpecPA.vcpu (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (hCsN : ∀ c ∈ Z.Cs, c.val < n)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    -- [S] no Stage-2-mapped frame as the first extra cap
    (hNoS2 : ∀ info buf (e : Array obj.Slot 3#usize), msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      ∀ p sz r d mp ept asid va, capA st s (exAtA e 0) = .Frame p sz r d mp ept asid va → ept = false)
    -- [S] `WriteState`'s input window
    (hAgreeWS : ∀ info buf (e : Array obj.Slot 3#usize), msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      ∀ p sz r mp ept asid va off mask, capA st s (exAtA e 0) = .Frame p sz r false mp ept asid va →
      msg.syscall_arg st s (L.curW s) buf 0#u64 = ok off → msg.syscall_arg st s (L.curW s) buf 1#u64 = ok mask →
      mask ≠ 0#u64 → FrameInputAgreeA st s σ (wa p off))
    -- [S] `Run`'s input window
    (hAgreeRun : ∀ buf, msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ∀ p sz r mp ept asid va off mask, capA st s (sbWordA (L.curW s)) = .Frame p sz r false mp ept asid va →
      msg.syscall_arg st s (L.curW s) buf 0#u64 = ok off → msg.syscall_arg st s (L.curW s) buf 1#u64 = ok mask →
      mask ≠ 0#u64 → FrameInputAgreeA st s σ (wa p off))
    {calling blocking donate : Bool} {cptr : U64} :
    DecErrSpecPA st ar Z.th s a σ calling blocking donate cptr VcpuCapA := by
  intro info buf r1 e x s' a' mi sl c excaps buffer args einfo ebuf elr eex hd hne hPc hlab hsl hcr hok hab hbv
    gmi _ _ _ gmrs
  obtain ⟨-, argsU, hargsE, hlen, hargs⟩ := J.argsLabA einfo hbv gmi gmrs
  subst hargsE
  obtain ⟨_, _, _, _, _, _, Q⟩ := J.siteA einfo ebuf elr eex
  obtain ⟨vc, hcap⟩ : ∃ vc, capA st s r1.slot = .Vcpu vc := by
    revert hPc
    generalize capA st s r1.slot = c0
    intro h
    cases c0 <;> first | exact ⟨_, rfl⟩ | exact h.elim
  rw [hcap] at hd hcr
  have hc2 : c = .archObjectCap (.vcpuCap (specPtr vc)) := by
    obtain ⟨-, habs⟩ := hcr
    rw [← habs]; rfl
  have J3 := J.toJStage3A
  have hslO : cslotAddrA sl ∈ OS := J3.j5.2.1 _ (hab.isSlot J3.j.1.place)
  have hcov : SlotCov st OS s (cslotAddrA sl) := by rw [← hsl]; exact Q.cov
  have hvc : vc ∈ Z.V := J3.j.2.1.cap _ (hab.isSlot J3.j.1.place) vc (by rw [← hsl]; exact hcap)
  have RS := J3.rsSiteA Q.hext hslO hcov J.actW J.running J.cur
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits7, KLv, W⟩ := J7A.unp J3.j7
  have C := J.vcpuDecCtxA W hCs hCsN h1 hvc
  have hcurT : L.curW s ∈ Z.T := J.sr.curT
  have hvcR : ∀ v ∈ Z.V, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      wa (L.curW s) K ≠ v ∧ wa (L.curW s) K ≠ wa v 24#u64 := fun v hv K _ hK => by
    have h0 : wa v 0#u64 = v := by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
    refine ⟨?_, (C.hV.place.disj_tcb v hv _ hcurT 24#u64 K (by decide) (by omega)).symm⟩
    have := (C.hV.place.disj_tcb v hv _ hcurT 0#u64 K (by decide) (by omega)).symm
    rwa [h0] at this
  -- it is enough to give the arch decoder's error
  suffices K : VcErrA σ x (fl4ArchDecodeInvocation (Z := Unit) calling (fl4LabelOf info.label.bv)
      (argsU.map UScalar.bv) (Fl4SpecA64.toBl cptr.bv) sl (.vcpuCap (specPtr vc)) excaps) by
    obtain ⟨e', hr, hv⟩ := K
    have run_dec : fl4DecodeInvocation (Z := Unit) calling false mi.miLabel (argsU.map UScalar.bv)
        (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer =
        Fl4Spec.NonDetE.liftME Fl4Invocation.invokeArchObject (fl4ArchDecodeInvocation (Z := Unit) calling
          (fl4LabelOf info.label.bv) (argsU.map UScalar.bv) (Fl4SpecA64.toBl cptr.bv) sl (.vcpuCap (specPtr vc))
          excaps) := by
      rw [hc2, hlab]; rfl
    rw [run_dec]
    exact decErr_ofA hv (run_liftME_errA hr)
  have lift : ∀ {d : SEMonad Unit Fl4VcpuInvocation}, VcErrA σ x d →
      VcErrA σ x (NonDetE.liftME Fl4ArchInvocation.vcpu d) :=
    fun ⟨e', hr, hv⟩ => ⟨e', liftME_vcpu_errA hr, hv⟩
  have top : ∀ {D : SEMonad Unit Fl4ArchInvocation} {p : Result (core.result.Result Unit error.Exc × S × A)},
      p ⦃ res => VcpuTopPostA (L := L) AR Z OS m calling σ (D.run σ) s res ⦄ → p = ok (.Err x, s', a') →
      VcErrA σ x D := fun K h => by
    rw [h, WP.spec_ok] at K
    exact K.2.2
  obtain ⟨hL60, hL61, hL62, hL63, hL64, hL67, hL68, hL69⟩ := fl4LabelOf_vcpu_eqA
  unfold syscall.decode_invocation at hd
  rw [show sched.cur_thread st s = ok (L.curW s) from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok] at hd
  dsimp only at hd
  unfold vcpu.decode at hd
  obtain ⟨Rp', Nt', extra', sp', Pl⟩ := RS.pl
  by_cases h60 : info.label = fl4_abi.label.ARMVCPUSetTCB
  · rw [h60] at hd ⊢; rw [if_pos rfl] at hd
    have hdec : fl4ArchDecodeInvocation (Z := Unit) calling (fl4LabelOf fl4_abi.label.ARMVCPUSetTCB.bv)
        (argsU.map UScalar.bv) (Fl4SpecA64.toBl cptr.bv) sl (.vcpuCap (specPtr vc)) excaps =
        decodeFl4VcpuSetTcb (specPtr vc) excaps := by
      unfold fl4ArchDecodeInvocation decodeFl4VcpuSetTcb; rw [hL60]; dsimp only [archL]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
      rfl
    obtain ⟨e', hr, hv⟩ := vcpuSetTcb.decErrA (σ := σ) J.j.1.place hok hd
    refine ⟨e', ?_, hv⟩
    rw [hdec]
    unfold decodeFl4VcpuSetTcb ExceptT.run
    change ((decodeVcpuSetTcb (Z := Unit) (.vcpuCap (specPtr vc)) excaps).run >>= _) σ = _
    rw [nd_bind_oneSc hr]; rfl
  rw [if_neg h60] at hd
  by_cases h61 : info.label = fl4_abi.label.ARMVCPUInjectIRQ
  · rw [h61] at hd ⊢; rw [if_pos rfl] at hd
    have hdec : fl4ArchDecodeInvocation (Z := Unit) calling (fl4LabelOf fl4_abi.label.ARMVCPUInjectIRQ.bv)
        (argsU.map UScalar.bv) (Fl4SpecA64.toBl cptr.bv) sl (.vcpuCap (specPtr vc)) excaps =
        NonDetE.liftME Fl4ArchInvocation.vcpu (decodeFl4VcpuInjectIrq (Z := Unit) (specPtr vc)
          (argsU.map UScalar.bv)) := by
      unfold fl4ArchDecodeInvocation; rw [hL61]; simp [archL]
    rw [hdec]
    exact top (vcpu_inject_irq_jA hP hAK C Pl RS.sym RS.run RS.cur RS.vs _ _ calling argsU hlen hargs) hd
  rw [if_neg h61] at hd
  by_cases h62 : info.label = fl4_abi.label.ARMVCPUReadReg
  · rw [h62] at hd ⊢; rw [if_pos rfl] at hd
    have hdec : fl4ArchDecodeInvocation (Z := Unit) calling (fl4LabelOf fl4_abi.label.ARMVCPUReadReg.bv)
        (argsU.map UScalar.bv) (Fl4SpecA64.toBl cptr.bv) sl (.vcpuCap (specPtr vc)) excaps =
        NonDetE.liftME Fl4ArchInvocation.vcpu (decodeFl4VcpuReadReg (Z := Unit) (specPtr vc)
          (argsU.map UScalar.bv)) := by
      unfold fl4ArchDecodeInvocation; rw [hL62]; simp [archL]
    rw [hdec]
    exact top (vcpu_read_reg_jA hP hAK C RS hvcR Pl RS.sym RS.run RS.cur RS.vs _ _ calling argsU hlen hargs) hd
  rw [if_neg h62] at hd
  by_cases h63 : info.label = fl4_abi.label.ARMVCPUWriteReg
  · rw [h63] at hd ⊢; rw [if_pos rfl] at hd
    have hdec : fl4ArchDecodeInvocation (Z := Unit) calling (fl4LabelOf fl4_abi.label.ARMVCPUWriteReg.bv)
        (argsU.map UScalar.bv) (Fl4SpecA64.toBl cptr.bv) sl (.vcpuCap (specPtr vc)) excaps =
        NonDetE.liftME Fl4ArchInvocation.vcpu (decodeFl4VcpuWriteReg (Z := Unit) (specPtr vc)
          (argsU.map UScalar.bv)) := by
      unfold fl4ArchDecodeInvocation; rw [hL63]; simp [archL]
    rw [hdec]
    exact top (vcpu_write_reg_jA hP hAK C Pl RS.sym RS.run RS.cur RS.vs _ _ calling argsU hlen hargs) hd
  rw [if_neg h63] at hd
  by_cases h64 : info.label = fl4_abi.label.ARMVCPUAckVPPI
  · rw [h64] at hd ⊢; rw [if_pos rfl] at hd
    have hdec : fl4ArchDecodeInvocation (Z := Unit) calling (fl4LabelOf fl4_abi.label.ARMVCPUAckVPPI.bv)
        (argsU.map UScalar.bv) (Fl4SpecA64.toBl cptr.bv) sl (.vcpuCap (specPtr vc)) excaps =
        NonDetE.liftME Fl4ArchInvocation.vcpu (decodeFl4VcpuAckVppi (Z := Unit) (specPtr vc)
          (argsU.map UScalar.bv)) := by
      unfold fl4ArchDecodeInvocation; rw [hL64]; simp [archL]
    rw [hdec]
    exact top (vcpu_ack_vppi_jA hAK C Pl RS.sym RS.run RS.cur RS.vs _ _ calling argsU hlen hargs) hd
  rw [if_neg h64] at hd
  by_cases h67 : info.label = fl4_abi.label.ARMVCPUReadState
  · rw [h67] at hd ⊢; rw [if_pos rfl] at hd
    have hdec : fl4ArchDecodeInvocation (Z := Unit) calling (fl4LabelOf fl4_abi.label.ARMVCPUReadState.bv)
        (argsU.map UScalar.bv) (Fl4SpecA64.toBl cptr.bv) sl (.vcpuCap (specPtr vc)) excaps =
        NonDetE.liftME Fl4ArchInvocation.vcpu (decodeVcpuStateTransfer (Z := Unit) (specPtr vc)
          (argsU.map UScalar.bv) excaps true) := by
      unfold fl4ArchDecodeInvocation; rw [hL67]; simp [archL]
    rw [hdec]
    exact lift (vcpuXfer.decErrA J hP hlen hargs hok Q.hext (hNoS2 _ _ _ einfo ebuf eex)
      (fun e => (Bool.noConfusion e)) hd)
  rw [if_neg h67] at hd
  by_cases h68 : info.label = fl4_abi.label.ARMVCPUWriteState
  · rw [h68] at hd ⊢; rw [if_pos rfl] at hd
    have hdec : fl4ArchDecodeInvocation (Z := Unit) calling (fl4LabelOf fl4_abi.label.ARMVCPUWriteState.bv)
        (argsU.map UScalar.bv) (Fl4SpecA64.toBl cptr.bv) sl (.vcpuCap (specPtr vc)) excaps =
        NonDetE.liftME Fl4ArchInvocation.vcpu (decodeVcpuStateTransfer (Z := Unit) (specPtr vc)
          (argsU.map UScalar.bv) excaps false) := by
      unfold fl4ArchDecodeInvocation; rw [hL68]; simp [archL]
    rw [hdec]
    exact lift (vcpuXfer.decErrA J hP hlen hargs hok Q.hext (hNoS2 _ _ _ einfo ebuf eex)
      (fun _ p sz r mp ept asid va off mask hc h0 h1' hm =>
        hAgreeWS _ _ _ einfo ebuf eex p sz r mp ept asid va off mask hc (hargs 0#u64 off h0) (hargs 1#u64 mask h1') hm)
      hd)
  rw [if_neg h68] at hd
  by_cases h69 : info.label = fl4_abi.label.ARMVCPURun
  · rw [h69] at hd ⊢; rw [if_pos rfl] at hd
    have hdec : fl4ArchDecodeInvocation (Z := Unit) calling (fl4LabelOf fl4_abi.label.ARMVCPURun.bv)
        (argsU.map UScalar.bv) (Fl4SpecA64.toBl cptr.bv) sl (.vcpuCap (specPtr vc)) excaps =
        NonDetE.liftME Fl4ArchInvocation.vcpu (decodeVcpuRun (Z := Unit) (specPtr vc) (argsU.map UScalar.bv)
          calling) := by
      unfold fl4ArchDecodeInvocation; rw [hL69]; simp [archL]
    rw [hdec]
    exact lift (vcpuRun.decErrA J hP C hlen hargs
      (fun p sz r mp ept asid va off mask hc h0 h1' hm =>
        hAgreeRun _ ebuf p sz r mp ept asid va off mask hc (hargs 0#u64 off h0) (hargs 1#u64 mask h1') hm) hd)
  rw [if_neg h69] at hd
  exact illA (errInjA hd) (fl4LabelOf_other_vcpu_illegalA info.label h60 h61 h62 h63 h64 h67 h68 h69
    calling (argsU.map UScalar.bv) (Fl4SpecA64.toBl cptr.bv) sl (specPtr vc) excaps σ)

end record

end

end

end Fl4ProofsA64.P3.ReplyErr
