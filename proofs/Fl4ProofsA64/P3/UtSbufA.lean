/-
P3 (aarch64, A64-P3 Untyped, `UtResetA`): **a retained thread's spec IPC buffer misses a childless untyped**
(the premise `hsbuf` of `utReset_startA`).

The thread's slot 2 holds a RAM frame cap or `Null` (`BufHold`), the spec's cap is its image (`StateRelA`), and a
childless untyped keeps the frame's heap object (A64 P1 `FrameOK`), so the whole frame is off the block (`ut_jointA`).
The spec's buffer is the frame's address plus its `tcbIpcBuffer` offset.

Named premise:
* [J] `hsal`: every TCB's `tcbIpcBuffer` is 1024-aligned (l4v: `is_aligned tcb_ipc_buffer msg_align_bits`;
  `msgAlignBits = 10`). **The record cannot supply it**: it relates the spec's `tcbIpcBuffer` to no FL4 word, and
  `EpStateRel.buf` aligns the buffer's words to 8 only, so 128 words may run past the frame's end.
-/
import Fl4ProofsA64.P3.UtDropCA
import Fl4ProofsA64.P3.UtZeroSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState} {p sb fi : U64}

/-- A page-offset of a 1024-aligned address leaves room for a whole buffer. -/
theorem ut_bufOffsetA (v : Word) (hv : v.toNat % 1024 = 0) (b : Nat) (h10 : 10 ≤ b) (h64 : b < 64) :
    (v &&& mask b).toNat + 1024 ≤ 2 ^ b := by
  have hm : (mask b : Word).toNat = 2 ^ b - 1 := by
    have h1 : 2 ^ b < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h64
    have h2 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have e1 : (mask b : Word) = BitVec.ofNat 64 (2 ^ b - 1) := by
      apply BitVec.eq_of_toNat_eq
      have e : ((1 : Word) <<< b).toNat = 2 ^ b := by
        rw [BitVec.toNat_shiftLeft, show (1 : Word).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
          Nat.mod_eq_of_lt h1]
      show (((1 : Word) <<< b) - 1).toNat = _
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e]; exact h2), e, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      rfl
    rw [e1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have e : (v &&& mask b).toNat = v.toNat % 2 ^ b := by
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  have hd : 1024 ∣ 2 ^ b := by
    rw [show (1024 : Nat) = 2 ^ 10 by norm_num]
    exact Nat.pow_dvd_pow 2 h10
  have h0 : v.toNat % 2 ^ b % 1024 = 0 := by rw [Nat.mod_mod_of_dvd _ hd, hv]
  have hlt : v.toNat % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
  obtain ⟨c, hc⟩ := hd
  have g := Nat.div_add_mod (v.toNat % 2 ^ b) 1024
  rw [e]
  omega

set_option maxHeartbeats 1000000 in
/-- **A retained thread's spec IPC buffer misses a childless untyped**, RAM or device, whose region holds the heap
objects it meets (module docstring). -/
theorem utSbufG_keptA {dev : Bool}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize} {x : U64}
    (R : UtDecP st H Z.Cs H.frame Rq Nt OS s ex x p sb fi dev)
    (hcx : capA st s x = .Untyped p sb fi dev)
    (hRin : RegionIn H p.val (p.val + 2 ^ sb.val))
    (he : cdt.ensure_no_children st s x = ok (.Ok ()))
    (hsal : ∀ t ∈ Z.T, ∀ y, σ.kheap (specPtr t) = some (.tcb y) → y.tcbIpcBuffer.toNat % 1024 = 0) :
    ∀ t ∈ Z.T, specPtr t ∉ utDA p sb.val → ∀ y b sbf, σ.kheap (specPtr t) = some (.tcb y) →
      ipcBufOfA b y = some sbf → UtBufOffA (utDA p sb.val) sbf := by
  intro t ht kt y b sbf hk hb
  obtain ⟨-, h47, hfi⟩ := R.utv
  have hsb : sb.val < 64 := by omega
  have hH : HeapOK H := R.heap
  have hsub : ∀ y, IsSlotA Z.th y → y ∈ OS := J.j5.2.1
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  have htr : TreeA st OS Z.G.chains Z.G.par s := J.j.1.cdt.tree.grow hsub fun y hy hn => hnul y hy hn
  have hrev : obj.Slot.revocable st x s = ok true := R.stz.1.2.1 x R.src (by rw [hcx]; rfl)
  have hnd : ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y x := cdt.ensure_no_children.noDesc R.os htr R.src hcx hrev he
  have P3 : PlaceA Z.th (L.ksb s) := J.j.1.place
  have hxs : IsSlotA Z.th x := by
    by_contra h
    rw [hnul x R.src h] at hcx
    cases hcx
  have hwf : SpNoOvA p sb.val := by
    obtain ⟨sl, habs, esl⟩ := IsSlotA.absA P3 hxs
    obtain ⟨ac, -, hr⟩ := ut_absRelA J.j.1.st habs
    have e : capAtA (L.mem s) (cslotAddrA sl) = capA st s x := by rw [esl]; rfl
    have h1 := hr.1
    rw [e, hcx] at h1
    exact h1
  have hsp : (specPtr p).toNat + 2 ^ sb.val ≤ 2 ^ 64 := ut_spNoOvA hsb hwf
  have hpfit : p.val + 2 ^ sb.val ≤ 2 ^ 64 := al_fit R.utv.1 (by omega) p.bv.isLt
  have hD : ∀ z : U64, specPtr z ∈ utDA p sb.val ↔ p.val ≤ z.val ∧ z.val < p.val + 2 ^ sb.val :=
    utD_memA hsb hpfit hsp
  have hbr := utD_bridgeA (H := H) hsb hpfit hsp hRin
  -- the thread's buffer slot
  have htH : H t = some .tcb := by
    have h : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    exact h
  have htf := hH.fits t _ htH
  have htth : Z.th t = some .tcb := (J.sr.thT t).2 ht
  obtain ⟨Pt, Ub7, vr, pool, armc, capc, vcc, frd, hic, sched, apart, frub, alub, vcub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, r2, kt7, hkl⟩ :=
    J.j7
  have hsbS : sbWordA t = slotIdx t layout.tcb.SLOT_BUFFER := by
    simp [sbWordA, slotIdx, layout.tcb.SLOT_BUFFER, layout.cte.SIZE]
  have hsbi : (layout.tcb.SLOT_BUFFER : U64).val < 7 := by simp [layout.tcb.SLOT_BUFFER]
  have hsbO : sbWordA t ∈ OS := by
    rw [hsbS]
    exact armc.case.ts t htH _ hsbi
  have hbc : BufCap (capA st s (sbWordA t)) := J.sys.sysl.bh _ hsbO ⟨t, htH, rfl⟩
  have hsbK : sbWordA t ∈ OffR p.val (p.val + 2 ^ sb.val) OS := by
    refine ⟨hsbO, ?_⟩
    have hout : t.val + 2 ^ HKind.tcb.bits ≤ p.val ∨ p.val + 2 ^ sb.val ≤ t.val := by
      have hnR : ¬ RegionD H p.val (p.val + 2 ^ sb.val) t := fun h => kt ((hbr t _ htH).2 h)
      unfold RegionD MeetsR at hnR
      rw [htH] at hnR
      simp only [Option.elim] at hnR
      have hpos : 0 < 2 ^ sb.val := Nat.two_pow_pos _
      have hpos' : 0 < 2 ^ HKind.tcb.bits := Nat.two_pow_pos _
      omega
    have hbits : 224 ≤ 2 ^ HKind.tcb.bits := by simp [HKind.bits]
    have hv : (sbWordA t).val = t.val + 32 * (layout.tcb.SLOT_BUFFER : U64).val := by
      rw [hsbS]
      unfold slotIdx
      have e32 : (32#u64 : U64).val = 32 := rfl
      have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
      rw [wa_valP, core.num.U64.wrapping_mul_val_eq, e32, hsz]
      omega
    omega
  -- the spec's cap is the image of FL4's
  obtain ⟨y', hk', hs⟩ := J.j.1.st.tcb t htth
  rw [hk] at hk'; cases hk'
  obtain ⟨ac, hac, hca⟩ := hs 2 (by decide)
  rw [tcbCnodeMap_twoA] at hac
  cases hac
  obtain ⟨-, hab⟩ := hca
  have hNative := J.bufNative t ht
  rw [capAtA_eq, bufSlot_eqA] at hNative hab
  rcases hbc with hn | ⟨ptr, size, rights, x1, x2, x3, x4, hc⟩
  · rw [hn] at hab
    replace hab : (Fl4SpecA64.Cap.nullCap) = y.tcbIpcframe := hab
    unfold ipcBufOfA at hb
    rw [← hab] at hb
    cases hb
  have hF' := FrameOK.reset R.fr htr.ut R.src hcx hnd hRin (OS' := OffR p.val (p.val + 2 ^ sb.val) OS) (fun y hy => hy.1)
    (s' := s) (i' := fi) hcx (fun _ _ _ => rfl)
  rw [hc] at hab hNative
  have hept : x2 = false := hNative
  subst hept
  obtain ⟨bits', hbits⟩ : ∃ bits', size.bits = ok bits' := by
    cases size <;> exact ⟨_, rfl⟩
  have hobj := hF' _ hsbK ptr size rights x1 false x3 x4 hc bits' hbits
  obtain ⟨hqH0, hnR⟩ := FrAt.undrop hobj
  have hf1 : 1 ≤ 2 ^ bits'.val := Nat.one_le_two_pow
  have kp : specPtr ptr ∉ utDA p sb.val := fun h => hnR (by
    have := (utD_memA hsb hpfit hsp ptr).1 h
    unfold MeetsR; omega)
  have hfit := hqH0.fits hH
  obtain ⟨b0, k0, hb0, hbk0, hb01, hb02⟩ := hqH0.obj
  have hpg : pageBitsForSize (frameSizeOfA size) = bits'.val ∧ 10 ≤ bits'.val ∧ bits'.val < 64 := by
    cases size <;> simp only [capability.FrameSize.bits] at hbits <;> rw [← okinj hbits] <;>
      exact ⟨by decide, by decide, by decide⟩
  replace hab : absCapA (.Frame ptr size rights false x1 false x3 x4) = y.tcbIpcframe := hab
  simp only [absCapA, absFrameE, Bool.false_eq_true, ↓reduceIte] at hab
  unfold ipcBufOfA at hb
  rw [← hab] at hb
  simp only at hb
  split at hb
  case isFalse => cases hb
  have esb := Option.some.inj hb
  rw [hpg.1] at esb
  have hoff := ut_bufOffsetA y.tcbIpcBuffer (hsal t ht y hk) bits'.val hpg.2.1 hpg.2.2
  generalize hg : y.tcbIpcBuffer &&& mask bits'.val = off at esb hoff
  intro k hk128 j hj8
  have hlt : off.toNat + k * 8 + j < 2 ^ bits'.val := by omega
  have h64 : 2 ^ bits'.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hpg.2.2
  let o : U64 := ⟨BitVec.ofNat 64 (off.toNat + k * 8 + j)⟩
  have ho : o.val = off.toNat + k * 8 + j := by
    show (BitVec.ofNat 64 (off.toNat + k * 8 + j)).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have ea : bufAddr sbf k + BitVec.ofNat 64 j = specPtr (wa ptr o) := by
    rw [specPtr_wa, ← esb]
    unfold bufAddr
    show _ = specPtr ptr + BitVec.ofNat 64 (off.toNat + k * 8 + j)
    rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc,
      BitVec.add_assoc, BitVec.add_assoc]
    rfl
  rw [ea]
  have hw : (wa ptr o).val = ptr.val + o.val := by
    rw [wa_valP]
    exact Nat.mod_eq_of_lt (by omega)
  have hpos : 0 < 2 ^ bits'.val := Nat.two_pow_pos _
  exact ut_jointA J.objAlloc R.src hcx hfi hD (Or.inr (Or.inr (Or.inr ⟨_, hb0, rfl⟩))) (a := ptr) (b := wa ptr o)
    hb01 (by simp only [HKind.bits]; omega) (by omega) (by simp only [HKind.bits]; omega) kp

/-- **A retained thread's spec IPC buffer misses a childless RAM untyped** (module docstring). -/
theorem utSbuf_keptA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {Ud Acd Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize} {x : U64}
    (Dp : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi false) ex)
    (P : SysPlace st H Z.Cs H.frame Rq Nt OS s ex x)
    (hcap : obj.Slot.cap st x s = ok (.Untyped p sb fi false))
    (he : cdt.ensure_no_children st s x = ok (.Ok ()))
    (hsal : ∀ t ∈ Z.T, ∀ y, σ.kheap (specPtr t) = some (.tcb y) → y.tcbIpcBuffer.toNat % 1024 = 0) :
    ∀ t ∈ Z.T, specPtr t ∉ utDA p sb.val → ∀ y b sbf, σ.kheap (specPtr t) = some (.tcb y) →
      ipcBufOfA b y = some sbf → UtBufOffA (utDA p sb.val) sbf := by
  have hcx : capA st s x = .Untyped p sb fi false := okinj ((capA_eq s x).symm.trans hcap)
  have R : UtDecP st H Z.Cs H.frame Rq Nt OS s ex x p sb fi false :=
    UtDecP.of_live Dp J.sys.sysl.sys P hcap J.sys.sysl.ln J.sys.sysl.vr J.sys.sysl.ly
  exact utSbufG_keptA J R hcx (R.ur.rin R.src R.cap) he hsal

end

end

end Fl4ProofsA64.P3
