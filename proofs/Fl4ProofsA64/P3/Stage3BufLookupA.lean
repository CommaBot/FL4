/-
P3 (aarch64, A64-P3 frth, SetIPCBuffer ≠ 0): **the lookup of a freshly installed IPC buffer** (the labels line's `hlk`).

`lookup_newBufA`: at a state whose slot 2 of the TCB `t` holds a native non-device frame cap `Frame ptr size rights`
(`size.bits = ok bits`), whose IPC-buffer word `[t + 3512]` is `w`, with the spec TCB's `tcbIpcBuffer = w.bv`, and `w`
inside the frame (`ptr ≤ w < ptr + 2^bits`, `ptr` aligned to `2^bits`), FL4's `lookup_ipc_buffer` and the spec's
`ipcBufOfA` agree on the new pair: `w' = w ∧ sb = specPtr w`. The FL4 side is the three frame-size cases of the
masked-offset computation (`ptr + (w & (2^bits - 1)) = w`); the spec side is `StateRelA`'s slot-2 cap and `ipcBufOfA`.

Plain hypotheses only (no named premise). New module.
-/
import Fl4ProofsA64.P3.Stage3CapBufA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" =>
  core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The masked offset of a frame cap**, by size: the value FL4's `lookup_ipc_buffer` returns is
`ptr + (w & (2^bits - 1))`, and its `Nat` value is `(ptr + w mod 2^bits) mod 2^64`. -/
theorem frame_offValA (sz : capability.FrameSize) (p w bits : U64) (hb : sz.bits = ok bits) :
    (do
      let bits ← capability.FrameSize.bits sz
      let i ← lift (bits &&& 63#u64)
      let i1 ← 1#u64 <<< i
      let i2 ← lift (core.num.U64.wrapping_sub i1 1#u64)
      let i3 ← lift (w &&& i2)
      ok (core.num.U64.wrapping_add p i3)) =
    ok (core.num.U64.wrapping_add p ⟨w.bv &&& BitVec.ofNat 64 (2 ^ bits.val - 1)⟩) := by
  cases sz <;> simp only [capability.FrameSize.bits] at hb <;> rw [← okinj hb] <;>
    simp only [capability.FrameSize.bits, lift, bind_ok] <;>
    rw [Fl4ProofsA64.P1.CapRt.shl_u64_eq _ _ (by decide)] <;> simp only [bind_ok] <;> rfl

theorem frame_bitsLtA {sz : capability.FrameSize} {bits : U64} (hb : sz.bits = ok bits) :
    12 ≤ bits.val ∧ bits.val < 64 := by
  cases sz <;> simp only [capability.FrameSize.bits] at hb <;> rw [← okinj hb] <;> simp

/-- The masked offset, as a bit-vector equation: `ptr + (w & (2^k - 1)) = w` for `w` in the aligned frame. -/
theorem mask_addA {ptr w bits : U64} (hk : bits.val < 64)
    (hr : ptr.val ≤ w.val ∧ w.val < ptr.val + 2 ^ bits.val) (hal : ptr.val % 2 ^ bits.val = 0) :
    ptr.bv + (w.bv &&& BitVec.ofNat 64 (2 ^ bits.val - 1)) = w.bv := by
  have hlt : 2 ^ bits.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hk
  have hm : (w.bv &&& BitVec.ofNat 64 (2 ^ bits.val - 1)).toNat = w.val % 2 ^ bits.val := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.and_two_pow_sub_one_eq_mod w.val bits.val
  have hwm : w.val % 2 ^ bits.val = w.val - ptr.val := by
    have h1 : w.val = ptr.val + (w.val - ptr.val) := by omega
    conv_lhs => rw [h1]
    rw [Nat.add_mod, hal, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hb64 : w.val < 2 ^ 64 := w.bv.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hm, hwm]
  have e : ptr.val + (w.val - ptr.val) = w.val := by omega
  have e2 : ptr.bv.toNat = ptr.val := rfl
  rw [e2, e]
  exact Nat.mod_eq_of_lt hb64

theorem wa_maskA {ptr w bits : U64} (hk : bits.val < 64)
    (hr : ptr.val ≤ w.val ∧ w.val < ptr.val + 2 ^ bits.val) (hal : ptr.val % 2 ^ bits.val = 0) :
    wa ptr ⟨w.bv &&& BitVec.ofNat 64 (2 ^ bits.val - 1)⟩ = w := by
  apply UScalar.eq_of_val_eq
  rw [core.num.U64.wrapping_add_val_eq]
  have h := congrArg BitVec.toNat (mask_addA hk hr hal)
  rw [BitVec.toNat_add] at h
  have e : (⟨w.bv &&& BitVec.ofNat 64 (2 ^ bits.val - 1)⟩ : U64).val =
      (w.bv &&& BitVec.ofNat 64 (2 ^ bits.val - 1)).toNat := rfl
  have e2 : ptr.val = ptr.bv.toNat := rfl
  have e3 : w.val = w.bv.toNat := rfl
  rw [e, e2, e3]
  simpa [U64.size_def, U64.numBits] using h

theorem pageBits_frameA {sz : capability.FrameSize} {bits : U64} (hb : sz.bits = ok bits) (w : U64) :
    (w.bv &&& Fl4SpecA64.mask (Fl4SpecA64.pageBitsForSize (frameSizeOfA sz)) : BitVec 64) =
      w.bv &&& BitVec.ofNat 64 (2 ^ bits.val - 1) := by
  cases sz <;> simp only [capability.FrameSize.bits] at hb <;> rw [← okinj hb] <;> rfl

theorem vmCondA (r : U64) (b : Bool)
    (h : Fl4SpecA64.vmReadWrite ⊆ vmRightsOfA r ∨ Fl4SpecA64.vmReadOnly ⊆ vmRightsOfA r ∧ ¬ b = true) :
    r.val = 3 ∨ (r.val = 2 ∧ b = false) := by
  unfold vmRightsOfA at h
  by_cases h3 : r.val = 3
  · exact Or.inl h3
  by_cases h2 : r.val = 2
  · right
    refine ⟨h2, ?_⟩
    rcases h with h | ⟨-, hb⟩
    · simp only [h3, h2, ↓reduceIte, Fl4SpecA64.vmReadWrite, Fl4SpecA64.vmReadOnly, Set.subset_def,
        Set.mem_insert_iff, Set.mem_singleton_iff] at h
      have := h Fl4SpecA64.Rights.allowWrite (Or.inr rfl)
      cases this
    · simpa using hb
  · exfalso
    simp only [h3, h2, ↓reduceIte, Fl4SpecA64.vmKernelOnly] at h
    rcases h with h | ⟨h, -⟩
    · have := h (a := Fl4SpecA64.Rights.allowRead) (by simp [Fl4SpecA64.vmReadWrite])
      exact this
    · have := h (a := Fl4SpecA64.Rights.allowRead) (by simp [Fl4SpecA64.vmReadOnly])
      exact this

/-- **The kernel address of an IPC buffer** in a frame cap `ptr`/`bits` for the user VA `baddr`: FL4's
`lookup_ipc_buffer` (`msg.rs`) and the spec's `lookupIPCBuffer` both return `ptr + (baddr & (2^bits - 1))`. -/
def bufAddrOfA (ptr baddr bits : U64) : U64 := wa ptr ⟨baddr.bv &&& BitVec.ofNat 64 (2 ^ bits.val - 1)⟩

/-- **The kernel address of a 1024-aligned buffer VA lies inside its frame**: for `ptr` aligned to the frame size
(12 ≤ bits < 64) and a 1024-aligned `baddr`, the address is `ptr + baddr mod 2^bits`, 1024-aligned, and the whole 1 KiB
buffer lies in `[ptr, ptr + 2^bits)`. -/
theorem bufAddr_rangeA {ptr baddr bits : U64} (hk : 12 ≤ bits.val ∧ bits.val < 64)
    (hal : ptr.val % 2 ^ bits.val = 0) (hb : baddr.val % 1024 = 0) :
    (bufAddrOfA ptr baddr bits).val = ptr.val + baddr.val % 2 ^ bits.val ∧
    (bufAddrOfA ptr baddr bits).val % 1024 = 0 ∧ ptr.val ≤ (bufAddrOfA ptr baddr bits).val ∧
    (bufAddrOfA ptr baddr bits).val + 1024 ≤ ptr.val + 2 ^ bits.val := by
  have hp : ptr.val < 2 ^ 64 := ptr.bv.isLt
  have hd : 1024 ∣ 2 ^ bits.val := by
    have e : (1024 : Nat) = 2 ^ 10 := by norm_num
    rw [e]; exact Nat.pow_dvd_pow 2 (by omega)
  have hlt : 2 ^ bits.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hk.2
  have hno : ptr.val + 2 ^ bits.val ≤ 2 ^ 64 := by
    have hdiv := Nat.div_add_mod ptr.val (2 ^ bits.val)
    rw [hal] at hdiv
    have h64 : 2 ^ 64 = 2 ^ bits.val * 2 ^ (64 - bits.val) := by
      rw [← pow_add]; congr 1; omega
    have hq : ptr.val / 2 ^ bits.val < 2 ^ (64 - bits.val) := by
      have : 2 ^ bits.val * (ptr.val / 2 ^ bits.val) < 2 ^ bits.val * 2 ^ (64 - bits.val) := by
        rw [← h64]; omega
      exact Nat.lt_of_mul_lt_mul_left this
    have this : 2 ^ bits.val * (ptr.val / 2 ^ bits.val + 1) ≤ 2 ^ 64 := by
      rw [h64]; exact Nat.mul_le_mul_left _ hq
    have h2 : 2 ^ bits.val * (ptr.val / 2 ^ bits.val + 1) = 2 ^ bits.val * (ptr.val / 2 ^ bits.val) + 2 ^ bits.val := by
      rw [Nat.mul_succ]
    omega
  have hm : (baddr.bv &&& BitVec.ofNat 64 (2 ^ bits.val - 1)).toNat = baddr.val % 2 ^ bits.val := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.and_two_pow_sub_one_eq_mod baddr.val bits.val
  have hpos : 0 < 2 ^ bits.val := Nat.two_pow_pos _
  have hoff : baddr.val % 2 ^ bits.val < 2 ^ bits.val := Nat.mod_lt _ hpos
  have hval : (bufAddrOfA ptr baddr bits).val = ptr.val + baddr.val % 2 ^ bits.val := by
    show (wa ptr ⟨baddr.bv &&& BitVec.ofNat 64 (2 ^ bits.val - 1)⟩).bv.toNat = _
    rw [core.num.U64.wrapping_add_bv_eq, BitVec.toNat_add]
    show (ptr.val + (baddr.bv &&& BitVec.ofNat 64 (2 ^ bits.val - 1)).toNat) % 2 ^ 64 = _
    rw [hm]
    exact Nat.mod_eq_of_lt (by omega)
  have hbd : 1024 ∣ baddr.val := Nat.dvd_of_mod_eq_zero hb
  have hpd : 1024 ∣ ptr.val := Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero hal)
  have hod : 1024 ∣ baddr.val % 2 ^ bits.val := (Nat.dvd_mod_iff hd).2 hbd
  obtain ⟨a, ha⟩ := hod
  obtain ⟨c, hc⟩ := hd
  obtain ⟨q, hq⟩ := hpd
  refine ⟨hval, ?_, by omega, ?_⟩
  · rw [hval]; omega
  · rw [hval]; omega

/-- **The lookup of a freshly installed IPC buffer** (module docstring): FL4's `lookup_ipc_buffer` and the spec's
`ipcBufOfA` agree on the kernel address `bufAddrOfA ptr baddr bits` of the user VA `baddr`. -/
theorem lookup_newBufA {th : TypedHeapA} {s : S} {σ : Fl4SpecA64.State Unit}
    (hR : StateRelA th (L.mem s) σ) {t : U64} (ht : th t = some .tcb)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    {ptr rights x3 x4 bits baddr : U64} {x1 : Bool} {size : capability.FrameSize}
    (hcap : capA st s (sbWordA t) = .Frame ptr size rights false x1 false x3 x4)
    (hbits : size.bits = ok bits) (hibw : L.mem s (ibWordA t) = baddr) (hspec : x.tcbIpcBuffer = baddr.bv)
    (b : Bool) {sb : Fl4SpecA64.ObjRef} {w' : U64} (hb : ipcBufOfA b x = some sb)
    (hl : msg.lookup_ipc_buffer st s b t = ok w') : w' = bufAddrOfA ptr baddr bits ∧ sb = specPtr (bufAddrOfA ptr baddr bits) := by
  classical
  have hk64 := (frame_bitsLtA hbits).2
  obtain ⟨x', hk', hs⟩ := hR.tcb t ht
  rw [hk] at hk'; cases hk'
  obtain ⟨ac, hac, hca⟩ := hs 2 (by decide)
  rw [tcbCnodeMap_twoA] at hac
  cases hac
  obtain ⟨-, hab⟩ := hca
  rw [capAtA_eq, bufSlot_eqA, hcap] at hab
  replace hab : absCapA (.Frame ptr size rights false x1 false x3 x4) = x.tcbIpcframe := hab
  simp only [absCapA, absFrameE, Bool.false_eq_true, ↓reduceIte] at hab
  have hsp : ipcBufOfA b x = if Fl4SpecA64.vmReadWrite ⊆ vmRightsOfA rights ∨
      Fl4SpecA64.vmReadOnly ⊆ vmRightsOfA rights ∧ ¬ b = true then some (specPtr ptr + (x.tcbIpcBuffer &&&
        Fl4SpecA64.mask (Fl4SpecA64.pageBitsForSize (frameSizeOfA size)))) else none := by
    unfold ipcBufOfA; rw [← hab]
  have hsl : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok (sbWordA t) := by simp [obj.Tcb.slot, lift, sbWordA]
  unfold msg.lookup_ipc_buffer at hl
  rw [ipc_buffer_word, hsl] at hl
  simp only [bind_ok] at hl
  rw [capA_eq (st := st) s (sbWordA t)] at hl
  simp only [bind_ok, hcap, Bool.false_eq_true, ↓reduceIte] at hl
  rw [hsp] at hb
  have hcond : (Fl4SpecA64.vmReadWrite ⊆ vmRightsOfA rights ∨
      Fl4SpecA64.vmReadOnly ⊆ vmRightsOfA rights ∧ ¬ b = true) := by
    by_contra hn; rw [if_neg hn] at hb; cases hb
  rw [if_pos hcond] at hb
  have hsb : sb = specPtr ptr + (baddr.bv &&& BitVec.ofNat 64 (2 ^ bits.val - 1)) := by
    have := Option.some.inj hb
    rw [← this, hspec, pageBits_frameA hbits baddr]
  refine ⟨?_, ?_⟩
  · rcases vmCondA rights b hcond with h3 | ⟨h2, hbf⟩
    · have h3' : rights = capability.VM_READ_WRITE := by
        unfold capability.VM_READ_WRITE; exact UScalar.eq_of_val_eq (by rw [h3]; rfl)
      rw [if_pos h3', hibw, frame_offValA size ptr baddr bits hbits] at hl
      rw [← okinj hl]; rfl
    · subst hbf
      have h2' : rights = capability.VM_READ_ONLY := by
        unfold capability.VM_READ_ONLY; exact UScalar.eq_of_val_eq (by rw [h2]; rfl)
      have h3' : ¬ rights = capability.VM_READ_WRITE := by
        intro e; rw [e] at h2; unfold capability.VM_READ_WRITE at h2; revert h2; decide
      rw [if_neg h3'] at hl
      simp only [Bool.false_eq_true, ↓reduceIte] at hl
      rw [if_pos h2', hibw, frame_offValA size ptr baddr bits hbits] at hl
      rw [← okinj hl]; rfl
  · rw [hsb, specPtr_def, specPtr_def]
    unfold bufAddrOfA
    rw [core.num.U64.wrapping_add_bv_eq]
    show ptr.bv + pptrShiftA + _ = ptr.bv + (baddr.bv &&& BitVec.ofNat 64 (2 ^ bits.val - 1)) + pptrShiftA
    rw [BitVec.add_assoc, BitVec.add_comm pptrShiftA, ← BitVec.add_assoc]

end

end

end Fl4ProofsA64.P3
