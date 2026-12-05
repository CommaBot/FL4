/-
P3 (AArch64, delete hooks E4, G3): **the IPC-buffer slot across the loop's three slot steps**.

The loop record carries A64 P1's `BufHold` (every TCB's IPC-buffer slot holds `Null` or a non-device frame; at loop
entry it is part of P1's `BufInv`). It is kept by each step (**`bufHold_emptyA`**, **`bufHold_swapA`**,
**`bufHold_zombieA`**), a zombie's base is no buffer slot (**`base_not_bufSA`**), and from it each step leaves every
buffer slot's cap unchanged or `Null`, which keeps **`BufNativeA.stepA`** and **`BufCover.stepA`**.

No named premise. New module.
-/
import Fl4ProofsA64.P3.DelStepKeepA
import Fl4ProofsA64.P3.DelJ5StepA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {H : Heap} {OS T : Set U64} {th : TypedHeapA} {s r : S} {σ σ' : State Unit}

/-! ## `BufHold` -/

theorem not_bufCap_zombieA {p zt n : U64} : ¬ BufCap (.Zombie p zt n) := by
  rintro (h | ⟨_, _, _, _, _, _, _, h⟩) <;> cases h

theorem not_bufCap_tcbCnA {c : capability.Cap} (h : IsTcbCnA c) : ¬ BufCap c := by
  rcases h with ⟨t, rfl⟩ | ⟨q, rb, gs, g, rfl⟩ <;> rintro (h | ⟨_, _, _, _, _, _, _, h⟩) <;> cases h

/-- A slot whose cap is no buffer cap is no buffer slot. -/
theorem not_bufS_of_capA {x : U64} (h : BufHold st H OS s) (hx : x ∈ OS) (hc : ¬ BufCap (capA st s x)) :
    x ∉ BufS H.tcbs := fun hb => hc (h x hx hb)

theorem bufHold_emptyA {x : U64} (h : BufHold st H OS s) (h0 : capA st r x = .Null)
    (hcap : ∀ y ∈ OS, y ≠ x → capA st r y = capA st s y) : BufHold st H OS r := fun y hy hb => by
  by_cases e : y = x
  · subst e; exact Or.inl h0
  · rw [hcap y hy e]; exact h y hy hb

theorem bufHold_swapA {x p : U64} (h : BufHold st H OS s) (hx : x ∉ BufS H.tcbs) (hp : p ∉ BufS H.tcbs)
    (hcap : ∀ y ∈ OS, capA st r y = if y = x then capA st s p else if y = p then capA st s x else capA st s y) :
    BufHold st H OS r := fun y hy hb => by
  have a : y ≠ x := fun e => hx (e ▸ hb)
  have b : y ≠ p := fun e => hp (e ▸ hb)
  rw [hcap y hy, if_neg a, if_neg b]
  exact h y hy hb

theorem bufHold_zombieA {x : U64} (h : BufHold st H OS s) (hx : x ∉ BufS H.tcbs)
    (hcap : ∀ y ∈ OS, y ≠ x → capA st r y = capA st s y) : BufHold st H OS r := fun y hy hb => by
  have a : y ≠ x := fun e => hx (e ▸ hb)
  rw [hcap y hy a]
  exact h y hy hb

/-- The base of an object of `th` is no TCB's buffer slot. -/
theorem base_not_bufSA {kb p : U64} {k : ObjKindA} (P : PlaceA th kb) (hT : ∀ t ∈ T, th t = some .tcb)
    (hp : th p = some k) : p ∉ BufS T := by
  rintro ⟨t, ht, e⟩
  have h64 : core.num.U64.wrapping_mul layout.tcb.SLOT_BUFFER layout.cte.SIZE = 64#u64 := by
    first
      | rfl
      | decide
      | (unfold layout.tcb.SLOT_BUFFER layout.cte.SIZE; rfl)
  have ht' := hT t ht
  have hf := P.fit t _ ht'
  have hsz : ObjKindA.tcb.size = 4096 := by first | rfl | decide | simp [ObjKindA.size]
  rw [hsz] at hf
  have hv : (sbWordA t).val = t.val + 64 := by
    unfold sbWordA
    rw [h64]
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have hpv : p.val = t.val + 64 := by rw [← e]; exact hv
  have ne : p ≠ t := fun q => by rw [q] at hpv; omega
  rcases P.apart p t _ _ hp ht' ne with a | a
  · omega
  · rw [hsz] at a; omega

/-! ## The buffer fields -/

/-- `BufNativeA` across a step that leaves each buffer slot's cap or empties it. -/
theorem BufNativeA.stepA (h : BufNativeA T (L.mem s))
    (k : ∀ t ∈ T, capA st r (sbWordA t) = capA st s (sbWordA t) ∨ capA st r (sbWordA t) = .Null) :
    BufNativeA T (L.mem r) := by
  intro t ht
  have hn := h t ht
  rw [bufSlot_eqA, capAtA_eq (st := st)] at hn ⊢
  rcases k t ht with e | e
  · rw [e]; exact hn
  · rw [e]; trivial

/-- `BufCover` across the same, with the TCBs' buffer address words kept. -/
theorem BufCover.stepA {Bf : Set (U64 × Fl4SpecA64.Word)} (h : BufCover st T Bf s σ)
    (R : StateRelA th (L.mem s) σ) (R' : StateRelA th (L.mem r) σ') (hT : ∀ t ∈ T, th t = some .tcb)
    (HS : SpecSlotA σ σ') (ib : ∀ t ∈ T, L.mem r (ibWordA t) = L.mem s (ibWordA t))
    (k : ∀ t ∈ T, capA st r (sbWordA t) = capA st s (sbWordA t) ∨ capA st r (sbWordA t) = .Null) :
    BufCover st T Bf r σ' := by
  intro t ht x' b sb w hx' hb hl
  obtain ⟨x, hx, hs⟩ := R.tcb t (hT t ht)
  obtain ⟨y', hy', hs'⟩ := R'.tcb t (hT t ht)
  rw [hx'] at hy'; cases hy'
  obtain ⟨y, hy, ey⟩ := HS.tcb hx
  rw [hx'] at hy; cases hy
  have hbuf : x'.tcbIpcBuffer = x.tcbIpcBuffer := by
    have h0 := congrArg Fl4SpecA64.Tcb.tcbIpcBuffer ey; exact h0
  have slot : ∀ {m : U64 → U64} {z : Fl4SpecA64.Tcb} {a : U64},
      SlotRelA m a (tcbCnodeMap z (tcbCnodeIndex 2)) → CapEqA (capAtA m a) z.tcbIpcframe := by
    rintro m z a ⟨ac, e, hc⟩
    rw [tcbCnodeMap_twoA] at e
    cases e
    exact hc.2
  have c := slot (hs 2 (by decide))
  have c' := slot (hs' 2 (by decide))
  rw [bufSlot_eqA, capAtA_eq (st := st)] at c c'
  -- the new buffer cap is a frame
  have hfr : ∃ p R vms md, x'.tcbIpcframe = .archObjectCap (.frameCap p R vms false md) := by
    unfold ipcBufOfA at hb
    split at hb
    · next e => exact ⟨_, _, _, _, e⟩
    · cases hb
  obtain ⟨fp, fR, fv, fm, hfr⟩ := hfr
  have abs' : absCapA (capA st r (sbWordA t)) = x'.tcbIpcframe := by
    rcases c'.eq_or_pt with e | ⟨_, _, _, e⟩
    · exact e.symm
    · rw [hfr] at e; cases e
  have same : capA st r (sbWordA t) = capA st s (sbWordA t) := by
    rcases k t ht with e | e
    · exact e
    · rw [e, hfr] at abs'; simp [absCapA] at abs'
  rw [same] at abs' c'
  have hframe : x.tcbIpcframe = x'.tcbIpcframe := by
    rw [hfr] at abs' ⊢
    generalize capA st s (sbWordA t) = cc at abs' c
    cases cc <;> first
      | (simp [absCapA] at abs'; done)
      | (have c0 : absCapA _ = x.tcbIpcframe := c
         exact c0.symm.trans abs')
  have hb0 : ipcBufOfA b x = some sb := by
    rw [← hb]; unfold ipcBufOfA; rw [hframe, hbuf]
  have hlk : msg.lookup_ipc_buffer st r b t = msg.lookup_ipc_buffer st s b t := by
    have hsl : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok (sbWordA t) := by simp [obj.Tcb.slot, lift, sbWordA]
    unfold msg.lookup_ipc_buffer
    rw [ipc_buffer_word, ipc_buffer_word, ib t ht, hsl]
    simp only [bind_ok]
    rw [Fl4ProofsA64.P1.W7.R.ST.capA_eq, Fl4ProofsA64.P1.W7.R.ST.capA_eq, same]
  rw [hlk] at hl
  exact h t ht x b sb w hx hb0 hl

/-! ## The pins of the tracked buffers (record edit #8b-C2, 12′) -/

/-- **A non-zero IPC-buffer lookup reads a non-device frame cap in the buffer slot, and lies in that frame.** -/
theorem lookup_frameA {t w : U64} {rcv : Bool} (hl : msg.lookup_ipc_buffer st s rcv t = ok w) (hw : w ≠ 0#u64) :
    ∃ ptr size rights x1 x2 x3 x4, capA st s (sbWordA t) = .Frame ptr size rights false x1 x2 x3 x4 ∧
      ∀ bits, size.bits = ok bits → ptr.val + 2 ^ bits.val ≤ 2 ^ 64 →
        ptr.val ≤ w.val ∧ w.val < ptr.val + 2 ^ bits.val := by
  have hs : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok (sbWordA t) := by simp [obj.Tcb.slot, lift, sbWordA]
  unfold msg.lookup_ipc_buffer at hl
  rw [ipc_buffer_word, bind_ok, hs, bind_ok, Fl4ProofsA64.P1.W7.R.ST.capA_eq, bind_ok] at hl
  generalize capA st s (sbWordA t) = c at hl ⊢
  cases c with
  | Frame ptr size rights dev x1 x2 x3 x4 =>
    cases dev with
    | true => exact absurd (ok_inj_ff (show (ok 0#u64 : Result U64) = ok w from hl)).symm hw
    | false =>
      refine ⟨ptr, size, rights, x1, x2, x3, x4, rfl, fun bits hbits hfit => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hl
      have h30 : bits.val < 31 := by
        cases size <;> simp only [capability.FrameSize.bits] at hbits <;> rw [← ok_inj_ff hbits] <;> simp
      have addr : ∀ r : Result U64, (do
            let bits ← capability.FrameSize.bits size
            let i ← lift (bits &&& 63#u64)
            let i1 ← 1#u64 <<< i
            let i2 ← lift (core.num.U64.wrapping_sub i1 1#u64)
            let i3 ← lift (L.mem s (ibWordA t) &&& i2)
            ok (core.num.U64.wrapping_add ptr i3)) = r → r = ok w →
              ptr.val ≤ w.val ∧ w.val < ptr.val + 2 ^ bits.val := by
        intro r hr hrw
        rw [hrw] at hr
        have h63 : (bits &&& 63#u64).val = bits.val := by
          rw [UScalar.val_and, show (63#u64 : U64).val = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_eq_of_lt (by omega)
        obtain ⟨i1, e1, h1⟩ : ∃ i1 : U64, (1#u64 <<< (bits &&& 63#u64) : Result U64) = ok i1 ∧
            i1.val = 2 ^ bits.val := by
          have : (1#u64 <<< (bits &&& 63#u64) : Result U64) ⦃ z => z.val = 2 ^ bits.val ⦄ := by
            step as ⟨z, hz1, hz2⟩
            rw [h63] at hz1
            have hlt : 2 ^ bits.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
            simpa [Nat.shiftLeft_eq, U64.size_def, U64.numBits, Nat.mod_eq_of_lt hlt] using hz1
          exact spec_existsA this
        rw [hbits, bind_ok] at hr
        simp only [lift, bind_ok] at hr
        rw [e1, bind_ok] at hr
        have e := congrArg UScalar.val (ok_inj_ff hr)
        have hpos : 1 ≤ 2 ^ bits.val := Nat.one_le_two_pow
        have hm : (core.num.U64.wrapping_sub i1 1#u64).val = 2 ^ bits.val - 1 := by
          have hlt : 2 ^ bits.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
          have h1v : (1#u64 : U64).val = 1 := rfl
          have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
          rw [core.num.U64.wrapping_sub_val_eq, h1, h1v, hsz]
          omega
        have ha : (L.mem s (ibWordA t) &&& core.num.U64.wrapping_sub i1 1#u64).val < 2 ^ bits.val := by
          rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt _ hpos
        rw [wa_valP, Nat.mod_eq_of_lt (by omega)] at e
        omega
      split at hl
      · exact addr _ rfl hl
      · split at hl
        · exact absurd (ok_inj_ff hl).symm hw
        · split at hl
          · exact addr _ rfl hl
          · exact absurd (ok_inj_ff hl).symm hw
  | _ => exact absurd (ok_inj_ff (show (ok 0#u64 : Result U64) = ok w from hl)).symm hw

/-- **The tracked buffers still pinned after a step that keeps or nulls each buffer slot still cover the IPC
buffers**: a surviving thread's buffer is pinned by its own slot, whose frame is the heap object of the old pin. -/
theorem BufCover.pinA {Bf : Set (U64 × Fl4SpecA64.Word)} (hH : HeapOK H) (hF : FrameOK st H OS s)
    (C : BufCover st T Bf r σ') 
    (hO : ∀ t ∈ T, sbWordA t ∈ OS)
    (k : ∀ t ∈ T, capA st r (sbWordA t) = capA st s (sbWordA t) ∨ capA st r (sbWordA t) = .Null)
    (pin : ∀ bp ∈ Bf, BufPinA st T OS s bp.1) :
    BufCover st T {bp | bp ∈ Bf ∧ BufPinA st T OS r bp.1} r σ' := by
  intro t ht x b sb w hx hb hl
  obtain ⟨hm, h0⟩ := C t ht x b sb w hx hb hl
  refine ⟨⟨hm, ?_⟩, h0⟩
  obtain ⟨ptr, size, rights, x1, x2, x3, x4, hc, hin⟩ := lookup_frameA hl h0
  have hcs : capA st s (sbWordA t) = .Frame ptr size rights false x1 x2 x3 x4 := by
    rcases k t ht with e | e
    · exact e.symm.trans hc
    · rw [e] at hc; cases hc
  obtain ⟨bits, hbits⟩ : ∃ bits, size.bits = ok bits := by cases size <;> exact ⟨_, rfl⟩
  have hpF : FrAt H ptr bits := hF _ (hO t ht) ptr size rights x1 x2 x3 x4 hcs bits hbits
  have fit : ptr.val + 2 ^ bits.val ≤ 2 ^ 64 := hpF.fits hH
  obtain ⟨w1, w2⟩ := hin bits hbits fit
  obtain ⟨hw1024, t', -, hO', ptr', size', rights', y1, y2, y3, y4, bits', hc', hbits', hw'⟩ := pin _ hm
  have h10 : 10 ≤ bits.val := by
    cases size <;> simp only [capability.FrameSize.bits] at hbits <;> rw [← ok_inj_ff hbits] <;> simp
  have hpal : ptr.val % 2 ^ bits.val = 0 := hpF.al hH
  have hdvd : 1024 ∣ 2 ^ bits.val := by
    rw [show (1024 : Nat) = 2 ^ 10 by norm_num]
    exact Nat.pow_dvd_pow 2 h10
  have hP : 2 ^ bits.val % 1024 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hpal' : ptr.val % 1024 = 0 := by
    rw [← Nat.mod_mod_of_dvd ptr.val hdvd, hpal]
  have hw1024' : w.val % 1024 = 0 := hw1024
  have w2' : w.val + 1024 ≤ ptr.val + 2 ^ bits.val := by omega
  refine ⟨hw1024', t, ht, hO t ht, ptr, size, rights, x1, x2, x3, x4, bits, hc, hbits, fun j hj => ?_⟩
  obtain ⟨hal_j, -, -⟩ := hw' j hj
  have hv : (bufW w j).val = w.val + 8 * j.val := by
    unfold bufW
    have hj8 : (core.num.U64.wrapping_mul j 8#u64).val = j.val * 8 := by
      simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
    rw [wa_valP, hj8, Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨hal_j, (by show ptr.val ≤ (bufW w j).val; omega), (by show (bufW w j).val < ptr.val + 2 ^ bits.val; omega)⟩

end

end

end Fl4ProofsA64.P3
