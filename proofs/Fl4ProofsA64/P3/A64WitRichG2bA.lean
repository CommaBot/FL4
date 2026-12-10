/-
P3 (aarch64, A64 P7, line `rich`, E1 part G2b): **`objAlloc`, `devUtOff` and `specFree` of the whole-record witness at `w1r`**
(`RichG2.objAlloc`, `RichG2.devUtOff`, `RichG2.specFree`; `P3/A64WitRichRecA`).

* The untyped caps of `richOS` are `w1`'s RAM untyped (`[UTb, UTb + 2^20)`, non-device) and the new device untyped `devC`
  (`[DVn, DVn + 4096)`); `rich_ut_cap`.
* `rich_jo_off`: every joint object (the ghost sets, the typed heap, the P1 heap) lies off both regions: the new objects
  are above `S2n`, the `w1` objects are `w1H_offUT` / above `DVn` by the layout hypotheses.
* `rich_objAlloc`, `rich_devUtOff`: the case split on the untyped cap against `rich_jo_off` (`devUtOff.ks` from the state
  block and the nodes lying above `kb`).
* `rich_specFree`: the free addresses lie in one of the two regions, where the spec heap, the CDT and the original caps
  of `w1r` hold nothing (`w1_stage3`'s argument over `richKA`).
Hypotheses: `BootLay1`, `BootLayA`, `BootKsA`, `DVn + 4096 ≤ kb`, `DVn + 4096 ≤ ib`. Named premises: none. New module
(imports `A64WitRichG2A` only).
-/
import Fl4ProofsA64.P3.A64WitRichG2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section g2b
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw

/-! ## The untyped caps -/

/-- The untyped caps of `richOS`: `w1`'s RAM untyped, or the device untyped. -/
theorem rich_ut_cap (P : BootLay1 kb ib nc) {u : U64} (hu : u ∈ richOS kb ib nc) {q b fi : U64} {d : Bool}
    (hc : capA bst SR u = .Untyped q b fi d) :
    (q = bwv UTb ∧ b = 20#u64 ∧ fi = 0#u64 ∧ d = false) ∨ (q = bwv DVn ∧ b = 12#u64 ∧ fi = 0#u64 ∧ d = true) := by
  rcases rcap_cases P hu with ⟨hw, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e
  · rw [e] at hc
    obtain ⟨-, h1, h2, h3, h4⟩ := w1_ut P hw hc
    exact Or.inl ⟨h1, h2, h3, h4⟩
  · rw [e] at hc; interval_cases k <;> simp [newC] at hc
  · rw [e] at hc; interval_cases k <;> simp [vcC] at hc
  · rw [e] at hc
    simp only [devC, capability.Cap.Untyped.injEq] at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    exact Or.inr ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
  · rw [e] at hc; cases hc
  · rw [e] at hc; simp [tvC] at hc

/-- A free address (of any untyped of `richOS`) lies in the RAM untyped or the device untyped. -/
theorem rich_free (P : BootLay1 kb ib nc) {a : Nat}
    (h : UtFreeA bst (richOS kb ib nc) SR (fun _ => True) a) :
    (UTb ≤ a ∧ a < UTb + 1048576) ∨ (DVn ≤ a ∧ a < DVn + 4096) := by
  obtain ⟨u, hu, q, b, fi, d, hc, -, h1, h2⟩ := h
  have e0 : (0#u64 : U64).val = 0 := rfl
  have e20 : (20#u64 : U64).val = 20 := rfl
  have e12 : (12#u64 : U64).val = 12 := rfl
  rcases rich_ut_cap P hu hc with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩
  · rw [vUT, e0] at h1
    rw [vUT, e20] at h2
    exact Or.inl ⟨by omega, by omega⟩
  · rw [vDV, e0] at h1
    rw [vDV, e12] at h2
    exact Or.inr ⟨by omega, by omega⟩

/-! ## Every object is off both regions -/

theorem rich_th_off (hdk : DVn + 4096 ≤ kb.val) (hdi : DVn + 4096 ≤ ib.val) (hL : BootLayA ib nc)
    (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) {p : U64} {kind : ObjKindA}
    (h : richThA kb ib nc p = some kind) :
    (p.val + kind.size ≤ UTb ∨ UTb + 1048576 ≤ p.val) ∧ (p.val + kind.size ≤ DVn ∨ DVn + 4096 ≤ p.val) := by
  have hkb := P.kbR
  have hib := P.ibR
  unfold richThA at h
  by_cases h1 : p = bwv TVn
  · rw [if_pos h1] at h
    cases h
    have hv : p.val = TVn := by rw [h1, vTV]
    simp only [ObjKindA.size]; omega
  rw [if_neg h1] at h
  by_cases h2 : p = bwv VRn ∨ p = bwv VBn
  · rw [if_pos h2] at h
    cases h
    have hv : p.val = VRn ∨ p.val = VBn := by
      rcases h2 with h2 | h2
      · exact Or.inl (by rw [h2, vVR])
      · exact Or.inr (by rw [h2, vVB])
    simp only [ObjKindA.size]; omega
  rw [if_neg h2] at h
  unfold w1vThA at h
  by_cases h3 : p = bwv FRn
  · rw [if_pos h3] at h
    cases h
    have hv : p.val = FRn := by rw [h3, vFR]
    simp only [ObjKindA.size]; omega
  rw [if_neg h3] at h
  rcases w1ThA_cases h with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨hF, rfl⟩ | hb
  · have hv : p.val = RRb := by rw [e, vRR]
    have hs : (ObjKindA.cnode 13).size = 262144 := by norm_num [ObjKindA.size]
    rw [hs]; omega
  · have hv : p.val = RTb := by rw [e, vRT]
    simp only [ObjKindA.size]; omega
  · unfold FrPg at hF
    simp only [ObjKindA.size]; omega
  · rcases bootTh_loc hL hK hb with ⟨c, hc, _, hv, _, hn⟩ | ⟨_, i, hi, hv, _, hn⟩
    · have : (c + 1) * 8192 ≤ nc * 8192 := Nat.mul_le_mul_right _ hc
      rw [hn]; omega
    · rw [hn]; omega

theorem rich_h_off (hdk : DVn + 4096 ≤ kb.val) (hdi : DVn + 4096 ≤ ib.val) (P : BootLay1 kb ib nc) {p : U64}
    {k : HKind} (h : richH kb ib nc p = some k) :
    (p.val + 2 ^ k.bits ≤ UTb ∨ UTb + 1048576 ≤ p.val) ∧ (p.val + 2 ^ k.bits ≤ DVn ∨ DVn + 4096 ≤ p.val) := by
  rcases richH_cases h with g | ⟨-, g⟩
  · obtain ⟨a, -⟩ := newH_ge g
    omega
  · refine ⟨w1H_offUT P g, Or.inr ?_⟩
    rcases w1H_pos P g with ⟨hb, -⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨j, j1, j2, j3, e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
    · rcases bootH_pos P.w0 hb with ⟨-, -, -, hq, -⟩ | ⟨c, hc, ⟨hq, -⟩ | ⟨hq, -⟩⟩ <;> omega
    all_goals omega

theorem rich_jo_off (hdk : DVn + 4096 ≤ kb.val) (hdi : DVn + 4096 ≤ ib.val) (hL : BootLayA ib nc)
    (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) {p : U64} {bytes : Nat}
    (h : JointObjectA (richZA kb ib nc) (richH kb ib nc) p bytes) :
    (p.val + bytes ≤ UTb ∨ UTb + 1048576 ≤ p.val) ∧ (p.val + bytes ≤ DVn ∨ DVn + 4096 ≤ p.val) := by
  rcases h with ⟨rfl, hp | hp | hp | hp | rfl⟩ | ⟨rfl, hp | hp⟩ | ⟨kind, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · have hv : p.val = PLb := hp
    omega
  · rcases w1Tb_val (show p ∈ w1Tb from hp) with h | h | h | h <;> omega
  · have hp' : p = bwv T2n := hp
    have hv : p.val = T2n := by rw [hp', vT2]
    omega
  · have hp' : p = bwv VBn ∨ p = bwv VRn := hp
    have hv : p.val = VBn ∨ p.val = VRn := by
      rcases hp' with h | h
      · exact Or.inl (by rw [h, vVB])
      · exact Or.inr (by rw [h, vVR])
    omega
  · rw [fl4Ptr_idleSc]; omega
  · have hp' : p = bwv S2n := hp
    have hv : p.val = S2n := by rw [hp', vS2]
    omega
  · have hp' : p = bwv HWn := hp
    have hv : p.val = HWn := by rw [hp', vHW]
    omega
  · exact rich_th_off hdk hdi hL hK P hk
  · exact rich_h_off hdk hdi P hk

/-! ## The three fields -/

theorem rich_objAlloc (hdk : DVn + 4096 ≤ kb.val) (hdi : DVn + 4096 ≤ ib.val) (hL : BootLayA ib nc)
    (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) :
    ObjAllocA (st := bst) (richZA kb ib nc) (richH kb ib nc) (richOS kb ib nc) SR := by
  intro p bytes hp u hu q b fi d hc
  have hj := rich_jo_off hdk hdi hL hK P hp
  have e0 : (0#u64 : U64).val = 0 := rfl
  have e20 : (20#u64 : U64).val = 20 := rfl
  have e12 : (12#u64 : U64).val = 12 := rfl
  rcases rich_ut_cap P hu hc with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩
  · rw [vUT, e20]; omega
  · rw [vDV, e12]; omega

theorem rich_devUtOff (hdk : DVn + 4096 ≤ kb.val) (hdi : DVn + 4096 ≤ ib.val) (hL : BootLayA ib nc)
    (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) :
    DevUtOffA bst (richZA kb ib nc) (richH kb ib nc) (richOS kb ib nc) ib.val (ib.val + nc * 8192) SR := by
  have e12 : (12#u64 : U64).val = 12 := rfl
  have e20 : (20#u64 : U64).val = 20 := rfl
  have dv : ∀ u ∈ richOS kb ib nc, ∀ q b fi, capA bst SR u = .Untyped q b fi true →
      q = bwv DVn ∧ b = 12#u64 := by
    intro u hu q b fi hc
    rcases rich_ut_cap P hu hc with ⟨-, -, -, h⟩ | ⟨h1, h2, -, -⟩
    · cases h
    · exact ⟨h1, h2⟩
  refine ⟨fun u hu q b fi hc p bytes hp => ?_, fun u hu q b fi hc => ?_, fun u hu q b fi hc => ?_,
    fun u hu q b fi hc v hv q' b' fi' hc' => ?_⟩
  · obtain ⟨rfl, rfl⟩ := dv u hu q b fi hc
    have hj := rich_jo_off hdk hdi hL hK P hp
    rw [vDV, e12]; omega
  · obtain ⟨rfl, rfl⟩ := dv u hu q b fi hc
    rw [vDV, e12]
    refine ⟨fun c hc' => ?_, ?_⟩
    · have hc'' : c.val < nc := hc'
      show kb.val + 223488 + c.val * 4288 + 4288 ≤ DVn ∨ DVn + 2 ^ 12 ≤ kb.val + 223488 + c.val * 4288
      right; omega
    · show kb.val + 788736 ≤ DVn ∨ DVn + 2 ^ 12 ≤ kb.val
      right; omega
  · obtain ⟨rfl, rfl⟩ := dv u hu q b fi hc
    rw [vDV, e12]
    right; omega
  · obtain ⟨rfl, rfl⟩ := dv u hu q b fi hc
    rcases rich_ut_cap P hv hc' with ⟨rfl, rfl, -, -⟩ | ⟨-, -, -, h⟩
    · rw [vDV, e12, vUT, e20]; right; omega
    · cases h

theorem rich_specFree (hdk : DVn + 4096 ≤ kb.val) (hdi : DVn + 4096 ≤ ib.val) (hL : BootLayA ib nc)
    (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) :
    SpecFreeA bst (richOS kb ib nc) SR (richSUA kb ib nc now mt sl uw) := by
  have ibR := P.ibR
  have kbR := P.kbR
  have C := w1SA_cs (now := now) (mt := mt) (sl := sl) hL hK P
  refine ⟨fun p h => ?_, fun x y h p hp => ?_, fun x h p hp => ?_⟩
  · have hw := rich_free P h
    have hS2 : p.val < S2n := by omega
    have hPL : p.val ≠ PLn := by omega
    change richKA kb ib nc now mt sl (specPtr p) = none
    unfold richKA
    rw [if_neg (fun e => by have := congrArg UScalar.val (specPtr_inj e); rw [vTV] at this; omega),
      if_neg (fun e => by have := congrArg UScalar.val (specPtr_inj e); rw [vVR] at this; omega),
      if_neg (fun e => by have := congrArg UScalar.val (specPtr_inj e); rw [vVB] at this; omega),
      if_neg (fun e => by have := congrArg UScalar.val (specPtr_inj e); rw [vRT] at this; omega),
      if_neg (fun e => by have := congrArg UScalar.val (specPtr_inj e); rw [vRR] at this; omega),
      if_neg (fun e => by have := congrArg UScalar.val (specPtr_inj e); rw [vFR] at this; omega),
      w1vK_old (hL := hL) (hK := hK) (P := P) (q := p) (h := hS2) (hp := hPL)]
    unfold w1KA
    rw [fl4Ptr_specPtr, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by rintro (h | h | h | h) <;> omega), if_neg (by unfold FrPg; omega)]
    unfold bootKA
    rw [if_neg (fun h => by rw [specPtr_eq_idleSc] at h; omega), if_neg, if_neg, if_neg]
    · rintro ⟨q, ⟨j, hj, rfl⟩, h⟩
      have := congrArg UScalar.val (specPtr_inj h)
      rw [irqSlotA_val hK.fit hj] at this; omega
    · rintro ⟨c, -, hc, h⟩
      have := congrArg UScalar.val (specPtr_inj h)
      rw [idleSA_val hL hc] at this; omega
    · rintro ⟨c, hc, h⟩
      have := congrArg UScalar.val (specPtr_inj h)
      rw [idleTA_val' hL hc] at this; omega
  · have hw := rich_free P hp
    have := C.cdt x
    change (w1SA kb ib nc now mt sl).cdt x = _ at h
    rw [this] at h
    have nrr : specPtr (bwv RRb) ≠ specPtr p := fun heq => by
      have := congrArg UScalar.val (specPtr_inj heq); rw [vRR] at this; omega
    have nrt : specPtr (bwv RTb) ≠ specPtr p := fun heq => by
      have := congrArg UScalar.val (specPtr_inj heq); rw [vRT] at this; omega
    unfold w1CdtA at h
    by_cases h0 : x = w1RtSlotA 0
    · rw [if_pos h0] at h; obtain rfl := Option.some.inj h
      exact ⟨by rw [h0]; exact nrt, nrr⟩
    · by_cases h1' : x = w1RtSlotA 1
      · rw [if_neg h0, if_pos h1'] at h; obtain rfl := Option.some.inj h
        exact ⟨by rw [h1']; exact nrt, nrr⟩
      · by_cases h2 : x = w1RtSlotA 2
        · rw [if_neg h0, if_neg h1', if_pos h2] at h; obtain rfl := Option.some.inj h
          exact ⟨by rw [h2]; exact nrt, nrr⟩
        · rw [if_neg h0, if_neg h1', if_neg h2] at h; cases h
  · have hw := rich_free P hp
    change richOrigA nc x = true at h
    unfold richOrigA at h
    split_ifs at h with hx
    rw [hx.1]
    intro heq
    have := congrArg UScalar.val (specPtr_inj heq)
    rw [vRR] at this; omega

end g2b

end

end Fl4ProofsA64.P3.Wit
