/-
P1 (aarch64, E0.4): **`vspace.insert_subframes` to the `ArmQIAt` facts** (the n-fold insertion of `Small` frame caps under
the invoked `Large` frame slot, one per destination slot of a held CNode's window).

* **`SubInv`**: the facts kept by one insertion (`SysL ∧ SymL`, `BlkOK`, `VcCap`, `PoolR`, the deletion family's
  `ArmVsZ ∧ FrC` from the invocation start, and `ArmVsK ∧ FrC` from the loop's start) and **`SubSlots`**: every `OS`
  slot keeps its capability, except an empty one that receives a `Small` frame cap.
* **`cdt.insert.subStep`**: one `cdt.insert` of a subframe cap (S1aSubIns's `sysLS`; MdbHiVsArm's `lrF` / `poolR` /
  `armVsZ` / `armVsK`, as the `IrqHandler` insertion's `invoke_irq_control.armS`).
* **`vspace.insert_subframes.subS`**: the loop; each slot of the window is an empty `OS` slot of a held CNode, the
  window's slots are distinct, and the cap written at iteration `i` is a subframe of the source (`hgeo`).

Named premises: none.
-/
import Fl4ProofsA64.P1.S1aSubDest
import Fl4ProofsA64.P1.MdbIrqCQ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}

/-! ## Slot facts -/

variable (st) in
/-- **The slot fact of a subframe insertion**: every `OS` slot keeps its capability, except an empty one that
receives a `Small` frame cap. -/
def SubSlots (OS : Set U64) (s r : S) : Prop :=
  ∀ z ∈ OS, capA st r z = capA st s z ∨
    (capA st s z = .Null ∧ ∃ p r', capA st r z = .Frame p .Small r' false false false 0#u64 0#u64)

theorem SubSlots.refl (s : S) : SubSlots st OS s s := fun _ _ => Or.inl rfl

theorem SubSlots.trans {s q r : S} (h1 : SubSlots st OS s q) (h2 : SubSlots st OS q r) : SubSlots st OS s r :=
  fun z hz => by
    rcases h2 z hz with e | ⟨e0, p, r', e1⟩
    · rw [e]; exact h1 z hz
    · rcases h1 z hz with e' | ⟨e0', -⟩
      · exact Or.inr ⟨e'.symm.trans e0, p, r', e1⟩
      · exact Or.inr ⟨e0', p, r', e1⟩

/-- A slot of a held CNode cap stays a slot of it: its covering cap is not `Null`, so it is kept. -/
theorem SlotCov.keepSub {s r : S} {y : U64} (h : SlotCov st OS s y) (k : SubSlots st OS s r) : SlotCov st OS r y := by
  obtain ⟨z, hz, p, r', g, b, hc, i, hi, e⟩ := h
  refine ⟨z, hz, p, r', g, b, ?_, i, hi, e⟩
  rcases k z hz with e' | ⟨e0, -⟩
  · rw [e']; exact hc
  · rw [e0] at hc; cases hc

theorem FrC.trans' {s1 s2 s3 : S} (h1 : FrC st OS s1 s2) (h2 : FrC st OS s2 s3) : FrC st OS s1 s3 :=
  fun Ub hf => h2 Ub (h1 Ub hf)

theorem FrC.refl' (s : S) : FrC st OS s s := fun _ hf => hf

/-- **Two keeping steps, the first one keeping the frame-cap closure `FrC`** (`ArmVsK.trans` with `FrC` for `OSKeep`). -/
theorem ArmVsK.transF {s1 s2 s3 : S} (h1 : ArmVsK st H OS Vc s1 s2) (F : FrC st OS s1 s2)
    (h2 : ArmVsK st H OS Vc s2 s3) : ArmVsK st H OS Vc s1 s3 := by
  refine ⟨h2.1.trans h1.1, fun Ub Pt hvr hf => ?_⟩
  have hvr2 : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s2) Pt := by rw [h1.1]; exact hvr
  have k2 := h2.2 Ub Pt hvr2 (F Ub hf)
  rw [h1.1] at k2
  exact (h1.2 Ub Pt hvr hf).trans k2

/-- A CNode cap held by an `OS` slot has a radix below 64 (its heap object's size bits are). -/
theorem cnR64 (hH : HeapOK H) {s : S} (B : SysL st H Cs OS ia ie s) {z p r g b : U64} (hz : z ∈ OS)
    (h : capA st s z = .CNode p r g b) : r.val < 64 := by
  have hcn : CnOP H (.CNode p r g b) := by rw [← h]; exact B.cn z hz
  have hp := hcn.1 p r g b rfl
  have hl := hH.lt64 p _ hp
  simp only [HKind.bits] at hl
  omega

/-! ## One insertion -/

variable (st H Cs OS Vc ia ie) in
/-- **The facts kept by the insertions** (module docstring). `s0`: the invocation's start, `sL`: the loop's start. -/
structure SubInv (s0 sL a : S) : Prop where
  sys : SysL st H Cs OS ia ie a
  sym : SymL st H Cs a
  blk : ∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' a
  vc : VcCap st Vc OS a
  pool : PoolR st OS s0 a
  z0 : ArmVsZ st H OS Vc s0 a ∧ FrC st OS s0 a
  kl : ArmVsK st H OS Vc sL a ∧ FrC st OS sL a
  slots : SubSlots st OS sL a

set_option maxHeartbeats 4000000 in
/-- **One `cdt.insert` of a subframe cap under the invoked frame slot keeps `SubInv`** (module docstring). -/
theorem cdt.insert.subStep (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) (hW : WinOK H.tcbs H.omega)
    {Ω' Sg' Scs' Vc' Ub' Pt' : Set U64} {Z' : U64 → Nat} {s0 sL a : S}
    (hvr : VrOK Ω' Sg' Scs' Z' OS Vc' Ub' (L.ksb s0) Pt') (hk0 : L.ksb sL = L.ksb s0)
    (I : SubInv st H Cs OS Vc ia ie s0 sL a) {x y : U64} {nc sc : capability.Cap} (hs : IsSubFr nc sc)
    (hw : CapRt.EncWf nc) (hS : SubA nc sc) (hx : x ∈ OS) (hy : y ∈ OS) (hsc : capA st a x = sc)
    (hy0 : capA st a y = .Null) (hcv : SlotCov st OS a y) :
    cdt.insert st a nc x y ⦃ a' => SubInv st H Cs OS Vc ia ie s0 sL a' ∧ capA st a' x = sc ∧ capA st a' y = nc ∧
      ∀ z ∈ OS, z ≠ y → capA st a' z = capA st a z ⦄ := by
  unfold cdt.insert
  rw [capA_eq, bind_ok, hsc]
  obtain ⟨Ac', hbk⟩ := I.blk
  obtain ⟨z, hz, p0, r0, g0, b0, hcz0, hcv'⟩ := SlotCov.covC hO I.sys.sys.stz.1.1.reg
    (fun z hz p r g b h => cnR64 hH I.sys hz h) hy hcv
  have hcz : CovZ (capA st a z) y := by rw [hcz0]; exact CovZ.cnode hcv'
  have hxy : x ≠ y := fun e => by rw [e, hy0] at hsc; exact hs.sc_ne_null hsc.symm
  have hm : MdbS st OS a := I.sys.sys.stz.1.1.mdbS
  have hk1 : L.ksb a = L.ksb s0 := I.kl.1.1.trans hk0
  have hyc : obj.sext48 y = ok y := OSOK.canon hO hW hy
  obtain ⟨-, hyE, hyB⟩ := SlotCov.offs hH I.sys hcv
  have hsc0 : sc ≠ .Null := hs.sc_ne_null
  have hSA : CapSrc st OS s0 nc := CapSrc.sub hs (by rw [← hsc]; exact (I.pool.1 x hx).2)
  have hnoap : NoAp nc := hs.noAp
  have hnoap' : NoAp sc := by
    obtain ⟨p, p', sz, r, r', m, e, a', v, k, hsc', hnc', hp, hk⟩ := hs
    rw [hsc']
    intro q b h
    cases h
  have hfr : ∀ Ub', FrUbP Ub' sc → FrUbP Ub' nc := fun Ub' h => FrUbP.sub hs h
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and (WP.spec_and (WP.spec_and
    (cdt.insert_with_cap.sysLS hH hO hbk.bxi I.sys I.sym hs hw hS hx hy hyc hsc hy0 hyB hyE ⟨z, hz, hcz⟩)
    (cdt.insert_with_cap.lrF hO (LR.self a) hx hy hxy hyc hsc hsc0 hw (hm.lnk hO hx).2))
    (cdt.insert_with_cap.poolR hO hvr hk1 hm hx hy hxy hyc hsc hsc0 hw hnoap' hnoap hSA hy0 I.pool))
    (cdt.insert_with_cap.armVsZ hO hm hx hy hxy hyc hsc hsc0 hw hfr I.z0))
    (cdt.insert_with_cap.armVsK (H := H) (Vc := Vc) hO hm hx hy hxy hyc hsc hsc0 hw))
    (cdt.insert_with_cap.srcF hO hx hy hxy hsc hw (hm.lnk hO hx).2)) ?_
  rintro a' ⟨⟨⟨⟨⟨hS2, w2, -, ed, -, -, ek, -⟩, q2⟩, z2⟩, K2⟩, full⟩
  have hxk : capA st a' x = sc := by
    rcases full with e | ⟨p, b, i, d, i1, es, -⟩
    · exact e
    · have h := hS.cnu
      rw [es] at h
      simp [isUtA] at h
  have hk : ∀ z ∈ OS, z ≠ y → capA st a' z = capA st a z := fun z hz e => by
    by_cases e' : z = x
    · rw [e', hxk, hsc]
    · exact ek z hz e' e
  have FC : FrC st OS a a' := fun Ub' hf => by
    refine CapInv.ins (P := FrUbP Ub') hf ?_ ed hk
    exact FrUbP.sub hs (by rw [← hsc]; exact hf x hx)
  obtain ⟨p', r', hnc'⟩ : ∃ p' r', nc = .Frame p' .Small r' false false false 0#u64 0#u64 := by
    obtain ⟨p, p', sz, r, r', m, e, a'', v, k, hsc', hnc', hp, hk'⟩ := hs
    exact ⟨p', r', hnc'⟩
  have V' : VcCap st Vc OS a' := fun z hz => by
    by_cases e1 : z = y
    · rw [e1, ed, hnc']; exact fun _ h => by cases h
    · rw [hk z hz e1]; exact I.vc z hz
  have SS : SubSlots st OS a a' := fun z hz => by
    by_cases e1 : z = y
    · rw [e1]; exact Or.inr ⟨hy0, p', r', by rw [ed, hnc']⟩
    · exact Or.inl (hk z hz e1)
  have KL : ArmVsK st H OS Vc sL a' ∧ FrC st OS sL a' :=
    ⟨ArmVsK.transF I.kl.1 I.kl.2 K2, FrC.trans' I.kl.2 FC⟩
  exact ⟨⟨hS2.1, hS2.2, ⟨_, (W7.blk_of_capw hbk w2 fun _ h => h).1⟩, V', q2, z2, KL,
    SubSlots.trans I.slots SS⟩, hxk, ed, hk⟩

/-! ## The loop -/

theorem shl12_val {i : U64} (h : i.val < 2 ^ 52) : (i <<< 12#i32 : Result U64) ⦃ z => z.val = i.val * 4096 ⦄ := by
  rw [CapRt.shl_eq i 12#i32 (by decide) (by decide), WP.spec_ok]
  show (i.bv <<< (12#i32 : I32).toNat).toNat = i.val * 4096
  rw [BitVec.toNat_shiftLeft]
  have e : (12#i32 : I32).toNat = 12 := by decide
  rw [e, Nat.shiftLeft_eq]
  have h2 : i.val * 2 ^ 12 < 2 ^ 64 := by
    have : i.val * 2 ^ 12 < 2 ^ 52 * 2 ^ 12 := Nat.mul_lt_mul_of_pos_right h (by norm_num)
    simpa using this
  have hv : i.bv.toNat = i.val := rfl
  rw [hv, Nat.mod_eq_of_lt h2]
  norm_num

theorem largeBits {bits : U64} (h : capability.FrameSize.bits .Large = ok bits) : bits.val = 21 := by
  have e : capability.FrameSize.bits .Large = ok 21#u64 := rfl
  rw [e] at h
  have h' := okinj h
  rw [← h']
  rfl

/-- **A `Small` frame inside a `Large` frame: a `SubA`** (`p' = p + k·4096`, the `Large` frame `[p, p + 2^21)`). -/
theorem subA_large {p p' r r' a v : U64} {m e : Bool} {k : Nat} (hp' : p'.val = p.val + k * 4096)
    (hk : k * 4096 + 4096 ≤ 2 ^ 21) (hfit : p.val + 2 ^ 21 ≤ 2 ^ 64) :
    SubA (.Frame p' .Small r' false false false 0#u64 0#u64) (.Frame p .Large r false m e a v) := by
  have f1 := frA_size (ptr := p) (rights := r) (x3 := a) (x4 := v) (dv := false) (x1 := m) (x2 := e)
    (size := .Large) (bits := 21#u64) rfl
  have f2 := frA_size (ptr := p') (rights := r') (x3 := 0#u64) (x4 := 0#u64) (dv := false) (x1 := false)
    (x2 := false) (size := .Small) (bits := 12#u64) rfl
  have e12 : (12#u64 : U64).val = 12 := rfl
  have e21 : (21#u64 : U64).val = 21 := rfl
  have b1 : baseA (.Frame p' .Small r' false false false 0#u64 0#u64) = p'.val := by
    unfold baseA; rw [f2.1]
  have b2 : baseA (.Frame p .Large r false m e a v) = p.val := by
    unfold baseA; rw [f1.1]
  have t1 : topA (.Frame p' .Small r' false false false 0#u64 0#u64) = p'.val + 4095 := by
    unfold topA
    rw [f2.1, f2.2.1, wa_val, mskA_val (by rw [e12]; norm_num), e12]
    have h1 : (2 : Nat) ^ 12 - 1 = 4095 := by norm_num
    rw [h1]
    exact Nat.mod_eq_of_lt (by omega)
  have t2 : topA (.Frame p .Large r false m e a v) = p.val + (2 ^ 21 - 1) := by
    unfold topA
    rw [f1.1, f1.2.1, wa_val, mskA_val (by rw [e21]; norm_num), e21]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨f2.2.2.2.2, f1.2.2.2.2, f2.2.2.2.1, f1.2.2.2.1, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [b1, b2]; omega
    · rw [t1, t2]; omega
  · rw [b1, t1]; omega

set_option maxHeartbeats 4000000 in
/-- **`vspace.insert_subframes` keeps `SubInv`** (module docstring). -/
theorem vspace.insert_subframes.subS (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hW : WinOK H.tcbs H.omega) {Ω' Sg' Scs' Vc' Ub' Pt' : Set U64} {Z' : U64 → Nat} {s0 sL : S}
    (hvr : VrOK Ω' Sg' Scs' Z' OS Vc' Ub' (L.ksb s0) Pt') (hk0 : L.ksb sL = L.ksb s0)
    (I : SubInv st H Cs OS Vc ia ie s0 sL sL) {src dest first base count vm p r a v : U64} {m e : Bool}
    (hx : src ∈ OS) (hsc : capA st sL src = .Frame p .Large r false m e a v)
    (hcv : ∀ j : U64, j.val < count.val → slotIdx dest (wa first j) ∈ OS ∧ SlotCov st OS sL (slotIdx dest (wa first j)))
    (hnull : ∀ j : U64, j.val < count.val → capA st sL (slotIdx dest (wa first j)) = .Null)
    (hinj : ∀ j l : U64, j.val < count.val → l.val < count.val →
      slotIdx dest (wa first j) = slotIdx dest (wa first l) → j = l)
    (hcnt : count.val ≤ 512) (hfit : p.val + 2 ^ 21 ≤ 2 ^ 64) (hvm : vm.val < 4)
    (hgeo : ∀ i z : U64, i.val < count.val → z.val = i.val * 4096 →
      ∃ k, (wa base z).val = p.val + k * 4096 ∧ k * 4096 + 4096 ≤ 2 ^ 21)
    (hcan : ∀ i z : U64, i.val < count.val → z.val = i.val * 4096 → CapRt.Canonical (wa base z)) :
    vspace.insert_subframes st sL (src) dest first base count vm ⦃ s' =>
      SubInv st H Cs OS Vc ia ie s0 sL s' ∧ capA st s' src = .Frame p .Large r false m e a v ⦄ := by
  unfold vspace.insert_subframes vspace.insert_subframes_loop
  apply loop.spec_decr_nat (measure := fun y : S × U64 => count.val - y.2.val)
    (inv := fun y => SubInv st H Cs OS Vc ia ie s0 sL y.1 ∧ capA st y.1 src = .Frame p .Large r false m e a v ∧
      y.2.val ≤ count.val ∧ ∀ j : U64, y.2.val ≤ j.val → j.val < count.val →
        capA st y.1 (slotIdx dest (wa first j)) = .Null)
  · rintro ⟨s3, i3⟩ ⟨h3, hx3, hi3, hn3⟩
    simp only at h3 hx3 hi3 hn3
    dsimp only
    unfold vspace.insert_subframes_loop.body
    split
    · rename_i hlt
      have hlt' : i3.val < count.val := by simpa using hlt
      refine WP.spec_bind (shl12_val (by omega)) fun i1 hi1 => ?_
      try simp only [lift, bind_ok]
      have hidx : obj.Slot.index dest (wa first i3) = ok (slotIdx dest (wa first i3)) := by
        unfold obj.Slot.index
        simp only [lift, bind_ok, cte_size]
        rfl
      rw [hidx, bind_ok]
      obtain ⟨hy, hcov⟩ := hcv i3 hlt'
      have hcov3 : SlotCov st OS s3 (slotIdx dest (wa first i3)) := hcov.keepSub h3.slots
      obtain ⟨k, hk1, hk2⟩ := hgeo i3 i1 hlt' hi1
      have hs : IsSubFr (.Frame (wa base i1) .Small vm false false false 0#u64 0#u64)
          (.Frame p .Large r false m e a v) :=
        ⟨p, wa base i1, .Large, r, vm, m, e, a, v, k, rfl, rfl, hk1, fun bits hb => by rw [largeBits hb]; exact hk2⟩
      have hw : CapRt.EncWf (.Frame (wa base i1) .Small vm false false false 0#u64 0#u64) := by
        simp only [CapRt.EncWf]
        exact ⟨hcan i3 i1 hlt' hi1, hvm, by decide, Or.inl fun j hj _ => by simp⟩
      have hSub := subA_large (r' := vm) (r := r) (a := a) (v := v) (m := m) (e := e) hk1 hk2 hfit
      refine WP.spec_bind (cdt.insert.subStep hH hO hW hvr hk0 h3 hs hw hSub hx hy hx3 (hn3 i3 le_rfl hlt')
        hcov3) fun s4 h4 => ?_
      obtain ⟨hI4, hx4, hed, hk4⟩ := h4
      step as ⟨i4, hi4⟩
      refine ⟨hI4, hx4, by omega, ?_, by omega⟩
      intro j hj1 hj2
      have hne : slotIdx dest (wa first j) ≠ slotIdx dest (wa first i3) := fun e' =>
        absurd (hinj j i3 hj2 hlt' e') (fun e'' => by rw [e''] at hj1; omega)
      rw [hk4 _ (hcv j hj2).1 hne]
      exact hn3 j (by omega) hj2
    · rename_i hge
      have hge' : count.val ≤ i3.val := by simpa using hge
      exact (WP.spec_ok _).2 ⟨h3, hx3⟩
  · exact ⟨I, hsc, by simp, fun j _ hj => hnull j hj⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
