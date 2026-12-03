/-
P3 (aarch64, A64-P3 Untyped W5): **a Retype's new VCPUs have no thread and no run caller**.

* `ut_createVcpuObjA`: `create_object` of a VCPU on a zeroed page writes only in the page and leaves the `TCB` and
  `RUN_CALLER` words zero.
* **`utRetype_vcpuWordsA`**: after a non-reset RAM Retype of VCPUs from `CrtP`, those two words of every new VCPU are
  zero (`utRetype_frameA`'s creation loop with the words carried).

Named premises: [P] `hP`, the platform's VCPU registers (`ut_freshVcpuA`), at every arch state. New theorems only.
-/
import Fl4ProofsA64.P3.UtRtFrameA
import Fl4ProofsA64.P3.UtRetVcpuA
import Fl4ProofsA64.P3.UtVcpuA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- The platform's VCPU registers, as `ut_freshVcpuA` asks them. -/
def UtVcpuPlatA (ar : machine.Arch A) (a : A) : Prop :=
  ar.vcpu_midr a = ok ⟨fl4A64Platform.vcpuMidr⟩ ∧ ar.vcpu_vgic_vtr a = ok ⟨fl4A64Platform.vgicVtr⟩ ∧
    ∃ g : U64, ar.vcpu_gic_version a = ok g ∧ decide (g = 3#u64) = config_ARM_GIC_V3

theorem ut_createVcpuObjA (s : S) (a : A) (nt base us : U64) (dev : Bool) (hn : nt.val = 12)
    (hal : base.val % 4096 = 0) (hf : base.val + 4096 ≤ 2 ^ 64)
    (hz : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s (wa base o) = 0#u64) (hP : UtVcpuPlatA ar a) :
    objects.create_object st ar s a nt base us dev ⦃ r => r.1 = .Vcpu base ∧ r.2.2 = a ∧
      WritesIn st s r.2.1 (W7.R.ST.InWin base 4096) ∧ L.mem r.2.1 (wa base 0#u64) = 0#u64 ∧
      L.mem r.2.1 (wa base 24#u64) = 0#u64 ⦄ := by
  have e : nt = 12#u64 := UScalar.eq_of_val_eq (by rw [hn]; rfl)
  subst e
  have hal8 : Aligned base := by show _ % 8 = 0; omega
  unfold objects.create_object objects.create_arch_object
  simp only [fl4_abi.consts.object.Tcb, fl4_abi.consts.object.Endpoint, fl4_abi.consts.object.Notification,
    fl4_abi.consts.object.CapTable, fl4_abi.consts.object.Untyped, fl4_abi.consts.object.SchedContext,
    fl4_abi.consts.object.Reply, fl4_abi.consts.object.ArmPageTable, fl4_abi.consts.object.ArmVSpace,
    fl4_abi.consts.object.ArmVcpu, show ¬ (12#u64 : U64) = 1#u64 by decide, show ¬ (12#u64 : U64) = 2#u64 by decide,
    show ¬ (12#u64 : U64) = 3#u64 by decide, show ¬ (12#u64 : U64) = 4#u64 by decide,
    show ¬ (12#u64 : U64) = 0#u64 by decide, show ¬ (12#u64 : U64) = 5#u64 by decide,
    show ¬ (12#u64 : U64) = 6#u64 by decide, show ¬ (12#u64 : U64) = 11#u64 by decide,
    show ¬ (12#u64 : U64) = 8#u64 by decide, ↓reduceIte]
  refine WP.spec_bind (ut_freshVcpuA ar s a base hal8 hf hz hP) fun s' h => ?_
  obtain ⟨w, hh, -⟩ := h
  have wp : WritesIn st s s' (W7.R.ST.InWin base 4096) := by
    refine ⟨w.1, w.2.1, fun b hb hnb => w.2.2 b hb (fun h => ?_)⟩
    obtain ⟨o, o1, -, eb⟩ := h
    have ev : b.val = base.val + o.val := by
      rw [eb, wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    refine hnb ?_
    unfold W7.R.ST.InWin
    omega
  refine (WP.spec_ok _).2 ⟨rfl, rfl, wp, ?_, ?_⟩
  · exact hh 0 (Or.inl rfl)
  · exact hh 24 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

/-- The two words are zero in every window. -/
def UtVcpuZW (st : machine.Store S) [L : LawfulStore st] (aligned z : U64) (len : Nat) (s : S) : Prop :=
  ∀ l, l < len → ∀ K : U64, K = 0#u64 ∨ K = 24#u64 → L.mem s (wa (bjA aligned z l) K) = 0#u64

set_option maxHeartbeats 4000000 in
/-- **A new VCPU's thread and run-caller words are zero** (module docstring). -/
theorem utRetype_vcpuWordsA (hA : P0.ArchTotal ar) {H1 : Heap} {Cs Sg OS1 : Set U64} {s1 : S}
    {slot p sb fi1 : U64} {aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 false aligned nt us dest off win) {G : List (List U64)}
    {par : U64 → Option U64} (hT : TreeA st OS1 G par s1) (hn1 : nt.val = 12) (hal4 : aligned.val % 4096 = 0)
    (hP : ∀ a : A, UtVcpuPlatA ar a) (a1 : A) :
    untyped.retype st ar s1 a1 slot false aligned nt us dest off win false ⦃ r =>
      UtVcpuZW st aligned (zA nt.val us) win.val r.2.1 ⦄ := by
  obtain ⟨-, hal, hfi, hA0, hAw, hinj, hcan, -⟩ := C.ar
  obtain ⟨hSA, -, hK1⟩ := C.stz
  obtain ⟨-, -, hV1, hUZ1, -⟩ := hSA
  have hnA := nodeAt_aligned C.n0 (by rw [debug_val]; omega) (by rw [debug_val])
  have hnF := KsOffA.node hK1 C.core0 C.n0 (by rw [debug_val]; omega)
  have hM := hT.lk
  obtain ⟨-, -, hpf⟩ := ut_rangeA (capA_ut_b C.cap) (by
    have := hT.ut.reg slot C.src (by rw [C.cap]; exact physA_ut _ _ _ _); rwa [C.cap] at this)
  have hs0 : capA st s1 slot ≠ .Null := by rw [C.cap]; exact fun h => by cases h
  have hsn : ∀ j, j < win.val → slot ≠ djA dest off j := fun j hj e => hs0 (by rw [e]; exact C.dn j hj)
  have hz12 : (zA nt.val us).val = 12 := by
    rw [zA_valA nt us C.hn C.hus, hn1]
    rfl
  have hX : 2 ^ (zA nt.val us).val = 4096 := by rw [hz12]; norm_num
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := by omega
  have hwf : ∀ j, j < win.val → CapRt.EncWf (newCapA nt.val (bjA aligned (zA nt.val us) j) us false) := fun j hj =>
    newCapA_encWf _ _ _ _ (hcan j hj) C.hus
  have hdn1 : ∀ s', RtSrc st s1 slot p sb false aligned.val (aligned.val + win.val * 2 ^ (zA nt.val us).val) s' →
      ∀ j, j < win.val → capA st s' (djA dest off j) = .Null := fun s' h1 j hj => by
    obtain ⟨-, -, -, hc1, -, -⟩ := h1.facts C.os C.src
    rw [hc1 _ (C.dO j hj) (fun e => hsn j hj e.symm)]; exact C.dn j hj
  have hbj : ∀ l, l < win.val → (bjA aligned (zA nt.val us) l).val = aligned.val + l * 4096 ∧
      aligned.val + l * 4096 + 4096 ≤ p.val + 2 ^ sb.val ∧ p.val + fi1.val ≤ aligned.val + l * 4096 := by
    intro l hl
    have h1 : (l + 1) * 4096 ≤ win.val * 4096 := Nat.mul_le_mul_right _ hl
    have hAw' := hAw
    rw [hX] at hAw'
    have hfit' := hfit
    rw [hX] at hfit'
    have := bjA_val (base := aligned) (z := zA nt.val us) (j := l) (by rw [hX]; omega)
    rw [hX] at this
    exact ⟨this, by omega, by omega⟩
  have hw2 : ∀ l, l < win.val → ∀ K : U64, K = 0#u64 ∨ K = 24#u64 →
      (wa (bjA aligned (zA nt.val us) l) K).val = aligned.val + l * 4096 + K.val ∧ K.val < 4096 ∧ K.val % 8 = 0 := by
    intro l hl K hK
    have k : K.val < 4096 ∧ K.val % 8 = 0 := by rcases hK with rfl | rfl <;> simp
    have := (hbj l hl).2.1
    have e : (wa (bjA aligned (zA nt.val us) l) K).val = (bjA aligned (zA nt.val us) l).val + K.val := by
      rw [wa_valP]
      refine Nat.mod_eq_of_lt ?_
      have := hbj l hl
      have := hfit
      have h1 : (l + 1) * 4096 ≤ win.val * 4096 := Nat.mul_le_mul_right _ hl
      rw [hX] at this
      omega
    exact ⟨by rw [e, (hbj l hl).1], k⟩
  -- a write of `OS` slot words keeps the carried words
  have inOS : ∀ (l : Nat), l < win.val → ∀ K : U64, K = 0#u64 ∨ K = 24#u64 →
      Aligned (wa (bjA aligned (zA nt.val us) l) K) ∧ ¬ InOS OS1 (wa (bjA aligned (zA nt.val us) l) K) := by
    intro l hl K hK
    obtain ⟨e, k1, k2⟩ := hw2 l hl K hK
    have al4 : aligned.val % 8 = 0 := by omega
    refine ⟨by show _ % 8 = 0; rw [e]; omega, fun ⟨y, hy, g1, g2⟩ => ?_⟩
    have := (hbj l hl).2.1
    have := (hbj l hl).2.2
    have nw : ¬ W7.CapW H1.tcbs H1.omega Sg (wa (bjA aligned (zA nt.val us) l) K) :=
      in_free_not_capw C.heap hV1 C.src C.cap (by rw [e]; omega) (by rw [e]; omega)
    have al0 := C.os.al0 hy
    unfold Aligned at al0
    obtain ⟨d, hd⟩ : ∃ d : U64, d.val = (wa (bjA aligned (zA nt.val us) l) K).val - y.val :=
      ⟨⟨BitVec.ofNat 64 ((wa (bjA aligned (zA nt.val us) l) K).val - y.val)⟩, by
        show (BitVec.ofNat 64 _).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)⟩
    have d8 : d.val % 8 = 0 := by
      rw [e] at g1 hd
      omega
    have ey : wa y d = wa (bjA aligned (zA nt.val us) l) K := by
      apply UScalar.eq_of_val_eq
      rw [wa_valP, hd]
      rw [Nat.mod_eq_of_lt (by have := (wa (bjA aligned (zA nt.val us) l) K).hBounds; simp at this; omega)]
      omega
    exact nw (ey ▸ C.os.cw hy (k := d) (by rw [hd]; omega) d8)
  let V : S → Prop := fun s' => UtVcpuZW st aligned (zA nt.val us) win.val s'
  have keepOS : ∀ s s' : S, WritesIn st s s' (InOS OS1) → V s → V s' := by
    intro s s' w h l hl K hK
    obtain ⟨a1, a2⟩ := inOS l hl K hK
    rw [w.mem_eq a1 a2]; exact h l hl K hK
  refine WP.spec_mono (untyped.retype.genJK ar a1 C.cap nt us dest off win aligned false C.hn C.hz hfit
    (J := fun s' s'' i => UtLoopA st OS1 G par s' slot (djA dest off)
        (fun j => newCapA nt.val (bjA aligned (zA nt.val us) j) us false) s'' i ∧
      ZTc st H1 s1 aligned (zA nt.val us) win.val s'' i ∧ V s'')
    (K := fun s' s'' i => UtLoopA st OS1 G par s' slot (djA dest off)
        (fun j => newCapA nt.val (bjA aligned (zA nt.val us) j) us false) s'' i ∧
      ZTc st H1 s1 aligned (zA nt.val us) win.val s'' (i + 1) ∧ V s'')
    (fun _ _ s' a' j hj h => ?_) (fun s' h1 s'' i hi h => ?_) (fun s' h1 => ?_)) ?_
  · obtain ⟨hL, hZ, hVs⟩ := h
    have P1s := create_object.hCOZ (ar := ar) hA C.heap C.os hV1 C.src C.cap nt us win aligned false C.hn
      (fun h => by cases h) hal hA0 hAw hpf hnA C.nc (hnF slot C.src p sb fi1 C.cap) s' a' j hj hZ
    obtain ⟨-, hzero, -⟩ := id hZ
    have hb := hbj j hj
    have al : (bjA aligned (zA nt.val us) j).val % 4096 = 0 := by rw [hb.1]; omega
    have hf : (bjA aligned (zA nt.val us) j).val + 4096 ≤ 2 ^ 64 := by
      have h1 : (j + 1) * 4096 ≤ win.val * 4096 := Nat.mul_le_mul_right _ hj
      have := hfit
      rw [hX] at this
      rw [hb.1]; omega
    have pz : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa (bjA aligned (zA nt.val us) j) o) = 0#u64 := by
      intro o o1 o8
      have e : (wa (bjA aligned (zA nt.val us) j) o).val = aligned.val + j * 4096 + o.val := by
        rw [wa_valP, hb.1]
        refine Nat.mod_eq_of_lt ?_
        rw [hb.1] at hf
        omega
      have h1 : (j + 1) * 4096 ≤ win.val * 4096 := Nat.mul_le_mul_right _ hj
      generalize wa (bjA aligned (zA nt.val us) j) o = w at e ⊢
      have al : Aligned w := by show _ % 8 = 0; omega
      generalize 2 ^ (zA nt.val us).val = X at hzero hX
      subst hX
      have g := ut_inWinA aligned.val j win.val o.val hj o1
      rw [← e] at g
      exact hzero w al g.1 g.2
    have M := ut_createVcpuObjA (st := st) (ar := ar) s' a' nt (bjA aligned (zA nt.val us) j) us false hn1 al hf pz
      (hP a')
    refine WP.spec_mono (spec_andA P1s M) ?_
    rintro r ⟨⟨hc, hk', hZ'⟩, -, -, hw, w0, w24⟩
    refine ⟨hc, hL.keep C.os (fun l hl => C.dO l (by omega)) hk', hZ', fun l hl K hK => ?_⟩
    by_cases e : l = j
    · subst e
      rcases hK with rfl | rfl
      · exact w0
      · exact w24
    · obtain ⟨ew, k1, -⟩ := hw2 l hl K hK
      rw [hw.mem_eq (inOS l hl K hK).1 ?_]
      · exact hVs l hl K hK
      unfold W7.R.ST.InWin
      rw [ew, hb.1]
      rcases Nat.lt_or_ge l j with g | g
      · have : (l + 1) * 4096 ≤ j * 4096 := Nat.mul_le_mul_right _ g
        omega
      · have : (j + 1) * 4096 ≤ l * 4096 := Nat.mul_le_mul_right _ (by omega)
        omega
  · -- one insert
    have hnx : NxA st s'' slot ≠ 0#u64 → NxA st s'' slot ∈ OS1 := (MdbLk.nxG C.os h.1.1 h.1.2.2.1).2
    refine WP.spec_mono (WP.spec_and
      (UtLoopA.step C.os hi h.1 C.dO (hdn1 s' h1) C.dc hinj hsn hwf (fun j _ => newCapA_ne _ _ _ _))
      (WP.spec_and
        (cdt.insert_new_cap.zqW (Zq := fun s j => ZTc st H1 s1 aligned (zA nt.val us) win.val s j) C.os
          (fun _ _ _ h w => ZTc.capw C.heap C.os hV1 C.src C.cap hA0 hAw hnA C.nc h w)
          (C.dO i hi) (MdbLk.nxG C.os h.1.1 h.1.2.2.1) h.2.1)
        (utInsert_inOSA C.os C.src (C.dO i hi) hnx))) ?_
    rintro r ⟨hl, hz, hw⟩
    exact ⟨hl, hz, keepOS _ _ hw h.2.2⟩
  · -- the source rewritten
    obtain ⟨-, -, -, -, -, hW⟩ := h1.facts C.os C.src
    have L0 := h1.lk C.os C.src hM hs0
    have hsG : slot ∈ G.flatten := (hM.members slot).2 ⟨C.src, hs0⟩
    have wS : WritesIn st s1 s' (InOS OS1) := hW.mono fun b hb => by
      have f := C.os.fit slot C.src
      refine ⟨slot, C.src, ?_, ?_⟩ <;> rcases hb with e | e
      · rw [e]
      · rw [e, wv f (by simp)]; simp
      · rw [e]; omega
      · rw [e, wv f (by simp)]; simp
    have V0 : V s1 := by
      intro l hl K hK
      obtain ⟨ew, k1, -⟩ := hw2 l hl K hK
      have := (hbj l hl).2.1
      have := (hbj l hl).2.2
      exact hUZ1 slot C.src p sb fi1 C.cap _ (inOS l hl K hK).1 (by rw [ew]; omega) (by rw [ew]; omega)
    refine ⟨⟨L0, by rw [utPA_zero]; exact hT.tree, hsG, fun _ _ _ => rfl,
      fun j hj => absurd hj (Nat.not_lt_zero j), fun y x => ?_, fun _ _ _ => rfl,
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩,
      ZTc.start C.heap C.os hV1 C.src C.cap hA0 hAw hnA C.nc hUZ1 C.hd hW, keepOS _ _ wS V0⟩
    rw [utPA_zero]
    exact ⟨Or.inl, fun h => h.elim id fun ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)⟩
  rintro r ⟨-, s', -, -, -, hV⟩
  exact hV

end

end

end Fl4ProofsA64.P3
