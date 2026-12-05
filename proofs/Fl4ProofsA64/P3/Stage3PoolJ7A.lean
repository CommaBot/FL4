/-
P3 (aarch64, Stage 5, line pool, group C): **`J7A` over the pool heap**, the P3-only part of the MakePool record lift.

A64 P1's MakePool end facts (`S1aArmCol.poolEnd`, `DevFrAl.poolEnd`, `PoolPost.hiCap511`, `S1aR2.addPool`, `CapInv.poolEnd`)
are functions of the old `J7A` witnesses `Pt`, `Ub` (they live at the undropped heap `H0` and decode state `s0`); they are
bundled in `PoolJ7EndA Pt Ub`. The assembler builds them from the old record:

  `E : ∀ Pt Ub, J7BodyA … Z0 H0 OS0 s0 σ0 m0 Pt Ub → PoolJ7EndA … Pt Ub`

(`col` := `S1aArmCol.poolEnd` at the old `S1aArmCol`, `pools` := `ArmQIEnd.2.2.2.2.2.1`, `vcc` := `ArmQIEnd.2.2.2.1`,
`dev` := `DevFrAl.poolEnd`, `hi` := `PoolPost.hiCap511`, `frub` := `CapInv.poolEnd` at `FrUbP` (trivial on `AsidPool` and
`Untyped`), `r2` := `S1aR2.addPool` / `makePoolEndR2`'s `S1aR2` and `S1aKtUt` with `S1aHiK` from `S1aHiK.keep`).

Proved here: `J7A` at the grown record `Zn`, pool heap `PoolH Hd frame 12`, slots `OS'`, end state `s5`, for the witnesses
`Pt' = insert frame (s1aKeptPt Hd Pt)`, `Ub' = Ub ∩ FrameWords st OS' s5`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3PoolCoreA
import Fl4ProofsA64.P3.Stage3PoolSysA
import Fl4ProofsA64.P1.S1aDevFr
import Fl4ProofsA64.P1.S1aR2Restrict
import Fl4ProofsA64.P1.MdbPoolT
import Fl4ProofsA64.P1.S1aKeep
import Fl4ProofsA64.P1.MdbFrUb
import Fl4ProofsA64.P1.S1aStepFix

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **The body of `J7A`** at witnesses `Pt`, `Ub` (`J7A` is `∃ Pt Ub, J7BodyA …`). -/
def J7BodyA (st : machine.Store S) [L : LawfulStore st] (R : Set U64 → JSlotA S) (Z : XSetsA) (H : Heap)
    (OS : Set U64) (s : S) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) (Pt Ub : Set U64) : Prop :=
  VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt ∧ PoolNamed st OS s ∧
    S1aArmCol st H Z.Cs OS Z.V Ub s ∧ S1aCapCol st H OS Ub s ∧ VcCap st Z.V OS s ∧ DevFrAl st OS s ∧
    HiCap511 st OS s ∧ (∀ p, SchedPageA st Z OS s p → p ∈ Pt) ∧
    (∀ b, VcW Z.V b → ∀ o : U64, o.val < 223488 → wa (L.ksb s) o ≠ b) ∧
    FrUb st Ub OS s ∧ (∀ b ∈ Ub, Aligned b) ∧ (∀ b, VcW Z.V b → b ∉ Ub) ∧ R Pt Z H OS s σ m

theorem J7A.iff_body {R : Set U64 → JSlotA S} {Z : XSetsA} {H : Heap} {OS : Set U64} {s : S}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} :
    J7A st R Z H OS s σ m ↔ ∃ Pt Ub, J7BodyA st R Z H OS s σ m Pt Ub := Iff.rfl

/-- **A64 P1's MakePool end facts** at the old witnesses `Pt`, `Ub` (module docstring). `Z0` is the undropped record
(its `Cs`, `V`), `Hd` the dropped heap, `OS'` the grown slots, `s5` the end state. -/
structure PoolJ7EndA (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A) (nA : U64)
    (Z0 Zn : XSetsA) (Hd : Heap) (frame : U64) (OS' : Set U64) (s5 : S) (σ' : Fl4SpecA64.State Unit)
    (m' : Fl4SpecA64.McState) (Pt Ub : Set U64) : Prop where
  col : S1aArmCol st (PoolH Hd frame 12) Z0.Cs OS' Z0.V Ub s5
  pools : PoolNamed st OS' s5
  vcc : VcCap st Zn.V OS' s5
  asw : ∀ b, AsW (L.ksb s5) b → b ∈ (PoolH Hd frame 12).omega ∧ b ∉ (PoolH Hd frame 12).frame
  dev : DevFrAl st OS' s5
  hi : HiCap511 st OS' s5
  frub : FrUb st Ub OS' s5
  r2 : J7R2A st ar nA (insert frame (s1aKeptPt Hd Pt)) Zn (PoolH Hd frame 12) OS' s5 σ' m'

end

section heap
variable {Hd : Heap} {frame : U64}

theorem poolHE_inv {q : U64} {k : HKind} (h : PoolH Hd frame 12 q = some k) :
    (q = frame ∧ k = .other 12) ∨ Hd q = some k := by
  rcases Heap.add_eq_some.1 h with ⟨e, e2⟩ | ⟨-, e⟩
  · exact Or.inl ⟨e, e2⟩
  · exact Or.inr e

theorem poolHE_old (off : ∀ q k, Hd q = some k → q.val + 2 ^ k.bits ≤ frame.val ∨ frame.val + 4096 ≤ q.val)
    {q : U64} {k : HKind} (h : Hd q = some k) : PoolH Hd frame 12 q = some k := by
  have nf : q ≠ frame := fun e => by
    have := Nat.two_pow_pos k.bits
    rcases off q k h with g | g <;> rw [e] at g <;> omega
  exact (Heap.add_of_not (N := (· = frame)) nf).trans h

theorem poolHE_pool : PoolH Hd frame 12 frame = some (.other 12) := Heap.add_of_mem rfl

/-- The pool heap's reply / SC / notification objects are the dropped heap's. -/
theorem poolHE_frame {b : U64} (h : b ∈ (PoolH Hd frame 12).frame) : b ∈ Hd.frame := by
  obtain ⟨al, p, k, hp, hk, hin⟩ := h
  refine ⟨al, p, k, ?_, hk, hin⟩
  rcases poolHE_inv hp with ⟨-, rfl⟩ | e
  · rcases hk with h | ⟨z, h⟩ | ⟨h, -⟩ <;> cases h
  · exact e

theorem poolHE_scs {c : U64} (h : c ∈ (PoolH Hd frame 12).scs) : c ∈ Hd.scs ∧
    (PoolH Hd frame 12).scBits c = Hd.scBits c := by
  obtain ⟨z, hz⟩ := h
  rcases poolHE_inv hz with ⟨-, h⟩ | e
  · cases h
  · refine ⟨⟨z, e⟩, ?_⟩
    unfold Heap.scBits
    rw [hz, e]

theorem poolHE_omega {b : U64} (h : b ∈ Hd.omega)
    (off : ∀ q k, Hd q = some k → q.val + 2 ^ k.bits ≤ frame.val ∨ frame.val + 4096 ≤ q.val) :
    b ∈ (PoolH Hd frame 12).omega := by
  obtain ⟨al, p, k, hp, hk, hin⟩ := h
  exact ⟨al, p, k, poolHE_old off hp, hk, hin⟩

end heap

section vr
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {H0 Hd : Heap} {OS0 OS' Vc Vc0 Ub Pt : Set U64} {frame kb : U64}

/-- **`VrOK` over the pool heap** at the new footprint `insert frame (s1aKeptPt Hd Pt)` (module docstring). -/
theorem poolVrOK {s5 : S} (hH : HeapOK Hd) (hHE : HeapOK (PoolH Hd frame 12))
    (hdr : ∀ q k, Hd q = some k → H0 q = some k)
    (off : ∀ q k, Hd q = some k → q.val + 2 ^ k.bits ≤ frame.val ∨ frame.val + 4096 ≤ q.val)
    (osOff : ∀ y ∈ OS', y.val + 32 ≤ frame.val ∨ frame.val + 4096 ≤ y.val)
    (hOS : OS' ⊆ OS0) (hV : Vc ⊆ Vc0)
    (hks : kb.val + 788736 ≤ frame.val ∨ frame.val + 4096 ≤ kb.val) (hkw : kb.val + 788736 ≤ 2 ^ 64)
    (vr : VrOK H0.omega H0.frame H0.scs H0.scBits OS0 Vc0 Ub kb Pt)
    (hVp : ∀ v ∈ Vc, ∃ q z, Hd q = some (.other z) ∧ q.val ≤ v.val ∧ v.val + 4096 ≤ q.val + 2 ^ z)
    (hUbP : ∀ b ∈ Ub, ¬ (frame.val ≤ b.val ∧ b.val < frame.val + 4096))
    (hAs : ∀ b, AsW kb b → b ∈ (PoolH Hd frame 12).omega ∧ b ∉ (PoolH Hd frame 12).frame) :
    VrOK (PoolH Hd frame 12).omega (PoolH Hd frame 12).frame (PoolH Hd frame 12).scs (PoolH Hd frame 12).scBits OS' Vc
      (Ub ∩ FrameWords st OS' s5) kb (insert frame (s1aKeptPt Hd Pt)) := by
  have fits := hHE.fits frame (.other 12) poolHE_pool
  have al12 := hHE.align frame (.other 12) poolHE_pool
  simp only [HKind.bits] at fits al12
  -- classification of a footprint word
  have cls : ∀ b, VsR kb (insert frame (s1aKeptPt Hd Pt)) b →
      (frame.val ≤ b.val ∧ b.val < frame.val + 4096 ∧ Aligned b) ∨ (VsR kb Pt b ∧
        (AsW kb b ∨ ∃ q z, Hd q = some (.other z) ∧ q.val ≤ b.val ∧ b.val < q.val + 2 ^ z)) := by
    intro b hb
    rcases hb with ⟨p, hp, o, ho, ho8, rfl⟩ | hb
    · rcases hp with rfl | ⟨hpt, hg⟩
      · have v : (wa p o).val = p.val + o.val := wadd_val (by omega)
        refine Or.inl ⟨by omega, by omega, ?_⟩
        unfold Aligned
        rw [v]
        omega
      · obtain ⟨-, q, z, hq, h1, h2⟩ := hg p rfl
        have hf := hH.fits q _ hq
        try simp only [HKind.bits] at hf
        have v : (wa p o).val = p.val + o.val := wadd_val (by omega)
        exact Or.inr ⟨Or.inl ⟨p, hpt, o, ho, ho8, rfl⟩, Or.inr ⟨q, z, hq, by omega, by omega⟩⟩
    · exact Or.inr ⟨Or.inr hb, Or.inl hb⟩
  have old : ∀ b, VsR kb (insert frame (s1aKeptPt Hd Pt)) b → ¬ (frame.val ≤ b.val ∧ b.val < frame.val + 4096) →
      VsR kb Pt b := by
    intro b hb nb
    rcases cls b hb with ⟨h1, h2, -⟩ | ⟨h, -⟩
    · exact absurd ⟨h1, h2⟩ nb
    · exact h
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_,
    fun b hb => ?_, fun b hb => ?_⟩
  · rcases cls b hb with ⟨-, -, a⟩ | ⟨h, -⟩
    · exact a
    · exact vr.al b h
  · rcases cls b hb with ⟨h1, h2, a⟩ | ⟨h, hh⟩
    · exact ⟨a, frame, .other 12, poolHE_pool, Or.inr (Or.inr (Or.inl ⟨12, rfl⟩)),
        ⟨h1, by simp only [HKind.bits]; omega⟩⟩
    · rcases hh with ha | ⟨q, z, hq, h1, h2⟩
      · exact (hAs b ha).1
      · exact ⟨vr.al b h, q, .other z, poolHE_old off hq, Or.inr (Or.inr (Or.inl ⟨z, rfl⟩)), ⟨h1, h2⟩⟩
  · rcases cls b hb with ⟨h1, h2, a⟩ | ⟨h, hh⟩
    · rintro ⟨-, p, k, hp, hk, hin⟩
      rcases poolHE_inv hp with ⟨-, rfl⟩ | e
      · rcases hk with h | ⟨z, h⟩ | ⟨h, -⟩ <;> cases h
      · rcases off p k e with g | g <;> simp only [InObj] at hin <;> omega
    · intro hf
      rcases hh with ha | _
      · exact (hAs b ha).2 hf
      · exact vr.sg b h (by
          obtain ⟨-, p, k, hp, hk, hin⟩ := poolHE_frame hf
          exact ⟨vr.al b h, p, k, hdr p k hp, hk, hin⟩)
  · intro c hc hin
    obtain ⟨hc0, hbits⟩ := poolHE_scs hc
    rcases cls b hb with ⟨h1, h2, a⟩ | ⟨h, hh⟩
    · obtain ⟨z, hz⟩ := hc
      rcases poolHE_inv hz with ⟨-, e⟩ | e
      · cases e
      · rcases off c _ e with g | g <;> (try simp only [HKind.bits] at g) <;>
          simp only [InSC, Heap.scBits, hz] at hin <;> omega
    · obtain ⟨z, hz⟩ := hc0
      have e0 : H0.scBits c = z := by
        unfold Heap.scBits
        rw [hdr c _ hz]
      have eE : (PoolH Hd frame 12).scBits c = z := by
        unfold Heap.scBits
        rw [poolHE_old off hz]
      refine vr.sc b h c ⟨z, hdr c _ hz⟩ ?_
      rw [e0]
      rw [eE] at hin
      exact hin
  · rintro ⟨y, hy, h1, h2⟩
    rcases cls b hb with ⟨g1, g2, a⟩ | ⟨h, hh⟩
    · rcases osOff y hy with g | g <;> omega
    · exact vr.os b h ⟨y, hOS hy, h1, h2⟩
  · intro hv
    rcases cls b hb with ⟨g1, g2, a⟩ | ⟨h, hh⟩
    · obtain ⟨v, hvV, o, ho, ho8, e⟩ := hv
      obtain ⟨q, z, hq, h1, h2⟩ := hVp v hvV
      have hf := hH.fits q _ hq
      try simp only [HKind.bits] at hf
      have hv' : b.val = v.val + o.val := by rw [e]; exact wadd_val (by omega)
      rcases off q _ hq with g | g <;> (try simp only [HKind.bits] at g) <;> omega
    · exact vr.vc b h (by obtain ⟨v, hvV, o, ho, ho8, e⟩ := hv; exact ⟨v, hV hvV, o, ho, ho8, e⟩)
  · intro hu
    rcases cls b hb with ⟨g1, g2, a⟩ | ⟨h, hh⟩
    · exact hUbP b hu.1 ⟨g1, g2⟩
    · exact vr.ub b h hu.1
  · intro o ho e
    rcases cls b hb with ⟨g1, g2, a⟩ | ⟨h, hh⟩
    · have v : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
      rw [e] at v
      rcases hks with g | g <;> omega
    · exact vr.ks b h o ho e

end vr


section sched
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Z0 Zd Zn : XSetsA} {Hd H1 : Heap} {OS0 OS' Pt Pp1 Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat}
  {frame : U64} {s0 s5 : S} {n : U64}

/-- **`SchedPageA ⊆ Pt'` over the grown record** (module docstring): the dropped record's pages by the old
`SchedPageA ⊆ Pt` and `SetsInHA`, the cap-named pages by the end `S1aR2`. -/
theorem poolSched (hHd : HeapOK Hd) (SI : SetsInHA Zd Hd) (hZn : Zn.Pp = insert frame Zd.Pp ∧ Zn.S1 = Zd.S1 ∧
      Zn.T2 = Zd.T2 ∧ Zn.X = Zd.X ∧ Zn.Y = Zd.Y)
    (hPp : Zd.Pp ⊆ Z0.Pp) (hS1 : Zd.S1 ⊆ Z0.S1) (hT2 : Zd.T2 ⊆ Z0.T2) (hX : Zd.X ⊆ Z0.X) (hY : Zd.Y ⊆ Z0.Y)
    (sched0 : ∀ p, SchedPageA st Z0 OS0 s0 p → p ∈ Pt) (hal0 : ∀ p ∈ Pt, p.val % 4096 = 0)
    (R : S1aR2 st (PoolH Hd frame 12) OS' (insert frame (s1aKeptPt Hd Pt)) Pp1 Tb Hr Te Kt Lv Re bits n s5) :
    ∀ p, SchedPageA st Zn OS' s5 p → p ∈ insert frame (s1aKeptPt Hd Pt) := by
  obtain ⟨ePp, eS1, eT2, eX, eY⟩ := hZn
  have kept : ∀ p, SchedPageA st Z0 OS0 s0 p →
      (∃ q z, Hd q = some (.other z) ∧ q.val ≤ p.val ∧ p.val + 4096 ≤ q.val + 2 ^ z) →
      p ∈ insert frame (s1aKeptPt Hd Pt) := fun p hp ⟨q, z, hq, h1, h2⟩ =>
    Or.inr ⟨sched0 p hp, fun t ht => by
      have e : t = p := ht
      rw [e]
      exact ⟨hal0 _ (sched0 p hp), q, z, hq, h1, h2⟩⟩
  have root : ∀ r ∈ Zd.X ∪ Zd.Y, ∃ q z, Hd q = some (.other z) ∧ q.val ≤ r.val ∧ r.val + 8192 ≤ q.val + 2 ^ z :=
    SI.roots
  intro p hp
  rcases hp with h | h | h | h | ⟨r, hr, rfl⟩ | h | ⟨y, hy, rfl⟩ | ⟨u, hu, hc⟩
  · rw [ePp] at h
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact kept p (Or.inl (hPp h)) (SI.pages p (Or.inl (Or.inl (Or.inl h))))
  · rw [eS1] at h
    exact kept p (Or.inr (Or.inl (hS1 h))) (SI.pages p (Or.inl (Or.inl (Or.inr h))))
  · rw [eT2] at h
    exact kept p (Or.inr (Or.inr (Or.inl (hT2 h)))) (SI.pages p (Or.inl (Or.inr h)))
  · rw [eX] at h
    obtain ⟨q, z, hq, h1, h2⟩ := root p (Or.inl h)
    exact kept p (Or.inr (Or.inr (Or.inr (Or.inl (hX h))))) ⟨q, z, hq, h1, by omega⟩
  · rw [eX] at hr
    obtain ⟨q, z, hq, h1, h2⟩ := root r (Or.inl hr)
    have hf := hHd.fits q _ hq
    try simp only [HKind.bits] at hf
    have v : (wa r 4096#u64).val = r.val + 4096 := wadd_val (by show r.val + 4096 < 2 ^ 64; omega)
    exact kept _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hX hr, rfl⟩))))) ⟨q, z, hq, by omega, by omega⟩
  · rw [eY] at h
    obtain ⟨q, z, hq, h1, h2⟩ := root p (Or.inr h)
    exact kept p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hY h))))))) ⟨q, z, hq, h1, by omega⟩
  · rw [eY] at hy
    obtain ⟨q, z, hq, h1, h2⟩ := root y (Or.inr hy)
    have hf := hHd.fits q _ hq
    try simp only [HKind.bits] at hf
    have v : (wa y 4096#u64).val = y.val + 4096 := wadd_val (by show y.val + 4096 < 2 ^ 64; omega)
    exact kept _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hY hy, rfl⟩))))))) ⟨q, z, hq, by omega, by omega⟩
  · rcases hc with ⟨m, a, v, hc⟩ | ⟨m, a, hc⟩ | ⟨a, v, hc⟩ | ⟨q, a, v, hc, rfl⟩ | ⟨y, a, hc, rfl⟩
    · exact R.pageTables u hu p m a v hc
    · exact (R.nativeRoots u hu p m a hc).2
    · exact (R.eptRoots u hu p _ _ a v hc).2 ⟨p, rfl, Or.inl rfl⟩
    · exact (R.eptRoots u hu q _ _ a v hc).2 ⟨q, rfl, Or.inr ⟨rfl, rfl⟩⟩
    · have yh : y ∈ Hr := by
        rw [R.highRoots]
        exact ⟨u, hu, _, a, hc⟩
      exact R.highFootprint ⟨y, yh, Or.inr ⟨rfl, rfl⟩⟩

end sched


section top
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

theorem VcW.monoA {V V' : Set U64} (h : V ⊆ V') {b : U64} (hb : VcW V b) : VcW V' b :=
  let ⟨v, hv, o, ho, ho8, e⟩ := hb
  ⟨v, h hv, o, ho, ho8, e⟩

/-- **`J7A` over the pool heap** (module docstring). `E` is the transformer from the old witnesses to A64 P1's end
facts (`PoolJ7EndA`), built by the assembler from the undropped record. -/
theorem poolJ7A {nA : U64} {Z0 Zd Zn : XSetsA} {H0 Hd : Heap} {OS0 OS' : Set U64} {s0 s5 : S}
    {σ0 σ' : Fl4SpecA64.State Unit} {m0 m' : Fl4SpecA64.McState} {frame : U64} {ia ie : Nat}
    (J0 : J7A st (J7R2A st ar nA) Z0 H0 OS0 s0 σ0 m0)
    (E : ∀ Pt Ub, J7BodyA st (J7R2A st ar nA) Z0 H0 OS0 s0 σ0 m0 Pt Ub →
      PoolJ7EndA st ar nA Z0 Zn Hd frame OS' s5 σ' m' Pt Ub)
    (hHd : HeapOK Hd) (hHE : HeapOK (PoolH Hd frame 12)) (SI : SetsInHA Zd Hd)
    (hdr : ∀ q k, Hd q = some k → H0 q = some k)
    (off : ∀ q k, Hd q = some k → q.val + 2 ^ k.bits ≤ frame.val ∨ frame.val + 4096 ≤ q.val)
    (osOff : ∀ y ∈ OS', y.val + 32 ≤ frame.val ∨ frame.val + 4096 ≤ y.val) (hOS : OS' ⊆ OS0)
    (hCs : Zn.Cs = Z0.Cs) (hV : Zn.V ⊆ Z0.V) (hVd : Zn.V = Zd.V)
    (hZn : Zn.Pp = insert frame Zd.Pp ∧ Zn.S1 = Zd.S1 ∧ Zn.T2 = Zd.T2 ∧ Zn.X = Zd.X ∧ Zn.Y = Zd.Y)
    (hPp : Zd.Pp ⊆ Z0.Pp) (hS1 : Zd.S1 ⊆ Z0.S1) (hT2 : Zd.T2 ⊆ Z0.T2) (hX : Zd.X ⊆ Z0.X) (hY : Zd.Y ⊆ Z0.Y)
    (hks : (L.ksb s0).val + 788736 ≤ frame.val ∨ frame.val + 4096 ≤ (L.ksb s0).val)
    (hkw : (L.ksb s0).val + 788736 ≤ 2 ^ 64) (ksb : L.ksb s5 = L.ksb s0)
    (hsys : SysL st (PoolH Hd frame 12) Z0.Cs OS' ia ie s5)
    (htab : ∃ i, L.mem s5 (wa (L.ksb s5) (AtOff i)) = frame) (hfz : frame ≠ 0#u64) :
    J7A st (J7R2A st ar nA) Zn (PoolH Hd frame 12) OS' s5 σ' m' := by
  obtain ⟨Pt, Ub, vr, pools, C, K, vcc, dev, hi, sched0, apart, frub, alub, vcub, R0⟩ := J0
  have End := E Pt Ub ⟨vr, pools, C, K, vcc, dev, hi, sched0, apart, frub, alub, vcub, R0⟩
  obtain ⟨Pp0, Tb0, Hr0, Te0, Kt0, Lv0, Re0, bits0, R20, -⟩ := R0
  obtain ⟨Pp1, Tb1, Hr1, Te1, Kt1, Lv1, Re1, bits1, R2e, -⟩ := End.r2
  obtain ⟨i, hi'⟩ := htab
  have hUbP : ∀ b ∈ Ub, ¬ (frame.val ≤ b.val ∧ b.val < frame.val + 4096) := fun b hb => by
    have := End.col.pool i (by rw [hi']; exact hfz) b hb
    rw [hi'] at this
    exact this
  have C' := End.col.sub (Set.inter_subset_left : Ub ∩ FrameWords st OS' s5 ⊆ Ub)
  refine ⟨insert frame (s1aKeptPt Hd Pt), Ub ∩ FrameWords st OS' s5, ?_, End.pools, ?_, ?_, End.vcc, End.dev,
    End.hi, ?_, ?_, ?_, fun b hb => alub b hb.1, fun b hb hbU => vcub b (VcW.monoA hV hb) hbU.1, End.r2⟩
  · rw [ksb]
    exact poolVrOK hHd hHE hdr off osOff hOS hV hks hkw vr
      (fun v hv => by rw [hVd] at hv; exact SI.pages v (Or.inr hv)) hUbP (fun b hb => End.asw b (by rw [ksb]; exact hb))
  · rw [hCs]
    exact { C' with vh := fun v hv => End.col.vh v (hV hv) }
  · exact ⟨fun b hb => FrameWords.ubFr s5 b hb.2, hsys.userOffFr, hsys.sys.fr⟩
  · exact poolSched hHd SI hZn hPp hS1 hT2 hX hY sched0 (fun p hp => (R20.footprint p hp).1) R2e
  · intro b hb o ho
    rw [ksb]
    exact apart b (VcW.monoA hV hb) o ho
  · exact FrUb.inter_fw End.frub

end top

end

end Fl4ProofsA64.P3
