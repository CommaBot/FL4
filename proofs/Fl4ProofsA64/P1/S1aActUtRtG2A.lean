import Fl4ProofsA64.P1.S1aActUtRtG1
import Fl4ProofsA64.P1.MdbWin

/-!
P1 (aarch64, Wave 36 slot 5 for slot 1): **the creation of a Thread (`new_type = 1`), the end-of-creation lemmas** (first batch of the TCB branch of `S1aActUtFam`).

For a creation record `UtEnd` of a RAM Retype that drops nothing (`H1 = H`) with `nt = 1`: seven new slots per new TCB (`NewSl`), `win` new TCBs in the window inside the hole, no new SC. As `S1aActUtRtG1` for the SC, with the new slots: they are apart from every `Ω` word of the kept heap (`newSl_apart`).
* `UtEnd.newSl_apart`: a word of an `Ω` object of the kept heap is apart from every new slot.
* `UtEnd.tcbs_tcb`: the grown TCB set is the old one plus the window's TCBs.
* `UtEnd.scs_tcb`: the SCs of the grown heap are the old ones, with their sizes.
* `UtEnd.vcOK_tcb`, `UtEnd.vrOK_tcb`, `UtEnd.delS_tcb`: `VcOK`, `VrOK`, `DelS` over the grown heap and `OS1 ∪ NewSl`.
Premises: none beyond the start's facts and the creation record (`delS_tcb`: `RtWin p sb`, for the new slots' canonical addresses). No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H H1 H' : Heap} {Cs OS OS1 U0 Ac : Set U64} {s s0 s1 s' q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

section ends2

/-- **A word of an `Ω` object of the kept heap is apart from every new slot.** -/
theorem UtEnd.newSl_apart
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hr1 : H1 = H) {b y : U64} (hbo : b ∈ H.omega) (hy : y ∈ NewSl dev nt us aligned win) :
    ¬ (y.val ≤ b.val ∧ b.val < y.val + 32) := by
  obtain ⟨-, p0, k0, hp0, -, hin0⟩ := hbo
  have hole := U.hole p0 k0 (by rw [hr1]; exact hp0)
  obtain ⟨l1, l2⟩ := U.newSl_hole X hy
  unfold InObj at hin0
  rintro ⟨h1, h2⟩
  omega

/-- **A Thread creation without a reset: the TCB set grows by the window's TCBs.** -/
theorem UtEnd.tcbs_tcb
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hnt : nt.val = 1) (hr1 : H1 = H) {t : U64} :
    t ∈ H'.tcbs ↔ t ∈ H.tcbs ∨ (dev = false ∧ ∃ j, j < win.val ∧ t = bjA aligned (zA nt.val us) j) := by
  constructor
  · intro ht
    have ht' : H' t = some .tcb := ht
    rcases U.ex t .tcb ht' with h1 | ⟨hd, j, hj, rfl, -⟩
    · exact Or.inl (U.sub t .tcb h1)
    · exact Or.inr ⟨hd, j, hj, rfl⟩
  · rintro (ht | ⟨hd, j, hj, rfl⟩)
    · exact U.grow t .tcb (by rw [hr1]; exact ht)
    · exact U.hn hd j hj .tcb (by simp [newKind, hnt])

/-- **A Thread creation without a reset: the SCs of the grown heap are the old ones, with their sizes.** -/
theorem UtEnd.scs_tcb
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hnt : nt.val = 1) {c : U64} (hc : c ∈ H'.scs) : c ∈ H.scs ∧ H'.scBits c = H.scBits c := by
  obtain ⟨z, hcz⟩ := hc
  rcases U.ex c (.sc z) hcz with h1 | ⟨hd, j, hj, rfl, hk⟩
  · have h0 := U.sub c _ h1
    exact ⟨⟨z, h0⟩, by rw [Heap.scBits_eq hcz, Heap.scBits_eq h0]⟩
  · have := (newKind_sc hk).1
    omega

/-- **`VcOK` at a Thread creation's end** (`Vc` and `Ub` kept; the VCPU words lie in kept objects, off the window and off the new slots). -/
theorem UtEnd.vcOK_tcb
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hnt : nt.val = 1) (hr1 : H1 = H) {Vc Ub : Set U64} (hvw : ∀ b, VcW Vc b → b ∈ H.omega)
    (hub : ∀ b ∈ Ub, b ∈ H.omega) (h : VcOK H.tcbs H.scs H.scBits OS Vc Ub) :
    VcOK H'.tcbs H'.scs H'.scBits (OS1 ∪ NewSl dev nt us aligned win) Vc Ub := by
  refine
    { os := fun b hb ⟨y, hy, hl⟩ => ?_
      sc := fun b hb c hc => ?_
      ubos := fun b hb ⟨y, hy, hl⟩ => ?_
      ubv := h.ubv
      bcov := fun t ht => ?_
      fit := h.fit
      disj := h.disj }
  · rcases hy with hy | hy
    · exact h.os b hb ⟨y, U.os y hy, hl⟩
    · exact U.newSl_apart X hr1 (hvw b hb) hy hl
  · obtain ⟨hc0, hz⟩ := U.scs_tcb hnt hc
    rw [hz]
    exact h.sc b hb c hc0
  · rcases hy with hy | hy
    · exact h.ubos b hb ⟨y, U.os y hy, hl⟩
    · exact U.newSl_apart X hr1 (hub b hb) hy hl
  · have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
    rcases (U.tcbs_tcb hnt hr1).1 ht with ht0 | ⟨hd, j, hj, rfl⟩
    · have hfit' := U.hp1.fits t .tcb (by rw [hr1]; exact ht0)
      have hole := U.hole t .tcb (by rw [hr1]; exact ht0)
      simp only [HKind.bits] at hfit' hole
      refine Or.inl (U.kin _ (h.bcov t ht0) ?_)
      rw [sbWordA_eq, wa_val, Nat.mod_eq_of_lt (by simp only [show (64#u64 : U64).val = 64 from rfl]; omega),
        show (64#u64 : U64).val = 64 from rfl]
      omega
    · obtain ⟨e1, e2⟩ := bj_facts hj hfit
      have hz : (zA nt.val us).val = 12 := by rw [hnt]; simp [zA]
      rw [hz] at e1 e2 hfit
      refine Or.inr ⟨hd, j, hj, 2, Or.inl ⟨hnt, by norm_num⟩, ?_⟩
      rw [sbWordA_eq, wa_val, show (64#u64 : U64).val = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
      first | done | omega

/-- **`VrOK` at a Thread creation's end without a reset.** -/
theorem UtEnd.vrOK_tcb
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hnt : nt.val = 1) (hr1 : H1 = H) {Vc Ub Pt : Set U64} {kb : U64}
    (h : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub kb Pt) :
    VrOK H'.omega H'.frame H'.scs H'.scBits (OS1 ∪ NewSl dev nt us aligned win) Vc Ub kb Pt := by
  have g : ∀ q k, H q = some k → H' q = some k := fun q k hq => U.grow q k (by rw [hr1]; exact hq)
  exact
    { al := h.al
      om := fun b hb => Heap.omega_mono g (h.om b hb)
      sg := fun b hb => U.frame_en X hr1 (h.om b hb) (h.sg b hb)
      sc := fun b hb c hc => by
        obtain ⟨hc0, hz⟩ := U.scs_tcb hnt hc
        rw [hz]
        exact h.sc b hb c hc0
      os := fun b hb ⟨y, hy, hl⟩ => by
        rcases hy with hy | hy
        · exact h.os b hb ⟨y, U.os y hy, hl⟩
        · exact U.newSl_apart X hr1 (h.om b hb) hy hl
      vc := h.vc
      ub := h.ub
      ks := h.ks }

/-- **`DelS` at a Thread creation's end without a reset.** -/
theorem UtEnd.delS_tcb {A : Type _} {ar : machine.Arch A}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hnt : nt.val = 1) (hr1 : H1 = H) {Vc Ub Pt : Set U64} {kb : U64}
    (hks : dev = false → kb.val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ kb.val)
    (hkw : kb.val + 788736 ≤ 2 ^ 64) (hP : SlotPlaced H OS) (hK : HeapKsOff H kb)
    (hheap : HeapOK H') (hos : OSOK H'.tcbs H'.omega H'.frame (OS1 ∪ NewSl dev nt us aligned win))
    (hvw : ∀ b, VcW Vc b → b ∈ H.omega) (hd : DelS ar H OS (OSN OS kb) Vc Ub Pt kb) (inWin : RtWin p sb) :
    DelS ar H' (OS1 ∪ NewSl dev nt us aligned win) (OSN (OS1 ∪ NewSl dev nt us aligned win) kb) Vc Ub Pt kb := by
  have g : ∀ q k, H q = some k → H' q = some k := fun q k hq => U.grow q k (by rw [hr1]; exact hq)
  have wu_lt : (layout.ks.WORK_UNITS).val < 788736 := by simp [layout.ks.WORK_UNITS]
  exact
    { arch := hd.arch
      heap := hheap
      os := hos
      sca := U.scApart X hP hd.sca
      vc := U.vcOK_tcb X hnt hr1 hvw hd.ub hd.vc
      dom := fun y hy => hy.1
      dcan := fun y hy => by
        rcases hy.1 with hy1 | hy1
        · exact hd.dcan y ⟨U.os y hy1, hy.2⟩
        · obtain ⟨w1, -⟩ := U.newSl_win X hy1
          have pa := U.A.pa
          have := inWin.1
          exact canon_of_ge y (by omega)
      ub := fun b hb => Heap.omega_mono g (hd.ub b hb)
      vr := U.vrOK_tcb X hnt hr1 hd.vr
      wu := fun y hy => by
        rcases hy with hy | hy
        · exact hd.wu y (U.os y hy)
        · have hd0 : dev = false := hy.1
          obtain ⟨r1, r2⟩ := U.newSl_region X hy
          have hv : (wa kb layout.ks.WORK_UNITS).val = kb.val + (layout.ks.WORK_UNITS).val := by
            rw [wa_val, Nat.mod_eq_of_lt (by omega)]
          rw [hv]
          rintro ⟨h1, h2⟩
          rcases hks hd0 with g' | g' <;> omega
      irq := ⟨U.irqSlots X (Or.inl hr1) hks hkw hP hK hd.irq.1, fun y hy => hy.2⟩
      irqSt := U.irqStApart X hks hkw hd.irqSt }

end ends2

end Fl4ProofsA64.P1.W7.R.ST
