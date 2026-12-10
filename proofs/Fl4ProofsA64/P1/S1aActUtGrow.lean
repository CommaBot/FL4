import Fl4ProofsA64.P1.S1aRetype
import Fl4ProofsA64.P1.S1aR2RetypeNew

/-!
P1 (aarch64, Wave 32 slot 4, heap growth step 1): **chain fields of `S1aChain` / `DelS` at a Retype creation's end** (`H'`, `OS1 ∪ NewSl`).

Each lemma takes the creation's end record `UtEnd` and `UtX` (the hooks `untyped.decode.sysLNB` / `sysLNBH` hand over) and the field at the decode's start:
* `UtEnd.tcbSlots`: `TcbSlotsOS H'.tcbs (OS1 ∪ NewSl …)` (chain field `ts`, `DelIn.ts`).
* `UtEnd.newSl_win` / `newSl_region` / `newSl_hole`: a new slot lies in the creation window, in the source's region, in the hole (`whR`).
* `UtEnd.scApart`: `ScApart H'.scs H'.scBits (OS1 ∪ NewSl …)` (`DelS.sca`); premise `SlotPlaced H OS` (a case fact S1a keeps by `UtEnd.slotPlaced`).
* `UtEnd.irqStApart`: `IrqStApart (OS1 ∪ NewSl …) kb` (`DelS.irqSt`); the new slots lie in the region, which is off the state block (`hks`).
* `UtEnd.irqSlots`: the IRQ-node slots stay in `OS1 ∪ NewSl …` (`DelS.irq`, first clause); `SlotPlaced`, `HeapKsOff`, the reset disjunction `hr`.

Premises: none beyond the start facts and `hks : dev = false → kb + 788736 ≤ p ∨ p + 2^sb ≤ kb` (the source region is off the state block, `UtEnd.heapKsOff`'s). No [P]/[J]/[S]/[W].
* `UtEnd.vcOK_en`, `UtEnd.vrOK_en`, **`UtEnd.delS_en`**: `VcOK`, `VrOK` and the whole `DelS` at the end of an **Endpoint / Notification** creation (`nt = 2 ∨ nt = 3`: no new slot, TCB, SC, VCPU or table) **without a reset** (`H1 = H`), at `Vc`, `Ub`, `Pt` unchanged. Extra hypotheses beyond the start's `DelS`: `SlotPlaced H OS`, `HeapKsOff H kb`, the source region off the state block (`hks`), and the end's `HeapOK H'`, `OSOK` (both from `UtEnd`/`S1aRtIn`, S1aCEntGrow's `untyped.decode.s1aEnt`).
* `S1aRtIn.capInv` (any cap-local invariant true of `Null`, every `Untyped`, the new caps), `S1aRtIn.frUb_en` (`FrUb`), `S1aRtIn.vcCap_en` (`VcCap`) at an Endpoint / Notification creation (`Uq`, `Vc` kept); `S1aRtIn.irqN`: `IrqN` at a creation's end (an IRQ-node slot is no destination, by `SysL.ct`, and not the source).
* `DelIn.ofGrow`: `DelIn` over `H'` from the parts above, with `vty` (`VcTy` at `H'`) and `ty` (`Ty` at the end) as explicit hypotheses: the two `DelIn` fields not proved here.
Not here: the reset case (`H1 ≠ H`), the other types (`DelS.vc`/`vr` for new tables, VCPUs; `dcan` for new slots: no canonical-address fact for the untyped region); `S1aChain.fu`, `hik`; `DelIn.ty`, `irq`, `vty` (the others are derived from the post facts or are state-free; see the report).
New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Rp Nt : Set U64}

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

section ends
variable {s0 s1 s' : S} {slot p sb aligned nt us dest off win : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64}
  {lo hi : Nat}

/-- **`TcbSlotsOS` at a creation's end** (module docstring). -/
theorem UtEnd.tcbSlots
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (h : TcbSlotsOS H.tcbs OS) : TcbSlotsOS H'.tcbs (OS1 ∪ NewSl dev nt us aligned win) := by
  intro t ht i hi7
  have ht' : H' t = some .tcb := ht
  rcases U.ex t .tcb ht' with h1 | ⟨hd, j, hj, rfl, hk⟩
  · have hH : t ∈ H.tcbs := U.sub t .tcb h1
    have hx := h t hH i hi7
    have hfit := U.hp1.fits t .tcb h1
    have hole := U.hole t .tcb h1
    simp only [HKind.bits] at hfit hole
    have v := slotIdx_val (t := t) (i := i) (by simpa using hfit) hi7
    refine Or.inl (U.kin _ hx ?_)
    rw [v]
    omega
  · have hn1 := newKind_tcb hk
    have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
    obtain ⟨e1, e2⟩ := bj_facts hj hfit
    have hz : (zA nt.val us).val = 12 := by rw [hn1]; simp [zA]
    rw [hz] at e1 e2 hfit
    refine Or.inr ⟨hd, j, hj, i.val, Or.inl ⟨hn1, hi7⟩, ?_⟩
    have := slotIdx_val (t := bjA aligned (zA nt.val us) j) (i := i) (by omega) hi7
    rw [this]
    omega

/-- **A new slot lies in the creation window** (a TCB's or a CNode's slot). -/
theorem UtEnd.newSl_win
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    {y : U64} (hy : y ∈ NewSl dev nt us aligned win) :
    aligned.val ≤ y.val ∧ y.val + 32 ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val := by
  obtain ⟨hd, j, hj, i, hk, e⟩ := hy
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
  obtain ⟨e1, e2⟩ := bj_facts hj hfit
  rcases hk with ⟨h1, hi⟩ | ⟨h4, hi⟩
  · have hz : (zA nt.val us).val = 12 := by rw [h1]; simp [zA]
    rw [hz] at e1 e2 ⊢
    omega
  · have hus := X.us64
    have e5 : (wa us 5#u64).val = us.val + 5 := by
      rw [wa_val, show (5#u64 : U64).val = 5 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hz : (zA nt.val us).val = us.val + 5 := by
      simp only [h4]
      first | done | simpa [zA] using e5
    have p2 : 2 ^ (us.val + 5) = 2 ^ us.val * 32 := by rw [Nat.pow_add] <;> norm_num
    rw [hz, p2] at e1 e2 ⊢
    omega

/-- **A new slot lies in the source untyped's region** (a TCB's or a CNode's slot of the creation window). -/
theorem UtEnd.newSl_region
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    {y : U64} (hy : y ∈ NewSl dev nt us aligned win) :
    p.val ≤ y.val ∧ y.val + 32 ≤ p.val + 2 ^ sb.val := by
  have w := U.newSl_win X hy
  have pa := U.A.pa
  have aw := U.A.aw
  omega

/-- **A new slot lies in the hole** (`whR`). -/
theorem UtEnd.newSl_hole
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    {y : U64} (hy : y ∈ NewSl dev nt us aligned win) :
    lo ≤ y.val ∧ y.val + 32 ≤ hi := by
  have w := U.newSl_win X hy
  obtain ⟨l1, l2⟩ := U.whR hy.1
  omega

/-- **`ScApart` at a creation's end**: an old SC is kept (off the hole), a new SC lies in the window, and a kept slot lies
in an object off the hole (`SlotPlaced`). -/
theorem UtEnd.scApart
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hP : SlotPlaced H OS) (h : ScApart H.scs H.scBits OS) :
    ScApart H'.scs H'.scBits (OS1 ∪ NewSl dev nt us aligned win) := by
  intro x hx c hc
  obtain ⟨z, hcz⟩ := hc
  rw [Heap.scBits_eq hcz]
  rcases U.ex c (.sc z) hcz with h1 | ⟨hd, j, hj, rfl, hk⟩
  · have hc0 : H c = some (.sc z) := U.sub c _ h1
    have hole := U.hole c _ h1
    simp only [HKind.bits] at hole
    rcases hx with hx | hx
    · have := h x (U.os x hx) c ⟨z, hc0⟩
      rw [Heap.scBits_eq hc0] at this
      exact this
    · obtain ⟨w1, w2⟩ := U.newSl_hole X hx
      omega
  · obtain ⟨hn5, hzu⟩ := newKind_sc hk
    have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
    obtain ⟨e1, e2⟩ := bj_facts hj hfit
    obtain ⟨l1, l2⟩ := U.whR hd
    have hz : (zA nt.val us).val = z := by rw [hn5]; simp [zA, hzu]
    rw [hz] at e1 e2 l2
    rcases hx with hx | hx
    · obtain ⟨-, q, k, hq, hq1, hq2, -, -⟩ := hP x (U.os x hx)
      rcases X.kept q k hq with hq' | ⟨i1, i2⟩
      · have hole := U.hole q k hq'
        omega
      · exact absurd ⟨by omega, by omega⟩ (U.off x hx)
    · obtain ⟨-, j', -, i, hk', -⟩ := hx
      rcases hk' with ⟨h1', -⟩ | ⟨h4', -⟩ <;> omega

/-- **`IrqStApart` at a creation's end**: the new slots lie in the untyped region, which is off the state block. -/
theorem UtEnd.irqStApart {kb : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hks : dev = false → kb.val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ kb.val)
    (hkw : kb.val + 788736 ≤ 2 ^ 64) (h : IrqStApart OS kb) :
    IrqStApart (OS1 ∪ NewSl dev nt us aligned win) kb := by
  intro o ho1 ho2 y hy
  rcases hy with hy | hy
  · exact h o ho1 ho2 y (U.os y hy)
  · have hd : dev = false := hy.1
    obtain ⟨r1, r2⟩ := U.newSl_region X hy
    have hv : (wa kb o).val = kb.val + o.val := by
      rw [wa_val, Nat.mod_eq_of_lt (by omega)]
    rw [hv]
    rcases hks hd with g | g <;> omega

/-- The address of IRQ-node slot `i` (BootWit's `irqSlot_val`). -/
theorem irqSlotA_val' {kb : U64} (hk : kb.val + 788736 ≤ 2 ^ 64) {i : U64} (hi : i.val < 5376) :
    (irqSlotA kb i).val = kb.val + 43232 + 32 * i.val := by
  have hkb := kb.hBounds
  have hib := i.hBounds
  unfold irqSlotA
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits,
    UScalar.size] at hkb hib ⊢
  omega

/-- **The IRQ-node slots stay in the slot set at a creation's end**: such a slot lies in the state block's kernel object
(`SlotPlaced`, `HeapKsOff`), which the hole (the reset's region, off the block) does not meet. -/
theorem UtEnd.irqSlots {kb : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hr : H1 = H ∨ (dev = false ∧ lo = p.val ∧ hi = p.val + 2 ^ sb.val))
    (hks : dev = false → kb.val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ kb.val)
    (hkw : kb.val + 788736 ≤ 2 ^ 64) (hP : SlotPlaced H OS) (hK : HeapKsOff H kb)
    (h : ∀ i : U64, i.val < 5376 → irqSlotA kb i ∈ OS) :
    ∀ i : U64, i.val < 5376 → irqSlotA kb i ∈ OS1 ∪ NewSl dev nt us aligned win := by
  intro i hi
  have hx := h i hi
  have hv := irqSlotA_val' hkw hi
  refine Or.inl (U.kin _ hx ?_)
  obtain ⟨-, q, k, hq, h1, h2, h3, h4⟩ := hP _ hx
  have pos := Nat.two_pow_pos k.bits
  have blk : kb.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ kb.val + 223488 := by
    rcases h4 with rfl | ⟨z, rfl⟩
    · exfalso
      have g := hK.1 q .tcb hq (fun z h => by cases h)
      have h3' := h3 rfl
      simp only [HKind.bits] at g h2 h3'
      omega
    · have g := hK.2 q z hq
      simp only [HKind.bits] at g h2 ⊢
      omega
  have hq1 : H1 q = some k := by
    rcases hr with e | ⟨hd, hl, hh⟩
    · rw [e]; exact hq
    · rcases X.kept q k hq with h' | ⟨i1, i2⟩
      · exact h'
      · exfalso
        rw [hl] at i1
        rw [hh] at i2
        rcases hks hd with g | g <;> omega
  have hole := U.hole q k hq1
  rw [hv] at h1 h2 ⊢
  omega

/-! ## `DelS` at an Endpoint / Notification creation without a reset -/

/-- An Endpoint / Notification creation makes no slots. -/
theorem NewSl.en_false {dev : Bool} {nt us aligned win y : U64} (hnt : nt.val = 2 ∨ nt.val = 3)
    (hy : y ∈ NewSl dev nt us aligned win) : False := by
  obtain ⟨-, j, -, i, hk, -⟩ := hy
  rcases hk with ⟨h1, -⟩ | ⟨h4, -⟩ <;> omega

/-- **An Endpoint / Notification creation makes no SC**: the SCs and their sizes are the kept ones. -/
theorem UtEnd.scs_en
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (hnt : nt.val = 2 ∨ nt.val = 3)
    {c : U64} (hc : c ∈ H'.scs) : c ∈ H.scs ∧ H'.scBits c = H.scBits c := by
  obtain ⟨z, hcz⟩ := hc
  rcases U.ex c (.sc z) hcz with h1 | ⟨-, j, -, -, hk⟩
  · have h0 := U.sub c _ h1
    exact ⟨⟨z, h0⟩, by rw [Heap.scBits_eq hcz, Heap.scBits_eq h0]⟩
  · obtain ⟨hn5, -⟩ := newKind_sc hk
    omega

/-- **`VcOK` at an Endpoint / Notification creation's end** (`Vc` and `Ub` kept). -/
theorem UtEnd.vcOK_en
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (hnt : nt.val = 2 ∨ nt.val = 3)
    {Vc Ub : Set U64} (h : VcOK H.tcbs H.scs H.scBits OS Vc Ub) :
    VcOK H'.tcbs H'.scs H'.scBits (OS1 ∪ NewSl dev nt us aligned win) Vc Ub := by
  have mem : ∀ y, y ∈ OS1 ∪ NewSl dev nt us aligned win → y ∈ OS := fun y hy =>
    hy.elim (U.os y) fun hy' => (NewSl.en_false hnt hy').elim
  refine
    { os := fun b hb ⟨y, hy, hl⟩ => h.os b hb ⟨y, mem y hy, hl⟩
      sc := fun b hb c hc => ?_
      ubos := fun b hb ⟨y, hy, hl⟩ => h.ubos b hb ⟨y, mem y hy, hl⟩
      ubv := h.ubv
      bcov := fun t ht => ?_
      fit := h.fit
      disj := h.disj }
  · obtain ⟨hc0, hz⟩ := U.scs_en hnt hc
    rw [hz]
    exact h.sc b hb c hc0
  · have ht' : H' t = some .tcb := ht
    rcases U.ex t .tcb ht' with h1 | ⟨-, j, -, -, hk⟩
    · have hH : t ∈ H.tcbs := U.sub t .tcb h1
      have hfit := U.hp1.fits t .tcb h1
      have hole := U.hole t .tcb h1
      simp only [HKind.bits] at hfit hole
      refine Or.inl (U.kin _ (h.bcov t hH) ?_)
      rw [sbWordA_eq, wa_val, Nat.mod_eq_of_lt (by simp only [show (64#u64 : U64).val = 64 from rfl]; omega),
        show (64#u64 : U64).val = 64 from rfl]
      omega
    · have := (newKind_kind hk).1 rfl
      omega

/-- **`VrOK` at an Endpoint / Notification creation's end without a reset**: a new Notification's frame words (the only
new `Ω`/`Sg` words) lie in the window, which is off every kept object. -/
theorem UtEnd.vrOK_en
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hnt : nt.val = 2 ∨ nt.val = 3) (hr1 : H1 = H) {Vc Ub Pt : Set U64} {kb : U64}
    (h : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub kb Pt) :
    VrOK H'.omega H'.frame H'.scs H'.scBits (OS1 ∪ NewSl dev nt us aligned win) Vc Ub kb Pt := by
  have mem : ∀ y, y ∈ OS1 ∪ NewSl dev nt us aligned win → y ∈ OS := fun y hy =>
    hy.elim (U.os y) fun hy' => (NewSl.en_false hnt hy').elim
  have g : ∀ q k, H q = some k → H' q = some k := fun q k hq => U.grow q k (by rw [hr1]; exact hq)
  refine
    { al := h.al
      om := fun b hb => Heap.omega_mono g (h.om b hb)
      sg := fun b hb hf => ?_
      sc := fun b hb c hc => ?_
      os := fun b hb ⟨y, hy, hl⟩ => h.os b hb ⟨y, mem y hy, hl⟩
      vc := h.vc
      ub := h.ub
      ks := h.ks }
  · obtain ⟨hal, p', k', hp', hk', hin'⟩ := hf
    rcases U.ex p' k' hp' with h1 | ⟨hd, j, hj, rfl, hk⟩
    · exact h.sg b hb ⟨hal, p', k', by rw [← hr1]; exact h1, hk', hin'⟩
    · obtain ⟨-, p0, k0, hp0, -, hin0⟩ := h.om b hb
      have hp1 : H1 p0 = some k0 := by rw [hr1]; exact hp0
      have hole := U.hole p0 k0 hp1
      have hb' := newKind_bitsA hk U.A.hn X.us64
      have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
      obtain ⟨e1, e2⟩ := bj_facts hj hfit
      obtain ⟨l1, l2⟩ := U.whR hd
      unfold InObj at hin0 hin'
      rw [hb'] at hin'
      omega
  · obtain ⟨hc0, hz⟩ := U.scs_en hnt hc
    rw [hz]
    exact h.sc b hb c hc0

/-- **`DelS` at an Endpoint / Notification creation's end without a reset** (module docstring): `heap` and `os` are
the end facts of the creation (`HeapOK H'`, `OSOK`), `wu` the decode's `SysL` at the end (`ly.kslo`), `ub` the end's
`S1aCapCol` (`UbFr.omega`); here `ub` and `wu` come from the start facts, the heap being only grown. -/
theorem UtEnd.delS_en {A : Type _} {ar : machine.Arch A}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hnt : nt.val = 2 ∨ nt.val = 3) (hr1 : H1 = H) {Vc Ub Pt : Set U64} {kb : U64}
    (hks : dev = false → kb.val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ kb.val)
    (hkw : kb.val + 788736 ≤ 2 ^ 64) (hP : SlotPlaced H OS) (hK : HeapKsOff H kb)
    (hheap : HeapOK H') (hos : OSOK H'.tcbs H'.omega H'.frame (OS1 ∪ NewSl dev nt us aligned win))
    (hd : DelS ar H OS (OSN OS kb) Vc Ub Pt kb) :
    DelS ar H' (OS1 ∪ NewSl dev nt us aligned win) (OSN (OS1 ∪ NewSl dev nt us aligned win) kb) Vc Ub Pt kb := by
  have mem : ∀ y, y ∈ OS1 ∪ NewSl dev nt us aligned win → y ∈ OS := fun y hy =>
    hy.elim (U.os y) fun hy' => (NewSl.en_false hnt hy').elim
  have g : ∀ q k, H q = some k → H' q = some k := fun q k hq => U.grow q k (by rw [hr1]; exact hq)
  exact
    { arch := hd.arch
      heap := hheap
      os := hos
      sca := U.scApart X hP hd.sca
      vc := U.vcOK_en hnt hd.vc
      dom := fun y hy => hy.1
      dcan := fun y hy => hd.dcan y ⟨mem y hy.1, hy.2⟩
      ub := fun b hb => Heap.omega_mono g (hd.ub b hb)
      vr := U.vrOK_en X hnt hr1 hd.vr
      wu := fun y hy => hd.wu y (mem y hy)
      irq := ⟨U.irqSlots X (Or.inl hr1) hks hkw hP hK hd.irq.1, fun y hy => hy.2⟩
      irqSt := U.irqStApart X hks hkw hd.irqSt }

/-! ## Cap-local invariants at a creation's end -/

/-- **A cap-local invariant true of `Null`, of every `Untyped` and of the new caps survives a creation**: a slot of the
end holds a kept cap, or a new cap, or (the source) an `Untyped`. -/
theorem S1aRtIn.capInv {OS : Set U64} {U0 Ac : Set U64} {s q : S} {ia ie lo hi : Nat}
    {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {H1 H' : Heap} {OS1 : Set U64} {s1 : S}
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    {P : capability.Cap → Prop} (hnull : P .Null) (hut : ∀ a b d e, P (.Untyped a b d e))
    (hnew : ∀ base us' dev', P (newCapA nt.val base us' dev')) (h : CapInv st P OS s) :
    CapInv st P (s1aRtSlots OS1 dev nt us aligned win) q := by
  intro x hx
  by_cases hn : capA st q x = .Null
  · rw [hn]; exact hnull
  by_cases hu : ∃ a b d e, capA st q x = .Untyped a b d e
  · obtain ⟨a, b, d, e, hh⟩ := hu
    rw [hh]; exact hut a b d e
  rcases E.capAt hx rfl hn (fun a b d e hc => hu ⟨a, b, d, e, hc⟩) with ⟨hxOS, -, hcap⟩ | ⟨j, hj, -, hc⟩
  · rw [← hcap]; exact h x hxOS
  · rw [hc]; exact hnew _ _ _

/-- **`FrUb` at an Endpoint / Notification creation's end** (`Uq` kept: no new frame cap). -/
theorem S1aRtIn.frUb_en {OS : Set U64} {U0 Ac : Set U64} {s q : S} {ia ie lo hi : Nat}
    {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {H1 H' : Heap} {OS1 : Set U64} {s1 : S}
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 2 ∨ nt.val = 3) {Uq : Set U64} (h : FrUb st Uq OS s) :
    FrUb st Uq (s1aRtSlots OS1 dev nt us aligned win) q :=
  E.capInv (P := FrUbP Uq) (FrUbP.null Uq) (fun a b d e _ _ _ _ _ _ _ hf => by cases hf)
    (fun base us' dev' ptr size rights x1 x2 x3 x4 hf => by
      rcases hnt with h2 | h2 <;> rw [h2] at hf <;> simp [newCapA] at hf) h

/-- **`VcCap` at an Endpoint / Notification creation's end** (`Vc` kept: no new VCPU cap). -/
theorem S1aRtIn.vcCap_en {OS : Set U64} {U0 Ac : Set U64} {s q : S} {ia ie lo hi : Nat}
    {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {H1 H' : Heap} {OS1 : Set U64} {s1 : S}
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 2 ∨ nt.val = 3) {Vc : Set U64} (h : VcCap st Vc OS s) :
    VcCap st Vc (s1aRtSlots OS1 dev nt us aligned win) q :=
  E.capInv (P := VcCapP Vc) (fun v hv => by cases hv) (fun a b d e v hv => by cases hv)
    (fun base us' dev' v hv => by
      rcases hnt with h2 | h2 <;> rw [h2] at hv <;> simp [newCapA] at hv) h

/-- **`IrqN` at a creation's end**: an IRQ-node slot kept in `OS1` is no destination (a CNode's slots are off the IRQ
node, `SysL.ct`) and not the source (it holds an `Untyped`, the IRQ node holds notifications), so its cap is kept. -/
theorem S1aRtIn.irqN {OS : Set U64} {U0 Ac : Set U64} {s q : S} {ia ie lo hi : Nat}
    {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {H1 H' : Heap} {OS1 : Set U64} {s1 : S}
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    {kb : U64} (hk : kb = L.ksb s)
    (hI : ∀ i : U64, i.val < 5376 → irqSlotA kb i ∈ OS1) (h : IrqN st kb s) : IrqN st kb q := by
  intro i hi c hc
  have hx := hI i hi
  have hcq : capA st q (irqSlotA kb i) = c := okinj ((capA_eq q (irqSlotA kb i)).symm.trans hc)
  by_cases hsl : irqSlotA kb i = slot
  · exfalso
    have e := h i hi _ (capA_eq s (irqSlotA kb i))
    rw [hsl, E.sourceCap] at e
    rcases e with ⟨n, b0, b1, b2, e⟩ | e <;> cases e
  · by_cases hdest : ∃ j, j < win.val ∧ irqSlotA kb i = djA dest off j
    · exfalso
      obtain ⟨j, hj, hx'⟩ := hdest
      obtain ⟨z, hz, base, radix, guard, bits, hcap, i', hi', haddr⟩ := E.creation.dcv j hj
      have ct := (E.sys.ct z hz).1 base radix guard bits (by rw [← hcap]) i' hi'
      exact ct (by rw [← haddr, ← hx', hk]; exact ⟨i, hi, rfl⟩)
    · have keep : capA st q (irqSlotA kb i) = capA st s (irqSlotA kb i) := by
        rw [E.creation.E.keep _ hx hsl (fun j hj eq => hdest ⟨j, hj, eq⟩), E.creation.k1 _ hx hsl]
      rw [← hcq, keep]
      exact h i hi _ (capA_eq s (irqSlotA kb i))

/-- **`DelIn` over the grown heap from its parts**: the state-free fields (`fin`, `tyk`, `kl`, `kv`, `s2`) are the start's
(the state block's base is kept); `del`, `ts`, `vcc`, `fu`, `irq` are the creation-end lemmas of this module; the two
fields not proved here, `vty` (`VcTy` at `H'`) and `ty` (`Ty` at the end: `TyK` and the kept `VsR` words), stay explicit. -/
theorem DelIn.ofGrow {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
    {Vc Uq Pt OS' : Set U64} {H' : Heap} {s q : S}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (hksb : L.ksb q = L.ksb s)
    (hdel : DelS ar H' OS' (OSN OS' (L.ksb q)) Vc Uq Pt (L.ksb q)) (hts : TcbSlotsOS H'.tcbs OS')
    (hvty : VcTy st H'.tcbs Cs H'.omega H' H'.frame H'.scs H'.scBits Vc Uq q) (hty : Ty q)
    (hirq : IrqN st (L.ksb q) q) (hvcc : VcCap st Vc OS' q) (hfu : FrUb st Uq OS' q) :
    DelIn st ar H' Cs OS' Vc Uq Pt K Ty q := by
  refine
    { del := hdel
      fin := by rw [hksb]; exact I.fin
      tyk := by rw [hksb]; exact I.tyk
      kl := I.kl
      kv := I.kv
      s2 := I.s2
      ts := hts
      vty := hvty
      ty := hty
      irq := hirq
      vcc := hvcc
      fu := hfu }

/-- **An IPC-buffer slot of a kept TCB keeps its cap** (`VKeepO.cap`): it is no destination (a CNode's slots lie in a CNode object, apart from
the TCB's) and not the source (`BufHold`: it holds `Null` or a frame, the source an `Untyped`). -/
theorem S1aRtIn.sbCap {OS : Set U64} {U0 Ac : Set U64} {s q : S} {ia ie lo hi : Nat}
    {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {H1 H' : Heap} {OS1 : Set U64} {s1 : S}
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    {t : U64} (ht1 : H1 t = some .tcb) (hx : sbWordA t ∈ OS) :
    capA st q (sbWordA t) = capA st s (sbWordA t) := by
  have ht : H t = some .tcb := E.creation.sub t .tcb ht1
  have hfit := E.creation.hp1.fits t .tcb ht1
  have hole := E.creation.hole t .tcb ht1
  simp only [HKind.bits] at hfit hole
  have hv : (sbWordA t).val = t.val + 64 := by
    rw [sbWordA_eq, wa_val, show (64#u64 : U64).val = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hx1 : sbWordA t ∈ OS1 := E.creation.kin _ hx (by omega)
  have hsl : sbWordA t ≠ slot := by
    intro e
    have bc := E.sys.bh (sbWordA t) hx ⟨t, ht, rfl⟩
    rw [e, E.sourceCap] at bc
    rcases bc with h | ⟨ptr, size, rights, x1, x2, x3, x4, h⟩ <;> cases h
  have hdest : ∀ j, j < win.val → sbWordA t ≠ djA dest off j := by
    intro j hj e
    obtain ⟨z, hz, base, radix, guard, bits, hcap, i', hi', haddr⟩ := E.creation.dcv j hj
    have object := (E.sys.cn z hz).1 base radix guard bits hcap
    have fit := E.place.heap.fits base _ object
    have small := E.place.heap.lt64 base _ object
    simp only [HKind.bits] at fit small
    have radix64 : radix.val % 64 = radix.val := Nat.mod_eq_of_lt (by omega)
    rw [radix64] at hi'
    have pow : 2 ^ (radix.val + 5) = 2 ^ radix.val * 32 := by rw [Nat.pow_add] <;> norm_num
    have value : (slotIdx base i').val = base.val + 32 * i'.val := by
      unfold slotIdx
      simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hb : base ≠ t := fun h => by
      rw [h, ht] at object
      cases object
    have d := E.place.heap.disj base _ t .tcb object ht hb
    simp only [HKind.bits] at d
    have eq := congrArg UScalar.val (e.trans haddr)
    rw [value, hv] at eq
    omega
  rw [E.creation.E.keep _ hx1 hsl (fun j hj eq => hdest j hj eq), E.creation.k1 _ hx1 hsl]

end ends

end ST
end R
end W7
end

end Fl4ProofsA64.P1
