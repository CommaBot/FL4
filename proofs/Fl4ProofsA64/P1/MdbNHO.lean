/-
P1 (aarch64, gen 63): **the VZ deletion tops' `hFw` (MdbUZD, gen 63 form) discharged from carried facts, the live
frames as heap objects, and the non-vacuity check** (closes gen 62's `UserW.free` vacuity).

* **`FrameOK H OS s`** (l4v `valid_cap` of a frame cap: `typ_at (AArch (ADataPage …))`, the frame a kheap object):
  every non-device `Frame ptr size …` cap of `OS` names an `.other` heap object of the frame's size (`FrObj`).
  Boot `FrameOK.empty`; **retype**: `LoopV.fr` (after the retype loop: the source keeps an `Untyped` cap, a new slot
  holds `newCapA` — a frame only for types 7 / 9 / 10, an `.other` object of `newKind`'s size in the grown heap —
  and every other slot keeps its cap) and the top **`untyped.retype.fr`** (gen 62's `untyped.retype.stZ` hypotheses,
  the grown heap containing the old one and each new object of its `newKind`). Deletion keeps it (a slot is only
  emptied, or receives a `Zombie`); not carried through the loops here.
* **`UbFr OS Ub s`**: every word of the ghost user-frame set `Ub` lies in a live non-device frame of `OS` (QueueVcTy's
  intended `Ub`: "the words of the live non-device frames"; `VcTy.buf` puts every run frame — the frame of the
  thread's `SLOT_BUFFER` cap — in `Ub`). **`UbFr.omega`**: with `FrameOK` and `HeapOK`, `Ub ⊆ Ω \ Sg` at the heap's
  sets (the Architect's ruling of 06:45Z).
* **`HW.off`**: at the heap's sets every `HW` word is `NodeOffA` — TCB / `Ω` / `Sg` / SC / endpoint words by
  `ValidUntypedA` (MdbFw's `tcbw_off`, `omegaw_off`, `epw_off`, `heapw_off`), node and state-block words by `KsOffA`,
  VCPU words (in `Ω` by `VcTy.obj`) and `Ub` words (in `Ω` by `UbFr.omega`). So the VZ tops' `hFw` follows from the
  carried bundle: **`hFw_of`**.
* **Non-vacuity, `hFw_nonvac`**: in any state with the carried facts and a RAM untyped `Untyped p b i false` with an
  aligned free word (`p + i ≤ w`, `w + 8 ≤ p + 2^b`, so `i < 2^b`: nonzero free space), the gen-63 `hFw` holds, while
  gen 61's form (every `Cur0W` word `NodeOffA`) fails at that word (MdbFw's `UserW.free`). No other VZ-top premise
  mentions the RAM free parts.

No named premise; new definitions and theorems only (case hypotheses of `untyped.retype.fr`: `untyped.retype.stZ`'s,
`hHH'` / `hHn` on the grown heap; gen 70: `hHn` only for a non-device retype — device frames are not ghost-heap
objects, Architect ruling of 2026-11-28 11:32Z).
-/
import Fl4ProofsA64.P1.MdbFw
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs Sg : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64}

/-! ## Live frames as heap objects -/

/-- **(E0.2) A frame range `[ptr, ptr + 2^bits)` lies in a heap `.other` object** `b` of size `2^k` (containment: a
subframe lies in its source frame's object), at an offset that is a multiple of its own size. `@[irreducible]`: read
only through the accessors below (`FrAt.ofObj`, `mono`, `obj`, `fits`, `al`, `lt64`, `word`, `frBw`, `disjK`, `off`,
`ne_zero`, `win`). -/
@[irreducible] def FrAt (H : Heap) (ptr bits : U64) : Prop :=
  ∃ b k, H b = some (.other k) ∧ b.val ≤ ptr.val ∧ ptr.val + 2 ^ bits.val ≤ b.val + 2 ^ k ∧
    (ptr.val - b.val) % 2 ^ bits.val = 0

theorem FrAt.def {H : Heap} {ptr bits : U64} : FrAt H ptr bits ↔
    ∃ b k, H b = some (.other k) ∧ b.val ≤ ptr.val ∧ ptr.val + 2 ^ bits.val ≤ b.val + 2 ^ k ∧
      (ptr.val - b.val) % 2 ^ bits.val = 0 := by
  unfold FrAt; exact Iff.rfl

/-- Producer: an exact `.other` object of the frame's size at its base. -/
theorem FrAt.ofObj {H : Heap} {ptr bits : U64} (h : H ptr = some (.other bits.val)) : FrAt H ptr bits :=
  FrAt.def.2 ⟨ptr, bits.val, h, le_rfl, le_rfl, by simp⟩

/-- The heap grows (every object kept). -/
theorem FrAt.mono {H H' : Heap} {ptr bits : U64} (hg : ∀ q k, H q = some k → H' q = some k) (h : FrAt H ptr bits) :
    FrAt H' ptr bits := by
  obtain ⟨b, k, hb, h1, h2, h3⟩ := FrAt.def.1 h
  exact FrAt.def.2 ⟨b, k, hg _ _ hb, h1, h2, h3⟩

/-- The frame range lies in an `.other` object `b` of size `2^k`. -/
theorem FrAt.obj {H : Heap} {ptr bits : U64} (h : FrAt H ptr bits) :
    ∃ b k, H b = some (.other k) ∧ bits.val ≤ k ∧ b.val ≤ ptr.val ∧ ptr.val + 2 ^ bits.val ≤ b.val + 2 ^ k := by
  obtain ⟨b, k, hb, h1, h2, -⟩ := FrAt.def.1 h
  refine ⟨b, k, hb, ?_, h1, h2⟩
  have h3 : 2 ^ bits.val ≤ 2 ^ k := by omega
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h3

theorem FrAt.fits {H : Heap} {ptr bits : U64} (hH : HeapOK H) (h : FrAt H ptr bits) : ptr.val + 2 ^ bits.val ≤ 2 ^ 64 := by
  obtain ⟨b, k, hb, h1, h2, -⟩ := FrAt.def.1 h
  have := hH.fits b _ hb
  simp only [HKind.bits] at this
  omega

theorem FrAt.al {H : Heap} {ptr bits : U64} (hH : HeapOK H) (h : FrAt H ptr bits) : ptr.val % 2 ^ bits.val = 0 := by
  obtain ⟨b, k, hb, h1, h2, ho⟩ := FrAt.def.1 h
  have hbk : bits.val ≤ k := by
    have h3 : 2 ^ bits.val ≤ 2 ^ k := by omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h3
  have hal := hH.align b _ hb
  simp only [HKind.bits] at hal
  have hd : 2 ^ bits.val ∣ 2 ^ k := Nat.pow_dvd_pow 2 hbk
  have h5 : b.val % 2 ^ bits.val = 0 := Nat.mod_eq_zero_of_dvd (hd.trans (Nat.dvd_of_mod_eq_zero hal))
  have e : ptr.val = b.val + (ptr.val - b.val) := by omega
  calc ptr.val % 2 ^ bits.val = (b.val + (ptr.val - b.val)) % 2 ^ bits.val := by rw [← e]
    _ = ((b.val % 2 ^ bits.val) + ((ptr.val - b.val) % 2 ^ bits.val)) % 2 ^ bits.val := Nat.add_mod _ _ _
    _ = 0 := by rw [h5, ho]; simp

theorem FrAt.lt64 {H : Heap} {ptr bits : U64} (hH : HeapOK H) (h : FrAt H ptr bits) : bits.val < 64 := by
  obtain ⟨b, k, hb, hbk, -⟩ := h.obj
  have := hH.lt64 b _ hb
  simp only [HKind.bits] at this
  omega

/-- **An aligned word of the frame range is a word of `Ω \ Sg`** (`HeapOK.disj`). -/
theorem FrAt.word {H : Heap} {ptr bits : U64} (hH : HeapOK H) (h : FrAt H ptr bits) {w : U64} (ha : Aligned w)
    (hin : ptr.val ≤ w.val ∧ w.val < ptr.val + 2 ^ bits.val) : w ∈ H.omega ∧ w ∉ H.frame := by
  obtain ⟨b, k, hp, h1, h2, -⟩ := FrAt.def.1 h
  refine ⟨⟨ha, b, _, hp, Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)), by omega, by simp only [HKind.bits]; omega⟩, ?_⟩
  rintro ⟨-, q, k', hq, hk', q1, q2⟩
  have hne : q ≠ b := by
    rintro rfl
    rw [hp] at hq
    cases hq
    rcases hk' with e' | ⟨z, e'⟩ | ⟨e', -⟩ <;> cases e'
  rcases hH.disj q k' b _ hq hp hne with g | g
  · omega
  · have g' : b.val + 2 ^ k ≤ q.val := g
    omega

/-- The frame range as an `FrBw`-style object triple. -/
theorem FrAt.frBw {H : Heap} {ptr bits : U64} (h : FrAt H ptr bits) (h12 : 12 ≤ bits.val) {w : U64}
    (hin : ptr.val ≤ w.val ∧ w.val < ptr.val + 2 ^ bits.val) :
    ∃ q z, H q = some (.other z) ∧ 12 ≤ z ∧ q.val ≤ w.val ∧ w.val < q.val + 2 ^ z := by
  obtain ⟨b, k, hb, hbk, h1, h2⟩ := h.obj
  exact ⟨b, k, hb, by omega, by omega, by omega⟩

/-- A heap object that is not an `.other` object is disjoint from the frame range. -/
theorem FrAt.disjK {H : Heap} {ptr bits : U64} (hH : HeapOK H) (h : FrAt H ptr bits) {q : U64} {k : HKind}
    (hk : H q = some k) (hn : ∀ z, k ≠ .other z) :
    q.val + 2 ^ k.bits ≤ ptr.val ∨ ptr.val + 2 ^ bits.val ≤ q.val := by
  obtain ⟨b, kb, hb, h1, h2, -⟩ := FrAt.def.1 h
  have e : q ≠ b := by
    rintro rfl
    rw [hb] at hk
    exact hn _ (Option.some.inj hk).symm
  have g := hH.disj q k b _ hk hb e
  rw [show (HKind.other kb).bits = kb from rfl] at g
  omega

/-- The frame range is off a non-`.other` heap object, as a word statement (`frameWord_offA`). -/
theorem FrAt.off {H : Heap} {ptr bits : U64} (hH : HeapOK H) (h : FrAt H ptr bits) {q : U64} {kd : HKind}
    (hq : H q = some kd) (hne : ∀ z, kd ≠ .other z) {b : U64} (h1 : ptr.val ≤ b.val)
    (h2 : b.val < ptr.val + 2 ^ bits.val) : b.val < q.val ∨ q.val + 2 ^ kd.bits ≤ b.val := by
  have := FrAt.disjK hH h hq hne
  omega

/-- A frame cap's base is not `0` when the heap has no object at `0`. -/
theorem FrAt.ne_zero {H : Heap} {ptr bits : U64} (h0 : H 0#u64 = none) (h : FrAt H ptr bits) : ptr ≠ 0#u64 := by
  intro e
  subst e
  obtain ⟨b, k, hb, h1, -, -⟩ := FrAt.def.1 h
  have : b = 0#u64 := UScalar.eq_of_val_eq (by have : (0#u64 : U64).val = 0 := rfl; omega)
  rw [this, h0] at hb
  cases hb

/-- A heap window `[lo, hi)` of every object holds the frame range. -/
theorem FrAt.win {H : Heap} {ptr bits : U64} {lo hi : Nat}
    (hw : ∀ p k, H p = some k → lo ≤ p.val ∧ p.val + 2 ^ k.bits ≤ hi) (h : FrAt H ptr bits) :
    lo ≤ ptr.val ∧ ptr.val + 2 ^ bits.val ≤ hi := by
  obtain ⟨b, k, hb, h1, h2, -⟩ := FrAt.def.1 h
  have := hw b _ hb
  simp only [HKind.bits] at this
  omega

/-- A frame of size `size` at `ptr` lies in a heap object (`FrAt`). -/
def FrObj (H : Heap) (ptr : U64) (size : capability.FrameSize) : Prop :=
  ∀ bits, size.bits = ok bits → FrAt H ptr bits

/-- **Every live non-device frame cap names a heap object of its size** (module docstring). -/
def FrameOK (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS : Set U64) (s : S) : Prop :=
  ∀ y ∈ OS, ∀ ptr size rights x1 x2 x3 x4, capA st s y = .Frame ptr size rights false x1 x2 x3 x4 → FrObj H ptr size

/-- **Boot**: null `OS` slots. -/
theorem FrameOK.empty {s : S} (h : ∀ x ∈ OS, capA st s x = .Null) : FrameOK st H OS s :=
  fun y hy _ _ _ _ _ _ _ hc => by rw [h y hy] at hc; cases hc

/-- `newCapA` makes a non-device frame only for types 7 / 9 / 10, at its base, of `newKind`'s size. -/
theorem newCapA_frame {n : Nat} (hn : n < 15) {base us ptr rights x3 x4 : U64} {size : capability.FrameSize}
    {dev x1 x2 : Bool} (h : newCapA n base us dev = .Frame ptr size rights false x1 x2 x3 x4) :
    ptr = base ∧ ∀ bits, size.bits = ok bits → newKind n us.val = some (.other bits.val) := by
  interval_cases n <;> simp [newCapA] at h <;> obtain ⟨rfl, rfl, -⟩ := h <;>
    exact ⟨rfl, fun bits hb => by
      simp only [capability.FrameSize.bits] at hb
      rw [← okinj hb]
      first | (simp [newKind]; done) | (simp [newKind]; rfl) | (unfold newKind; simp; rfl)⟩

/-- (gen 70) `newCapA` makes a non-device frame only for a non-device retype. -/
theorem newCapA_frame_dev {n : Nat} (hn : n < 15) {base us ptr rights x3 x4 : U64} {size : capability.FrameSize}
    {dev x1 x2 : Bool} (h : newCapA n base us dev = .Frame ptr size rights false x1 x2 x3 x4) : dev = false := by
  cases dev
  · rfl
  · interval_cases n <;> simp [newCapA] at h

/-- **`FrameOK` after the retype loop** (module docstring; gen 70: the new objects in `H'` asked only for a
non-device retype, a device retype making no non-device frame). -/
theorem LoopV.fr {H' : Heap} {s sf : S} (hF : FrameOK st H OS s) (hHH' : ∀ q k, H q = some k → H' q = some k)
    {src p sb : U64} {dev : Bool} {F w : Nat} {dslot : Nat → U64} {nt : Nat} (hn : nt < 15) {base z us : U64}
    {device : Bool} (hHn : device = false → ∀ j, j < w → ∀ k, newKind nt us.val = some k → H' (bjA base z j) = some k)
    (h : LoopV st OS s src p sb dev F dslot (fun j => newCapA nt (bjA base z j) us device) sf w) :
    FrameOK st H' OS sf := by
  obtain ⟨⟨G, -, -, -, hold, ⟨nfi, hsf⟩, hnew⟩, -⟩ := h
  intro y hy ptr size rights x1 x2 x3 x4 hc bits hb
  by_cases ys : y = src
  · rw [ys, hsf] at hc; cases hc
  by_cases hyd : ∃ j, j < w ∧ y = dslot j
  · obtain ⟨j, hj, rfl⟩ := hyd
    rw [hnew j hj] at hc
    try beta_reduce at hc
    obtain ⟨e, hk⟩ := newCapA_frame hn hc
    rw [e]; exact FrAt.ofObj (hHn (newCapA_frame_dev hn hc) j hj _ (hk bits hb))
  · rw [hold y hy ys fun j hj e => hyd ⟨j, hj, e⟩] at hc
    exact FrAt.mono hHH' (hF y hy ptr size rights x1 x2 x3 x4 hc bits hb)

section arch
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 1000000 in
/-- **Retype (no reset) carries `FrameOK` into the grown heap** (module docstring; `untyped.retype.stZ`'s case
hypotheses, the grown heap `H'` containing `H` and each new object with its `newKind`). -/
theorem untyped.retype.fr (hA : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) {s : S} {H' : Heap} {Cs : Set U64} (hSt : StZ st H Cs OS s)
    (hF : FrameOK st H OS s) (hHH' : ∀ q k, H q = some k → H' q = some k) (a : A)
    {src p sb fi : U64} {dev : Bool} (hsrc : src ∈ OS) (hcs : capA st s src = .Untyped p sb fi dev)
    (nt us dcn off len base : U64) (device : Bool) (hdv : device = dev) (hn : nt.val < 15)
    (hz : (zA nt.val us).val < 64) (hdev : dev = true → nt.val ≠ 1 ∧ nt.val ≠ 12 ∧ nt.val ≠ 14)
    (hal : base.val % 8 = 0)
    (hfi : fi.val < 2 ^ sb.val) (hA0 : p.val + fi.val ≤ base.val)
    (hAw : base.val + len.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hHn : dev = false →
      ∀ j, j < len.val → ∀ k, newKind nt.val us.val = some k → H' (bjA base (zA nt.val us) j) = some k)
    (h0 : 0#u64 ∈ Cs) (hN0 : NodePlaced st H.tcbs s 0#u64)
    (hnC : ¬ W7.CapW H.tcbs H.omega Sg (nwA st s))
    (hhd0 : L.mem s (nwA st s) = 0#u64 ∨ H (L.mem s (nwA st s)) = some .tcb)
    (hdO : ∀ j, j < len.val → djA dcn off j ∈ OS)
    (hdn : ∀ j, j < len.val → capA st s (djA dcn off j) = .Null)
    (hdc : ∀ j, j < len.val → obj.sext48 (djA dcn off j) = ok (djA dcn off j))
    (hinj : ∀ j l, j < len.val → l < len.val → djA dcn off j = djA dcn off l → j = l)
    (hcan : ∀ j, j < len.val → CapRt.Canonical (bjA base (zA nt.val us) j)) (hus : us.val < 64) :
    untyped.retype st ar s a src false base nt us dcn off len device ⦃ r => FrameOK st H' OS r.2.1 ⦄ := by
  obtain ⟨hSA, -, hK⟩ := hSt
  have hnA := nodeAt_aligned hN0 (by rw [debug_val]; omega) (by rw [debug_val])
  have hnF := KsOffA.node hK h0 hN0 (by rw [debug_val]; omega)
  obtain ⟨hS, -, hV, hUZ, -⟩ := id hSA
  obtain ⟨G, par, hM, -, -, hN, -, hTr, hU⟩ := id hS
  have hT : TreeA st OS G par s := ⟨hM, hTr, hU⟩
  cases dev
  · exact WP.spec_mono (untyped.retype.lvR hA hH hO hT hN hV hUZ a hsrc hcs nt us dcn off len base device hdv hn hz
      hal hfi hA0 hAw hnA hnC hnF hhd0 hdO hdn hdc hinj hcan hus) fun r ⟨_, hLV, _⟩ =>
        LoopV.fr hF hHH' hn (fun hd => hHn (hdv.symm.trans hd)) hLV
  · exact WP.spec_mono (untyped.retype.lvD hH hO hT hN hV hUZ a hsrc hcs nt us dcn off len base device hdv hn hz
      (hdev rfl) hfi hA0 hAw hnF hdO hdn hdc hinj hcan hus) fun r ⟨_, hLV, _⟩ =>
        LoopV.fr hF hHH' hn (fun hd => hHn (hdv.symm.trans hd)) hLV

end arch

/-! ## The user-frame words as heap words -/

/-- **Every `Ub` word lies in a live non-device frame of `OS`** (module docstring). -/
def UbFr (st : machine.Store S) [L : LawfulStore st] (OS Ub : Set U64) (s : S) : Prop :=
  ∀ b ∈ Ub, ∃ y ∈ OS, ∃ ptr size rights x1 x2 x3 x4 bits,
    capA st s y = .Frame ptr size rights false x1 x2 x3 x4 ∧ size.bits = ok bits ∧
    ptr.val ≤ b.val ∧ b.val < ptr.val + 2 ^ bits.val

/-- **`Ub ⊆ Ω \ Sg` at the heap's sets** (module docstring). -/
theorem UbFr.omega (hH : HeapOK H) {s : S} (hF : FrameOK st H OS s) (hU : UbFr st OS Ub s)
    (hal : ∀ b ∈ Ub, Aligned b) : ∀ b ∈ Ub, b ∈ H.omega ∧ b ∉ H.frame := by
  intro b hb
  obtain ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, hbits, h1, h2⟩ := hU b hb
  exact FrAt.word hH (hF y hy ptr size rights x1 x2 x3 x4 hc bits hbits) (hal b hb) ⟨h1, h2⟩

/-! ## `hFw` discharged, and the non-vacuity check -/

/-- **Every `HW` word is off every RAM free part, at the heap's sets** (module docstring). -/
theorem HW.off (hH : HeapOK H) {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s : S}
    (hV : ValidUntypedA st H OS s) (hK : KsOffA st Cs OS s) (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R)
    (hVc : ∀ b, VcW Vc b → b ∈ H.omega) (hUb : ∀ b ∈ Ub, b ∈ H.omega) :
    ∀ b, HW st H.tcbs Cs H.omega H.frame H.scs H.scBits H Vc Ub (L.ksb s) b → NodeOffA st OS s b := by
  intro w hw
  rcases hw with ⟨y, hy, K, hK', rfl⟩ | ⟨c, hc, o, ho, s1, e1, rfl⟩ | ⟨o, ho, rfl⟩ | hΩ | hS | ⟨c, hc, h1, h2⟩ |
    ⟨e, he, he'⟩ | hv | hu
  · exact tcbw_off hH hV hy hK'
  · rw [nodeAt_of_ksb e1]; exact KsOffA.node hK hc (q.nodes c hc) ho
  · exact KsOffA.ks hK q ho
  · exact omegaw_off hV hΩ
  · exact omegaw_off hV (Heap.frame_omega hS)
  · obtain ⟨z, hz⟩ := hc
    have e : H.scBits c = z := by simp [Heap.scBits, hz]
    rw [e] at h2
    exact heapw_off hV hz h1 (by simpa [HKind.bits] using h2)
  · have hk4 : ∀ k : HKind, (k = .ep ∨ k = .ntfn) → 4 ≤ k.bits := fun k hk => by
      rcases hk with rfl | rfl <;> simp [HKind.bits]
    rcases he with h | h <;> rcases he' with rfl | rfl
    · exact (epw_off hH hV h (hk4 _ (Or.inl rfl))).1
    · exact (epw_off hH hV h (hk4 _ (Or.inl rfl))).2
    · exact (epw_off hH hV h (hk4 _ (Or.inr rfl))).1
    · exact (epw_off hH hV h (hk4 _ (Or.inr rfl))).2
  · exact omegaw_off hV (hVc _ hv)
  · exact omegaw_off hV (hUb _ hu)

variable {Rp Nt Ac : Set U64}

/-- **The VZ tops' `hFw` from the carried facts** (module docstring): `ValidUntypedA`, `KsOffA`, `FrameOK` and
`UbFr` at the deletion's start, which is a `JV` state at the heap's sets. -/
theorem hFw_of (hH : HeapOK H) {s0 s : S}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s)
    (hV : ValidUntypedA st H OS s) (hK : KsOffA st Cs OS s) (hF : FrameOK st H OS s) (hU : UbFr st OS Ub s) :
    ∀ b, HW st H.tcbs Cs H.omega H.frame H.scs H.scBits H Vc Ub (L.ksb s) b → NodeOffA st OS s b := by
  obtain ⟨Ac', hb⟩ := h.1.parts
  exact HW.off hH hV hK hb.1.choose_spec.choose_spec (fun b hv => (VcTy.w h.2 hv).2.1)
    fun b hu => (UbFr.omega hH hF hU (fun b' hb' => (h.2.usr b' hb').out.1) b hu).1

/-- **Non-vacuity** (module docstring): with a RAM untyped holding an aligned free word, the gen-63 `hFw` holds and
gen 61's cumulative-frame form fails. -/
theorem hFw_nonvac (hH : HeapOK H) {s0 s : S}
    (h : JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0 s)
    (hV : ValidUntypedA st H OS s) (hK : KsOffA st Cs OS s) (hF : FrameOK st H OS s) (hU : UbFr st OS Ub s)
    {u p b i : U64} (hu : u ∈ OS) (hc : capA st s u = .Untyped p b i false) {w : U64} (ha : Aligned w)
    (h1 : p.val + i.val ≤ w.val) (h2 : w.val + 8 ≤ p.val + 2 ^ b.val) :
    i.val < 2 ^ b.val ∧
      (∀ b', HW st H.tcbs Cs H.omega H.frame H.scs H.scBits H Vc Ub (L.ksb s) b' → NodeOffA st OS s b') ∧
      ¬ ∀ b', Cur0W st H.tcbs Cs H.omega H H.frame H.scs H.scBits s0 b' → NodeOffA st OS s b' := by
  obtain ⟨hUw, hn⟩ := UserW.free hV hK h.ksb hu hc ha h1 h2
  exact ⟨by omega, hFw_of hH h hV hK hF hU, fun hc0 => hn (hc0 w (Or.inr (Or.inr (Or.inr hUw))))⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
