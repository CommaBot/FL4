/-
P1 (aarch64, gen 108): **`FrOff` — every non-device frame cap's object lies off the cap slots, the state block and the
nodes** (Architect ruling of 2026-11-29 07:24Z, item 2, first bullet), as MdbLiveC's `SysL` field `fo`.

* **`RegOffK Cs kb lo hi`**: QueueRetype's `RegionOffNodes` at a state-block base `kb` (the state block
  `[kb, kb + 223488)` and every node of `Cs` off `[lo, hi)`); **`regOffK_of`**, **`RegOffK.sub`**.
* **`FrOffP Cs OS kb c`**: a non-device `Frame ptr size …` cap with `size.bits = bits` has `[ptr, ptr + 2^bits)` off
  every slot `[y, y + 32)` of `OS` (all four words) and `RegOffK Cs kb`; **`FrOff st Cs OS kb s := CapInv (FrOffP …)`**.
  l4v `valid_cap`'s frame clause with `pspace_distinct` / `cap_refs_in_kernel_window`, in the A64 slot form.
* It holds of every cap that is not a non-device frame (**`FrOffP.of_nf`**, `.null`, `.zombie`, `.ut`); it shrinks
  with `OS` (**`FrOffP.mono`**); it passes along `(AlikeA ∨ Null) ∧ FE` (**`FrOffP.al`**: MdbFrE's `FE` keeps a
  non-device frame's base and size), so MdbCapI's `cnode.decode.cnode_ciA` carries it through the CNode ops and
  `LoopME.ciM` through the deletion; **`FrOff.ks`** (the base).
* Retype: **`newCapA_frame_z`** (a new frame's base is the creation base, its size the type's `zA`),
  **`capw_off_hole`** / **`OSOK.off8`** (every `OS` slot lies off an 8-aligned interval of a heap hole, by its first and
  last word: QueueSlotTy's `OSOK.off_hole` argument at both words).

No named premise; new definitions and theorems only.
-/
import Fl4ProofsA64.P1.MdbCtOff
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Sg : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-! ## The fact -/

/-- **The state block and the nodes off `[lo, hi)`** at the state-block base `kb` (module docstring). -/
def RegOffK (Cs : Set U64) (kb : U64) (lo hi : Nat) : Prop :=
  (∀ c ∈ Cs, kb.val + 223488 + c.val * 4288 + 4288 ≤ lo ∨ hi ≤ kb.val + 223488 + c.val * 4288) ∧
    (kb.val + 223488 ≤ lo ∨ hi ≤ kb.val)

theorem regOffK_of {s : S} {lo hi : Nat} (h : RegionOffNodes st Cs s lo hi) : RegOffK Cs (L.ksb s) lo hi := by
  unfold RegionOffNodes LawfulStore.nodeBase at h; exact ⟨h.1, h.2.imp_left fun g => by omega⟩

theorem RegOffK.sub {kb : U64} {lo hi lo' hi' : Nat} (h : RegOffK Cs kb lo hi) (h1 : lo ≤ lo') (h2 : hi' ≤ hi) :
    RegOffK Cs kb lo' hi' :=
  ⟨fun c hc => (h.1 c hc).imp (fun g => by omega) (fun g => by omega), h.2.imp (fun g => by omega) (fun g => by omega)⟩

/-- **A non-device frame cap's object is off the `OS` slots, the state block and the nodes** (module docstring). -/
def FrOffP (Cs OS : Set U64) (kb : U64) (c : capability.Cap) : Prop :=
  ∀ ptr size rights x1 x2 x3 x4, c = .Frame ptr size rights false x1 x2 x3 x4 → ∀ bits : U64, size.bits = ok bits →
    (∀ y ∈ OS, y.val + 32 ≤ ptr.val ∨ ptr.val + 2 ^ bits.val ≤ y.val) ∧
      RegOffK Cs kb ptr.val (ptr.val + 2 ^ bits.val)

/-- **Every `OS` slot's cap is `FrOffP`** (MdbLiveC's `SysL.fo` at `kb = ksb s`). -/
def FrOff (st : machine.Store S) [L : LawfulStore st] (Cs OS : Set U64) (kb : U64) (s : S) : Prop :=
  CapInv st (FrOffP Cs OS kb) OS s

theorem FrOffP.of_nf {kb : U64} {c : capability.Cap}
    (h : ∀ ptr size rights x1 x2 x3 x4, c ≠ .Frame ptr size rights false x1 x2 x3 x4) : FrOffP Cs OS kb c :=
  fun ptr size rights x1 x2 x3 x4 e => absurd e (h ptr size rights x1 x2 x3 x4)

theorem FrOffP.null (Cs OS : Set U64) (kb : U64) : FrOffP Cs OS kb .Null :=
  FrOffP.of_nf fun _ _ _ _ _ _ _ h => by cases h

theorem FrOffP.zombie (Cs OS : Set U64) (kb : U64) (p t n : U64) : FrOffP Cs OS kb (.Zombie p t n) :=
  FrOffP.of_nf fun _ _ _ _ _ _ _ h => by cases h

theorem FrOffP.ut (Cs OS : Set U64) (kb : U64) (p b i : U64) (e : Bool) : FrOffP Cs OS kb (.Untyped p b i e) :=
  FrOffP.of_nf fun _ _ _ _ _ _ _ h => by cases h

theorem FrOffP.mono {OS' : Set U64} {kb : U64} {c : capability.Cap} (hs : ∀ x ∈ OS', x ∈ OS)
    (h : FrOffP Cs OS kb c) : FrOffP Cs OS' kb c := fun ptr size rights x1 x2 x3 x4 e bits hb =>
  ⟨fun y hy => (h ptr size rights x1 x2 x3 x4 e bits hb).1 y (hs y hy), (h ptr size rights x1 x2 x3 x4 e bits hb).2⟩

/-- **`FrOffP` along `(AlikeA ∨ Null) ∧ FE`** (`FE` keeps a non-device frame's base and size). -/
theorem FrOffP.al {kb : U64} {d c : capability.Cap} (_ : AlikeA d c ∨ d = .Null) (hf : FE d c)
    (h : FrOffP Cs OS kb c) : FrOffP Cs OS kb d := fun ptr size rights x1 x2 x3 x4 hd bits hb => by
  obtain ⟨r, y1, y2, y3, y4, e⟩ := hf.1 ptr size rights false x1 x2 x3 x4 hd
  exact h ptr size r y1 y2 y3 y4 e bits hb

theorem FrOff.ks {kb kb' : U64} {s : S} (e : kb' = kb) (h : FrOff st Cs OS kb s) : FrOff st Cs OS kb' s := e ▸ h

/-! ## Retype -/

/-- **A new frame cap of `newCapA`**: its base is the creation base, its size the type's `zA`. -/
theorem newCapA_frame_z {n : Nat} (hn : n < 15) {base us ptr rights x3 x4 bits : U64} {size : capability.FrameSize}
    {dev x1 x2 : Bool} (h : newCapA n base us dev = .Frame ptr size rights false x1 x2 x3 x4)
    (hb : size.bits = ok bits) : ptr = base ∧ bits = zA n us := by
  interval_cases n <;> simp [newCapA] at h <;> obtain ⟨rfl, rfl, -⟩ := h <;>
    exact ⟨rfl, by simp only [capability.FrameSize.bits] at hb; rw [← okinj hb]; simp [zA]⟩

/-- **A cap-slot word lies off a hole of the heap** (QueueSlotTy's `OSOK.off_hole` argument). -/
theorem capw_off_hole (hH : HeapOK H) {lo hi : Nat}
    (hole : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ lo ∨ hi ≤ q.val) {b : U64}
    (hb : W7.CapW H.tcbs H.omega Sg b) : ¬ (lo ≤ b.val ∧ b.val < hi) := by
  intro hin
  rcases hb with ⟨t, ht, K, hK, e⟩ | ⟨⟨-, q, k, hq, -, h1, h2⟩, -⟩
  · have ht' : H t = some .tcb := ht
    have hf := hH.fits t _ ht'
    have hh := hole t _ ht'
    have h4 : (2 : Nat) ^ HKind.tcb.bits = 4096 := rfl
    rw [h4] at hf hh
    have ev : b.val = t.val + K.val := by
      rw [e]; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
    omega
  · have := hole q k hq; omega

/-- **Every `OS` slot lies off an 8-aligned interval of a heap hole** of at least 32 bytes (its first and last
words off the hole). -/
theorem OSOK.off8 (hH : HeapOK H) (hO : OSOK H.tcbs H.omega Sg OS) {lo hi : Nat}
    (hole : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ lo ∨ hi ≤ q.val) {a n : Nat} (ha : a % 8 = 0)
    (hla : lo ≤ a) (han : a + n ≤ hi) (hn : 32 ≤ n) : ∀ x ∈ OS, x.val + 32 ≤ a ∨ a + n ≤ x.val := by
  intro x hx
  have h0 := capw_off_hole hH hole (hO.cw0 hx)
  have h24 := capw_off_hole hH hole (hO.cw hx (k := 24#u64) (by simp) (by simp))
  have hf := hO.fit x hx
  have ha8 : x.val % 8 = 0 := (hO.slot x hx).1
  have e24 : (wa x 24#u64).val = x.val + 24 := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  rw [e24] at h24
  omega

end ST
end R
end W7

end

end Fl4ProofsA64.P1
