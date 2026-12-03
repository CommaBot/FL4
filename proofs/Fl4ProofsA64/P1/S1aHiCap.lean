/-
P1 (aarch64, A64-S1A gen 38, Architect ruling for gen 38 item 2): **R3's `HighVSpace` cap-source class** — `HiCap511`
through `ArmQIAt`'s cap-source clause (a64's `CapSrcClosed`, MdbPtCapA), and the frame lemmas that reduce `HiCap511`
at an arm's end to its roots' `+ 4088` words.

* **`RngKeyA.hv`**, **`ptrA_hv`**, **`al_hv`** (a `HighVSpace` cap's `AlikeA` partner is a `HighVSpace` cap with the
  same root; MdbPtCapA's `al_pt` shape).
* **`HvRt st OS s0`**: the roots of the `HighVSpace` caps of `OS` at `s0`.
* (gen 39) **`HvRootP.closed`**: any class reading only a `HighVSpace` cap's root is a `CapSrcClosed` instance.
* **`HiCap511P Rt s0 c`**: if `c` is a `HighVSpace` cap, its root lies in `Rt` and has a table descriptor at entry 511
  at `s0`. **`HiCap511P.closed`**: a `CapSrcClosed` instance with the seven existing fields (`Null`, `Zombie`,
  `Untyped`, `IrqHandler` are no `HighVSpace` caps; `der` keeps the root by `al_hv`; `sub` makes a frame; `remap`
  keeps the root by `CapMeta`'s `HighVSpace` case). No field added to `CapSrcClosed`, no `CapMeta` case added.
* **`HiCap511.capP`**: `HiCap511` at `s0` is `CapInv (HiCap511P (HvRt OS s0) s0)` at `s0`; **`ArmQIAt.hiCapP`**: an
  `ArmQIAt` step carries it to the end (`ArmQIAt.capInv`).
* **`HiCap511.ofRt`** (the frame): the class at the end and every root of `Rt` keeping its `+ 4088` word's low two
  bits give `HiCap511` at the end.
* **`HiCap511.ofArmVsK`** (the non-VSpace non-deleting arms' frame lemma): an `ArmQIAt` step whose memory is an
  `ArmVsK` step keeps `HiCap511`, at any placement `(Ub, Pt')` of the decode's state whose tables contain the roots
  (`HvRt OS s0 ⊆ Pt'`).

Gen 39: Architect ruling L1's `HvPt` (S1aHvPt) gives `HvRt OS s0 ⊆ Pt` (`HvPt.rt`) at S1A's own placement.

Not here (gen 39 plan, handoff gen 38): the root placement `VrOK … (Pt ∪ HvRt OS s0)` at S1A's state (finding L1:
S1A's `Pt` holds the page tables, `NewPt` is type 11 only, so an unassigned `HighVSpace` root's `+ 4088` word is no
placed `VsR` word and `ArmVsK` says nothing about it), the per-arm `ArmVsK` / deletion / VSpace exports, the
Retype `KTab` init, and `HiCap511` in `S1aStep`'s post.

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.S1aDevFr
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

theorem RngKeyA.hv (p : U64) (m : Bool) (a : U64) : RngKeyA (.HighVSpace p m a) := by
  have h := physA_eq (.HighVSpace p m a)
  simp only [objects.cap_is_physical] at h
  exact ⟨(okinj h).symm, rfl, rfl⟩

theorem ptrA_hv (p : U64) (m : Bool) (a : U64) : ptrA (.HighVSpace p m a) = p := by
  have h := ptrA_eq (.HighVSpace p m a)
  simp only [capability.Cap.ptr] at h
  exact (okinj h).symm

/-- **A `HighVSpace` cap's `AlikeA` partner is a `HighVSpace` cap with the same root.** -/
theorem al_hv {p : U64} {m : Bool} {a : U64} {c : capability.Cap} (ha : AlikeA (.HighVSpace p m a) c) :
    ∃ m' a', c = .HighVSpace p m' a' := by
  obtain ⟨hcl, hkd⟩ := ha.2 (ha.1.1 (RngKeyA.hv p m a))
  cases c
  all_goals (try (exfalso; simp [kindA] at hkd; done))
  rename_i p' m' a'
  have hp := ptrA_of_cls hcl
  rw [ptrA_hv, ptrA_hv] at hp
  exact ⟨m', a', by rw [hp]⟩

variable (st) in
/-- **The roots of the `HighVSpace` caps of `OS` at `s0`.** -/
def HvRt (OS : Set U64) (s0 : S) : Set U64 := {p | ∃ y ∈ OS, ∃ m a, capA st s0 y = .HighVSpace p m a}

variable (st) in
/-- **R3's `HighVSpace` cap class** (module docstring): a `HighVSpace` cap's root lies in `Rt` and has a table
descriptor at entry 511 at `s0`. -/
def HiCap511P (Rt : Set U64) (s0 : S) (c : capability.Cap) : Prop :=
  ∀ p m a, c = .HighVSpace p m a → p ∈ Rt ∧ (L.mem s0 (wa p 4088#u64) &&& 3#u64) = 3#u64

/-- (gen 39) **A class reading only a `HighVSpace` cap's root is closed** (a64's `CapSrcClosed`, the seven existing
fields; `HiCap511P.closed` and S1aHvPt's `HvPt` are its instances). -/
theorem HvRootP.closed (R : U64 → Prop) :
    CapSrcClosed (fun c : capability.Cap => ∀ p m a, c = .HighVSpace p m a → R p) where
  null := fun _ _ _ e => by cases e
  zombie := fun _ _ _ _ _ _ e => by cases e
  ut := fun _ _ _ _ _ _ _ e => by cases e
  irq := fun _ _ _ _ e => by cases e
  der := by
    intro d c ha _ h p m a hd
    subst hd
    rcases ha with ha | e
    · obtain ⟨m', a', hc⟩ := al_hv ha
      exact h p m' a' hc
    · cases e
  sub := fun _ _ _ _ _ _ _ e => by cases e
  remap := by
    intro d c hm h p m a hd
    subst hd
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, h1⟩ | ⟨_, _, _, _, _, _, _, -, h1⟩ |
      ⟨_, _, _, _, _, -, h1⟩ | ⟨p0, m0, a0, _, _, hc, h1⟩ | ⟨_, _, _, _, _, _, _, _, -, h1⟩ <;> cases h1
    exact h _ m0 a0 hc

/-- **`HiCap511P` is closed** (a64's `CapSrcClosed`, the seven existing fields). -/
theorem HiCap511P.closed (Rt : Set U64) (s0 : S) : CapSrcClosed (HiCap511P st Rt s0) :=
  HvRootP.closed fun p => p ∈ Rt ∧ (L.mem s0 (wa p 4088#u64) &&& 3#u64) = 3#u64

/-- **`HiCap511` at `s0` is the class at the roots of `s0`.** -/
theorem HiCap511.capP {s0 : S} (h : HiCap511 st OS s0) : CapInv st (HiCap511P st (HvRt st OS s0) s0) OS s0 :=
  fun y hy p m a e => ⟨⟨y, hy, m, a, e⟩, h y hy p m a e⟩

/-- **An `ArmQIAt` step carries the class** (its cap-source clause). -/
theorem ArmQIAt.hiCapP {ia ie : Nat} {Vc : Set U64} {s0 s : S} (h : ArmQIAt st H Cs OS Vc ia ie s0 s)
    (h0 : HiCap511 st OS s0) : CapInv st (HiCap511P st (HvRt st OS s0) s0) OS s :=
  h.capInv (HiCap511P.closed _ s0) h0.capP

/-- **The frame**: the class at the end, and every root of `Rt` keeping the low two bits of its `+ 4088` word. -/
theorem HiCap511.ofRt {Rt : Set U64} {s0 s : S} (h : CapInv st (HiCap511P st Rt s0) OS s)
    (hk : ∀ p ∈ Rt, (L.mem s (wa p 4088#u64) &&& 3#u64) = (L.mem s0 (wa p 4088#u64) &&& 3#u64)) :
    HiCap511 st OS s := fun y hy p m a e => by
  obtain ⟨hp, h3⟩ := h y hy p m a e
  rw [hk p hp]; exact h3

/-- **The non-VSpace non-deleting arms' frame lemma** (module docstring): an `ArmQIAt` step whose memory is an
`ArmVsK` step keeps `HiCap511`, at a placement of the decode's state whose tables contain the roots. -/
theorem HiCap511.ofArmVsK {ia ie : Nat} {Vc Ub Pt' : Set U64} {s0 s : S} (h : ArmQIAt st H Cs OS Vc ia ie s0 s)
    (hK : ArmVsK st H OS Vc s0 s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt')
    (hf : FrUb st Ub OS s0) (hR : HvRt st OS s0 ⊆ Pt') (h0 : HiCap511 st OS s0) : HiCap511 st OS s :=
  HiCap511.ofRt (h.hiCapP h0) fun p hp => by
    have hb : VsR (L.ksb s0) Pt' (wa p 4088#u64) :=
      Or.inl ⟨p, hR hp, 4088#u64, by simp, by simp, rfl⟩
    rw [hK.vsKeep hvr hf _ hb]

end ST
end R
end W7

end

end Fl4ProofsA64.P1
