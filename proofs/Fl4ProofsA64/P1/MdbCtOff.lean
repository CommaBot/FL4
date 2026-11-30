/-
P1 (aarch64, gen 104): **container slots off the IRQ node** `CtOff kb` (Architect ruling of 2026-11-29 05:03Z, item
G2, fallback form; handoff §107's G2 gap).

* **The heap-level route fails** (ruling G2's first check): `H.omega` is *not* disjoint from the IRQ node — the IRQ-node
  slots `irqSlotA kb i = kb + 43232 + 32 i` are state-block words, and every aligned state-block word is an `Ω` word
  (QueueSchedStep's `SgOK.ksΩ`, at `Ω = H.omega` in the syscall bundle), SCs excluded (`SgOK.scKs`), so the IRQ node
  lies inside reply / `other` / notification-frame objects of `H`; nothing excludes an `other (r + 5)` object at its
  base, which `CnOP` would accept as a CNode's. So no static `A64Layout` / `HeapOK` fact gives G2 with `CnOP`; `CtOff`
  is a cap-local `SysL` field (MdbLiveC's `SysL.ct`). (TCB words are off the node: `HeapOK.disj` and `ksΩ`.)
* **`CtOffP kb c`**: a `CNode p r _ _` cap's slots `slotIdx p i`, `i < 2 ^ r`, and a `Zombie p _ n`'s first `n` slots
  are no IRQ-node slot (`¬ IslN kb _`); **`CtOff st kb OS s := CapInv st (CtOffP kb) OS s`**. FL4 makes a CNode cap only
  by a RAM retype of the source region (objects.rs `create_object`, type 4), which `KsOffA` (`RegionOffNodes`) keeps off
  the state block; `derive_cap` / `update_cap_data` keep base and radix (`AlikeA`'s class); a `Zombie` is made only by
  the deletion from a CNode / thread cap whose slots lie in the deletion domain (QueueZombieP's `ZRemP`), which
  `IrqOK` keeps off the IRQ node.
* Closure: **`CtOffP.null`** / **`.of_not`** / **`.ut`**, **`al_cnode`** (a cap alike a CNode cap is a CNode cap of
  the same base and radix, MdbBufH's `CnOP.al` argument), **`CtOffP.al`** (along `(AlikeA ∨ Null) ∧ FE`), so MdbCapI's
  `cnode.decode.cnode_ciA` carries it through the CNode ops (MdbLiveC's `cnode.decode.cnode_ct`).
* **`CtOff.ks`** (move along an equal state-block base).
* **The deletion loop**: **`ZrO kb p n`** (the written `Zombie`'s first `n` slots off the node), **`CtOff.oka`**
  (`finXQG`'s `OKA`), **`obj.Slot.set_cap.ctZ`** (a `Zombie` write with `ZrO`), **`ZrO.dec`** (the decrement, from the
  slot's `Zombie` and `n ≠ 0`, QueueZombieQ's gen-104 `LoopME.setd` hypothesis), **`zrO_of_rem`** (`ZRemP` with
  `IrqOK`); **`LoopME.ctM`** adds `CtOff (L.ksb s0)` to a `LoopME` field whose invariant gives `MdbS`, with
  `Zr ∧ ZrO`.

No named premise; new definitions and theorems only.
-/
import Fl4ProofsA64.P1.MdbScP
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64}

/-! ## The fact -/

/-- **A container cap's slots are off the IRQ node** (module docstring): a CNode cap's slots and a `Zombie`'s first
`n` slots are no IRQ-node slot. -/
def CtOffP (kb : U64) (c : capability.Cap) : Prop :=
  (∀ p r g b, c = .CNode p r g b → ∀ i : U64, i.val < 2 ^ (r.val % 64) → ¬ IslN kb (slotIdx p i)) ∧
  (∀ p t n, c = .Zombie p t n → ∀ i : U64, i.val < n.val → ¬ IslN kb (slotIdx p i))

/-- **Every `OS` slot's cap is `CtOffP kb`** (module docstring; MdbLiveC's `SysL.ct` at `kb = ksb s`). -/
def CtOff (st : machine.Store S) [L : LawfulStore st] (kb : U64) (OS : Set U64) (s : S) : Prop :=
  CapInv st (CtOffP kb) OS s

theorem CtOffP.of_not {kb : U64} {c : capability.Cap} (h1 : ∀ p r g b, c ≠ .CNode p r g b)
    (h2 : ∀ p t n, c ≠ .Zombie p t n) : CtOffP kb c :=
  ⟨fun p r g b e => absurd e (h1 p r g b), fun p t n e => absurd e (h2 p t n)⟩

theorem CtOffP.null (kb : U64) : CtOffP kb .Null :=
  CtOffP.of_not (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)

theorem CtOffP.ut (kb : U64) (p b i : U64) (e : Bool) : CtOffP kb (.Untyped p b i e) :=
  CtOffP.of_not (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)

theorem CtOff.ks {kb kb' : U64} {s : S} (e : kb' = kb) (h : CtOff st kb OS s) : CtOff st kb' OS s := e ▸ h

set_option maxHeartbeats 1000000 in
/-- **A cap alike a CNode cap is a CNode cap of the same base and radix** (MdbBufH's `CnOP.al` argument). -/
theorem al_cnode {p r g b : U64} {c : capability.Cap} (ha : AlikeA (.CNode p r g b) c) :
    ∃ g' b', c = .CNode p r g' b' := by
  obtain ⟨hcl, hkd⟩ := ha.2 (ha.1.1 (RngKeyA.cnode p r g b))
  cases c
  all_goals (try (exfalso; simp [kindA] at hkd; done))
  rename_i p' r' g' b'
  simp only [clsA, ptrA_cnode, sizeA_cnode, Prod.mk.injEq] at hcl
  obtain ⟨e1, e2⟩ := hcl
  have e3 : r = r' := by
    have := congrArg UScalar.val e2
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, fl4_abi.consts.bits.SLOT] at this
    have h1 := r.hBounds; have h2 := r'.hBounds
    simp [U64.size_def, U64.numBits] at h1 h2
    exact UScalar.eq_of_val_eq (by omega)
  subst e1; subst e3
  exact ⟨g', b', rfl⟩

/-- **`CtOffP` passes along `AlikeA ∧ FE`** (`Null` included; a CNode result has the source's base and radix, a
`Zombie` result is the same `Zombie`, MdbFrE's `FE`). -/
theorem CtOffP.al {kb : U64} {d c : capability.Cap} (ha : AlikeA d c ∨ d = .Null) (hf : FE d c)
    (h : CtOffP kb c) : CtOffP kb d := by
  rcases ha with ha | rfl
  · refine ⟨fun p r g b hd => ?_, fun p t n hd => h.2 p t n (hf.2.1 p t n hd)⟩
    subst hd
    obtain ⟨g', b', e⟩ := al_cnode ha
    exact h.1 p r g' b' e
  · exact CtOffP.null kb

/-! ## The deletion loop -/

/-- **The deletion's `Zombie` placement for `CtOff`**: the `Zombie`'s first `n` slots off the IRQ node. -/
def ZrO (kb p n : U64) : Prop := ∀ i : U64, i.val < n.val → ¬ IslN kb (slotIdx p i)

/-- `CtOff` along `OKA` (every `OS` slot kept, or an IRQ-node slot nulled). -/
theorem CtOff.oka {kb kb' : U64} {s s' : S} (h : CtOff st kb OS s) (k : OKA st OS kb' s s') : CtOff st kb OS s' :=
  fun y hy => by
    rcases k y hy with e | ⟨-, e⟩
    · rw [okinj ((capA_eq s' y).symm.trans (e.trans (capA_eq s y)))]; exact h y hy
    · rw [okinj ((capA_eq s' y).symm.trans e)]; exact CtOffP.null kb

/-- **A `Zombie` write with `ZrO` keeps `CtOff`.** -/
theorem obj.Slot.set_cap.ctZ (hO : OSOK T Ω Sg OS) {kb : U64} {s : S} {x p t n : U64} (hx : x ∈ OS)
    (hp : Canon p) (h : CtOff st kb OS s) (hz : ZrO kb p n) :
    obj.Slot.set_cap st x s (.Zombie p t n) ⦃ s' => CtOff st kb OS s' ⦄ := by
  rw [set_cap_zombie, WP.spec_ok]
  intro y hy
  by_cases e : y = x
  · subst e
    rw [capA_wr2_self hO hy (decode_zw p t n hp)]
    exact ⟨(fun _ _ _ _ e' => by cases e'), (fun p' t' n' e' => by cases e'; exact hz)⟩
  · rw [capA_wr2_other hO hx hy e]; exact h y hy

/-- **The decrement's `ZrO`**: the slot's `Zombie p t n`, `n ≠ 0`, under `CtOff`. -/
theorem ZrO.dec {kb : U64} {s : S} (h : CtOff st kb OS s) {x p t n : U64} (hx : x ∈ OS)
    (hz : obj.Slot.cap st x s = ok (.Zombie p t n)) (hn : n ≠ 0#u64) :
    ZrO kb p (core.num.U64.wrapping_sub n 1#u64) := fun i hi => by
  have e : capA st s x = .Zombie p t n := okinj ((capA_eq s x).symm.trans hz)
  have hc := h x hx
  rw [e] at hc
  rw [wsub1 hn] at hi
  exact hc.2 p t n rfl i (by omega)

/-- **A `ZRemP` remainder's `ZrO`** (its slots in the domain, which `IrqOK` keeps off the IRQ node). -/
theorem zrO_of_rem {D : Set U64} {kb p t n : U64} {rem : capability.Cap} (hIO : IrqOK OS D kb)
    (hr : ZRemP D T rem) (e : rem = .Zombie p t n) : ZrO kb p n := by
  subst e
  rcases hr with h | ⟨p', t', n', h, -, hin, -⟩
  · cases h
  · cases h
    exact fun i hi => hIO.2 _ (hin i hi)

section fld
variable {A : Type _} {ar : machine.Arch A} {D Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 1000000 in
/-- **`CtOff` added to a `LoopME` field whose invariant gives `MdbS`** (module docstring). -/
theorem LoopME.ctM {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop} {Em : S → U64 → Prop}
    (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub)
    (hDO : D ⊆ OS) (hDC : DCan D) {s0 : S}
    (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt) (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    (hM : LoopME st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0)) Zr Em
      M) (hMS : ∀ s, M s → MdbS st OS s) :
    LoopME st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0))
      (fun s x p t n => Zr s x p t n ∧ ZrO (L.ksb s0) p n) Em (fun s => M s ∧ CtOff st (L.ksb s0) OS s) where
  fin s a x c f hC m hx hc hX hf := WP.spec_mono (WP.spec_and (hM.fin s a x c f hC m.1 hx hc hX hf)
    (finXQG hP hO hA hV hR hK hTy hC hIO hX.2.2 hX.2.1 hC.ksb hx hc hX.1 a f))
    fun _ ⟨⟨m1, z1, e1⟩, ⟨_, _, k, zr, _⟩⟩ =>
      ⟨⟨m1, m.2.oka k⟩, fun p t n h' => ⟨z1 p t n h', zrO_of_rem hIO zr h'⟩, e1⟩
  en := hM.en
  setz s x p t n hC m hx hp hz :=
    WP.spec_and (hM.setz s x p t n hC m.1 hx hp hz.1) (obj.Slot.set_cap.ctZ hO hx hp m.2 hz.2)
  setd s x p t n hC m hx hp hz he hn :=
    WP.spec_and (hM.setd s x p t n hC m.1 hx hp hz he hn) (obj.Slot.set_cap.ctZ hO hx hp m.2 (ZrO.dec m.2 hx hz hn))
  swap s p y hC m hp hy hne hz := WP.spec_and (hM.swap s p y hC m.1 hp hy hne hz)
    (cdt.cap_swap_for_delete.ci hO (hMS s m.1) (hDO hp) (hDO hy) (hDC p hp) (hDC y hy) m.2)
  pre s a hC m := WP.spec_mono (WP.spec_and (hM.pre s a hC m.1)
    (sched.preemption_point.jv hP hO hV hC (by rw [hC.ksb]; exact hW)))
    fun r ⟨h1, ⟨_, k, _⟩⟩ => ⟨h1, CapInv.keepO m.2 k⟩
  emp s a x cl hC m hx hcl he := WP.spec_mono (WP.spec_and (hM.emp s a x cl hC m.1 hx hcl he)
    (cdt.empty_slot.capsJ hP hO hC hap (hMS s m.1) hx hcl)) fun r ⟨h1, h2⟩ =>
      ⟨h1, CapInv.emptied m.2 (CtOffP.null _) h2.1 h2.2⟩

end fld

end ST
end R
end W7

end

end Fl4ProofsA64.P1
