/-
P1 (aarch64, gen 103): **slot-wide SC and VCPU cap typing** (Architect ruling of 2026-11-29 04:36Z, option (a), case 2:
VCPUs share the `.other 12` heap kind with 4 KiB user frames, QueueRetype's `newKind`, so the VCPU set is the ghost
`Vc` of QueueVcTy, not a heap kind).

* **`ScCapP Scs c`**: a `SchedContext p _` cap names a non-null SC of `Scs` (`p ∈ Scs ∧ p ≠ 0`); as a cap-local
  invariant `CapInv (ScCapP H.scs)` it is MdbLiveC's `SysL.sc`. l4v `valid_cap` (`sc_at`); FL4 makes an SC cap only by
  retype (objects.rs `create_object`, type 5, at a fresh object of the RAM source region), and `derive_cap` /
  `update_cap_data` keep the kind and the pointer (MdbFrE's `FE`, MdbIns's `AlikeA` for range keys).
* **`VcCapP Vc c`** / **`VcCap st Vc OS s`**: a `Vcpu v` cap names a VCPU of the ghost set `Vc` (l4v `valid_cap`'s
  `vcpu_at`), carried flat beside `SysL` (ruling, case 2: no `SysL` parameter `Vc`).
* Both hold of `Null`, every `Zombie`, every untyped (**`ScCapP.null`** / **`.zombie`** / **`.ut`**, and the `VcCapP`
  ones) and pass along `AlikeA ∧ FE` (**`ScCapP.al`**, **`VcCapP.al`**: an SC / VCPU result is a range key alike its
  source, so of the same kind and pointer, **`al_sc`** / **`al_vcpu`**). So MdbCapI's `cnode.decode.cnode_ciA` carries
  them through the CNode ops and `LoopME.ciM` through the deletion.
* Heaps: **`ScCapP.grow`** (along a growing heap), **`ScCapP.reset`** (a kept SC cap survives a reset's heap drop,
  MdbBufH's `CnOP.reset` argument: its base is off the region, `reset_base_off`, so the object is kept,
  `reset_obj_kept`); **`VcCapP.mono`**.
* New caps of a retype: **`newCapA_sc`** / **`newCapA_vcpu`** (only type 5 makes an SC cap, only type 12 a VCPU cap).
* **`IdSc`** (`IdP ∧ ScCapP`, the deletion tops' one `LoopME.ciM` field), **`CapInv.idSc`** / **`.idP`** / **`.scP`**.

No named premise; new definitions and theorems only.
-/
import Fl4ProofsA64.P1.MdbIdP
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}

namespace W7
namespace R
namespace ST

/-- **An SC cap names a non-null SC of `Scs`** (module docstring). -/
def ScCapP (Scs : Set U64) (c : capability.Cap) : Prop :=
  ∀ p b, c = .SchedContext p b → p ∈ Scs ∧ p ≠ 0#u64

/-- **A VCPU cap names a VCPU of `Vc`** (module docstring). -/
def VcCapP (Vc : Set U64) (c : capability.Cap) : Prop := ∀ v, c = .Vcpu v → v ∈ Vc

/-- **Every `OS` slot's VCPU cap names a VCPU of `Vc`** (module docstring; flat beside `SysL`). -/
def VcCap (st : machine.Store S) [L : LawfulStore st] (Vc OS : Set U64) (s : S) : Prop :=
  CapInv st (VcCapP Vc) OS s

theorem ScCapP.null (Scs : Set U64) : ScCapP Scs .Null := fun _ _ h => by cases h

theorem ScCapP.zombie (Scs : Set U64) (p t n : U64) : ScCapP Scs (.Zombie p t n) := fun _ _ h => by cases h

theorem ScCapP.ut (Scs : Set U64) (p b i : U64) (e : Bool) : ScCapP Scs (.Untyped p b i e) := fun _ _ h => by
  cases h

theorem VcCapP.null (Vc : Set U64) : VcCapP Vc .Null := fun _ h => by cases h

theorem VcCapP.zombie (Vc : Set U64) (p t n : U64) : VcCapP Vc (.Zombie p t n) := fun _ h => by cases h

theorem VcCapP.ut (Vc : Set U64) (p b i : U64) (e : Bool) : VcCapP Vc (.Untyped p b i e) := fun _ h => by cases h

theorem RngKeyA.vcpu (v : U64) : RngKeyA (.Vcpu v) := by
  have h := physA_eq (.Vcpu v)
  simp only [objects.cap_is_physical] at h
  exact ⟨(okinj h).symm, rfl, rfl⟩

theorem ptrA_vcpu (v : U64) : ptrA (.Vcpu v) = v := by
  have h := ptrA_eq (.Vcpu v); simp only [capability.Cap.ptr] at h; exact (okinj h).symm

theorem physA_sc (p z : U64) : physA (.SchedContext p z) = true := (RngKeyA.sc p z).1

/-- A cap alike an SC cap is an SC cap of the same object. -/
theorem al_sc {p z : U64} {c : capability.Cap} (ha : AlikeA (.SchedContext p z) c) :
    ∃ z', c = .SchedContext p z' := by
  obtain ⟨hcl, hkd⟩ := ha.2 (ha.1.1 (RngKeyA.sc p z))
  cases c
  all_goals (try (exfalso; simp [kindA] at hkd; done))
  rename_i p' z'
  have hp := ptrA_of_cls hcl
  rw [ptrA_sc, ptrA_sc] at hp
  exact ⟨z', by rw [hp]⟩

/-- A cap alike a VCPU cap is that VCPU cap. -/
theorem al_vcpu {v : U64} {c : capability.Cap} (ha : AlikeA (.Vcpu v) c) : c = .Vcpu v := by
  obtain ⟨hcl, hkd⟩ := ha.2 (ha.1.1 (RngKeyA.vcpu v))
  cases c
  all_goals (try (exfalso; simp [kindA] at hkd; done))
  rename_i v'
  have hp := ptrA_of_cls hcl
  rw [ptrA_vcpu, ptrA_vcpu] at hp
  rw [hp]

/-- **`ScCapP` passes along `AlikeA ∧ FE`** (`Null` included). -/
theorem ScCapP.al {Scs : Set U64} {d c : capability.Cap} (ha : AlikeA d c ∨ d = .Null) (_hf : FE d c)
    (h : ScCapP Scs c) : ScCapP Scs d := by
  rcases ha with ha | rfl
  · rintro p z rfl
    obtain ⟨z', rfl⟩ := al_sc ha
    exact h p z' rfl
  · exact ScCapP.null Scs

/-- **`VcCapP` passes along `AlikeA ∧ FE`** (`Null` included). -/
theorem VcCapP.al {Vc : Set U64} {d c : capability.Cap} (ha : AlikeA d c ∨ d = .Null) (_hf : FE d c)
    (h : VcCapP Vc c) : VcCapP Vc d := by
  rcases ha with ha | rfl
  · rintro v rfl
    exact h v (al_vcpu ha)
  · exact VcCapP.null Vc

/-- `ScCapP` along a heap that grows. -/
theorem ScCapP.grow {H1 H' : Heap} (hg : ∀ q k, H1 q = some k → H' q = some k) {c : capability.Cap}
    (h : ScCapP H1.scs c) : ScCapP H'.scs c := fun p b e => by
  obtain ⟨⟨z, hz⟩, h0⟩ := h p b e
  exact ⟨⟨z, hg _ _ hz⟩, h0⟩

theorem VcCapP.mono {Vc Vc' : Set U64} (hs : Vc ⊆ Vc') {c : capability.Cap} (h : VcCapP Vc c) : VcCapP Vc' c :=
  fun v e => hs (h v e)

set_option maxHeartbeats 1000000 in
/-- **`ScCapP` of a kept cap survives the reset's heap drop** (module docstring). -/
theorem ScCapP.reset {OS : Set U64} {s : S} {par : U64 → Option U64} (hU : UtInvA st OS par s) {u p b i : U64}
    {d : Bool} (hu : u ∈ OS) (hcu : capA st s u = .Untyped p b i d) (hnd : ∀ y, ¬ Mdb.Desc par y u)
    (hR : RegionIn H p.val (p.val + 2 ^ b.val)) {y : U64} (hy : y ∈ OS) (hyu : y ≠ u)
    (h : ScCapP H.scs (capA st s y)) : ScCapP (H.drop (RegionD H p.val (p.val + 2 ^ b.val))).scs (capA st s y) := by
  intro q z hc
  obtain ⟨⟨k, hk⟩, h0⟩ := h q z hc
  refine ⟨⟨k, reset_obj_kept hR hk ⟨le_refl _, Nat.lt_add_of_pos_right Nat.one_le_two_pow⟩ fun hin =>
    reset_base_off hU hu hcu hnd hy hyu (by rw [hc]; exact physA_sc q z) (by rw [hc]; rfl)
      (by rw [hc]; unfold baseA; rw [ptrA_sc]; exact hin)⟩, h0⟩

/-- **A retype's new SC cap is type 5's**, at the creation base, of the user size. -/
theorem newCapA_sc {n : Nat} (hn : n < 15) {base us p z : U64} {dev : Bool}
    (h : newCapA n base us dev = .SchedContext p z) : n = 5 ∧ p = base ∧ z = us := by
  interval_cases n <;> simp [newCapA] at h ⊢
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1.symm, h2.symm⟩

/-- **A retype's new VCPU cap is type 12's**, at the creation base. -/
theorem newCapA_vcpu {n : Nat} (hn : n < 15) {base us v : U64} {dev : Bool}
    (h : newCapA n base us dev = .Vcpu v) : n = 12 ∧ v = base := by
  interval_cases n <;> simp [newCapA] at h ⊢
  exact h.symm

variable {OS : Set U64}

/-! ## `IdP ∧ ScCapP`, the deletion loop's one field -/

/-- MdbIdP's `IdP` and `ScCapP` as one cap predicate (the deletion tops' `LoopME.ciM` field). -/
def IdSc (Scs : Set U64) (I Is : U64) (c : capability.Cap) : Prop := IdP I Is c ∧ ScCapP Scs c

theorem IdSc.null (Scs : Set U64) (I Is : U64) : IdSc Scs I Is .Null := ⟨IdP.null I Is, ScCapP.null Scs⟩

theorem IdSc.zombie (Scs : Set U64) (I Is : U64) (p t n : U64) : IdSc Scs I Is (.Zombie p t n) :=
  ⟨IdP.zombie I Is p t n, ScCapP.zombie Scs p t n⟩

theorem CapInv.idSc {s : S} {Scs : Set U64} {I Is : U64} (h : CapInv st (IdP I Is) OS s)
    (h' : CapInv st (ScCapP Scs) OS s) : CapInv st (IdSc Scs I Is) OS s := fun y hy => ⟨h y hy, h' y hy⟩

theorem CapInv.idP {s : S} {Scs : Set U64} {I Is : U64} (h : CapInv st (IdSc Scs I Is) OS s) :
    CapInv st (IdP I Is) OS s := fun y hy => (h y hy).1

theorem CapInv.scP {s : S} {Scs : Set U64} {I Is : U64} (h : CapInv st (IdSc Scs I Is) OS s) :
    CapInv st (ScCapP Scs) OS s := fun y hy => (h y hy).2

end ST
end R
end W7

end

end Fl4ProofsA64.P1
