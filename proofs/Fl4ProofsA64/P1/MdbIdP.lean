/-
P1 (aarch64, gen 102): **no cap to the idle thread, to the idle SC, and no `IoPort` cap** (Architect ruling of
2026-11-29 04:12Z, item 2): the cap predicate **`IdP I Is c`** — `c` is not `Thread I`, not `SchedContext Is _`, not
`IoPort _ _ _` — as a cap-local invariant `CapInv (IdP (idleW s) (mem s (scA (idleW s))))` (MdbLiveC's `SysL.ci`).

* l4v `valid_global_refs` (Invariants_AI: no cap refers to the idle thread / the idle SC, `global_refs`) and, for the
  third clause, the A64 configuration: an `IoPort` cap is made only by `IoPortControl`'s decode (ioport.rs:102) and
  `derive_cap` / `update_cap_data` keep kinds (MdbFrE's `FE.kind`), while only the x86_64 boot writes an
  `IoPortControl` cap (arch/x86_64/boot.rs:62), so no A64 `IoPort` cap exists.
* `IdP` holds of `Null`, every `Zombie` and every untyped (**`IdP.null`**, **`IdP.zombie`**, **`IdP.ut`**) and is closed
  along `AlikeA ∧ FE` (**`IdP.al`**): a `Thread` / `SchedContext` result is `AlikeA` its source (a range key: same
  kind and class, hence the same base, **`ptrA_sc`**, **`RngKeyA.sc`**); an `IoPort` result has its source's kind by
  MdbFrE's (gen 102) `FE.kind`. So MdbCapI's `cnode.decode.cnode_ciA` carries it through the CNode ops, `LoopME.ciM`
  through the deletion.
* The idle words move: **`CapInv.idle`** (`CapInv (IdP I Is)` at a state whose idle word is `I` and idle `SC` field
  `Is` is the state-indexed form), **`CapInv.idleAt`** (back), **`CapInv.idleMv`** (along a step keeping both).
* New caps of a retype: **`newCapA_idP`** (type numbers other than 1 / 5 make no `Thread` / `SchedContext` cap and no
  type number makes an `IoPort` cap).

No named premise; new definitions and theorems only.
-/
import Fl4ProofsA64.P1.MdbBufH
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

namespace W7
namespace R
namespace ST

/-- **No cap to the idle thread `I`, none to the idle SC `Is`, no `IoPort` cap** (module docstring). -/
def IdP (I Is : U64) (c : capability.Cap) : Prop :=
  c ≠ .Thread I ∧ (∀ x, c ≠ .SchedContext Is x) ∧ ∀ f l o, c ≠ .IoPort f l o

theorem IdP.null (I Is : U64) : IdP I Is .Null :=
  ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩

theorem IdP.zombie (I Is : U64) (p t n : U64) : IdP I Is (.Zombie p t n) :=
  ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩

theorem IdP.ut (I Is : U64) (p b i : U64) (e : Bool) : IdP I Is (.Untyped p b i e) :=
  ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩

theorem RngKeyA.sc (p z : U64) : RngKeyA (.SchedContext p z) := by
  have h := physA_eq (.SchedContext p z)
  simp only [objects.cap_is_physical] at h
  exact ⟨(okinj h).symm, rfl, rfl⟩

theorem ptrA_sc (p z : U64) : ptrA (.SchedContext p z) = p := by
  have h := ptrA_eq (.SchedContext p z); simp only [capability.Cap.ptr] at h; exact (okinj h).symm

set_option maxHeartbeats 1000000 in
/-- **`IdP` passes along `AlikeA ∧ FE`** (`Null` included; module docstring). -/
theorem IdP.al {I Is : U64} {d c : capability.Cap} (ha : AlikeA d c ∨ d = .Null) (hf : FE d c) (h : IdP I Is c) :
    IdP I Is d := by
  rcases ha with ha | rfl
  swap
  · exact IdP.null I Is
  refine ⟨fun e => ?_, fun x e => ?_, fun f l o e => ?_⟩
  · subst e
    obtain ⟨hcl, hkd⟩ := ha.2 (ha.1.1 (RngKeyA.thread I))
    cases c
    all_goals (try (exfalso; simp [kindA] at hkd; done))
    rename_i p'
    have hp := ptrA_of_cls hcl
    rw [ptrA_thread, ptrA_thread] at hp
    exact h.1 (by rw [hp])
  · subst e
    obtain ⟨hcl, hkd⟩ := ha.2 (ha.1.1 (RngKeyA.sc Is x))
    cases c
    all_goals (try (exfalso; simp [kindA] at hkd; done))
    rename_i p' z'
    have hp := ptrA_of_cls hcl
    rw [ptrA_sc, ptrA_sc] at hp
    exact h.2.1 z' (by rw [hp])
  · subst e
    have hk := hf.kind (by simp [kindA])
    cases c
    all_goals (try (exfalso; simp [kindA] at hk; done))
    exact h.2.2 _ _ _ rfl

variable {OS : Set U64}

/-- **The state-indexed form** at a state whose idle word is `I` and idle `SC` field `Is`. -/
theorem CapInv.idle {s : S} {I Is : U64} (h : CapInv st (IdP I Is) OS s) (hi : L.idleW s = I)
    (hs : L.mem s (scA I) = Is) : CapInv st (IdP (L.idleW s) (L.mem s (scA (L.idleW s)))) OS s := by
  subst hi; subst hs; exact h

/-- **Back from the state-indexed form.** -/
theorem CapInv.idleAt {s : S} {I Is : U64} (h : CapInv st (IdP (L.idleW s) (L.mem s (scA (L.idleW s)))) OS s)
    (hi : L.idleW s = I) (hs : L.mem s (scA I) = Is) : CapInv st (IdP I Is) OS s := by
  subst hi; subst hs; exact h

/-- **Along a step keeping the idle word and its `SC` field** (`LiveAg.idleSc`'s form). -/
theorem CapInv.idleMv {s s' : S} (h : CapInv st (IdP (L.idleW s) (L.mem s (scA (L.idleW s)))) OS s')
    (hi : L.idleW s' = L.idleW s) (hs : L.mem s' (scA (L.idleW s')) = L.mem s (scA (L.idleW s))) :
    CapInv st (IdP (L.idleW s') (L.mem s' (scA (L.idleW s')))) OS s' := by
  rw [hs, hi]; exact h

/-- **A retype's new cap** of a type number other than `Tcb` (1) and `SchedContext` (5) is `IdP`. -/
theorem newCapA_idP {n : Nat} (hn : n < 15) (h1 : n ≠ 1) (h5 : n ≠ 5) (I Is base us : U64) (dev : Bool) :
    IdP I Is (newCapA n base us dev) := by
  interval_cases n <;> simp_all [newCapA, IdP]

end ST
end R
end W7

end

end Fl4ProofsA64.P1
