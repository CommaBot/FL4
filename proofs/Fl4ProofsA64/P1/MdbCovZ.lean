/-
P1 (aarch64, gen 65): **`CoverZ`** (Architect contract of 2026-11-27 22:49Z, ruling of 2026-11-28 07:58Z item 2): the
Zombie-restricted coverage `CovZ c y := CovBy c y ∧ ZIdx c y` (a `Zombie p _ n` covers only its first `n` slots,
MdbZF's `ZIdx`) carried as `CoverZ := CoverR CovZ`, flat beside the untouched `CovBy` / `CoverA` (`CoverZ.toA`), so
gen 60's `CovBy.ua` stays as it is.

* `CovZ` satisfies MdbCov's / MdbCovC's `CoverR` side conditions: no `Null` (`CovZ.null`), no untyped (`CovZ.ut`),
  passed along `UA ∧ FE` (**`CovZ.uaF`**: MdbFrE's `FE` keeps a `Zombie` exactly), and a CNode cap covering a slot
  `CovZ`-covers it (`CovZ.cnode`).
* Boot **`CoverZ.empty`**, `CoverZ.keepO`; the cap steps are MdbCov's `CoverR` forms at `CovZ` (`cdt.swap.covR`,
  `cdt.cap_swap_for_delete.covR`, `cdt.move_cap.covR`, `cdt.insert_with_cap.covR`, `cdt.insert_new_cap.covR`,
  `cdt.empty_slot.covR`), retype MdbCovR's `untyped.retype.covR`.
* Tops **`cnode.decode.cnode_covZ`** / **`syscall.decode_invocation.cnode_covZ`** (`MdbS ∧ CoverZ` through CNode Copy /
  Mint / Move / Mutate / Rotate: MdbCovC's `cnode_covR` at `CovZ`).

**Gen 66 (ruling of 2026-11-28 08:54Z, in place):** `CovZ` also requires a container cap (**`CtA`**: a CNode cap, a
thread cap for the slots below `p + 224`, a `Zombie`; l4v `cte_refs`, empty for every other cap), so that emptying a
non-container cap never drops a cover (MdbCovZL's deletion field); a strengthening (`CoverZ.toA` unchanged).
`CovZ.uaF` now also takes `AlikeA` (a range key keeps its kind, so a container stays one; the decode steps supply it,
MdbCovC's `…RA` forms).

No named premise; new definitions and theorems only (gen 66: `CovZ`'s body and `CovZ.uaF`'s statement changed in
place, see the a64 handoff §70).
-/
import Fl4ProofsA64.P1.MdbFrC
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {Sg : Set U64}
variable {H : Heap} {Cs Rp Nt : Set U64}

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-- (gen 66) **The caps that reference slots** (l4v `cte_refs`, nonempty only for CNode, thread and Zombie caps): a
CNode cap, a thread cap for the slots below `p + 224` (its 7 slots, `TLow`), a `Zombie` (`ZIdx` bounds it). -/
def CtA (c : capability.Cap) (y : U64) : Prop :=
  (∃ p r g b, c = .CNode p r g b) ∨ (∃ p, c = .Thread p ∧ y.val < p.val + 224) ∨ (∃ p t n, c = .Zombie p t n)

/-- **A cap covering slot `y`, a `Zombie` only within its first `n` slots** (module docstring; gen 66: and only a
container cap, `CtA`). -/
def CovZ (c : capability.Cap) (y : U64) : Prop := CovBy c y ∧ ZIdx c y ∧ CtA c y

/-- **Every non-null `OS` slot is `CovZ`-covered by an `OS` cap** (module docstring). -/
def CoverZ (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s : S) : Prop := CoverR CovZ st OS s

theorem CovZ.null (y : U64) : ¬ CovZ .Null y := fun h => CovBy.null y h.1

theorem CovZ.ut {c : capability.Cap} {y : U64} (h : CovZ c y) : isUtA c = false := h.1.ut

/-- A container cap is a range key (physical, not untyped, no frame). -/
theorem CtA.key {c : capability.Cap} {y : U64} (h : CtA c y) : RngKeyA c := by
  rcases h with ⟨p, r, g, b, rfl⟩ | ⟨p, rfl, -⟩ | ⟨p, t, n, rfl⟩
  · exact RngKeyA.cnode p r g b
  · exact RngKeyA.thread p
  · exact RngKeyA.zombie p t n

/-- **`CovZ` along `UA ∧ FE ∧ AlikeA`** (a `Zombie` result is the same `Zombie`; gen 66: `AlikeA` keeps the
container kind, a range key's kind being kept). -/
theorem CovZ.uaF {d c : capability.Cap} {y : U64} (h : UA d c) (hf : FE d c) (ha : AlikeA d c) (hc : CovZ c y) :
    CovZ d y := by
  refine ⟨CovBy.ua h hc.1, fun p t n e => hc.2.1 p t n (hf.2.1 p t n e), ?_⟩
  have hk := (ha.2 hc.2.2.key).2
  have hp : ptrA d = ptrA c := h.ptr
  rcases hc.2.2 with ⟨p, r, g, b, rfl⟩ | ⟨p, rfl, hy⟩ | ⟨p, t, n, rfl⟩ <;>
    cases d <;> simp only [kindA] at hk <;> (try omega)
  · exact Or.inl ⟨_, _, _, _, rfl⟩
  · rename_i p'
    rw [ptrA_thread, ptrA_thread] at hp
    exact Or.inr (Or.inl ⟨p', rfl, by rw [hp]; exact hy⟩)
  · exact Or.inr (Or.inr ⟨_, _, _, rfl⟩)

theorem CovZ.cnode {p r g b y : U64} (h : CovBy (.CNode p r g b) y) : CovZ (.CNode p r g b) y :=
  ⟨h, fun _ _ _ e => (by cases e), Or.inl ⟨p, r, g, b, rfl⟩⟩

theorem CoverZ.toA {s : S} (h : CoverZ st OS s) : CoverA st OS s := fun y hy hI hn =>
  (h y hy hI hn).elim fun z ⟨hz, hc⟩ => ⟨z, hz, hc.1⟩

/-- **Boot**: null `OS` slots. -/
theorem CoverZ.empty {s : S} (h : ∀ x ∈ OS, capA st s x = .Null) : CoverZ st OS s := CoverR.empty h

theorem CoverZ.keepO {s s' : S} (h : CoverZ st OS s) (k : OSKeep st OS s s') (hks : L.ksb s' = L.ksb s) :
    CoverZ st OS s' :=
  CoverR.keepO (R := CovZ) h k hks

set_option maxHeartbeats 1000000 in
/-- **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate keeps `MdbS ∧ CoverZ`** (module docstring). -/
theorem cnode.decode.cnode_covZ {A : Type _} {ar : machine.Arch A} (hO : OSOK T Ω Sg OS) (hW : WinOK T Ω)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st T Cs Ω H X s Q Rq) (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hm : MdbST st OS s)
    (hC : CoverZ st OS s) {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) (hh : Held st OS s c) (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ => MdbS st OS s' ∧ CoverZ st OS s' ⦄ :=
  cnode.decode.cnode_covRA (R := CovZ) CovZ.null (fun _ _ h => h.ut) CovZ.uaF (fun _ _ _ _ _ h => CovZ.cnode h) hO hW q hT hm hC
    a hl c hc hh hx

/-- **CNode Copy / Mint / Move / Mutate / Rotate at `decode_invocation`** of a CNode cap read from an `OS` slot keep
`MdbS ∧ CoverZ`. -/
theorem syscall.decode_invocation.cnode_covZ {A : Type _} {ar : machine.Arch A} (hO : OSOK T Ω Sg OS)
    (hW : WinOK T Ω) {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st T Cs Ω H X s Q Rq) (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hm : MdbST st OS s)
    (hC : CoverZ st OS s)
    (a : A) {lbl : U64} (len : U64) (slot : obj.Slot) (cap : capability.Cap) (blk call don fp : Bool) (buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (hf : capFam cap = .cnode) (hslot : slot ∈ OS) (hcap : obj.Slot.cap st slot s = ok cap)
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      MdbS st OS s' ∧ CoverZ st OS s' ⦄ :=
  syscall.decode_invocation.cnode_covRA (R := CovZ) CovZ.null (fun _ _ h => h.ut) CovZ.uaF (fun _ _ _ _ _ h => CovZ.cnode h) hO
    hW q hT hm hC a len slot cap blk call don fp buf extra hl hf hslot hcap hx

end ST
end R
end W7

end

end Fl4ProofsA64.P1
