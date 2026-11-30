/-
P1 (aarch64, gen 66): **`CoverZ` through the deletion tops** (ruling of 2026-11-28 08:54Z, item 1) — MdbFrK's six
`DelZF` tops with `CoverZ` carried beside (`DelZF ∧ CoverZ` before ⇒ after): the loops of QueueZombieQ's `LoopME`
form (`cdt.delete.zqIGTME`, `cdt.delete_deferred.zqGME`, MdbFinR's gen 66 `…GE` tops) at MdbCovZL's
`LoopMZ.covZ` over MdbFrK's `LoopMZ.frS2` field.

* (Gen 94, Rule-3 cleanup: the six `…VFZ` deletion tops and their field `LoopMZ.frS2Z` removed — superseded by the
  `SysZ` / `SysL` deletion tops, no users; `CoverZ` through the loops is MdbUtVD's `LoopMZ.frS2ZC` / MdbSysZ's
  `LoopMZ.frS2ZCF`, built on MdbCovZL's `LoopMZ.covZ`.)
* **`untyped.retype.covZD`**: a non-reset retype whose destination comes from `retype_dest` keeps `CoverZ` (MdbCovR's
  `untyped.retype.covR` at `CovZ`, each destination slot covered by the held CNode cap, MdbCovL's `SlotCov.covC`);
  with MdbCovZ's CNode decode tops and `CoverZ.empty` (boot) `CoverZ` / `CoverA` now hold across boot, retype, the
  CNode operations and the deletion loops.

No named premise; hypotheses those of the `…VF` tops / `untyped.retype.stAD` plus `CoverZ` at the start.
-/
import Fl4ProofsA64.P1.MdbCovZL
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

section ret
variable {A : Type _} {ar : machine.Arch A}

/-- **A non-reset retype with its destination from `retype_dest` keeps `CoverZ`** (module docstring). -/
theorem untyped.retype.covZD {Sg : Set U64} (hA : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) {s : S} (hSt : StA st H OS s) (hCZ : CoverZ st OS s) (a : A)
    {src p sb fi : U64} {dev : Bool} (hsrc : src ∈ OS) (hcs : capA st s src = .Untyped p sb fi dev)
    (nt us dcn off len base : U64) (device : Bool) (hdv : device = dev) (hn : nt.val < 15)
    (hz : (zA nt.val us).val < 64) (hdev : dev = true → nt.val ≠ 1 ∧ nt.val ≠ 12 ∧ nt.val ≠ 14)
    (hal : base.val % 8 = 0)
    (hfi : fi.val < 2 ^ sb.val) (hA0 : p.val + fi.val ≤ base.val)
    (hAw : base.val + len.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hnA : Aligned (nwA st s)) (hnC : ¬ W7.CapW H.tcbs H.omega Sg (nwA st s))
    (hnF : ∀ u ∈ OS, ∀ p b i, capA st s u = .Untyped p b i false →
      (nwA st s).val < p.val + i.val ∨ p.val + 2 ^ b.val ≤ (nwA st s).val)
    (hhd0 : L.mem s (nwA st s) = 0#u64 ∨ H (L.mem s (nwA st s)) = some .tcb)
    (hdn : ∀ j, j < len.val → capA st s (djA dcn off j) = .Null)
    (hdc : ∀ j, j < len.val → obj.sext48 (djA dcn off j) = ok (djA dcn off j))
    (hinj : ∀ j l, j < len.val → l < len.val → djA dcn off j = djA dcn off l → j = l)
    (hcan : ∀ j, j < len.val → CapRt.Canonical (bjA base (zA nt.val us) j)) (hus : us.val < 64)
    (hT : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s) {x idx dep : U64} (hx : x ∈ OS)
    (hd : untyped.retype_dest st s x idx dep off len = ok (.Ok dcn)) :
    untyped.retype st ar s a src false base nt us dcn off len device ⦃ r => r.1 = .Ok () ∧
      CoverZ st OS r.2.1 ⦄ := by
  obtain ⟨hS, -, hV, hUZ, -⟩ := hSt
  obtain ⟨G, par, hM, -, -, hN, -, hTr, hU⟩ := id hS
  have hdc' := untyped.retype_dest.covC hO hT hS hx hd
  exact untyped.retype.covR (R := CovZ) CovZ.null (fun _ _ h => h.ut) hA hH hO ⟨hM, hTr, hU⟩ hN hV hUZ hCZ a hsrc
    hcs nt us dcn off len base device hdv hn hz hdev hal hfi hA0 hAw hnA hnC hnF hhd0 (fun j hj => (hdc' j hj).1)
    hdn hdc hinj hcan hus fun j hj => (hdc' j hj).2.elim fun z ⟨hz, _, _, _, _, e, hc⟩ =>
      ⟨z, hz, by rw [e]; exact CovZ.cnode hc⟩

end ret

end ST
end R
end W7

end

end Fl4ProofsA64.P1
