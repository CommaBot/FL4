/-
# P2 (line P2-A64I, generation 11): the epoch data without `K.vcpus = ∅` (`GateEpV`) and the PageMap read pieces

AArch64 only (hand-written). `GateEp` (`P2/InvPmLP.lean`) carries `K.vcpus = ∅`; its only use in the walk is
`gateAgA` (`GateAg`: agreement on every region-`.none` word, a VCPU's included, which a VCPU-enabled epoch does not
fix). The walk lemmas read only the walk-word agreement `GateAgT` (`P2/PteReachV.lean`, gen 11), which follows from
the gate-word agreement alone once the ASID table is in no VCPU (`gateAgT_of`, `P2/InvPmWalkA.lean`):

* **`GateEpV`**: `GateEp` without `K.vcpus = ∅` (the unbound caller, the convention `K.ptes = ptesR K m1`, `s`
  agreeing with `m1` on the aligned non-user gate words); `GateEp.toV`, `GateEpV.ub`, `gateEpV_userWr`;
* **`GateEpV.agT`**: the convention and `GateAgT` from `GateEpV`, `VsLayA` and the [J] `VcTabA`;
* PageMap read side without `K.vcpus = ∅`: **`pmRS_of_ptURV`** / **`pmRSU_ioRSRV`** (`IoRSR (ptU K) ⊆ PmRS` /
  `PmRSU` at `RegionOKV` and the [J] `VcKsA`; the gen-7 `pmRS_of_ptUR` / `pmRSU_ioRSR` read `GateEp.nv`).

Named premises (arguments): [J] `VcTabA`, [J] `VcKsA` (`P2/InvDelPtePA.lean`), [J] `RegionOKP`; [P] `CurUnbound`
inside `GateEpV`. New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.InvDelPtePA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.OwnMapV
  Fl4ProofsA64.P2.OwnMapP
open Fl4ProofsA64.P2.OwnMap (region)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {K : KLayoutP} {s : S}

variable (st) in
/-- (gen 11) **The epoch data at a start state without `K.vcpus = ∅`** (`GateEp`'s other conjuncts). -/
def GateEpV (K : KLayoutP) (s : S) : Prop :=
  CurUnbound K.vcpuOf (L.curW s) ∧
  ∃ m1 : U64 → U64, K.ptes = ptesR K m1 ∧ ∀ x, GateW K x → Aligned x → x ∉ K.user → L.mem s x = m1 x

theorem GateEp.toV (h : GateEp st K s) : GateEpV st K s :=
  ⟨h.1, h.2.choose, h.2.choose_spec.1.2, h.2.choose_spec.2⟩

theorem GateEpV.ub (h : GateEpV st K s) : CurUnbound K.vcpuOf (L.curW s) := h.1

/-- `GateEpV` survives a write of an aligned user word that keeps the current thread. -/
theorem gateEpV_userWr (h : GateEpV st K s) {b v : U64} (hb : b ∈ K.user) (ha : Aligned b)
    (hc : L.curW (L.wr s b v) = L.curW s) : GateEpV st K (L.wr s b v) := by
  obtain ⟨hub, m1, hc1, hg⟩ := h
  refine ⟨show K.vcpuOf (L.curW (L.wr s b v)) = 0#u64 by rw [hc]; exact hub, m1, hc1, fun x hx hxa hxu => ?_⟩
  have hne : ¬ b = x := fun e => hxu (by rw [← e]; exact hb)
  rw [L.mem_wr s b v x ha hxa, if_neg hne]
  exact hg x hx hxa hxu

/-- (gen 11) **The convention and the walk-word agreement from `GateEpV`** (no `K.vcpus = ∅`). -/
theorem GateEpV.agT {Pp Tb : Set U64} {Lv : U64 → Nat} (h : GateEpV st K s) (hV : VsLayA st K Pp Tb Lv s)
    (hvt : VcTabA K.toKLayoutV) : ∃ m1, K.ptes = ptesR K m1 ∧ GateAgT st K Pp Tb m1 s := by
  obtain ⟨-, m1, he, hg⟩ := h
  exact ⟨m1, he, gateAgT_of hV hvt.atW he hg⟩

variable {Locks : S → U64 → Prop} {x : U64}

/-- (gen 11) **`IoRSR (ptU K) ⊆ PmRS K`** for an unbound caller at the rule-7 layout and `VcKsA` (no
`K.vcpus = ∅`; `pmRS_of_ptUR`'s statement over `GateEp` reads `GateEp.nv`). -/
theorem pmRS_of_ptURV (hK : RegionOKV K.toKLayoutV) (hks : VcKsA K.toKLayoutV)
    (hub : CurUnbound K.vcpuOf (L.curW s)) (hx : IoRSR st K.ptU Locks s x) : PmRS st K Locks s x := by
  refine pmRS_of_ptUS hx.1 (notSpecial_of_noGuestOV ?_ hub hx.2.2)
  rcases hx.2.1 with hr | ⟨o, ho, ex⟩
  · exact fun ⟨v, hv⟩ => hr (hK.none v x hv)
  · exact hks.ks_not hx.1.1 ho ex

/-- (gen 11) **`IoRSR (ptU K) ⊆ PmRSU`** without `K.vcpus = ∅` (`pmRSU_ioRSR`'s counterpart). -/
theorem pmRSU_ioRSRV (hK : RegionOKV K.toKLayoutV) (hks : VcKsA K.toKLayoutV)
    (hub : CurUnbound K.vcpuOf (L.curW s)) (hx : IoRSR st K.ptU Locks s x) : PmRSU st K Locks s x :=
  pmRS_U (pmRS_of_ptURV hK hks hub hx)

end

end Fl4ProofsA64.P2.E2EP
