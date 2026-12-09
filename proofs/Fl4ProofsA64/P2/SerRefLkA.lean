/-
# P2 (sync, w10 S0): **`CdtAtL` at a start from the weak wiring invariant** (`WireIU.cdtAtL`)

`WireI.cdtAtL` (`P2/DelLkA.lean`) gives `CdtAtL` at the locks of a core that starts a body, from `WireI` (the replay
record `InvR`). The weak executions `ExecPAR` / `ExecPARSer` (`P2/MdbWireRA.lean`, `P2/SerRefA.lean`) carry `WireIU`
(`InvRU`, stale reads). This module states the same fact there:

* **`WireIU.cdtAtL`**: at a state where core `c` starts a body (`.start k`), every state σ agreeing with the memory on
  the aligned kernel words has `CdtAt` at `c`'s locked slots. The proof is `WireI.cdtAtL`'s with `InvRU` for `InvR`
  (`InvRU.inv` is the same `InvH`; the start has no record: `LocRecU.once` of a `start` is false).

`wireIU_execSer` (the induction of `serializable_ser`, `P2/SerRefA.lean`) is exposed there with no statement change.
No premise: no [J], [P] or [W] is added.
-/
import Fl4ProofsA64.P2.SerRefA
import Fl4ProofsA64.P2.DelLkA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P2.OwnMapP (KLayoutP RegionOKP ownP)
open Fl4ProofsA64.P2.E2EPA (MapsPA PathsPA)
open Fl4ProofsA64.P2.E2EP
open Fl4Proofs.P2.Serial (Cfg Perm held_disj)

local notation "wa" => core.num.U64.wrapping_add

section wire
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Q : KLayoutP → (U64 → U64) → Prop} {ι : Type} {LP : PathsPA ι}

/-- **`CdtAtL` at a start, from the weak wiring invariant** (module docstring). -/
theorem WireIU.cdtAtL {m0 : U64 → U64} {s : Cfg U64 U64 U64 U64} {K : KLayoutP} {H : U64 → U64}
    {R : U64 → Option (Fl4Proofs.P2.Serial.RecD U64 U64 U64 U64)} (hW : WireIU st Q LP m0 s K H R)
    (hK : RegionOKP K) (V : VmLayA K.toKLayout) (hM : MapsPA K s) {c : U64} {p0 k : E2E.SP} {W : Set U64}
    (hc : s.ph c = .loc p0 (.start k) W) {σ : S} (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = s.mem x) :
    CdtAtL st K.toKLayout (fun l => s.lk l = some c) σ := by
  have IH := hW.inv.inv
  have hRc : R c = none := by
    cases hR : R c with
    | none => rfl
    | some e =>
      obtain ⟨p0', q', W', hph, hr⟩ := hW.inv.recs c e hR
      rw [hc] at hph; cases hph
      exact False.elim (hr.once e.ρ hr.adm fun _ _ => rfl)
  have hw0 := (hW.glue c _ _ _ hc hRc).2
  have hag : ∀ x, Perm s c x → s.mem x = H x := fun x hx => IH.agree x fun d q0 q U hd hxU => by
    by_cases hdc : d = c
    · subst hdc; rw [hc] at hd; cases hd; rw [hw0] at hxU; exact hxU
    · exact held_disj hdc ((IH.loc d q0 q U hd).held x hxU) hx
  have one : ∀ sl ∈ K.slots, s.lk sl = some c → ∀ o : U64, 16 ≤ o.val → o.val < 32 → o.val % 8 = 0 →
      L.mem σ (wa sl o) = H (wa sl o) := fun sl hsl hl o h16 ho h8o => by
    have e := slot_word_val (V.slotf sl hsl) ho
    have hr := V.slotw sl hsl (wa sl o) ⟨by omega, by omega⟩
    have hnu : wa sl o ∉ K.user := fun hu => by
      have e' := (V.user _ hu).1
      rw [hr] at e'
      cases e'
    have hal : Aligned (wa sl o) := by have := V.slot8 sl hsl; unfold Aligned; omega
    rw [hμ _ hal hnu]
    refine hag _ (Or.inl ?_)
    rw [hM.own, ownP_slotLk hK V hsl h16 ho]
    exact hl
  exact cdtAtL_of_hist V hW.mdb fun sl hsl hl =>
    ⟨one sl hsl hl 16#u64 (by simp) (by simp) (by simp), one sl hsl hl 24#u64 (by simp) (by simp) (by simp)⟩

end wire

end Fl4ProofsA64.P2.E2EVA
