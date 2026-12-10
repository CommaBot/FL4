/-
P4 (DESIGN.md §9), S2b, AArch64: **an accepted untyped decode followed by `fl4InvokeUntypedA64` keeps `Integrity` and
`PasRefined`** (l4v `decode_untyped_invocation_authorised` composed with `invoke_untyped_integrity` /
`invoke_untyped_pas_refined`): the S2b theorem.

Premises (named; none is ad hoc): `slot` is in an object of the subject's label and holds `untypedCap dev p n f`; every CNode
cap in `excaps[0]` names an object of the subject's label; `UtValid p n f` (derived by `AcInvUtA.utValid_of_entry`);
`pas_cur_domain` (policy premise, l4v `pas_cur_domain`; `pasCurDomain_of_entry` in `AcUtEntry`); and the platform constant
**[P]** `ResetChunkBitsP` (`resetChunkBits = 16`, Rust `RESET_CHUNK_BITS`, `untyped.rs:17`). Postcondition: `Integrity ∧ PasRefined` only (no `AcInvA`).
-/
import Fl4ProofsA64.P4.AcUtDecode
import Fl4ProofsA64.P4.AcUtInvoke

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem fl4UntypedRetype_step {σ : State Z} {label : Data} {args : List Data} {pp : ObjRef} {cref : CnodeIndex}
    {dev : Bool} {p : ObjRef} {n f : Nat} {excaps : List Cap} {ui : UntypedInvocation} {s' : State Z}
    {y : Except Unit Unit × State Z} (hp : PasRefined aag σ) (hs : aag.objAbs pp = aag.subject)
    (hcap : capsOfState σ (pp, cref) = some (.untypedCap dev p n f)) (hv : UtValid p n f)
    (hroot : ∀ o r g, (the (excaps[0]?)) = .cnodeCap o r g → aag.objAbs o = aag.subject)
    (hdom : aag.subject ∈ aag.domainAbs σ.curDomain) (hP : ResetChunkBitsP)
    (hgs : aag.subject ∈ aag.replyGrantLabels)
    (hdec : (Except.ok ui, s') ∈ ((fl4DecodeUntypedInvocationVirt label args (pp, cref) (.untypedCap dev p n f) excaps :
      SEMonad Z UntypedInvocation) σ).1)
    (hinv : y ∈ ((fl4InvokeUntypedA64 ui : PMonad Z Unit) s').1) : Integrity aag s' y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨hs', reset, rb, nt, os, slots, hui, hty, hsl, hext⟩ := decodeUntyped_ok hp hv hroot hdec
  subst hs'
  subst hui
  have hreg := untypedRegion_owned hp hs hcap
  have hext' : ∀ k, k < slots.length → ∀ o : Word,
      (ptrAdd rb (k * 2 ^ fl4ObjBitsApi nt os)).toNat ≤ o.toNat →
      o.toNat < (ptrAdd rb (k * 2 ^ fl4ObjBitsApi nt os)).toNat + 2 ^ fl4ObjBitsApi nt os →
      aag.objAbs o = aag.subject := fun k hk o h1 h2 =>
    (fun h => hreg o h.1 h.2) (hext k hk o h1 h2)
  exact fl4InvokeUntypedA64_step hp hs hcap (fun _ => hv.geom) (fun _ => hP.ge3) hdom
    (fun k hk => hext' k hk _ le_rfl (by have := Nat.two_pow_pos (fl4ObjBitsApi nt os); omega)) hsl
    (fun k hk => NewCapFacts.of_extent hty (hext' k hk) hgs) hinv

end

end Fl4ProofsA64.P4
