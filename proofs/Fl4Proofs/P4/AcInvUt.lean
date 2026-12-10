/-
P4 (DESIGN.md §9), S2f, x86 X2 Batch 2: **the untyped arm of `performInvocation`**: an accepted `fl4DecodeUntypedInvocation` followed by
`fl4InvokeUntyped` keeps `Integrity` and `PasRefined` (decode at `σ`, perform at `σp` with `Carry`; l4v `decode_invocation_authorised` for Untyped + `invoke_untyped_pas_refined`).

The decode is read-only (`s' = σ`, `decodeUntyped_ok`) and its output is exactly the authority `invoke_step` needs; the arm is that one stitch.
Premises (the entry layer's): the source slot is the subject's and holds `untypedCap dev p n f` with `UtValid p n f` (`utValid_of_entry`), the
cnode root of the destination is the subject's (`hroot`), `pas_cur_domain`, the Reply Grant label (`hgr`) and the reset chunk size ([P] `ResetChunkBitsP`).
-/
import Fl4Proofs.P4.AcUtInvoke
import Fl4Proofs.P4.AcUtDecode
import Fl4Proofs.P4.AcIpcCarry

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L}

theorem untyped_decode_perform {σ s' σp : State Unit} {t0 : ObjRef} (C : Carry t0 σ σp) (hpp : PasRefined aag σp)
    (hcd : σp.curDomain = σ.curDomain) {slot : CslotPtr} {dev : Bool} {p : ObjRef} {n f : Nat}
    {label : Data} {args : List Data} {excaps : List Cap} {ui : UntypedInvocation} {y : Except Unit Unit × State Unit}
    (hp : PasRefined aag σ) (hs : aag.objAbs slot.1 = aag.subject)
    (hcap : capsOfState σ slot = some (.untypedCap dev p n f)) (hv : UtValid p n f)
    (hroot : ∀ o r g, (the (excaps[0]?)) = .cnodeCap o r g → aag.objAbs o = aag.subject)
    (hcb : 3 ≤ resetChunkBits) (hdom : aag.subject ∈ aag.domainAbs σ.curDomain)
    (hgr : aag.subject ∈ aag.replyGrantLabels)
    (hdec : (Except.ok ui, s') ∈ ((fl4DecodeUntypedInvocation label args slot (.untypedCap dev p n f) excaps :
      SEMonad Unit UntypedInvocation) σ).1)
    (hinv : y ∈ ((fl4InvokeUntyped ui : PMonad Unit Unit) σp).1) : Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨p0, cref⟩ := slot
  obtain ⟨hs', reset, rb, nt, os, slots, rfl, hne, hsl, hext, hal⟩ := decodeUntyped_ok hp hv hroot hdec
  have hreg := untypedRegion_owned hp hs hcap
  have hext' : ∀ k, k < slots.length → ∀ o : Word,
      (ptrAdd rb (k * 2 ^ fl4ObjBitsApi nt os)).toNat ≤ o.toNat →
      o.toNat < (ptrAdd rb (k * 2 ^ fl4ObjBitsApi nt os)).toNat + 2 ^ fl4ObjBitsApi nt os →
      aag.objAbs o = aag.subject := fun k hk o h1 h2 => hreg o (hext k hk o h1 h2).1 (hext k hk o h1 h2).2
  exact invoke_step hpp hs (by rw [C.caps]; exact hcap) (fun _ => hv.geom) (fun _ => hcb) (by rw [hcd]; exact hdom)
    (fun k hk => hext' k hk _ le_rfl (by have := Nat.two_pow_pos (fl4ObjBitsApi nt os); omega)) hsl
    (fun k hk => NewCapFacts.of_extent hne (hext' k hk) hgr) hal hinv

end

end Fl4Proofs.P4
