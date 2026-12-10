/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1e Untyped, `invokeUntyped`** (l4v `invoke_untyped_reads_respects`; the top of the AArch64
`ConfInvUntypedResetTop` without the `performInvocation` arm plumbing).

`resetUntypedCap` keeps the CDT (`resetUntypedCap_cdt`), so `CdtLab` survives the optional reset and `retypeBody_rr` applies to the
post-reset states. Premises: the source slot and the current scheduling context are readable, every destination slot is readable and
has the source slot's label, `CdtLab` of both start states, and the type is not an architecture type (`hna`, a later stage).
-/
import Fl4Proofs.P4.ConfUtResetX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem preemptionPoint_cdt (c : CslotPtr → Option CslotPtr) : KVE (fun σ : State DetExt => σ.cdt = c) (preemptionPoint : PMonad DetExt Unit) := by
  have ext : ∀ eop, KV (fun σ : State DetExt => σ.cdt = c) (doExtendedOp eop : SMonad DetExt Unit) := fun eop s hs x hx => by
    obtain ⟨e, rfl⟩ := doExtendedOp_mem hx
    exact hs
  have mop : ∀ {α : Type} (m : NonDet MachineState α), KV (fun σ : State DetExt => σ.cdt = c) (doMachineOp m : SMonad DetExt α) :=
    fun m s hs x hx => by
      obtain ⟨ms, e, -⟩ := doMachineOp_mem hx
      rw [e]; exact hs
  have uts : KV (fun σ : State DetExt => σ.cdt = c) (updateTimeStamp : SMonad DetExt Unit) := fun s hs x hx => by
    rw [uts_mem hx]; exact hs
  unfold preemptionPoint
  refine KVE.bind (KVE.liftE (ext _)) fun _ => ?_
  unfold Fl4Spec.orChoiceE
  refine KVE.bind (KVE.liftE (KV.gets' id)) fun _ => KVE.bind (KVE.liftE (KV.selectF' _)) fun p => ?_
  obtain ⟨rv, _⟩ := p
  refine KVE.ite rv (fun _ => ?_) (fun _ => KVE.returnOk _)
  exact KVE.bind (KVE.liftE (ext _)) fun _ => KVE.bind (KVE.liftE uts) fun _ => KVE.bind (KVE.liftE (mop _)) fun _ =>
    KVE.bind (KVE.liftE (KV.gets' _)) fun _ => KVE.bind (KVE.liftE (KV.gets' _)) fun _ =>
    KVE.bind (KVE.liftE (KV.gets' _)) fun _ => KVE.bind (KVE.liftE (KV.getsThe' _)) fun _ =>
    KVE.bind (KVE.liftE (KV.gets' _)) fun _ => KVE.whenE _ fun _ => KVE.throwError _

/-- **`resetUntypedCap` keeps the CDT.** -/
theorem resetUntypedCap_cdt (c : CslotPtr → Option CslotPtr) (slot : CslotPtr) :
    KVE (fun σ : State DetExt => σ.cdt = c) (resetUntypedCap slot : PMonad DetExt Unit) := by
  have mop : ∀ {α : Type} (m : NonDet MachineState α), KV (fun σ : State DetExt => σ.cdt = c) (doMachineOp m : SMonad DetExt α) :=
    fun m s hs x hx => by
      obtain ⟨ms, e, -⟩ := doMachineOp_mem hx
      rw [e]; exact hs
  have sc : ∀ cap, KV (fun σ : State DetExt => σ.cdt = c) (setCap cap slot : SMonad DetExt Unit) := fun cap s hs x hx => by
    exact (setCap_cdt' hx).trans hs
  have del : ∀ ptr bits, KV (fun σ : State DetExt => σ.cdt = c) (deleteObjects ptr bits : SMonad DetExt Unit) := fun ptr bits s hs x hx => by
    unfold deleteObjects at hx
    obtain ⟨y, hy, h1⟩ := bind_mem hx
    obtain ⟨ms, e1, -⟩ := doMachineOp_mem hy
    have e : x = ((), detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1} y.2) := h1
    have e2 : y.2.cdt = s.cdt := by rw [e1]
    rw [e]
    exact e2.trans hs
  have post : ∀ dev sz, KV (fun σ : State DetExt => σ.cdt = c) (archPostResetUntyped dev sz : SMonad DetExt Unit) := fun dev sz s hs x hx => by
    unfold archPostResetUntyped at hx
    obtain rfl := pure_mem hx
    exact hs
  rw [resetUntypedCap_eq]
  refine KVE.bind (KVE.liftE ?_) fun cap => ?_
  · intro s hs y hy
    rw [(getCap_memC hy).2]; exact hs
  unfold resetCont
  refine KVE.bind_ret (KVE.bind_ret ?_)
  refine KVE.ite _ (fun _ => KVE.returnOk _) fun _ => ?_
  refine KVE.bind (KVE.liftE (del _ _)) fun _ => KVE.bind_ret ?_
  by_cases hb : isDeviceUntypedCap cap = true ∨ bitsOf cap < resetChunkBits
  · simp only [if_pos hb]
    exact KVE.bind (KVE.liftE (KV.bind (KV.unless _ fun _ => mop _) fun _ => sc _)) fun _ => KVE.liftE (post _ _)
  · simp only [if_neg hb]
    refine KVE.bind (KVE.mapMEx _ fun i _ => ?_) fun _ => KVE.liftE (post _ _)
    exact KVE.bind (KVE.liftE (mop _)) fun _ => KVE.bind (KVE.liftE (sc _)) fun _ => preemptionPoint_cdt c

/-- **`invokeUntyped` (the retype) respects the equivalence** (l4v `invoke_untyped_reads_respects`). -/
theorem invokeUntyped_rr (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {p : ObjRef} {cref : CnodeIndex} {reset : Bool} {base retypeBase : ObjRef} {newType : ApiObjectType} {objSz : Nat}
    {slots : List CslotPtr} {isDevice : Bool} (hp : aag.canRead p) (hc : aag.canRead s.curSc)
    (hdest : ∀ d ∈ slots, aag.canRead d.1 ∧ aag.objAbs p = aag.objAbs d.1) (cs : CdtLab aag s) (ct : CdtLab aag t)
    (hna : ∀ a, newType ≠ .archObject a) :
    ERun aag l (invokeUntyped (.retype (p, cref) reset base retypeBase newType objSz slots isDevice) : PMonad DetExt Unit) s t := by
  unfold invokeUntyped
  refine err_bind (fun x hx y hy => ?_) (fun _ s1 t1 h1 g1 hI1 hA1 => ?_)
  · by_cases hr : reset = true
    · subst hr
      unfold NonDetE.whenE at hx hy
      rw [if_pos rfl] at hx hy
      exact resetUntypedCap_rr aag l hI hA hp hc x hx y hy
    · unfold NonDetE.whenE at hx hy
      rw [if_neg hr] at hx hy
      obtain rfl := returnOkE_mem hx
      obtain rfl := returnOkE_mem hy
      exact ⟨rfl, hI, hA⟩
  · have k1 : s1.cdt = s.cdt := KVE.whenE (K := fun σ : State DetExt => σ.cdt = s.cdt) _ (fun _ => resetUntypedCap_cdt _ _) s rfl _ h1
    have k2 : t1.cdt = t.cdt := KVE.whenE (K := fun σ : State DetExt => σ.cdt = t.cdt) _ (fun _ => resetUntypedCap_cdt _ _) t rfl _ g1
    have cs1 : CdtLab aag s1 := fun a q h => cs a q (by have h' : s1.cdt a = some q := h; rw [k1] at h'; exact h')
    have ct1 : CdtLab aag t1 := fun a q h => ct a q (by have h' : t1.cdt a = some q := h; rw [k2] at h'; exact h')
    exact liftE_rr (fun a ha b hb => ⟨rfl, retypeBody_rr hI1 hA1 hp hdest cs1 ct1 hna ha hb⟩)

end

end Fl4Proofs.P4
