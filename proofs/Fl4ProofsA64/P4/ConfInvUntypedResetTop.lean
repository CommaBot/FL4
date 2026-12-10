/-
P4 (DESIGN.md §9), confidentiality **C7-A2 Stage 2b: `resetUntypedCap` and the retype with `reset = true`**.

* `resetUntypedCap_rr` (l4v `reset_untyped_cap_reads_respects`): `deleteObjects_rr` (`ConfArchAsidCtl`) with the steps of `ConfInvUntypedReset`; premises: the slot and the current scheduling context are readable.
* `handleInvocation_rr5`: `handleInvocation_rr4` at `W := Wrst aag K W`, which holds the reset retype's own precondition `RstPre` (no copied proof); `topPre4_reset` builds `TopPre4` from it.

Premises: `hcb3` [P] (`3 ≤ resetChunkBits`, kernel configuration), `hKe` [P] of `performInvocation_rr4`, `hW` for the arms outside `TopCov4` and `IsRst`; in `RstPre` [P] the untyped cap in the owned source slot and its geometry `UtGeom`.
-/
import Fl4ProofsA64.P4.ConfInvUntypedReset
import Fl4ProofsA64.P4.ConfArchAsidCtl
import Fl4ProofsA64.P4.AcUtReset2
import Fl4ProofsA64.P4.ConfHandleInv4

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

theorem liftE_rr {aag : PASA L} {l : L} {α : Type} {m : SMonad DetExt α} {s t : State DetExt}
    (h : ∀ a ∈ (m s).1, ∀ b ∈ (m t).1, a.1 = b.1 ∧ ReadsEquiv aag a.2 b.2 ∧ AffectsEquiv aag l a.2 b.2) :
    ∀ x ∈ ((NonDetE.liftE m : PMonad DetExt α) s).1, ∀ y ∈ ((NonDetE.liftE m : PMonad DetExt α) t).1,
      x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := fun x hx y hy => by
  obtain ⟨a, s', ha, rfl⟩ := liftE_mem hx
  obtain ⟨b, t', hb, rfl⟩ := liftE_mem hy
  obtain ⟨e, h2⟩ := h _ ha _ hb
  exact ⟨congrArg Except.ok e, h2⟩

theorem deleteObjects_curSc {ptr : Word} {bits : Nat} {σ : State DetExt} {x : Unit × State DetExt}
    (h : x ∈ ((deleteObjects ptr bits : SMonad DetExt Unit) σ).1) : x.2.curSc = σ.curSc := by
  unfold deleteObjects at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  obtain ⟨ms, e1, -⟩ := doMachineOp_mem hy
  have e : x = ((), detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1} y.2) := h1
  have e2 : y.2.curSc = σ.curSc := by rw [e1]
  rw [e]
  exact e2

/-- **`resetUntypedCap`** in two runs. -/
theorem resetUntypedCap_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {p : ObjRef} {cref : CnodeIndex}
    (hp : aag.canRead p) (hc : aag.canRead s.curSc) :
    ∀ x ∈ ((resetUntypedCap (p, cref) : PMonad DetExt Unit) s).1, ∀ y ∈ ((resetUntypedCap (p, cref) : PMonad DetExt Unit) t).1,
      x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro x hx y hy
  rw [resetUntypedCap_eq] at hx hy
  refine err_bind aag l (liftE_rr (fun a ha b hb => ?_)) (fun cap s1 t1 h1 g1 hI1 hA1 x hx y hy => ?_) x hx y hy
  · obtain ⟨e, e1, e2⟩ := getCap_pair hI hA (slot := (p, cref)) hp ha hb
    rw [e1, e2]
    exact ⟨e, hI, hA⟩
  have es : s1 = s := (getCap_memC (liftE_okD h1)).2
  have hc1 : aag.canRead s1.curSc := es ▸ hc
  unfold resetCont at hx hy
  have hx := bindE_ret hx
  have hy := bindE_ret hy
  have hx := bindE_ret hx
  have hy := bindE_ret hy
  by_cases hfi : freeIndexOf cap = 0
  · rw [if_pos hfi] at hx hy
    obtain rfl := returnOkE_mem hx
    obtain rfl := returnOkE_mem hy
    exact ⟨rfl, hI1, hA1⟩
  rw [if_neg hfi] at hx hy
  refine err_bind aag l (liftE_rr (fun a ha b hb => deleteObjects_rr aag l _ _ _ _ hI1 hA1 trivial trivial a ha b hb))
    (fun _ s2 t2 h2 _ hI2 hA2 x hx y hy => ?_) x hx y hy
  have hc2 : aag.canRead s2.curSc := (deleteObjects_curSc (liftE_okD h2)).symm ▸ hc1
  have hx := bindE_ret hx
  have hy := bindE_ret hy
  have post : ∀ (u v : State DetExt), ReadsEquiv aag u v → AffectsEquiv aag l u v → ∀ (dev : Bool) (sz : Nat),
      ∀ x ∈ ((NonDetE.liftE (archPostResetUntyped dev sz) : PMonad DetExt Unit) u).1, ∀ y ∈ ((NonDetE.liftE (archPostResetUntyped dev sz) : PMonad DetExt Unit) v).1,
        x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := fun u v hu hv dev sz =>
    liftE_rr (fun a ha b hb => ⟨rfl, archPostResetUntyped_rr aag l hu hv dev sz ha hb⟩)
  by_cases hb : isDeviceUntypedCap cap = true ∨ bitsOf cap < resetChunkBits
  · simp only [if_pos hb] at hx hy
    refine err_bind aag l (liftE_rr (fun a ha b hb' => ?_)) (fun _ s3 t3 _ _ hI3 hA3 => post s3 t3 hI3 hA3 _ _) x hx y hy
    obtain ⟨a1, ha1, ha2⟩ := bind_mem ha
    obtain ⟨b1, hb1, hb2⟩ := bind_mem hb'
    have k : ReadsEquiv aag a1.2 b1.2 ∧ AffectsEquiv aag l a1.2 b1.2 := by
      unfold NonDet.unless at ha1 hb1
      split at ha1
      · rw [if_pos ‹_›] at hb1
        obtain rfl := pure_mem ha1
        obtain rfl := pure_mem hb1
        exact ⟨hI2, hA2⟩
      · rw [if_neg ‹_›] at hb1
        exact clearMemory_rr aag l hI2 hA2 _ _ ha1 hb1
    exact ⟨rfl, setCap_rr aag l k.1 k.2 hp ha2 hb2⟩
  · simp only [if_neg hb] at hx hy
    exact err_bind aag l (resetChunks_rr aag l (slot := (p, cref)) hp _ _ _ _ hI2 hA2 hc2) (fun _ s3 t3 _ _ hI3 hA3 => post s3 t3 hI3 hA3 _ _) x hx y hy

/-- The retypes that reset first, of a non-architecture type. -/
def IsRst : Invocation → Prop
  | .invokeUntyped (.retype _ reset _ _ nt _ _ _) => reset = true ∧ ∀ a, nt ≠ .archObject a
  | _ => False

/-- The precondition of a reset retype in one state. -/
def RstPre (aag : PASA L) (K : State DetExt → Prop) : Invocation → State DetExt → Prop
  | .invokeUntyped (.retype src r b rb nt sz slots dev) => fun s => UtOk aag (.retype src r b rb nt sz slots dev) ∧ aag.objAbs src.1 = aag.subject ∧
      PasRefined aag s ∧ K s ∧ ∃ d base z f, capsOfState s src = some (.untypedCap d base z f) ∧ UtGeom base z
  | _ => fun _ => False

/-- `W` with the reset retype's precondition. -/
def Wrst (aag : PASA L) (K : State DetExt → Prop) (W : Invocation → State DetExt → Prop) : Invocation → State DetExt → Prop :=
  fun inv s => (IsRst inv → RstPre aag K inv s) ∧ (¬ IsRst inv → W inv s)

/-- **The reset retype arm of `performInvocation`.** -/
theorem perf_reset (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (hcb3 : 3 ≤ resetChunkBits) (block call canDonate : Bool)
    {inv : Invocation} (h : IsRst inv) : PerfArm aag l (RstPre aag K inv) (performInvocation block call canDonate inv) := by
  intro s t hI hA hs ht
  cases inv with
  | invokeUntyped i =>
    obtain ⟨⟨p, cref⟩, reset, base, rb, nt, sz, slots, dev⟩ := i
    obtain ⟨rfl, hna⟩ := h
    obtain ⟨hok, hown, ps, ks, d, b, z, f, hc, hg⟩ := hs
    obtain ⟨-, -, pt, -, d', b', z', f', hc', hg'⟩ := ht
    refine perfSeq_rr aag l (m := invokeUntyped (.retype (p, cref) true base rb nt sz slots dev)) (fun x hx y hy => ?_)
    unfold invokeUntyped at hx hy
    have w : (NonDetE.whenE ((true : Bool) = true) (resetUntypedCap (p, cref)) : PMonad DetExt Unit) = resetUntypedCap (p, cref) := by
      unfold NonDetE.whenE
      rw [if_pos rfl]
    dsimp only at hx hy
    rw [w] at hx hy
    refine err_bind aag l (resetUntypedCap_rr aag l hI hA hok.1 (ctx.curSc _ ks)) (fun _ s1 t1 h1 g1 hI1 hA1 => ?_) x hx y hy
    have ps1 := (resetUntypedCap_step ps hown hc hg hcb3 h1).2
    have pt1 := (resetUntypedCap_step pt hown hc' hg' hcb3 g1).2
    exact liftE_rr (fun a ha b hb => ⟨rfl, retypeBody_rr aag l hI1 hA1 hok.1 hok.2 (CdtLab.ofPas ps1 ctx.wf) (CdtLab.ofPas pt1 ctx.wf) hna ha hb⟩)
  | _ => exact h.elim

/-- **`handleInvocation` respects the equivalence, with the reset retype** (`handleInvocation_rr4` at `W := Wrst aag K W`). -/
theorem handleInvocation_rr5 (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (hcb3 : 3 ≤ resetChunkBits)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    (W : Invocation → State DetExt → Prop) (blocking calling canDonate firstPhase : Bool) (cptr : CapRef)
    (hW : ∀ inv, ¬ TopCov4 aag inv → ¬ IsRst inv → PerfArm aag l (W inv) (performInvocation blocking calling canDonate inv)) {s t : State DetExt}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hR : DecRel aag s.curThread cptr s t)
    (hs : HiTopP aag K (TopPre4 aag K (Wrst aag K W) blocking calling canDonate) blocking calling canDonate firstPhase cptr s)
    (ht : HiTopP aag K (TopPre4 aag K (Wrst aag K W) blocking calling canDonate) blocking calling canDonate firstPhase cptr t) :
    ∀ x ∈ ((handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) s).1,
      ∀ y ∈ ((handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) t).1,
        x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  refine handleInvocation_rr4 aag l ctx c hKe (Wrst aag K W) blocking calling canDonate firstPhase cptr (fun inv hn => ?_) hI hA hR hs ht
  intro s t hI hA hs ht
  by_cases h : IsRst inv
  · exact perf_reset aag l ctx hcb3 blocking calling canDonate h s t hI hA (hs.1 h) (ht.1 h)
  · exact hW inv hn h s t hI hA (hs.2 h) (ht.2 h)

/-- **The reset retype's `TopPre4`** from its precondition. -/
theorem topPre4_reset (aag : PASA L) {K : State DetExt → Prop} {W : Invocation → State DetExt → Prop} {block call canDonate : Bool} {σ : State DetExt}
    {src : CslotPtr} {base rb : ObjRef} {nt : ApiObjectType} {sz : Nat} {slots : List CslotPtr} {dev : Bool} (hna : ∀ a, nt ≠ .archObject a)
    (h : RstPre aag K (.invokeUntyped (.retype src true base rb nt sz slots dev)) σ) :
    TopPre4 aag K (Wrst aag K W) block call canDonate (.invokeUntyped (.retype src true base rb nt sz slots dev)) σ :=
  ⟨fun hc => absurd hc.1 (by simp), fun _ => ⟨fun _ => h, fun hn => absurd ⟨rfl, hna⟩ hn⟩⟩

end

end Fl4ProofsA64.P4
