/-
P3x (aarch64, a64p8 W4-p3x V1): **the V1 theorems** — kernel-level `NoExtObjects ∧ NoExtCaps` preservation along the
deletion path, for FL4's own functions (`fl4FinaliseCap`, `fl4RecDel`, `fl4CapDelete`, `fl4CapRevoke`):

* `fl4FinaliseCap_ok`: `FnOk fl4FinaliseCap` (the ext arms are unreachable: `NoExtCaps`; `extKindOfAsid` finds no
  FL4 root: `NoExtObjects`; the thread hook is the no-op of `threadHook_noExt`, or fails without a TCB);
* `fl4RecDel_ne`, `fl4CapDelete_ne`, `fl4CapRevoke_ne`: every outcome from a `NoExtObjects ∧ NoExtCaps` state is one
  (`NE_iff`).

No premise (the statements are the theorems; no [J] / [P] / [S]). New module.
-/
import Fl4ProofsA64.P3.ExtPresRecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

theorem PresV.bind_noExtKind {β : Type} {Q : β → Prop} {f : Option ExtRootKind → SMonad Unit β} (asid : Asid)
    (hf : PresV Q (f none)) : PresV Q (extKindOfAsid (Z := Unit) asid >>= f) := by
  intro σ hN x hx
  obtain ⟨y, hy, hx⟩ := hx
  rw [extKindOfAsid_noExt ((NE_iff σ).2 hN).1 asid] at hy
  have e : y = (none, σ) := hy
  subst e
  exact hf σ hN x hx

/-- The finalisation hook of a final thread cap (`fl4FinaliseCap`'s thread arm). -/
def hookM (t : ObjRef) : SMonad Unit Unit := do
  fl4CancelRun (Z := Unit) t
  let vOpt ← archThreadGet ArchTcb.tcbVcpu t
  match vOpt with
  | some v => fl4VcpuEndRun v
  | none => pure ()

theorem hook_ne (t : ObjRef) : PresR NeR (hookM t) := by
  intro σ x hx hN
  by_cases ht : ∃ tcb, σ.kheap t = some (.tcb tcb)
  · obtain ⟨tcb, hk⟩ := ht
    have hh := threadHook_noExt ((NE_iff σ).2 hN).1 hk
    have hh' : hookM t σ = ({((), σ)}, False) := hh
    rw [hh'] at hx
    have e : x = ((), σ) := hx
    subst e; exact hN
  · exfalso
    unfold hookM at hx
    obtain ⟨y, hy, -⟩ := hx
    unfold fl4CancelRun at hy
    obtain ⟨z, hz, -⟩ := hy
    unfold getRunVcpu threadGet at hz
    obtain ⟨w, hw, -⟩ := hz
    have hw' : w ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hw
    cases hg : getTcb (Z := Unit) t σ with
    | none => rw [hg] at hw'; exact absurd hw' (Set.notMem_empty _)
    | some tcb => exact ht ⟨tcb, getTcb_kheapA hg⟩

set_option maxHeartbeats 1000000 in
theorem fl4FinaliseCap_ok : FnOk (fl4FinaliseCap (Z := Unit)) := by
  intro cap final
  have hfin := finaliseCap_ne cap final
  revert hfin
  unfold fl4FinaliseCap
  split
  · intro hfin hc
    refine PresV.bind_noExtKind _ ?_
    dsimp only
    exact hfin hc
  · intro _ hc; exact absurd trivial hc
  · intro hfin hc
    refine PresV.bind_noExtKind _ ?_
    dsimp only
    exact hfin hc
  · intro _ hc; exact absurd trivial hc
  · intro _ hc; exact absurd trivial hc
  · intro hfin hc
    refine PresV.bind (PresV.of_R (PresR.when (hook_ne _))) (fun _ _ => hfin hc)
  · intro hfin hc; exact hfin hc

/-! ## `cap_delete` and `cap_revoke` -/

theorem recDelGA_he {Fn : FinFnA} (hF : FnOk Fn) (c : RecDelCall) : HE (fun _ => True) (recDelGA Fn c) :=
  HE.of_pres (recDelGA_ne hF c)

theorem capDeleteGA_he {Fn : FinFnA} (hF : FnOk Fn) (slot : CslotPtr) : HE (fun _ => True) (capDeleteGA Fn slot) := by
  unfold capDeleteGA
  exact HE.bind (recDelGA_he hF _) (fun _ _ => HE.pureT _)

instance {α : Type} (S : Set α) : PI NeR (NonDet.select S : SMonad Unit α) := ⟨fun σ x hx hN => by have h : x.2 = σ := hx.2; rw [h]; exact hN⟩

instance {D : Type} (a : State DetExt → D) (S : Set D) : PI NeR (selectExt (Z := Unit) a S) :=
  ⟨by unfold selectExt; pie⟩

/-- Induction on `cap_revoke` (the twin of `rd_inductGA`). -/
theorem cr_inductGA {Dl : CslotPtr → PMonad Unit Unit} (P : CslotPtr → State Unit → Except Unit Unit × State Unit → Prop)
    (hstep : ∀ c σ y, y ∈ ((capRevokeFGA Dl (fun c' σ' => ({z | P c' σ' z}, True)) c).run σ).1 → P c σ y)
    {c : CslotPtr} {σ : State Unit} {y : Except Unit Unit × State Unit} (hy : y ∈ ((capRevokeGA Dl c).run σ).1) :
    P c σ y := by
  let f : CslotPtr → NonDet (State Unit) (Except Unit Unit) := fun c' σ' => ({z | P c' σ' z}, True)
  have hf : ∀ k t, (fun r c => capRevokeFGA Dl r c) f k t ≤ f k t :=
    fun k t => ⟨fun z hz => hstep k t z hz, fun _ => trivial⟩
  exact (lfp_le_prefixedA (fun r c => capRevokeFGA Dl r c) f hf c σ).1 hy

theorem capRevokeStep {Dl : CslotPtr → PMonad Unit Unit} (hDl : ∀ s, HE (fun _ => True) (Dl s))
    (rv : CslotPtr → PMonad Unit Unit) (hrv : ∀ s, HE (fun _ => True) (rv s)) (slot : CslotPtr) :
    HE (fun _ => True) (capRevokeFGA Dl rv slot) := by
  unfold capRevokeFGA
  refine HE.bind (HE.of_pres (by pie)) (fun cap _ => ?_)
  refine HE.bind (HE.of_pres (by pie)) (fun cdt _ => ?_)
  refine HE.bind (HE.pureT _) (fun d _ => ?_)
  unfold NonDetE.whenE
  refine HE.ite' ?_ (HE.pureT _)
  refine HE.bind (HE.of_pres (by pie)) (fun child _ => ?_)
  refine HE.bind (HE.of_pres (by pie)) (fun cap _ => ?_)
  refine HE.bind (HE.of_pres (by pie)) (fun _ _ => ?_)
  refine HE.bind (hDl _) (fun _ _ => ?_)
  refine HE.bind (HE.of_pres (by pie)) (fun _ _ => ?_)
  exact hrv _

theorem capRevokeGA_ne {Dl : CslotPtr → PMonad Unit Unit} (hDl : ∀ s, HE (fun _ => True) (Dl s)) (slot : CslotPtr) :
    PresE NeR (capRevokeGA Dl slot) := by
  intro σ y hy hN
  have hstep : ∀ (c : CslotPtr) (σ : State Unit) (y : Except Unit Unit × State Unit),
      y ∈ ((capRevokeFGA Dl (fun c' σ' => ({z | NE σ' → NE z.2}, True)) c).run σ).1 → (NE σ → NE y.2) := by
    intro c σ y hy hN
    have hrv : ∀ _s : CslotPtr, HE (fun _ => True) (fun σ' => ({z | NE σ' → NE z.2}, True) : PMonad Unit Unit) :=
      fun s σ' hN' x hx => ⟨hx hN', fun _ _ => trivial⟩
    exact (capRevokeStep hDl _ hrv c σ hN y hy).1
  exact cr_inductGA (Dl := Dl) (fun (_ : CslotPtr) (σ : State Unit) (y : Except Unit Unit × State Unit) => NE σ → NE y.2) hstep hy hN

/-! ## The V1 theorems, for FL4's functions -/

theorem fl4RecDel_ne (c : RecDelCall) : PresE NeR (fl4RecDel (Z := Unit) c) := recDelGA_ne fl4FinaliseCap_ok c

theorem fl4CapDelete_he (slot : CslotPtr) : HE (fun _ => True) (fl4CapDelete (Z := Unit) slot) :=
  capDeleteGA_he fl4FinaliseCap_ok slot

theorem fl4CapRevoke_ne (slot : CslotPtr) : PresE NeR (fl4CapRevoke (Z := Unit) slot) :=
  capRevokeGA_ne (Dl := fl4CapDelete) (fun s => fl4CapDelete_he s) slot

/-- **V1, in the P3x vocabulary**: from `NoExtObjects ∧ NoExtCaps` every outcome of FL4's `rec_del`,
`cap_delete` and `cap_revoke` is `NoExtObjects ∧ NoExtCaps`. -/
theorem fl4RecDel_noExt {σ : State Unit} (h : NoExtObjects σ ∧ NoExtCaps σ) (c : RecDelCall)
    {y : Except Unit (Bool × Cap) × State Unit} (hy : y ∈ ((fl4RecDel c).run σ).1) :
    NoExtObjects y.2 ∧ NoExtCaps y.2 :=
  (NE_iff y.2).2 (fl4RecDel_ne c σ y hy ((NE_iff σ).1 h))

theorem fl4CapDelete_noExt {σ : State Unit} (h : NoExtObjects σ ∧ NoExtCaps σ) (slot : CslotPtr)
    {y : Except Unit Unit × State Unit} (hy : y ∈ ((fl4CapDelete slot).run σ).1) :
    NoExtObjects y.2 ∧ NoExtCaps y.2 :=
  (NE_iff y.2).2 (fl4CapDelete_he slot σ ((NE_iff σ).1 h) y hy).1

theorem fl4CapRevoke_noExt {σ : State Unit} (h : NoExtObjects σ ∧ NoExtCaps σ) (slot : CslotPtr)
    {y : Except Unit Unit × State Unit} (hy : y ∈ ((fl4CapRevoke slot).run σ).1) :
    NoExtObjects y.2 ∧ NoExtCaps y.2 :=
  (NE_iff y.2).2 (fl4CapRevoke_ne slot σ y hy ((NE_iff σ).1 h))

end

end Fl4ProofsA64.P3.Sched
