/-
P3x (aarch64, a64p8 line W10-S4, V2 stage S3b, arch half + top): **`NE` and the performable scope across the whole
invocation decode.**

* a read-only value calculus `HRd σ Q m` (`m` run from `σ` ends in `σ` and every `ok` value satisfies `Q`) with
  `epda_Rd` instances for the lookups the arch decoders use (`getCap`, `resolveAddressBits`, `lookupTargetSlot`,
  `ensureEmpty`, `isFinalCap`, `findVspaceForAsid`, `selectExt`, ...);
* **`epda_fl4ArchDecodeInv`**: `fl4ArchDecodeInvocation` from an `NE` state keeps `NE` *and the heap* and every `ok` result
  satisfies `epa_Fl4ArchOk` (`ExtPresArchA`); the VCPU / `extVSpace` arms are unreachable (the invoked cap and the extra
  caps are no extension caps, `extKindOfAsid` is `none` under `NE`);
* **`epda_fl4DecodeInv`**: the top-level `fl4DecodeInvocation`: `NE` and `epda_PerfOkAt` of every `ok` result.

Named premises: [S] `hT` the retype type word is off `{0, 12, 13, 14}` (as `ExtPresDecA`), `hc` / `hx` the invoked cap
and the extra caps are no extension caps, `hS` the cap's slot holds it (the carry `pageUnmap` / `pageTableUnmap` need
after the decode: the heap is kept). No [J] / [P] / [W]. New module.
-/
import Fl4ProofsA64.P3.ExtPresDecTcbA
import Fl4ProofsA64.P3.ExtPresArchA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section
open Classical

/-! ## The read-only calculus -/

/-- The state is unchanged. -/
def epda_Rd (σ σ' : State Unit) : Prop := σ' = σ

instance : PreO epda_Rd := ⟨fun _ => rfl, fun h1 h2 => h2.trans h1⟩

/-- `m` run from `σ` leaves `σ` alone and every `ok` value satisfies `Q`. -/
def HRd {ε α : Type} (σ : State Unit) (Q : α → Prop) (m : NonDetE (State Unit) ε α) : Prop :=
  ∀ x ∈ (ExceptT.run m σ).1, x.2 = σ ∧ ∀ a, x.1 = Except.ok a → Q a

namespace HRd
variable {ε α β : Type} {σ : State Unit}

theorem pure {Q : α → Prop} {a : α} (h : Q a) : HRd σ Q (Pure.pure a : NonDetE (State Unit) ε α) := fun x hx => by
  have e : x = (Except.ok a, σ) := hx
  subst e
  exact ⟨rfl, fun b hb => by cases hb; exact h⟩

theorem throw {Q : α → Prop} (e : ε) : HRd σ Q (NonDetE.throwError e : NonDetE (State Unit) ε α) := fun x hx => by
  have e' : x = (Except.error e, σ) := hx
  subst e'
  exact ⟨rfl, fun b hb => by cases hb⟩

theorem bind {P : α → Prop} {Q : β → Prop} {m : NonDetE (State Unit) ε α} {f : α → NonDetE (State Unit) ε β}
    (hm : HRd σ P m) (hf : ∀ a, P a → HRd σ Q (f a)) : HRd σ Q (m >>= f) := by
  intro x hx
  obtain ⟨⟨r, s⟩, hy, hx⟩ := hx
  obtain ⟨hs, hv⟩ := hm _ hy
  have hs' : s = σ := hs
  subst hs'
  cases r with
  | error e =>
    have e2 : x = (Except.error e, s) := hx
    subst e2
    exact ⟨rfl, fun b hb => by cases hb⟩
  | ok a => exact hf a (hv a rfl) x hx

theorem pbind {P : α → Prop} {a : α} {f : α → NonDetE (State Unit) ε β} {Q : β → Prop} (hf : HRd σ Q (f a)) :
    HRd σ Q (Pure.pure a >>= f) :=
  bind (P := fun b => b = a) (pure rfl) (fun b hb => hb ▸ hf)

theorem rbind {a : α} {f : α → NonDetE (State Unit) ε β} {Q : β → Prop} (hf : HRd σ Q (f a)) :
    HRd σ Q (NonDetE.returnOk a >>= f) :=
  bind (P := fun b => b = a) (pure rfl) (fun b hb => hb ▸ hf)

theorem of_pe {m : NonDetE (State Unit) ε α} (h : PresE epda_Rd m) : HRd σ (fun _ => True) m :=
  fun x hx => ⟨h σ x hx, fun _ _ => trivial⟩

theorem liftME {P : α → Prop} {Q : β → Prop} {f : α → β} {m : NonDetE (State Unit) ε α}
    (hm : HRd σ P m) (hf : ∀ a, P a → Q (f a)) : HRd σ Q (NonDetE.liftME f m) := by
  unfold NonDetE.liftME
  exact bind hm (fun a ha => pure (hf a ha))

end HRd

theorem epda_ite {ε α : Type} {σ : State Unit} {Q : α → Prop} {c : Prop} {d : Decidable c}
    {a b : NonDetE (State Unit) ε α} (ha : c → HRd σ Q a) (hb : ¬ c → HRd σ Q b) : HRd σ Q (@ite _ c d a b) := by
  by_cases h : c
  · rw [if_pos h]; exact ha h
  · rw [if_neg h]; exact hb h

theorem epda_handleE {ε ε' α : Type} {R : State Unit → State Unit → Prop} [PreO R] {m : NonDetE (State Unit) ε α}
    {h : ε → NonDetE (State Unit) ε' α} (hm : PresE R m) (hh : ∀ e, PresE R (h e)) :
    PresE R (NonDetE.handleE m h) := by
  show PresR R (NonDet.bind (ExceptT.run m) fun r => match r with
    | .ok a => NonDet.pure (.ok a)
    | .error e => ExceptT.run (h e))
  refine PresR.bind hm ?_
  intro r
  cases r with
  | ok a => exact PresR.pure _
  | error e => exact hh e

theorem epda_bindPureE {ε α β : Type} {R : State Unit → State Unit → Prop} [PreO R] {a : α}
    {f : α → NonDetE (State Unit) ε β} (h : PresE R (f a)) : PresE R (Pure.pure a >>= f) :=
  PresR.bind_pure (Except.ok a) (ExceptT.bindCont f) h

/-- `pie` with `handleE` and `assertE` (no `modify`: the state is read only). -/
macro "rdie" : tactic => `(tactic|
  repeat' (first
    | exact PIE.pres
    | exact PI.pres
    | refine epda_handleE ?_ (fun _ => ?_)
    | refine PresE.bind ?_ (fun _ => ?_)
    | refine PresE.lift ?_
    | refine PresE.ite' ?_ ?_
    | refine PresE.catch' ?_ (fun _ => ?_)
    | exact PresE.throw _
    | exact PresE.throwOpt _ _
    | exact PresE.pure _
    | (simp only [NonDetE.unlessE, NonDetE.whenE, NonDetE.returnOk, NonDetE.assertE]; done)
    | simp only [NonDetE.unlessE, NonDetE.whenE, NonDetE.assertE]
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | dsimp only
    | split))

/-! ### Read-only leaves -/

instance (p : ObjRef) : PI epda_Rd (getObject (Z := Unit) p) := ⟨by unfold getObject; rdie⟩
instance (p : CslotPtr) : PI epda_Rd (getCap (Z := Unit) p) := ⟨by unfold getCap; rdie⟩
instance (c : Cap) : PI epda_Rd (isFinalCap (Z := Unit) c) := ⟨by unfold isFinalCap; rdie⟩
instance {α : Type} (f : State Unit → ObjRef → Option α) (p : ObjRef) :
    PI epda_Rd (NonDet.getsMap f p : SMonad Unit α) := ⟨by unfold NonDet.getsMap; rdie⟩
theorem epda_select {α : Type} (S : Set α) : PresR epda_Rd (NonDet.select S : NonDet (State Unit) α) :=
  PresR.of_keep fun s x hx => hx.2

instance {α : Type} (S : Set α) : PI epda_Rd (NonDet.select S : NonDet (State Unit) α) := ⟨epda_select S⟩
instance {D : Type} (a : State DetExt → D) (S : Set D) : PI epda_Rd (selectExt (Z := Unit) a S) :=
  ⟨by unfold selectExt; rdie⟩
instance (asid : Asid) : PIE epda_Rd (findVspaceForAsid (Z := Unit) asid) := ⟨by unfold findVspaceForAsid; rdie⟩
instance (s : CslotPtr) : PIE epda_Rd (ensureEmpty (Z := Unit) s) := ⟨by unfold ensureEmpty; rdie⟩
instance (s : CslotPtr) : PIE epda_Rd (ensureNoChildren (Z := Unit) s) := ⟨by unfold ensureNoChildren; rdie⟩
instance (c : Cap) (n : Nat) : PIE epda_Rd (checkVspaceRoot (Z := Unit) c n) := ⟨by unfold checkVspaceRoot; rdie⟩
instance (sz : VMPageSize) (v : Word) : PIE epda_Rd (checkVpAlignment (Z := Unit) sz v) :=
  ⟨by unfold checkVpAlignment; rdie⟩
instance {α : Type} (s : Bool) (m : LFMonad Unit α) [h : PIE epda_Rd m] : PIE epda_Rd (lookupErrorOnFailure s m) :=
  ⟨by unfold lookupErrorOnFailure; exact epda_handleE h.pres (fun _ => PresE.throw _)⟩

theorem epda_resolve : ∀ (n : Nat) (p : Cap × CapRef), p.2.length = n →
    PresE epda_Rd (resolveAddressBits' (Z := Unit) p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp
    rw [resolveAddressBits']
    split
    · rename_i oref radixBits guard
      split
      · exact PresE.lift PresR.fail
      · refine PresE.bind (by rdie) (fun _ => ?_)
        refine PresE.bind (by rdie) (fun _ => ?_)
        refine epda_bindPureE ?_
        dsimp only
        split
        · exact PresE.pure _
        · rename_i hr
          refine PresE.bind (PresE.lift (by rdie)) (fun nextCap => ?_)
          split
          · refine ih _ ?_ _ rfl
            have := List.length_pos_of_ne_nil hr
            simp only [List.length_drop] at this ⊢
            omega
          · exact PresE.pure _
    · exact PresE.throw _

instance (p : Cap × CapRef) : PIE epda_Rd (resolveAddressBits (Z := Unit) p) := ⟨epda_resolve _ p rfl⟩
instance (b : Bool) (r : Cap) (p : CapRef) (d : Nat) : PIE epda_Rd (lookupSlotForCnodeOp (Z := Unit) b r p d) :=
  ⟨by unfold lookupSlotForCnodeOp; rdie⟩
instance (c : Cap) (i : CapRef) (b : Nat) : PIE epda_Rd (lookupTargetSlot (Z := Unit) c i b) :=
  ⟨by unfold lookupTargetSlot; exact (inferInstance : PIE epda_Rd (lookupSlotForCnodeOp (Z := Unit) false c i b)).pres⟩

theorem epda_mapMEx {ε α : Type} {f : α → NonDetE (State Unit) ε Unit} (hf : ∀ a, PresE epda_Rd (f a)) :
    ∀ l : List α, PresE epda_Rd (NonDetE.mapMEx f l)
  | [] => by unfold NonDetE.mapMEx; exact PresE.pure ()
  | a :: tl => by
    unfold NonDetE.mapMEx
    exact PresE.bind (hf a) (fun _ => epda_mapMEx hf tl)

instance (l : List CslotPtr) : PIE epda_Rd (NonDetE.mapMEx (ensureEmpty (Z := Unit)) l) :=
  ⟨epda_mapMEx (fun a => (inferInstance : PIE epda_Rd (ensureEmpty (Z := Unit) a)).pres) l⟩

instance (nc : Cap) (i d : Data) : PIE epda_Rd (subframeNode (Z := Unit) nc i d) := ⟨by unfold subframeNode; rdie⟩
instance (c : ArchCap) : PIE epda_Rd (decodeTestAndClearAccessed (Z := Unit) c) :=
  ⟨by unfold decodeTestAndClearAccessed; rdie⟩
instance (a : List Data) (cte : CslotPtr) (c : ArchCap) (e : List (Cap × CslotPtr)) :
    PIE epda_Rd (decodeDeriveSubframe (Z := Unit) a cte c e) := ⟨by unfold decodeDeriveSubframe; rdie⟩

/-- Under `NE` no ASID names an extension root. -/
theorem epda_extKind {ε : Type} {σ : State Unit} (hN : NE σ) (asid : Asid) :
    HRd σ (fun k => k = none) (NonDetE.liftE (ε := ε) (extKindOfAsid (Z := Unit) asid)) := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := hx
  rw [extKindOfAsid_noExt ((NE_iff σ).2 hN).1 asid] at hy
  have e : y = (none, σ) := hy
  subst e
  have e : x = (Except.ok none, σ) := hx
  subst e
  exact ⟨rfl, fun b hb => by cases hb; rfl⟩

/-- One untracked step; the closers (`epa_ArchOk` / `epa_Fl4ArchOk` of a built invocation) use the context. -/
local macro "hr" : tactic => `(tactic| repeat' (first
  | refine HRd.pure (by first | exact True.intro | exact fun h => h | assumption)
  | exact HRd.throw _
  | refine epda_ite (fun _ => ?_) (fun _ => ?_)
  | refine HRd.rbind ?_
  | refine HRd.pbind ?_
  | refine HRd.bind (HRd.of_pe (by rdie)) (fun _ _ => ?_)
  | dsimp only
  | split))

set_option hygiene false in
/-- A branch whose cap is an extension cap: contradiction with `hnx`. -/
local macro "ab" : tactic => `(tactic| (exfalso; rename_i h; exact hnx (by rw [h]; exact True.intro)))

/-! ## The spec arch decode -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`archDecodeInvocation` is performable** (no extension cap, the unmap slot holds the cap). -/
theorem epda_spec {σ : State Unit} {ac : ArchCap} {label : Data} {args : List Data} {xs : CapRef} {cte : CslotPtr}
    {ec : List (Cap × CslotPtr)} (hc : ¬ IsExtCap (.archObjectCap ac))
    (hS : ∃ o, σ.kheap cte.1 = some o ∧ capOf o cte.2 = some (.archObjectCap ac)) :
    HRd σ (epa_ArchOk σ) (archDecodeInvocation (Z := Unit) label args xs cte ac ec) := by
  cases ac with
  | ext e => exact absurd trivial hc
  | vcpuCap v => exact absurd trivial hc
  | pageTableCap p t m =>
    cases t with
    | vsRootPtT => simp only [archDecodeInvocation, decodeVspaceInvocation, decodeVsInvFlush]; hr
    | normalPtT => simp only [archDecodeInvocation, decodePageTableInvocation, decodePtInvMap]; hr
  | frameCap p r sz dev m =>
    simp only [archDecodeInvocation, decodeFrameInvocation, decodeFrInvMap, decodeFrInvFlush]; hr
  | asidControlCap => simp only [archDecodeInvocation, decodeAsidControlInvocation]; hr
  | asidPoolCap p b => simp only [archDecodeInvocation, decodeAsidPoolInvocation]; hr
  | sgiSignalCap i t =>
    simp only [archDecodeInvocation, decodeSgiSignalInvocation]; hr
  | smcCap b => simp only [archDecodeInvocation, decodeSmcInvocation]; hr

/-! ## FL4's arch decode -/

theorem epda_specArm {σ : State Unit} {ac : ArchCap} {label : Data} {args : List Data} {xs : CapRef} {cte : CslotPtr}
    {ec : List (Cap × CslotPtr)} (hc : ¬ IsExtCap (.archObjectCap ac))
    (hS : ∃ o, σ.kheap cte.1 = some o ∧ capOf o cte.2 = some (.archObjectCap ac)) :
    HRd σ (epa_Fl4ArchOk σ) (NonDetE.liftME Fl4ArchInvocation.spec
      (archDecodeInvocation (Z := Unit) label args xs cte ac ec)) :=
  HRd.liftME (epda_spec hc hS) (fun _ h => h)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem epda_fl4Arch {σ : State Unit} (hN : NE σ) (calling : Bool) (l : Fl4Label) (args : List Data) (xs : CapRef)
    (cte : CslotPtr) (ac : ArchCap) (ec : List (Cap × CslotPtr)) (hc : ¬ IsExtCap (.archObjectCap ac))
    (hx : ∀ c ∈ ec, ¬ IsExtCap c.1)
    (hS : ∃ o, σ.kheap cte.1 = some o ∧ capOf o cte.2 = some (.archObjectCap ac)) :
    HRd σ (epa_Fl4ArchOk σ) (fl4ArchDecodeInvocation (Z := Unit) calling l args xs cte ac ec) := by
  unfold fl4ArchDecodeInvocation
  dsimp only
  cases ac with
  | ext e => exact absurd trivial hc
  | vcpuCap v => exact absurd trivial hc
  | frameCap p r sz dev mapped =>
    dsimp only
    refine epda_ite (fun _ => ?_) (fun _ => epda_ite (fun _ => ?_) (fun _ => epda_ite (fun _ => ?_)
      (fun _ => epda_ite (fun h4 => ?_) (fun _ => epda_ite (fun _ => ?_) (fun _ => ?_)))))
    · exact HRd.liftME (P := fun _ => True) (HRd.of_pe (by rdie)) (fun _ _ => trivial)
    · split
      all_goals first
        | refine HRd.bind (P := fun k => k = none) (epda_extKind hN _) (fun k hk => ?_)
        | refine HRd.bind (P := fun k => k = none) (HRd.pure rfl) (fun k hk => ?_)
      all_goals (subst hk; dsimp only)
      all_goals exact HRd.liftME (P := fun _ => True) (HRd.of_pe (by rdie)) (fun _ _ => trivial)
    · split
      all_goals first
        | refine HRd.bind (P := fun k => k = none) (epda_extKind hN _) (fun k hk => ?_)
        | refine HRd.bind (P := fun k => k = none) (HRd.pure rfl) (fun k hk => ?_)
      all_goals (subst hk; dsimp only)
      all_goals refine HRd.liftME (P := epa_ArchOk σ) ?_ (fun _ h => h)
      all_goals (unfold decodeFl4FrInvFlush fl4FrFlushFrame; dsimp only; hr)
    · have hnx := hx _ (epdt_get ec 0 h4.2.2)
      try dsimp only
      split
      · ab
      · ab
      · exact epda_specArm hc hS
    · split
      · refine HRd.bind (P := fun k => k = none) (epda_extKind hN _) (fun k hk => ?_)
        subst hk
        exact epda_specArm hc hS
      · exact epda_specArm hc hS
    · exact epda_specArm hc hS
  | pageTableCap p t mapped =>
    cases t with
    | vsRootPtT =>
      dsimp only
      refine epda_ite (fun _ => ?_) (fun _ => epda_specArm hc hS)
      refine HRd.liftME (P := epa_ArchOk σ) ?_ (fun _ h => h)
      unfold decodeFl4VsInvFlush fl4VsFlushFrame
      dsimp only
      hr
    | normalPtT =>
      dsimp only
      refine epda_ite (fun h => ?_) (fun _ => epda_ite (fun _ => ?_) (fun _ => epda_specArm hc hS))
      · have hnx := hx _ (epdt_get ec 0 h.2.2)
        try dsimp only
        split
        · ab
        · exact epda_specArm hc hS
      · split
        · refine HRd.bind (P := fun k => k = none) (epda_extKind hN _) (fun k hk => ?_)
          subst hk
          exact epda_specArm hc hS
        · exact epda_specArm hc hS
  | asidPoolCap p b =>
    dsimp only
    split
    · exfalso
      exact hx _ (List.mem_cons_self ..) trivial
    · exact epda_specArm hc hS
  | asidControlCap => exact epda_specArm hc hS
  | sgiSignalCap i t => exact epda_specArm hc hS
  | smcCap b => exact epda_specArm hc hS

/-- **FL4's `fl4ArchDecodeInvocation` is performable**: `NE` and the heap are kept and every `ok` result is in the
scope `epa_Fl4ArchOk` of `epa_fl4ArchPerform_ne`. -/
theorem epda_fl4ArchDecodeInv (σ : State Unit) (hN : NE σ) (calling : Bool) (l : Fl4Label) (args : List Data)
    (xs : CapRef) (cte : CslotPtr) (ac : ArchCap) (ec : List (Cap × CslotPtr)) (hc : ¬ IsExtCap (.archObjectCap ac))
    (hx : ∀ c ∈ ec, ¬ IsExtCap c.1)
    (hSlot : ∃ o, σ.kheap cte.1 = some o ∧ capOf o cte.2 = some (.archObjectCap ac)) :
    ∀ x ∈ (ExceptT.run (fl4ArchDecodeInvocation (Z := Unit) calling l args xs cte ac ec) σ).1,
      NE x.2 ∧ x.2.kheap = σ.kheap ∧ ∀ i, x.1 = Except.ok i → epa_Fl4ArchOk x.2 i := by
  intro x hx'
  obtain ⟨h1, h2⟩ := epda_fl4Arch hN calling l args xs cte ac ec hc hx hSlot x hx'
  rw [h1]
  exact ⟨hN, rfl, h2⟩

/-! ## The top-level decode -/

/-- **[S] scope of the perform half** at the state `σ` (`ExtPresKrnA`'s `epk_PerfOk` and `epa_Fl4ArchOk`). -/
def epda_PerfOkAt (σ : State Unit) : Fl4Invocation → Prop
  | .invokeUntyped i => epr_OffInv i
  | .invokeCNode i => epc_CnodeOk i
  | .invokeTCB i => ept_TcbOk i
  | .invokeIRQHandler i => epc_IrqHandlerOk i
  | .invokeSetHighVSpace i => ¬ IsExtCap i.newCap
  | .invokeArchObject i => epa_Fl4ArchOk σ i
  | _ => True

/-- Invocations whose scope does not depend on the state. -/
def epda_NA (inv : Fl4Invocation) : Prop := ∀ σ', epda_PerfOkAt σ' inv

theorem epda_ofHE {σ : State Unit} (hN : NE σ) {m : SEMonad Unit Fl4Invocation} (H : HE epda_NA m) :
    ∀ x ∈ (ExceptT.run m σ).1, NE x.2 ∧ ∀ inv, x.1 = Except.ok inv → epda_PerfOkAt x.2 inv :=
  fun x hx => ⟨(H σ hN x hx).1, fun inv hi => (H σ hN x hx).2 inv hi x.2⟩

theorem epda_decUntyped (label : Data) (args : List Data) (slot : CslotPtr) (cap : Cap) (excaps : List Cap)
    (h : ∀ a, args[0]? = some a → epd_TypeOff a) :
    HE epr_OffInv (fl4DecodeUntypedInvocationVirt (Z := Unit) label args slot cap excaps) := by
  by_cases hl : args = []
  · subst hl
    unfold fl4DecodeUntypedInvocationVirt
    split_ifs
    · exact HE.throw _
    · unfold fl4DecodeUntypedInvocation decodeUntypedInvocationWith
      refine epdt_unlessE (fun _ => ?_)
      exact epdt_whenE (fun hl' => absurd (by simp) hl')
  · obtain ⟨a, ha⟩ : ∃ a, args[0]? = some a := by
      cases args with
      | nil => exact absurd rfl hl
      | cons x xs => exact ⟨x, rfl⟩
    exact epd_decodeUntypedVirt label args slot cap excaps (by rw [ha]; exact h a ha)

/-- The TCB decode, with non-arch results (`epdt_fl4DecodeTcb`). -/
theorem epda_tcb (l : Fl4Label) (args : List Data) (t : ObjRef) (slot : CslotPtr)
    (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) (hx : epdt_ExcOk excaps) :
    HE epda_NA (fl4DecodeTcbInvocation (Z := Unit) l args (.threadCap t) slot excaps buffer) := by
  unfold fl4DecodeTcbInvocation
  split
  · exact epdt_liftME (epdt_fl4Configure args t slot excaps hx) (fun a h _ => h)
  · exact epdt_liftME (epdt_fl4SetSpace args t slot excaps hx) (fun a h _ => h)
  · exact epdt_liftME (P := fun _ => True) (HE.of_pres (by unfold decodeFl4SetFlags; epie)) (fun a _ _ => trivial)
  · exact epdt_liftME (epdt_setHighVSpace _ slot excaps hx) (fun a h _ => h)
  · split
    · rename_i d hd
      refine epdt_liftME (P := fun _ => True) (HE.of_pres ?_) (fun a _ _ => trivial)
      unfold decodeFl4TcbExt? at hd
      split at hd <;> first
        | (cases hd; unfold decodeFl4FpuTransfer; epie)
        | (cases hd; unfold decodeFl4SetTimer; epie)
        | (cases hd; unfold decodeFl4SetPacKeys; epie)
        | (cases hd)
    · exact epdt_liftME (epdt_decodeTcb _ args t slot excaps hx) (fun a h _ => h)
  · exact epdt_liftME (epdt_decodeTcb _ args t slot excaps hx) (fun a h _ => h)

set_option maxHeartbeats 2000000 in
theorem epda_dom (l : Data) (a : List Data) (e : List (Cap × CslotPtr)) :
    PresE NeR (decodeDomainInvocation (Z := Unit) l a e) := by unfold decodeDomainInvocation; epie

set_option maxHeartbeats 2000000 in
theorem epda_sc (l : Data) (sc : ObjRef) (e : List Cap) :
    PresE NeR (decodeSchedContextInvocation (Z := Unit) l sc e) := by unfold decodeSchedContextInvocation; epie

set_option maxHeartbeats 2000000 in
theorem epda_scc (l : Data) (a : List Data) (e : List Cap) :
    PresE NeR (decodeFl4SchedControlInvocation (Z := Unit) l a e) := by unfold decodeFl4SchedControlInvocation; epie

set_option maxHeartbeats 2000000 in
theorem epda_irqc (l : Fl4Label) (a : List Data) (s : CslotPtr) (e : List Cap) :
    PresE NeR (decodeFl4IrqControl (Z := Unit) l a s e) := by unfold decodeFl4IrqControl; epie

set_option maxHeartbeats 2000000 in
/-- **`fl4DecodeInvocation` is performable**: from an `NE` state, with the invoked cap and the extra caps no
extension caps, the type word off the gate and the cap's slot holding it, every `ok` outcome is in `epda_PerfOkAt`. -/
theorem epda_fl4DecodeInv (σ : State Unit) (hN : NE σ) (calling firstPhase : Bool) (label : Data) (args : List Data)
    (cptr : CapRef) (slot : CslotPtr) (cap : Cap) (extracaps : List (Cap × CslotPtr)) (buffer : Option ObjRef)
    (hT : ∀ a, args[0]? = some a → dataToNat a ∉ ({0, 12, 13, 14} : Set Nat)) (hc : ¬ IsExtCap cap)
    (hx : ∀ c ∈ extracaps, ¬ IsExtCap c.1)
    (hS : ∃ o, σ.kheap slot.1 = some o ∧ capOf o slot.2 = some cap) :
    ∀ x ∈ (ExceptT.run (fl4DecodeInvocation (Z := Unit) calling firstPhase label args cptr slot cap extracaps buffer) σ).1,
      NE x.2 ∧ ∀ inv, x.1 = Except.ok inv → epda_PerfOkAt x.2 inv := by
  have hmap : ∀ c ∈ extracaps.map Prod.fst, ¬ IsExtCap c := by
    intro c hc'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc'
    exact hx d hd
  have hTO : ∀ a, args[0]? = some a → epd_TypeOff a := fun a ha =>
    ⟨fun e => hT a ha (by simp [e]), fun e => hT a ha (by simp [e]), fun e => hT a ha (by simp [e]),
      fun e => hT a ha (by simp [e])⟩
  unfold fl4DecodeInvocation
  dsimp only
  cases cap
  case endpointCap ptr badge rights =>
    exact epda_ofHE hN (HE.ite' (HE.pure fun _ => trivial) (HE.throw _))
  case notificationCap ptr badge rights =>
    exact epda_ofHE hN (HE.ite' (HE.pure fun _ => trivial) (HE.throw _))
  case replyCap reply rights => exact epda_ofHE hN (HE.pure fun _ => trivial)
  case irqControlCap =>
    exact epda_ofHE hN (epdt_liftME (P := fun _ => True) (HE.of_pres (epda_irqc _ _ _ _))
      (fun _ _ _ => trivial))
  case irqHandlerCap irq =>
    exact epda_ofHE hN (epdt_liftME (epd_decodeIrqHandler _ irq extracaps hx) (fun _ h _ => h))
  case threadCap ptr =>
    exact epda_ofHE hN (HE.ite' (HE.throw _) (epda_tcb _ args ptr slot extracaps buffer hx))
  case domainCap =>
    exact epda_ofHE hN (HE.ite' (HE.throw _) (epdt_liftME (P := fun _ => True)
      (HE.of_pres (epda_dom _ _ _)) (fun _ _ _ => trivial)))
  case schedContextCap sc sz =>
    exact epda_ofHE hN (HE.ite' (HE.throw _) (epdt_liftME (P := fun _ => True)
      (HE.of_pres (epda_sc _ _ _)) (fun _ _ _ => trivial)))
  case schedControlCap =>
    exact epda_ofHE hN (HE.ite' (HE.throw _) (epdt_liftME (P := fun _ => True)
      (HE.of_pres (epda_scc _ _ _)) (fun _ _ _ => trivial)))
  case cnodeCap ptr bits g =>
    exact epda_ofHE hN (HE.ite' (HE.throw _) (epdt_liftME (epd_decodeCnode _ args _ _) (fun _ h _ => h)))
  case untypedCap dev ptr sz fi =>
    exact epda_ofHE hN (epdt_liftME (epda_decUntyped _ args slot _ _ hTO) (fun _ h _ => h))
  case archObjectCap archCap =>
    intro x hx'
    obtain ⟨h1, h2⟩ := HRd.liftME (P := epa_Fl4ArchOk σ) (Q := epda_PerfOkAt σ) (f := Fl4Invocation.invokeArchObject)
      (epda_fl4Arch hN calling _ args cptr slot archCap extracaps hc hx hS) (fun _ h => h) x hx'
    rw [h1]
    exact ⟨hN, h2⟩
  all_goals exact epda_ofHE hN (HE.throw _)

end

end Fl4ProofsA64.P3.Sched
