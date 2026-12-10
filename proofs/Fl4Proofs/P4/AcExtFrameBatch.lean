/-
P4 (DESIGN.md §9), x86: **`frameBatchArm`**, the `FrameBatchArm` hook (`AcArchPerform`; the FL4 `X86PML4FrameBatch` arm). Premises:
`mayEditReadyQueues`, `ArchFinHyp` (the ASID tag class of the policy), `PasRefined` and `FinK''` of the state the call starts in.
Proof: rewriting a held frame cap keeps `FinK''` (`FinK''.setPage`); `VsRoot` (the batch's PML4 is still the root of its ASID, needed because
`unmapPageUnflushed` does no ASID lookup) survives every write of the loop (`capDelete_page_root`); the loop invariant `FbI` through the three
entry ops (`fbEntry_inv`) and the loop (`fbRun_inv`); the decode facts (`decodeFrameBatch_facts`).
-/
import Fl4Proofs.P4.AcArchPerform
import Fl4Proofs.P4.AcVsFin
import Fl4Proofs.P4.AcFinThread
import Fl4Proofs.P4.AcFinKppCarry

set_option maxHeartbeats 1000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L}

/-! ## Rewriting a held frame cap keeps `FinK''` -/

theorem FinK''.setPage {σ : State Unit} (h : FinK'' σ) {slot : CslotPtr} {dev : Bool} {p : ObjRef} {R R' : CapRights}
    {mt mt' : VMMapType} {sz : VMPageSize} {m m' : Option (Asid × VSpaceRef)}
    (hav : Avail σ (.archObjectCap (.pageCap dev p R mt sz m))) (hva : VaBound (.archObjectCap (.pageCap dev p R' mt' sz m')))
    {x : Unit × State Unit} (hx : x ∈ ((setCap (.archObjectCap (.pageCap dev p R' mt' sz m')) slot : SMonad Unit Unit) σ).1) :
    FinK'' x.2 := by
  obtain ⟨ok, a⟩ := setCap_keep hx
  have named : ∀ c, Avail x.2 c → (∀ ac, c ≠ .archObjectCap ac) → Avail σ c := fun c hv hn =>
    (a c hv).elim (fun e => absurd e (hn _)) id
  have hk : FinK x.2 := h.k.keep2 ok
    { ep := fun q ⟨b, r, hv⟩ => ⟨b, r, named _ hv (fun _ e => by cases e)⟩
      ntfn := fun q ⟨b, r, hv⟩ => ⟨b, r, named _ hv (fun _ e => by cases e)⟩
      reply := fun q ⟨rr, hv⟩ => ⟨rr, named _ hv (fun _ e => by cases e)⟩
      frame := fun sl d q Q t s md hh hc => by
        rcases a _ ⟨sl, hh, hc⟩ with e | ⟨sl0, h0, c0⟩
        · injection e with e'
          injection e' with _ e2 _ _ e5 _
          obtain ⟨sl0, h0, c0⟩ := hav
          rw [e2, e5]
          exact h.k.frame sl0 _ _ _ _ _ _ h0 c0
        · exact h.k.frame sl0 _ _ _ _ _ _ h0 c0
      va := fun c hv => (a c hv).elim (fun e => e ▸ hva) (h.k.capVa c) }
  refine ⟨⟨hk, h.blk.of_BR (KBb.setCap _ slot σ x hx)⟩, ?_⟩
  obtain ⟨o, yk, a'⟩ := CIns.setCap (new := .archObjectCap (.pageCap dev p R' mt' sz m')) slot (fun _ => rfl) σ x hx
  have nt : ∀ q z, x.2.kheap q = some (.notification z) ↔ σ.kheap q = some (.notification z) :=
    fun q z => o q _ (by simp) (by simp)
  have sch : ∀ q y k, x.2.kheap q = some (.schedContext y k) ↔ σ.kheap q = some (.schedContext y k) :=
    fun q y k => o q _ (by simp) (by simp)
  have L := h.links
  refine ⟨fun sc y k n h1 hne h2 => ?_, fun q ⟨b, r, av⟩ z sc y k h1 h2 h3 => ?_, fun sc n av => ?_, L.yl.keep yk⟩
  · obtain ⟨z, hz, e⟩ := L.scNtfn sc y k n ((sch _ _ _).1 h1) hne h2
    exact ⟨z, (nt _ _).2 hz, e⟩
  · have nm : NamedNtfn σ q := ⟨b, r, named _ av (fun _ e => by cases e)⟩
    exact L.ntfnSc q nm z sc y k ((nt _ _).1 h1) h2 ((sch _ _ _).1 h3)
  · exact L.noIdleSc sc n (named _ av (fun _ e => by cases e))

/-! ## The ASID root stays -/

/-- `p` is the root the ASID table names for `a`. -/
def VsRoot (a : Asid) (p : ObjRef) (σ : State Unit) : Prop :=
  ∃ pl f, σ.archState.x64AsidTable (asidHighBitsOf a) = some pl ∧ σ.kheap pl = some (.archObj (.asidPool f)) ∧
    nativeAsidRoot (f (asidLowBitsOf a)) = some p

theorem VsRoot.walk {σ : State Unit} {a : Asid} {p : ObjRef} (h : VsRoot a p σ) (hp : PasRefined aag σ) (hk : FinK σ)
    (ha : aag.asidAbs a = aag.subject) : WalkAt aag σ p := by
  obtain ⟨pl, f, ht, hf, hn⟩ := h
  have hlk := hp.asids _ _ _ (StateAsidsToPolicy.lookup a pl p ht ⟨f, hf, hn⟩)
  rw [ha] at hlk
  exact ⟨.root pl p _ (.pool _ pl f ht hf) hf ⟨_, hn⟩, aligned_mod (hk.rootAligned _ pl _ p ht hf ⟨_, hn⟩),
    (hp.wf.1 _ hlk).symm⟩

/-- The ASID table and every ASID pool are kept. -/
def RootK (σ σ' : State Unit) : Prop :=
  σ'.archState.x64AsidTable = σ.archState.x64AsidTable ∧
    ∀ q f, σ.kheap q = some (.archObj (.asidPool f)) → σ'.kheap q = some (.archObj (.asidPool f))

theorem RootK.refl (σ : State Unit) : RootK σ σ := ⟨rfl, fun _ _ h => h⟩

theorem RootK.trans {a b c : State Unit} (h1 : RootK a b) (h2 : RootK b c) : RootK a c :=
  ⟨h2.1.trans h1.1, fun q f h => h2.2 q f (h1.2 q f h)⟩

theorem VsRoot.keep {σ σ' : State Unit} {a : Asid} {p : ObjRef} (h : VsRoot a p σ) (k : RootK σ σ') : VsRoot a p σ' := by
  obtain ⟨pl, f, ht, hf, hn⟩ := h
  exact ⟨pl, f, by rw [k.1]; exact ht, k.2 pl f hf, hn⟩

theorem RootK.upd {σ : State Unit} {b : ObjRef} {old new : KernelObject} (h : σ.kheap b = some old)
    (hn : ∀ f, old ≠ .archObj (.asidPool f)) : RootK σ (updHeap σ b new) := by
  refine ⟨rfl, fun q f hq => ?_⟩
  have hqb : q ≠ b := by
    rintro rfl
    rw [h] at hq
    exact hn f (Option.some.inj hq)
  simpa [updHeap, Function.update_of_ne hqb] using hq

def RK {α : Type} (m : SMonad Unit α) : Prop := ∀ σ, ∀ x ∈ (m σ).1, RootK σ x.2

theorem RK.ofKH {α : Type} {m : SMonad Unit α} (h : KH m) : RK m := fun σ x hx =>
  have e := h σ x hx
  ⟨e.2, fun q f hq => by rw [e.1]; exact hq⟩

theorem RK.ofRO {α : Type} (m : SMonad Unit α) [h : IsRO m] : RK m := fun σ x hx => by
  rw [h.ro σ x hx]; exact RootK.refl _

theorem RK.bind {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : RK m) (h2 : ∀ a, RK (f a)) :
    RK (m >>= f) := fun σ x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact (h1 σ y hy).trans (h2 y.1 y.2 x hx')

theorem RK.bindE {ε α β : Type} {m : NonDetE (State Unit) ε α} {f : α → NonDetE (State Unit) ε β}
    (h1 : RK (α := Except ε α) m) (h2 : ∀ a, RK (α := Except ε β) (f a)) :
    RK (α := Except ε β) (m >>= f : NonDetE (State Unit) ε β) := fun σ x hx => by
  rcases bindE_mem hx with ⟨a, s1, g1, g2⟩ | ⟨e, s1, g1, rfl⟩
  · exact (h1 σ (.ok a, s1) g1).trans (h2 a s1 x g2)
  · exact h1 σ (.error e, s1) g1

theorem RK.roE {ε α : Type} (m : NonDetE (State Unit) ε α) [h : IsROE m] : RK (α := Except ε α) m := fun σ x hx => by
  rw [h.ro σ x hx]; exact RootK.refl _

theorem RK.liftE {ε α : Type} {m : SMonad Unit α} (h : RK m) :
    RK (α := Except ε α) (NonDetE.liftE m : NonDetE (State Unit) ε α) := fun σ x hx => by
  obtain ⟨a, s', ha, rfl⟩ := liftE_mem hx
  exact h σ (a, s') ha

theorem RK.setCap (c : Cap) (slot : CslotPtr) : RK (Fl4Spec.setCap c slot : SMonad Unit Unit) := fun σ x hx => by
  obtain ⟨p, cref⟩ := slot
  obtain ⟨ko, ko', hk, hup, e⟩ := setCap_mem hx
  rw [e]
  exact RootK.upd hk (fun f h => by subst h; cases ko' <;> simp only [CapSlotUpd] at hup)

theorem RK.storePte (p : ObjRef) (e : PTE) : RK (Fl4Spec.storePte p e : SMonad Unit Unit) := fun σ x hx => by
  obtain ⟨t, hk, rfl⟩ := storePte_mem hx
  exact RootK.upd hk (fun f h => by cases h)

theorem RK.storePde (p : ObjRef) (e : PDE) : RK (Fl4Spec.storePde p e : SMonad Unit Unit) := fun σ x hx => by
  obtain ⟨t, hk, h⟩ := storePde_mem hx
  rw [h]
  exact RootK.upd hk (fun f h => by cases h)

theorem RK.storePdpte (p : ObjRef) (e : PDPTE) : RK (Fl4Spec.storePdpte p e : SMonad Unit Unit) := fun σ x hx => by
  obtain ⟨t, hk, h⟩ := storePdpte_mem hx
  rw [h]
  exact RootK.upd hk (fun f h => by cases h)

theorem RK.capInsert (newCap : Cap) (src dest : CslotPtr) : RK (Fl4Spec.capInsert newCap src dest : SMonad Unit Unit) := by
  unfold Fl4Spec.capInsert Fl4Spec.setUntypedCapAsFull Fl4Spec.updateCdt
  have ro : ∀ {α : Type} {m : SMonad Unit α}, KH m → RK m := fun h => RK.ofKH h
  refine RK.bind (ro fun σ x hx => by rw [(getCap_memC hx).2]; exact HeapSame.refl _) fun srcCap =>
    RK.bind (ro (KH.pure _)) fun _ =>
    RK.bind (ro fun σ x hx => by rw [(getCap_memC hx).2]; exact HeapSame.refl _) fun _ =>
    RK.bind (ro fun σ x hx => by rw [hx.2]; exact HeapSame.refl _) fun _ =>
    RK.bind ?_ fun _ => RK.bind (RK.setCap _ _) fun _ => RK.bind (ro (KH.gets _)) fun _ =>
    RK.bind (ro (KH.pure _)) fun _ => RK.bind (ro (KH.gets _)) fun _ => RK.bind (ro (KH.gets _)) fun _ =>
    RK.bind (RK.bind (ro (KH.gets _)) fun _ => ro fun σ x hx => by rw [setCdt_mem hx]; exact ⟨rfl, rfl⟩) fun _ =>
    RK.bind (ro (KH.doExtendedOp _)) fun _ => ro fun σ x hx => by rw [setOriginal_mem hx]; exact ⟨rfl, rfl⟩
  split
  · exact RK.setCap _ _
  · exact ro (KH.pure _)

theorem RK.emptySlot (slot : CslotPtr) (cl : Cap) : RK (Fl4Spec.emptySlot slot cl : SMonad Unit Unit) := by
  unfold Fl4Spec.emptySlot
  have ro : ∀ {α : Type} {m : SMonad Unit α}, KH m → RK m := fun h => RK.ofKH h
  refine RK.bind (ro fun σ x hx => by rw [(getCap_memC hx).2]; exact HeapSame.refl _) fun c => ?_
  split
  · exact ro (KH.pure _)
  refine RK.bind (ro (KH.gets _)) fun _ => RK.bind (ro (KH.gets _)) fun _ => RK.bind (ro (KH.pure _)) fun _ =>
    RK.bind (ro fun σ x hx => by rw [setCdt_mem hx]; exact ⟨rfl, rfl⟩) fun _ =>
    RK.bind (ro (KH.doExtendedOp _)) fun _ =>
    RK.bind (ro fun σ x hx => by rw [setOriginal_mem hx]; exact ⟨rfl, rfl⟩) fun _ =>
    RK.bind (RK.setCap _ _) fun _ => ro fun σ x hx => postCapDeletion_kheap hx

instance roGetPte (p : ObjRef) : IsRO (getPte (Z := Unit) p) := by unfold Fl4Spec.getPte Fl4Spec.getPt; roe0
instance roGetPde (p : ObjRef) : IsRO (getPde (Z := Unit) p) := by unfold Fl4Spec.getPde Fl4Spec.getPd; roe0
instance roGetPdpte (p : ObjRef) : IsRO (getPdpte (Z := Unit) p) := by unfold Fl4Spec.getPdpte Fl4Spec.getPdpt; roe0

theorem RK.unmapPage (sz : VMPageSize) (a : Asid) (v : VSpaceRef) (p : ObjRef) :
    RK (Fl4Spec.unmapPage sz a v p : SMonad Unit Unit) := fun σ x hx => by
  unfold Fl4Spec.unmapPage at hx
  obtain ⟨r, s1, h1, hs⟩ := catch_ret_mem hx
  rw [hs]
  refine (?_ : RK (α := Except LookupFailure Unit) _) σ (r, s1) h1
  refine RK.bindE (RK.roE _) fun vs => ?_
  cases sz <;> dsimp only
  · exact RK.bindE (RK.roE _) fun _ => RK.bindE (RK.liftE (RK.ofRO _)) fun _ => RK.bindE (RK.roE _) fun _ =>
      RK.bindE (RK.liftE (RK.storePte _ _)) fun _ => RK.liftE (RK.ofKH (KH.doMachineOp _))
  · exact RK.bindE (RK.roE _) fun _ => RK.bindE (RK.liftE (RK.ofRO _)) fun _ => RK.bindE (RK.roE _) fun _ =>
      RK.bindE (RK.liftE (RK.storePde _ _)) fun _ => RK.liftE (RK.ofKH (KH.doMachineOp _))
  · exact RK.bindE (RK.roE _) fun _ => RK.bindE (RK.liftE (RK.ofRO _)) fun _ => RK.bindE (RK.roE _) fun _ =>
      RK.bindE (RK.liftE (RK.storePdpte _ _)) fun _ => RK.liftE (RK.ofKH (KH.doMachineOp _))

/-! ## Deleting a frame cap keeps the root -/

/-- The slot holds a frame cap or nothing. -/
def PageSlot (σ : State Unit) (slot : CslotPtr) : Prop :=
  ∀ c, capsOfState σ slot = some c → c = .nullCap ∨ isPageCap c = true

theorem capDelete_page_root {slot : CslotPtr} {σ : State Unit} (hs : PageSlot σ slot) {y : Except Unit Unit × State Unit}
    (hy : y ∈ (capDelete slot σ).1) : RootK σ y.2 := by
  let P : RecDelCall → State Unit → Except Unit (Bool × Cap) × State Unit → Prop := fun c s z =>
    match c with
    | .cTEDeleteCall sl _ => PageSlot s sl → RootK s z.2
    | .finaliseSlotCall sl _ => PageSlot s sl → RootK s z.2
    | _ => True
  have step : ∀ c s z, z ∈ ((recDelFG Fl4Spec.finaliseCap (fun c' s' => ({w | P c' s' w}, True)) c).run s).1 → P c s z := by
    intro c s z hz
    cases c with
    | cTEDeleteCall sl e =>
      intro hps
      change z ∈ (recDelFG Fl4Spec.finaliseCap (fun c' s' => ({w | P c' s' w}, True)) (.cTEDeleteCall sl e) s).1 at hz
      unfold recDelFG withoutPreemption at hz
      rcases bindE_mem hz with ⟨a, s1, h1, h2⟩ | ⟨er, s1, h1, rfl⟩
      · have r1 : RootK s s1 := (show P (.finaliseSlotCall sl e) s (.ok a, s1) from h1) hps
        obtain ⟨success, cl⟩ := a
        have rest : RK (α := Except Unit (Bool × Cap)) (NonDetE.liftE (NonDet.when (e = true ∨ success = true)
            (Fl4Spec.emptySlot sl cl)) >>= fun _ => NonDetE.returnOk undefined : NonDetE (State Unit) Unit (Bool × Cap)) := by
          refine RK.bindE (RK.liftE ?_) fun _ => RK.roE _
          unfold NonDet.when
          split
          · exact RK.emptySlot _ _
          · exact RK.ofKH (KH.pure _)
        exact r1.trans (rest s1 z h2)
      · exact (show P (.finaliseSlotCall sl e) s (.error er, s1) from h1) hps
    | finaliseSlotCall sl e =>
      intro hps
      change z ∈ (recDelFG Fl4Spec.finaliseCap (fun c' s' => ({w | P c' s' w}, True)) (.finaliseSlotCall sl e) s).1 at hz
      unfold recDelFG withoutPreemption at hz
      rcases bindE_mem hz with ⟨cap, s1, h1, h2⟩ | ⟨er, s1, h1, -⟩
      swap
      · obtain ⟨_, _, _, e2⟩ := liftE_mem h1; cases e2
      obtain ⟨cap', s1', h1', e1⟩ := liftE_mem h1
      cases e1
      obtain ⟨hcap, es⟩ := getCap_memC h1'
      dsimp only at hcap es
      subst es
      by_cases hn : cap = .nullCap
      · rw [if_pos hn] at h2
        rw [returnOkE_mem h2]; exact RootK.refl _
      rw [if_neg hn] at h2
      have hpc : isPageCap cap = true := (hps cap hcap).resolve_left hn
      rcases bindE_mem h2 with ⟨fin, s2, h3, h4⟩ | ⟨er, s2, h3, -⟩
      swap
      · obtain ⟨_, _, _, e2⟩ := liftE_mem h3; cases e2
      obtain ⟨fin', s2', h3', e3⟩ := liftE_mem h3
      cases e3
      have es2 : s2 = s1 := (inferInstance : IsRO (isFinalCap (Z := Unit) cap)).ro s1 _ h3'
      rw [es2] at h4
      obtain ⟨ac, rfl⟩ : ∃ ac, cap = .archObjectCap ac := by
        cases cap <;> simp [isPageCap] at hpc
        exact ⟨_, rfl⟩
      cases ac <;> simp [isPageCap] at hpc
      rename_i d q Q t sz md
      have fa : ∀ w s3, (w, s3) ∈ (Fl4Spec.finaliseCap (.archObjectCap (.pageCap d q Q t sz md)) fin s1).1 →
          w = (.nullCap, .nullCap) ∧ RootK s1 s3 := by
        intro w s3 hw
        change (w, s3) ∈ (archFinaliseCap (.pageCap d q Q t sz md) fin s1).1 at hw
        cases md with
        | none =>
          have e := pure_mem (show (w, s3) ∈ ((pure (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) s1).1 by
            cases fin <;> exact hw)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact ⟨rfl, RootK.refl _⟩
        | some av =>
          obtain ⟨a, v⟩ := av
          have hw' : (w, s3) ∈ ((Fl4Spec.unmapPage sz a v q >>= fun _ => pure (Cap.nullCap, Cap.nullCap) :
              SMonad Unit (Cap × Cap)) s1).1 := by cases fin <;> exact hw
          obtain ⟨⟨u, s4⟩, g1, g2⟩ := bind_mem hw'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_mem g2)
          exact ⟨rfl, RK.unmapPage _ _ _ _ s1 (u, s3) g1⟩
      rcases bindE_mem h4 with ⟨w, s3, h5, h6⟩ | ⟨er, s3, h5, -⟩
      swap
      · obtain ⟨_, _, _, e2⟩ := liftE_mem h5; cases e2
      obtain ⟨w', s3', h5', e5⟩ := liftE_mem h5
      cases e5
      obtain ⟨rfl, rk⟩ := fa _ _ h5'
      dsimp only at h6
      rw [if_pos (show capRemoveable .nullCap sl from trivial)] at h6
      rw [returnOkE_mem h6]
      exact rk
    | reduceZombieCall _ _ _ => trivial
  unfold capDelete at hy
  have key : ∀ r s1, (r, s1) ∈ (recDel (Z := Unit) (.cTEDeleteCall slot true) σ).1 → RootK σ s1 := fun r s1 h =>
    (rd_inductG (Fn := Fl4Spec.finaliseCap) P step (show RDG Fl4Spec.finaliseCap _ σ (r, s1) from h)) hs
  rcases bindE_mem hy with ⟨v, s1, h1, h2⟩ | ⟨er, s1, h1, rfl⟩
  · rw [returnOkE_mem h2]; exact key _ _ h1
  · exact key _ _ h1

/-! ## A slot just written -/

theorem setCap_dest {σ : State Unit} {c : Cap} {slot : CslotPtr} {x : Unit × State Unit}
    (hx : x ∈ ((setCap c slot : SMonad Unit Unit) σ).1) : capsOfState x.2 slot = some c := by
  obtain ⟨p, cref⟩ := slot
  obtain ⟨ko, ko', hk, hup, e⟩ := setCap_mem hx
  rw [e, capsOfState_updHeap, if_pos rfl]
  cases ko <;> cases ko' <;> simp only [CapSlotUpd] at hup
  · obtain ⟨-, rfl, -⟩ := hup
    simp [Fl4Spec.capOf]
  · obtain ⟨i, hi, rfl, rfl⟩ := hup
    interval_cases i <;> rfl

theorem capInsert_dest {σ : State Unit} {new : Cap} {src dest : CslotPtr} {x : Unit × State Unit}
    (hx : x ∈ ((capInsert new src dest : SMonad Unit Unit) σ).1) : capsOfState x.2 dest = some new := by
  unfold Fl4Spec.capInsert at hx
  obtain ⟨y1, -, hx⟩ := bind_mem hx
  obtain ⟨y2, -, hx⟩ := bind_mem hx
  obtain ⟨y3, -, hx⟩ := bind_mem hx
  obtain ⟨y4, -, hx⟩ := bind_mem hx
  obtain ⟨y5, -, hx⟩ := bind_mem hx
  obtain ⟨y6, h6, hx⟩ := bind_mem hx
  have tail : KH (do
      let isOriginal ← NonDet.gets fun s : State Unit => s.isOriginalCap
      let srcParent ← pure (decide (shouldBeParentOf y1.1 (isOriginal src) new y2.1))
      let srcP ← NonDet.gets fun s : State Unit => s.cdt src
      let destP ← NonDet.gets fun s : State Unit => s.cdt dest
      updateCdt fun cdt => Function.update cdt dest (if srcParent then some src else cdt src)
      doExtendedOp (capInsertExt srcParent src dest srcP destP)
      setOriginal dest y2.1 : SMonad Unit Unit) := by
    unfold Fl4Spec.updateCdt
    exact KH.bind (KH.gets _) fun _ => KH.bind (KH.pure _) fun _ => KH.bind (KH.gets _) fun _ => KH.bind (KH.gets _) fun _ =>
      KH.bind (KH.bind (KH.gets _) fun _ σ x hx => by rw [setCdt_mem hx]; exact ⟨rfl, rfl⟩) fun _ =>
      KH.bind (KH.doExtendedOp _) fun _ σ x hx => by rw [setOriginal_mem hx]; exact ⟨rfl, rfl⟩
  have e := (tail y6.2 x hx).1
  have h := setCap_dest h6
  unfold capsOfState at h ⊢
  rwa [e]

/-! ## The loop invariant -/

structure FbI (aag : PASX L) (a : Asid) (v : ObjRef) (σ0 σ : State Unit) : Prop where
  int : Integrity aag σ0 σ
  pas : PasRefined aag σ
  k : FinK'' σ
  root : VsRoot a v σ

variable {a : Asid} {v : ObjRef} {σ0 : State Unit}

theorem FbI.step {σ σ' : State Unit} (I : FbI aag a v σ0 σ) (h : Integrity aag σ σ' ∧ PasRefined aag σ') (k : FinK'' σ')
    (r : RootK σ σ') : FbI aag a v σ0 σ' :=
  ⟨Integrity.trans I.int h.1, h.2, k, I.root.keep r⟩

theorem FinK''.vsKS {σ σ' : State Unit} (h : FinK'' σ) (s : VsKS σ σ') : FinK'' σ' :=
  ⟨⟨h.k.keep s.1 s.2.1, h.blk.of_BR s.brl.toBR⟩, h.links.of_BRL s.brl⟩

theorem FbI.delete (hm : aag.mayEditReadyQueues) [VsMachP] [FpuBankP] (H : ArchFinHyp aag) {σ : State Unit} (I : FbI aag a v σ0 σ)
    {slot : CslotPtr} (hs : aag.objAbs slot.1 = aag.subject) (hps : PageSlot σ slot) {y : Except Unit Unit × State Unit}
    (hy : y ∈ (capDelete slot σ).1) : FbI aag a v σ0 y.2 := by
  have P := fl4CapDelete_fin (finRest_K'' hm) (archFinOk'' H) (finStable_k'' aag) I.pas I.k hs hy
  exact I.step ⟨P.1, P.2.1⟩ P.2.2 (capDelete_page_root hps hy)

theorem rootK_of_carry {t : ObjRef} {σ σp : State Unit} (C : Carry t σ σp) : RootK σ σp :=
  have h := vsKeep_of_carry C
  ⟨h.table, fun q f hq => (h.obj q (by simp [IsVsObj])).2 hq⟩

/-! ## The deferred unmap -/

theorem catch_pure_mem {ε α : Type} {m : NonDetE (State Unit) ε α} {d : α} {σ : State Unit} {x : α × State Unit}
    (h : x ∈ (NonDetE.catch m (fun _ => (return d : SMonad Unit α)) σ).1) : ∃ r s1, (r, s1) ∈ (m σ).1 ∧ x.2 = s1 := by
  unfold NonDetE.catch at h
  obtain ⟨⟨r, s1⟩, h1, h2⟩ := bind_mem h
  refine ⟨r, s1, h1, ?_⟩
  cases r with
  | ok a => rw [pure_mem h2]
  | error e => rw [pure_mem h2]

theorem unflArm {σ : State Unit} (hp : PasRefined aag σ) {E : Type} {Q : ObjRef → Prop}
    {lk : NonDetE (State Unit) LookupFailure ObjRef} {get : ObjRef → SMonad Unit E} {store : ObjRef → SMonad Unit Unit}
    {c : E → Prop} {inst : ∀ e, Decidable (c e)} (hlk : ∀ y ∈ (lk σ).1, y.2 = σ ∧ ∀ slot, y.1 = .ok slot → Q slot)
    (hget : ∀ slot, Q slot → ∀ y ∈ (get slot σ).1, y.2 = σ)
    (hst : ∀ slot, Q slot → ∀ x ∈ (store slot σ).1, PIVS aag σ x.2 ∧ RootK σ x.2)
    {y : Except LookupFailure Bool × State Unit}
    (h : y ∈ ((do
      let slot ← lk
      let e ← NonDetE.liftE (get slot)
      @NonDetE.unlessE (State Unit) LookupFailure (c e) (inst e) (NonDetE.throwError .invalidRoot)
      NonDetE.liftE (store slot)
      NonDetE.returnOk true : NonDetE (State Unit) LookupFailure Bool) σ).1) : PIVS aag σ y.2 ∧ RootK σ y.2 := by
  have same : y.2 = σ → PIVS aag σ y.2 ∧ RootK σ y.2 := fun e => by rw [e]; exact ⟨PIVS.refl hp, RootK.refl _⟩
  rcases bindE_mem h with ⟨slot, s1, h1, h2⟩ | ⟨e, s1, h1, rfl⟩
  swap
  · exact same (hlk _ h1).1
  obtain ⟨hs1, hq⟩ := hlk _ h1
  have hs1' : s1 = σ := hs1
  have hQ := hq slot rfl
  rw [hs1'] at h2
  rcases bindE_mem h2 with ⟨pe, s2, h3, h4⟩ | ⟨e, s2, h3, -⟩
  swap
  · obtain ⟨_, _, _, e2⟩ := liftE_mem h3; cases e2
  obtain ⟨pe', s3, hg, e3⟩ := liftE_mem h3
  have hs2 : s2 = σ := (Prod.mk.inj e3).2.trans (hget slot hQ _ hg)
  rw [hs2] at h4
  rcases bindE_mem h4 with ⟨u, s4, h5, h6⟩ | ⟨e, s4, h5, rfl⟩
  swap
  · exact same (unlessE_state h5)
  have hs4 : s4 = σ := unlessE_state h5
  rw [hs4] at h6
  rcases bindE_mem h6 with ⟨u2, s5, h7, h8⟩ | ⟨e, s5, h7, -⟩
  swap
  · obtain ⟨_, _, _, e2⟩ := liftE_mem h7; cases e2
  obtain ⟨a, s6, h9, e9⟩ := liftE_mem h7
  cases e9
  rw [returnOkE_mem h8]
  exact hst slot hQ _ h9

theorem unflushed_inv {σ : State Unit} (hp : PasRefined aag σ) (hal : VsAligned σ) {vs vptr pptr : ObjRef} {sz : VMPageSize}
    (hv : WalkAt aag σ vs) (hu : UserPml4 (ucast 9 (getPml4Index vptr))) {x : Bool × State Unit}
    (hx : x ∈ ((unmapPageUnflushed sz vs vptr pptr : SMonad Unit Bool) σ).1) : PIVS aag σ x.2 ∧ RootK σ x.2 := by
  unfold unmapPageUnflushed at hx
  obtain ⟨r, s1, h1, hs⟩ := catch_pure_mem hx
  rw [hs]
  cases sz with
  | x64SmallPage =>
    dsimp only at h1
    have hi : (getPtIndex vptr).toNat < 512 := idx_lt vptr _
    refine unflArm (Q := fun slot => ∃ t, slot = t + (getPtIndex vptr <<< wordSizeBits) ∧ WalkAt aag σ t)
      (c := fun pte => checkMappingPptr pptr (.vmPTE pte) = true) (inst := fun _ => inferInstance) hp
      (fun y hy => lookupPtSlot_walk hp hal hv hu hy) ?_ ?_ h1
    · rintro slot ⟨t, rfl, hw⟩ y hy
      exact (getPte_at hw.al hi hy).1
    · rintro slot ⟨t, rfl, hw⟩ z hz
      obtain ⟨f, hk, -⟩ := storePte_mem hz
      have hbase := slot_base (b := ptBits) rfl hw.al hi
      rw [hbase] at hk
      exact ⟨storePte_step hp hbase hk hw.own hz, RK.storePte _ _ _ _ hz⟩
  | x64LargePage =>
    dsimp only at h1
    have hi : (getPdIndex vptr).toNat < 512 := idx_lt vptr _
    refine unflArm (Q := fun slot => ∃ t, slot = t + (getPdIndex vptr <<< wordSizeBits) ∧ WalkAt aag σ t)
      (c := fun pde => checkMappingPptr pptr (.vmPDE pde) = true) (inst := fun _ => inferInstance) hp
      (fun y hy => lookupPdSlot_walk hp hal hv hu hy) ?_ ?_ h1
    · rintro slot ⟨t, rfl, hw⟩ y hy
      exact (getPde_at hw.al hi hy).1
    · rintro slot ⟨t, rfl, hw⟩ z hz
      obtain ⟨f, hk, -⟩ := storePde_mem hz
      have hbase := slot_base (b := pdBits) rfl hw.al hi
      rw [hbase] at hk
      exact ⟨storePde_step hp hbase hk hw.own hz, RK.storePde _ _ _ _ hz⟩
  | x64HugePage =>
    dsimp only at h1
    have hi : (getPdptIndex vptr).toNat < 512 := idx_lt vptr _
    refine unflArm (Q := fun slot => ∃ t, slot = t + (getPdptIndex vptr <<< wordSizeBits) ∧ WalkAt aag σ t)
      (c := fun pdpte => checkMappingPptr pptr (.vmPDPTE pdpte) = true) (inst := fun _ => inferInstance) hp
      (fun y hy => lookupPdptSlot_walk hp hal hv hu hy) ?_ ?_ h1
    · rintro slot ⟨t, rfl, hw⟩ y hy
      exact (getPdpte_at hw.al hi hy).1
    · rintro slot ⟨t, rfl, hw⟩ z hz
      obtain ⟨f, hk, -⟩ := storePdpte_mem hz
      have hbase := slot_base (b := pdptBits) rfl hw.al hi
      rw [hbase] at hk
      exact ⟨storePdpte_step hp hbase hk hw.own hz, RK.storePdpte _ _ _ _ hz⟩

/-! ## The map of one frame -/

/-- The store of a page map keeps `FinK`'s view, from the state `setCap` leaves. -/
theorem pageMap_ks [VsMachP] {σ : State Unit} (hp : PasRefined aag σ) {ctSlot : CslotPtr} {dev : Bool} {base : ObjRef}
    {R : CapRights} {mt mt' : VMMapType} {sz : VMPageSize} {m0 : Option (Asid × VSpaceRef)} {asid : Asid} {w : VSpaceRef}
    (hs : aag.objAbs ctSlot.1 = aag.subject) (hasid : aag.asidAbs asid = aag.subject)
    (hc0 : capsOfState σ ctSlot = some (.archObjectCap (.pageCap dev base R mt sz m0)))
    {entries : VMPageEntry × ObjRef} {vspace : ObjRef}
    (hent : MapEntryOk aag (.archObjectCap (.pageCap dev base R mt sz m0)) entries) {y : List Data × State Unit}
    (h : y ∈ ((performPageInvocation (.pageMap (.archObjectCap (.pageCap dev base R mt' sz (some (asid, w)))) ctSlot entries vspace) :
      SMonad Unit (List Data)) σ).1) :
    ∃ s1, ((), s1) ∈ ((setCap (.archObjectCap (.pageCap dev base R mt' sz (some (asid, w)))) ctSlot : SMonad Unit Unit) σ).1 ∧
      VsKS s1 y.2 ∧ RootK s1 y.2 := by
  unfold performPageInvocation at h
  dsimp only at h
  obtain ⟨⟨u1, s1⟩, h1, hy⟩ := bind_mem h
  obtain ⟨-, P1, -⟩ := setCap_step hp hs (capPolicy_mapped hp hs hasid hc0) h1
  refine ⟨s1, h1, ?_⟩
  have tail : ∀ (s2 : State Unit) (y : List Data × State Unit), PIVS aag s1 s2 → RootK s1 s2 →
      y ∈ ((do let b ← (pure asid : SMonad Unit Asid); invalidatePageStructureCacheAsid (addrFromPPtr vspace) b; pure [] :
        SMonad Unit (List Data)) s2).1 → VsKS s1 y.2 ∧ RootK s1 y.2 := by
    intro s2 y PS rk h4
    obtain ⟨⟨a1, s3⟩, h5, h6⟩ := bind_mem h4
    have hs3 : s3 = s2 := (Prod.mk.inj (pure_mem h5)).2
    rw [hs3] at h6
    obtain ⟨⟨u7, s7⟩, h7, h8⟩ := bind_mem h6
    have PS2 := psc_step PS.pas h7
    have r2 : RootK s2 s7 := RK.ofKH (KH.doMachineOp _) s2 (u7, s7) h7
    rw [pure_mem h8]
    exact ⟨(PS.then PS2).ks, rk.trans r2⟩
  rcases entries with ⟨e, slot⟩
  cases e with
  | vmPTE pte =>
    obtain ⟨hown, hcov⟩ := hent
    obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem hy
    obtain ⟨t, hk, -⟩ := storePte_mem h3
    exact tail s2 y (storePte_map_step P1 rfl hk hown (fun fr at' r' he => frameEdge_policy hp hs hown hc0 (hcov fr at' r' he)) h3)
      (RK.storePte _ _ s1 _ h3) h4
  | vmPDE pde =>
    obtain ⟨hown, hleaf, hcov⟩ := hent
    obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem hy
    obtain ⟨t, hk, -⟩ := storePde_mem h3
    exact tail s2 y (storePde_map_step P1 rfl hk hown hleaf (fun fr at' r' he => frameEdge_policy hp hs hown hc0 (hcov fr at' r' he)) h3)
      (RK.storePde _ _ s1 _ h3) h4
  | vmPDPTE pdpte =>
    obtain ⟨hown, hleaf, hcov⟩ := hent
    obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem hy
    obtain ⟨t, hk, -⟩ := storePdpte_mem h3
    exact tail s2 y (storePdpte_map_step P1 rfl hk hown hleaf (fun fr at' r' he => frameEdge_policy hp hs hown hc0 (hcov fr at' r' he)) h3)
      (RK.storePdpte _ _ s1 _ h3) h4

/-- `fbMap` keeps `FbI`, and fails without a write. -/
theorem fbMap_inv [VsMachP] {b : Fl4FrameBatchInvocation} (hasid : aag.asidAbs b.asid = aag.subject) {σ : State Unit}
    (I : FbI aag a v σ0 σ) {slot : CslotPtr} (hs : aag.objAbs slot.1 = aag.subject) {w : Data}
    {y : Except SyscallError Unit × State Unit} (hy : y ∈ ((fbMap b slot w : SEMonad Unit Unit) σ).1) :
    FbI aag a v σ0 y.2 ∧ ∀ e, y.1 = .error e → y.2 = σ := by
  have same : y.2 = σ → FbI aag a v σ0 y.2 ∧ ∀ e, y.1 = .error e → y.2 = σ := fun h => ⟨h ▸ I, fun _ _ => h⟩
  unfold fbMap at hy
  rcases bindE_mem hy with ⟨cap, s1, h1, h2⟩ | ⟨er, s1, h1, -⟩
  swap
  · obtain ⟨_, _, _, e2⟩ := liftE_mem h1; cases e2
  obtain ⟨cap', s1', h1', e1⟩ := liftE_mem h1
  cases e1
  have hh := getCap_holder h1'
  obtain ⟨hcap, es⟩ := getCap_memC h1'
  dsimp only at hcap es
  subst es
  split at h2
  swap
  · exact same (by rw [throwE_mem h2])
  rename_i dev p R mt sz m
  rcases bindE_mem h2 with ⟨u, s2, h3, h4⟩ | ⟨er, s2, h3, rfl⟩
  swap
  · exact same ((inferInstance : IsROE (NonDetE.whenE (m.isSome ∧ mt = .vmEptMap)
      (NonDetE.throwError (SyscallError.invalidCapability 0)) : SEMonad Unit Unit)).ro _ _ h3)
  obtain ⟨-, es2⟩ := whenE_throw_ok h3
  rw [es2] at h4
  rcases bindE_mem h4 with ⟨iv, s3, h5, h6⟩ | ⟨er, s3, h5, rfl⟩
  swap
  · exact same ((roe_decodePageInvocation _ _ _ _ _).ro _ _ h5)
  have es3 : s3 = s1 := (roe_decodePageInvocation _ _ _ _ _).ro _ _ h5
  rw [es3] at h5 h6
  have hasids : ∀ c ∈ [((Cap.archObjectCap (.pml4Cap b.vspace (some b.asid))), slot)], ∀ r a', c.1 = .archObjectCap (.pml4Cap r (some a')) →
      aag.asidAbs a' = aag.subject := fun c hc r a' e => by
    rw [List.mem_singleton] at hc
    subst hc
    cases e
    exact hasid
  have hvu : ∀ a' w', m = some (a', w') → UserPml4 (ucast 9 (getPml4Index w')) := fun a' w' e => by
    subst e
    exact I.k.k.capVa _ ⟨slot, hh, hcap⟩ _ a' w' rfl ⟨rfl, rfl⟩
  have hm : invocationType fbPageMapLabel = .archInvocationLabel .x64PageMap := by
    rw [invocationType_eq]
    first | rfl | decide
  obtain ⟨-, asid', vaddr, pml4, pslot, rest, entries, hex, hiv, hok, hu⟩ :=
    decodePage_map_facts (xs := ([] : CapRef)) I.pas I.k.k.vsAligned I.k.k.rootAligned hasids hvu hm h5
  cases hex
  subst hiv
  dsimp only at h6
  rcases bindE_mem h6 with ⟨u4, s4, h7, h8⟩ | ⟨er, s4, h7, -⟩
  swap
  · obtain ⟨_, _, _, e2⟩ := liftE_mem h7; cases e2
  obtain ⟨u5, s5, h9, e9⟩ := liftE_mem h7
  cases e9
  have F := pageMap_step I.pas hs hasid hcap hok h9
  obtain ⟨s6, g1, ks, rk⟩ := pageMap_ks I.pas hs hasid hcap hok h9
  have k1 := I.k.setPage ⟨slot, hh, hcap⟩ (fun ac a' w' e m' => by
    cases e
    obtain ⟨rfl, rfl⟩ := m'
    exact hu) g1
  have I' := I.step F (k1.vsKS ks) ((RK.setCap _ _ _ _ g1).trans rk)
  rw [returnOkE_mem h8]
  exact ⟨I', fun _ h => by cases h⟩

/-! ## The entries and the loop -/

/-- The facts of a decoded batch the loop uses: the ASID and the two lookup CNodes are the subject's. -/
structure FbC (aag : PASX L) (b : Fl4FrameBatchInvocation) : Prop where
  asid : aag.asidAbs b.asid = aag.subject
  cnode : ∀ o r g, b.cnode = .cnodeCap o r g → aag.objAbs o = aag.subject
  dest : ∀ o r g, b.destCnode = .cnodeCap o r g → aag.objAbs o = aag.subject

theorem fbCode_mem {α : Type} {m : SEMonad Unit α} {σ : State Unit} {y : Except Data α × State Unit}
    (h : y ∈ ((fbCode m : NonDetE (State Unit) Data α) σ).1) :
    (∃ a, y.1 = .ok a ∧ (Except.ok a, y.2) ∈ (m σ).1) ∨ (∃ c, y.1 = .error c ∧ ∃ e, (Except.error e, y.2) ∈ (m σ).1) := by
  unfold fbCode NonDetE.handleE at h
  obtain ⟨⟨r, s0⟩, hr, h2⟩ := bind_mem h
  cases r with
  | ok a =>
    have e := pure_mem h2
    rw [e]
    exact Or.inl ⟨a, rfl, hr⟩
  | error e =>
    have e' := throwE_mem h2
    rw [e']
    exact Or.inr ⟨_, rfl, e, hr⟩

/-- `fbCode` of a read-only step: bind through it. -/
theorem fbCode_ro {α β : Type} {m : SEMonad Unit α} [h : IsROE m] {f : α → NonDetE (State Unit) Data β} {σ : State Unit}
    {y : Except Data β × State Unit} (hy : y ∈ ((fbCode m >>= f : NonDetE (State Unit) Data β) σ).1) :
    (∃ a, (Except.ok a, σ) ∈ (m σ).1 ∧ y ∈ (f a σ).1) ∨ y.2 = σ := by
  rcases bindE_mem hy with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, rfl⟩
  · rcases fbCode_mem h1 with ⟨a', ea, g⟩ | ⟨c, ec, -⟩
    · cases ea
      have es : s1 = σ := h.ro σ _ g
      rw [es] at g h2
      exact Or.inl ⟨a, g, h2⟩
    · cases ec
  · rcases fbCode_mem h1 with ⟨a', ea, -⟩ | ⟨c, -, e', g⟩
    · cases ea
    · exact Or.inr (h.ro σ _ g)

theorem getCapE_bind {β : Type} {slot : CslotPtr} {f : Cap → NonDetE (State Unit) Data β} {σ : State Unit}
    {y : Except Data β × State Unit}
    (hy : y ∈ ((NonDetE.liftE (getCap slot) >>= f : NonDetE (State Unit) Data β) σ).1) :
    ∃ c, HolderOkA σ slot.1 ∧ capsOfState σ slot = some c ∧ y ∈ (f c σ).1 := by
  rcases bindE_mem hy with ⟨c, s1, h1, h2⟩ | ⟨e, s1, h1, -⟩
  swap
  · obtain ⟨_, _, _, e2⟩ := liftE_mem h1; cases e2
  obtain ⟨c', s1', h1', e1⟩ := liftE_mem h1
  cases e1
  have hh := getCap_holder h1'
  obtain ⟨hcap, es⟩ := getCap_memC h1'
  dsimp only at hcap es
  subst es
  exact ⟨c, hh, hcap, h2⟩

theorem le_add_pow_sub (p : BitVec 64) (n : Nat) (h0 : n ≤ 30) (h : p.toNat + 2 ^ n ≤ 2 ^ 64) : p ≤ p + 2 ^ n - 1 := by
  have hlt : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have ht : ((2 : BitVec 64) ^ n).toNat = 2 ^ n := by
    rw [BitVec.toNat_pow, show (2 : BitVec 64).toNat = 2 from rfl]
    exact Nat.mod_eq_of_lt hlt
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_add, ht]
  have h2 : (1 : BitVec 64).toNat = 1 := rfl
  rw [h2]
  generalize 2 ^ n = t at *
  omega

/-- The copy of a held frame cap into an empty slot. -/
theorem FbI.copy {σ : State Unit} (I : FbI aag a v σ0 σ) {src dest : CslotPtr} (hs : aag.objAbs src.1 = aag.subject)
    (hd : aag.objAbs dest.1 = aag.subject) (hh : HolderOkA σ src.1) {dev : Bool} {p : ObjRef} {R R' : CapRights}
    {mt : VMMapType} {sz : VMPageSize} {m : Option (Asid × VSpaceRef)}
    (hc : capsOfState σ src = some (.archObjectCap (.pageCap dev p R mt sz m)))
    (hder : AuthDerived (.archObjectCap (.pageCap dev p R' .vmNoMap sz none)) (.archObjectCap (.pageCap dev p R mt sz m)))
    {x : Unit × State Unit}
    (hx : x ∈ ((capInsert (.archObjectCap (.pageCap dev p R' .vmNoMap sz none)) src dest : SMonad Unit Unit) σ).1) :
    FbI aag a v σ0 x.2 ∧ PageSlot x.2 dest := by
  have P := capInsert_step I.pas hs hd (fun sc hsc => by rw [hc] at hsc; cases hsc; exact hder) hx
  have hnw := I.k.k.frame src _ _ _ _ _ _ hh hc
  have hsame : sameObjectAs (.archObjectCap (.pageCap dev p R' .vmNoMap sz none)) (.archObjectCap (.pageCap dev p R mt sz m)) := by
    exact ⟨rfl, le_add_pow_sub p _ (by cases sz <;> simp [pageBitsForSize, pageBits, ptTranslationBits]) hnw⟩
  have hfb : FrameBound (.archObjectCap (.pageCap dev p R' .vmNoMap sz none)) :=
    ⟨fun d q Q t s md e => by cases e; exact hnw, fun ac a' w' e m' => by cases e; exact m'.elim⟩
  refine ⟨I.step P (I.k.ofCapInsert ⟨src, hh, hc⟩ hsame hfb hx) (RK.capInsert _ _ _ _ _ hx), fun c hc' => Or.inr ?_⟩
  rw [capInsert_dest hx] at hc'
  cases hc'
  rfl

theorem unlessE_throw_true {c : Prop} {i : Decidable c} {e : SyscallError} {σ s' : State Unit}
    (h : (Except.ok (), s') ∈ ((@NonDetE.unlessE (State Unit) SyscallError c i (NonDetE.throwError e)) σ).1) : c := by
  unfold NonDetE.unlessE at h
  by_cases hc : c
  · exact hc
  · rw [if_neg hc] at h; exact absurd (throwE_mem h) (by intro e'; cases e')

theorem fbDefer_noErr {b : Fl4FrameBatchInvocation} {slot : CslotPtr} {dev : Bool} {p : ObjRef} {R : CapRights} {mt : VMMapType}
    {sz : VMPageSize} {m : Option (Asid × VSpaceRef)} {σ s1 : State Unit} {er : Data}
    (h : (Except.error er, s1) ∈ ((fbDeferDelete b slot dev p R mt sz m : NonDetE (State Unit) Data Bool) σ).1) : False := by
  unfold fbDeferDelete at h
  have ret : (Except.error er, s1) ∈ ((NonDetE.returnOk false : NonDetE (State Unit) Data Bool) σ).1 → False := fun g => by
    cases (Prod.mk.inj (returnOkE_mem g)).1
  split at h
  · split at h
    · obtain ⟨_, _, _, e⟩ := liftE_mem h; cases e
    · exact ret h
  · exact ret h

theorem FbI.defer [VsMachP] {σ : State Unit} (I : FbI aag a v σ0 σ) {b : Fl4FrameBatchInvocation} (F : FbC aag b)
    (ea : b.asid = a) (ev : b.vspace = v) {slot : CslotPtr} (hs : aag.objAbs slot.1 = aag.subject) (hh : HolderOkA σ slot.1)
    {dev : Bool} {p : ObjRef} {R : CapRights} {mt : VMMapType} {sz : VMPageSize} {m : Option (Asid × VSpaceRef)}
    (hc : capsOfState σ slot = some (.archObjectCap (.pageCap dev p R mt sz m))) {cl : Bool} {s1 : State Unit}
    (h : (Except.ok cl, s1) ∈ ((fbDeferDelete b slot dev p R mt sz m : NonDetE (State Unit) Data Bool) σ).1) :
    FbI aag a v σ0 s1 ∧ PageSlot s1 slot := by
  have noop : s1 = σ → FbI aag a v σ0 s1 ∧ PageSlot s1 slot := fun e => by
    subst e
    exact ⟨I, fun c hc' => by rw [hc] at hc'; cases hc'; exact Or.inr rfl⟩
  rcases m with _ | ⟨asid', vaddr⟩
  · exact noop (Prod.mk.inj (returnOkE_mem h)).2
  unfold fbDeferDelete at h
  dsimp only at h
  by_cases hcond : b.deferDelete ∧ mt = .vmVSpaceMap ∧ dev = false ∧ asid' = b.asid
  swap
  · rw [if_neg hcond] at h
    exact noop (Prod.mk.inj (returnOkE_mem h)).2
  rw [if_pos hcond] at h
  obtain ⟨r, s2, hm, e⟩ := liftE_mem h
  cases e
  obtain ⟨⟨r1, sA⟩, g1, g2⟩ := bind_mem hm
  obtain ⟨⟨u, sB⟩, g3, g4⟩ := bind_mem g2
  obtain ⟨-, rfl⟩ := Prod.mk.inj (pure_mem g4)
  have hv : WalkAt aag σ b.vspace := ev ▸ I.root.walk I.pas I.k.k (ea ▸ F.asid)
  have hu := I.k.k.capVa _ ⟨slot, hh, hc⟩ _ asid' vaddr rfl ⟨rfl, rfl⟩
  have P1 := unflushed_inv I.pas I.k.k.vsAligned hv hu g1
  have hold : capsOfState sA slot = some (.archObjectCap (.pageCap dev p R mt sz (some (asid', vaddr)))) := by
    rw [P1.1.ks.2.2.1 slot]; exact hc
  have hh' : HolderOkA sA slot.1 := by
    rcases hh with ⟨t, ht⟩ | ⟨r, cs, ht, wf⟩
    · exact Or.inl ⟨t, (P1.1.ks.2.2.2 _ _ (by simp [IsVsObj])).2 ht⟩
    · exact Or.inr ⟨r, cs, (P1.1.ks.2.2.2 _ _ (by simp [IsVsObj])).2 ht, wf⟩
  have I1 := I.step ⟨P1.1.int, P1.1.pas⟩ (I.k.vsKS P1.1.ks) P1.2
  have hpol := (CapPolicyOk.of_slot P1.1.pas hold).of_derived authDerived_unmapPage (ReplyKeep.refl sA)
  obtain ⟨Ia, Pa, -⟩ := setCap_step P1.1.pas hs hpol g3
  have k2 := (I.k.vsKS P1.1.ks).setPage ⟨slot, hh', hold⟩ (fun ac a' w' e m' => by cases e; exact m'.elim) g3
  refine ⟨I1.step ⟨Ia, Pa⟩ k2 (RK.setCap _ _ _ _ g3), fun c hc' => Or.inr ?_⟩
  rw [setCap_dest g3] at hc'
  cases hc'
  rfl

theorem fbEntry_inv [VsMachP] [FpuBankP] (hm : aag.mayEditReadyQueues) (H : ArchFinHyp aag) {b : Fl4FrameBatchInvocation} (F : FbC aag b)
    (ea : b.asid = a) (ev : b.vspace = v) {w : Data × Data × Data} {σ : State Unit} (I : FbI aag a v σ0 σ)
    {y : Except Data Bool × State Unit} (hy : y ∈ ((fbEntry b w : NonDetE (State Unit) Data Bool) σ).1) :
    FbI aag a v σ0 y.2 := by
  have same : y.2 = σ → FbI aag a v σ0 y.2 := fun h => h ▸ I
  unfold fbEntry fbEntryWith at hy
  cases hop : b.op <;> rw [hop] at hy <;> dsimp only at hy
  · rcases fbCode_ro hy with ⟨dest, g1, hy⟩ | h
    swap
    · exact same h
    have hd := (lookupSlotForCnodeOp_owned' I.pas F.dest g1).2
    rcases fbCode_ro hy with ⟨u, -, hy⟩ | h
    swap
    · exact same h
    rcases fbCode_ro hy with ⟨src, g2, hy⟩ | h
    swap
    · exact same h
    have hs := (lookupSlotForCnodeOp_owned' I.pas F.cnode g2).2
    obtain ⟨sc, hh, hc, hy⟩ := getCapE_bind hy
    rcases fbCode_ro hy with ⟨u2, g3, hy⟩ | h
    swap
    · exact same h
    have hpc : isPageCap sc = true := (Fl4Proofs.P4.unlessE_throw_true g3)
    obtain ⟨ac, rfl⟩ : ∃ ac, sc = .archObjectCap ac := by
      cases sc <;> simp [isPageCap] at hpc
      exact ⟨_, rfl⟩
    obtain ⟨dev, p, R, mt, sz, m, rfl⟩ : ∃ dev p R mt sz m, ac = .pageCap dev p R mt sz m := by
      cases ac <;> simp [isPageCap] at hpc
      exact ⟨_, _, _, _, _, _, rfl⟩
    rcases fbCode_ro hy with ⟨nc, g4, hy⟩ | h
    swap
    · exact same h
    have hder := (deriveCap_derived g4).1.trans (authDerived_maskCap _ _)
    have enc : ∃ R', nc = .archObjectCap (.pageCap dev p R' .vmNoMap sz none) :=
      ⟨_, (returnOkE_ok (show (Except.ok nc, σ) ∈ ((NonDetE.returnOk _ : SEMonad Unit Cap) σ).1 from g4)).1⟩
    obtain ⟨R', rfl⟩ := enc
    rcases bindE_mem hy with ⟨u3, s3, h3, h4⟩ | ⟨er, s3, h3, -⟩
    swap
    · obtain ⟨_, _, _, e2⟩ := liftE_mem h3; cases e2
    obtain ⟨u4, s4, h5, e5⟩ := liftE_mem h3
    cases e5
    obtain ⟨I1, hps⟩ := I.copy hs hd hh hc hder h5
    rcases bindE_mem h4 with ⟨u5, s5, h6, h7⟩ | ⟨er, s5, h6, rfl⟩
    all_goals
      unfold NonDetE.handleE at h6
      obtain ⟨⟨r, s6⟩, g5, g6⟩ := bind_mem h6
      cases r with
      | ok q =>
        have e := pure_mem g6
        obtain ⟨e1, rfl⟩ := Prod.mk.inj e
        rcases fbCode_mem g5 with ⟨_, -, g7⟩ | ⟨c, ec, -⟩
        swap
        · cases ec
        have I2 := (fbMap_inv F.asid I1 hd g7).1
        first
        | (rw [returnOkE_mem h7]; exact I2)
        | cases e1
      | error c =>
        rcases fbCode_mem g5 with ⟨_, ec, -⟩ | ⟨c', -, e', g7⟩
        · cases ec
        have es : s6 = _ := (fbMap_inv F.asid I1 hd g7).2 e' rfl
        rw [es] at g6
        rcases bindE_mem g6 with ⟨u7, s7, k1, k2⟩ | ⟨er7, s7, k1, k2⟩
        swap
        · obtain ⟨_, _, _, e2⟩ := liftE_mem k1; cases e2
        obtain ⟨u8, s8, k3, e8⟩ := liftE_mem k1
        cases e8
        obtain ⟨r9, s9, k4, es9⟩ := catch_ret_mem k3
        have es9' : s7 = s9 := es9
        have I3 : FbI aag a v σ0 s7 := by
          rw [es9']; exact I1.delete hm H hd hps k4
        have e := throwE_mem k2
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        first
        | (cases e1; done)
        | (subst e2; exact I3)
  · rcases fbCode_ro hy with ⟨slot, g1, hy⟩ | h
    swap
    · exact same h
    have hs := (lookupSlotForCnodeOp_owned' I.pas F.cnode g1).2
    rcases bindE_mem hy with ⟨u, s1, h1, h2⟩ | ⟨er, s1, h1, rfl⟩
    all_goals
      rcases fbCode_mem h1 with ⟨_, e1, g⟩ | ⟨c, e1, e', g⟩ <;> cases e1
      have I1 := (fbMap_inv F.asid I hs g).1
      first
      | exact I1
      | (rw [returnOkE_mem h2]; exact I1)
  · rcases fbCode_ro hy with ⟨slot, g1, hy⟩ | h
    swap
    · exact same h
    have hs := (lookupSlotForCnodeOp_owned' I.pas F.cnode g1).2
    obtain ⟨c, hh, hc, hy⟩ := getCapE_bind hy
    split at hy
    · exact same (by rw [returnOkE_mem hy])
    rotate_left
    · exact same (by rw [throwE_mem hy])
    rename_i dev p R mt sz m
    rcases bindE_mem hy with ⟨cl, s1, h1, h2⟩ | ⟨er, s1, h1, rfl⟩
    swap
    · exact (fbDefer_noErr h1).elim
    obtain ⟨I1, hps⟩ := I.defer F ea ev hs hh hc h1
    rcases bindE_mem h2 with ⟨u2, s2, h3, h4⟩ | ⟨er, s2, h3, rfl⟩
    all_goals
      unfold fbDeleteWith NonDetE.handleE at h3
      obtain ⟨⟨r, s6⟩, g5, g6⟩ := bind_mem h3
      have I2 : FbI aag a v σ0 s6 := I1.delete hm H hs hps g5
      cases r with
      | ok q =>
        obtain ⟨e1, rfl⟩ := Prod.mk.inj (pure_mem g6)
        first
        | (rw [returnOkE_mem h4]; exact I2)
        | cases e1
      | error q =>
        obtain ⟨e1, e2⟩ := Prod.mk.inj (throwE_mem g6)
        first
        | (cases e1; done)
        | (subst e2; exact I2)

theorem fbRun_inv [VsMachP] [FpuBankP] (hm : aag.mayEditReadyQueues) (H : ArchFinHyp aag) {b : Fl4FrameBatchInvocation} (F : FbC aag b)
    (ea : b.asid = a) (ev : b.vspace = v) : ∀ (ws : List (Data × Data × Data)) (n : Nat) (d : Bool) (σ : State Unit),
    FbI aag a v σ0 σ → ∀ y ∈ ((fbRun b ws n d : SMonad Unit (Nat × Data × Bool)) σ).1, FbI aag a v σ0 y.2 := by
  intro ws
  induction ws with
  | nil =>
    intro n d σ I y hy
    unfold fbRun fbRunWith at hy
    rw [pure_mem hy]; exact I
  | cons w ws ih =>
    intro n d σ I y hy
    unfold fbRun fbRunWith at hy
    obtain ⟨⟨r, s1⟩, h1, h2⟩ := bind_mem hy
    have I1 : FbI aag a v σ0 s1 := fbEntry_inv hm H F ea ev I h1
    cases r with
    | ok d' => exact ih _ _ s1 I1 y h2
    | error c => rw [pure_mem h2]; exact I1

theorem unlessE_throw_ok {c : Prop} {i : Decidable c} {e : SyscallError} {σ s' : State Unit} {a : Unit}
    (h : (Except.ok a, s') ∈ ((@NonDetE.unlessE (State Unit) SyscallError c i (NonDetE.throwError e)) σ).1) : c ∧ s' = σ := by
  unfold NonDetE.unlessE at h
  by_cases hc : c
  · rw [if_pos hc] at h
    exact ⟨hc, (Prod.mk.inj (returnOkE_mem h)).2⟩
  · rw [if_neg hc] at h; exact absurd (throwE_mem h) (by intro e'; cases e')

theorem findVspaceForAsid_root {σ s1 : State Unit} {asid : Asid} {vs : ObjRef}
    (h : (Except.ok vs, s1) ∈ ((findVspaceForAsid asid : LFMonad Unit ObjRef) σ).1) : s1 = σ ∧ VsRoot asid vs σ := by
  unfold findVspaceForAsid at h
  dsimp only at h
  obtain ⟨a0, s0, h0, h0'⟩ := bindE_ok h
  obtain ⟨u, s', hu1, e1⟩ := liftE_mem h0
  have hs0 : s0 = σ := (Prod.mk.inj e1).2.trans (Prod.mk.inj hu1.2).2
  rw [hs0] at h0'
  obtain ⟨a1, s1', h1, h1'⟩ := bindE_ok h0'
  obtain ⟨t, s2, hg, e2⟩ := liftE_mem h1
  have hs1 : s1' = σ := (Prod.mk.inj e2).2.trans (Prod.mk.inj hg).2
  have ha1 : a1 = σ.archState.x64AsidTable := (Except.ok.inj (Prod.mk.inj e2).1).trans (Prod.mk.inj hg).1
  rw [hs1] at h1'
  obtain ⟨a2, s3, h2, h3⟩ := bindE_ok h1'
  obtain ⟨hae, hs3⟩ := Prod.mk.inj (returnOkE_mem h2)
  have ha2 : a2 = a1 (asidHighBitsOf asid) := Except.ok.inj hae
  rw [hs3] at h3
  cases a2 with
  | none =>
    dsimp only at h3
    obtain ⟨a4, s4, h4, -⟩ := bindE_ok h3
    exact absurd (throwE_mem h4) (by intro e; cases e)
  | some ptr =>
    dsimp only at h3
    obtain ⟨a4, s4, h4, h4'⟩ := bindE_ok h3
    obtain ⟨pool, s5, h5, e5⟩ := liftE_mem h4
    obtain ⟨hk, hs5⟩ := getAsidPool_mem h5
    have hs4 : s4 = σ := (Prod.mk.inj e5).2.trans hs5
    rw [hs4] at h4'
    obtain ⟨a6, s6, h6, h7⟩ := bindE_ok h4'
    obtain ⟨hae6, hs6⟩ := Prod.mk.inj (returnOkE_mem h6)
    have ha6 : a6 = nativeAsidRoot (a4 (asidLowBitsOf asid)) := Except.ok.inj hae6
    have ha4 : a4 = pool := Except.ok.inj (Prod.mk.inj e5).1
    rw [hs6] at h7
    cases a6 with
    | none => exact absurd (throwE_mem h7) (by intro e; cases e)
    | some r =>
      obtain ⟨hv, hs⟩ := Prod.mk.inj (returnOkE_mem h7)
      have hvr : vs = r := Except.ok.inj hv
      subst hs
      subst hvr
      exact ⟨rfl, ptr, pool, by rw [← ha1, ← ha2], hk, by rw [← ha4, ← ha6]⟩

/-- The decoded `frameBatch` invocation: a PML4 cap with the subject's ASID, the root of that ASID, and CNode caps the subject owns. -/
theorem decodeFrameBatch_facts {σ s' : State Unit} (hp : PasRefined aag σ) {label : Data} {args : List Data} {xs : CapRef}
    {cte : CslotPtr} {a : ArchCap} {ex : List (Cap × CslotPtr)} {i : Fl4FrameBatchInvocation}
    (hcte : HeldAt aag σ cte (.archObjectCap a)) (hx : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (hdec : (Except.ok (Fl4ArchInvocation.frameBatch i), s') ∈
      ((fl4ArchDecodeInvocation label args xs cte a ex : SEMonad Unit Fl4ArchInvocation) σ).1) :
    ∃ p asid, a = .pml4Cap p (some asid) ∧ FbC aag i ∧ i.vspace = p ∧ i.asid = asid ∧ VsRoot asid p σ := by
  have own : ∀ k, k < ex.length → ∀ o r g, (the ex[k]?).1 = .cnodeCap o r g → aag.objAbs o = aag.subject :=
    fun k hk o r g e => hp.cnodeCap_owned (hx _ (the_getElem_mem ex k hk)).own
      (by rw [← e]; exact (hx _ (the_getElem_mem ex k hk)).cap)
  unfold fl4ArchDecodeInvocation at hdec
  cases a
  case pml4Cap p md =>
    try dsimp only at hdec
    by_cases h1 : dataToNat label = fl4Pml4FlushLabel
    · rw [if_pos h1] at hdec
      obtain ⟨j, hj, -⟩ := liftME_ok hdec
      cases hj
    rw [if_neg h1] at hdec
    by_cases h2 : dataToNat label = fl4FrameBatchLabel
    swap
    · rw [if_neg h2] at hdec
      obtain ⟨j, hj, -⟩ := liftME_ok hdec
      cases hj
    rw [if_pos h2] at hdec
    obtain ⟨j, hj, hd⟩ := liftME_ok hdec
    cases hj
    cases md with
    | none =>
      unfold decodeFrameBatch at hd
      exact absurd (throwE_mem hd) (by intro e; cases e)
    | some asid =>
      unfold decodeFrameBatch at hd
      obtain ⟨vs, s1, h1', hd⟩ := bindE_ok hd
      rcases handleE_ok_mem h1' with g | ⟨e0, s0, -, g⟩
      swap
      · exact absurd (throwE_mem g) (by intro e; cases e)
      obtain ⟨hs1, root⟩ := findVspaceForAsid_root g
      rw [hs1] at hd
      obtain ⟨u1, s2, h3, hd⟩ := bindE_ok hd
      obtain ⟨hvp, hs2⟩ := whenE_throw_ok h3
      rw [not_ne_iff.mp hvp] at root
      rw [hs2] at hd
      obtain ⟨u2, s3, h4, hd⟩ := bindE_ok hd
      obtain ⟨-, hs3⟩ := whenE_throw_ok h4
      rw [hs3] at hd
      dsimp only at hd
      generalize fbOpOf _ = o at hd
      rcases o with _ | op0 <;> dsimp only at hd
      · obtain ⟨_, _, h, -⟩ := bindE_ok hd
        exact absurd (throwE_mem h) (by intro e; cases e)
      split at hd
      · obtain ⟨_, _, h, -⟩ := bindE_ok hd
        exact absurd (throwE_mem h) (by intro e; cases e)
      obtain ⟨op, s4, hop, hd⟩ := bindE_ok hd
      rw [(Prod.mk.inj (returnOkE_mem hop)).2] at hd
      obtain ⟨u5, s5, h5, hd⟩ := bindE_ok hd
      obtain ⟨-, hs5⟩ := whenE_throw_ok h5
      rw [hs5] at hd
      obtain ⟨u6, s6, h6, hd⟩ := bindE_ok hd
      obtain ⟨h4', hs6⟩ := whenE_throw_ok h6
      rw [hs6] at hd
      obtain ⟨u7, s7, h7, hd⟩ := bindE_ok hd
      obtain ⟨-, hs7⟩ := unlessE_throw_ok h7
      rw [hs7] at hd
      obtain ⟨u8, s8, h8, hd⟩ := bindE_ok hd
      obtain ⟨-, hs8⟩ := unlessE_throw_ok h8
      rw [hs8] at hd
      have hi := Except.ok.inj (Prod.mk.inj (returnOkE_mem hd)).1
      subst hi
      refine ⟨p, asid, rfl, ⟨?_, fun o r g e => own 0 (by omega) o r g e, fun o r g e => ?_⟩, rfl, rfl, root⟩
      · exact hcte.asid_owned hp rfl (by simp [acapAsid])
      · dsimp only at e
        split at e
        · rename_i hc
          exact own 1 hc.2 o r g e
        · exact own 0 (by omega) o r g e
  all_goals
    (try dsimp only at hdec)
    (try split_ifs at hdec)
    all_goals
      obtain ⟨j, hj, -⟩ := liftME_ok hdec
      cases hj

/-- **The `frameBatch` arm.** -/
theorem frameBatchArm [VsMachP] [FpuBankP] (hm : aag.mayEditReadyQueues) (H : ArchFinHyp aag) {σ σp : State Unit} (hp : PasRefined aag σ)
    (hk : FinK'' σ) : FrameBatchArm aag σ σp := by
  intro t0 C _ hpp label args xs cte ac ex i s' hcte hx hdec y hperf
  obtain ⟨p, asid, rfl, F, ev, ea, root⟩ := decodeFrameBatch_facts hp hcte hx hdec
  have I0 : FbI aag asid p σp σp := ⟨Integrity.refl _ _, hpp, hk.carry C, root.keep (rootK_of_carry C)⟩
  unfold fl4ArchPerformInvocation at hperf
  dsimp only at hperf
  obtain ⟨res, s1, h1, e1⟩ := liftE_mem hperf
  rw [e1]
  unfold performFrameBatch performFrameBatchWith at h1
  obtain ⟨⟨⟨n, err, d⟩, s2⟩, g1, g2⟩ := bind_mem h1
  have I1 := fbRun_inv hm H F ea ev _ _ _ _ I0 _ g1
  obtain ⟨⟨u, s3⟩, g3, g4⟩ := bind_mem g2
  have e3 : s1 = s3 := (Prod.mk.inj (pure_mem g4)).2
  rw [e3]
  unfold NonDet.when at g3
  split at g3
  · obtain ⟨-, P⟩ := flushAll_step I1.pas g3
    exact ⟨Integrity.trans I1.int P.int, P.pas⟩
  · have e : (u, s3) = ((), s2) := g3
    cases e
    exact ⟨I1.int, I1.pas⟩

end

end Fl4Proofs.P4
