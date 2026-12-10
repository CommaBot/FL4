/-
P4 (DESIGN.md §9), confidentiality **C7-A3, stage S1a: the page and page-table map invocations** (l4v `perform_pg_inv_map_reads_respects`,
`perform_pt_inv_map_reads_respects`).

`getPte` / `storePte` respect `ReadsEquiv` for a readable table (`aag.canRead (tableBase ptT p)`): the table object is equal in the two
runs, so the entry read and the table written are the same. The machine-state operations (`cleanByVA_PoU`, `invalidateTlbByAsid`,
`invalidateTlbByAsidVa`) only change the opaque `machineStateRest`, which no equivalence compares (`restSet`). `performPgInvMap_rr` and
`performPtInvMap_rr` chain `getPte`, `setCap` (`setCap_rr`), `storePte`, the cache clean and the TLB invalidation.

Premises: the capability slot's object and the table the entry is written into are readable by the subject (`MapInvOk` gives both as
owned). No free hooks.
-/
import Fl4ProofsA64.P4.ConfSchedArch
import Fl4ProofsA64.P4.ConfCapInsert
import Fl4ProofsA64.P4.AcVsPt
import Fl4ProofsA64.P4.AcVsWalk

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-! ### One-run characterisations -/

theorem getPte_mem' {σ : State DetExt} {ptT : PtType} {p : ObjRef} {y : PTE × State DetExt}
    (h : y ∈ ((getPte ptT p : SMonad DetExt PTE) σ).1) : ptesOf σ ptT p = some y.1 ∧ y.2 = σ := by
  unfold getPte NonDet.getsMap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (ptesOf σ ptT, σ) := hy1
  subst e1
  cases hh : ptesOf σ ptT p with
  | none => simp [hh, NonDet.assertOpt, NonDet.fail] at h1
  | some v =>
    simp [hh, NonDet.assertOpt, NonDet.pure] at h1
    subst h1
    exact ⟨rfl, rfl⟩

theorem levelPteOf_congr {ptT : PtType} {p : ObjRef} {r r' : ObjRef → Option PT}
    (h : r (tableBase ptT p) = r' (tableBase ptT p)) : levelPteOf ptT p r = levelPteOf ptT p r' := by
  unfold levelPteOf
  by_cases ha : isAligned p pteBits
  · cases hr : r (tableBase ptT p) with
    | none =>
      have h' : r' (tableBase ptT p) = none := by rw [← h, hr]
      simp [lookup_bind_eq, Lookup.oassert, Lookup.oreturn, Lookup.ofail, oapply, ha, hr, h']
    | some pt =>
      have h' : r' (tableBase ptT p) = some pt := by rw [← h, hr]
      by_cases hty : ptType pt = ptT <;>
        simp [lookup_bind_eq, Lookup.oassert, Lookup.oreturn, Lookup.ofail, oapply, ha, hr, h', hty]
  · simp [lookup_bind_eq, Lookup.oassert, Lookup.oreturn, Lookup.ofail, ha]

theorem ptesOf_congr {s t : State DetExt} {ptT : PtType} {p : ObjRef}
    (h : s.kheap (tableBase ptT p) = t.kheap (tableBase ptT p)) : ptesOf s ptT p = ptesOf t ptT p := by
  have e : ptsOf s (tableBase ptT p) = ptsOf t (tableBase ptT p) := by
    simp only [ptsOf, aobjsOf, optMap, h]
  exact levelPteOf_congr e

theorem storePte_mem' {σ : State DetExt} {ptT : PtType} {p : ObjRef} {pte : PTE} {x : Unit × State DetExt}
    (h : x ∈ ((storePte ptT p pte : SMonad DetExt Unit) σ).1) :
    isAligned p pteBits ∧ ∃ pt, σ.kheap (tableBase ptT p) = some (.archObj (.pageTable pt)) ∧ ptType pt = ptT ∧
      x = ((), updK σ (tableBase ptT p) (.archObj (.pageTable (ptUpd pt (tableIndex ptT p) pte)))) := by
  unfold storePte at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨hal, e1⟩ := vsAssert_mem hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨hk, e3⟩ := getPt_mem hy3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  obtain ⟨hty, e4⟩ := vsAssert_mem hy4
  subst e4
  have e3' : y3.2 = σ := e3
  unfold setPt at h4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  obtain ⟨hk5, e5⟩ := getPt_mem hy5
  have := setObject_memC h5
  obtain ⟨old, hold, ex⟩ := this
  refine ⟨hal, y3.1, hk, hty, ?_⟩
  rw [ex, e5]
  show ((), updHeap y3.2 _ _) = _
  rw [e3']
  rfl

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

theorem write_same_pt (h : StatesEquivFor P Q R S s t) (p : ObjRef) (pt : PT) :
    StatesEquivFor P Q R S (updK s p (.archObj (.pageTable pt))) (updK t p (.archObj (.pageTable pt))) where
  kheap := fun x hx => by
    by_cases e : x = p
    · subst e; simp [updK]
    · simp [updK, Function.update_of_ne e, h.kheap x hx]
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := fun a ha hr => by
    obtain ⟨h1, h2⟩ := h.asids a ha hr
    refine ⟨h1, fun q hq => ?_⟩
    obtain ⟨h3, h4⟩ := h2 q hq
    by_cases e : q = p
    · subst e
      have hn : asidPoolOf (updK s q (.archObj (.pageTable pt))) q = none := by simp [asidPoolOf, updK]
      have hn' : asidPoolOf (updK t q (.archObj (.pageTable pt))) q = none := by simp [asidPoolOf, updK]
      rw [hn, hn']
      exact ⟨Iff.rfl, fun x y hx _ => by simp at hx⟩
    · rw [asidPoolOf_updK_ne e, asidPoolOf_updK_ne e]; exact ⟨h3, h4⟩
  hyp := fun x hx => by
    obtain ⟨a, b, c⟩ := h.hyp x hx
    refine ⟨a, b, ?_⟩
    by_cases e : x = p
    · subst e
      have hn : vcpuAt (updK s x (.archObj (.pageTable pt))) x = none := by simp [vcpuAt, updK]
      have hn' : vcpuAt (updK t x (.archObj (.pageTable pt))) x = none := by simp [vcpuAt, updK]
      unfold hwVcpuOf
      rw [hn, hn']
      rfl
    · rw [hwVcpuOf_updK_ne e, hwVcpuOf_updK_ne e]; exact c
  fpu := h.fpu
  releaseQueue := h.releaseQueue

end StatesEquivFor

theorem ReadsEquiv.write_same_pt {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) (p : ObjRef) (pt : PT) :
    ReadsEquiv aag (updK s p (.archObj (.pageTable pt))) (updK t p (.archObj (.pageTable pt))) :=
  { h with states := fun d hd => StatesEquivFor.write_same_pt (h.states d hd) p pt }

theorem AffectsEquiv.write_same_pt {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (p : ObjRef)
    (pt : PT) : AffectsEquiv aag l (updK s p (.archObj (.pageTable pt))) (updK t p (.archObj (.pageTable pt))) :=
  fun hc => StatesEquivFor.write_same_pt (h hc) p pt

/-! ### Machine operations that only touch the opaque rest -/

theorem mop_rest_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (f g : MachineRestMonad Unit) {x y : Unit × State DetExt}
    (hx : x ∈ ((doMachineOp (machineOpLift f) : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((doMachineOp (machineOpLift g) : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨mr, ex⟩ := doMachineOp_lift_rest f hx
  obtain ⟨mr', ey⟩ := doMachineOp_lift_rest g hy
  rw [ex, ey]
  exact ⟨hI.restSet mr mr', hA.restSet mr mr'⟩

theorem invalidateTlbByAsidVa_eval {σ : State DetExt} {asid : Asid} {vaddr : VSpaceRef} {x : Unit × State DetExt}
    (h : x ∈ ((invalidateTlbByAsidVa asid vaddr : SMonad DetExt Unit) σ).1) : ∃ mr, x = ((), restSet σ mr) := by
  unfold invalidateTlbByAsidVa at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  unfold loadVmid at hy1
  obtain ⟨y2, hy2, h2⟩ := bind_mem hy1
  have e2 : y2 = (asidMap σ, σ) := hy2
  subst e2
  have e1 := pure_mem h2
  subst e1
  cases hv : asidMap σ asid with
  | none =>
    simp only [hv] at h1
    have := pure_mem h1
    subst this
    exact ⟨σ.machineState.machineStateRest, rfl⟩
  | some vmid =>
    simp only [hv] at h1
    obtain ⟨mr, hmr⟩ := doMachineOp_lift_rest _ h1
    exact ⟨mr, Prod.ext (by cases x; rfl) hmr⟩

theorem invalidateTlbByAsid_eval {σ : State DetExt} {asid : Asid} {x : Unit × State DetExt}
    (h : x ∈ ((invalidateTlbByAsid asid : SMonad DetExt Unit) σ).1) : ∃ mr, x = ((), restSet σ mr) := by
  unfold invalidateTlbByAsid at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  unfold loadVmid at hy1
  obtain ⟨y2, hy2, h2⟩ := bind_mem hy1
  have e2 : y2 = (asidMap σ, σ) := hy2
  subst e2
  have e1 := pure_mem h2
  subst e1
  cases hv : asidMap σ asid with
  | none =>
    simp only [hv] at h1
    have := pure_mem h1
    subst this
    exact ⟨σ.machineState.machineStateRest, rfl⟩
  | some vmid =>
    simp only [hv] at h1
    obtain ⟨mr, hmr⟩ := doMachineOp_lift_rest _ h1
    exact ⟨mr, Prod.ext (by cases x; rfl) hmr⟩

/-- Any run of an operation whose result is `restSet σ mr` respects the equivalences. -/
theorem restEval_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {m n : SMonad DetExt Unit} (hm : ∀ x ∈ (m s).1, ∃ mr, x = ((), restSet s mr))
    (hn : ∀ y ∈ (n t).1, ∃ mr, y = ((), restSet t mr)) {x y : Unit × State DetExt} (hx : x ∈ (m s).1) (hy : y ∈ (n t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨mr, ex⟩ := hm x hx
  obtain ⟨mr', ey⟩ := hn y hy
  rw [ex, ey]
  exact ⟨hI.restSet mr mr', hA.restSet mr mr'⟩

/-! ### `getPte`, `storePte` -/

theorem getPte_rr (aag : PASA L) (l : L) (ptT : PtType) (p : ObjRef) :
    ReadsRespects aag l (fun _ : State DetExt => aag.canRead (tableBase ptT p)) (getPte ptT p : SMonad DetExt PTE) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨h1, e1⟩ := getPte_mem' hx
  obtain ⟨h2, e2⟩ := getPte_mem' hy
  have c := ptesOf_congr (ptT := ptT) (p := p) (kheap_eq_of_obs hI hA (Or.inl hs))
  have ev : x.1 = y.1 := Option.some.inj (h1.symm.trans (c.trans h2))
  rw [e1, e2]
  exact ⟨ev, hI, hA⟩

theorem storePte_rr' (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (ptT : PtType) (p : ObjRef) (pte : PTE) (hb : aag.canRead (tableBase ptT p)) {x y : Unit × State DetExt}
    (hx : x ∈ ((storePte ptT p pte : SMonad DetExt Unit) s).1) (hy : y ∈ ((storePte ptT p pte : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨-, pt, hk, -, ex⟩ := storePte_mem' hx
  obtain ⟨-, pt', hk', -, ey⟩ := storePte_mem' hy
  have e := kheap_eq_of_obs hI hA (Or.inl hb)
  rw [hk, hk'] at e
  have e' : pt = pt' := by
    have := Option.some.inj e
    cases this; rfl
  subst e'
  rw [ex, ey]
  exact ⟨hI.write_same_pt _ _, hA.write_same_pt _ _⟩

theorem storePte_rr (aag : PASA L) (l : L) (ptT : PtType) (p : ObjRef) (pte : PTE) :
    ReadsRespects aag l (fun _ : State DetExt => aag.canRead (tableBase ptT p)) (storePte ptT p pte : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  exact ⟨rfl, storePte_rr' aag l hI hA ptT p pte hs hx hy⟩

/-! ### The map invocations -/

theorem cleanByVA_PoU_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (v p : Word) {x y : Unit × State DetExt} (hx : x ∈ ((doMachineOp (cleanByVA_PoU v p) : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((doMachineOp (cleanByVA_PoU v p) : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 :=
  mop_rest_rr aag l hI hA _ _ hx hy

theorem invalidateTlbByAsidVa_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (a : Asid) (v : VSpaceRef) {x y : Unit × State DetExt} (hx : x ∈ ((invalidateTlbByAsidVa a v : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((invalidateTlbByAsidVa a v : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 :=
  restEval_rr aag l hI hA (fun _ h => invalidateTlbByAsidVa_eval h) (fun _ h => invalidateTlbByAsidVa_eval h) hx hy

theorem invalidateTlbByAsid_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (a : Asid) {x y : Unit × State DetExt} (hx : x ∈ ((invalidateTlbByAsid a : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((invalidateTlbByAsid a : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 :=
  restEval_rr aag l hI hA (fun _ h => invalidateTlbByAsid_eval h) (fun _ h => invalidateTlbByAsid_eval h) hx hy

/-- The shared prefix of both map invocations: `setCap`, `storePte`, the cache clean. -/
theorem mapCore_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (cap : ArchCap) (cp : ObjRef) (cref : CnodeIndex) (pte : PTE) (slot : ObjRef) (level : VmLevel)
    (hc : aag.canRead cp) (hb : aag.canRead (tableBase (levelType level) slot)) {x y : Unit × State DetExt}
    (hx : x ∈ (((do
      setCap (.archObjectCap cap) (cp, cref)
      storePte (levelType level) slot pte
      doMachineOp (cleanByVA_PoU slot (addrFromPPtr slot))) : SMonad DetExt Unit) s).1)
    (hy : y ∈ (((do
      setCap (.archObjectCap cap) (cp, cref)
      storePte (levelType level) slot pte
      doMachineOp (cleanByVA_PoU slot (addrFromPPtr slot))) : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  obtain ⟨a1, b1⟩ := setCap_rr aag l hI hA hc hy1 hz1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨z2, hz2, g2⟩ := bind_mem g1
  obtain ⟨a2, b2⟩ := storePte_rr' aag l a1 b1 _ _ _ hb hy2 hz2
  exact cleanByVA_PoU_rr aag l a2 b2 _ _ h2 g2

/-- **`performPtInvMap`** respects `ReadsEquiv`: the capability slot's object and the table written are readable. -/
theorem performPtInvMap_rr (aag : PASA L) (l : L) (cap : ArchCap) (ctSlot : CslotPtr) (pte : PTE) (slot : ObjRef)
    (level : VmLevel) :
    ReadsRespects aag l (fun _ : State DetExt => aag.canRead ctSlot.1 ∧ aag.canRead (tableBase (levelType level) slot))
      (performPtInvMap cap ctSlot pte slot level : SMonad DetExt Unit) := by
  obtain ⟨cp, cref⟩ := ctSlot
  intro s t hI hA hs ht x hx y hy
  exact ⟨rfl, mapCore_rr aag l hI hA cap cp cref pte slot level hs.1 hs.2 hx hy⟩

/-- **`performPgInvMap`** respects `ReadsEquiv`. -/
theorem performPgInvMap_rr (aag : PASA L) (l : L) (cap : ArchCap) (ctSlot : CslotPtr) (pte : PTE) (slot : ObjRef)
    (level : VmLevel) :
    ReadsRespects aag l (fun _ : State DetExt => aag.canRead ctSlot.1 ∧ aag.canRead (tableBase (levelType level) slot))
      (performPgInvMap cap ctSlot pte slot level : SMonad DetExt Unit) := by
  obtain ⟨cp, cref⟩ := ctSlot
  intro s t hI hA hs ht x hx y hy
  obtain ⟨hc, hb⟩ := hs
  unfold performPgInvMap at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  obtain ⟨hy1a, ey1⟩ := getPte_mem' hy1
  obtain ⟨hz1a, ez1⟩ := getPte_mem' hz1
  have ho : y1.1 = z1.1 :=
    Option.some.inj (hy1a.symm.trans ((ptesOf_congr (kheap_eq_of_obs hI hA (Or.inl hb))).trans hz1a))
  obtain ⟨o, s1⟩ := y1
  obtain ⟨o', t1⟩ := z1
  simp only at ey1 ez1 ho
  subst ey1 ez1 ho
  -- the same prefix as `mapCore_rr`, then the optional TLB invalidation
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨z2, hz2, g2⟩ := bind_mem g1
  obtain ⟨a2, b2⟩ := setCap_rr aag l hI hA hc hy2 hz2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨z3, hz3, g3⟩ := bind_mem g2
  obtain ⟨a3, b3⟩ := storePte_rr' aag l a2 b2 _ _ _ hb hy3 hz3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  obtain ⟨z4, hz4, g4⟩ := bind_mem g3
  obtain ⟨a4, b4⟩ := cleanByVA_PoU_rr aag l a3 b3 _ _ hy4 hz4
  refine ⟨rfl, ?_⟩
  unfold NonDet.when at h4 g4
  by_cases hcnd : o ≠ PTE.invalidPTE
  · rw [if_pos hcnd] at h4 g4
    obtain ⟨y5, hy5, h5⟩ := bind_mem h4
    obtain ⟨z5, hz5, g5⟩ := bind_mem g4
    obtain ⟨e5, f5⟩ := assertOpt_mem hy5
    obtain ⟨e5', f5'⟩ := assertOpt_mem hz5
    obtain ⟨⟨av, vv⟩, y5s⟩ := y5
    obtain ⟨⟨av', vv'⟩, z5s⟩ := z5
    simp only at f5 f5' e5 e5'
    subst f5 f5'
    have hav := Option.some.inj (e5.symm.trans e5')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hav
    exact invalidateTlbByAsidVa_rr aag l a4 b4 _ _ h5 g5
  · rw [if_neg hcnd] at h4 g4
    rw [pure_mem h4, pure_mem g4]
    exact ⟨a4, b4⟩

end

end Fl4ProofsA64.P4
