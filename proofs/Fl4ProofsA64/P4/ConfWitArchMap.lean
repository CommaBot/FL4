/-
P4 (DESIGN.md §9), confidentiality **C7-A3, stage S1b: the witness of the map invocations** (policy `gD`, `PolicyWfNI`).

`performPtInvMap_rr` and `performPgInvMap_rr` (`ConfArchPgMap`) on the pair `pW o` of states that differ in the hidden notification `0`: the
family `jS (fBase o)` with one empty page table at `pX` (no ASID table entry, so it is not reachable: `PasRefined` by `of_noEdgeHeap`).
The subject's CNode `4` holds the capability slot. No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfArchPgMap
import Fl4ProofsA64.P4.ConfWitPol
import Fl4ProofsA64.P4.ConfWitVar
import Fl4ProofsA64.P4.ConfWitCNodeD
import Fl4ProofsA64.P4.ConfWitIrqCtl
import Fl4ProofsA64.P4.ConfWitSched2
import Fl4ProofsA64.P4.ConfWitTime

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

abbrev aagP : PASA ExL := wAag gD ExL.lo

/-- The page table's address (aligned, away from the family's objects `0..6`). -/
def pX : ObjRef := 4096

/-- An empty page table. -/
def ptZ : PT := .normalPT (fun _ => .invalidPTE)

/-- The witness state: the family with the page table at `pX`. -/
def pW (o : Notification) : State DetExt := updK (emb (jS (fBase o))) pX (.archObj (.pageTable ptZ))

theorem pW_kheap (o : Notification) : (pW o).kheap = Function.update (jK (fBase o)) pX (some (.archObj (.pageTable ptZ))) := by
  rfl

theorem pW_k0 (o : Notification) : (pW o).kheap 0 = some (.notification o) := by
  rw [pW_kheap, Function.update_of_ne (by decide)]; simp [jK, fBase]

theorem pW_k4 (o : Notification) : (pW o).kheap 4 = some (.cnode 1 csF) := by
  rw [pW_kheap, Function.update_of_ne (by decide)]; simp [jK, fBase]

theorem pW_kX (o : Notification) : (pW o).kheap pX = some (.archObj (.pageTable ptZ)) := by
  rw [pW_kheap, Function.update_self]

theorem pX_base : tableBase .normalPtT pX = pX := by decide

theorem lvl0 : levelType (0 : VmLevel) = .normalPtT := by decide

theorem pX_al : isAligned pX pteBits := by
  unfold isAligned pX pteBits wordSizeBits
  first | decide | exact ⟨512, by decide⟩ | (norm_num [BitVec.toNat_ofNat])

theorem pW_pte (o : Notification) : ptesOf (pW o) .normalPtT pX = some .invalidPTE := by
  have hp : ptsOf (pW o) pX = some ptZ := by
    simp [ptsOf, aobjsOf, optMap, pW_kX, aobjOf, ptOf]
  unfold ptesOf levelPteOf
  simp [lookup_bind_eq, Lookup.oassert, Lookup.oreturn, Lookup.ofail, oapply, pX_base, hp,
    pX_al, ptType, ptZ, ptApply]

theorem noEdge_ptZ : NoEdgeObj (some (.archObj (.pageTable ptZ))) :=
  ⟨fun idx cap h => by simp [capOf] at h, fun t h => by simp at h, fun vc h => by simp at h, fun sc n h => by simp at h,
    fun n h => by simp at h, fun r h => by simp at h, fun sc n h => by simp at h,
    fun e ⟨i, hi⟩ => hi.symm, fun r h => h⟩

theorem pW_refined {o : Notification} (ho : o = nIdle ∨ o = nAct) : PasRefined aagP (pW o) := by
  have base : PasRefined aagP (emb (jS (fBase o))) := pasRefined_emb.2 (wit_refinedD (jS_witSt (fBase_ok o (ntfn_ok ho))))
  have ch : ∀ x, (pW o).kheap x ≠ (emb (jS (fBase o))).kheap x → x = pX := fun x hx => by
    by_contra e
    exact hx (by rw [pW_kheap, Function.update_of_ne e]; rfl)
  refine PasRefined.of_noEdgeHeap base (fun x hx => Or.inl ?_) (fun x t hx ht => ?_) rfl rfl rfl
  · rw [ch x hx, pW_kX]; exact noEdge_ptZ
  · rw [ch x hx, pW_kX] at ht; cases ht

theorem pW_pair : ReadsEquiv aagP (pW nIdle) (pW nAct) ∧ AffectsEquiv aagP ExL.lo (pW nIdle) (pW nAct) ∧ pW nIdle ≠ pW nAct := by
  obtain ⟨hR, hA, -⟩ := jS_pair_gen aagP ExL.lo rfl gD_hidden (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  replace hR : ReadsEquiv aagP (jS (fBase nIdle)) (jS (fBase nAct)) := hR
  replace hA : AffectsEquiv aagP ExL.lo (jS (fBase nIdle)) (jS (fBase nAct)) := hA
  refine ⟨(ReadsEquiv.emb hR).write_same_pt pX ptZ, (AffectsEquiv.emb hA).write_same_pt pX ptZ, fun e => pair_ne ?_⟩
  have := congrArg (fun s : State DetExt => s.kheap 0) e
  simp only [pW_k0] at this
  simpa using this

theorem getPt_memOf {σ : State DetExt} {b : ObjRef} {pt : PT} (hk : σ.kheap b = some (.archObj (.pageTable pt))) :
    (pt, σ) ∈ ((getPt b : SMonad DetExt PT) σ).1 := by
  have hh : ptsOf σ b = some pt := by simp [ptsOf, aobjsOf, optMap, hk, aobjOf, ptOf]
  unfold getPt NonDet.getsMap
  exact ⟨(ptsOf σ, σ), rfl, assertOpt_some_memD hh σ⟩

theorem storePte_memOf {σ : State DetExt} {ptT : PtType} {p : ObjRef} {pte : PTE} {pt : PT} (hal : isAligned p pteBits)
    (hk : σ.kheap (tableBase ptT p) = some (.archObj (.pageTable pt))) (hty : ptType pt = ptT) :
    ((), updK σ (tableBase ptT p) (.archObj (.pageTable (ptUpd pt (tableIndex ptT p) pte)))) ∈
      ((storePte ptT p pte : SMonad DetExt Unit) σ).1 := by
  unfold storePte
  refine ⟨((), σ), ⟨hal, rfl⟩, (tableBase ptT p, σ), rfl, (pt, σ), getPt_memOf hk, ((), σ), ⟨hty, rfl⟩, ?_⟩
  unfold setPt
  refine ⟨(pt, σ), getPt_memOf hk, ?_⟩
  unfold setObject
  refine ⟨(.archObj (.pageTable pt), σ), assertOpt_some_memD hk σ, ((), σ), ⟨?_, rfl⟩, (σ, σ), rfl, rfl⟩
  cases pt <;> simp [aType, aaType, ptUpd, ptType]

theorem dm_ex (f : MachineRestMonad Unit) (σ : State DetExt) :
    NEat (doMachineOp (machineOpLift f) : SMonad DetExt Unit) σ := by
  obtain ⟨⟨r, ms'⟩, h⟩ := ml_ex f σ.machineState
  exact ⟨_, doMachineOp_mem_rev h⟩

theorem upd4_kX {σ : State DetExt} {ko : KernelObject} (v : KernelObject) (h : σ.kheap pX = some ko) :
    ({ σ with kheap := Function.update σ.kheap 4 (some v) } : State DetExt).kheap pX = some ko := by
  show Function.update σ.kheap 4 (some v) pX = some ko
  rw [Function.update_of_ne (show pX ≠ (4 : ObjRef) by decide)]
  exact h

/-- The page-table map has an outcome on `pW o` (the capability slot `(4, [false])`, the entry written at `pX`). -/
theorem ptMap_ex (o : Notification) (cap : ArchCap) (pte : PTE) :
    NEat (performPtInvMap cap (4, [false]) pte pX 0 : SMonad DetExt Unit) (pW o) := by
  unfold performPtInvMap
  rw [lvl0]
  refine NEat.bind_of () _ (setCap_cnode_memD (idx := [false]) (.archObjectCap cap) (pW_k4 o) csF_wf rfl) ?_
  refine NEat.bind_of () _ (storePte_memOf (pt := ptZ) pX_al (by rw [pX_base]; exact upd4_kX _ (pW_kX o)) rfl) ?_
  exact dm_ex _ _

theorem getPte_memOf {σ : State DetExt} {ptT : PtType} {p : ObjRef} {v : PTE} (h : ptesOf σ ptT p = some v) :
    (v, σ) ∈ ((getPte ptT p : SMonad DetExt PTE) σ).1 := by
  unfold getPte NonDet.getsMap
  exact ⟨(ptesOf σ ptT, σ), rfl, assertOpt_some_memD h σ⟩

theorem NEat.dm_bind {f : MachineRestMonad Unit} {g : Unit → SMonad DetExt Unit} {s : State DetExt}
    (hg : ∀ s', NEat (g ()) s') : NEat (doMachineOp (machineOpLift f) >>= g) s := by
  obtain ⟨⟨u, s'⟩, h⟩ := dm_ex f s
  exact NEat.bind_of () s' h (hg s')

/-- The page map has an outcome on `pW o` (the old entry is invalid: no TLB invalidation). -/
theorem pgMap_ex (o : Notification) (cap : ArchCap) (pte : PTE) :
    NEat (performPgInvMap cap (4, [false]) pte pX 0 : SMonad DetExt Unit) (pW o) := by
  unfold performPgInvMap
  rw [lvl0]
  refine NEat.bind_of .invalidPTE _ (getPte_memOf (pW_pte o)) ?_
  refine NEat.bind_of () _ (setCap_cnode_memD (idx := [false]) (.archObjectCap cap) (pW_k4 o) csF_wf rfl) ?_
  refine NEat.bind_of () _ (storePte_memOf (pt := ptZ) pX_al (by rw [pX_base]; exact upd4_kX _ (pW_kX o)) rfl) ?_
  refine NEat.dm_bind fun s' => ⟨((), s'), ?_⟩
  unfold NonDet.when
  rw [if_neg (by simp)]
  exact Set.mem_singleton _

theorem pW_canRead : aagP.canRead (4, [false]).1 ∧ aagP.canRead (tableBase (levelType (0 : VmLevel)) pX) :=
  ⟨canRead_of_owned (by simp [aagP, wAag]), by rw [lvl0, pX_base]; exact canRead_of_owned (by simp [aagP, wAag, pX])⟩

/-- **`performPtInvMap_rr` at `DetExt`** (diagonal policy `gD`, `PolicyWfNI`): the empty page table at `pX`, the capability slot `(4, [false])`; the
two states differ in the hidden notification `0`, both are `PasRefined`, and the outcomes exist and stay `ReadsEquiv`/`AffectsEquiv`. -/
theorem ptMap_witness :
    PasRefined aagP (pW nIdle) ∧ PasRefined aagP (pW nAct) ∧ ReadsEquiv aagP (pW nIdle) (pW nAct) ∧
    AffectsEquiv aagP ExL.lo (pW nIdle) (pW nAct) ∧ pW nIdle ≠ pW nAct ∧
    ∃ x y : Unit × State DetExt, x ∈ ((performPtInvMap .asidControlCap (4, [false]) (.pageTablePTE 0) pX 0 : SMonad DetExt Unit) (pW nIdle)).1 ∧
      y ∈ ((performPtInvMap .asidControlCap (4, [false]) (.pageTablePTE 0) pX 0 : SMonad DetExt Unit) (pW nAct)).1 ∧
      ReadsEquiv aagP x.2 y.2 ∧ AffectsEquiv aagP ExL.lo x.2 y.2 := by
  obtain ⟨hR, hA, hne⟩ := pW_pair
  obtain ⟨x, hx⟩ := ptMap_ex nIdle .asidControlCap (.pageTablePTE 0)
  obtain ⟨y, hy⟩ := ptMap_ex nAct .asidControlCap (.pageTablePTE 0)
  have rr := performPtInvMap_rr aagP ExL.lo .asidControlCap (4, [false]) (.pageTablePTE 0) pX 0 _ _ hR hA pW_canRead pW_canRead x hx y hy
  exact ⟨pW_refined (Or.inl rfl), pW_refined (Or.inr rfl), hR, hA, hne, x, y, hx, hy, rr.2.1, rr.2.2⟩

/-- **`performPgInvMap_rr` at `DetExt`**: the same pair; the old entry is invalid, so no TLB invalidation runs. -/
theorem pgMap_witness :
    PasRefined aagP (pW nIdle) ∧ PasRefined aagP (pW nAct) ∧ ReadsEquiv aagP (pW nIdle) (pW nAct) ∧
    AffectsEquiv aagP ExL.lo (pW nIdle) (pW nAct) ∧ pW nIdle ≠ pW nAct ∧
    ∃ x y : Unit × State DetExt, x ∈ ((performPgInvMap .asidControlCap (4, [false]) (.pageTablePTE 0) pX 0 : SMonad DetExt Unit) (pW nIdle)).1 ∧
      y ∈ ((performPgInvMap .asidControlCap (4, [false]) (.pageTablePTE 0) pX 0 : SMonad DetExt Unit) (pW nAct)).1 ∧
      ReadsEquiv aagP x.2 y.2 ∧ AffectsEquiv aagP ExL.lo x.2 y.2 := by
  obtain ⟨hR, hA, hne⟩ := pW_pair
  obtain ⟨x, hx⟩ := pgMap_ex nIdle .asidControlCap (.pageTablePTE 0)
  obtain ⟨y, hy⟩ := pgMap_ex nAct .asidControlCap (.pageTablePTE 0)
  have rr := performPgInvMap_rr aagP ExL.lo .asidControlCap (4, [false]) (.pageTablePTE 0) pX 0 _ _ hR hA pW_canRead pW_canRead x hx y hy
  exact ⟨pW_refined (Or.inl rfl), pW_refined (Or.inr rfl), hR, hA, hne, x, y, hx, hy, rr.2.1, rr.2.2⟩

/-! ### Real capability arguments and outcomes that differ (the slot `(4, [false])` still holds the family's endpoint cap before the call) -/

/-- `m` never changes the hidden object `0`. -/
def Keeps0 {α : Type} (m : SMonad DetExt α) : Prop := ∀ (σ : State DetExt), ∀ x ∈ (m σ).1, x.2.kheap 0 = σ.kheap 0

theorem Keeps0.bind {α β : Type} {m : SMonad DetExt α} {f : α → SMonad DetExt β} (hm : Keeps0 m) (hf : ∀ a, Keeps0 (f a)) :
    Keeps0 (m >>= f) := fun σ x hx => by
  obtain ⟨y, hy, h⟩ := bind_mem hx
  exact (hf _ _ x h).trans (hm σ y hy)

theorem keeps0_setCap4 (c : Cap) (idx : CnodeIndex) : Keeps0 (setCap c (4, idx) : SMonad DetExt Unit) := fun σ x hx => by
  obtain ⟨-, ko, -, -, e⟩ := setCap_mem hx
  rw [e]
  exact Function.update_of_ne (show (0 : ObjRef) ≠ 4 by decide) (some ko) σ.kheap

theorem keeps0_storePte (pte : PTE) : Keeps0 (storePte (levelType (0 : VmLevel)) pX pte : SMonad DetExt Unit) := fun σ x hx => by
  obtain ⟨-, pt, -, -, e⟩ := storePte_mem' hx
  rw [e, lvl0, pX_base]
  exact Function.update_of_ne (show (0 : ObjRef) ≠ pX by decide) (some (.archObj (.pageTable (ptUpd pt (tableIndex .normalPtT pX) pte)))) σ.kheap

theorem keeps0_mop {α : Type} (m : MachineMonad α) : Keeps0 (doMachineOp m : SMonad DetExt α) := fun σ x hx => by
  obtain ⟨ms, e, -⟩ := doMachineOp_mem hx
  rw [e]

theorem keeps0_ptMap (cap : ArchCap) (pte : PTE) : Keeps0 (performPtInvMap cap (4, [false]) pte pX 0 : SMonad DetExt Unit) :=
  (keeps0_setCap4 _ _).bind fun _ => (keeps0_storePte pte).bind fun _ => keeps0_mop _

theorem keeps0_tlb (a : Asid) (v : VSpaceRef) : Keeps0 (invalidateTlbByAsidVa a v : SMonad DetExt Unit) := fun σ x hx => by
  obtain ⟨mr, e⟩ := invalidateTlbByAsidVa_eval hx
  rw [e]; rfl

theorem keeps0_pgMap (cap : ArchCap) (pte : PTE) : Keeps0 (performPgInvMap cap (4, [false]) pte pX 0 : SMonad DetExt Unit) := by
  have g : Keeps0 (getPte (levelType (0 : VmLevel)) pX : SMonad DetExt PTE) := fun σ x hx => by rw [(getPte_mem' hx).2]
  refine g.bind fun old => (keeps0_setCap4 _ _).bind fun _ => (keeps0_storePte pte).bind fun _ => (keeps0_mop _).bind fun _ => ?_
  intro σ x hx
  unfold NonDet.when at hx
  by_cases c : old ≠ PTE.invalidPTE
  · rw [if_pos c] at hx
    obtain ⟨y, hy, h⟩ := bind_mem hx
    exact (keeps0_tlb _ _ _ x h).trans (by rw [(assertOpt_mem hy).2])
  · rw [if_neg c] at hx
    rw [pure_mem hx]

/-- The witness shape for a map: both states `PasRefined`; the outcomes exist, stay equivalent **and differ**. -/
def MapWitNe (m : SMonad DetExt Unit) : Prop :=
    PasRefined aagP (pW nIdle) ∧ PasRefined aagP (pW nAct) ∧
    ∃ x y : Unit × State DetExt, x ∈ (m (pW nIdle)).1 ∧ y ∈ (m (pW nAct)).1 ∧
      ReadsEquiv aagP x.2 y.2 ∧ AffectsEquiv aagP ExL.lo x.2 y.2 ∧ x.2 ≠ y.2

theorem map_witness_ne {m : SMonad DetExt Unit} {P : State DetExt → Prop} (rr : ReadsRespects aagP ExL.lo P m) (hP : ∀ σ, P σ)
    (ex : ∀ o, NEat m (pW o)) (k : Keeps0 m) : MapWitNe m := by
  obtain ⟨hR, hA, -⟩ := pW_pair
  obtain ⟨x, hx⟩ := ex nIdle
  obtain ⟨y, hy⟩ := ex nAct
  have r := rr _ _ hR hA (hP _) (hP _) x hx y hy
  refine ⟨pW_refined (Or.inl rfl), pW_refined (Or.inr rfl), x, y, hx, hy, r.2.1, r.2.2, fun e => pair_ne ?_⟩
  have a := (k _ x hx).trans (pW_k0 _)
  have b := (k _ y hy).trans (pW_k0 _)
  rw [e, b] at a
  simpa using a.symm

/-- **`performPtInvMap_rr`** with a mapped page-table capability argument. -/
theorem ptMap_witness_cap (pte : PTE) :
    MapWitNe (performPtInvMap (.pageTableCap pX .normalPtT (some (1, 0))) (4, [false]) pte pX 0 : SMonad DetExt Unit) :=
  map_witness_ne (performPtInvMap_rr aagP ExL.lo _ (4, [false]) pte pX 0) (fun _ => pW_canRead) (fun o => ptMap_ex o _ pte)
    (keeps0_ptMap _ pte)

/-- **`performPgInvMap_rr`** with a mapped frame capability argument (the old entry is invalid: no TLB invalidation runs). -/
theorem pgMap_witness_cap (pte : PTE) :
    MapWitNe (performPgInvMap (.frameCap 8192 ∅ .armSmallPage false (some (1, 0))) (4, [false]) pte pX 0 : SMonad DetExt Unit) :=
  map_witness_ne (performPgInvMap_rr aagP ExL.lo _ (4, [false]) pte pX 0) (fun _ => pW_canRead) (fun o => pgMap_ex o _ pte)
    (keeps0_pgMap _ pte)

end

end Fl4ProofsA64.P4
