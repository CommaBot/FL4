/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2a, the extended VSpace world and the page map witness** (base: `ConfWitVsBaseX`).
`xwv_st2` replaces the PT, the ASID pool, adds a second empty PML4 and puts a cap in slot `0`; `xwv_refined2` / `xwv_equiv2` hold for every
such world whose replaced parts stay in the subject's label (`XwvOk`).
`xwv_map_witness`: `pageMap` writes a read/write small-page PTE into slot `0` of the PT (`setCap`, `storePte`, paging-structure-cache
flush): entry and exit `PasRefined`, runs on both sides, exits related and different. The theorem used is `pageMap_rr` (not the dispatcher
`archPerform_rr`). [P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfWitVsX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

def xwv_F : ObjRef := 0xA20000#64
def xwv_R2 : ObjRef := 0xA15000#64
def xwv_g0 : AsidLowIndex → Option ObjRef := fun i => if i = asidLowBitsOf 1 then some xwv_R else none
def xwv_r2 : KernelObject := .archObj (.pageMapL4 fun _ => .invalidPML4E)

/-- The base world with the PT, the pool, a second empty PML4 and the cap in slot `0` replaced. -/
def xwv_st2 (q : Priority) (c : Cap) (f1 : BitVec 9 → PTE) (g : AsidLowIndex → Option ObjRef) (ms : MachineState) : State DetExt :=
  updHeap (updHeap (updHeap (updHeap (xwv_st q xwv_e2 (xwv_cap none) ms) xwv_T (.archObj (.pageTable f1)))
    xwv_P (.archObj (.asidPool g))) xwv_R2 xwv_r2) xwp_t1 (.tcb (xwv_tcb c))

theorem xwv_cases2 {q : Priority} {c : Cap} {f1 : BitVec 9 → PTE} {g : AsidLowIndex → Option ObjRef} {ms : MachineState}
    {p : ObjRef} {ko : KernelObject} (h : (xwv_st2 q c f1 g ms).kheap p = some ko) :
    (p = xwp_t1 ∧ ko = .tcb (xwv_tcb c)) ∨ (p = xwv_R2 ∧ ko = xwv_r2) ∨ (p = xwv_P ∧ ko = .archObj (.asidPool g)) ∨
    (p = xwv_T ∧ ko = .archObj (.pageTable f1)) ∨
    (p ≠ xwp_t1 ∧ p ≠ xwv_P ∧ p ≠ xwv_T ∧ xwv_heap q xwv_e2 (xwv_cap none) p = some ko) := by
  change Function.update (Function.update (Function.update (Function.update (xwv_heap q xwv_e2 (xwv_cap none)) xwv_T
    (some (.archObj (.pageTable f1)))) xwv_P (some (.archObj (.asidPool g)))) xwv_R2 (some xwv_r2)) xwp_t1
    (some (.tcb (xwv_tcb c))) p = some ko at h
  simp only [Function.update_apply] at h
  split_ifs at h with h1 h2 h3 h4
  · exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · exact Or.inr (Or.inl ⟨h2, (Option.some.inj h).symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, (Option.some.inj h).symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, (Option.some.inj h).symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h3, h4, h⟩)))

/-- The replaced parts reach only the subject's label. -/
structure XwvOk (c : Cap) (f1 : BitVec 9 → PTE) (g : AsidLowIndex → Option ObjRef) : Prop where
  cap : xww_CapL wAagSX xwp_t1 c
  pt : ∀ i fr a r, f1 i = .smallPagePTE fr a r → ∀ z ∈ ptrRange (ptrFromPAddr fr) 12, wAagSX.objAbs z = ExL.lo
  pool : ∀ i r, nativeAsidRoot (g i) = some r → wAagSX.objAbs r = ExL.lo

theorem xwv_refined2 (q : Priority) {c : Cap} {f1 : BitVec 9 → PTE} {g : AsidLowIndex → Option ObjRef} (ok : XwvOk c f1 g)
    (ms : MachineState) : PasRefined wAagSX (xwv_st2 q c f1 g ms) := by
  have arch : ∀ (p : ObjRef) (a : ArchKernelObj), (∀ v, a ≠ .vcpu v) → xws_Ok p (.archObj a) := fun p a ha =>
    ⟨by cases a <;> first | trivial | exact absurd rfl (ha _), fun i c e => by cases e⟩
  have k : ∀ p ko, (xwv_st2 q c f1 g ms).kheap p = some ko → xws_Ok p ko := fun p ko h => by
    rcases xwv_cases2 h with ⟨rfl, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, -, hb⟩
    · have a1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwv_lo (by decide)
      have a2 : wAagSX.objAbs xwp_s1 = ExL.lo := xwv_lo (by decide)
      have a3 : wAagSX.objAbs xwp_n1 = ExL.lo := xwv_lo (by decide)
      refine ⟨by simp [xww_ObjL, xwv_tcb, xww_tcb, defaultTcb, tcbStToAuth, xwp_domLo, a1, a2, a3], fun i c' e => ?_⟩
      have : c' = c ∨ c' = .nullCap := by
        simp only [capOf, tcbCnodeMap, Function.update_apply, xwv_tcb, xww_tcb, defaultTcb] at e
        split_ifs at e <;> simp_all
      rcases this with rfl | rfl
      · exact ok.cap
      · exact xws_null _
    · exact arch _ _ (fun _ h => by cases h)
    · exact arch _ _ (fun _ h => by cases h)
    · exact arch _ _ (fun _ h => by cases h)
    · exact xwv_ok hb
  refine xww_pasRefined
    { wf := xwp_wf, refl := fun _ _ => rfl, irqN := fun _ => show wAagSX.objAbs xww_irqN = ExL.lo from xwv_lo (by decide),
      obj := fun p ko h => (k p ko h).1, cap := fun sl c h => ?_, cdt := fun _ _ h => (by cases h),
      pool := fun asid pp h => ?_, vs := fun p x h => ?_ }
  · unfold capsOfState at h
    split at h
    · rename_i ko hk
      exact (k _ _ hk).2 _ _ h
    · cases h
  · change xwv_tbl (asidHighBitsOf asid) = some pp at h
    unfold xwv_tbl at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    refine ⟨show ExL.lo = wAagSX.objAbs xwv_P from (xwv_lo (by decide)).symm, fun f root hk hn => ?_⟩
    rcases xwv_cases2 hk with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, e⟩ | ⟨h1, -⟩ | ⟨-, h1, -⟩
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · injection e with e1; injection e1 with e2
      subst e2
      exact ok.pool _ _ hn
    · exact absurd h1 (by decide)
    · exact absurd rfl h1
  · obtain ⟨ko, -, hk, hx⟩ := h
    rcases xwv_cases2 hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, -, -, hb⟩
    · exact (VsEdge.vs hx).elim
    · rcases hx with ⟨r, hr, -⟩ | ⟨r, hr, -⟩ | ⟨r, n, R, hr, -⟩
      · exact hr.elim
      · obtain ⟨_, _, _, _, -, hf, -⟩ := hr; cases hf
      · exact hr.elim
    · rcases hx with ⟨r, hr, rfl⟩ | ⟨r, hr, -⟩ | ⟨r, n, R, hr, -⟩
      · obtain ⟨i, hi⟩ := hr
        rw [ok.pool i r hi]
        exact (xwv_lo (p := xwv_P) (by decide)).symm
      · exact hr.elim
      · exact hr.elim
    · rcases hx with ⟨r, hr, -⟩ | ⟨r, hr, -⟩ | ⟨r, n, R, ⟨i, fr, a, hf, rfl, rfl⟩, hz, -⟩
      · exact hr.elim
      · exact hr.elim
      · rw [ok.pt i fr a R hf _ hz]
        exact (xwv_lo (p := xwv_T) (by decide)).symm
    · exact xwv_edge (Or.inl rfl) hb hx

/-- Away from the four replaced objects the heap is the base world's. -/
theorem xwv_k2 (q : Priority) (c : Cap) (f1 : BitVec 9 → PTE) (g : AsidLowIndex → Option ObjRef) (ms : MachineState) {p : ObjRef}
    (h1 : p ≠ xwp_t1) (h2 : p ≠ xwv_R2) (h3 : p ≠ xwv_P) (h4 : p ≠ xwv_T) :
    (xwv_st2 q c f1 g ms).kheap p = xwv_heap q xwv_e2 (xwv_cap none) p := by
  unfold xwv_st2 updHeap
  dsimp only
  rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h4]
  rfl

theorem xwv_ne2 {c c' : Cap} {f f' : BitVec 9 → PTE} {g g' : AsidLowIndex → Option ObjRef} {m m' : MachineState} :
    xwv_st2 0 c f g m ≠ xwv_st2 1 c' f' g' m' := fun h => by
  let pr : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  have q : (0 : Priority) ≠ 1 := by decide
  have t2 : ∀ q c f g m, (xwv_st2 q c f g m).kheap xwp_t2 = (xww_objs q).lookup xwp_t2 := fun q c f g m => by
    rw [xwv_k2 q c f g m (by decide) (by decide) (by decide) (by decide)]
    unfold xwv_heap
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have this : pr ((xwv_st2 0 c f g m).kheap xwp_t2) = pr ((xwv_st2 1 c' f' g' m').kheap xwp_t2) :=
    congrArg (fun s : State DetExt => pr (s.kheap xwp_t2)) h
  rw [t2, t2] at this
  exact q this

/-- The entry pair: both runs write the same four objects into the base pair. -/
theorem xwv_equiv2 (c : Cap) (f1 : BitVec 9 → PTE) (g : AsidLowIndex → Option ObjRef) :
    ReadsEquivX wAagSX (xwv_st2 0 c f1 g xwv_m0) (xwv_st2 1 c f1 g xwv_m0) ∧
    AffectsEquivX wAagSX ExL.lo (xwv_st2 0 c f1 g xwv_m0) (xwv_st2 1 c f1 g xwv_m0) := by
  have b : ReadsEquivX wAagSX (xwv_st 0 xwv_e2 (xwv_cap none) xwv_m0) (xwv_st 1 xwv_e2 (xwv_cap none) xwv_m0) ∧
      AffectsEquivX wAagSX ExL.lo (xwv_st 0 xwv_e2 (xwv_cap none) xwv_m0) (xwv_st 1 xwv_e2 (xwv_cap none) xwv_m0) :=
    ⟨{ xwv_equiv.1 with states := fun d hd => xwv_states _ _ _ (fun l h => by subst h; exact xwp_reads_lo hd) },
      fun _ => xwv_states _ _ _ (fun _ x => xwp_reads_lo x)⟩
  exact ⟨xca_reads_write (xca_reads_write (xca_reads_write (xca_reads_write b.1 _ _) _ _) _ _) _ _,
    xca_affects_write (xca_affects_write (xca_affects_write (xca_affects_write b.2 _ _) _ _) _ _) _ _⟩

theorem xwv_t1_2 (q : Priority) (c : Cap) (f1 : BitVec 9 → PTE) (g : AsidLowIndex → Option ObjRef) (ms : MachineState) :
    (xwv_st2 q c f1 g ms).kheap xwp_t1 = some (.tcb (xwv_tcb c)) := by
  unfold xwv_st2 updHeap
  dsimp only
  rw [Function.update_self]

/-! ### Page map -/

def xwv_pte : PTE := .smallPagePTE (addrFromPPtr xwv_F) default {Rights.allowRead, Rights.allowWrite}
def xwv_f1' : BitVec 9 → PTE := Function.update xwv_f1 0 xwv_pte
def xwv_pg : Cap := .archObjectCap (.pageCap false xwv_F {Rights.allowRead, Rights.allowWrite} .vmVSpaceMap .x64SmallPage (some (1, 0)))
def xwv_mapI : PageInvocation := .pageMap xwv_pg xwv_slot (.vmPTE xwv_pte, xwv_T) xwv_R

theorem xwv_frame : ∀ z ∈ ptrRange xwv_F 12, wAagSX.objAbs z = ExL.lo := fun z hz => by
  obtain ⟨h1, h2⟩ := hz
  refine xwv_lo ?_
  simp only [xwp_hiObjs, List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> revert h1 h2 <;> decide

theorem xwv_mapOk0 : XwvOk (xwv_cap none) xwv_f1 xwv_g0 := by
  refine ⟨xwv_capL none, fun _ _ _ _ h => (by cases h), fun i r h => ?_⟩
  unfold xwv_g0 at h
  split_ifs at h
  · have hr : nativeAsidRoot (some xwv_R) = some xwv_R := if_pos (by decide)
    obtain rfl := Option.some.inj (hr.symm.trans h)
    exact xwv_lo (by decide)
  · cases h

theorem xwv_mapOk1 : XwvOk xwv_pg xwv_f1' xwv_g0 := by
  have a1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwv_lo (by decide)
  refine ⟨?_, fun i fr a r h => ?_, xwv_mapOk0.pool⟩
  · have al : ∀ x, wAagSX.asidAbs x = ExL.lo := fun _ => rfl
    constructor <;> simp [xwv_pg, objRefsAc, archObjRefsAc, pageBitsForSize, untypedRange, capIrqsControlled, acapAsid, a1, al]
    exact fun z hz => xwv_frame z hz
  · unfold xwv_f1' at h
    rw [Function.update_apply] at h
    split_ifs at h
    · unfold xwv_pte at h
      injection h with e1
      subst e1
      rw [xwv_back]
      exact xwv_frame
    · cases h

theorem xwv_mapRun (q : Priority) : ∃ ms, (([] : List Data), xwv_st2 q xwv_pg xwv_f1' xwv_g0 ms) ∈
    ((performPageInvocation xwv_mapI : SMonad DetExt (List Data)) (xwv_st2 q (xwv_cap none) xwv_f1 xwv_g0 xwv_m0)).1 := by
  obtain ⟨ms, inv⟩ := xwv_mop (invalidateLocalPageStructureCacheASIDImpl (addrFromPPtr xwv_R) (ucast 64 (1 : Asid)))
    (xwv_st2 q xwv_pg xwv_f1' xwv_g0 xwv_m0)
  refine ⟨ms, ?_⟩
  have set := setCap_tcb_mk (xwv_t1_2 q (xwv_cap none) xwv_f1 xwv_g0 xwv_m0) xwv_pg (by decide : 0 < 3)
  have e1 : updHeap (xwv_st2 q (xwv_cap none) xwv_f1 xwv_g0 xwv_m0) xwp_t1 (.tcb (tcbSetField (xwv_tcb (xwv_cap none)) xwv_pg 0)) =
      xwv_st2 q xwv_pg xwv_f1 xwv_g0 xwv_m0 := by
    unfold xwv_st2 updHeap
    simp only [Function.update_idem]
    rfl
  rw [e1] at set
  have hT : (xwv_st2 q xwv_pg xwv_f1 xwv_g0 xwv_m0).kheap xwv_T = some (.archObj (.pageTable xwv_f1)) := by
    unfold xwv_st2 updHeap
    dsimp only
    rw [Function.update_of_ne (show xwv_T ≠ xwp_t1 by decide), Function.update_of_ne (show xwv_T ≠ xwv_R2 by decide),
      Function.update_of_ne (show xwv_T ≠ xwv_P by decide), Function.update_self]
  have b : xwv_T &&& ~~~(mask ptBits) = xwv_T := by decide
  have o : (ucast 9 ((xwv_T &&& mask ptBits) >>> wordSizeBits) : BitVec 9) = 0 := by decide
  have e2 : updHeap (xwv_st2 q xwv_pg xwv_f1 xwv_g0 xwv_m0) xwv_T (.archObj (.pageTable xwv_f1')) =
      xwv_st2 q xwv_pg xwv_f1' xwv_g0 xwv_m0 := by
    unfold xwv_st2 updHeap
    dsimp only
    rw [Function.update_comm (show xwp_t1 ≠ xwv_T by decide), Function.update_comm (show xwv_R2 ≠ xwv_T by decide),
      Function.update_comm (show xwv_P ≠ xwv_T by decide), Function.update_idem]
  have store : ((), xwv_st2 q xwv_pg xwv_f1' xwv_g0 xwv_m0) ∈
      ((storePte xwv_T xwv_pte : SMonad DetExt Unit) (xwv_st2 q xwv_pg xwv_f1 xwv_g0 xwv_m0)).1 := by
    unfold storePte
    refine bind_ex (_, _) rfl (bind_ex (_, _) rfl ?_)
    rw [b, o]
    refine bind_ex (xwv_f1, _) (bind_ex (_, _) (getObject_mk hT) rfl) (bind_ex (_, _) rfl ?_)
    have s := setObject_mk (ko' := .archObj (.pageTable xwv_f1')) hT rfl
    rw [e2] at s
    exact s
  unfold performPageInvocation xwv_mapI
  refine bind_ex (_, _) set (bind_ex (_, _) store ?_)
  exact bind_ex ((1 : Asid), _) rfl (bind_ex (_, _) inv rfl)

/-- **The page map witness.** -/
theorem xwv_map_witness [X86HwP] : PolicyWfNI wAagSX ∧
    PasRefined wAagSX (xwv_st2 0 (xwv_cap none) xwv_f1 xwv_g0 xwv_m0) ∧
    PasRefined wAagSX (xwv_st2 1 (xwv_cap none) xwv_f1 xwv_g0 xwv_m0) ∧
    xwv_st2 0 (xwv_cap none) xwv_f1 xwv_g0 xwv_m0 ≠ xwv_st2 1 (xwv_cap none) xwv_f1 xwv_g0 xwv_m0 ∧
    ∃ x y, x ∈ ((performPageInvocation xwv_mapI : SMonad DetExt (List Data)) (xwv_st2 0 (xwv_cap none) xwv_f1 xwv_g0 xwv_m0)).1 ∧
      y ∈ ((performPageInvocation xwv_mapI : SMonad DetExt (List Data)) (xwv_st2 1 (xwv_cap none) xwv_f1 xwv_g0 xwv_m0)).1 ∧
      x.1 = y.1 ∧ ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 ∧
      PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨ms, hx⟩ := xwv_mapRun 0
  obtain ⟨mt, hy⟩ := xwv_mapRun 1
  have eq := xwv_equiv2 (xwv_cap none) xwv_f1 xwv_g0
  have r := pageMap_rr eq.1 eq.2 xwv_pg (ct := xwv_slot) (.vmPTE xwv_pte, xwv_T) xwv_R (xwp_read (p := xwp_t1) (by decide))
    _ hx _ hy
  exact ⟨xwp_wfNI, xwv_refined2 0 xwv_mapOk0 _, xwv_refined2 1 xwv_mapOk0 _, xwv_ne2, _, _, hx, hy, r.1, r.2.1, r.2.2,
    xwv_refined2 0 xwv_mapOk1 _, xwv_refined2 1 xwv_mapOk1 _, xwv_ne2⟩

end

end Fl4Proofs.P4
