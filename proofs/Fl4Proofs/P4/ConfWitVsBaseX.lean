/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2a, the VSpace witness world**: a real `PML4 → PDPT → PD → PT` chain under ASID `1`
(table → pool → PML4), a page-table cap in the subject thread's slot `0`, and the hidden thread's priority `q`. The PD entry `e`, the cap
`c` and the machine state are parameters, so exit states of runs are worlds of the same shape.
`xwv_refined`: `PasRefined` including the VSpace edges. `xwv_equiv`: the two entry states (`q = 0, 1`) are related; `xwv_ne`: different.
No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitEquivX
import Fl4Proofs.P4.ConfWitSigX
import Fl4Proofs.P4.AcVsAsid

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

def xwv_P : ObjRef := 0xA10000#64
def xwv_R : ObjRef := 0xA11000#64
def xwv_D1 : ObjRef := 0xA12000#64
def xwv_D2 : ObjRef := 0xA13000#64
def xwv_T : ObjRef := 0xA14000#64

def xwv_pool : KernelObject := .archObj (.asidPool fun i => if i = asidLowBitsOf 1 then some xwv_R else none)
def xwv_e4 : PML4E := .pdPointerTablePML4E (addrFromPPtr xwv_D1) default default
def xwv_e3 : PDPTE := .pageDirectoryPDPTE (addrFromPPtr xwv_D2) default default
def xwv_e2 : PDE := .pageTablePDE (addrFromPPtr xwv_T) default default
def xwv_f4 : BitVec 9 → PML4E := fun i => if i = 0 then xwv_e4 else .invalidPML4E
def xwv_f3 : BitVec 9 → PDPTE := fun i => if i = 0 then xwv_e3 else .invalidPDPTE
def xwv_f2 (e : PDE) : BitVec 9 → PDE := fun i => if i = 0 then e else .invalidPDE
def xwv_f1 : BitVec 9 → PTE := fun _ => .invalidPTE

def xwv_mapped : Option (Asid × VSpaceRef) := some (1, 0)
def xwv_cap (m : Option (Asid × VSpaceRef)) : Cap := .archObjectCap (.pageTableCap xwv_T m)
def xwv_tcb (c : Cap) : Tcb := { xww_tcb xwp_loD xwp_n1 xwp_s1 0 with tcbCtable := c }
def xwv_slot : CslotPtr := (xwp_t1, tcbCnodeIndex 0)

def xwv_heap (q : Priority) (e : PDE) (c : Cap) : ObjRef → Option KernelObject := fun p =>
  if p = xwp_t1 then some (.tcb (xwv_tcb c)) else if p = xwv_D2 then some (.archObj (.pageDirectory (xwv_f2 e)))
  else if p = xwv_T then some (.archObj (.pageTable xwv_f1)) else if p = xwv_D1 then some (.archObj (.pdPointerTable xwv_f3))
  else if p = xwv_R then some (.archObj (.pageMapL4 xwv_f4)) else if p = xwv_P then some xwv_pool else (xww_objs q).lookup p

def xwv_tbl : AsidHighIndex → Option ObjRef := fun h => if h = asidHighBitsOf 1 then some xwv_P else none

def xwv_st (q : Priority) (e : PDE) (c : Cap) (m : MachineState) : State DetExt :=
  { xww_state (xww_objs q) with
    kheap := xwv_heap q e c, archState := { initArchState with x64AsidTable := xwv_tbl }, machineState := m }

def xwv_m0 : MachineState := (xww_state (Z := DetExt) (xww_objs 0)).machineState
def xwv_S (q : Priority) : State DetExt := xwv_st q xwv_e2 (xwv_cap xwv_mapped) xwv_m0

theorem xwv_lo {p : ObjRef} (h : p ∉ xwp_hiObjs) : wAagSX.objAbs p = ExL.lo := xwp_lo h

/-- The heap's objects: the six of this file, or one of the base world's at another address. -/
theorem xwv_cases {q : Priority} {e : PDE} {c : Cap} {p : ObjRef} {ko : KernelObject} (h : xwv_heap q e c p = some ko) :
    (p = xwp_t1 ∧ ko = .tcb (xwv_tcb c)) ∨ (p = xwv_D2 ∧ ko = .archObj (.pageDirectory (xwv_f2 e))) ∨
    (p = xwv_T ∧ ko = .archObj (.pageTable xwv_f1)) ∨ (p = xwv_D1 ∧ ko = .archObj (.pdPointerTable xwv_f3)) ∨
    (p = xwv_R ∧ ko = .archObj (.pageMapL4 xwv_f4)) ∨ (p = xwv_P ∧ ko = xwv_pool) ∨
    (p ≠ xwp_t1 ∧ (p, ko) ∈ xww_objs q) := by
  unfold xwv_heap at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  · exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · exact Or.inr (Or.inl ⟨h2, (Option.some.inj h).symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, (Option.some.inj h).symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, (Option.some.inj h).symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, (Option.some.inj h).symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, (Option.some.inj h).symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, xww_mem h⟩)))))

/-- The base world's objects give no VSpace edge. -/
theorem xwv_baseEdge {q : Priority} {p : ObjRef} {ko : KernelObject} (h : (p, ko) ∈ xww_objs q) (x : ObjRef × Auth) :
    x ∉ VsEdge ko := fun hx => by
  have v := VsEdge.vs hx
  simp only [xww_objs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  all_goals first
    | exact v
    | (rcases hx with ⟨r, hr, -⟩ | ⟨r, hr, -⟩ | ⟨r, n, R, hr, -⟩ <;> exact hr)

theorem xwv_back (x : ObjRef) : ptrFromPAddr (addrFromPPtr x) = x := BitVec.sub_add_cancel x pptrBase

theorem xwv_edge {q : Priority} {e : PDE} {c : Cap} (he : e = xwv_e2 ∨ e = .invalidPDE) {p : ObjRef} {ko : KernelObject}
    (h : xwv_heap q e c p = some ko) {x : ObjRef × Auth} (hx : x ∈ VsEdge ko) : wAagSX.objAbs x.1 = wAagSX.objAbs p := by
  have lo : ∀ z ∈ [xwp_t1, xwv_P, xwv_R, xwv_D1, xwv_D2, xwv_T], wAagSX.objAbs z = ExL.lo := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> exact xwv_lo (by decide)
  rcases xwv_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, hm⟩
  · exact (VsEdge.vs hx).elim
  · rcases hx with ⟨r, hr, -⟩ | ⟨r, hr, rfl⟩ | ⟨r, n, R, hr, -⟩
    · exact hr.elim
    · obtain ⟨i, t, a, rg, hf, rfl⟩ := hr
      simp only [xwv_f2] at hf
      split_ifs at hf
      rcases he with rfl | rfl
      · cases hf
        rw [xwv_back, lo xwv_T (by simp), lo xwv_D2 (by simp)]
      · cases hf
    · obtain ⟨i, fr, a, hf, -⟩ := hr
      simp only [xwv_f2] at hf
      split_ifs at hf
      rcases he with rfl | rfl <;> cases hf
  · rcases hx with ⟨r, hr, -⟩ | ⟨r, hr, -⟩ | ⟨r, n, R, hr, -⟩
    · exact hr.elim
    · exact hr.elim
    · obtain ⟨i, fr, a, hf, -⟩ := hr
      cases hf
  · rcases hx with ⟨r, hr, -⟩ | ⟨r, hr, rfl⟩ | ⟨r, n, R, hr, -⟩
    · exact hr.elim
    · obtain ⟨i, t, a, rg, hf, rfl⟩ := hr
      simp only [xwv_f3, xwv_e3] at hf
      split_ifs at hf
      cases hf
      rw [xwv_back, lo xwv_D2 (by simp), lo xwv_D1 (by simp)]
    · obtain ⟨i, fr, a, hf, -⟩ := hr
      simp only [xwv_f3, xwv_e3] at hf
      split_ifs at hf
  · rcases hx with ⟨r, hr, -⟩ | ⟨r, hr, rfl⟩ | ⟨r, n, R, hr, -⟩
    · exact hr.elim
    · obtain ⟨i, t, a, rg, -, hf, rfl⟩ := hr
      simp only [xwv_f4, xwv_e4] at hf
      split_ifs at hf
      cases hf
      rw [xwv_back, lo xwv_D1 (by simp), lo xwv_R (by simp)]
    · exact hr.elim
  · rcases hx with ⟨r, hr, rfl⟩ | ⟨r, hr, -⟩ | ⟨r, n, R, hr, -⟩
    · obtain ⟨i, hi⟩ := hr
      dsimp only at hi
      by_cases c1 : i = asidLowBitsOf 1
      · rw [if_pos c1] at hi
        have : r = xwv_R := by
          have hn : nativeAsidRoot (some xwv_R) = some xwv_R := if_pos (by decide)
          exact Option.some.inj (hi.symm.trans hn)
        subst this
        rw [lo xwv_R (by simp), lo xwv_P (by simp)]
      · rw [if_neg c1] at hi; cases hi
    · exact hr.elim
    · exact hr.elim
  · exact absurd hx (xwv_baseEdge hm x)

theorem xwv_capL (m : Option (Asid × VSpaceRef)) : xww_CapL wAagSX xwp_t1 (xwv_cap m) := by
  have a1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwv_lo (by decide)
  have a2 : wAagSX.objAbs xwv_T = ExL.lo := xwv_lo (by decide)
  have al : ∀ x, wAagSX.asidAbs x = ExL.lo := fun _ => rfl
  constructor <;> simp [xwv_cap, objRefsAc, archObjRefsAc, aobjRef, untypedRange, capIrqsControlled, acapAsid, a1, a2, al]

theorem xwv_ok {q : Priority} {e : PDE} {m : Option (Asid × VSpaceRef)} {p : ObjRef} {ko : KernelObject}
    (h : xwv_heap q e (xwv_cap m) p = some ko) : xws_Ok p ko := by
  have arch : ∀ (p : ObjRef) (a : ArchKernelObj), (∀ v, a ≠ .vcpu v) → xws_Ok p (.archObj a) := fun p a ha =>
    ⟨by cases a <;> first | trivial | exact absurd rfl (ha _), fun i c e => by cases e⟩
  rcases xwv_cases h with ⟨rfl, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, hm⟩
  · have a1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwv_lo (by decide)
    have a2 : wAagSX.objAbs xwp_s1 = ExL.lo := xwv_lo (by decide)
    have a3 : wAagSX.objAbs xwp_n1 = ExL.lo := xwv_lo (by decide)
    refine ⟨by simp [xww_ObjL, xwv_tcb, xww_tcb, defaultTcb, tcbStToAuth, xwp_domLo, a1, a2, a3], fun i c e => ?_⟩
    have : c = xwv_cap m ∨ c = .nullCap := by
      simp only [capOf, tcbCnodeMap, Function.update_apply, xwv_tcb, xww_tcb, defaultTcb] at e
      split_ifs at e <;> simp_all
    rcases this with rfl | rfl
    · exact xwv_capL m
    · exact xws_null _
  · exact arch _ _ (fun _ h => by cases h)
  · exact arch _ _ (fun _ h => by cases h)
  · exact arch _ _ (fun _ h => by cases h)
  · exact arch _ _ (fun _ h => by cases h)
  · exact arch _ _ (fun _ h => by cases h)
  · exact xws_cleanOk (xww_objsOk q _ hm)

theorem xwv_refined (q : Priority) {e : PDE} (he : e = xwv_e2 ∨ e = .invalidPDE) (m : Option (Asid × VSpaceRef)) (ms : MachineState) :
    PasRefined wAagSX (xwv_st q e (xwv_cap m) ms) := by
  have k : ∀ p ko, (xwv_st q e (xwv_cap m) ms).kheap p = some ko → xws_Ok p ko := fun p ko h => xwv_ok h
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
    have hp : (xwv_st q e (xwv_cap m) ms).kheap xwv_P = some xwv_pool := by
      show xwv_heap q e (xwv_cap m) xwv_P = _
      unfold xwv_heap
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    have ef : f = fun i => if i = asidLowBitsOf 1 then some xwv_R else none := by
      have h2 := hp.symm.trans hk
      unfold xwv_pool at h2
      injection h2 with h3; injection h3 with h4; injection h4 with h5; exact h5.symm
    subst ef
    show wAagSX.objAbs root = ExL.lo
    by_cases c1 : asidLowBitsOf asid = asidLowBitsOf 1
    · simp only [if_pos c1] at hn
      have hr : nativeAsidRoot (some xwv_R) = some xwv_R := if_pos (by decide)
      obtain rfl := Option.some.inj (hr.symm.trans hn)
      exact xwv_lo (by decide)
    · simp only [if_neg c1] at hn; cases hn
  · obtain ⟨ko, -, hk, hx⟩ := h
    exact xwv_edge he hk hx

theorem xwv_ne {e e' : PDE} {c c' : Cap} {m m' : MachineState} : xwv_st 0 e c m ≠ xwv_st 1 e' c' m' := fun h => by
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  have q : (0 : Priority) ≠ 1 := by decide
  have t2 : ∀ q e c, xwv_heap q e c xwp_t2 = (xww_objs q).lookup xwp_t2 := fun q e c => by
    unfold xwv_heap
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have := congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) h
  change f (xwv_heap 0 e c xwp_t2) = f (xwv_heap 1 e' c' xwp_t2) at this
  rw [t2, t2] at this
  exact q this

theorem xwv_states (e : PDE) (c : Cap) (m : MachineState) {P : ExL → Prop} (hP : ∀ l, P l → l = ExL.lo) :
    StatesEquivForLabelsX wAagSX P (xwv_st 0 e c m) (xwv_st 1 e c m) := by
  have ne : ∀ p, P (wAagSX.objAbs p) → p ≠ xwp_t2 := fun p hp h => by
    subst h
    have := hP _ hp
    rw [xwp_hi (p := xwp_t2) (by decide)] at this
    cases this
  have hk : ∀ p, p ≠ xwp_t2 → xwv_heap 0 e c p = xwv_heap 1 e c p := fun p hp => by
    have l := xwe_lookup 0 1 [] p hp
    rw [List.append_nil, List.append_nil] at l
    unfold xwv_heap; rw [l]
  exact
    { kheap := fun p hp => hk p (ne p hp), machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩, cdt := fun _ _ => rfl,
      cdtList := fun _ _ => rfl, isOriginal := fun _ _ => rfl, irqStates := fun _ _ => rfl, irqNode := fun _ _ => rfl,
      x64Irq := fun _ _ => rfl, irqMasks := rfl, ioPorts := fun _ _ => rfl, readyQueues := fun _ _ => rfl, releaseQueue := rfl,
      fpu := fun _ _ => rfl,
      asids := fun a _ _ => ⟨rfl, fun p hp => by
        change xwv_tbl (asidHighBitsOf a) = some p at hp
        unfold xwv_tbl at hp
        split_ifs at hp
        obtain rfl := Option.some.inj hp
        have es : asidPoolOfX (xwv_st 0 e c m) xwv_P = asidPoolOfX (xwv_st 1 e c m) xwv_P := by
          have h : (xwv_st 0 e c m).kheap xwv_P = (xwv_st 1 e c m).kheap xwv_P := hk xwv_P (by decide)
          unfold asidPoolOfX; rw [h]
        rw [es]
        exact ⟨Iff.rfl, fun _ _ hx hy => by rw [hx] at hy; cases hy; rfl⟩⟩ }

theorem xwv_equiv : ReadsEquivX wAagSX (xwv_S 0) (xwv_S 1) ∧ AffectsEquivX wAagSX ExL.lo (xwv_S 0) (xwv_S 1) :=
  ⟨{ states := fun d hd => xwv_states _ _ _ (fun l h => by subst h; exact xwp_reads_lo hd), curThread := rfl, curDomain := rfl,
     schedulerAction := rfl, irqState := rfl, curTime := rfl, consumedTime := rfl, domainTime := rfl, domSched := rfl,
     curSc := fun _ => rfl, workUnits := rfl, timeState := rfl, lastMachineTime := rfl, releaseQueue := rfl,
     idleSc := rfl, x64Plat := rfl, x64NumIoapics := rfl, x64IoapicNirqs := rfl },
   fun _ => xwv_states _ _ _ (fun _ x => xwp_reads_lo x)⟩

end

end Fl4Proofs.P4
