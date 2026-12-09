/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1e Untyped, the witness**: the premises of `retypeBody_rr_any` are satisfiable and the
retype really runs. The world `xwu_objs q` is the witness world with one change: the subject's thread holds, in its CNode slot 0,
an untyped cap over a free region of label `lo`. It is `PasRefined` (`xwu_local`), and the pair `q = 0 / 1` is `xwe_Joint`.
Case (i), a non-architecture retype (an endpoint), runs by a direct `∃ x y` membership proof: it reads the cap, rewrites it and
retypes; with no destination slot it creates no object, so the heap is unchanged and the post-states equal the pre-states.
Not covered here (X-C2 `ConfWitUtArchX.lean`): (ii) the PML4 `copyGlobalMappings` case and (iii) a small `reset + retype`
(the chunked reset's `preemptionPoint` is opaque behind `irqOracle`). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfUtArchX
import Fl4Proofs.P4.ConfWitEquivX
import Fl4Proofs.P4.ConfWitCsX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-- The untyped region: 4 KiB at `xwu_base`, of label `lo`. -/
def xwu_base : ObjRef := 0x100000#64
def xwu_cap : Cap := .untypedCap false xwu_base 12 0
def xwu_tcb : Tcb := { xww_tcb xwp_loD xwp_n1 xwp_s1 0 with tcbCtable := xwu_cap }
def xwu_objs (q : Priority) : List (ObjRef × KernelObject) := (xwp_t1, .tcb xwu_tcb) :: xww_objs q

theorem xwu_range {p : ObjRef} (h : p ∈ ptrRange xwu_base 12) : p ∉ xwp_hiObjs := by
  obtain ⟨h1, h2⟩ := h
  simp only [xwp_hiObjs, List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> revert h1 h2 <;> decide

theorem xwu_capL : xww_CapL wAagSX xwp_t1 xwu_cap := by
  have l1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwp_lo (by decide)
  refine ⟨fun q hq => (by simp [xwu_cap, objRefsAc, objRefs] at hq), fun q hq => ?_, fun r rr h => (by cases h),
    fun i hi => (by simp [xwu_cap, capIrqsControlled] at hi), fun a h => (by cases h), fun f l o h => (by cases h),
    fun h => (by cases h)⟩
  rw [l1]; exact xwp_lo (xwu_range hq)

theorem xwu_objsOk (q : Priority) : ∀ x ∈ xwu_objs q, xww_ObjL wAagSX x.1 x.2 ∧ (xww_Clean x.2 ∨ x = (xwp_t1, .tcb xwu_tcb)) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨(xww_objsOk q (xwp_t1, .tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) (by simp [xww_objs])).1, Or.inr rfl⟩
  · exact ⟨(xww_objsOk q x hx).1, Or.inl (xww_objsOk q x hx).2⟩

theorem xwu_local (q : Priority) : xww_Local wAagSX (xww_state (Z := DetExt) (xwu_objs q)) := by
  have base := xww_local (Z := DetExt) _ (xww_objsOk q)
  refine { wf := base.wf, refl := base.refl, irqN := base.irqN, cdt := base.cdt, pool := fun _ _ h => (by cases h), obj := fun p ko h => (xwu_objsOk q _ (xww_mem h)).1, cap := fun sl c h => ?_, vs := fun p x h => ?_ }
  · unfold capsOfState at h
    split at h
    · rename_i ko hk
      rcases (xwu_objsOk q _ (xww_mem hk)).2 with hc | hc
      · obtain rfl := xww_cleanCap hc h
        constructor <;> simp [objRefsAc, objRefs, untypedRange, capIrqsControlled]
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hc
        subst h2
        rw [h1]
        have key : c = xwu_cap ∨ c = .nullCap := by
          simp only [capOf, tcbCnodeMap, Function.update_apply] at h
          split_ifs at h <;> simp_all [xwu_tcb, xww_tcb, defaultTcb]
        rcases key with rfl | rfl
        · exact xwu_capL
        · constructor <;> simp [objRefsAc, objRefs, untypedRange, capIrqsControlled]
    · cases h
  · obtain ⟨_, r, -, -⟩ := h
    have none : ∀ v, ¬ VsReach (xww_state (Z := DetExt) (xwu_objs q)) v := fun v r => by
      induction r with
      | pool _ _ _ h _ => cases h
      | root _ _ _ _ _ _ ih => exact ih
      | child _ _ _ _ _ _ ih => exact ih
    exact absurd r (none p)

def xwu_slot : CslotPtr := (xwp_t1, tcbCnodeIndex 0)
/-- Case (i): retype an endpoint out of the untyped cap, into no slot. -/
def xwu_run : SMonad DetExt Unit := retypeBody xwu_slot xwu_base xwu_base .endpointObject 4 [] false

theorem bi {α β : Type} {σ : State DetExt} {m : SMonad DetExt α} {f : α → SMonad DetExt β} {x : β × State DetExt} (y : α × State DetExt)
    (hy : y ∈ (m σ).1) (hx : x ∈ (f y.1 y.2).1) : x ∈ ((m >>= f) σ).1 := ⟨y, hy, hx⟩

theorem pi {α : Type} {σ : State DetExt} (a : α) : (a, σ) ∈ ((Pure.pure a : SMonad DetExt α) σ).1 := Set.mem_singleton _

theorem goi {σ : State DetExt} {p : ObjRef} {ko : KernelObject} (h : σ.kheap p = some ko) :
    (ko, σ) ∈ ((getObject p : SMonad DetExt KernelObject) σ).1 := by
  show (ko, σ) ∈ (NonDet.assertOpt (σ.kheap p) σ).1
  rw [h]; exact Set.mem_singleton _

theorem soi {σ : State DetExt} {p : ObjRef} {old ko' : KernelObject} (h : σ.kheap p = some old) (ha : aType old = aType ko') :
    ((), updHeap σ p ko') ∈ ((setObject p ko' : SMonad DetExt Unit) σ).1 :=
  bi (old, σ) (goi h) (bi ((), σ) ⟨ha, rfl⟩ (bi (σ, σ) (Set.mem_singleton _) (Set.mem_singleton _)))

abbrev xwu_S (q : Priority) : State DetExt := xww_state (xwu_objs q)

section
variable (q : Priority)

theorem xwu_hk : (xwu_S q).kheap xwp_t1 = some (.tcb xwu_tcb) := by simp [xwu_S, xww_state, xwu_objs]

theorem xwu_hg : (xwu_cap, (xwu_S q)) ∈ ((getCap xwu_slot : SMonad DetExt Cap) (xwu_S q)).1 := by
  have n1 : tcbCnodeIndex 0 ≠ tcbCnodeIndex 1 := by decide
  have n2 : tcbCnodeIndex 0 ≠ tcbCnodeIndex 2 := by decide
  have n3 : tcbCnodeIndex 0 ≠ tcbCnodeIndex 3 := by decide
  have n4 : tcbCnodeIndex 0 ≠ tcbCnodeIndex 4 := by decide
  have n5 : tcbCnodeIndex 0 ≠ tcbCnodeIndex 5 := by decide
  have hc : tcbCnodeMap xwu_tcb (tcbCnodeIndex 0) = some xwu_cap := by
    simp [tcbCnodeMap, xwu_tcb, Function.update_apply, n1, n2, n3, n4, n5]
  unfold getCap xwu_slot
  refine bi (.tcb xwu_tcb, (xwu_S q)) (goi (xwu_hk q)) (bi (tcbCnodeMap xwu_tcb, (xwu_S q)) (pi _) ?_)
  show (xwu_cap, (xwu_S q)) ∈ (NonDet.assertOpt (tcbCnodeMap xwu_tcb (tcbCnodeIndex 0)) (xwu_S q)).1
  rw [hc]; exact Set.mem_singleton _

theorem xwu_hset : ((), (xwu_S q)) ∈ ((setCap xwu_cap xwu_slot : SMonad DetExt Unit) (xwu_S q)).1 := by
  have hk := xwu_hk q
  have h2 : Function.update (xwu_S q).kheap xwp_t1 (some (KernelObject.tcb { xwu_tcb with tcbCtable := xwu_cap })) = (xwu_S q).kheap :=
    Function.update_eq_self_iff.mpr hk
  have e : updHeap (xwu_S q) xwp_t1 (.tcb { xwu_tcb with tcbCtable := xwu_cap }) = (xwu_S q) := by
    show ({ (xwu_S q) with kheap := Function.update (xwu_S q).kheap xwp_t1 _ } : State DetExt) = (xwu_S q)
    rw [h2]
  unfold setCap xwu_slot
  refine bi (.tcb xwu_tcb, (xwu_S q)) (goi hk) ?_
  dsimp only
  rw [if_pos rfl]
  refine bi (_, (xwu_S q)) (pi _) ?_
  have := soi hk (show aType (KernelObject.tcb xwu_tcb) = aType (KernelObject.tcb { xwu_tcb with tcbCtable := xwu_cap }) from rfl)
  rw [e] at this; exact this

end

theorem xwu_rri (s : State DetExt) : ([], s) ∈ ((retypeRegion xwu_base 0 4 .endpointObject false : SMonad DetExt (List ObjRef)) s).1 := by
  unfold retypeRegion
  refine bi (_, s) (pi _) (bi (_, s) (pi _) (bi ((), s) ?_ (pi _)))
  unfold NonDet.when
  rw [if_pos (by decide)]
  refine bi (s.kheap, s) (Set.mem_singleton _) (bi (s.curDomain, s) (Set.mem_singleton _) (bi (_, s) (pi _) ?_))
  simp [NonDet.modify]

theorem xwu_runs (q : Priority) : ((), xww_state (Z := DetExt) (xwu_objs q)) ∈ (xwu_run (xww_state (xwu_objs q))).1 := by
  have hs : ∀ c, c = xwu_cap → ((), xww_state (Z := DetExt) (xwu_objs q)) ∈ ((setCap c xwu_slot : SMonad DetExt Unit) (xww_state (xwu_objs q))).1 :=
    fun c h => h ▸ xwu_hset q
  unfold xwu_run retypeBody
  refine bi (xwu_cap, _) (xwu_hg q) (bi (_, _) (pi _) (bi (_, _) (pi _) (bi ((), _) (hs _ (by simp [xwu_cap, bitsOf, unat])) (bi ([], _) (xwu_rri _) (bi ((), _) ?_ (pi _))))))
  unfold initArchObjects NonDet.when
  rw [if_neg (by decide)]
  exact pi _

theorem xwu_lookup (p : ObjRef) (h : p ≠ xwp_t2) : (xwu_objs 0).lookup p = (xwu_objs 1).lookup p := by
  simp only [xwu_objs, List.lookup_cons]
  split
  · rfl
  · simpa using xwe_lookup 0 1 [] p h

theorem xwu_joint : xwe_Joint (xwu_S 0) (xwu_S 1) := by
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  have ne : xwu_S 0 ≠ xwu_S 1 := fun e => absurd (congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e) (by decide)
  exact xwe_joint xwu_lookup (xww_pasRefined (xwu_local 0)) (xww_pasRefined (xwu_local 1)) ne

/-- **The premises of `retypeBody_rr_any` hold and the retype runs** (case (i): a non-architecture retype out of a `lo` untyped cap).
On the pair `xwu_S 0` / `xwu_S 1`, which differ only in the hidden thread's priority, `PolicyWfNI wAagSX` holds, both start states are
`PasRefined` and `s ≠ t`; there are runs `x`, `y` of the retype, both exit states are `PasRefined` and differ, and they are `ReadsEquivX`
and `AffectsEquivX`. -/
theorem xwu_witness : PolicyWfNI wAagSX ∧ ∃ s t : State DetExt, xwe_Joint s t ∧ CdtLab wAagSX s ∧ CdtLab wAagSX t ∧
    ∃ x ∈ (xwu_run s).1, ∃ y ∈ (xwu_run t).1, PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 ∧ x.2 ≠ y.2 ∧
      ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 := by
  obtain ⟨hs, ht, hI, hA, hG, -, hne⟩ := xwu_joint
  refine ⟨xwp_wfNI, xwu_S 0, xwu_S 1, xwu_joint, xwc_cdtLab rfl, xwc_cdtLab rfl, ((), xwu_S 0), xwu_runs 0, ((), xwu_S 1), xwu_runs 1,
    hs, ht, hne, ?_⟩
  exact retypeBody_rr_any (srcSlot := xwu_slot) (base := xwu_base) (retypeBase := xwu_base) (newType := .endpointObject) (objSz := 4)
    (slots := []) (isDevice := false) hI hA hG (xwc_read 0) (fun d hd => nomatch hd) (xwc_cdtLab rfl) (xwc_cdtLab rfl)
    (fun h => nomatch h) (fun h => nomatch h) (xwu_runs 0) (xwu_runs 1)

end

end Fl4Proofs.P4
