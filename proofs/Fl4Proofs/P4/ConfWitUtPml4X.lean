/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2 Untyped witness, the PML4 case**: case (ii) of `ConfWitUtX`. The world `xwm_objs q` is `xwu_objs q`
plus the global PML4 (`initGlobalPml4`, an all-invalid table, of label `lo`) in the heap. The thread's untyped cap is retyped into a PML4 at
`xwu_base` (4 KiB, exactly the region) with the destination slot `xwa_dst`, so `copyGlobalMappings` really runs: its 256 `getPml4e` / `storePml4e`
steps read the global PML4 and write the new one. The runs from `xwm_S 0 / 1` are `ReadsEquivX` and `AffectsEquivX` by `retypeBody_rr_any`
(premises `GlobalsEquivX`, the aligned global PML4 and the aligned new object), and the exit states are `PasRefined`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitUtArchX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

def xwm_g : ObjRef := initGlobalPml4
def xwm_f : BitVec 9 → PML4E := fun _ => .invalidPML4E
def xwm_objs (q : Priority) : List (ObjRef × KernelObject) := (xwm_g, .archObj (.pageMapL4 xwm_f)) :: xwu_objs q
abbrev xwm_S (q : Priority) : State DetExt := xww_state (xwm_objs q)

theorem xwm_hi : xwm_g ∉ xwp_hiObjs := by decide

theorem xwm_objsOk (q : Priority) : ∀ x ∈ xwm_objs q, xww_ObjL wAagSX x.1 x.2 ∧ (xww_Clean x.2 ∨ x = (xwp_t1, .tcb xwu_tcb)) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨trivial, Or.inl trivial⟩
  · exact xwu_objsOk q x hx

theorem xwm_local (q : Priority) : xww_Local wAagSX (xwm_S q) := by
  have base := xww_local (Z := DetExt) _ (xww_objsOk q)
  refine { wf := base.wf, refl := base.refl, irqN := base.irqN, cdt := base.cdt, pool := fun _ _ h => (by cases h), obj := fun p ko h => (xwm_objsOk q _ (xww_mem h)).1, cap := fun sl c h => ?_, vs := fun p x h => ?_ }
  · unfold capsOfState at h
    split at h
    · rename_i ko hk
      rcases (xwm_objsOk q _ (xww_mem hk)).2 with hc | hc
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
    have none : ∀ v, ¬ VsReach (xwm_S q) v := fun v r => by
      induction r with
      | pool _ _ _ h _ => cases h
      | root _ _ _ _ _ _ ih => exact ih
      | child _ _ _ _ _ _ ih => exact ih
    exact absurd r (none p)

theorem xwm_lookup (p : ObjRef) (h : p ≠ xwp_t2) : (xwm_objs 0).lookup p = (xwm_objs 1).lookup p := by
  simp only [xwm_objs, List.lookup_cons]
  split
  · rfl
  · exact xwu_lookup p h

theorem xwm_joint : xwe_Joint (xwm_S 0) (xwm_S 1) := by
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  have ne : xwm_S 0 ≠ xwm_S 1 := fun e => absurd (congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e) (by decide)
  exact xwe_joint xwm_lookup (xww_pasRefined (xwm_local 0)) (xww_pasRefined (xwm_local 1)) ne

theorem lk_g (q : Priority) (p : ObjRef) (h : p ≠ xwm_g) : (xwm_S q).kheap p = (xwu_S q).kheap p := by
  have e : (p == xwm_g) = false := beq_eq_false_iff_ne.2 h
  simp [xwm_S, xww_state, xwm_objs, xwu_S, List.lookup_cons, e]

theorem xwm_hk (q : Priority) : (xwm_S q).kheap xwp_t1 = some (.tcb xwu_tcb) := by
  rw [lk_g q xwp_t1 (by decide)]; exact xwu_hk q

theorem xwm_kg (q : Priority) : (xwm_S q).kheap xwm_g = some (.archObj (.pageMapL4 xwm_f)) := by
  simp [xwm_S, xww_state, xwm_objs, List.lookup_cons]

theorem gcx {σ : State DetExt} (hk : σ.kheap xwp_t1 = some (.tcb xwu_tcb)) :
    (xwu_cap, σ) ∈ ((getCap xwu_slot : SMonad DetExt Cap) σ).1 := by
  have hc : tcbCnodeMap xwu_tcb (tcbCnodeIndex 0) = some xwu_cap := by
    simp [tcbCnodeMap, xwu_tcb, Function.update_apply, show tcbCnodeIndex 0 ≠ tcbCnodeIndex 1 by decide,
      show tcbCnodeIndex 0 ≠ tcbCnodeIndex 2 by decide, show tcbCnodeIndex 0 ≠ tcbCnodeIndex 3 by decide,
      show tcbCnodeIndex 0 ≠ tcbCnodeIndex 4 by decide, show tcbCnodeIndex 0 ≠ tcbCnodeIndex 5 by decide]
  unfold getCap xwu_slot
  refine bi (.tcb xwu_tcb, σ) (goi hk) (bi (tcbCnodeMap xwu_tcb, σ) (pi _) ?_)
  show (xwu_cap, σ) ∈ (NonDet.assertOpt (tcbCnodeMap xwu_tcb (tcbCnodeIndex 0)) σ).1
  rw [hc]; exact Set.mem_singleton _

/-! ### `copyGlobalMappings` runs -/

theorem getPml4_ex {σ : State DetExt} {p : ObjRef} {f : BitVec 9 → PML4E} (h : σ.kheap p = some (.archObj (.pageMapL4 f))) :
    (f, σ) ∈ ((getPml4 p : SMonad DetExt (BitVec 9 → PML4E)) σ).1 := by
  unfold Fl4Spec.getPml4
  exact bi (.archObj (.pageMapL4 f), σ) (goi h) (pi _)

theorem cgmF_ex {σ : State DetExt} {g pm : ObjRef} {idx : Word} {fg f : BitVec 9 → PML4E} (hal : pm.toNat % 4096 = 0)
    (hgal : g.toNat % 4096 = 0) (hi : idx.toNat < 512) (hg : σ.kheap g = some (.archObj (.pageMapL4 fg)))
    (hp : σ.kheap pm = some (.archObj (.pageMapL4 f))) :
    ((), updHeap σ pm (.archObj (.pageMapL4 (Function.update f (ucast 9 idx) (fg (ucast 9 idx)))))) ∈ ((cgmF g pm idx : SMonad DetExt Unit) σ).1 := by
  have b1 := slot_base (b := pml4Bits) rfl hgal hi
  have o1 := slot_off (b := pml4Bits) rfl hgal hi
  have b2 := slot_base (b := pml4Bits) rfl hal hi
  have o2 := slot_off (b := pml4Bits) rfl hal hi
  unfold cgmF Fl4Spec.getPml4e Fl4Spec.storePml4e
  refine bi (idx <<< wordSizeBits, σ) (pi _) (bi (fg (ucast 9 idx), σ) ?_ ?_)
  · refine bi (_, σ) (pi _) (bi (_, σ) (pi _) (bi (fg, σ) ?_ ?_))
    · rw [b1]; exact getPml4_ex hg
    · rw [o1]; exact pi _
  · refine bi (_, σ) (pi _) (bi (_, σ) (pi _) (bi (f, σ) ?_ (bi (_, σ) (pi _) ?_)))
    · rw [b2]; exact getPml4_ex hp
    · rw [b2, o2]; exact soi hp rfl

theorem upd_self {σ : State DetExt} {p : ObjRef} {ko : KernelObject} (h : σ.kheap p = some ko) : updHeap σ p ko = σ := by
  show ({ σ with kheap := Function.update σ.kheap p (some ko) } : State DetExt) = σ
  rw [Function.update_eq_self_iff.mpr h.symm]

theorem upd_idem (σ : State DetExt) (p : ObjRef) (a b : KernelObject) : updHeap (updHeap σ p a) p b = updHeap σ p b := by
  simp only [updHeap, Function.update_idem]

theorem mapCgm_ex {g pm : ObjRef} (hal : pm.toNat % 4096 = 0) (hgal : g.toNat % 4096 = 0) (hne : g ≠ pm) :
    ∀ (lst : List Word), (∀ a ∈ lst, a.toNat < 512) → ∀ (σ : State DetExt) (fg f : BitVec 9 → PML4E),
      σ.kheap g = some (.archObj (.pageMapL4 fg)) → σ.kheap pm = some (.archObj (.pageMapL4 f)) →
      ∃ f', ((), updHeap σ pm (.archObj (.pageMapL4 f'))) ∈ ((NonDet.mapMx (cgmF g pm) lst : SMonad DetExt Unit) σ).1
  | [], _, σ, _, f, _, hp => ⟨f, by rw [upd_self hp]; exact pi _⟩
  | a :: lst, hl, σ, fg, f, hg, hp => by
    have s1 := cgmF_ex hal hgal (hl a (List.mem_cons_self ..)) hg hp
    obtain ⟨f', h'⟩ := mapCgm_ex hal hgal hne lst (fun b hb => hl b (List.mem_cons_of_mem _ hb))
      (updHeap σ pm (.archObj (.pageMapL4 (Function.update f (ucast 9 a) (fg (ucast 9 a)))))) fg (Function.update f (ucast 9 a) (fg (ucast 9 a)))
      (by simp [updHeap, Function.update_apply, hne, hg]) (by simp [updHeap])
    refine ⟨f', ?_⟩
    unfold NonDet.mapMx
    refine bi ((), _) s1 ?_
    rw [upd_idem] at h'
    exact h'

set_option maxRecDepth 100000 in
theorem cgm_ex {σ : State DetExt} {pm : ObjRef} {fg f : BitVec 9 → PML4E} (hal : pm.toNat % 4096 = 0)
    (hgal : σ.archState.x64GlobalPml4.toNat % 4096 = 0) (hne : σ.archState.x64GlobalPml4 ≠ pm)
    (hg : σ.kheap σ.archState.x64GlobalPml4 = some (.archObj (.pageMapL4 fg))) (hp : σ.kheap pm = some (.archObj (.pageMapL4 f))) :
    ∃ f', ((), updHeap σ pm (.archObj (.pageMapL4 f'))) ∈ ((copyGlobalMappings pm : SMonad DetExt Unit) σ).1 := by
  have hmem : ∀ a ∈ uptoEnum (getPml4Index pptr_base) ((1 : Word) <<< ptTranslationBits - 1), a.toNat < 512 := fun a ha => by
    have := mem_uptoEnum9 (by decide) ha
    have h511 : (((1 : Word) <<< ptTranslationBits - 1) : Word).toNat = 511 := by decide
    omega
  unfold copyGlobalMappings
  obtain ⟨f', h⟩ := mapCgm_ex hal hgal hne (uptoEnum (getPml4Index pptr_base) ((1 : Word) <<< ptTranslationBits - 1)) hmem σ fg f hg hp
  refine ⟨f', ?_⟩
  refine bi (σ.archState.x64GlobalPml4, σ) ?_ ?_
  · exact Set.mem_singleton _
  refine bi (_, σ) (pi _) (bi (_, σ) (pi _) (bi (_, σ) (pi _) ?_))
  dsimp only
  exact h

/-! ### The retype into a PML4 runs -/

def xwm_run : SMonad DetExt Unit := retypeBody xwu_slot xwu_base xwu_base (.archObject .pml4Obj) 12 [xwa_dst] false

theorem xwm_body : (xwm_run : SMonad DetExt Unit) = untypedBody objBitsApi xwu_slot xwu_base xwu_base (.archObject .pml4Obj) 12 [xwa_dst] false := by
  unfold xwm_run retypeBody untypedBody
  rw [retypeRegionWith_objBitsApi]

theorem cc2 {σ : State DetExt} {T : Tcb} (hk : σ.kheap xwp_t1 = some (.tcb T)) :
    ∃ s' : State DetExt, ((), s') ∈ ((createCap (.archObject .pml4Obj) 12 xwu_slot false (xwa_dst, xwu_base) : SMonad DetExt Unit) σ).1 ∧
      s'.kheap = Function.update σ.kheap xwp_t1 (some (.tcb { T with tcbVtable := defaultCap (.archObject .pml4Obj) xwu_base 12 false })) := by
  let s3 : State DetExt := { σ with cdt := Function.update σ.cdt xwa_dst (some xwu_slot) }
  obtain ⟨⟨u, e⟩, he⟩ : ∃ y, y ∈ ((createCapExt xwu_slot xwa_dst (σ.cdt xwa_dst) : NonDet DetState Unit) s3).1 := by
    unfold createCapExt
    exact ⟨_, ⟨((), cdtListUpdate (fun _ => _) s3), udl s3 _, udl _ _⟩⟩
  let s4 : State DetExt := { s3 with exst := e.exst }
  let s5 : State DetExt := { s4 with isOriginalCap := Function.update s4.isOriginalCap xwa_dst true }
  have hk5 : s5.kheap xwp_t1 = some (.tcb T) := hk
  have hc := sc1 hk5 (defaultCap (.archObject .pml4Obj) xwu_base 12 false)
  refine ⟨updHeap s5 xwp_t1 (.tcb { T with tcbVtable := defaultCap (.archObject .pml4Obj) xwu_base 12 false }), ?_, rfl⟩
  unfold createCap
  refine bi (σ.cdt xwa_dst, σ) (Set.mem_singleton _) (bi (σ.cdt, σ) (Set.mem_singleton _) ?_)
  refine bi ((), s3) (bi (σ, σ) (Set.mem_singleton _) (Set.mem_singleton _)) (bi ((), s4) (deo (σ'' := e) he) ?_)
  exact bi ((), s5) (bi (s4.isOriginalCap, s4) (Set.mem_singleton _) (Set.mem_singleton _)) hc

theorem rr2 (σ : State DetExt) : (([xwu_base] : List ObjRef), updHeap σ xwu_base (defaultObject (.archObject .pml4Obj) false 12 σ.curDomain)) ∈
    ((retypeRegion xwu_base 1 12 (.archObject .pml4Obj) false : SMonad DetExt (List ObjRef)) σ).1 := by
  have e : ((List.range 1).map fun p => ptrAdd xwu_base (p * 2 ^ objBitsApi (.archObject .pml4Obj) 12)) = [xwu_base] := by simp [ptrAdd]
  unfold retypeRegion
  refine bi (_, σ) (pi _) (bi (([xwu_base] : List ObjRef), σ) (by rw [e]; exact pi _) (bi ((), _) ?_ (pi _)))
  unfold NonDet.when
  rw [if_pos (by decide)]
  exact bi (σ.kheap, σ) (Set.mem_singleton _) (bi (σ.curDomain, σ) (Set.mem_singleton _) (bi (_, σ) (pi _) (Set.mem_singleton _)))

theorem xwm_runs (q : Priority) : ∃ s' : State DetExt, ((), s') ∈ (xwm_run (xwm_S q)).1 ∧ s'.kheap xwp_t2 = (xwm_S q).kheap xwp_t2 := by
  let C : Cap := .untypedCap false xwu_base (bitsOf xwu_cap) (unat (xwu_base + BitVec.ofNat 64 [xwa_dst].length <<< objBitsApi (.archObject .pml4Obj) 12 - xwu_base))
  let s1 : State DetExt := updHeap (xwm_S q) xwp_t1 (.tcb { xwu_tcb with tcbCtable := C })
  let s2 : State DetExt := updHeap s1 xwu_base (defaultObject (.archObject .pml4Obj) false 12 s1.curDomain)
  have n1 : xwm_g ≠ xwp_t1 := by decide
  have n2 : xwm_g ≠ xwu_base := by decide
  have n3 : xwp_t1 ≠ xwu_base := by decide
  have kg : s2.kheap xwm_g = some (.archObj (.pageMapL4 xwm_f)) := by
    simp [s2, s1, updHeap, Function.update_apply, n1, n2, xwm_kg]
  have kp : s2.kheap xwu_base = some (.archObj (.pageMapL4 xwm_f)) := by
    simp [s2, updHeap, Function.update_apply] <;> rfl
  obtain ⟨f', hc⟩ := cgm_ex (σ := s2) (pm := xwu_base) (by decide) (by show xwm_g.toNat % 4096 = 0; decide) (by show xwm_g ≠ xwu_base; exact n2) kg kp
  let s3 : State DetExt := updHeap s2 xwu_base (.archObj (.pageMapL4 f'))
  have k3 : s3.kheap xwp_t1 = some (.tcb { xwu_tcb with tcbCtable := C }) := by
    simp [s3, s2, s1, updHeap, Function.update_apply, n3]
  obtain ⟨s4, h4, e4⟩ := cc2 k3
  refine ⟨s4, ?_, ?_⟩
  · unfold xwm_run retypeBody
    refine bi (xwu_cap, _) (gcx (xwm_hk q)) (bi (_, _) (pi _) (bi (_, _) (pi _) (bi ((), s1) (sc0 (xwm_hk q) C) (bi ([xwu_base], s2) (rr2 s1) (bi ((), s3) ?_ ?_)))))
    · unfold initArchObjects NonDet.when
      rw [if_pos rfl]
      exact bi ((), s3) hc (pi _)
    · exact bi ((), s4) h4 (pi _)
  · have m1 : xwp_t2 ≠ xwp_t1 := by decide
    have m2 : xwp_t2 ≠ xwu_base := by decide
    rw [e4]
    simp [s3, s2, s1, updHeap, Function.update_apply, m1, m2]

theorem xwm_pas (q : Priority) {x : Unit × State DetExt} (h : x ∈ (xwm_run (xwm_S q)).1) : PasRefined wAagSX x.2 := by
  have hp : PasRefined wAagSX (xwm_S q) := xww_pasRefined (xwm_local q)
  have hb : ∀ p, p ∈ ptrRange xwu_base 12 → wAagSX.objAbs p = ExL.lo := fun p hp => xwp_lo (xwu_range hp)
  have hbase : wAagSX.objAbs xwu_base = wAagSX.subject := hb _ ⟨by decide, by decide⟩
  rw [xwm_body] at h
  refine (untypedBody_step (aag := wAagSX) (σ := xwm_S q) (srcSlot := xwu_slot) (base := xwu_base) (retypeBase := xwu_base) (newType := .archObject .pml4Obj) (objSz := 12) (slots := [xwa_dst]) (isDevice := false) (bits := 12) hp
    (xwp_lo (by decide)) (fun c hc => ?_) (fun p h1 h2 => hb p ⟨h1, h2⟩) ?_ (fun k hk => ?_) (fun d hd => ?_) (fun k hk => ?_)
    (fun _ k hk => ?_) h).2
  · have := (getCap_memC (gcx (xwm_hk q))).1
    rw [this] at hc
    exact ⟨0, (Option.some.inj hc).symm⟩
  · show ExL.lo ∈ wAagSX.domainAbs xwp_loD
    rw [xwp_domLo]; simp
  · have : k = 0 := by simpa using hk
    subst this
    simpa [ptrAdd] using hbase
  · obtain rfl := List.mem_singleton.mp hd
    exact xwp_lo (by decide)
  · have : k = 0 := by simpa using hk
    subst this
    refine ⟨fun o ho => ?_, fun o ho => ?_, ?_, fun a h => ?_, fun r r' h _ => by simp [defaultCap] at h⟩
    · simp [defaultCap, archDefaultCap, objRefsAc, objRefs] at ho
      have h2 : (some (ptrAdd xwu_base 0) : Option ObjRef) = some o := ho
      obtain rfl := Option.some.inj h2
      simpa [ptrAdd] using hbase
    · simp [defaultCap, archDefaultCap, untypedRange] at ho
    · simp [defaultCap, capIrqsControlled]
    · simp [defaultCap, archDefaultCap] at h
      subst h; simp [acapAsid]
  · have : k = 0 := by simpa using hk
    subst this
    simp [ptrAdd]
    decide

/-- **The PML4 retype runs, `copyGlobalMappings` included** (case (ii)). -/
theorem xwm_witness : PolicyWfNI wAagSX ∧ ∃ s t : State DetExt, xwe_Joint s t ∧ CdtLab wAagSX s ∧ CdtLab wAagSX t ∧
    ∃ x ∈ (xwm_run s).1, ∃ y ∈ (xwm_run t).1, PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 ∧ x.2 ≠ y.2 ∧
      ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 := by
  obtain ⟨hs, ht, hI, hA, hG, -, hne⟩ := xwm_joint
  obtain ⟨x, hx, kx⟩ := xwm_runs 0
  obtain ⟨y, hy, ky⟩ := xwm_runs 1
  have ne : x ≠ y := fun e => by
    have := congrArg (fun s : State DetExt => (match s.kheap xwp_t2 with | some (.tcb t) => t.tcbPriority | _ => 0)) e
    simp only [kx, ky] at this
    revert this; decide
  refine ⟨xwp_wfNI, xwm_S 0, xwm_S 1, xwm_joint, xwc_cdtLab rfl, xwc_cdtLab rfl, ((), x), hx, ((), y), hy, xwm_pas 0 hx, xwm_pas 1 hy, ne, ?_⟩
  exact retypeBody_rr_any (srcSlot := xwu_slot) (base := xwu_base) (retypeBase := xwu_base) (newType := .archObject .pml4Obj) (objSz := 12)
    (slots := [xwa_dst]) (isDevice := false) hI hA hG (xwc_read 0)
    (fun d hd => by obtain rfl := List.mem_singleton.mp hd; exact ⟨xwp_read (by decide), rfl⟩) (xwc_cdtLab rfl) (xwc_cdtLab rfl)
    (fun _ => by show xwm_g.toNat % 4096 = 0; decide)
    (fun _ r hr => by simp [ptrsOf, ptrAdd] at hr; subst hr; decide) hx hy

end

end Fl4Proofs.P4
