/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4, real `capRevoke` of a slot with a child, part 1: the world** (the run is in
`ConfWitRevKidRunX`). `xwc4w_S q` is `xwu_S q` with (a) a CDT edge making the slot `xwc4w_kid` (the thread's `tcbVtable`) a child of
`xwu_slot`, which holds a copy of the untyped cap (`xwc4w_tcb`), and (b) the CDT list saying so (`selectExt` of `capRevoke` reads it).
The pair `q = 0 / 1` differs only in the hidden thread's priority. `PasRefined` (`xwc4w_local`: the CDT edge stays inside `xwp_t1`),
`xwdel_K` (`xwc4w_K`), `CdtLab` and the joint `xwc4w_joint` hold. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitDeleteX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

abbrev xwc4w_kid : CslotPtr := xwa_dst
def xwc4w_tcb : Tcb := { xwu_tcb with tcbVtable := xwu_cap }
def xwc4w_objs (q : Priority) : List (ObjRef × KernelObject) := (xwp_t1, .tcb xwc4w_tcb) :: xww_objs q
def xwc4w_cdt : Cdt := fun c => if c = xwc4w_kid then some xwu_slot else none
def xwc4w_W (objs : List (ObjRef × KernelObject)) : State DetExt :=
  { (xww_state (Z := DetExt) objs) with cdt := xwc4w_cdt, exst := (⟨0, Function.update (fun _ => []) xwu_slot [xwc4w_kid]⟩ : DetExt) }
abbrev xwc4w_S (q : Priority) : State DetExt := xwc4w_W (xwc4w_objs q)

theorem xwc4w_hk (q : Priority) : (xwc4w_S q).kheap xwp_t1 = some (.tcb xwc4w_tcb) := by simp [xwc4w_W, xww_state, xwc4w_objs]

theorem xwc4w_gc {σ : State DetExt} {T : Tcb} {n : Nat} {c : Cap} (hk : σ.kheap xwp_t1 = some (.tcb T))
    (hc : tcbCnodeMap T (tcbCnodeIndex n) = some c) : (c, σ) ∈ ((getCap (xwp_t1, tcbCnodeIndex n) : SMonad DetExt Cap) σ).1 := by
  unfold getCap
  refine bi (.tcb T, σ) (goi hk) (bi (tcbCnodeMap T, σ) (pi _) ?_)
  show (c, σ) ∈ (NonDet.assertOpt (tcbCnodeMap T (tcbCnodeIndex n)) σ).1
  rw [hc]; exact Set.mem_singleton _

theorem xwc4w_map (T : Tcb) : tcbCnodeMap T (tcbCnodeIndex 0) = some T.tcbCtable ∧ tcbCnodeMap T (tcbCnodeIndex 1) = some T.tcbVtable := by
  have a1 : tcbCnodeIndex 0 ≠ tcbCnodeIndex 1 := by decide
  have a2 : tcbCnodeIndex 0 ≠ tcbCnodeIndex 2 := by decide
  have a3 : tcbCnodeIndex 0 ≠ tcbCnodeIndex 3 := by decide
  have a4 : tcbCnodeIndex 0 ≠ tcbCnodeIndex 4 := by decide
  have a5 : tcbCnodeIndex 0 ≠ tcbCnodeIndex 5 := by decide
  have b2 : tcbCnodeIndex 1 ≠ tcbCnodeIndex 2 := by decide
  have b3 : tcbCnodeIndex 1 ≠ tcbCnodeIndex 3 := by decide
  have b4 : tcbCnodeIndex 1 ≠ tcbCnodeIndex 4 := by decide
  have b5 : tcbCnodeIndex 1 ≠ tcbCnodeIndex 5 := by decide
  simp [tcbCnodeMap, Function.update_apply, a1, a2, a3, a4, a5, b2, b3, b4, b5]

/-! ### The world is local and quiet -/

theorem xwc4w_objsOk (q : Priority) : ∀ x ∈ xwc4w_objs q, xww_ObjL wAagSX x.1 x.2 ∧ (xww_Clean x.2 ∨ x = (xwp_t1, .tcb xwc4w_tcb)) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨(xww_objsOk q (xwp_t1, .tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) (by simp [xww_objs])).1, Or.inr rfl⟩
  · exact ⟨(xww_objsOk q x hx).1, Or.inl (xww_objsOk q x hx).2⟩

theorem xwc4w_local (q : Priority) : xww_Local wAagSX (xwc4w_S q) := by
  have base := xww_local (Z := DetExt) _ (xww_objsOk q)
  refine { wf := base.wf, refl := base.refl, irqN := base.irqN, cdt := fun s s' h => ?_, pool := fun _ _ h => (by cases h), obj := fun p ko h => (xwc4w_objsOk q _ (xww_mem h)).1, cap := fun sl c h => ?_, vs := fun p x h => ?_ }
  · unfold capsOfState at h
    split at h
    · rename_i ko hk
      rcases (xwc4w_objsOk q _ (xww_mem hk)).2 with hc | hc
      · obtain rfl := xww_cleanCap hc h
        constructor <;> simp [objRefsAc, objRefs, untypedRange, capIrqsControlled]
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hc
        subst h2
        rw [h1]
        have key : c = xwu_cap ∨ c = .nullCap := by
          simp only [capOf, tcbCnodeMap, Function.update_apply] at h
          split_ifs at h <;> simp_all [xwc4w_tcb, xwu_tcb, xww_tcb, defaultTcb]
        rcases key with rfl | rfl
        · exact xwu_capL
        · constructor <;> simp [objRefsAc, objRefs, untypedRange, capIrqsControlled]
    · cases h
  · have h' : xwc4w_cdt s' = some s := h
    unfold xwc4w_cdt at h'
    split_ifs at h' with e
    · obtain rfl := Option.some.inj h'
      subst e; rfl
  · obtain ⟨_, r, -, -⟩ := h
    have none : ∀ v, ¬ VsReach (xwc4w_S q) v := fun v r => by
      induction r with
      | pool _ _ _ h _ => cases h
      | root _ _ _ _ _ _ ih => exact ih
      | child _ _ _ _ _ _ ih => exact ih
    exact absurd r (none p)

theorem xwc4w_K (q : Priority) : xwdel_K (xwc4w_S q) := by
  refine ⟨fun sl c h => ?_, rfl⟩
  unfold capsOfState at h
  split at h
  · rename_i ko hk
    rcases (xwc4w_objsOk q _ (xww_mem hk)).2 with hc | hc
    · exact Or.inl (xww_cleanCap hc h)
    · obtain ⟨-, h2⟩ := Prod.mk.inj hc
      subst h2
      simp only [capOf, tcbCnodeMap, Function.update_apply] at h
      unfold XwdelQuiet
      split_ifs at h <;> simp_all [xwc4w_tcb, xwu_tcb, xww_tcb, defaultTcb]
  · cases h

theorem xwc4w_cdtLab (q : Priority) : CdtLab wAagSX (xwc4w_S q) := fun x p hx => by
  have hx' : xwc4w_cdt x = some p := hx
  unfold xwc4w_cdt at hx'
  split_ifs at hx' with e
  · obtain rfl := Option.some.inj hx'
    subst e; rfl

theorem xwc4w_lookup (p : ObjRef) (h : p ≠ xwp_t2) : (xwc4w_objs 0).lookup p = (xwc4w_objs 1).lookup p := by
  simp only [xwc4w_objs, List.lookup_cons]
  split
  · rfl
  · simpa using xwe_lookup 0 1 [] p h

theorem xwc4w_joint : xwe_Joint (xwc4w_S 0) (xwc4w_S 1) := by
  have h := xwc4w_lookup
  have hs := xww_pasRefined (xwc4w_local 0)
  have ht := xww_pasRefined (xwc4w_local 1)
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  have ne : xwc4w_S 0 ≠ xwc4w_S 1 := fun e => absurd (congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e) (by decide)
  have st : ∀ {P : ExL → Prop}, (∀ l, P l → l = ExL.lo) → StatesEquivForLabelsX wAagSX P (xwc4w_S 0) (xwc4w_S 1) := fun {P} hP =>
    { (xwe_states h hP : StatesEquivForLabelsX wAagSX P (xww_state (Z := DetExt) (xwc4w_objs 0)) (xww_state (xwc4w_objs 1))) with
      cdt := fun _ _ => rfl, cdtList := fun _ _ => rfl }
  have r : ReadsEquivX wAagSX (xwc4w_S 0) (xwc4w_S 1) :=
    { states := fun d hd => st (fun l e => by subst e; exact xwp_reads_lo hd), curThread := rfl, curDomain := rfl,
      schedulerAction := rfl, irqState := rfl, curTime := rfl, consumedTime := rfl, domainTime := rfl, domSched := rfl,
      curSc := fun _ => rfl, workUnits := rfl, timeState := rfl, lastMachineTime := rfl, releaseQueue := rfl,
      idleSc := rfl, x64Plat := rfl, x64NumIoapics := rfl, x64IoapicNirqs := rfl }
  have k : (xwc4w_S 0).kheap idleThreadPtr = (xwc4w_S 1).kheap idleThreadPtr :=
    show (xwc4w_objs 0).lookup idleThreadPtr = (xwc4w_objs 1).lookup idleThreadPtr from h idleThreadPtr (by decide)
  have i : tcbOf (xwc4w_S 0) idleThreadPtr = tcbOf (xwc4w_S 1) idleThreadPtr := by unfold tcbOf; rw [k]
  have g : GlobalsEquivX (xwc4w_S 0) (xwc4w_S 1) := by
    refine ⟨rfl, h initGlobalPml4 (by decide), ⟨rfl, fun t t' ht ht' => ?_, ?_⟩, rfl, fun _ => rfl⟩
    · change tcbOf (xwc4w_S 0) idleThreadPtr = some t at ht
      change tcbOf (xwc4w_S 1) idleThreadPtr = some t' at ht'
      rw [← i, ht] at ht'; cases ht'; rfl
    · change (∃ t, tcbOf (xwc4w_S 0) idleThreadPtr = some t) ↔ ∃ t, tcbOf (xwc4w_S 1) idleThreadPtr = some t
      rw [i]
  exact ⟨hs, ht, r, fun _ => st (fun _ x => xwp_reads_lo x), g, r.sched, ne⟩

end

end Fl4Proofs.P4
