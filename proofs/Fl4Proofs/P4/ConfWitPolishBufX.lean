/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2 polish, the witness, part 2: `xbs_rr_buf`** (split from `ConfWitPolishX`
for size). The premises hold on a pair of states that differ in the hidden thread's priority (`xwe_Joint`): a sender without
an IPC buffer and a receiver with one but no CSpace root, so no receive slot. Premises only, no run. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcBufSlotX
import Fl4Proofs.P4.ConfWitUtX
import Fl4Proofs.P3.Lookup

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

/-! ### `xbs_rr_buf` -/

def xwpl_r : ObjRef := 0xA70000#64
def xwpl_s : ObjRef := 0xA71000#64
def xwpl_frame : Cap := .archObjectCap (.pageCap false xwu_base vmReadWrite .vmNoMap .x64SmallPage none)
def xwpl_rt : Tcb := { defaultTcb xwp_loD with tcbState := .running, tcbIpcframe := xwpl_frame }
def xwpl_st : Tcb := { defaultTcb xwp_loD with tcbState := .running }
def xwpl_extra : List (ObjRef × KernelObject) := [(xwpl_r, .tcb xwpl_rt), (xwpl_s, .tcb xwpl_st)]
def xwpl_S (q : Priority) : State DetExt := xww_state (xww_objs q ++ xwpl_extra)
def xwpl_rb : ObjRef := xwu_base + (xwpl_rt.tcbIpcBuffer &&& mask (pageBitsForSize .x64SmallPage))

theorem xwpl_loR : wAagSX.objAbs xwpl_r = ExL.lo := xwp_lo (by decide)
theorem xwpl_loS : wAagSX.objAbs xwpl_s = ExL.lo := xwp_lo (by decide)

theorem xwpl_capF : xww_CapL wAagSX xwpl_r xwpl_frame := by
  refine ⟨fun q hq => ?_, fun q hq => (by simp [xwpl_frame, untypedRange] at hq), fun r rr h => (by cases h),
    fun i hi => (by simp [xwpl_frame, capIrqsControlled] at hi), fun a h => ?_, fun f l o h => (by cases h),
    fun h => (by cases h)⟩
  · have m : q ∈ ptrRange xwu_base 12 := hq
    rw [xwpl_loR]
    exact xwp_lo (xwu_range m)
  · cases h
    intro x hx
    simp [acapAsid] at hx

theorem xwpl_ok (q : Priority) {p : ObjRef} {ko : KernelObject} (h : (xwpl_S q).kheap p = some ko) : xws_Ok p ko := by
  have m := xww_mem (show (xww_objs q ++ xwpl_extra).lookup p = some ko from h)
  rcases List.mem_append.mp m with m | m
  · exact xws_cleanOk (xww_objsOk q _ m)
  rcases List.mem_cons.mp m with e | m
  · cases e
    refine ⟨by simp [xww_ObjL, xwpl_rt, defaultTcb, tcbStToAuth, xwp_domLo, xwpl_loR], fun i c e => ?_⟩
    have : c = xwpl_frame ∨ c = .nullCap := by
      simp only [capOf, tcbCnodeMap, Function.update_apply, xwpl_rt, defaultTcb] at e
      split_ifs at e <;> simp_all
    rcases this with rfl | rfl
    · exact xwpl_capF
    · exact xws_null _
  rcases List.mem_cons.mp m with e | m
  · cases e
    refine xws_cleanOk ⟨by simp [xww_ObjL, xwpl_st, defaultTcb, tcbStToAuth, xwp_domLo, xwpl_loS], ?_⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact nomatch m

theorem xwpl_pas (q : Priority) : PasRefined wAagSX (xwpl_S q) := xws_refined (fun _ _ h => xwpl_ok q h) rfl rfl rfl

theorem xwpl_joint : xwe_Joint (xwpl_S 0) (xwpl_S 1) :=
  xwe_joint (fun p hp => xwe_lookup 0 1 xwpl_extra p hp) (xwpl_pas 0) (xwpl_pas 1) (fun e => by
    let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
    have ne : (0 : Priority) ≠ 1 := by decide
    exact ne (congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e))

theorem xwpl_catch_err {α : Type} {m : NonDetE (State DetExt) Unit α} {h : Unit → NonDet (State DetExt) α} {s : State DetExt}
    (hm : m.run s = ({(.error (), s)}, False)) : NonDetE.catch m h s = h () s := by
  unfold NonDetE.catch
  show (ExceptT.run m >>= _) s = _
  rw [Fl4Proofs.P3.nd_bind_single hm]

/-- With no CSpace root there is no receive slot, and the lookup does not fail. -/
theorem xwpl_noSlots {σ : State DetExt} {t rb : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hc : isCnodeCap x.tcbCtable = false) (hal : ∀ k, k < 128 → (bufAddr rb k).toNat % 8 = 0) :
    getReceiveSlots (Z := DetExt) t (some rb) σ = ({([], σ)}, False) := by
  unfold getReceiveSlots
  dsimp only
  rw [Fl4Proofs.P3.nd_bind_single (xcp_loadCapTransfer_eq (σ := σ) hal)]
  unfold emptyOnFailure
  have look : ∀ r, (lookupCap (Z := DetExt) t r).run σ = ({(.error .invalidRoot, σ)}, False) := fun r => by
    have th : (lookupSlotForThread (Z := DetExt) t r).run σ = ({(.error .invalidRoot, σ)}, False) := by
      rw [Fl4Proofs.P3.lookupSlotForThread_eq hk]
      exact Fl4Proofs.P3.rab_noncnode _ _ _ hc
    unfold lookupCap
    exact Fl4Proofs.P3.run_bind_error th _
  have uni : ∀ r, (unifyFailure (lookupCap (Z := DetExt) t r)).run σ = ({(.error (), σ)}, False) := fun r => by
    unfold unifyFailure NonDetE.handleE
    rw [ExceptT.run_mk]
    show (ExceptT.run (lookupCap (Z := DetExt) t r) >>= _) σ = _
    rw [Fl4Proofs.P3.nd_bind_single (look r)]
    rfl
  refine (xwpl_catch_err (Fl4Proofs.P3.run_bind_error (uni _) _)).trans ?_
  rfl

theorem xwpl_bufPre (q : Priority) : xbs_BufPre wAagSX xwpl_s xwpl_r false (xwpl_S q) ∧
    xix_BufRead wAagSX xwpl_s xwpl_r (xwpl_S q) := by
  have ks : (xwpl_S q).kheap xwpl_s = some (.tcb xwpl_st) := rfl
  have kr : (xwpl_S q).kheap xwpl_r = some (.tcb xwpl_rt) := rfl
  have ns : ipcBufOf false xwpl_st = none := rfl
  have rbv : ipcBufOf true xwpl_rt = some xwpl_rb := by
    unfold ipcBufOf xwpl_rt xwpl_frame
    dsimp only
    rw [ite_eq_left (Or.inl (Set.Subset.refl _))]
    rfl
  have rbe : xwpl_rb = xwu_base := by decide
  have al : ∀ k, k < 128 → (bufAddr xwu_base k).toNat % 8 = 0 := by decide
  have al2 : xwu_base.toNat % 2 ^ msgAlignBits = 0 ∧ xwu_base.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 := by
    rw [msgAlignBits_eq]
    decide
  have sub : ∀ a ∈ ptrRange xwu_base msgAlignBits, wAagSX.canRead a := fun a ha => by
    refine xwp_read (p := a) (xwu_range ?_)
    rw [msgAlignBits_eq] at ha
    refine ⟨ha.1, lt_of_lt_of_le ha.2 ?_⟩
    decide
  refine ⟨⟨xwpl_pas q, (by decide), xwpl_st, xwpl_rt, xwpl_rb, ks, kr, rfl, rbv, Or.inl rfl,
    fun sb h => (by rw [ns] at h; cases h), by rw [rbe]; exact al2.1, by rw [rbe]; exact al2.2,
    by rw [rbe]; exact sub, ?_⟩, ?_⟩
  · have e : xix_copySt (xwpl_S q) xwpl_r xwpl_st xwpl_rt xwpl_rb =
        updK (xwpl_S q) xwpl_r (.tcb (xix_xcTcb xwpl_st xwpl_rt)) := by
      unfold xix_copySt
      rw [ns]
    have k2 : (updK (xwpl_S q) xwpl_r (.tcb (xix_xcTcb xwpl_st xwpl_rt))).kheap xwpl_r =
        some (.tcb (xix_xcTcb xwpl_st xwpl_rt)) := by simp [updK]
    have nc : isCnodeCap (xix_xcTcb xwpl_st xwpl_rt).tcbCtable = false := by
      have h : xix_xcTcb xwpl_st xwpl_rt = { xwpl_rt with tcbArch := (xix_xcTcb xwpl_st xwpl_rt).tcbArch } :=
        xbs_copyRegs_arch _ _ _
      rw [h]
      rfl
    rw [e, xwpl_noSlots k2 nc (by rw [rbe]; exact al)]
    exact not_false
  · intro xs xr rb h1 _ _ sb h2
    rw [ks] at h1
    obtain rfl : xwpl_st = xs := by simpa using h1
    rw [ns] at h2
    cases h2

/-- **The premises of `xbs_rr_buf`**. -/
theorem xwpl_buf : xwe_Joint (xwpl_S 0) (xwpl_S 1) ∧ wAagSX.canRead xwpl_s ∧ wAagSX.objAbs xwpl_r = wAagSX.subject ∧
    (xbs_BufPre wAagSX xwpl_s xwpl_r false (xwpl_S 0) ∧ xix_BufRead wAagSX xwpl_s xwpl_r (xwpl_S 0)) ∧
    (xbs_BufPre wAagSX xwpl_s xwpl_r false (xwpl_S 1) ∧ xix_BufRead wAagSX xwpl_s xwpl_r (xwpl_S 1)) :=
  ⟨xwpl_joint, xwp_read (p := xwpl_s) (by decide), xwpl_loR, xwpl_bufPre 0, xwpl_bufPre 1⟩

end

end Fl4Proofs.P4
