/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C0b, lookup / Signal / Poll witnesses** on the two-domain policy `wAagSX`.
`xws_S q` is `σX q` with a one-bit CNode as the subject thread's CSpace root, holding a cap to the subject's notification. On
`xws_S 0` / `xws_S 1`: `lookupCap` returns that cap on both sides, and the pending Signal and the Poll run on both sides, keep
`ReadsEquivX` / `AffectsEquivX` / `PasRefined`, and end in different states. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWaitX
import Fl4Proofs.P4.ConfWitEquivX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

def xws_cn : ObjRef := 0xA04000#64
def xws_cap : Cap := .notificationCap xwp_n1 0 ∅
def xws_cs : CnodeContents := fun ix => if ix.length = 1 then some (if ix = [false] then xws_cap else .nullCap) else none
def xws_tcb : Tcb := { xww_tcb xwp_loD xwp_n1 xwp_s1 0 with tcbCtable := .cnodeCap xws_cn 1 [] }
def xws_objs (q : Priority) : List (ObjRef × KernelObject) := (xwp_t1, .tcb xws_tcb) :: (xws_cn, .cnode 1 xws_cs) :: xww_objs q
def xws_S (q : Priority) : State DetExt := xww_state (xws_objs q)

/-- Every object is same-label, and so is every cap it holds. -/
def xws_Ok (p : ObjRef) (ko : KernelObject) : Prop :=
  xww_ObjL wAagSX p ko ∧ ∀ i c, capOf ko i = some c → xww_CapL wAagSX p c

theorem xws_refined {σ : State DetExt} (k : ∀ p ko, σ.kheap p = some ko → xws_Ok p ko)
    (h1 : σ.interruptIrqNode = fun _ => xww_irqN) (h2 : σ.cdt = fun _ => none) (h3 : σ.archState = initArchState) :
    PasRefined wAagSX σ := by
  have vr : ∀ q, ¬ VsReach σ q := fun q r => by
    induction r with
    | pool _ _ _ h _ => rw [h3] at h; cases h
    | root _ _ _ _ _ _ ih => exact ih
    | child _ _ _ _ _ _ ih => exact ih
  refine xww_pasRefined
    { wf := xwp_wf, refl := fun _ _ => rfl, irqN := fun i => ?_, obj := fun p ko h => (k p ko h).1, cap := fun sl c h => ?_,
      cdt := fun _ _ h => ?_, pool := fun _ _ h => ?_, vs := fun p x h => ?_ }
  · rw [h1]; exact show wAagSX.objAbs xww_irqN = ExL.lo from xwp_lo (by decide)
  · unfold capsOfState at h
    split at h
    · rename_i ko hk
      exact (k _ _ hk).2 _ _ h
    · cases h
  · rw [h2] at h; cases h
  · rw [h3] at h; cases h
  · obtain ⟨_, r, -, -⟩ := h
    exact absurd r (vr p)

theorem xws_null (p : ObjRef) : xww_CapL wAagSX p .nullCap := by
  constructor <;> simp [objRefsAc, objRefs, untypedRange, capIrqsControlled]

theorem xws_cleanOk {p : ObjRef} {ko : KernelObject} (h : xww_ObjL wAagSX p ko ∧ xww_Clean ko) : xws_Ok p ko :=
  ⟨h.1, fun i c e => by rw [xww_cleanCap h.2 e]; exact xws_null p⟩

theorem xws_t1Ok : xws_Ok xwp_t1 (.tcb xws_tcb) := by
  have a1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwp_lo (by decide)
  have a2 : wAagSX.objAbs xwp_s1 = ExL.lo := xwp_lo (by decide)
  have a3 : wAagSX.objAbs xwp_n1 = ExL.lo := xwp_lo (by decide)
  have a4 : wAagSX.objAbs xws_cn = ExL.lo := xwp_lo (by decide)
  refine ⟨by simp [xww_ObjL, xws_tcb, xww_tcb, defaultTcb, tcbStToAuth, xwp_domLo, a1, a2, a3], fun i c e => ?_⟩
  have : c = .cnodeCap xws_cn 1 [] ∨ c = .nullCap := by
    simp only [capOf, tcbCnodeMap, Function.update_apply, xws_tcb, xww_tcb, defaultTcb] at e
    split_ifs at e <;> simp_all
  rcases this with rfl | rfl
  · constructor <;> simp [objRefsAc, objRefs, untypedRange, capIrqsControlled, a1, a4]
  · exact xws_null _

theorem xws_cnOk : xws_Ok xws_cn (.cnode 1 xws_cs) := by
  have a3 : wAagSX.objAbs xwp_n1 = ExL.lo := xwp_lo (by decide)
  have a4 : wAagSX.objAbs xws_cn = ExL.lo := xwp_lo (by decide)
  refine ⟨trivial, fun i c e => ?_⟩
  have : c = xws_cap ∨ c = .nullCap := by
    simp only [capOf, xws_cs] at e
    split_ifs at e <;> simp_all
  rcases this with rfl | rfl
  · constructor <;> simp [xws_cap, objRefsAc, objRefs, untypedRange, capIrqsControlled, a3, a4]
  · exact xws_null _

theorem xws_ok (q : Priority) {p : ObjRef} {ko : KernelObject} (h : (xws_S q).kheap p = some ko) : xws_Ok p ko := by
  have m := xww_mem (show (xws_objs q).lookup p = some ko from h)
  rcases List.mem_cons.mp m with e | m
  · cases e; exact xws_t1Ok
  rcases List.mem_cons.mp m with e | m
  · cases e; exact xws_cnOk
  exact xws_cleanOk (xww_objsOk q _ m)

/-- The entry pair: refined, related, different. -/
theorem xws_joint : xwe_Joint (xws_S 0) (xws_S 1) := by
  have r : ∀ q, PasRefined wAagSX (xws_S q) := fun q => xws_refined (fun _ _ h => xws_ok q h) rfl rfl rfl
  refine xwe_joint (fun p h => ?_) (r 0) (r 1) (fun e => ?_)
  · have e := xwe_lookup 0 1 [] p h
    rw [List.append_nil, List.append_nil] at e
    simp only [xws_objs, List.lookup_cons, e]
  · have q : (0 : Priority) ≠ 1 := by decide
    let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
    exact q (congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e)

/-- The lookup of address `0` in the subject thread's CSpace succeeds. -/
theorem xws_lookup (q : Priority) :
    (Except.ok xws_cap, xws_S q) ∈ ((lookupCap xwp_t1 [false] : LFMonad DetExt Cap) (xws_S q)).1 := by
  have ht : getTcb xwp_t1 (xws_S q) = some xws_tcb := rfl
  have wf : wellFormedCnodeN 1 xws_cs := by
    ext x
    simp only [dom, xws_cs, Set.mem_setOf_eq]
    split_ifs <;> simp_all
  have slot : (Except.ok ((xws_cn, [false]), []), xws_S q) ∈
      ((lookupSlotForThread xwp_t1 [false] : LFMonad DetExt (CslotPtr × CapRef)) (xws_S q)).1 := by
    unfold lookupSlotForThread
    refine ⟨(Except.ok xws_tcb, xws_S q), ⟨(xws_tcb, xws_S q), ?_, rfl⟩, ?_⟩
    · show (xws_tcb, xws_S q) ∈ (NonDet.assertOpt (getTcb xwp_t1 (xws_S q)) (xws_S q)).1
      rw [ht]; rfl
    show _ ∈ ((resolveAddressBits (.cnodeCap xws_cn 1 [], [false]) : LFMonad DetExt (CslotPtr × CapRef)) (xws_S q)).1
    unfold resolveAddressBits resolveAddressBits'
    simp [NonDetE.whenE, NonDetE.returnOk]
    rfl
  refine ⟨(Except.ok ((xws_cn, [false]), []), xws_S q), slot, (xws_cap, xws_S q), ?_, rfl⟩
  have hk : (xws_S q).kheap xws_cn = some (.cnode 1 xws_cs) := rfl
  show (xws_cap, xws_S q) ∈ ((getCap (xws_cn, [false]) : SMonad DetExt Cap) (xws_S q)).1
  unfold getCap
  dsimp only
  rw [nd_bind_one (getObject_eq hk)]
  refine ⟨((), xws_S q), ⟨wf, rfl⟩, ?_⟩
  first | rfl | exact ⟨(xws_cs, xws_S q), rfl, rfl⟩

/-- A pair of runs from the entry pair that stays refined and related and ends in different states. -/
def xws_Ran (m : SMonad DetExt Unit) : Prop :=
  ∃ s' t', ((), s') ∈ (m (xws_S 0)).1 ∧ ((), t') ∈ (m (xws_S 1)).1 ∧ PasRefined wAagSX s' ∧ PasRefined wAagSX t' ∧
    ReadsEquivX wAagSX s' t' ∧ AffectsEquivX wAagSX ExL.lo s' t' ∧ s' ≠ t'

theorem xws_ran {m : SMonad DetExt Unit} {P : State DetExt → Prop} (rr : ReadsRespectsX wAagSX ExL.lo P m)
    {p : ObjRef} (hp : p ≠ xwp_t2) {ko : KernelObject} (ok : xws_Ok p ko) (h0 : P (xws_S 0)) (h1 : P (xws_S 1))
    (e0 : m (xws_S 0) = ({((), updK (xws_S 0) p ko)}, False)) (e1 : m (xws_S 1) = ({((), updK (xws_S 1) p ko)}, False)) :
    xws_Ran m := by
  have m0 : ((), updK (xws_S 0) p ko) ∈ (m (xws_S 0)).1 := by rw [e0]; rfl
  have m1 : ((), updK (xws_S 1) p ko) ∈ (m (xws_S 1)).1 := by rw [e1]; rfl
  have r : ∀ q, PasRefined wAagSX (updK (xws_S q) p ko) := fun q => by
    refine xws_refined (fun x o h => ?_) rfl rfl rfl
    by_cases e : x = p
    · subst e
      obtain rfl : ko = o := by simpa [updK] using h
      exact ok
    · exact xws_ok q (by simpa [updK, Function.update_of_ne e] using h)
  have j := xws_joint
  obtain ⟨-, hI, hA⟩ := rr _ _ j.2.2.1 j.2.2.2.1 h0 h1 _ m0 _ m1
  refine ⟨_, _, m0, m1, r 0, r 1, hI, hA, fun e => ?_⟩
  have q : (0 : Priority) ≠ 1 := by decide
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  have k : ∀ r : Priority, f ((updK (xws_S r) p ko).kheap xwp_t2) = r := fun r => by
    simp only [updK, Function.update_of_ne (Ne.symm hp)]; rfl
  exact q ((k 0).symm.trans ((congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e).trans (k 1)))

theorem xws_witness (b : Badge) : PolicyWfNI wAagSX ∧ xwe_Joint (xws_S 0) (xws_S 1) ∧
    ERun wAagSX ExL.lo (lookupCap xwp_t1 [false] : LFMonad DetExt Cap) (xws_S 0) (xws_S 1) ∧
    (∀ q, (Except.ok xws_cap, xws_S q) ∈ ((lookupCap xwp_t1 [false] : LFMonad DetExt Cap) (xws_S q)).1) ∧
    xws_Ran (sendSignal xwp_n1 b) ∧ xws_Ran (receiveSignal xwp_t1 xws_cap false) := by
  have a1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwp_lo (by decide)
  have a3 : wAagSX.objAbs xwp_n1 = ExL.lo := xwp_lo (by decide)
  have j := xws_joint
  have hn : ∀ q, (xws_S q).kheap xwp_n1 = some (.notification (xww_ntfn xwp_t1)) := fun _ => rfl
  have ht : ∀ q, (xws_S q).kheap xwp_t1 = some (.tcb xws_tcb) := fun _ => rfl
  have sp : ∀ q, SigPending xwp_n1 (xws_S q) := fun q =>
    ⟨_, hn q, Or.inr ⟨rfl, Or.inr ⟨xwp_t1, xws_tcb, rfl, ht q, rfl⟩⟩⟩
  have pp : ∀ q, PollPre xwp_t1 xwp_n1 (xws_S q) := fun q =>
    ⟨⟨_, ht q⟩, _, hn q, fun _ h => by cases h⟩
  have se : ∀ q, sendSignal xwp_n1 b (xws_S q) =
      ({((), updK (xws_S q) xwp_n1 (.notification (sigPend b (xww_ntfn xwp_t1))))}, False) := fun q => by
    obtain ⟨x, hx, he⟩ := sendSignal_pending_eq b (sp q)
    rw [hn q] at hx
    cases hx
    exact he
  have pe : ∀ q, receiveSignal xwp_t1 xws_cap false (xws_S q) =
      ({((), updK (xws_S q) xwp_t1 (.tcb (setReg xws_tcb badge_register 0)))}, False) := fun q => by
    obtain ⟨x, hx, he⟩ := receiveSignal_poll_eq 0 ∅ (pp q)
    rw [ht q] at hx
    cases hx
    exact he
  have nok : xws_Ok xwp_n1 (.notification (sigPend b (xww_ntfn xwp_t1))) :=
    ⟨fun s h => (by cases h), fun i c e => (by cases e)⟩
  have tok : xws_Ok xwp_t1 (.tcb (setReg xws_tcb badge_register 0)) := ⟨xws_t1Ok.1, fun i c e => xws_t1Ok.2 i c e⟩
  refine ⟨xwp_wfNI, j, ?_, xws_lookup, ?_, ?_⟩
  · exact lookupCap_rr wAagSX ExL.lo j.1 j.2.2.1 j.2.2.2.1 a1 [false]
  · exact xws_ran (sendSignal_rr wAagSX ExL.lo xwp_n1 b) (by decide) nok (sp 0) (sp 1) (se 0) (se 1)
  · exact xws_ran (receiveSignal_poll_rr wAagSX ExL.lo xwp_t1 xwp_n1 0 ∅) (by decide) tok (pp 0) (pp 1) (pe 0) (pe 1)

end

end Fl4Proofs.P4
