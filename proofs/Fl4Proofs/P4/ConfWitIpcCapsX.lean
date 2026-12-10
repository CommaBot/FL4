/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, the IPC witness gate 3: one extra cap is really transferred** (non-vacuity of
`xcp_transferCaps_rr` through `capInsert`).

On the world of `ConfWitIpcCapsBaseX`, `transferCaps` with one cap has a run in both states, inserts it into slot `[01]` through
`capInsert`, and: `PolicyWfNI`, entry and exit `PasRefined`, related entries `s ≠ t`, related exits `s' ≠ t'` (`xwk_gate`).
No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitIpcCapsBaseX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

/-! ### The transfer -/

theorem xwk_catch_lift {ε α : Type} (m : NonDet (State DetExt) α) (h : ε → NonDet (State DetExt) α) :
    NonDetE.catch (NonDetE.liftE m : NonDetE (State DetExt) ε α) h = m := by
  have h1 : ExceptT.run (NonDetE.liftE m : NonDetE (State DetExt) ε α) = (m >>= fun x => pure (Except.ok x)) := rfl
  unfold NonDetE.catch
  rw [h1]
  funext s
  show ((m >>= fun x => pure (Except.ok x)) >>= fun r : Except ε α =>
    match r with | .ok a => NonDet.pure a | .error e => h e) s = m s
  rw [← nd_bind_assoc]
  have k : ∀ x : α, ((pure (Except.ok x) : NonDet (State DetExt) (Except ε α)) >>= fun r : Except ε α =>
      match r with | .ok a => NonDet.pure a | .error e => h e) = NonDet.pure x := fun x => funext (nd_pure_bind' _ _)
  simp only [k, nd_bind_apply']
  apply Prod.ext
  · ext ⟨a, s'⟩
    simp [NonDet.pure]
  · simp [NonDet.pure]

def xwk_mi : MessageInfo := ⟨0, 1, 0, 0⟩

theorem xwk_loop : ∃ r : MessageInfo, transferCapsLoop (Z := DetExt) none xwk_rb 0 [(xwk_nc, xwk_src)] [xwk_dst]
    ⟨0, 0, 0, 0⟩ = (capInsert xwk_nc xwk_src xwk_dst >>= fun _ => pure r) := by
  refine ⟨⟨0, BitVec.ofNat 64 1, 0, 0⟩, ?_⟩
  simp only [transferCapsLoop, constOnFailure, NonDetE.returnOk]
  rw [xcp_pure_bind, if_neg (fun c => by cases c.2), if_pos (by simp)]
  simp only [deriveCap, xwk_nc, NonDetE.returnOk]
  rw [xcp_pure_bind]
  simp only [NonDetE.whenE, reduceCtorEq, if_false]
  rw [xcp_pure_bind]
  simp only [List.head?_cons, List.tail_cons]
  rw [xcp_liftE_seq, xwk_catch_lift]
  rfl

theorem xwk_insert_ex (q : Priority) : ∃ x, x ∈ ((capInsert xwk_nc xwk_src xwk_dst : SMonad DetExt Unit) (xwk_S q)).1 := by
  have mem : ∀ {α : Type} {m : NonDet (State DetExt) α} {s : State DetExt} {a : α}, m s = ({(a, s)}, False) → (a, s) ∈ (m s).1 :=
    fun h => by rw [h]; rfl
  unfold capInsert
  refine bind_ex' _ (mem (xwk_getSrc q)) (bind_ex' _ rfl (bind_ex' _ (mem (xwk_getDst q)) ?_))
  refine bind_ex' _ (⟨rfl, rfl⟩ : (((), xwk_S q) : Unit × State DetExt) ∈
    (NonDet.assert ((Cap.nullCap : Cap) = .nullCap) (xwk_S q)).1) ?_
  have hu : ((), xwk_S q) ∈ ((setUntypedCapAsFull xwk_nc xwk_nc xwk_src : SMonad DetExt Unit) (xwk_S q)).1 := by
    unfold setUntypedCapAsFull
    rw [if_neg (fun hh => by cases hh.1)]
    exact rfl
  refine bind_ex' _ hu ?_
  have hs := Fl4Proofs.P3.setCap_cnode (σ := xwk_S q) (p := xwk_cn) (r := 2) (cs := xwk_cs) (idx := [false, true]) xwk_nc
    rfl xwk_wf rfl
  refine bind_ex' _ (show ((), _) ∈ ((setCap xwk_nc xwk_dst : SMonad DetExt Unit) (xwk_S q)).1 by
    rw [show xwk_dst = (xwk_cn, [false, true]) from rfl, hs]; rfl) ?_
  refine bind_ex' _ rfl (bind_ex' _ rfl (bind_ex' _ rfl (bind_ex' _ rfl (bind_ex' _ (updateCdt_mk _) ?_))))
  refine bind_ex' _ (doExtendedOp_mk (capInsertExt_ex _ _ _ _ _ _).choose_spec) ?_
  exact ⟨_, setOriginal_mk _ _⟩

/-- **The extra-cap witness.** -/
theorem xwk_gate : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwk_S 0) ∧ PasRefined wAagSX (xwk_S 1) ∧
    ReadsEquivX wAagSX (xwk_S 0) (xwk_S 1) ∧ AffectsEquivX wAagSX ExL.lo (xwk_S 0) (xwk_S 1) ∧ xwk_S 0 ≠ xwk_S 1 ∧
    ∃ (r : MessageInfo) (s' t' : State DetExt),
      (r, s') ∈ ((transferCaps xwk_mi [(xwk_nc, xwk_src)] none xwp_t1 (some xwk_rb) : SMonad DetExt MessageInfo) (xwk_S 0)).1 ∧
      (r, t') ∈ ((transferCaps xwk_mi [(xwk_nc, xwk_src)] none xwp_t1 (some xwk_rb) : SMonad DetExt MessageInfo) (xwk_S 1)).1 ∧
      ((), s') ∈ ((capInsert xwk_nc xwk_src xwk_dst : SMonad DetExt Unit) (xwk_S 0)).1 ∧
      PasRefined wAagSX s' ∧ PasRefined wAagSX t' ∧ ReadsEquivX wAagSX s' t' ∧ AffectsEquivX wAagSX ExL.lo s' t' ∧ s' ≠ t' := by
  obtain ⟨hI, hA, ne⟩ := xwk_entry
  obtain ⟨r, hl⟩ := xwk_loop
  have run : ∀ q, (transferCaps xwk_mi [(xwk_nc, xwk_src)] none xwp_t1 (some xwk_rb) : SMonad DetExt MessageInfo) (xwk_S q) =
      (capInsert xwk_nc xwk_src xwk_dst >>= fun _ => pure r) (xwk_S q) := by
    intro q
    unfold transferCaps
    rw [Fl4Proofs.P3.nd_bind_single (xwk_slots q)]
    refine (nd_pure_bind' _ _ _).trans ?_
    show transferCapsLoop none xwk_rb 0 [(xwk_nc, xwk_src)] [xwk_dst] ⟨0, 0, 0, 0⟩ (xwk_S q) = _
    rw [hl]
  have one : ∀ q, ∃ s', ((), s') ∈ ((capInsert xwk_nc xwk_src xwk_dst : SMonad DetExt Unit) (xwk_S q)).1 ∧
      (r, s') ∈ ((transferCaps xwk_mi [(xwk_nc, xwk_src)] none xwp_t1 (some xwk_rb) : SMonad DetExt MessageInfo) (xwk_S q)).1 := by
    intro q
    obtain ⟨⟨u, s'⟩, h⟩ := xwk_insert_ex q
    cases u
    refine ⟨s', h, ?_⟩
    rw [run q]
    exact ⟨((), s'), h, rfl⟩
  have keep : ∀ q s', ((), s') ∈ ((capInsert xwk_nc xwk_src xwk_dst : SMonad DetExt Unit) (xwk_S q)).1 →
      PasRefined wAagSX s' ∧ s'.kheap xwp_t2 = (xwk_S q).kheap xwp_t2 := by
    intro q s' h
    have src : capsOfState (xwk_S q) xwk_src = some xwk_nc := rfl
    refine ⟨(capInsert_step (xwk_pas q) xwk_loCn xwk_loCn (fun c hc => by rw [src] at hc; cases hc; exact .refl _) h).2, ?_⟩
    obtain ⟨c, s5, s6, -, hu, hs, ex⟩ := capInsert_run h
    have t2 : xwp_t2 ≠ xwk_cn := by decide
    have e := (Prod.mk.inj ex).2
    rw [e]
    show s6.kheap xwp_t2 = _
    rw [setCap_ne hs t2, setUC_ne hu t2]
  obtain ⟨s', a1, a2⟩ := one 0
  obtain ⟨t', b1, b2⟩ := one 1
  have hrd : ∀ a ∈ ptrRange xwk_rb msgAlignBits, wAagSX.canRead a := by
    intro a ha
    refine xwp_read (fun h => ?_)
    rw [msgAlignBits_eq] at ha
    simp only [xwp_hiObjs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> revert ha <;> simp [ptrRange, xwk_rb] <;> decide
  have fr : ∀ q i, i < [(xwk_nc, xwk_src)].length → inUserFrame (bufAddr xwk_rb (bufferCptrIndex + 0 + i)) (xwk_S q) := by
    intro q i hi
    obtain rfl : i = 0 := by simpa using hi
    refine ⟨.x64SmallPage, ?_⟩
    rw [show bufAddr xwk_rb (bufferCptrIndex + 0 + 0) &&& ~~~(mask (pageBitsForSize .x64SmallPage)) = xwk_rb by decide]
    rfl
  have rr := xcp_transferCaps_rr wAagSX ExL.lo xwp_wfNI none xwk_rb xwp_t1 xwk_lo1 (by rw [msgAlignBits_eq]; decide) (by rw [msgAlignBits_eq]; decide) hrd xwk_mi
    [(xwk_nc, xwk_src)] (by simp) (fun e he => by
      obtain rfl : e = (xwk_nc, xwk_src) := by simpa using he
      exact xwk_loCn)
  have res := rr (xwk_S 0) (xwk_S 1) hI hA ⟨xwk_pas 0, fr 0⟩ ⟨xwk_pas 1, fr 1⟩ _ a2 _ b2
  refine ⟨xwp_wfNI, xwk_pas 0, xwk_pas 1, hI, hA, ne, r, s', t', a2, b2, a1, (keep 0 s' a1).1, (keep 1 t' b1).1,
    res.2.1, res.2.2, fun e => ?_⟩
  have h := (keep 0 s' a1).2.symm.trans ((congrArg (fun s : State DetExt => s.kheap xwp_t2) e).trans (keep 1 t' b1).2)
  rw [xwk_t2k, xwk_t2k] at h
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
  exact absurd (congrArg Tcb.tcbPriority h) (show (0 : Priority) ≠ 1 by decide)

end

end Fl4Proofs.P4
