/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, real `capDelete` and `capRevoke` runs under `capDelete_rr` / `capRevoke_rr`**. The world
is `xwu_S q` (`ConfWitUtX`): the subject thread holds an untyped cap in its CNode slot 0, and the pair `q = 0 / 1` differs only in the
hidden thread's priority. `capDelete` of that slot runs in both worlds (the slot is emptied), the post-states differ and are related,
with `RdCtxX` instantiated by `xwdel_ctx`. `capRevoke` of the same slot, which has no children, runs and changes nothing.
Not covered: Zombie reductions, object finalisation (see `ConfWitDeleteCtxX`) and `capRevoke` of a slot with children.
Premise **[P]** `X86HwP` (of `finaliseCap_rr`). No [J]/[W].
-/
import Fl4Proofs.P4.ConfWitDeleteCtxX
import Fl4Proofs.P4.ConfWitUtArchX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

theorem xwdel_K_world (q : Priority) : xwdel_K (xwu_S q) := by
  refine ⟨fun sl c h => ?_, rfl⟩
  unfold capsOfState at h
  split at h
  · rename_i ko hk
    rcases (xwu_objsOk q _ (xww_mem hk)).2 with hc | hc
    · exact Or.inl (xww_cleanCap hc h)
    · obtain ⟨-, h2⟩ := Prod.mk.inj hc
      subst h2
      simp only [capOf, tcbCnodeMap, Function.update_apply] at h
      unfold XwdelQuiet
      split_ifs at h <;> simp_all [xwu_tcb, xww_tcb, defaultTcb]
  · cases h

theorem xwdel_ne : Cap.nullCap ≠ xwu_cap ∧ xwu_cap ≠ Cap.nullCap := ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- `emptySlot` of the slot runs; the thread's `tcbCtable` becomes null. -/
theorem xwdel_empty (q : Priority) : ∃ s' : State DetExt, ((), s') ∈ ((emptySlot xwu_slot .nullCap : SMonad DetExt Unit) (xwu_S q)).1 ∧
    s'.kheap = Function.update (xwu_S q).kheap xwp_t1 (some (.tcb { xwu_tcb with tcbCtable := .nullCap })) := by
  let σ := xwu_S q
  let t : Cdt := Function.update (fun p => if σ.cdt p = some xwu_slot then σ.cdt xwu_slot else σ.cdt p) xwu_slot none
  let s3 : State DetExt := { σ with cdt := t }
  obtain ⟨⟨u, e⟩, he⟩ : ∃ y, y ∈ ((emptySlotExt xwu_slot (σ.cdt xwu_slot) : NonDet DetState Unit) s3).1 := by
    unfold emptySlotExt
    exact ⟨_, udl s3 _⟩
  let s4 : State DetExt := { s3 with exst := e.exst }
  let s5 : State DetExt := { s4 with isOriginalCap := Function.update s4.isOriginalCap xwu_slot false }
  have hk5 : s5.kheap xwp_t1 = some (.tcb xwu_tcb) := xwu_hk q
  refine ⟨updHeap s5 xwp_t1 (.tcb { xwu_tcb with tcbCtable := .nullCap }), ?_, rfl⟩
  unfold emptySlot
  refine bi (xwu_cap, σ) (xwu_hg q) ?_
  dsimp only
  rw [if_neg (xwdel_ne.2)]
  refine bi (σ.cdt xwu_slot, σ) (Set.mem_singleton _) (bi (σ.cdt, σ) (Set.mem_singleton _) (bi (_, σ) (pi _) ?_))
  refine bi ((), s3) (bi (σ, σ) (Set.mem_singleton _) (Set.mem_singleton _)) (bi ((), s4) (deo (σ'' := e) he) ?_)
  refine bi ((), s5) (bi (s4.isOriginalCap, s4) (Set.mem_singleton _) (Set.mem_singleton _)) ?_
  exact bi ((), _) (sc0 hk5 .nullCap) (pi _)

theorem xwdel_le {α : Type} {σ s' : State DetExt} {m : SMonad DetExt α} {a : α} (h : (a, s') ∈ (m σ).1) :
    (Except.ok a, s') ∈ ((NonDetE.liftE m : NonDetE (State DetExt) Unit α) σ).1 := ⟨(a, s'), h, rfl⟩

theorem xwdel_be {α β : Type} {σ s1 : State DetExt} {m : NonDetE (State DetExt) Unit α} {f : α → NonDetE (State DetExt) Unit β}
    {a : α} {y : Except Unit β × State DetExt} (h1 : (Except.ok a, s1) ∈ (m σ).1) (h2 : y ∈ ((f a) s1).1) :
    y ∈ ((m >>= f : NonDetE (State DetExt) Unit β) σ).1 := ⟨(.ok a, s1), h1, h2⟩

/-- **`capDelete` of the slot runs.** -/
theorem xwdel_run (q : Priority) : ∃ s' : State DetExt, (Except.ok (), s') ∈ ((capDelete xwu_slot).run (xwu_S q)).1 ∧
    s'.kheap xwp_t2 = (xwu_S q).kheap xwp_t2 := by
  have fs : (Except.ok (true, Cap.nullCap), xwu_S q) ∈ ((recDel (.finaliseSlotCall xwu_slot true)).run (xwu_S q)).1 := by
    refine (lfp_prefixedX (fun r c => recDelF r c) (fun f g h i s => recDelF_mono h i s) (.finaliseSlotCall xwu_slot true) _).1 ?_
    show _ ∈ ((recDelF recDel (.finaliseSlotCall xwu_slot true)).run (xwu_S q)).1
    simp only [recDelF, withoutPreemption]
    refine xwdel_be (xwdel_le (xwu_hg q)) ?_
    rw [if_neg (xwdel_ne.2)]
    refine xwdel_be (a := decide (isFinalCap' xwu_cap (xwu_S q))) (s1 := xwu_S q) (xwdel_le (Set.mem_singleton _)) ?_
    refine xwdel_be (a := (Cap.nullCap, Cap.nullCap)) (s1 := xwu_S q) (xwdel_le (pi _)) ?_
    dsimp only
    rw [if_pos (show capRemoveable .nullCap xwu_slot from trivial)]
    exact Set.mem_singleton _
  obtain ⟨s', he, hk⟩ := xwdel_empty q
  have del : (Except.ok (undefined : Bool × Cap), s') ∈ ((recDel (.cTEDeleteCall xwu_slot true)).run (xwu_S q)).1 := by
    refine (lfp_prefixedX (fun r c => recDelF r c) (fun f g h i s => recDelF_mono h i s) (.cTEDeleteCall xwu_slot true) _).1 ?_
    show _ ∈ ((recDelF recDel (.cTEDeleteCall xwu_slot true)).run (xwu_S q)).1
    simp only [recDelF, withoutPreemption]
    refine xwdel_be fs ?_
    dsimp only
    refine xwdel_be (a := ()) (s1 := s') (xwdel_le ?_) (Set.mem_singleton _)
    unfold NonDet.when
    rw [if_pos (Or.inl rfl)]
    exact he
  refine ⟨s', ?_, ?_⟩
  · show _ ∈ ((capDelete xwu_slot : PMonad DetExt Unit) (xwu_S q)).1
    unfold capDelete
    exact xwdel_be del (Set.mem_singleton _)
  · rw [hk, Function.update_of_ne (show xwp_t2 ≠ xwp_t1 by decide)]

/-- **`capRevoke` of the childless slot runs** and changes nothing. -/
theorem xwdel_revoke (q : Priority) : (Except.ok (), xwu_S q) ∈ ((capRevoke xwu_slot).run (xwu_S q)).1 := by
  refine (lfp_prefixedX (fun r c => capRevokeF r c) (fun f g h i s => capRevokeF_mono h i s) xwu_slot _).1 ?_
  show _ ∈ ((capRevokeF capRevoke xwu_slot).run (xwu_S q)).1
  unfold capRevokeF withoutPreemption
  refine xwdel_be (xwdel_le (xwu_hg q)) ?_
  refine xwdel_be (a := (xwu_S q).cdt) (s1 := xwu_S q) (xwdel_le (Set.mem_singleton _)) ?_
  refine xwdel_be (a := descendantsOf xwu_slot (xwu_S q).cdt) (s1 := xwu_S q) (Set.mem_singleton _) ?_
  have none : descendantsOf xwu_slot (xwu_S q).cdt = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun c hc => ?_
    have h : Relation.TransGen (fun a b => (xwu_S q).cdt b = some a) xwu_slot c := hc
    cases h with
    | single h => cases h
    | tail _ h => cases h
  unfold NonDetE.whenE
  rw [if_neg (fun h => h.2 none)]
  exact Set.mem_singleton _

/-- **Real `capDelete` and `capRevoke` runs**: two related start states; the deletion empties the slot in both and the post-states differ
and are related; the revocation of the childless slot returns the same result in both. -/
theorem xwdel_witness [X86HwP] : PolicyWfNI wAagSX ∧ ∃ s t : State DetExt, xwe_Joint s t ∧
    (∃ x y : Except Unit Unit × State DetExt, x ∈ ((capDelete xwu_slot).run s).1 ∧ y ∈ ((capDelete xwu_slot).run t).1 ∧
      x.2 ≠ y.2 ∧ x.1 = y.1 ∧ ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2) ∧
    (Except.ok (), s) ∈ ((capRevoke xwu_slot).run s).1 ∧ (Except.ok (), t) ∈ ((capRevoke xwu_slot).run t).1 ∧
    ReadsEquivX wAagSX s t := by
  obtain ⟨x, hx, kx⟩ := xwdel_run 0
  obtain ⟨y, hy, ky⟩ := xwdel_run 1
  obtain ⟨hs, ht, hI, hA, -, -, -⟩ := xwu_joint
  have own : wAagSX.objAbs xwu_slot.1 = wAagSX.subject := xwp_lo (by decide)
  have R : RdRX wAagSX ExL.lo xwdel_K (.cTEDeleteCall xwu_slot true) (xwu_S 0) (xwu_S 1) :=
    { rd := hI, af := hA, ps := hs, pt := ht, ks := xwdel_K_world 0, kt := xwdel_K_world 1, pre := own }
  have V : RvRX wAagSX ExL.lo xwdel_K xwu_slot (xwu_S 0) (xwu_S 1) :=
    { rd := hI, af := hA, ps := hs, pt := ht, ks := xwdel_K_world 0, kt := xwdel_K_world 1, pre := own }
  refine ⟨xwp_wfNI, xwu_S 0, xwu_S 1, xwu_joint, ⟨_, _, hx, hy, fun e => ?_, capDelete_rr xwdel_ctx R hx hy⟩,
    xwdel_revoke 0, xwdel_revoke 1, (capRevoke_rr xwdel_ctx V (xwdel_revoke 0) (xwdel_revoke 1)).2.1⟩
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  have h := congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e
  simp only [kx, ky] at h
  exact absurd h (by decide)

end

end Fl4Proofs.P4
