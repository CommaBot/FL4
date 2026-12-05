/-
P3 (aarch64, A64-P3 Stage 3, Plan B): **CNode Copy / Mint's arm inputs from the run and the record.**

* `decCnodeCopy_invA`: what a successful `decode_invocation` of CNode Copy / Mint ran: the argument words, the two
  slot lookups, the empty destination and the non-null `copied_cap`.
* `cnode.copied_cap.derivA3`: Copy / Mint's new cap is `DerivA` the source.
* `JSyscallA.cnCopy_armA`: `CnCopyArmA` from `JSyscallA`, the site and the successful decode; every derived-cap fact
  comes from `copied_relA` and the record (`SIdleA`, the CDT tree, the untyped revocability).

Named premises: [J] `JSyscallA`. New module.
-/
import Fl4ProofsA64.P3.Stage3ScopeArmsA
import Fl4ProofsA64.P3.CnodeFrontA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-! ## `copied_cap`'s new cap is derived -/

theorem DerivA.trans3 {a b c : capability.Cap} (h1 : DerivA a b) (h2 : DerivA b c) : DerivA a c := by
  cases h1 with
  | refl => exact h2
  | ep => cases h2 <;> exact .ep ..
  | ntfn => cases h2 <;> exact .ntfn ..
  | reply => cases h2 <;> exact .reply ..
  | cnode => cases h2 <;> exact .cnode ..
  | frame =>
    cases h2 with
    | refl => exact .frame ..
    | frame => exact .frame ..
    | sub p0 p1 sz0 r0 r1 m0 e0 a0 v0 m1 e1 a1 v1 k hp hk => exact .sub _ _ _ _ _ _ _ _ _ _ _ _ _ k hp hk
  | sub p p' sz r r' m e a v m' e' a' v' k hp hk =>
    cases h2 with
    | refl => exact .sub p p' sz r r' m e a v m' e' a' v' k hp hk
    | frame => exact .sub p p' sz _ r' _ _ _ _ m' e' a' v' k hp hk
    | sub p0 p1 sz0 r0 r1 m0 e0 a0 v0 m1 e1 a1 v1 k2 hp2 hk2 =>
      have h12 := (hk 12#u64 rfl).1
      have e12 : (2 : Nat) ^ (12#u64 : U64).val = 4096 := by decide
      rw [e12] at h12
      have hk0 : k = 0 := by omega
      subst hk0
      exact .sub _ _ _ _ _ _ _ _ _ _ _ _ _ k2 (by omega) hk2
  | irqH i => cases h2; exact .irqH i
  | ut p b i i' dv h =>
    cases h2 with
    | refl => exact .ut _ _ _ _ _ h
    | ut _ _ i0 _ _ h' => exact .ut _ _ _ _ _ (le_trans h' h)

theorem DerivA.ne_null3 {a b : capability.Cap} (h : DerivA a b) (ha : a ≠ .Null) : b ≠ .Null := by
  cases h <;> first | exact ha | (intro e; cases e)

/-- `d` is `Null` or derived from `c`. -/
def DerNA (d c : capability.Cap) : Prop := d ≠ .Null → DerivA d c

theorem DerNA.trans {a b c : capability.Cap} (h1 : DerNA a b) (h2 : DerNA b c) : DerNA a c := fun ha =>
  (h1 ha).trans3 (h2 ((h1 ha).ne_null3 ha))

set_option hygiene false in
/-- Closes `DerNA` of a concrete result against a concrete argument. -/
local macro "drn" : tactic => `(tactic| (
  first
  | exact fun h => absurd rfl h
  | exact fun _ => .refl _
  | exact fun _ => .ep ..
  | exact fun _ => .ntfn ..
  | exact fun _ => .reply ..
  | exact fun _ => .cnode ..
  | exact fun _ => .frame ..))

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem capability.mask_cap_rights.dr (r : capability.Rights) (c : capability.Cap) :
    capability.mask_cap_rights r c ⦃ m => DerNA m c ⦄ := by
  cases c
  case Endpoint p b sd rc g gr =>
    cases sd <;> cases rc <;> cases g <;> cases gr <;>
      simp only [capability.mask_cap_rights, Bool.false_eq_true, ↓reduceIte, bind_ok] <;>
      exact (WP.spec_ok _).2 (by drn)
  case Notification p b sd rc =>
    cases sd <;> cases rc <;>
      simp only [capability.mask_cap_rights, Bool.false_eq_true, ↓reduceIte, bind_ok] <;>
      exact (WP.spec_ok _).2 (by drn)
  case Reply p g =>
    cases g <;> simp only [capability.mask_cap_rights, Bool.false_eq_true, ↓reduceIte] <;>
      exact (WP.spec_ok _).2 (by drn)
  case Frame p sz rt dv mp ep asd va =>
    simp only [capability.mask_cap_rights]
    exact WP.spec_bind (P0.capability.mask_vm_rights.p0 rt r) fun _ _ => (WP.spec_ok _).2 (by drn)
  all_goals (simp only [capability.mask_cap_rights]; exact (WP.spec_ok _).2 (by drn))

theorem objects.update_cap_data.dr (pr : Bool) (data : U64) (c : capability.Cap) :
    objects.update_cap_data pr data c ⦃ m => DerNA m c ⦄ := by
  cases c
  case Endpoint p b sd rc g gr =>
    simp only [objects.update_cap_data]
    split
    · exact (WP.spec_ok _).2 (by drn)
    · split <;> exact (WP.spec_ok _).2 (by drn)
  case Notification p b sd rc =>
    simp only [objects.update_cap_data]
    split
    · exact (WP.spec_ok _).2 (by drn)
    · split <;> exact (WP.spec_ok _).2 (by drn)
  case CNode p rd gs g =>
    simp only [objects.update_cap_data]
    refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
    refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
    split
    · exact (WP.spec_ok _).2 (by drn)
    · refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      exact (WP.spec_ok _).2 (by drn)
  all_goals (simp only [objects.update_cap_data]; exact (WP.spec_ok _).2 (by drn))

set_option hygiene false in
local macro "dr_ok" : tactic => `(tactic| (
  refine (WP.spec_ok _).2 fun nc h => ?_
  cases h
  drn))

set_option maxHeartbeats 1000000 in
theorem objects.derive_cap.dr (s : S) (slot : U64) (c : capability.Cap) :
    objects.derive_cap st s slot c ⦃ r => ∀ nc, r = .Ok nc → DerNA nc c ⦄ := by
  have hS : P0.StoreTotal st := L.total
  cases c
  case Untyped p b i d =>
    simp only [objects.derive_cap]
    refine WP.spec_bind (P0.cdt.ensure_no_children.p0 st s slot hS) fun r _ => ?_
    rcases r with _ | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      dr_ok
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok]
      first
      | exact (WP.spec_ok _).2 fun nc h => (by cases h)
      | (simp only [WP.spec_ok]; intro nc h; cases h)
  case PageTable p m a v =>
    cases m
    · simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 fun nc h => (by cases h)
    · simp only [objects.derive_cap, ↓reduceIte]
      dr_ok
  case PageDirectory p m a v =>
    cases m
    · simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 fun nc h => (by cases h)
    · simp only [objects.derive_cap, ↓reduceIte]
      dr_ok
  case Pdpt p m a v =>
    cases m
    · simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 fun nc h => (by cases h)
    · simp only [objects.derive_cap, ↓reduceIte]
      dr_ok
  case Pml4 p m a =>
    cases m
    · simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 fun nc h => (by cases h)
    · simp only [objects.derive_cap, ↓reduceIte]
      dr_ok
  case Ept p l m a v =>
    cases m
    · simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 fun nc h => (by cases h)
    · simp only [objects.derive_cap, ↓reduceIte]
      dr_ok
  case HighVSpace p m a =>
    cases m
    · simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 fun nc h => (by cases h)
    · simp only [objects.derive_cap, ↓reduceIte]
      dr_ok
  all_goals (simp only [objects.derive_cap]; dr_ok)

/-- **Copy / Mint's new cap is derived from the source** (module docstring). -/
theorem cnode.copied_cap.derivA3 {s : S} {lbl len buf src : U64} {c nc : capability.Cap}
    (h : cnode.copied_cap st s lbl len buf src c = ok (.Ok (nc, false))) (hn : nc ≠ .Null) : DerivA nc c := by
  have w := cnode.copied_cap.uaG (st := st) (R := DerNA) (fun h1 h2 => DerNA.trans h1 h2)
    (fun r c => capability.mask_cap_rights.dr r c) (fun pr d c => objects.update_cap_data.dr pr d c)
    (fun s sl c => objects.derive_cap.dr s sl c) s lbl len buf src c
  rw [h, WP.spec_ok] at w
  exact w nc rfl hn

/-! ## The decode's successful path -/

variable {A : Type} {ar : machine.Arch A}
variable {Clock : A → Fl4SpecA64.MachineState → Prop}

theorem errPairA {α : Type} {e : error.Exc} {x : α} {y : α}
    (h : (ok (core.result.Result.Err e, x) : Result (core.result.Result Unit error.Exc × α)) =
      ok (core.result.Result.Ok (), y)) : False := by
  have := okinj h
  simp at this

theorem errTripleA {α β : Type} {e : error.Exc} {x x' : α} {y y' : β}
    (h : (ok (core.result.Result.Err e, x, y) : Result (core.result.Result Unit error.Exc × α × β)) =
      ok (core.result.Result.Ok (), x', y')) : False := by
  have := okinj h
  simp at this

set_option maxHeartbeats 4000000 in
/-- **What a successful CNode Copy / Mint decode ran** (module docstring). -/
theorem decCnodeCopy_invA {s s' : S} {a a' : A} {lbl length slot buf p r gs g : U64} {block call donate : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hlb : 24 ≤ lbl.val ∧ lbl.val ≤ 27)
    (h : syscall.decode_invocation st ar s a lbl length slot (.CNode p r gs g) block call donate false buf extra =
      ok (core.result.Result.Ok (), s', a')) :
    ¬ length < 4#u64 ∧ ∃ (index depth dest x0 si sdp src : U64) (root nc : capability.Cap) (mv : Bool),
      msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index ∧
      msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth ∧
      cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok dest) ∧
      Aeneas.Std.Array.index_usize extra 0#usize = ok x0 ∧ x0 ≠ 0#u64 ∧
      msg.syscall_arg st s (L.curW s) buf 2#u64 = ok si ∧
      msg.syscall_arg st s (L.curW s) buf 3#u64 = ok sdp ∧
      obj.Slot.cap st x0 s = ok root ∧
      cdt.ensure_empty_slot st s dest = ok (.Ok ()) ∧
      cspace.lookup_source_slot st s root si sdp = ok (.Ok src) ∧
      capA st s src ≠ .Null ∧
      cnode.copied_cap st s lbl length buf src (capA st s src) = ok (.Ok (nc, mv)) ∧
      nc ≠ .Null := by
  have h21 := lblA_revoke; have h28 := lblA_rotate; have h24 := lblA_copy; have h27 := lblA_mutate
  have hlo : ¬ lbl < fl4_abi.label.CNodeRevoke := by scalar_tac
  have hhi : ¬ lbl > fl4_abi.label.CNodeRotate := by scalar_tac
  have g1 : lbl ≥ fl4_abi.label.CNodeCopy := by scalar_tac
  have g2 : lbl ≤ fl4_abi.label.CNodeMutate := by scalar_tac
  rw [decodeCnode_programA, if_neg Bool.false_ne_true] at h
  unfold cnode.decode at h
  rw [if_neg hlo, if_neg hhi] at h
  by_cases hl2 : length < 2#u64
  · rw [if_pos hl2] at h
    simp only [error.truncated, bind_ok, bind_tc_ok] at h
    exact (errTripleA h).elim
  rw [if_neg hl2, cur_thread_ok, bind_ok] at h
  obtain ⟨index, hi, h⟩ := bind_eq_ok h
  obtain ⟨depth, hd, h⟩ := bind_eq_ok h
  obtain ⟨rr, hres, h⟩ := bind_eq_ok h
  rcases rr with dest | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok] at h
    exact (errTripleA h).elim
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
  rw [if_pos g1, if_pos g2] at h
  obtain ⟨⟨r1, s1⟩, hcp, h⟩ := bind_eq_ok h
  have e1 : r1 = .Ok () := by
    simp only [uncurry_apply_pair] at h
    have := okinj h
    simp only [Prod.mk.injEq] at this
    exact this.1
  subst e1
  clear h
  unfold cnode.decode_copy at hcp
  by_cases hl4 : length < 4#u64
  · rw [if_pos hl4] at hcp
    simp only [error.truncated, bind_ok, bind_tc_ok] at hcp
    exact (errPairA hcp).elim
  rw [if_neg hl4] at hcp
  obtain ⟨x0, hx0, hcp⟩ := bind_eq_ok hcp
  obtain ⟨b, hb, hcp⟩ := bind_eq_ok hcp
  cases b
  swap
  · rw [if_pos rfl] at hcp
    simp only [error.truncated, bind_ok, bind_tc_ok] at hcp
    exact (errPairA hcp).elim
  have h0 : x0 ≠ 0#u64 := by
    intro e
    unfold obj.Slot.is_null at hb
    have := okinj hb
    simp [e] at this
  rw [if_neg Bool.false_ne_true, cur_thread_ok, bind_ok] at hcp
  obtain ⟨si, h2, hcp⟩ := bind_eq_ok hcp
  obtain ⟨sdp, h3, hcp⟩ := bind_eq_ok hcp
  obtain ⟨root, hroot, hcp⟩ := bind_eq_ok hcp
  obtain ⟨re, hemp, hcp⟩ := bind_eq_ok hcp
  rcases re with u | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok] at hcp
    exact (errPairA hcp).elim
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hcp
  obtain ⟨rs, hsrc, hcp⟩ := bind_eq_ok hcp
  rcases rs with src | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok] at hcp
    exact (errPairA hcp).elim
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hcp
  obtain ⟨c, hc, hcp⟩ := bind_eq_ok hcp
  have ec : c = capA st s src := okinj (hc.symm.trans (capA_eq (st := st) s src))
  subst ec
  obtain ⟨b1, hb1, hcp⟩ := bind_eq_ok hcp
  cases b1
  swap
  · rw [if_pos rfl] at hcp
    simp only [cnode.missing_source, bind_ok, bind_tc_ok] at hcp
    exact (errPairA hcp).elim
  have hsn : capA st s src ≠ .Null := by
    intro e
    rw [e] at hb1
    simp only [capability.Cap.is_null] at hb1
    have := okinj hb1
    cases this
  rw [if_neg Bool.false_ne_true] at hcp
  obtain ⟨rc, hcop, hcp⟩ := bind_eq_ok hcp
  rcases rc with ⟨nc, mv⟩ | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok] at hcp
    exact (errPairA hcp).elim
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair] at hcp
  obtain ⟨b2, hb2, hcp⟩ := bind_eq_ok hcp
  cases b2
  swap
  · rw [if_pos rfl] at hcp
    simp only [error.illegal, bind_ok, bind_tc_ok] at hcp
    exact (errPairA hcp).elim
  have hnc : nc ≠ .Null := by
    intro e
    rw [e] at hb2
    simp only [capability.Cap.is_null] at hb2
    have := okinj hb2
    cases this
  exact ⟨hl4, index, depth, dest, x0, si, sdp, src, root, nc, mv, hi, hd, hres, hx0, h0, h2, h3, hroot,
    by cases u; exact hemp, hsrc, hsn, hcop, hnc⟩

end

/-! ## Facts of caps of one shape -/

theorem shape1_of3A (c : capability.Cap) :
    Fl4ProofsA64.P1.W7.R.ST.shapeA (Fl4ProofsA64.P3.shapeA c) = Fl4ProofsA64.P1.W7.R.ST.shapeA c := by
  cases c <;> rfl

theorem capEqA_not_ptA {c : capability.Cap} {a : Fl4SpecA64.Cap} (h : CapEqA c a)
    (hne : ∀ x, a ≠ .archObjectCap x) : absCapA c = a := by
  unfold CapEqA at h
  split at h
  · exact absurd rfl (hne _)
  · exact h

theorem irqH_of_shapeA {d c : capability.Cap} (h : Fl4ProofsA64.P3.shapeA d = Fl4ProofsA64.P3.shapeA c) (i : U64) :
    d = .IrqHandler i ↔ c = .IrqHandler i := by
  constructor
  · rintro rfl
    cases c <;> simp [Fl4ProofsA64.P3.shapeA] at h ⊢
    exact h.symm
  · rintro rfl
    cases d <;> simp [Fl4ProofsA64.P3.shapeA] at h ⊢
    exact h

/-! ## Move / Mutate's new cap, and an empty destination -/

/-- `update_cap_data true`'s non-null result is the cap, or a `CNode` cap with another guard. -/
def GuardEqA (d c : capability.Cap) : Prop :=
  d = c ∨ ∃ p r a b a' b', c = .CNode p r a b ∧ d = .CNode p r a' b'

theorem updCapData_guardA (data : U64) (c : capability.Cap) :
    objects.update_cap_data true data c ⦃ m => m = .Null ∨ GuardEqA m c ⦄ := by
  cases c
  case Endpoint p b sd rc g gr =>
    simp only [objects.update_cap_data]
    split
    · exact (WP.spec_ok _).2 (Or.inl rfl)
    · rename_i h; exact absurd trivial h
  case Notification p b sd rc =>
    simp only [objects.update_cap_data]
    split
    · exact (WP.spec_ok _).2 (Or.inl rfl)
    · rename_i h; exact absurd trivial h
  case CNode p rd gs g =>
    simp only [objects.update_cap_data]
    refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
    refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
    split
    · exact (WP.spec_ok _).2 (Or.inl rfl)
    · refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      exact (WP.spec_ok _).2 (Or.inr (Or.inr ⟨_, _, _, _, _, _, rfl, rfl⟩))
  all_goals (simp only [objects.update_cap_data]; exact (WP.spec_ok _).2 (Or.inr (Or.inl rfl)))

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **Move / Mutate's new cap**: the source, or Mutate's `update_cap_data` of it. -/
theorem copiedMove_formA {s : S} {lbl len buf src : U64} {c nc : capability.Cap} {mv : Bool}
    (hl : lbl = fl4_abi.label.CNodeMove ∨ lbl = fl4_abi.label.CNodeMutate)
    (h : cnode.copied_cap st s lbl len buf src c = ok (.Ok (nc, mv))) :
    nc = c ∨ ∃ data, objects.update_cap_data true data c = ok nc := by
  have h1 : ¬ lbl = fl4_abi.label.CNodeCopy := by
    rcases hl with e | e <;> subst e <;> (rw [u64_eq_iffA]; simp)
  have h2 : ¬ lbl = fl4_abi.label.CNodeMint := by
    rcases hl with e | e <;> subst e <;> (rw [u64_eq_iffA]; simp)
  unfold cnode.copied_cap at h
  rw [cur_thread_ok, bind_ok, if_neg h1, if_neg h2] at h
  by_cases h3 : lbl = fl4_abi.label.CNodeMove
  · rw [if_pos h3] at h
    have := okinj h
    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at this
    exact Or.inl this.1.symm
  rw [if_neg h3] at h
  by_cases h5 : len < 5#u64
  · rw [if_pos h5] at h
    simp only [error.truncated] at h
    have := okinj h
    cases this
  rw [if_neg h5] at h
  obtain ⟨data, -, h⟩ := bind_eq_ok h
  obtain ⟨c', hu, h⟩ := bind_eq_ok h
  have := okinj h
  simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at this
  exact Or.inr ⟨data, this.1 ▸ hu⟩

/-- An empty-slot check that succeeded read `Null`. -/
theorem emptySlot_nullA {s : S} {x : U64} (h : cdt.ensure_empty_slot st s x = ok (.Ok ())) :
    capA st s x = .Null := by
  unfold cdt.ensure_empty_slot at h
  rw [capA_eq, bind_ok] at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b
  · rw [if_neg Bool.false_ne_true] at h
    have := okinj h
    cases this
  · revert hb
    cases capA st s x <;> intro hb <;> simp only [capability.Cap.is_null] at hb <;>
      first | rfl | (have := okinj hb; cases this)

end

/-! ## The arm inputs -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Rj : Set U64 → JSlotA S} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

/-- **The two slots a CNode copy or move names**, typed, with the source's spec cap. -/
structure CnSlotsA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (OS : Set U64) (s : S)
    (σ : Fl4SpecA64.State Unit) (dest src : U64) where
  ps : U64
  pd : U64
  ss : Fl4SpecA64.CslotPtr
  sd : Fl4SpecA64.CslotPtr
  srcA : Fl4SpecA64.Cap
  esrc : src = cslotAddrA ss
  edest : dest = cslotAddrA sd
  hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length)
  hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length)
  hpdn : ¬ IrqNodeA (L.ksb s) pd
  hsO : cslotAddrA ss ∈ OS
  hdO : cslotAddrA sd ∈ OS
  hsca : CapRelA (capA st s (cslotAddrA ss)) srcA
  hspec : specCapAtA σ ss = some srcA

set_option maxHeartbeats 4000000 in
/-- The two slots from the decode's lookups and the record. -/
theorem JSyscallA.cnSlotsA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st Rj) s a σ m)
    {info : msginfo.MessageInfo} {buf slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {mi : Fl4SpecA64.MessageInfo} {sl : Fl4SpecA64.CslotPtr} {c : Fl4SpecA64.Cap}
    {excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)} {buffer : Option Fl4SpecA64.ObjRef} {argsU : List U64}
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {p r gs g index depth dest x0 si sdp src : U64} {root : capability.Cap}
    (hslc : capA st s slot = .CNode p r gs g)
    (hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok dest))
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0) (h0 : x0 ≠ 0#u64)
    (hroot : obj.Slot.cap st x0 s = ok root)
    (hsrc : cspace.lookup_source_slot st s root si sdp = ok (.Ok src)) :
    Nonempty (CnSlotsA st Z OS s σ dest src) := by
  have F := Q.F
  have hR := J.j.1.st
  have hV : SlotsValidA Z.th (L.mem s) := J.j.1.cv
  have hP := J.j.1.place
  -- the destination
  have hc : CapRelA (.CNode p r gs g) c := hslc ▸ F.cap
  have hcv : CapValidA Z.th (.CNode p r gs g) := by
    have h := hV _ (F.pin.habs.isSlot hP)
    rw [capAtA_eq (st := st), ← F.pin.hslot, hslc] at h
    exact h
  have hresA := hres
  unfold cspace.lookup_target_slot at hresA
  obtain ⟨r1, hr1, f1, -, hrel1⟩ := spec_existsA
    (lookup_slot_for_cnode_op_refinesA Z.th s σ hR hV false _ c hc hcv index depth)
  have er1 : r1 = .Ok dest := okinj (hr1.symm.trans hresA)
  subst er1
  cases f1 with
  | error _ => exact hrel1.elim
  | ok sd =>
  obtain ⟨hd1, pd, hpd1, hpd, hCn⟩ := hrel1
  have hAd : AbsSlotA Z.th sd := ⟨pd, hpd1, Or.inl hpd⟩
  have hpdn : ¬ IrqNodeA (L.ksb s) pd := noIrq_of_cnRefA hP hV hcv hCn
  have edest : dest = cslotAddrA sd := hd1
  subst edest
  -- the first extra cap
  have ex0 : x0 = exAtA extra 0 := okinj (hx0.symm.trans (exAtA_idx0 extra))
  obtain ⟨ac0, exSl, erest, hexc, hac0⟩ : ∃ ac0 exSl erest, excaps = (ac0, exSl) :: erest ∧ CapRelA root ac0 := by
    cases hcs : excaps with
    | nil =>
      exact absurd (ex0.trans (F.extra.2.2 0 (by simp [hcs]) (by omega))) h0
    | cons y rest' =>
      obtain ⟨ps, -, -, -, hrel⟩ := F.extra.2.1 0 (by simp [hcs])
      refine ⟨y.1, y.2, rest', rfl, ?_⟩
      simp only [hcs, List.getElem_cons_zero] at hrel
      rw [← ex0, capAtA_eq (st := st)] at hrel
      rwa [show root = capA st s x0 from okinj (hroot.symm.trans (capA_eq (st := st) s x0))]
  have hx0v : CapValidA Z.th root := by
    obtain ⟨ps, hth, hsp, hxa, -⟩ := F.extra.2.1 0 (by rw [hexc]; simp)
    rw [show root = capA st s x0 from okinj (hroot.symm.trans (capA_eq (st := st) s x0))]
    exact hV x0 (by
      rw [ex0, hxa]
      exact AbsSlotA.isSlot hP ⟨ps, hsp, Or.inl hth⟩)
  -- the source
  have hsrcA := hsrc
  rw [show cspace.lookup_source_slot st s root si sdp = cspace.lookup_slot_for_cnode_op st s true root si sdp from
    rfl] at hsrcA
  obtain ⟨r2, hr2, f2, -, hrel2⟩ := spec_existsA
    (lookup_slot_for_cnode_op_refinesA Z.th s σ hR hV true root ac0 hac0 hx0v si sdp)
  have er2 : r2 = .Ok src := okinj (hr2.symm.trans hsrcA)
  subst er2
  cases f2 with
  | error _ => exact hrel2.elim
  | ok ss =>
  obtain ⟨hs1, ps, hps1, hps, -⟩ := hrel2
  have hAs : AbsSlotA Z.th ss := ⟨ps, hps1, Or.inl hps⟩
  have esrc : src = cslotAddrA ss := hs1
  subst esrc
  have hsO : cslotAddrA ss ∈ OS := J.j5.2.1 _ (hAs.isSlot hP)
  have hdO : cslotAddrA sd ∈ OS := J.j5.2.1 _ (hAd.isSlot hP)
  -- the source in the spec
  obtain ⟨cs, hk, hwfc, hsl⟩ := hR.cnode ps _ hps
  obtain ⟨srcA, hcsA, hsrel⟩ := hsl ss.2 rfl
  have hsca : CapRelA (capA st s (cslotAddrA ss)) srcA := by
    obtain ⟨a0, h, hg⟩ := hR.slot_capA hps1 hps
    have hg' : Fl4SpecA64.getCap (Z := Unit) ss σ = ({(srcA, σ)}, False) := by
      have : ss = (specPtr ps, ss.2) := by rw [← hps1]
      rw [this]; exact getCap_cnodeA hk hwfc hcsA
    have e := congrArg Prod.fst (hg.symm.trans hg')
    simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, and_true] at e
    rw [capAtA_eq (st := st), e] at h
    exact h
  have hspec : specCapAtA σ ss = some srcA := by
    unfold specCapAtA
    rw [hps1, hk]
    simp [hwfc, hcsA]
  exact ⟨{ ps := ps, pd := pd, ss := ss, sd := sd, srcA := srcA, esrc := rfl, edest := rfl,
           hCs := ⟨hps1, hps⟩, hCd := ⟨hpd1, hpd⟩, hpdn := hpdn, hsO := hsO, hdO := hdO, hsca := hsca,
           hspec := hspec }⟩

/-- **A cap of the source's shape installs no idle cap**: the source's spec cap is none (`SIdleA`). -/
theorem noIdle_of_shapeA {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {n : Nat}
    (hi : SIdleA σ m n) {ss : Fl4SpecA64.CslotPtr} {src nc : capability.Cap} {srcA : Fl4SpecA64.Cap}
    (hsca : CapRelA src srcA) (hspec : specCapAtA σ ss = some srcA)
    (hsh : Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA src) :
    ∀ anc, CapRelA nc anc → NoHiPtV anc → NoIdleCapV m n anc := by
  intro anc hanc hnh
  have key : ∀ x : Fl4SpecA64.Cap, anc = x → (∀ y, x ≠ .archObjectCap y) →
      ((∃ t, x = .threadCap t) ∨ ∃ q b, x = .schedContextCap q b) → specCapAtA σ ss = some x := by
    intro x ex hne hx
    subst ex
    have e1 : absCapA nc = anc := capEqA_not_ptA hanc.2 hne
    have e2 : src = nc := by
      rcases hx with ⟨t, e⟩ | ⟨q, b, e⟩ <;> rw [e] at e1 <;>
        cases nc <;> simp [absCapA, absFrameE] at e1 <;> (try split at e1) <;> (try cases e1) <;>
        cases src <;> simp [Fl4ProofsA64.P1.W7.R.ST.shapeA] at hsh ⊢ <;> simp_all
    have e3 : absCapA src = srcA :=
      CapEqA.eq_abs hsca.2 (fun q asid va h => by
        rw [e2] at h; rw [h] at e1
        exact hne _ (e1.symm.trans rfl))
    rw [hspec, ← e3, e2, e1]
  refine ⟨fun c0 hc0 e => ?_, fun b e => ?_, hnh⟩
  · exact (hi.f6 ss).1 c0 hc0 (key _ e (fun _ h => by cases h) (Or.inl ⟨_, rfl⟩))
  · exact (hi.f6 ss).2.1 b (key _ e (fun _ h => by cases h) (Or.inr ⟨_, _, rfl⟩))

set_option maxHeartbeats 4000000 in
/-- **CNode Copy / Mint's arm inputs from the run and the record** (module docstring). -/
theorem JSyscallA.cnCopy_armA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st Rj) s a σ m)
    {info : msginfo.MessageInfo} {buf slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {mi : Fl4SpecA64.MessageInfo} {sl : Fl4SpecA64.CslotPtr} {c : Fl4SpecA64.Cap}
    {excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)} {buffer : Option Fl4SpecA64.ObjRef} {argsU : List U64}
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {p r gs g : U64} (hslc : capA st s slot = .CNode p r gs g)
    (hlb : info.label = fl4_abi.label.CNodeCopy ∨ info.label = fl4_abi.label.CNodeMint)
    {bB bC bD : Bool} {s' : S} {a' : A}
    (hdec : syscall.decode_invocation st ar s a info.label (msgLenA info buf) slot (capA st s slot) bB bC bD false
      buf extra = ok (core.result.Result.Ok (), s', a')) :
    Nonempty (CnCopyArmA st Z OS n s σ m buf slot info extra) := by
  rw [hslc] at hdec
  have h24 : 24 ≤ info.label.val ∧ info.label.val ≤ 27 := by
    have := lblA_copy; have := lblA_mint
    rcases hlb with e | e <;> rw [e] <;> omega
  obtain ⟨hl4, index, depth, dest, x0, si, sdp, src, root, nc, mv, hi, hd0, hres, hx0, h0, h2, h3, hroot, hemp,
    hsrc, hsn, hcop, hn⟩ := decCnodeCopy_invA h24 hdec
  have hmv : mv = false := by
    have w := cnode.copied_cap.wf (st := st) s info.label (msgLenA info buf) buf src (capA st s src) hlb
      (by rw [← capAtA_eq (st := st)]; exact CapRt.decodeF_encWf _ _)
    rw [hcop, WP.spec_ok] at w
    exact (w nc mv rfl).1
  subst hmv
  have F := Q.F
  have hP := J.j.1.place
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA Q.hext Q.hOS Q.cov J.actW J.running J.cur
  have hwin := RS.pl.choose_spec.choose_spec.choose_spec.choose_spec.win
  obtain ⟨X⟩ := J.cnSlotsA Q hslc hres hx0 h0 hroot hsrc
  obtain ⟨ps, pd, ss, sd, srcA, esrc, edest, ⟨hps1, hps⟩, ⟨hpd1, hpd⟩, hpdn, hsO, hdO, hsca, hspec⟩ := X
  subst esrc edest
  have hAs : AbsSlotA Z.th ss := ⟨ps, hps1, Or.inl hps⟩
  -- the new cap
  have h4 : 4 ≤ argsU.length := by
    have := F.len
    have : ¬ (msgLenA info buf).val < (4#u64 : U64).val := fun h => hl4 (by scalar_tac)
    have : (4#u64 : U64).val = 4 := rfl
    omega
  obtain ⟨y0, y1, y2, y3, rest, rfl⟩ : ∃ y0 y1 y2 y3 rest, argsU = y0 :: y1 :: y2 :: y3 :: rest := by
    match argsU, h4 with
    | y0 :: y1 :: y2 :: y3 :: rest, _ => exact ⟨y0, y1, y2, y3, rest, rfl⟩
  have h24 : 24 ≤ info.label.val ∧ info.label.val ≤ 27 := by
    have := lblA_copy; have := lblA_mint
    rcases hlb with e | e <;> rw [e] <;> omega
  set slbl := specLabelWord (fl4LabelOf mi.miLabel) with hslbl
  have hg : genInvocationType slbl = cnodeLabelOfA info.label := by
    have key : ∀ (v : Nat) (g : GenInvocationLabels), info.label.val = v → labNA v = .spec (.genInvocationLabel g) →
        genInvocationType slbl = g := fun v g hv e => by
      rw [hslbl, F.lab]; exact cnLabel_specA hv e
    have := lblA_copy; have := lblA_mint
    rcases hlb with e | e
    · have hv : info.label.val = 24 := by rw [e]; assumption
      rw [key 24 .cnodeCopy hv (by decide)]; simp [cnodeLabelOfA, hv]
    · have hv : info.label.val = 25 := by rw [e]; assumption
      rw [key 25 .cnodeMint hv (by decide)]; simp [cnodeLabelOfA, hv]
  have hlen' : (msgLenA info buf).val = rest.length + 4 := by simpa using F.len
  have hargs' : ∀ (i : U64) v, rest[i.val - 4]? = some v → 4 ≤ i.val →
      msg.syscall_arg st s (L.curW s) buf i = ok v := by
    intro i v hv hi4
    apply F.args i v
    have : i.val = (i.val - 4) + 4 := by omega
    rw [this]; simpa using hv
  have hnc0 : isUtA (capA st s (cslotAddrA ss)) = true → NoChildrenRelA (st := st) s σ (cslotAddrA ss) ss := by
    intro hu
    obtain ⟨q, b, i, ee, hcu⟩ := isUtA_ut hu
    exact noChildren_of_adjA hP J.sys.ent.os (J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn))
      J.j.1.cdt hAs hsO hcu (J.sys.sysl.sys.stz.1.2.1 _ hsO hu)
  obtain ⟨r3, hr3, R, -, hrel3⟩ := copied_relA s σ info.label slbl hg h24 (msgLenA info buf) buf (L.curW s)
    (cur_thread_ok s) rest hlen' hargs' ss sd _ hsca.1 (CapRt.decodeF_encWf _ _) hnc0
  have er3 : r3 = .Ok (nc, false) := okinj (hr3.symm.trans hcop)
  subst er3
  obtain ⟨-, hwf, hew, hval, hsh', hut', hok'⟩ := hrel3
  have hsh := hsh' hn
  have hok := hok' rfl hn
  have hsh1 : Fl4ProofsA64.P1.W7.R.ST.shapeA nc =
      Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)) := by
    rw [← shape1_of3A nc, hsh, shape1_of3A]
  have hbd1 : badgeA nc = badgeA (capA st s (cslotAddrA ss)) ∨ badgeA (capA st s (cslotAddrA ss)) = 0#u64 := by
    by_cases hz : badgeA (capA st s (cslotAddrA ss)) = 0#u64
    · exact Or.inr hz
    left
    have key : ∀ src : capability.Cap, Fl4ProofsA64.P3.shapeA nc = Fl4ProofsA64.P3.shapeA src →
        (∀ r b rs, (absCapA src = .endpointCap r b rs ∨ absCapA src = .notificationCap r b rs) → b ≠ 0 →
          capEpBadge (absCapA nc) = b) → ¬ badgeA src = 0#u64 → badgeA nc = badgeA src := by
      intro src hsh hbd hz
      cases src <;> (try exact absurd rfl hz)
      case Endpoint p0 b0 x y z w =>
        cases nc <;> simp [Fl4ProofsA64.P3.shapeA] at hsh
        case Endpoint p1 b1 x1 y1 z1 w1 =>
          have hb : b0.bv ≠ 0 := fun e => hz (UScalar.eq_equiv_bv_eq _ _ |>.2 e)
          have h := hbd _ _ _ (Or.inl rfl) hb
          simp only [absCapA, capEpBadge] at h
          exact (UScalar.eq_equiv_bv_eq _ _).2 h
      case Notification p0 b0 x y =>
        cases nc <;> simp [Fl4ProofsA64.P3.shapeA] at hsh
        case Notification p1 b1 x1 y1 =>
          have hb : b0.bv ≠ 0 := fun e => hz (UScalar.eq_equiv_bv_eq _ _ |>.2 e)
          have h := hbd _ _ _ (Or.inr rfl) hb
          simp only [absCapA, capEpBadge] at h
          exact (UScalar.eq_equiv_bv_eq _ _).2 h
    exact key _ hsh hok.2.1 hz
  have hsci := noIdle_of_shapeA J.sidle hsca hspec hsh1
  have hut : isUtA (capA st s (cslotAddrA ss)) = true → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss) := by
    have w := cnode.copied_cap.noDesc hO (J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn))
      J.sys.sysl.sys.stz.1.2.1 hsO info.label (msgLenA info buf) buf
    rw [hcop, WP.spec_ok] at w
    exact w nc rfl
  exact ⟨{
    ps := ps, pd := pd, nc := nc, p := p, r := r, gs := gs, g := g, index := index, depth := depth, x0 := x0,
    si := si, sdp := sdp, root := root, ss := ss, sd := sd,
    hCs := ⟨hps1, hps⟩, hCd := ⟨hpd1, hpd⟩, hsn := hsn,
    hdn := emptySlot_nullA hemp,
    hdc := OSOK.canon hO hwin hdO, hw := hew, hn := hn,
    hD := cnode.copied_cap.derivA3 hcop hn,
    hrd := cnode.copied_cap.rootDerivA3 hcop,
    hal := UA.of_shapeA hsh (fun hu => ut_of_absA hsh hu (hut' hu hn)),
    hk := sbk_of_shapeA hsh, hsh := hsh, hsh1 := hsh1, hbd1 := hbd1, hbd := hok.2.1,
    hirq := irqH_of_shapeA hsh,
    hz := fun q t k e => hok.1 (specPtr q) (zombieBitsA t) k.val (by rw [e]; rfl),
    hut := hut,
    hdo := Or.inl (by rw [hpd1, fl4Ptr_specPtr]; exact hpdn),
    hcv := hval Z.th, hslc := hslc, hlb := hlb, hl4 := hl4,
    hl2 := fun h => hl4 (by scalar_tac),
    hi := hi, hd0 := hd0, hres := hres, hx0 := hx0, h0 := h0, h2 := h2, h3 := h3, hroot := hroot,
    hemp := hemp, hsrc := hsrc, hcop := hcop, hsci := hsci }⟩

set_option maxHeartbeats 2000000 in
/-- **CNode Copy / Mint / Move / Mutate / Rotate's decode is never preempted**: every error is a system error (`cnode_decode_refinesA`). -/
theorem JSyscallA.cnCopy_notPreemptedA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st Rj) s a σ m)
    {info : msginfo.MessageInfo} {buf slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {mi : Fl4SpecA64.MessageInfo} {sl : Fl4SpecA64.CslotPtr} {c : Fl4SpecA64.Cap}
    {excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)} {buffer : Option Fl4SpecA64.ObjRef} {argsU : List U64}
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {p r gs g : U64} (hslc : capA st s slot = .CNode p r gs g)
    (hlb : 24 ≤ info.label.val ∧ info.label.val ≤ 28)
    {bB bC bD : Bool} {x : error.Exc} {s' : S} {a' : A}
    (hdec : syscall.decode_invocation st ar s a info.label (msgLenA info buf) slot (capA st s slot) bB bC bD false
      buf extra = ok (core.result.Result.Err x, s', a')) : x ≠ error.Exc.Preempted := by
  have F := Q.F
  have hP := J.j.1.place
  have hV : SlotsValidA Z.th (L.mem s) := J.j.1.cv
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA Q.hext Q.hOS Q.cov J.actW J.running J.cur
  have hc : CapRelA (.CNode p r gs g) c := hslc ▸ F.cap
  have hcv : CapValidA Z.th (.CNode p r gs g) := by
    have h := hV _ (F.pin.habs.isSlot hP)
    rw [capAtA_eq (st := st), ← F.pin.hslot, hslc] at h
    exact h
  rw [hslc, decodeCnode_programA, if_neg Bool.false_ne_true] at hdec
  obtain ⟨slbl, hsl, -⟩ := cnode_canonA info.label
  have hex := ExtraOKA.rel2 hP F.extra
  have hl' : info.label.val < 21 ∨ 28 < info.label.val ∨ (24 ≤ info.label.val ∧ info.label.val ≤ 27) ∨
      info.label.val = 28 := by
    omega
  have w := cnode_decode_refinesA ar J.toJStage3A.toJEntA (J.toJStage3A.sysPlace Q.hext Q.hOS Q.cov)
    RS.sym RS.run RS.cur RS.vs RS.vc (J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)) J.j5.2.1
    J.j5.2.2 info.label slbl hsl hl' (msgLenA info buf) buf argsU F.len F.args _ c hc hcv (exAtA extra 0)
    (exAtA extra 1) (exAtA_idx0 extra) (exAtA_idx1 extra) _ hex
  rw [hdec, WP.spec_ok] at w
  obtain ⟨h, -⟩ := w
  obtain ⟨-, e', -, he⟩ := h
  intro hx
  subst hx
  cases e' <;> exact he

set_option maxHeartbeats 4000000 in
/-- **CNode Move / Mutate's scope member from the run and the record** (module docstring). -/
theorem JSyscallA.cnodeMove_runA (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {info : msginfo.MessageInfo} {buf slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {mi : Fl4SpecA64.MessageInfo} {sl : Fl4SpecA64.CslotPtr} {c : Fl4SpecA64.Cap}
    {excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)} {buffer : Option Fl4SpecA64.ObjRef} {argsU : List U64}
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {p r gs g : U64} (hslc : capA st s slot = .CNode p r gs g)
    (hlb : info.label = fl4_abi.label.CNodeMove ∨ info.label = fl4_abi.label.CNodeMutate)
    {bB bC bD : Bool} {s' : S} {a' : A}
    (hdec : syscall.decode_invocation st ar s a info.label (msgLenA info buf) slot (capA st s slot) bB bC bD false
      buf extra = ok (core.result.Result.Ok (), s', a')) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB bC bD false buf extra Out := by
  have hdec0 := hdec
  rw [hslc] at hdec
  have h24 : 24 ≤ info.label.val ∧ info.label.val ≤ 27 := by
    have := lblA_move; have := lblA_mutate
    rcases hlb with e | e <;> rw [e] <;> omega
  obtain ⟨hl4, index, depth, dest, x0, si, sdp, src, root, nc, mv, hi, hd0, hres, hx0, h0, h2, h3, hroot, hemp,
    hsrc, hsn, hcop, hn⟩ := decCnodeCopy_invA h24 hdec
  have hwsrc : CapRt.EncWf (capA st s src) := by
    rw [← capAtA_eq (st := st)]; exact CapRt.decodeF_encWf _ _
  have w := cnode.copied_cap.mv (st := st) s info.label (msgLenA info buf) buf src (capA st s src) hlb hwsrc
  rw [hcop, WP.spec_ok] at w
  obtain ⟨hmv, -, hw⟩ := w nc mv rfl
  subst hmv
  have hP := J.j.1.place
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA Q.hext Q.hOS Q.cov J.actW J.running J.cur
  have hwin := RS.pl.choose_spec.choose_spec.choose_spec.choose_spec.win
  obtain ⟨X⟩ := J.cnSlotsA Q hslc hres hx0 h0 hroot hsrc
  obtain ⟨ps, pd, ss, sd, srcA, esrc, edest, ⟨hps1, hps⟩, ⟨hpd1, hpd⟩, hpdn, hsO, hdO, hsca, hspec⟩ := X
  subst esrc edest
  have hAs : AbsSlotA Z.th ss := ⟨ps, hps1, Or.inl hps⟩
  have hform : GuardEqA nc (capA st s (cslotAddrA ss)) ∧ DerivA nc (capA st s (cslotAddrA ss)) ∧
      UA nc (capA st s (cslotAddrA ss)) ∧
      Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)) ∧
      badgeA nc = badgeA (capA st s (cslotAddrA ss)) ∧
      ∀ i, nc = .IrqHandler i ↔ capA st s (cslotAddrA ss) = .IrqHandler i := by
    rcases copiedMove_formA hlb hcop with e | ⟨data, hu⟩
    · rw [e]
      exact ⟨Or.inl rfl, .refl _, UA.refl _, rfl, rfl, fun _ => Iff.rfl⟩
    · have g := updCapData_guardA data (capA st s (cslotAddrA ss))
      rw [hu, WP.spec_ok] at g
      rcases g with e | g
      · exact absurd e hn
      · exact ⟨g, updCapData_true_okA hu hn⟩
  obtain ⟨hg, hD, hal, hsh1, hbd, hirq⟩ := hform
  have hsh3 : Fl4ProofsA64.P3.shapeA nc = Fl4ProofsA64.P3.shapeA (capA st s (cslotAddrA ss)) := by
    rcases hg with e | ⟨_, _, _, _, _, _, e1, e2⟩
    · rw [e]
    · rw [e1, e2]; rfl
  have hcv : CapValidA Z.th (capA st s (cslotAddrA ss)) → CapValidA Z.th nc := by
    intro h
    rcases hg with e | ⟨_, _, _, _, _, _, e1, e2⟩
    · rw [e]; exact h
    · rw [e1] at h; rw [e2]; exact h
  have hE := J.toJStage3A.toJEntA
  have hno : CapObjOkA Z nc := by
    have h := hE.j.capObj (hAs.isSlot hP)
    rw [capAtA_eq (st := st)] at h
    exact h.of_shapeA hsh3 hcv
  have hok : ∀ ac, CapRelA nc ac → CapOkA σ.interruptIrqNode sd ac := by
    intro ac hac
    have hdo : ¬ IrqNodeA (L.ksb s) (fl4Ptr sd.1) ∨ IrqCapA (absCapA nc) :=
      Or.inl (by rw [hpd1, fl4Ptr_specPtr]; exact hpdn)
    have hoff : NodeOffA (L.ksb s) nc := (NodeOffA.of_ctOff (hE.sys.sysl.ct _ hsO)).of_shapeA hsh3
    have h00 := capOk_insA hE.j.1.irq hdo hoff
    cases nc with
    | PageTable p0 m0 asid va =>
      cases m0
      · rw [← CapEqA.eq_abs hac.2 (fun _ _ _ h => by cases h)]; exact h00
      · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp hac.2
        refine ⟨fun irq hirq0 hsl => ?_, fun ⟨_, _, _, _, e⟩ => by cases e⟩
        have hi0 := h00.1 irq hirq0 hsl
        simp [IrqCapA, absCapA] at hi0
    | _ => rw [← CapEqA.eq_abs hac.2 (fun _ _ _ h => by cases h)]; exact h00
  refine J.cnodeMove_scopeA hA hM hPl hfm Q (lbl := info.label) (bB := bB) (bC := bC) (bD := bD) ss sd
    ⟨hps1, hps⟩ ⟨hpd1, hpd⟩ hsn ?_ (OSOK.canon hO hwin hdO) hw hn hD hal hsh1 hbd hirq hno hslc hlb hl4
    (fun h => hl4 (by scalar_tac)) hi hd0 hres hx0 h0 h2 h3 hroot hemp hsrc hcop hok
    (noIdle_of_shapeA J.sidle hsca hspec hsh1) rfl
  exact emptySlot_nullA hemp

end

end

end Fl4ProofsA64.P3
