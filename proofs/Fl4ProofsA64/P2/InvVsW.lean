/-
# P2 (line P2-A64I, generation 3): a stale mapped frame cap's `unmap_page` writes nothing (AArch64 walk)

AArch64 only (hand-written): the walk half of x86_64's `P2/InvVs.lean` (stpost gen 14), whose walk-independent half
(`VsW`, `IoPre.vs_notPreW` / `vs_notIoTW`, `rdG`, `readT`, `obj.ks_get.trV`, `FrNo`) is the generated `P2/InvVs.lean`.
AArch64's `unmap_page` and `localinv.small_page_entry` find the root by `vspace.unmap_root` (the ASID pool entry,
tagged `ROOT_S1` or `ROOT_HIGH`; x86_64: `find_vspace_for_asid`) and the leaf by the 4-level
`vspace.lookup_pt_slot_loop` (x86_64: the pml4 / pdpt / pd / pt chain); there is no `USER_TOP` test (x86_64's
`page_entry` has one).

* transfer of the walk from `guard st V W` at `s` to any `m'` at `x'` agreeing on `V` (and on `ks_base`):
  `vspace.asid_table.trV`, `vspace.find_asid_raw.trV`, `vspace.unmap_root.trV`, `loop_tr` (a loop whose body's
  answers carry over, with a measure the first body decreases), `vspace.lookup_pt_slot_loop.body.trV`,
  `vspace.lookup_pt_slot_loop.trV`, `vspace.lookup_pt_slot.trV`;
* [J] `VsRd` (the walk at `s` reads only `VsW` words: `unmap_root`, and `lookup_pt_slot` from the root it finds, run
  alike on `guard st (VsW K) ⊥`), [J] **`InvVsJ`** (for a mapped small RAM frame cap with a non-zero ASID in a
  capability slot: `small_page_entry` is not `some 0`, and `VsRd`). x86_64's third conjunct `vaddr ≤ USER_TOP` is
  dropped: AArch64's walk does not need it, and a high-window frame (`ROOT_HIGH`) has its `vaddr` above it;
* **`unmap_nop`**: from `small_page_entry st s asid va = ok none` and `VsRd`, `unmap_page` (size `Small`) on any store
  agreeing with `st` at `s` on `VsW` words returns its state and arch state unchanged; `frNo_of`.

No existing statement changes.
-/
import Fl4ProofsA64.P2.InvVs
import Fl4ProofsA64.P2.ProgGenCd3
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout region)

/-- **A loop transfers along answers**: when every answer of `f` is one of `g`, and `f`'s `cont` steps decrease
`μ`, every result of `loop f` is one of `loop g`. -/
theorem loop_tr {α β : Type} {f g : α → Result (ControlFlow α β)} (μ : α → Nat)
    (hfg : ∀ x c, f x = ok c → g x = ok c) (hμ : ∀ x y, f x = ok (ControlFlow.cont y) → μ y < μ x) :
    ∀ x r, loop f x = ok r → loop g x = ok r := by
  intro x
  induction hn : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro r h
    rw [loop] at h
    rw [loop]
    obtain ⟨c, hc, h⟩ := bind_eq_ok h
    rw [hfg x c hc, bind_ok]
    cases c with
    | cont y => exact ih (μ y) (hn ▸ hμ x y hc) y rfl r h
    | done z => exact h

section tr
variable {S : Type} {st : machine.Store S} {V W : U64 → Prop} {m' : machine.Store S} {x' s : S}
variable (hr : ∀ a, V a → m'.read x' a = st.read s a) (hk : m'.ks_base x' = st.ks_base s)
include hr

theorem vspace.lookup_pt_slot_loop.body.trV {va sh sl lv : U64}
    {c : ControlFlow (U64 × U64 × U64) (U64 × U64)}
    (h : vspace.lookup_pt_slot_loop.body (PathObl.guard st V W) s va sh sl lv = ok c) :
    vspace.lookup_pt_slot_loop.body m' x' va sh sl lv = ok c := by
  unfold vspace.lookup_pt_slot_loop.body at h ⊢
  revert h
  refine tr_ite (fun _ => ?_) (fun _ h => h)
  exact tr_bind (fun v hv _ => readT hr hv) (fun _ _ h => h)

theorem vspace.lookup_pt_slot_loop.trV {va sh sl lv : U64} {r : U64 × U64}
    (h : vspace.lookup_pt_slot_loop (PathObl.guard st V W) s va sh sl lv = ok r) :
    vspace.lookup_pt_slot_loop m' x' va sh sl lv = ok r := by
  unfold vspace.lookup_pt_slot_loop at h ⊢
  exact loop_tr
    (f := fun (x : U64 × U64 × U64) => vspace.lookup_pt_slot_loop.body (PathObl.guard st V W) s va x.1 x.2.1 x.2.2)
    (g := fun (x : U64 × U64 × U64) => vspace.lookup_pt_slot_loop.body m' x' va x.1 x.2.1 x.2.2)
    (fun x => x.2.2.val) (fun _ _ hc => vspace.lookup_pt_slot_loop.body.trV hr hc)
    (fun x _ hc => R.vspace.lookup_pt_slot_loop.body_dec _ s va x.1 x.2.1 x.2.2 hc) _ _ h

theorem vspace.lookup_pt_slot.trV {root va : U64} {r : vspace.PtSlot}
    (h : vspace.lookup_pt_slot (PathObl.guard st V W) s root va = ok r) : vspace.lookup_pt_slot m' x' root va = ok r := by
  unfold vspace.lookup_pt_slot at h ⊢
  revert h
  refine tr_bind_same (fun _ _ => ?_)
  exact tr_bind (fun v hv _ => vspace.lookup_pt_slot_loop.trV hr hv) (fun _ _ h => h)

include hk

theorem vspace.asid_table.trV {i r : U64} (h : vspace.asid_table (PathObl.guard st V W) s i = ok r) :
    vspace.asid_table m' x' i = ok r := by
  unfold vspace.asid_table at h ⊢
  revert h
  refine tr_bind_same (fun _ _ => ?_)
  refine tr_bind_same (fun _ _ => ?_)
  refine tr_bind_same (fun _ _ => ?_)
  refine tr_bind_same (fun _ _ => ?_)
  refine tr_bind_same (fun _ _ => ?_)
  refine tr_bind_same (fun _ _ => ?_)
  exact obj.ks_get.trV hr hk

theorem vspace.find_asid_raw.trV {asid : U64} {r : core.result.Result U64 error.LookupFault}
    (h : vspace.find_asid_raw (PathObl.guard st V W) s asid = ok r) : vspace.find_asid_raw m' x' asid = ok r := by
  unfold vspace.find_asid_raw at h ⊢
  revert h
  refine tr_bind_same (fun _ _ => ?_)
  refine tr_ite (fun _ h => h) (fun _ => ?_)
  refine tr_bind_same (fun _ _ => ?_)
  refine tr_bind (fun v hv _ => vspace.asid_table.trV hr hk hv) (fun _ _ => ?_)
  refine tr_ite (fun _ h => h) (fun _ => ?_)
  refine tr_bind_same (fun _ _ => ?_)
  refine tr_bind_same (fun _ _ => ?_)
  refine tr_bind_same (fun _ _ => ?_)
  exact tr_bind (fun v hv _ => readT hr hv) (fun _ _ h => h)

theorem vspace.unmap_root.trV {asid : U64} {r : Option (U64 × Bool)}
    (h : vspace.unmap_root (PathObl.guard st V W) s asid = ok r) : vspace.unmap_root m' x' asid = ok r := by
  unfold vspace.unmap_root at h ⊢
  revert h
  exact tr_bind (fun v hv _ => vspace.find_asid_raw.trV hr hk hv) (fun _ _ h => h)

end tr

section nop
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- [J] **The ASID / page-table walk at `s` reads only gate-owned kernel words** (`VsW`): `unmap_root`, and
`lookup_pt_slot` from the root it finds, run alike on the store guarded to `VsW K` (x86_64's `VsRd` over the
AArch64 walk). -/
def VsRd (K : KLayout) (s : S) (asid va : U64) : Prop :=
  vspace.unmap_root (PathObl.guard st (VsW K) (fun _ => False)) s asid = vspace.unmap_root st s asid ∧
    ∀ root hi, vspace.unmap_root st s asid = ok (some (root, hi)) →
      vspace.lookup_pt_slot (PathObl.guard st (VsW K) (fun _ => False)) s root va = vspace.lookup_pt_slot st s root va

variable (st) in
/-- [J] (x86_64 stpost gen 14's `InvVsJ`, AArch64 form) **A mapped small RAM frame cap with a non-zero ASID, at a
state of `P`**: `small_page_entry` never names the PTE address 0, and the walk reads only `VsW` words (`VsRd`). -/
def InvVsJ (K : KLayout) (P : S → Prop) : Prop :=
  ∀ s sl fp rt asid va, P s → sl ∈ K.slots →
    obj.Slot.cap st sl s = ok (.Frame fp .Small rt false true false asid va) → asid ≠ 0#u64 →
    localinv.small_page_entry st s asid va ≠ ok (some 0#u64) ∧ VsRd st K s asid va

/-- **A stale mapped frame cap's `unmap_page` is a no-op**: `small_page_entry` found nothing at `s`, and `m'` at
`x'` reads the walk's words as `st` at `s`. -/
theorem unmap_nop {A : Type} (ar : machine.Arch A) {K : KLayout} {m' : machine.Store S} {x' s : S}
    {asid va fp : U64} (hr : ∀ a, VsW K a → m'.read x' a = st.read s a) (hk : m'.ks_base x' = st.ks_base s)
    (hV : VsRd st K s asid va) (hn : localinv.small_page_entry st s asid va = ok none) (a : A) :
    vspace.unmap_page m' ar x' a .Small asid va fp = ok (x', a) := by
  unfold localinv.small_page_entry at hn
  obtain ⟨o, eo, hn⟩ := bind_eq_ok hn
  have eo' : vspace.unmap_root m' x' asid = ok o := vspace.unmap_root.trV hr hk (by rw [hV.1]; exact eo)
  unfold vspace.unmap_page
  rw [eo', bind_ok]
  cases o with
  | none => rfl
  | some x =>
    obtain ⟨root, hi⟩ := x
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok] at hn
    unfold vspace.small_page_entry at hn
    obtain ⟨lu, elu, hn⟩ := bind_eq_ok hn
    have hs : lu.shift ≠ vspace.PAGE_BITS := by
      intro e
      rw [if_pos e] at hn
      exact absurd (ok_inj_ff hn) (by simp)
    have elu' : vspace.lookup_pt_slot m' x' root va = ok lu :=
      vspace.lookup_pt_slot.trV hr (by rw [hV.2 root hi eo]; exact elu)
    have hs' : (lu.shift != 12#u64) = true := by
      simp only [vspace.PAGE_BITS] at hs
      simp [hs]
    simp only [vspace.page_shift, capability.FrameSize.bits, bind_ok]
    show (do
      let lu ← vspace.lookup_pt_slot m' x' root va
      if (lu.shift != 12#u64) = true then ok (x', a) else _) = ok (x', a)
    rw [elu', bind_ok, if_pos hs']

/-- `FrNo` from the arm's disjunct at the entry `s` and the [J] facts, for a store `m'` at `x3` reading the walk's
words as `st` at `s`. -/
theorem frNo_of {A : Type} (ar : machine.Arch A) {K : KLayout} {m' : machine.Store S} {x3 s : S}
    {mp : Bool} {asid va fp : U64}
    (hm : mp = false ∨ asid = 0#u64 ∨ localinv.small_page_entry st s asid va = ok none)
    (hvs : mp = true → asid ≠ 0#u64 → VsRd st K s asid va)
    (hr : ∀ b, VsW K b → m'.read x3 b = st.read s b) (hk : m'.ks_base x3 = st.ks_base s) :
    FrNo m' ar x3 mp asid va fp := by
  rcases hm with h0 | h0 | hn
  · exact Or.inl h0
  · exact Or.inr (Or.inl h0)
  · cases mp with
    | false => exact Or.inl rfl
    | true =>
      by_cases hA : asid = 0#u64
      · exact Or.inr (Or.inl hA)
      · exact Or.inr (Or.inr (fun a' => unmap_nop ar hr hk (hvs rfl hA) hn a'))

end nop

end Fl4ProofsA64.P2.PathObl
