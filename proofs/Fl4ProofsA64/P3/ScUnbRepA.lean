/-
P3 (aarch64, A64-P3-MCS gen 14): **`unbind_reply` refines `sched_context_unbind_reply`** on `SchedSRA` (ruling 03:19Z
gen-14 item 1; x86 `P3/ScCallUnbind`'s `unbind_reply_refines`, ported without x86's `CallRel`: on AArch64 the reply
words and the reply relation are IPC's).

FL4 (`crates/fl4-core/src/schedcontext.rs:100–106`): if the SC's `REPLY` word `r` is not `0`, `r.NEXT := 0` (the head
reply's link to the SC) then `sc.REPLY := 0`. l4v (`sched_context_unbind_reply`, FL4's port in
`Fl4SpecA64/IpcCancel.lean`): unless `sc_replies = []`, the head reply's `reply_sc := None`, then `sc_replies := []`.

* **`unbRepStA`** (the spec state after it) and **`schedContextUnbindReply_eqA`**: the single spec outcome, for an SC
  whose head reply (if any) is a reply object.
* **`sc_unbind_replyA`** (x86 `unbind_reply_refines`): FL4's `unbind_reply sc` against `sched_context_unbind_reply
  (scNameA m sc)`: single outcome `unbRepStA`, `SchedSRA` after (the reply word by `SchedSRA.stable`, the SC word by
  `SchedSRA.setReplyA`), FL4 writing in `MWrA` and the head reply's `NEXT` word, `SSzA`. The head reply's `reply_sc`
  changes (IPC's object), as in gen 13's `reply_remove_tcb_cutA`.
* **`unbRepStA_not_keep`**: clearing a head reply's live back-link violates `SKeepA`. Since `MFrA.keep` requires
  `SKeepA`, the ordinary MCS frame cannot describe this step end to end.

No named premise. Hypotheses (existing style): `hc` (`sc ∈ Z.C`), `hsc0`, `hkr` (the head of the SC's spec stack is a
reply object: IPC's reply relation), `hrw` (placement: the head reply's `NEXT` word is aligned and not a word
`SchedSRA` reads, `SReadA`; IPC's reply placement).
-/
import Fl4ProofsA64.P3.ScPopDonA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

/-! ## The spec -/

section Spec
open Fl4SpecA64

/-- **The spec state after `sched_context_unbind_reply N`** (module docstring). -/
def unbRepStA (σ : State Unit) (N : ObjRef) (xs : SchedContext) (ns : Nat) : State Unit :=
  match xs.scReplies with
  | [] => σ
  | R :: _ => repStA (rscA σ R none) N xs ns []

theorem unbRepStA_nil {σ : State Unit} {N : ObjRef} {xs : SchedContext} {ns : Nat} (h : xs.scReplies = []) :
    unbRepStA σ N xs ns = σ := by
  unfold unbRepStA; rw [h]

theorem unbRepStA_cons {σ : State Unit} {N : ObjRef} {xs : SchedContext} {ns : Nat} {R : ObjRef} {l : List ObjRef}
    (h : xs.scReplies = R :: l) : unbRepStA σ N xs ns = repStA (rscA σ R none) N xs ns [] := by
  unfold unbRepStA; rw [h]

/-- **l4v `sched_context_unbind_reply N`** (module docstring). -/
theorem schedContextUnbindReply_eqA {σ : State Unit} {N : ObjRef} {xs : SchedContext} {ns : Nat}
    (hks : σ.kheap N = some (.schedContext xs ns))
    (hkr : ∀ R, xs.scReplies.head? = some R → ∃ xr, σ.kheap R = some (.reply xr)) :
    schedContextUnbindReply (Z := Unit) N σ = ({((), unbRepStA σ N xs ns)}, False) := by
  unfold schedContextUnbindReply
  rw [nd_bind_oneSc (scReplies_getA hks)]
  try beta_reduce
  cases hL : xs.scReplies with
  | nil =>
    rw [unbRepStA_nil hL]
    unfold Fl4Spec.NonDet.unless
    rw [if_pos rfl]; rfl
  | cons R l =>
    obtain ⟨xr, hkR⟩ := hkr R (by rw [hL]; rfl)
    rw [unbRepStA_cons hL]
    unfold Fl4Spec.NonDet.unless
    rw [if_neg (List.cons_ne_nil R l)]
    try rw [List.head?_cons]
    rw [show the (some R) = R from rfl, nd_bind_oneSc (setReplySc_rscA hkR none)]
    exact setScReplies_eqA (rscA_sc.2 hks) []

/-- A live reply back-link changes at the head, which the usual MCS spec frame forbids. -/
theorem unbRepStA_not_keep {σ : State Unit} {N R : ObjRef} {xs : SchedContext} {ns : Nat}
    {tail : List ObjRef} {xr : Reply} (hkN : σ.kheap N = some (.schedContext xs ns))
    (hkR : σ.kheap R = some (.reply xr)) (hhead : xs.scReplies = R :: tail)
    (hlink : xr.replySc = some N) : ¬ SKeepA σ (unbRepStA σ N xs ns) := by
  intro keep
  have hne : R ≠ N := by
    intro e
    rw [e, hkN] at hkR
    cases hkR
  have hsame := keep.obj R (.reply xr) hkR (fun _ _ e => by cases e) (fun _ e => by cases e)
  have hclear : (unbRepStA σ N xs ns).kheap R = some (.reply { xr with replySc := none }) := by
    rw [unbRepStA_cons hhead, repStA, updKSc_kheap, Function.update_of_ne hne,
      rscA_of hkR, updKSc_kheap, Function.update_self]
  have e := congrArg Reply.replySc (KernelObject.reply.inj (Option.some.inj (hclear.symm.trans hsame)))
  change none = xr.replySc at e
  rw [hlink] at e
  cases e

end Spec

/-! ## FL4 against the spec -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `unbRepStA` keeps every SC object's size (`SSzA`). -/
theorem unbRepStA_sz {σ : Fl4SpecA64.State Unit} {N : Fl4SpecA64.ObjRef} {xs : Fl4SpecA64.SchedContext} {ns : Nat}
    (hks : σ.kheap N = some (.schedContext xs ns)) : SSzA σ (unbRepStA σ N xs ns) := by
  cases hL : xs.scReplies with
  | nil =>
    rw [unbRepStA_nil hL]
    exact SSzA.refl σ
  | cons R tail =>
    rw [unbRepStA_cons hL]
    have hz : SSzA σ (rscA σ R none) := fun _ y _ h => ⟨y, rscA_sc.1 h⟩
    exact SSzA.trans hz (SSzA.of_upd (rscA_sc.2 hks) rfl)

/-- **`unbind_reply` refines `sched_context_unbind_reply`** (module docstring; x86 `unbind_reply_refines`). -/
theorem sc_unbind_replyA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64)
    (hkr : ∀ x n, σ.kheap (scNameA m sc) = some (.schedContext x n) → ∀ R, x.scReplies.head? = some R →
      ∃ xr, σ.kheap R = some (.reply xr))
    (hrw : L.mem s (scReplyA sc) ≠ 0#u64 → Aligned (rNextA (L.mem s (scReplyA sc))) ∧
      ¬ SReadA st Z m s σ (rNextA (L.mem s (scReplyA sc)))) :
    schedcontext.unbind_reply st s sc ⦃ s' => ∃ x n, σ.kheap (scNameA m sc) = some (.schedContext x n) ∧
      Fl4SpecA64.schedContextUnbindReply (Z := Unit) (scNameA m sc) σ =
        ({((), unbRepStA σ (scNameA m sc) x n)}, False) ∧
      SchedSRA st Z m κ s' (unbRepStA σ (scNameA m sc) x n) ∧
      WritesIn st s s' (fun b => MWrA (st := st) Z m σ s b ∨
        (L.mem s (scReplyA sc) ≠ 0#u64 ∧ b = rNextA (L.mem s (scReplyA sc)))) ∧
      SSzA σ (unbRepStA σ (scNameA m sc) x n) ⦄ := by
  obtain ⟨x, n, hk, hx⟩ := H.scr.sc sc hc
  have hE := schedContextUnbindReply_eqA hk (hkr x n hk)
  have hrel : x.scReplies.head? = optRefS (L.mem s (scReplyA sc)) := by rw [scReplyA_eqS]; exact hx.reply
  unfold schedcontext.unbind_reply
  refine WP.spec_bind (obj.Sc.is_null.spec _) ?_
  rintro b rfl
  rw [if_neg (by simpa using hsc0)]
  refine WP.spec_bind (obj.Sc.reply.val s sc) ?_
  rintro w rfl
  by_cases hw0 : L.mem s (scReplyA sc) = 0#u64
  · have hb : ¬ ((L.mem s (scReplyA sc) != 0#u64) = true) := by simp [hw0]
    rw [if_neg hb, WP.spec_ok]
    rw [hw0, optRefS_zero] at hrel
    refine ⟨x, n, hk, hE, ?_⟩
    rw [unbRepStA_nil (List.head?_eq_none_iff.1 hrel)]
    exact ⟨H, WritesIn.refl _ _, SSzA.refl σ⟩
  · have hb : (L.mem s (scReplyA sc) != 0#u64) = true := by simpa using hw0
    rw [if_pos hb]
    obtain ⟨hal, hrd⟩ := hrw hw0
    rw [optRefS_ne hw0] at hrel
    obtain ⟨R, l, hL⟩ : ∃ R l, x.scReplies = R :: l := by
      cases e : x.scReplies with
      | nil => rw [e] at hrel; cases hrel
      | cons R l => exact ⟨R, l, rfl⟩
    have hR : R = specPtr (L.mem s (scReplyA sc)) := by
      rw [hL] at hrel; exact Option.some.inj hrel
    refine WP.spec_bind (obj.Reply.set_next.val0 s _ 0#u64) ?_
    rintro s1 rfl
    refine WP.spec_mono (obj.Sc.set_reply.spec _ sc 0#u64) ?_
    rintro s2 rfl
    have hw1 : WritesIn st s (L.wr s (rNextA (L.mem s (scReplyA sc))) ((0#u64 &&& ~~~1#u64) ||| 0#u64))
        (· = rNextA (L.mem s (scReplyA sc))) := writesIn_wr hal
    have H1 := H.stable hw1 (fun a e => by rw [e]; exact hrd)
      (SStepA.replyA σ (specPtr (L.mem s (scReplyA sc))) none).1
      (SStepA.replyA σ (specPtr (L.mem s (scReplyA sc))) none).2
    have hz1 : SSzA σ (rscA σ (specPtr (L.mem s (scReplyA sc))) none) := fun p y k h => ⟨y, rscA_sc.1 h⟩
    obtain ⟨H2, F2⟩ := H1.setReplyA hc (rscA_sc.2 hk) 0#u64 [] (by rw [optRefS_zero]; rfl)
    refine ⟨x, n, hk, hE, ?_⟩
    rw [unbRepStA_cons hL, hR]
    refine ⟨H2, (hw1.trans F2.wr).mono fun b hb => ?_, SSzA.trans hz1 F2.sz⟩
    rcases hb with hb | hb
    · exact Or.inr ⟨hw0, hb⟩
    · exact Or.inl (mwr_back rfl rfl hz1 hw1.1 hb)

end

end

end Fl4ProofsA64.P3.Sched
