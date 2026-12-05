/-
P1 (aarch64, vsinv-RO1): **`derive_cap` / `copied_cap` and the root-kind caps** — a CNode Copy / Mint's new cap `nc`
is a root-kind cap (a Stage-1 `Pml4`, a level-zero `Ept`, a `HighVSpace`) only as the source cap itself, and is never an
UNMAPPED root-kind cap (`derive_cap` refuses unmapped root caps, objects.rs:214–233; `mask_cap_rights` /
`update_cap_data` change no root-kind cap and make none). Feeds `RootClosedA.of_copy` (P3/VsUniqA).

* `RootCapK c` / `RootCapU c`: `c` is a root-kind / an unmapped root-kind cap (of any object).
* `capability.mask_cap_rights.rt`, `objects.update_cap_data.rt`: `RootCapK m → m = c`.
* `objects.derive_cap.rt`: `(RootCapK nc → nc = c) ∧ ¬ RootCapU nc`; **`cnode.copied_cap.rt`**: the same of the new cap
  against the source cap.

No named premise; new definitions and theorems only.
-/
import Fl4ProofsA64.P1.MdbTreeD
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

namespace W7
namespace R
namespace ST

/-- A root-kind or `PageTable` cap: `Pml4`, level-zero `Ept`, `HighVSpace`, `PageTable` (both VsUniq classes at once). -/
def RootCapK (c : capability.Cap) : Prop :=
  (∃ p m a, c = .Pml4 p m a) ∨ (∃ p m a v, c = .Ept p 0#u64 m a v) ∨ (∃ p m a, c = .HighVSpace p m a) ∨
    (∃ p m a v, c = .PageTable p m a v)

/-- An unmapped root-kind cap. -/
def RootCapU (c : capability.Cap) : Prop :=
  (∃ p a, c = .Pml4 p false a) ∨ (∃ p a v, c = .Ept p 0#u64 false a v) ∨ (∃ p a, c = .HighVSpace p false a) ∨
    (∃ p a v, c = .PageTable p false a v)

set_option hygiene false in
/-- A concrete result is the argument or no root-kind cap. -/
local macro "rtn" : tactic => `(tactic| (
  first
  | exact fun _ => rfl
  | exact fun h => absurd h (by rintro (⟨_, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, _, _, e⟩) <;> cases e)))

/-- `mask_cap_rights` changes no root-kind cap and makes none. -/
theorem capability.mask_cap_rights.rt (r : capability.Rights) (c : capability.Cap) :
    capability.mask_cap_rights r c ⦃ m => RootCapK m → m = c ⦄ := by
  cases c
  case Endpoint p b sd rc g gr =>
    cases sd <;> cases rc <;> cases g <;> cases gr <;>
      simp only [capability.mask_cap_rights, Bool.false_eq_true, ↓reduceIte, bind_ok] <;>
      exact (WP.spec_ok _).2 (by rtn)
  case Notification p b sd rc =>
    cases sd <;> cases rc <;>
      simp only [capability.mask_cap_rights, Bool.false_eq_true, ↓reduceIte, bind_ok] <;>
      exact (WP.spec_ok _).2 (by rtn)
  case Reply p g =>
    cases g <;> simp only [capability.mask_cap_rights, Bool.false_eq_true, ↓reduceIte] <;>
      exact (WP.spec_ok _).2 (by rtn)
  case Frame p sz rt dv mp ep asd va =>
    simp only [capability.mask_cap_rights]
    exact WP.spec_bind (P0.capability.mask_vm_rights.p0 rt r) fun _ _ => (WP.spec_ok _).2 (by rtn)
  all_goals (simp only [capability.mask_cap_rights]; exact (WP.spec_ok _).2 (by rtn))

/-- `update_cap_data` changes no root-kind cap and makes none. -/
theorem objects.update_cap_data.rt (pr : Bool) (data : U64) (c : capability.Cap) :
    objects.update_cap_data pr data c ⦃ m => RootCapK m → m = c ⦄ := by
  cases c
  case Endpoint p b sd rc g gr =>
    simp only [objects.update_cap_data]
    split
    · exact (WP.spec_ok _).2 (by rtn)
    · split <;> exact (WP.spec_ok _).2 (by rtn)
  case Notification p b sd rc =>
    simp only [objects.update_cap_data]
    split
    · exact (WP.spec_ok _).2 (by rtn)
    · split <;> exact (WP.spec_ok _).2 (by rtn)
  case CNode p rd gs g =>
    simp only [objects.update_cap_data]
    refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
    refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
    split
    · exact (WP.spec_ok _).2 (by rtn)
    · refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      exact (WP.spec_ok _).2 (by rtn)
  all_goals (simp only [objects.update_cap_data]; exact (WP.spec_ok _).2 (by rtn))

/-- The root-kind facts of a derived cap. -/
def RootDerA (nc c : capability.Cap) : Prop := (RootCapK nc → nc = c) ∧ ¬ RootCapU nc

set_option hygiene false in
local macro "rd_ok" : tactic => `(tactic| (
  refine (WP.spec_ok _).2 fun nc h => ?_
  cases h
  exact ⟨by rtn, by rintro (⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, e⟩) <;> cases e⟩))

set_option maxHeartbeats 1000000 in
/-- **`derive_cap` returns a root-kind cap only as it went in, and never an unmapped one** (objects.rs:208–239). -/
theorem objects.derive_cap.rt (s : S) (slot : U64) (c : capability.Cap) :
    objects.derive_cap st s slot c ⦃ r => ∀ nc, r = .Ok nc → RootDerA nc c ⦄ := by
  have hS : P0.StoreTotal st := L.total
  cases c
  case Untyped p b i d =>
    simp only [objects.derive_cap]
    refine WP.spec_bind (P0.cdt.ensure_no_children.p0 st s slot hS) fun r _ => ?_
    rcases r with _ | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rd_ok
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
      rd_ok
  case PageDirectory p m a v =>
    cases m
    · simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 fun nc h => (by cases h)
    · simp only [objects.derive_cap, ↓reduceIte]
      rd_ok
  case Pdpt p m a v =>
    cases m
    · simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 fun nc h => (by cases h)
    · simp only [objects.derive_cap, ↓reduceIte]
      rd_ok
  case Pml4 p m a =>
    cases m
    · simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 fun nc h => (by cases h)
    · simp only [objects.derive_cap, ↓reduceIte]
      rd_ok
  case Ept p l m a v =>
    cases m
    · simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 fun nc h => (by cases h)
    · simp only [objects.derive_cap, ↓reduceIte]
      rd_ok
  case HighVSpace p m a =>
    cases m
    · simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 fun nc h => (by cases h)
    · simp only [objects.derive_cap, ↓reduceIte]
      rd_ok
  all_goals (simp only [objects.derive_cap]; rd_ok)

set_option maxHeartbeats 1000000 in
/-- **CNode Copy / Mint / Move / Mutate's new cap is a root-kind cap only as the source cap; Copy / Mint's is never an
unmapped one.** -/
theorem cnode.copied_cap.rt (s : S) (lbl length buf src : U64) (src_cap : capability.Cap) :
    cnode.copied_cap st s lbl length buf src src_cap ⦃ r => ∀ nc b, r = .Ok (nc, b) →
      (RootCapK nc → nc = src_cap) ∧ (b = false → ¬ RootCapU nc) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have fin : ∀ (m : capability.Cap), (RootCapK m → m = src_cap) → ∀ x : core.result.Result capability.Cap error.Exc,
      (∀ nc, x = .Ok nc → RootDerA nc m) →
      (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch x
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val => ok (core.result.Result.Ok (val, false))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (capability.Cap × Bool) (core.convert.FromSame error.Exc) residual :
        Result (core.result.Result (capability.Cap × Bool) error.Exc)) ⦃ r =>
        ∀ nc b, r = .Ok (nc, b) → (RootCapK nc → nc = src_cap) ∧ (b = false → ¬ RootCapU nc) ⦄ := by
    intro m ht x hx
    rcases x with v | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
      intro nc b h; cases h
      exact ⟨fun hk => ((hx v rfl).1 hk).trans (ht (by rw [← (hx v rfl).1 hk]; exact hk)), fun _ => (hx v rfl).2⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok]
      first
      | exact (WP.spec_ok _).2 fun nc b h => (by cases h)
      | (simp only [WP.spec_ok]; intro nc b h; cases h)
  unfold cnode.copied_cap
  refine WP.spec_bind (P0.sched.cur_thread.p0 st s hS) fun ct _ => ?_
  split
  · split
    · simp only [error.truncated, WP.spec_ok]; intro nc b h; cases h
    · refine WP.spec_bind (P0.msg.syscall_arg.p0 st s ct buf _ hS) fun i _ => ?_
      refine WP.spec_bind (P0.capability.Rights.from_word.p0 i) fun rr _ => ?_
      refine WP.spec_bind (capability.mask_cap_rights.rt rr src_cap) fun c hc => ?_
      exact WP.spec_bind (objects.derive_cap.rt s src c) fun r1 h1 => fin c hc r1 h1
  · split
    · split
      · simp only [error.truncated, WP.spec_ok]; intro nc b h; cases h
      · refine WP.spec_bind (P0.msg.syscall_arg.p0 st s ct buf _ hS) fun i _ => ?_
        refine WP.spec_bind (P0.capability.Rights.from_word.p0 i) fun rr _ => ?_
        refine WP.spec_bind (P0.msg.syscall_arg.p0 st s ct buf _ hS) fun data _ => ?_
        refine WP.spec_bind (capability.mask_cap_rights.rt rr src_cap) fun c hc => ?_
        refine WP.spec_bind (objects.update_cap_data.rt false data c) fun c1 hc1 => ?_
        exact WP.spec_bind (objects.derive_cap.rt s src c1) fun r1 h1 =>
          fin c1 (fun hk => (hc1 hk).trans (hc (by rw [← hc1 hk]; exact hk))) r1 h1
    · split
      · exact (WP.spec_ok _).2 fun nc b h => by
          cases h; exact ⟨fun _ => rfl, fun e => by cases e⟩
      · split
        · simp only [error.truncated, WP.spec_ok]; intro nc b h; cases h
        · refine WP.spec_bind (P0.msg.syscall_arg.p0 st s ct buf _ hS) fun data _ => ?_
          exact WP.spec_bind (objects.update_cap_data.rt true data src_cap) fun c' hc' =>
            (WP.spec_ok _).2 fun nc b h => by
              cases h; exact ⟨hc', fun e => by cases e⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
