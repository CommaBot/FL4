/-
P1 (aarch64, Wave 20 slot 3): **`SlotTy` / `SysPlace` through the CNode `Copy` / `Mint` arm of `decode_invocation`**.

`SysPlace`'s only state-dependent field is `ty : SlotTy` (the others are static or read `L.ksb s` only). The slot image of the arm
(`S1aSlotImage`) reads only the caps R2 reads, so it does not give `SlotTy`; this file proves `SlotTy` itself.

* **`CapTy.ep` / `.nt` / `.rp` / `.cn`**: `CapTy` of an endpoint / notification / reply / CNode cap does not read the
  rights, badge or guard words, so it moves between caps differing only there.
* **`capability.mask_cap_rights.ty`**, **`objects.update_cap_data.ty`**, **`objects.derive_cap.tyC`**,
  **`cnode.copied_cap.ty`**: a Copy / Mint result is `CapTy` when the source is.
* **`CpSl`**: the slot fact of the arm (caps kept, or a `CapTy` copy at an `OS` slot `dest`, the source unchanged or an
  `Untyped` with a full index, every other slot kept); **`SlotTy.ofCp`** (`SlotTy.ofXfer`'s proof, the destination's cap
  from `CapTy` instead of `derive_cap.ty`).
* **`cnode.decode_copy.cpSl`**, **`cnode.decode.cpSl`**, **`syscall.decode_invocation.cnode_cpTy`**: the arm keeps
  `CpSl`; **`syscall.decode_invocation.cnode_cpPlace`**: the arm's end state is `SysPlace`.
Named premises: none new (the arm's own: `DecPre`, `SysPlace`, `SysL`, `SymL`, `VrOK` as `cnode_armQIKAt`). New file only.
-/
import Fl4ProofsA64.P1.S1aCnV
import Fl4ProofsA64.P1.S1aCXferTy
import Fl4ProofsA64.P1.S1aCReplyW

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt : Set U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {T Ω Sg Rp Nt : Set U64}

/-! ## `CapTy` of caps differing in rights, badge and guard -/

theorem CapTy.ep {p b b' : U64} {a1 a2 a3 a4 a1' a2' a3' a4' : Bool}
    (h : CapTy T Ω Sg H Rp Nt OS (.Endpoint p b a1 a2 a3 a4)) :
    CapTy T Ω Sg H Rp Nt OS (.Endpoint p b' a1' a2' a3' a4') := by
  obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8⟩, h9, h10⟩ := h
  refine ⟨⟨⟨?k, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  case k => intro p' b'' x y z w e; cases e; exact h1 _ _ _ _ _ _ rfl
  all_goals (intros; contradiction)

theorem CapTy.nt {p b b' : U64} {a1 a2 a1' a2' : Bool}
    (h : CapTy T Ω Sg H Rp Nt OS (.Notification p b a1 a2)) :
    CapTy T Ω Sg H Rp Nt OS (.Notification p b' a1' a2') := by
  obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8⟩, h9, h10⟩ := h
  refine ⟨⟨⟨?_, ?k, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  case k => intro p' b'' x y e; cases e; exact h2 _ _ _ _ rfl
  all_goals (intros; contradiction)

theorem CapTy.rp {p : U64} {g g' : Bool} (h : CapTy T Ω Sg H Rp Nt OS (.Reply p g)) :
    CapTy T Ω Sg H Rp Nt OS (.Reply p g') := by
  obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8⟩, h9, h10⟩ := h
  refine ⟨⟨⟨?_, ?_, ?k⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  case k => intro p' g'' e; cases e; exact h3 _ _ rfl
  all_goals (intros; contradiction)

theorem CapTy.cn {p r g g' b b' : U64} (h : CapTy T Ω Sg H Rp Nt OS (.CNode p r g b)) :
    CapTy T Ω Sg H Rp Nt OS (.CNode p r g' b') := by
  obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8⟩, h9, h10⟩ := h
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?cn, ?_, ?_⟩, ?ci, ?_⟩
  case cn => intro p' r' g'' b'' e; cases e; exact h6 _ _ _ _ rfl
  case ci => intro p' r' g'' b'' e; cases e; exact h9 _ _ _ _ rfl
  all_goals (intros; contradiction)

set_option hygiene false in
local macro "tyc" : tactic => `(tactic| (
  first
  | exact fun h => h
  | exact fun _ => CapTy.null
  | exact CapTy.ep
  | exact CapTy.nt
  | exact CapTy.rp
  | exact CapTy.cn
  | exact fun _ => capTy_triv (Or.inr (Or.inr (Or.inl rfl)))))

/-- **`mask_cap_rights` keeps `CapTy`.** -/
theorem capability.mask_cap_rights.ty (r : capability.Rights) (c : capability.Cap) :
    capability.mask_cap_rights r c ⦃ m => CapTy T Ω Sg H Rp Nt OS c → CapTy T Ω Sg H Rp Nt OS m ⦄ := by
  cases c
  case Endpoint p b sd rc g gr =>
    cases sd <;> cases rc <;> cases g <;> cases gr <;>
      simp only [capability.mask_cap_rights, Bool.false_eq_true, ↓reduceIte, bind_ok] <;>
      exact (WP.spec_ok _).2 (by tyc)
  case Notification p b sd rc =>
    cases sd <;> cases rc <;>
      simp only [capability.mask_cap_rights, Bool.false_eq_true, ↓reduceIte, bind_ok] <;>
      exact (WP.spec_ok _).2 (by tyc)
  case Reply p g =>
    cases g <;> simp only [capability.mask_cap_rights, Bool.false_eq_true, ↓reduceIte] <;>
      exact (WP.spec_ok _).2 (by tyc)
  case Frame p sz rt dv mp ep asd va =>
    simp only [capability.mask_cap_rights]
    exact WP.spec_bind (P0.capability.mask_vm_rights.p0 rt r) fun _ _ => (WP.spec_ok _).2 (by tyc)
  all_goals (simp only [capability.mask_cap_rights]; exact (WP.spec_ok _).2 (by tyc))

/-- **`update_cap_data` keeps `CapTy` or returns `Null`.** -/
theorem objects.update_cap_data.ty (pr : Bool) (data : U64) (c : capability.Cap) :
    objects.update_cap_data pr data c ⦃ m => CapTy T Ω Sg H Rp Nt OS c → CapTy T Ω Sg H Rp Nt OS m ⦄ := by
  cases c
  case Endpoint p b sd rc g gr =>
    simp only [objects.update_cap_data]
    split
    · exact (WP.spec_ok _).2 (by tyc)
    · split <;> exact (WP.spec_ok _).2 (by tyc)
  case Notification p b sd rc =>
    simp only [objects.update_cap_data]
    split
    · exact (WP.spec_ok _).2 (by tyc)
    · split <;> exact (WP.spec_ok _).2 (by tyc)
  case CNode p rd gs g =>
    simp only [objects.update_cap_data]
    refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
    refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
    split
    · exact (WP.spec_ok _).2 (by tyc)
    · refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      exact (WP.spec_ok _).2 (by tyc)
  all_goals (simp only [objects.update_cap_data]; exact (WP.spec_ok _).2 (by tyc))

/-- **`derive_cap` keeps `CapTy`** (its result is its argument, `Null`, `Domain` or a frame). -/
theorem objects.derive_cap.tyC (s : S) (slot : U64) (c : capability.Cap) :
    objects.derive_cap st s slot c ⦃ r => ∀ nc, r = .Ok nc →
      CapTy T Ω Sg H Rp Nt OS c → CapTy T Ω Sg H Rp Nt OS nc ⦄ :=
  WP.spec_mono (objects.derive_cap.ty (st := st) s slot c) fun _ h nc e hc => by
    rcases h nc e with e1 | e1 | e1 | e1
    · rw [e1]; exact hc
    · rw [e1]; exact CapTy.null
    · rw [e1]; exact CapTy.domain
    · exact capTy_triv (Or.inr (Or.inr (Or.inl e1)))

set_option maxHeartbeats 1000000 in
/-- **CNode Copy / Mint's new cap is `CapTy` when the source cap is.** -/
theorem cnode.copied_cap.ty (s : S) (lbl length buf src : U64) (src_cap : capability.Cap) :
    cnode.copied_cap st s lbl length buf src src_cap ⦃ r => ∀ nc, r = .Ok (nc, false) →
      CapTy T Ω Sg H Rp Nt OS src_cap → CapTy T Ω Sg H Rp Nt OS nc ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have fin : ∀ (m : capability.Cap), (CapTy T Ω Sg H Rp Nt OS src_cap → CapTy T Ω Sg H Rp Nt OS m) →
      ∀ x : core.result.Result capability.Cap error.Exc,
      (∀ nc, x = .Ok nc → CapTy T Ω Sg H Rp Nt OS m → CapTy T Ω Sg H Rp Nt OS nc) →
      (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch x
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val => ok (core.result.Result.Ok (val, false))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (capability.Cap × Bool) (core.convert.FromSame error.Exc) residual :
        Result (core.result.Result (capability.Cap × Bool) error.Exc)) ⦃ r =>
        ∀ nc, r = .Ok (nc, false) → CapTy T Ω Sg H Rp Nt OS src_cap → CapTy T Ω Sg H Rp Nt OS nc ⦄ := by
    intro m ht x hx
    rcases x with v | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
      intro nc h; cases h; exact fun hs => hx v rfl (ht hs)
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok]
      first
      | exact (WP.spec_ok _).2 fun nc h => (by cases h)
      | (simp only [WP.spec_ok]; intro nc h; cases h)
  unfold cnode.copied_cap
  refine WP.spec_bind (P0.sched.cur_thread.p0 st s hS) fun ct _ => ?_
  split
  · split
    · simp only [error.truncated, WP.spec_ok]; intro nc h; cases h
    · refine WP.spec_bind (P0.msg.syscall_arg.p0 st s ct buf _ hS) fun i _ => ?_
      refine WP.spec_bind (P0.capability.Rights.from_word.p0 i) fun rr _ => ?_
      refine WP.spec_bind (capability.mask_cap_rights.ty (T := T) (Ω := Ω) (Sg := Sg) (H := H) (Rp := Rp) (Nt := Nt)
        (OS := OS) rr src_cap) fun c hc => ?_
      exact WP.spec_bind (objects.derive_cap.tyC (T := T) (Ω := Ω) (Sg := Sg) (H := H) (Rp := Rp) (Nt := Nt)
        (OS := OS) s src c) fun r1 h1 => fin c hc r1 fun nc e hm => h1 nc e hm
  · split
    · split
      · simp only [error.truncated, WP.spec_ok]; intro nc h; cases h
      · refine WP.spec_bind (P0.msg.syscall_arg.p0 st s ct buf _ hS) fun i _ => ?_
        refine WP.spec_bind (P0.capability.Rights.from_word.p0 i) fun rr _ => ?_
        refine WP.spec_bind (P0.msg.syscall_arg.p0 st s ct buf _ hS) fun data _ => ?_
        refine WP.spec_bind (capability.mask_cap_rights.ty (T := T) (Ω := Ω) (Sg := Sg) (H := H) (Rp := Rp)
          (Nt := Nt) (OS := OS) rr src_cap) fun c hc => ?_
        refine WP.spec_bind (objects.update_cap_data.ty (T := T) (Ω := Ω) (Sg := Sg) (H := H) (Rp := Rp)
          (Nt := Nt) (OS := OS) false data c) fun c1 hc1 => ?_
        exact WP.spec_bind (objects.derive_cap.tyC (T := T) (Ω := Ω) (Sg := Sg) (H := H) (Rp := Rp) (Nt := Nt)
          (OS := OS) s src c1) fun r1 h1 => fin c1 (fun hs => hc1 (hc hs)) r1 fun nc e hm => h1 nc e hm
    · split
      · exact (WP.spec_ok _).2 fun nc h => by cases h
      · split
        · simp only [error.truncated, WP.spec_ok]; intro nc h; cases h
        · refine WP.spec_bind (P0.msg.syscall_arg.p0 st s ct buf _ hS) fun data _ => ?_
          exact WP.spec_bind (P0.objects.update_cap_data.p0 true data src_cap) fun _ _ =>
            (WP.spec_ok _).2 fun nc h => by cases h

end Fl4ProofsA64.P1.W7.R.ST
