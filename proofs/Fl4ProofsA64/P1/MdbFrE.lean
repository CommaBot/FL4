/-
P1 (aarch64, gen 65): **the frame relation of the CNode decode's cap functions** (Architect ruling of 2026-11-28
07:58Z, item 1): `FE d c` — if `d` is a non-device `Frame ptr size …` cap, then `c` is a non-device `Frame` cap of the
same `ptr` and `size` (the rights and the mapping fields may differ); and if `d` is a `Zombie`, `c` is the same
`Zombie` (item 2: the decode makes no `Zombie` and changes none, so `CoverZ`'s `ZIdx` passes it, MdbCovZ); (gen 70)
and if `d` is an `Untyped p b i e`, `c` is an `Untyped` of the same base, size and device bit (the decode keeps an
untyped's `(p, b, dev)`, changing at most its free index), so MdbUtV's untyped-cap invariant passes it.
(gen 102, Architect ruling of 2026-11-29 04:12Z, item 1) and a non-null `d` has `c`'s kind (`kindA d ≠ 0 → kindA d =
kindA c`, **`FE.kind`**): `mask_cap_rights` / `update_cap_data` / `derive_cap` (capability.rs:360, objects.rs:156 /
208) return their argument's constructor or `Null`, never a cap of another kind; this closes `CapInv` predicates such
as "no `IoPort` cap" along the CNode decode.

* `mask_cap_rights` masks a frame's rights and keeps `(ptr, size, is_device)` (objects.rs: `mask_vm_rights`),
  `update_cap_data` returns a frame unchanged, `derive_cap` clears the mapping (`mapped`, `is_ept`, `asid`,
  `vaddr`), and none of them makes a `Frame` from another kind or changes / makes a `Zombie`: **`capability.mask_cap_rights.fe`**,
  **`objects.update_cap_data.fe`**, **`objects.derive_cap.fe`**.
* CNode Copy / Mint: **`cnode.copied_cap.fe`** (MdbTreeD's relation-generic `copied_cap.uaG` at `FE`); Move / Mutate:
  **`cnode.copied_cap.feM`** (MdbTreeC's `copied_cap.uaMG`).

MdbUZS's step forms `MvStep` / `InsStep` / `SwStep` hand `FE` of each written cap against the cap it replaces to the
invariant (so `FrameOK` passes the CNode decode, MdbFrC); no copy of MdbUZS's traversal. Imported by MdbCovC (its
`CoverR`-generic decode steps take `FE` for the cover relation).

No named premise; new definitions and theorems only.
-/
import Fl4ProofsA64.P1.MdbTreeD
import Fl4ProofsA64.P1.MdbTreeC
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

namespace W7
namespace R
namespace ST

/-- **A frame `d` stands for a frame `c` of the same base, size and device bit** (A64-S1A gen 36, Architect 01:07Z J1:
widened from non-device frames), **and a `Zombie` `d` for the same `Zombie`** (module docstring). -/
def FE (d c : capability.Cap) : Prop :=
  (∀ ptr size rights dv x1 x2 x3 x4, d = .Frame ptr size rights dv x1 x2 x3 x4 →
    ∃ r y1 y2 y3 y4, c = .Frame ptr size r dv y1 y2 y3 y4) ∧
  (∀ p t n, d = .Zombie p t n → c = .Zombie p t n) ∧
  (∀ p b i e, d = .Untyped p b i e → ∃ i0, c = .Untyped p b i0 e) ∧
  (kindA d ≠ 0 → kindA d = kindA c)

theorem FE.refl (c : capability.Cap) : FE c c :=
  ⟨fun _ _ r _ x1 x2 x3 x4 h => ⟨r, x1, x2, x3, x4, h⟩, fun _ _ _ h => h, fun _ _ i _ h => ⟨i, h⟩, fun _ => rfl⟩

/-- (gen 102) **A non-null `FE` result keeps its source's kind** (the last conjunct). -/
theorem FE.kind {d c : capability.Cap} (h : FE d c) (hd : kindA d ≠ 0) : kindA d = kindA c := h.2.2.2 hd

theorem FE.trans {a b c : capability.Cap} (h1 : FE a b) (h2 : FE b c) : FE a c := by
  refine ⟨fun ptr size r dv x1 x2 x3 x4 h => ?_, fun p t n h => h2.2.1 p t n (h1.2.1 p t n h), fun p b i e h => ?_,
    fun hd => ?_⟩
  · obtain ⟨r', y1, y2, y3, y4, e⟩ := h1.1 ptr size r dv x1 x2 x3 x4 h
    exact h2.1 ptr size r' dv y1 y2 y3 y4 e
  · obtain ⟨i0, e0⟩ := h1.2.2.1 p b i e h
    exact h2.2.2.1 p b i0 e e0
  · have e1 := h1.2.2.2 hd
    exact e1.trans (h2.2.2.2 (e1 ▸ hd))

/-- A cap that is neither a non-device frame nor a `Zombie` nor an untyped stands for any cap of its kind (gen 102:
`hk`, any cap if it is `Null`). -/
theorem FE.nf {d : capability.Cap} (h : ∀ ptr size rights dv x1 x2 x3 x4, d ≠ .Frame ptr size rights dv x1 x2 x3 x4)
    (hz : ∀ p t n, d ≠ .Zombie p t n) (hu : ∀ p b i e, d ≠ .Untyped p b i e) (c : capability.Cap)
    (hk : kindA d ≠ 0 → kindA d = kindA c) : FE d c :=
  ⟨fun ptr size rights dv x1 x2 x3 x4 e => absurd e (h ptr size rights dv x1 x2 x3 x4), fun p t n e => absurd e (hz p t n),
    fun p b i e he => absurd he (hu p b i e), hk⟩

theorem FE.null (c : capability.Cap) : FE .Null c :=
  FE.nf (fun _ _ _ _ _ _ _ _ e => by cases e) (fun _ _ _ e => by cases e) (fun _ _ _ _ e => by cases e) c
    (fun h => absurd rfl h)

/-- An untyped cap stands for an untyped cap of the same base, size and device bit (gen 70). -/
theorem FE.ut {d : capability.Cap} (h : isUtA d = true) {c : capability.Cap}
    (hu : ∀ p b i e, d = .Untyped p b i e → ∃ i0, c = .Untyped p b i0 e) : FE d c :=
  ⟨fun _ _ _ _ _ _ _ _ e => by rw [e] at h; simp [isUtA] at h, fun _ _ _ e => by rw [e] at h; simp [isUtA] at h, hu,
    fun _ => by
      cases d <;> simp [isUtA] at h
      obtain ⟨i0, e⟩ := hu _ _ _ _ rfl
      rw [e]; rfl⟩

/-- An untyped cap stands for the same untyped with another free index. -/
theorem FE.utI (p b i i0 : U64) (e : Bool) : FE (.Untyped p b i e) (.Untyped p b i0 e) :=
  FE.ut rfl fun _ _ _ _ h => by cases h; exact ⟨i0, rfl⟩

set_option hygiene false in
/-- Closes `FE` of a concrete result against a concrete argument. -/
local macro "fe" : tactic => `(tactic| (
  first
  | exact FE.refl _
  | exact ⟨fun _ _ _ _ _ _ _ _ h => by cases h <;> exact ⟨_, _, _, _, _, rfl⟩, fun _ _ _ h => by cases h <;> rfl,
      fun _ _ _ _ h => by cases h <;> exact ⟨_, rfl⟩, fun h => by first | rfl | exact absurd rfl h⟩))

/-- **`mask_cap_rights` keeps a frame's base, size and device bit, and makes no frame of another kind.** -/
theorem capability.mask_cap_rights.fe (r : capability.Rights) (c : capability.Cap) :
    capability.mask_cap_rights r c ⦃ m => FE m c ⦄ := by
  cases c
  case Frame p sz rt dv mp ep asd va =>
    simp only [capability.mask_cap_rights]
    exact WP.spec_bind (P0.capability.mask_vm_rights.p0 rt r) fun _ _ => (WP.spec_ok _).2 (by fe)
  case Endpoint p b sd rc g gr =>
    cases sd <;> cases rc <;> cases g <;> cases gr <;>
      simp only [capability.mask_cap_rights, Bool.false_eq_true, ↓reduceIte, bind_ok] <;>
      exact (WP.spec_ok _).2 (by fe)
  case Notification p b sd rc =>
    cases sd <;> cases rc <;>
      simp only [capability.mask_cap_rights, Bool.false_eq_true, ↓reduceIte, bind_ok] <;>
      exact (WP.spec_ok _).2 (by fe)
  case Reply p g =>
    cases g <;> simp only [capability.mask_cap_rights, Bool.false_eq_true, ↓reduceIte] <;>
      exact (WP.spec_ok _).2 (by fe)
  all_goals (simp only [capability.mask_cap_rights]; exact (WP.spec_ok _).2 (by fe))

/-- **`update_cap_data` returns a frame unchanged and makes no frame of another kind.** -/
theorem objects.update_cap_data.fe (pr : Bool) (data : U64) (c : capability.Cap) :
    objects.update_cap_data pr data c ⦃ m => FE m c ⦄ := by
  cases c
  case Endpoint p b sd rc g gr =>
    simp only [objects.update_cap_data]
    split
    · exact (WP.spec_ok _).2 (by fe)
    · split <;> exact (WP.spec_ok _).2 (by fe)
  case Notification p b sd rc =>
    simp only [objects.update_cap_data]
    split
    · exact (WP.spec_ok _).2 (by fe)
    · split <;> exact (WP.spec_ok _).2 (by fe)
  case CNode p rd gs g =>
    simp only [objects.update_cap_data]
    refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
    refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
    split
    · exact (WP.spec_ok _).2 (by fe)
    · refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      exact (WP.spec_ok _).2 (by fe)
  all_goals (simp only [objects.update_cap_data]; exact (WP.spec_ok _).2 (by fe))

set_option maxHeartbeats 1000000 in
/-- **`derive_cap` clears a frame's mapping, keeping its base, size and device bit, and makes no frame of another
kind.** -/
theorem objects.derive_cap.fe (s : S) (slot : U64) (c : capability.Cap) :
    objects.derive_cap st s slot c ⦃ r => ∀ nc, r = .Ok nc → FE nc c ⦄ := by
  cases c
  case Untyped p b i d =>
    -- an `Untyped` is returned unchanged after `ensure_no_children` (MdbTreeD's `derive_cap.ua` shape)
    simp only [objects.derive_cap]
    refine WP.spec_bind (P0.cdt.ensure_no_children.p0 st s slot L.total) fun r _ => ?_
    rcases r with _ | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      exact (WP.spec_ok _).2 fun nc h => by cases h; exact FE.refl _
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok]
      first
      | exact (WP.spec_ok _).2 fun nc h => (by cases h)
      | (simp only [WP.spec_ok]; intro nc h; cases h)
  all_goals (simp only [objects.derive_cap]; (try split) <;>
    exact (WP.spec_ok _).2 fun nc h => by cases h <;> fe)

set_option maxHeartbeats 1000000 in
/-- **CNode Copy / Mint's new cap is `FE` the source cap** (`copied_cap.uaG` at `FE`). -/
theorem cnode.copied_cap.fe (s : S) (lbl length buf src : U64) (src_cap : capability.Cap) :
    cnode.copied_cap st s lbl length buf src src_cap ⦃ r => ∀ nc, r = .Ok (nc, false) → FE nc src_cap ⦄ :=
  cnode.copied_cap.uaG (R := FE) (fun h1 h2 => FE.trans h1 h2) (fun r c => capability.mask_cap_rights.fe r c)
    (fun pr d c => objects.update_cap_data.fe pr d c) (fun s sl c => objects.derive_cap.fe s sl c) s lbl length buf src
    src_cap

set_option maxHeartbeats 1000000 in
/-- **CNode Move / Mutate's new cap is `FE` the source cap** (`copied_cap.uaMG` at `FE`). -/
theorem cnode.copied_cap.feM (s : S) (lbl length buf src : U64) (src_cap : capability.Cap)
    (hl : lbl = fl4_abi.label.CNodeMove ∨ lbl = fl4_abi.label.CNodeMutate) :
    cnode.copied_cap st s lbl length buf src src_cap ⦃ r => ∀ nc b, r = .Ok (nc, b) → FE nc src_cap ⦄ :=
  cnode.copied_cap.uaMG (R := FE) FE.refl (fun pr d c => objects.update_cap_data.fe pr d c) s lbl length buf src
    src_cap hl

end ST
end R
end W7

end

end Fl4ProofsA64.P1
