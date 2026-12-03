/-
P3 (AArch64, merge line, D8 step 4 (a), rest): **write footprints of the Stage-2 and frame cache flushes**
(`ept.decode`, `ept.flush_frame`, `vspace.decode_page_flush`): an accepted flush writes only the caller's Restart
(`FlushFootA`; the VSpace-root flush is `vsFlush_footA`). A high-window cap has no invocation (`vspace.decode` answers
`illegal`). Pure program facts. New module; no existing statement changed. No named premise.
-/
import Fl4ProofsA64.P3.Stage3VsFootMapA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

variable (st) in
/-- Every accepted outcome of `x` is the caller's Restart of `s`. -/
def FlushFootA (s : S) (x : Result (core.result.Result Unit error.Exc × S × A)) : Prop :=
  ∀ r, x = ok r → r.1 = .Ok () → sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok r.2.1

/-- Every outcome of `x` has the state `s1`. -/
def KeepStA (s1 : S) (x : Result (core.result.Result Unit error.Exc × S × A)) : Prop :=
  ∀ r, x = ok r → r.2.1 = s1

theorem keepStA_ok {s1 : S} {y : core.result.Result Unit error.Exc} {a : A} : KeepStA s1 (ok (y, s1, a)) :=
  fun r h => by rw [← ok_inj_ff h]

theorem keepStA_bind {α : Type} {s1 : S} {f : Result α} {g : α → Result (core.result.Result Unit error.Exc × S × A)}
    (h : ∀ y, f = ok y → KeepStA s1 (g y)) : KeepStA s1 (f >>= g) := fun r e => by
  obtain ⟨y, hy, e⟩ := bind_eq_ok e
  exact h y hy r e

theorem flushFootA_bind {α : Type} {s : S} {f : Result α}
    {g : α → Result (core.result.Result Unit error.Exc × S × A)}
    (h : ∀ y, f = ok y → FlushFootA st s (g y)) : FlushFootA st s (f >>= g) := fun r e => by
  obtain ⟨y, hy, e⟩ := bind_eq_ok e
  exact h y hy r e

theorem flushFootA_ct {s : S} {g : U64 → Result (core.result.Result Unit error.Exc × S × A)}
    (h : FlushFootA st s (g (L.curW s))) : FlushFootA st s (sched.cur_thread st s >>= g) :=
  flushFootA_bind fun y hy => by
    rw [cur_thread_ok] at hy
    rw [← ok_inj_ff hy]; exact h

theorem flushFootA_set {s : S} {g : S → Result (core.result.Result Unit error.Exc × S × A)}
    (h : ∀ s1, KeepStA s1 (g s1)) :
    FlushFootA st s (sched.set_thread_state st s (L.curW s) sched.TS_RESTART >>= g) := fun r e _ => by
  obtain ⟨s1, hs1, e⟩ := bind_eq_ok e
  rw [h s1 r e]; exact hs1

theorem flushFootA_ite {s : S} {c : Prop} [Decidable c] {x y : Result (core.result.Result Unit error.Exc × S × A)}
    (hx : FlushFootA st s x) (hy : FlushFootA st s y) : FlushFootA st s (if c then x else y) := by
  by_cases h : c
  · rw [if_pos h]; exact hx
  · rw [if_neg h]; exact hy

theorem keepStA_ite {s1 : S} {c : Prop} [Decidable c] {x y : Result (core.result.Result Unit error.Exc × S × A)}
    (hx : KeepStA s1 x) (hy : KeepStA s1 y) : KeepStA s1 (if c then x else y) := by
  by_cases h : c
  · rw [if_pos h]; exact hx
  · rw [if_neg h]; exact hy

theorem flushFootA_retErr {s : S} {er : error.Exc} {a : A} :
    FlushFootA st s (ok (core.result.Result.Err er, s, a) : Result _) := fun _ e hr =>
  (retErr_footA e hr).elim

theorem flushFootA_errfn {s : S} {a : A} {f : Result (core.result.Result Unit error.Exc)}
    (hf : ∀ x, f = ok x → x ≠ .Ok ()) : FlushFootA st s (do let x ← f; ok (x, s, a)) := fun _ e hr =>
  (errStep_footA hf e hr).elim

macro "flush_foot" : tactic => `(tactic| repeat' (first
  | exact flushFootA_retErr
  | exact flushFootA_errfn trunc_neA
  | exact flushFootA_errfn invArg_neA
  | exact flushFootA_errfn illegal_neA
  | exact flushFootA_errfn range_neA
  | exact flushFootA_errfn invCap_neA
  | exact flushFootA_errfn residual_neA
  | apply flushFootA_ct
  | apply flushFootA_ite
  | (apply flushFootA_set; intro s1
     repeat' (first | exact keepStA_ok | apply keepStA_ite | (apply keepStA_bind; intro _ _) | split))
  | (apply flushFootA_bind; intro _ _)
  | split
  | dsimp only))

/-- **`ept.flush_frame`**. -/
theorem ept_flush_frame_footA {ar : machine.Arch A} {s : S} {a : A} {op : U64} {inv dev : Bool}
    {asid ipa ptr start en : U64} {size : capability.FrameSize} :
    FlushFootA st s (ept.flush_frame st ar s a op inv asid ipa ptr size dev start en) := by
  unfold ept.flush_frame
  flush_foot

/-- **`ept.decode`** (the Stage-2 VSpace cache flushes). -/
theorem ept_decode_footA {ar : machine.Arch A} {s : S} {a : A} {lbl length buf : U64} {cap : capability.Cap}
    {slot : obj.Slot} {ex : Aeneas.Std.Array obj.Slot 3#usize} :
    FlushFootA st s (ept.decode st ar s a lbl length cap slot buf ex) := by
  unfold ept.decode
  flush_foot

/-- **`vspace.decode_page_flush`** (frame cache flushes, Stage-1 and Stage-2). -/
theorem page_flush_footA {ar : machine.Arch A} {s : S} {a : A} {lbl length buf : U64} {f : vspace.FrameCap} :
    FlushFootA st s (vspace.decode_page_flush st ar s a lbl length f buf) := by
  unfold vspace.decode_page_flush
  repeat' (first
    | exact ept_flush_frame_footA
    | exact flushFootA_retErr
    | exact flushFootA_errfn trunc_neA
    | exact flushFootA_errfn invArg_neA
    | exact flushFootA_errfn illegal_neA
    | exact flushFootA_errfn invCap_neA
    | apply flushFootA_ct
    | apply flushFootA_ite
    | (apply flushFootA_set; intro s1
       repeat' (first | exact keepStA_ok | apply keepStA_ite | (apply keepStA_bind; intro _ _) | split))
    | (apply flushFootA_bind; intro _ _)
    | split
    | dsimp only)

/-- **`vspace.derive_subframe`**: after the Restart, only `insert_subframes` (its cap inserts are D8 step 5). -/
theorem derive_subframe_shapeA {s : S} {length buf : U64} {src : obj.Slot} {cap : capability.Cap}
    {ex : Aeneas.Std.Array obj.Slot 3#usize} {r : core.result.Result Unit error.Exc × S}
    (h : vspace.derive_subframe st s length src cap buf ex = ok r) :
    r.1 = .Ok () → ∃ s1 dest first base count vm,
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s1 ∧
      vspace.insert_subframes st s1 src dest first base count vm = ok r.2 := by
  intro hr
  have bad : ∀ f : Result (core.result.Result Unit error.Exc), (∀ x, f = ok x → x ≠ .Ok ()) →
      (do let x ← f; ok (x, s)) = ok r → False := fun f hf e => by
    obtain ⟨x, hx, e⟩ := bind_eq_ok e
    rw [← ok_inj_ff e] at hr
    exact hf x hx hr
  unfold vspace.derive_subframe at h
  obtain ⟨ct, hct, h⟩ := bind_eq_ok h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  rcases o with _ | x
  · exact (bad _ trunc_neA h).elim
  dsimp only at h
  by_cases hl : length >= 6#u64
  swap
  · rw [if_neg hl] at h; exact (bad _ trunc_neA h).elim
  rw [if_pos hl] at h
  obtain ⟨o1, -, h⟩ := bind_eq_ok h
  rcases o1 with _ | ⟨ptr, rights⟩
  · exact (bad _ illegal_neA h).elim
  dsimp only at h
  obtain ⟨ni, -, h⟩ := bind_eq_ok h
  obtain ⟨nd, -, h⟩ := bind_eq_ok h
  obtain ⟨no, -, h⟩ := bind_eq_ok h
  obtain ⟨off, -, h⟩ := bind_eq_ok h
  obtain ⟨count, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  split at h
  · exact (bad _ invArg_neA h).elim
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  split at h
  · exact (bad _ invArg_neA h).elim
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  obtain ⟨mx, -, h⟩ := bind_eq_ok h
  split at h
  · exact (bad _ range_neA h).elim
  split at h
  · exact (bad _ range_neA h).elim
  obtain ⟨rd, -, h⟩ := bind_eq_ok h
  obtain ⟨cf, -, h⟩ := bind_eq_ok h
  rcases cf with val | residual
  swap
  · exact (bad _ residual_neA h).elim
  dsimp only at h
  obtain ⟨re, -, h⟩ := bind_eq_ok h
  obtain ⟨cf1, -, h⟩ := bind_eq_ok h
  rcases cf1 with u | residual
  swap
  · exact (bad _ residual_neA h).elim
  dsimp only at h
  obtain ⟨mask, -, h⟩ := bind_eq_ok h
  obtain ⟨r2, -, h⟩ := bind_eq_ok h
  obtain ⟨vm, -, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  rw [← ok_inj_ff h]
  rw [cur_thread_ok] at hct
  rw [← ok_inj_ff hct] at hs1
  exact ⟨s1, _, _, _, _, _, hs1, hs2⟩

end

end

end Fl4ProofsA64.P3
