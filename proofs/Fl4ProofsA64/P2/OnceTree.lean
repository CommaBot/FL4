/-
# P2 (AArch64): `E2E.Once` along a concrete tree (generic, any local path)

Ported from x86_64 `Fl4Proofs/P2/OnceGuard.lean` and `Fl4Proofs/P2/OnceTree.lean` (arch-independent text: both
work on `SProg` / `interp` / `PathObl.guard` / `E2E.Once`, whose AArch64 definitions are the x86_64 ones), plus
the two pure-step helpers of x86_64 `P2/VmOnce.lean` (`bind_shape`, `interp_liftR_ok`) and
AArch64's own `once_of_within` / `once_ro`:

* `once_of_guardG` (x86_64 `OnceGuard`): a run on `PathObl.guard st R W` (`R` without user words) is `Once`;
* **`once_of_within`**: a run whose accesses lie in a user-free `R` (`Within`) is `Once` (by `interp_guard_of`);
* `racy_mono` / `tch_mono` / `once_mono`, `once_sbind_guard`, `once_of_guardR`, `once_rd_first`, `once_step`,
  `SProg.sbind_ret` / `sbind_assoc`, `interp_liftR_store` (x86_64 `OnceTree`): walking a tree piece by piece;
* **`once_ro`**: one walk step over a read-only callee given by its `R.<f>_eq` lemma and its guard equation.

No premises.
-/
import Fl4ProofsA64.P2.AgreeRun
import Fl4ProofsA64.P2.ProgReify
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.E2E (Once)

/-! ## A guarded run makes no racy read (x86_64 `P2/OnceGuard.lean`) -/


section once
open Classical
variable {S A X : Type} {st : machine.Store S} {ar : machine.Arch A} {R W : U64 → Prop}

/-- **A run on `PathObl.guard st R W` reads only `R` words**, so with no user word in `R` it reads no racy word. -/
theorem once_of_guardG {User : U64 → Prop} (hU : ∀ q, R q → ¬ User q) (p : SProg X) (hz : NoZero p) :
    ∀ (Wd T : Set U64) (s : S) (a : A) (r : X × S × A), interp (PathObl.guard st R W) ar p s a = ok r →
      Once st ar R User Wd T p s a := by
  induction p with
  | ret x => intro Wd T s a r _; simp only [Once]
  | err e => intro Wd T s a r h; exact absurd h fail_not_ok
  | rd q k ih =>
    intro Wd T s a r h
    simp only [interp] at h
    obtain ⟨v, hv, hk⟩ := bok.mp h
    by_cases hq : R q
    · rw [guard_read hq] at hv
      simp only [Once]
      refine ⟨fun hr => absurd (show ¬ User q ∧ (R q ∨ q ∈ Wd) from ⟨hU q hq, Or.inl hq⟩) hr, fun v' hv' => ?_⟩
      rw [hv] at hv'
      have e := ok_inj_ff hv'
      subst e
      exact ih _ (hz _) _ _ s a r hk
    · rw [guard_read_out hq] at hv; exact absurd hv fail_not_ok
  | rdp q k ih =>
    intro Wd T s a r h
    simp only [interp] at h
    obtain ⟨v, hv, hk⟩ := bok.mp h
    by_cases hq : R q ∧ R (core.num.U64.wrapping_add q 8#u64)
    · rw [guard_read_pair hq.1 hq.2] at hv
      simp only [Once]
      refine ⟨fun hr => absurd (show ¬ User q ∧ (R q ∨ q ∈ Wd) from ⟨hU q hq.1, Or.inl hq.1⟩) hr,
        fun hr => absurd (show ¬ User (core.num.U64.wrapping_add q 8#u64) ∧
          (R (core.num.U64.wrapping_add q 8#u64) ∨ core.num.U64.wrapping_add q 8#u64 ∈ Wd) from
            ⟨hU _ hq.2, Or.inl hq.2⟩) hr, fun v' hv' => ?_⟩
      rw [hv] at hv'
      have e := ok_inj_ff hv'
      subst e
      exact ih _ (hz _) _ _ s a r hk
    · have : (PathObl.guard st R W).read_pair s q = fail .panic := by
        show (if R q ∧ R (core.num.U64.wrapping_add q 8#u64) then st.read_pair s q else fail .panic) = _
        rw [if_neg hq]
      rw [this] at hv; exact absurd hv fail_not_ok
  | wr q v k ih =>
    intro Wd T s a r h
    simp only [interp] at h
    obtain ⟨s', hv, hk⟩ := bok.mp h
    by_cases hq : W q
    · rw [guard_write hq] at hv
      simp only [Once]
      intro s'' hs''
      rw [hv] at hs''
      have e := ok_inj_ff hs''
      subst e
      exact ih hz _ _ _ a r hk
    · rw [guard_write_out hq] at hv; exact absurd hv fail_not_ok
  | zero q n k ih => exact absurd hz id
  | clr q n k ih => exact absurd hz id
  | ksb k ih =>
    intro Wd T s a r h
    simp only [interp] at h
    obtain ⟨v, hv, hk⟩ := bok.mp h
    have hv2 : st.ks_base s = ok v := hv
    simp only [Once]
    intro v' hv'
    rw [hv2] at hv'
    have e := ok_inj_ff hv'
    subst e
    exact ih _ (hz _) _ _ s a r hk
  | cpu k ih =>
    intro Wd T s a r h
    simp only [interp] at h
    obtain ⟨v, hv, hk⟩ := bok.mp h
    have hv2 : st.cur_cpu s = ok v := hv
    simp only [Once]
    intro v' hv'
    rw [hv2] at hv'
    have e := ok_inj_ff hv'
    subst e
    exact ih _ (hz _) _ _ s a r hk
  | masks k ih =>
    intro Wd T s a r h
    simp only [interp] at h
    obtain ⟨v, hv, hk⟩ := bok.mp h
    have hv2 : st.frame_masks s = ok v := hv
    simp only [Once]
    intro v' hv'
    rw [hv2] at hv'
    have e := ok_inj_ff hv'
    subst e
    exact ih _ (hz _) _ _ s a r hk
  | arch op k ih =>
    intro Wd T s a r h
    simp only [interp] at h
    obtain ⟨⟨v, a'⟩, hv, hk⟩ := bok.mp h
    simp only [Once]
    intro v' a'' hv'
    rw [hv] at hv'
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj_ff hv')
    subst e1
    subst e2
    exact ih _ (hz _) _ _ s _ r hk

end once


/-! ## Walking a tree (x86_64 `P2/OnceTree.lean`) -/

section
open Classical
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} {R User : U64 → Prop}

theorem racy_mono {Wd Wd' : Set U64} {q : U64} (hW : Wd ⊆ Wd') (h : E2E.Racy R User Wd' q) :
    E2E.Racy R User Wd q := by
  unfold E2E.Racy at *
  rintro ⟨h1, h2⟩
  exact h ⟨h1, h2.imp_right (fun x => hW x)⟩

theorem tch_mono {Wd Wd' T T' : Set U64} {q : U64} (hW : Wd ⊆ Wd') (hT : T' ⊆ T) :
    E2E.tch R User Wd' q T' ⊆ E2E.tch R User Wd q T := by
  by_cases h' : E2E.Racy R User Wd' q
  · have h := racy_mono hW h'
    have e1 : E2E.tch R User Wd' q T' = insert q T' := by unfold E2E.tch; exact if_pos h'
    have e2 : E2E.tch R User Wd q T = insert q T := by unfold E2E.tch; exact if_pos h
    rw [e1, e2]
    exact Set.insert_subset_insert hT
  · have e1 : E2E.tch R User Wd' q T' = T' := by unfold E2E.tch; exact if_neg h'
    rw [e1]
    exact hT.trans E2E.tch_sub

/-- **`Once` is monotone**: more written words, fewer touched words. -/
theorem once_mono {X : Type} (p : SProg X) : ∀ (Wd T Wd' T' : Set U64) (s : S) (a : A),
    Once st ar R User Wd T p s a → Wd ⊆ Wd' → T' ⊆ T → Once st ar R User Wd' T' p s a := by
  induction p with
  | ret x => intros; simp only [Once]
  | err e => intros; simp only [Once]
  | rd q k ih =>
    intro Wd T Wd' T' s a h hW hT
    simp only [Once] at h ⊢
    exact ⟨fun hr hq => h.1 (racy_mono hW hr) (hT hq),
      fun v hv => ih v _ _ _ _ s a (h.2 v hv) hW (tch_mono hW hT)⟩
  | rdp q k ih =>
    intro Wd T Wd' T' s a h hW hT
    simp only [Once] at h ⊢
    exact ⟨fun hr hq => h.1 (racy_mono hW hr) (hT hq),
      fun hr hq => h.2.1 (racy_mono hW hr) (tch_mono hW hT hq),
      fun v hv => ih v _ _ _ _ s a (h.2.2 v hv) hW (tch_mono hW (tch_mono hW hT))⟩
  | wr q v k ih =>
    intro Wd T Wd' T' s a h hW hT
    simp only [Once] at h ⊢
    intro s' hs'
    have h1 := h s' hs'
    by_cases hu : User q
    · simp only [if_pos hu] at h1 ⊢
      exact ih _ _ _ _ s' a h1 hW (Set.insert_subset_insert hT)
    · simp only [if_neg hu] at h1 ⊢
      exact ih _ _ _ _ s' a h1 (Set.insert_subset_insert hW) hT
  | zero q n k ih => intro Wd T Wd' T' s a h; simp only [Once] at h
  | clr q n k ih => intro Wd T Wd' T' s a h; simp only [Once] at h
  | ksb k ih =>
    intro Wd T Wd' T' s a h hW hT
    simp only [Once] at h ⊢
    exact fun v hv => ih v _ _ _ _ s a (h v hv) hW hT
  | cpu k ih =>
    intro Wd T Wd' T' s a h hW hT
    simp only [Once] at h ⊢
    exact fun v hv => ih v _ _ _ _ s a (h v hv) hW hT
  | masks k ih =>
    intro Wd T Wd' T' s a h hW hT
    simp only [Once] at h ⊢
    exact fun v hv => ih v _ _ _ _ s a (h v hv) hW hT
  | arch op k ih =>
    intro Wd T Wd' T' s a h hW hT
    simp only [Once] at h ⊢
    exact fun v a' hv => ih v _ _ _ _ s a' (h v a' hv) hW hT

/-- **A guarded prefix makes no racy read**: `Once` of `p.sbind f` from `Once` of `f` at `p`'s result (for every
larger `Wd`, the prefix's kernel writes). -/
theorem once_sbind_guard {X Y : Type} {R0 W0 : U64 → Prop} (hR0 : ∀ q, R0 q → R q ∧ ¬ User q)
    (hW0 : ∀ q, W0 q → ¬ User q) (p : SProg X) (hz : NoZero p) (f : X → SProg Y) :
    ∀ (Wd T : Set U64) (s : S) (a : A) (r : X × S × A), interp (guard st R0 W0) ar p s a = ok r →
      (∀ Wd', Wd ⊆ Wd' → Once st ar R User Wd' T (f r.1) r.2.1 r.2.2) →
      Once st ar R User Wd T (p.sbind f) s a := by
  induction p with
  | ret x =>
    intro Wd T s a r h hf
    rw [interp_ret'] at h
    have e := ok_inj_ff h
    subst e
    exact hf Wd subset_rfl
  | err e => intro Wd T s a r h; exact absurd h fail_not_ok
  | rd q k ih =>
    intro Wd T s a r h hf
    simp only [interp] at h
    obtain ⟨v, hv, hk⟩ := bok.mp h
    by_cases hq : R0 q
    · rw [guard_read hq] at hv
      have nr : ¬ E2E.Racy R User Wd q := fun hr =>
        hr ⟨(hR0 q hq).2, Or.inl (hR0 q hq).1⟩
      simp only [SProg.sbind, Once]
      refine ⟨fun hr => absurd hr nr, fun v' hv' => ?_⟩
      rw [hv] at hv'
      have e := ok_inj_ff hv'
      subst e
      have et : E2E.tch R User Wd q T = T := by unfold E2E.tch; exact if_neg nr
      rw [et]
      exact ih _ (hz _) Wd T s a r hk hf
    · rw [guard_read_out hq] at hv; exact absurd hv fail_not_ok
  | rdp q k ih =>
    intro Wd T s a r h hf
    simp only [interp] at h
    obtain ⟨v, hv, hk⟩ := bok.mp h
    by_cases hq : R0 q ∧ R0 (core.num.U64.wrapping_add q 8#u64)
    · rw [guard_read_pair hq.1 hq.2] at hv
      have nr1 : ¬ E2E.Racy R User Wd q := fun hr =>
        hr ⟨(hR0 q hq.1).2, Or.inl (hR0 q hq.1).1⟩
      have nr2 : ¬ E2E.Racy R User Wd (core.num.U64.wrapping_add q 8#u64) := fun hr =>
        hr ⟨(hR0 _ hq.2).2, Or.inl (hR0 _ hq.2).1⟩
      simp only [SProg.sbind, Once]
      have et1 : E2E.tch R User Wd q T = T := by unfold E2E.tch; exact if_neg nr1
      have et2 : E2E.tch R User Wd (core.num.U64.wrapping_add q 8#u64) T = T := by
        unfold E2E.tch; exact if_neg nr2
      refine ⟨fun hr => absurd hr nr1, fun hr => absurd hr nr2, fun v' hv' => ?_⟩
      rw [hv] at hv'
      have e := ok_inj_ff hv'
      subst e
      rw [et1, et2]
      exact ih _ (hz _) Wd T s a r hk hf
    · have : (PathObl.guard st R0 W0).read_pair s q = fail .panic := by
        show (if R0 q ∧ R0 (core.num.U64.wrapping_add q 8#u64) then st.read_pair s q else fail .panic) = _
        rw [if_neg hq]
      rw [this] at hv; exact absurd hv fail_not_ok
  | wr q v k ih =>
    intro Wd T s a r h hf
    simp only [interp] at h
    obtain ⟨s', hv, hk⟩ := bok.mp h
    by_cases hq : W0 q
    · rw [guard_write hq] at hv
      simp only [SProg.sbind, Once]
      intro s'' hs''
      rw [hv] at hs''
      have e := ok_inj_ff hs''
      subst e
      simp only [if_neg (hW0 q hq)]
      exact ih hz (insert q Wd) T s' a r hk
        (fun Wd' hW' => hf Wd' ((Set.subset_insert _ _).trans hW'))
    · rw [guard_write_out hq] at hv; exact absurd hv fail_not_ok
  | zero q n k ih => exact absurd hz id
  | clr q n k ih => exact absurd hz id
  | ksb k ih =>
    intro Wd T s a r h hf
    simp only [interp] at h
    obtain ⟨v, hv, hk⟩ := bok.mp h
    have hv2 : st.ks_base s = ok v := hv
    simp only [SProg.sbind, Once]
    intro v' hv'
    rw [hv2] at hv'
    have e := ok_inj_ff hv'
    subst e
    exact ih _ (hz _) Wd T s a r hk hf
  | cpu k ih =>
    intro Wd T s a r h hf
    simp only [interp] at h
    obtain ⟨v, hv, hk⟩ := bok.mp h
    have hv2 : st.cur_cpu s = ok v := hv
    simp only [SProg.sbind, Once]
    intro v' hv'
    rw [hv2] at hv'
    have e := ok_inj_ff hv'
    subst e
    exact ih _ (hz _) Wd T s a r hk hf
  | masks k ih =>
    intro Wd T s a r h hf
    simp only [interp] at h
    obtain ⟨v, hv, hk⟩ := bok.mp h
    have hv2 : st.frame_masks s = ok v := hv
    simp only [SProg.sbind, Once]
    intro v' hv'
    rw [hv2] at hv'
    have e := ok_inj_ff hv'
    subst e
    exact ih _ (hz _) Wd T s a r hk hf
  | arch op k ih =>
    intro Wd T s a r h hf
    simp only [interp] at h
    obtain ⟨⟨v, a'⟩, hv, hk⟩ := bok.mp h
    simp only [SProg.sbind, Once]
    intro v' a'' hv'
    rw [hv] at hv'
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj_ff hv')
    subst e1
    subst e2
    exact ih _ (hz _) Wd T s _ r hk hf

theorem SProg.sbind_ret {X : Type} (p : SProg X) : p.sbind SProg.ret = p := by
  induction p with
  | ret x => rfl
  | err e => rfl
  | rd q k ih => simp only [SProg.sbind, ih]
  | rdp q k ih => simp only [SProg.sbind, ih]
  | wr q v k ih => simp only [SProg.sbind, ih]
  | zero q n k ih => simp only [SProg.sbind, ih]
  | clr q n k ih => simp only [SProg.sbind, ih]
  | ksb k ih => simp only [SProg.sbind, ih]
  | cpu k ih => simp only [SProg.sbind, ih]
  | masks k ih => simp only [SProg.sbind, ih]
  | arch op k ih => simp only [SProg.sbind, ih]

/-- **A guarded run is `Once`** for any `R` holding the guard's read set (`once_of_guardG` with `R0 ⊆ R`). -/
theorem once_of_guardR {X : Type} {R0 W0 : U64 → Prop} (hR0 : ∀ q, R0 q → R q ∧ ¬ User q)
    (hW0 : ∀ q, W0 q → ¬ User q) (p : SProg X) (hz : NoZero p) (Wd T : Set U64) (s : S) (a : A)
    (r : X × S × A) (h : interp (guard st R0 W0) ar p s a = ok r) : Once st ar R User Wd T p s a := by
  have := once_sbind_guard (st := st) (User := User) hR0 hW0 p hz SProg.ret Wd T s a r h
    (fun _ _ => by simp only [Once])
  rwa [SProg.sbind_ret] at this

/-- **A first read, then a guarded run**: reading a word not touched before, then running on
`guard st R0 W0` (`R0` inside `R`, `R0` / `W0` without user words), is `Once`. -/
theorem once_rd_first {X : Type} {R0 W0 : U64 → Prop} (hR0 : ∀ q, R0 q → R q ∧ ¬ User q)
    (hW0 : ∀ q, W0 q → ¬ User q)
    (q : U64) (k : U64 → SProg X) (hz : ∀ v, NoZero (k v)) (Wd T : Set U64) (s : S) (a : A)
    (hq : q ∉ T) (hk : ∀ v, st.read s q = ok v → ∃ r, interp (guard st R0 W0) ar (k v) s a = ok r) :
    Once st ar R User Wd T (SProg.rd q k) s a := by
  simp only [Once]
  refine ⟨fun _ => hq, fun v hv => ?_⟩
  obtain ⟨r, hr⟩ := hk v hv
  exact once_of_guardR hR0 hW0 _ (hz v) _ _ s a r hr

theorem SProg.sbind_assoc {X Y Z : Type} (p : SProg X) (f : X → SProg Y) (g : Y → SProg Z) :
    (p.sbind f).sbind g = p.sbind (fun x => (f x).sbind g) := by
  induction p with
  | ret x => rfl
  | err e => rfl
  | rd q k ih => simp only [SProg.sbind, ih]
  | rdp q k ih => simp only [SProg.sbind, ih]
  | wr q v k ih => simp only [SProg.sbind, ih]
  | zero q n k ih => simp only [SProg.sbind, ih]
  | clr q n k ih => simp only [SProg.sbind, ih]
  | ksb k ih => simp only [SProg.sbind, ih]
  | cpu k ih => simp only [SProg.sbind, ih]
  | masks k ih => simp only [SProg.sbind, ih]
  | arch op k ih => simp only [SProg.sbind, ih]

/-- A pure step's run does not depend on the store. -/
theorem interp_liftR_store {X : Type} (m1 m2 : machine.Store S) (r : Result X) (s : S) (a : A) :
    interp m1 ar (SProg.liftR r) s a = interp m2 ar (SProg.liftR r) s a := by
  unfold SProg.liftR
  split_ifs <;> simp only [interp_ret', interp_err']

/-- **One step of a walk**: a guarded first part (its run on `st` is its run on the guard), then the rest. -/
theorem once_step {X Y : Type} {R0 W0 : U64 → Prop} (hR0 : ∀ q, R0 q → R q ∧ ¬ User q)
    (hW0 : ∀ q, W0 q → ¬ User q) {q : SProg X} (hz : NoZero q) {f : X → SProg Y} {Wd T : Set U64}
    {s : S} {a : A} {r' : Y × S × A} (h : interp st ar (q.sbind f) s a = ok r')
    (hg : ∀ r, interp st ar q s a = ok r → interp (guard st R0 W0) ar q s a = ok r)
    (hk : ∀ r, interp st ar q s a = ok r → interp st ar (f r.1) r.2.1 r.2.2 = ok r' →
      ∀ Wd', Wd ⊆ Wd' → Once st ar R User Wd' T (f r.1) r.2.1 r.2.2) :
    Once st ar R User Wd T (q.sbind f) s a := by
  rw [interp_sbind] at h
  obtain ⟨r, h1, h2⟩ := bind_eq_ok' h
  exact once_sbind_guard hR0 hW0 q hz f Wd T s a r (hg r h1) (hk r h1 h2)

end


section ro
open Classical
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A} {R User : U64 → Prop}

/-- **A run whose accesses lie in a user-free `R` is `Once`** (any written set `W`). -/
theorem once_of_within {X : Type} {W : U64 → Prop} (hU : ∀ q, R q → ¬ User q) (p : SProg X) (hz : NoZero p)
    (Wd T : Set U64) (s : S) (a : A) (r : X × S × A) (hW : Within st ar R W p s a)
    (h : interp st ar p s a = ok r) : Once st ar R User Wd T p s a :=
  once_of_guardG (W := W) hU p hz Wd T s a r (interp_guard_of p hz s a r hW h)

theorem bind_shape {T U : Type} {m : Result T} {g : T → U} {y : U} (h : (m >>= fun r => ok (g r)) = ok y) :
    ∃ v, m = ok v ∧ g v = y := by
  obtain ⟨v, hv, e⟩ := bind_eq_ok' h
  exact ⟨v, hv, ok_inj_ff e⟩

theorem interp_liftR_ok {X : Type} {m : machine.Store S} {e : Result X} {s : S} {a : A} {r : X × S × A}
    (h : interp m ar (SProg.liftR e) s a = ok r) : e = ok r.1 ∧ r.2.1 = s ∧ r.2.2 = a := by
  unfold SProg.liftR at h
  split_ifs at h with h1 h2
  · rw [interp_ret'] at h
    have e := ok_inj_ff h
    subst e
    exact ⟨h1.choose_spec, rfl, rfl⟩
  · rw [interp_err'] at h; exact absurd h fail_not_ok
  · rw [interp_err'] at h; exact absurd h fail_not_ok

/-- **One walk step over a read-only callee** `F` (its tree `q`, `R.<f>_eq`, and the guard equation at `s`):
the continuation is walked at the same state, at the value `F st` answers. -/
theorem once_ro {X Y : Type} {R0 W0 : U64 → Prop} (hR0 : ∀ q, R0 q → R q ∧ ¬ User q)
    (hW0 : ∀ q, W0 q → ¬ User q) {q : SProg X} {F : machine.Store S → Result X} {s : S} {a : A}
    (hq : ∀ m : machine.Store S, interp m ar q s a = (F m >>= fun v => ok (v, s, a))) (hz : NoZero q)
    (hgF : F (guard st R0 W0) = F st) {f : X → SProg Y} {Wd T : Set U64} {r' : Y × S × A}
    (h : interp st ar (q.sbind f) s a = ok r')
    (hk : ∀ v, F st = ok v → interp st ar (f v) s a = ok r' →
      ∀ Wd', Wd ⊆ Wd' → Once st ar R User Wd' T (f v) s a) :
    Once st ar R User Wd T (q.sbind f) s a := by
  refine once_step hR0 hW0 hz h (fun r h1 => by rw [hq] at h1 ⊢; rw [hgF]; exact h1) (fun r h1 h2 => ?_)
  rw [hq] at h1
  obtain ⟨v, hv, rfl⟩ := bind_shape h1
  exact hk v hv h2

end ro

end Fl4ProofsA64.P2.PathObl
