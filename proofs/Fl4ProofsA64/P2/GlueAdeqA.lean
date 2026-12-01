/-
# P2 (sync, gen 1): **adequacy of `tr` on AArch64** — the deterministic sequential run of a translated body is the
store run of the path's `F` (gap G1, ported from `Fl4Proofs/P2/GlueAdeq.lean`)

The AArch64 twin of x86_64's G1 (`Fl4Proofs/P2/GlueAdeq.lean`, P2 line glue gen 3), over `Fl4ProofsA64.P2.E2E`'s
`tr` / `LocalPath`, which are the x86_64 text re-checked over `Fl4CoreA64` (`port.py`). The proofs below are the
x86_64 proofs with the renaming only.

* `Serial.RunD` (the deterministic run: every read returns the current memory's value), `RunD.run`, `RunD.det`:
  shared with x86_64, from **`Fl4P2Base/SerialD.lean`** (architecture-independent: stated over `Serial.Prog`).
* **`E2E.runD_tr`**: if the tree `p` runs on the store from `s` to `r` (`interp … = ok r`) with aligned accesses and
  `Once`, and `m` agrees with `s` on aligned words (user words: those not yet written), then `tr … p` has a
  deterministic run from `m` to an `m'` that is `r`'s memory on aligned kernel words and `m` elsewhere.
* **`E2E.LocalPath.body_runD`** / **`E2E.LocalPath.runD_result`** / **`E2E.LocalPath.body_run`**: for a local path
  `P` from a `Pre` state `σ`, the body `P.body σ a` has a deterministic run from any `m` agreeing with `σ` on aligned
  words, and every deterministic run of it from such an `m` ends in `F`'s result on aligned kernel words. Only the
  fields every `LocalPath` already carries are used (`isProg`, `obl`, `side`, `once`, `total`, `masks`).

What G1 does **not** give (as on x86_64): the Serial history records an arbitrary `Run` of the logged program
(`LocInv.sim` is existential over the speculative values), and a completed body is replayed from the prefix memory
at completion, not at start (G3). `handoff/p2sync.md` (gen 1) proposes the history extension that uses this file.

Not ported: x86_64's `Serial.veq_revert`. It is about `VEq`, which lives in x86_64's `Fl4Proofs/P2/SerialH.lean`
(not in `Fl4P2Base`); AArch64 has no `SerialH` / `VEq` and so no user for it.

No premise: no [J], [P] or [W]. No existing statement changed.
-/
import Fl4P2Base.SerialD
import Fl4ProofsA64.P2.E2E
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2E
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.PathObl
open Fl4Proofs.P2.Serial (Owner ClsOwner Prog RunD)

noncomputable section
open Classical

section adeq
variable {S A X : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}
  {R User : U64 → Prop} {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64} {c kb : U64} {mk : U64 × U64}

theorem runD_rdN {Wd : Set U64} {q : U64} {k : U64 → SP} {m m' : U64 → U64}
    (h : RunD (k (m q)) m m') : RunD (rdN R User cls ko c Wd q k) m m' := by
  unfold rdN
  split_ifs <;> first | exact .rd h | exact .rds h | exact .rdc rfl h

/-- **Adequacy of `tr`** (module docstring): the store run of the tree `p` is the deterministic sequential run of
its translation, on aligned kernel words. -/
theorem runD_tr (hmk : MasksWr st) (p : SProg X) :
    ∀ (s : S) (a : A) (Wd T : Set U64) (m : U64 → U64) (r : X × S × A),
      interp st ar p s a = ok r →
      Within st ar (fun b => Aligned b) (fun b => Aligned b) p s a →
      Once st ar R User Wd T p s a →
      st.frame_masks s = ok mk → L.ksb s = kb → L.cpu s = c →
      (∀ y, Aligned y → (¬ User y ∨ y ∉ T) → m y = L.mem s y) →
      ∃ m', RunD (tr R User cls ko c kb mk ar p Wd a) m m' ∧
        (∀ y, Aligned y → ¬ User y → m' y = L.mem r.2.1 y) ∧
        (∀ y, ¬ (Aligned y ∧ ¬ User y) → m' y = m y) := by
  induction p with
  | ret x =>
    intro s a Wd T m r h _ _ _ _ _ hK
    simp only [interp] at h
    obtain rfl := Result.ok_injective h
    refine ⟨m, ?_, fun y hy hu => hK y hy (Or.inl hu), fun _ _ => rfl⟩
    simp only [tr]; exact .done m
  | err e =>
    intro s a Wd T m r h
    simp only [interp] at h
    exact absurd h fail_not_ok
  | zero q n k ih =>
    intro s a Wd T m r _ _ hN
    simp only [Once] at hN
  | clr q n k ih =>
    intro s a Wd T m r _ _ hN
    simp only [Once] at hN
  | rd q k ih =>
    intro s a Wd T m r h hW hN hm hk hc hK
    simp only [interp] at h
    obtain ⟨v, hv, hk'⟩ := bok.mp h
    simp only [Within] at hW
    simp only [Once] at hN
    obtain ⟨hal, hW⟩ := hW
    obtain ⟨ho, hN⟩ := hN
    have ev : v = L.mem s q := Result.ok_injective (hv.symm.trans (L.read_eq s q))
    subst ev
    have hu : ¬ User q ∨ q ∉ T := by
      by_cases hu : User q
      · exact Or.inr (ho fun h => h.1 hu)
      · exact Or.inl hu
    have e : m q = L.mem s q := hK q hal hu
    obtain ⟨m', h1, h2, h3⟩ := ih (L.mem s q) s a Wd _ m r hk' (hW _ hv) (hN _ hv) hm hk hc
      (fun y hy hyu => hK y hy (hyu.imp_right fun h hT => h (tch_sub hT)))
    refine ⟨m', ?_, h2, h3⟩
    simp only [tr]
    have h1' : RunD (tr R User cls ko c kb mk ar (k (m q)) Wd a) m m' := by rw [e]; exact h1
    exact runD_rdN h1'
  | rdp q k ih =>
    intro s a Wd T m r h hW hN hm hk hc hK
    simp only [interp] at h
    obtain ⟨v, hv, hk'⟩ := bok.mp h
    simp only [Within] at hW
    simp only [Once] at hN
    simp only [tr]
    have hrp := L.read_pair_eq s q
    generalize core.num.U64.wrapping_add q 8#u64 = q8 at *
    obtain ⟨hal, hal8, hW⟩ := hW
    obtain ⟨ho, ho8, hN⟩ := hN
    have ev : v = (L.mem s q, L.mem s q8) := Result.ok_injective (hv.symm.trans hrp)
    subst ev
    have hu : ¬ User q ∨ q ∉ T := by
      by_cases hu : User q
      · exact Or.inr (ho fun h => h.1 hu)
      · exact Or.inl hu
    have hu8 : ¬ User q8 ∨ q8 ∉ T := by
      by_cases hu : User q8
      · exact Or.inr fun h => ho8 (fun h => h.1 hu) (tch_sub h)
      · exact Or.inl hu
    have e : m q = L.mem s q := hK q hal hu
    have e8 : m q8 = L.mem s q8 := hK q8 hal8 hu8
    obtain ⟨m', h1, h2, h3⟩ := ih _ s a Wd _ m r hk' (hW _ hv) (hN _ hv) hm hk hc
      (fun y hy hyu => hK y hy (hyu.imp_right fun h hT => h (tch_sub (tch_sub hT))))
    refine ⟨m', ?_, h2, h3⟩
    have h1' : RunD (tr R User cls ko c kb mk ar (k (m q, m q8)) Wd a) m m' := by rw [e, e8]; exact h1
    exact runD_rdN (runD_rdN h1')
  | wr q v k ih =>
    intro s a Wd T m r h hW hN hm hk hc hK
    simp only [interp] at h
    obtain ⟨s', hv, hk'⟩ := bok.mp h
    simp only [Within] at hW
    simp only [Once] at hN
    obtain ⟨hal, hW⟩ := hW
    have es : s' = L.wr s q v := Result.ok_injective (hv.symm.trans (L.write_eq s q v))
    subst es
    have hm' : st.frame_masks (L.wr s q v) = ok mk := by rw [hmk]; exact hm
    have hk2 : L.ksb (L.wr s q v) = kb := by rw [L.ksb_wr]; exact hk
    have hc2 : L.cpu (L.wr s q v) = c := by rw [L.cpu_wr]; exact hc
    have hN := hN _ hv
    by_cases hu : User q
    · simp only [if_pos hu] at hN
      have hK' : ∀ y, Aligned y → (¬ User y ∨ y ∉ insert q T) → m y = L.mem (L.wr s q v) y := by
        intro y hy hyu
        have hne : q ≠ y := by
          rintro rfl
          rcases hyu with h | h
          · exact h hu
          · exact h (Set.mem_insert _ _)
        rw [L.mem_wr s q v y hal hy, if_neg hne]
        exact hK y hy (hyu.imp_right fun h hT => h (Set.mem_insert_of_mem _ hT))
      obtain ⟨m', h1, h2, h3⟩ := ih _ a Wd _ m r hk' (hW _ hv) hN hm' hk2 hc2 hK'
      refine ⟨m', ?_, h2, h3⟩
      simp only [tr, if_pos hu]; exact h1
    · simp only [if_neg hu] at hN
      have hK' : ∀ y, Aligned y → (¬ User y ∨ y ∉ T) →
          Function.update m q v y = L.mem (L.wr s q v) y := by
        intro y hy hyu
        rw [L.mem_wr s q v y hal hy]
        by_cases hne : q = y
        · subst hne; rw [if_pos rfl, Function.update_self]
        · rw [if_neg hne, Function.update_of_ne (Ne.symm hne)]; exact hK y hy hyu
      obtain ⟨m', h1, h2, h3⟩ := ih _ a _ T (Function.update m q v) r hk' (hW _ hv) hN hm' hk2 hc2 hK'
      refine ⟨m', ?_, h2, fun y hy => ?_⟩
      · simp only [tr, if_neg hu]; exact .wr h1
      · rw [h3 y hy, Function.update_of_ne]
        rintro rfl; exact hy ⟨hal, hu⟩
  | ksb k ih =>
    intro s a Wd T m r h hW hN hm hk hc hK
    simp only [interp] at h
    obtain ⟨v, hv, hk'⟩ := bok.mp h
    simp only [Within] at hW
    simp only [Once] at hN
    have ev : v = kb := Result.ok_injective (hv.symm.trans (by rw [← hk]; exact L.ks_base_eq s))
    subst ev
    simp only [tr]
    exact ih _ s a Wd T m r hk' (hW _ hv) (hN _ hv) hm hk hc hK
  | cpu k ih =>
    intro s a Wd T m r h hW hN hm hk hc hK
    simp only [interp] at h
    obtain ⟨v, hv, hk'⟩ := bok.mp h
    simp only [Within] at hW
    simp only [Once] at hN
    have ev : v = c := Result.ok_injective (hv.symm.trans (by rw [← hc]; exact L.cur_cpu_eq s))
    subst ev
    simp only [tr]
    exact ih _ s a Wd T m r hk' (hW _ hv) (hN _ hv) hm hk hc hK
  | masks k ih =>
    intro s a Wd T m r h hW hN hm hk hc hK
    simp only [interp] at h
    obtain ⟨v, hv, hk'⟩ := bok.mp h
    simp only [Within] at hW
    simp only [Once] at hN
    have ev : v = mk := Result.ok_injective (hv.symm.trans hm)
    subst ev
    simp only [tr]
    exact ih _ s a Wd T m r hk' (hW _ hv) (hN _ hv) hm hk hc hK
  | arch op k ih =>
    intro s a Wd T m r h hW hN hm hk hc hK
    simp only [interp] at h
    obtain ⟨⟨b, a'⟩, hv, hk'⟩ := bok.mp h
    simp only [Within] at hW
    simp only [Once] at hN
    have hca : ∃ r, callArch ar op a = ok r := ⟨_, hv⟩
    have e2 : hca.choose = (b, a') := Result.ok_injective (hca.choose_spec.symm.trans hv)
    simp only [tr, dif_pos hca]
    rw [e2]
    exact ih b s a' Wd T m r hk' (hW _ _ hv) (hN _ _ hv) hm hk hc hK

end adeq

section path
variable {own : (U64 → U64) → U64 → Owner U64 U64} {cls : U64 → U64 → U64}
  {ko : U64 → ClsOwner U64} {User : U64 → Prop}

/-- **A started body's deterministic run is its store run** (module docstring): from a `Pre` state `σ`, a run of `F`
(accepted or declined) to `r`, and any `m` agreeing with `σ` on aligned words. -/
theorem LocalPath.body_runD (P : LocalPath own cls ko User) {σ : P.S} {a : P.A} {r : P.X × P.S × P.A}
    (hpre : P.Pre σ) (h : P.F P.ar P.st σ a = ok r) {m : U64 → U64}
    (hm : ∀ y, Aligned y → m y = P.L.mem σ y) :
    ∃ m', RunD (P.body σ a) m m' ∧ (∀ y, Aligned y → ¬ User y → m' y = P.L.mem r.2.1 y) ∧
      (∀ y, ¬ (Aligned y ∧ ¬ User y) → m' y = m y) := by
  letI := P.L
  have gu : AltOf P.st P.Pre P.RS cls ko User σ := AltOf.pre hpre
  have hI : interp P.st P.ar P.p σ a = ok r := by
    rw [← P.isProg _ (Narrow.self _) σ gu a]; exact h
  have hA := P.side.read_aligned σ σ a r hpre (Alt.refl σ) h
  rw [P.isProg _ (Narrow.guard _ _ _) σ gu a] at hA
  have hA := (interp_guard P.p σ a r hA).2
  have hWr : Within P.st P.ar (fun _ => True) (fun b => Aligned b) P.p σ a := by
    by_cases hacc : P.Acc r.1
    · exact Within.mono (fun _ _ => trivial) (fun b hb => P.obl.aligned σ b hpre (Or.inl hb)) P.p σ a
        (P.obl.within P.isProg hpre gu h hacc)
    · exact Within.mono (fun _ _ => trivial) (fun b hb => P.obl.aligned σ b hpre (Or.inr hb)) P.p σ a
        (P.obl.within_dec P.isProg hpre gu h hacc)
  have hW := Within.mono (fun b hb => hb.1) (fun b hb => hb.2) P.p σ a (within_and P.p σ a hA hWr)
  have hO := P.once σ σ a r hpre (Alt.refl σ) hI
  exact runD_tr P.masks P.p σ a ∅ ∅ m r hI hW hO (masksOf_eq P.st σ) rfl rfl (fun y hy _ => hm y hy)

/-- **Every deterministic run of a started body ends in `F`'s result** on aligned kernel words (G1, module
docstring). -/
theorem LocalPath.runD_result (P : LocalPath own cls ko User) {σ : P.S} {a : P.A} {r : P.X × P.S × P.A}
    (hpre : P.Pre σ) (h : P.F P.ar P.st σ a = ok r) {m m' : U64 → U64}
    (hm : ∀ y, Aligned y → m y = P.L.mem σ y) (hr : RunD (P.body σ a) m m') :
    ∀ y, Aligned y → ¬ User y → m' y = P.L.mem r.2.1 y := by
  obtain ⟨m'', h1, h2, -⟩ := P.body_runD hpre h hm
  rw [hr.det h1]; exact h2

/-- **A started body has a run from `σ`'s memory ending in `F`'s result** (G1 with `Run`; the total body runs). -/
theorem LocalPath.body_run (P : LocalPath own cls ko User) {σ : P.S} {a : P.A} (hpre : P.Pre σ)
    {m : U64 → U64} (hm : ∀ y, Aligned y → m y = P.L.mem σ y) :
    ∃ r, P.F P.ar P.st σ a = ok r ∧ ∃ m', Fl4Proofs.P2.Serial.Run (P.body σ a) m m' ∧
      ∀ y, Aligned y → ¬ User y → m' y = P.L.mem r.2.1 y := by
  obtain ⟨r, h⟩ := P.total σ a
  obtain ⟨m', h1, h2, -⟩ := P.body_runD hpre h hm
  exact ⟨r, h, m', h1.run, h2⟩

end path

end
end Fl4ProofsA64.P2.E2E
