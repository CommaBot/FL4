/-
# P2 (sync, gen 2): **G1 from alternative states** on AArch64 — the replay record's start premise and the
accepted / declined write split (DESIGN §9 item 4, Half 1 (b))

`Fl4P2Base/SerialR.lean` records, for each started local path, one deterministic run (`RunD`) of its body from an
admissible memory `ν` (`AdmR`: the start memory on every word the core may read, its class on class-tracked words;
on the other words, what the path's speculative reads returned). This module ties such a run to the extracted body
`F` (`E2E.LocalPath`):

* **`rep_tr`** (the induction, the twin of `GlueAdeqA.runD_tr` with agreement only on the words the run reads): if
  the tree `p` runs on the store from `s` to `r` with aligned accesses, reads in `Rr`, writes in `Wr` and `Once`, and
  `ν` agrees with `s` on the words the deterministic run of `tr … p` from `ν` reads in `Rr`, then that run reads once
  (`OnceD`), writes only in `Wr` (`WrIn`), and ends in `r`'s memory on every aligned kernel word where `ν` and `s`
  agree (in particular on every word it writes).
* **`LocalPath.rep`**: for a `Pre` state `σ`, the model memory `μ` agreeing with `σ` on aligned kernel words, and
  every `ν` admissible for `μ` (`SafeCert.Adm` with no pins), the body `P.body σ a` reads once along its
  deterministic run from `ν`, and there is a store state `σ'` of the path (`AltOf`) with `F σ' = ok r` such that
  the run from `ν` ends in `r`'s memory where `ν` and `σ'` agree, and either
  - **accepted**: `Acc r.1`, `σ'` is a `Pre` state equal to `μ` on aligned kernel words (`σ` with the user words the
    run reads written), and every write is in `WS σ`; or
  - **declined**: `¬ Acc r.1` (`σ'` an `Alt` state of such a `Pre` state, holding `ν` on the words read), and every
    write is in `DS σ`.
  The state is built as `E2E.body_safe`'s certificates are: the user words the run reads are written into `σ`
  (`PathSide.user_free` keeps `Pre` and the sets), then, if that run declines, the kernel words (an `Alt` state;
  `PathObl.dec_alt`).
* **`LocalPath.startOnce`**: a body the glue starts (`StartAt`), in a `Serial` state whose ghost maps are the path's,
  satisfies `SerialR.StartOnce`'s read-once premise from every `AdmR` memory (`admR_iff`).

Only `LocalPath`'s existing fields (`isProg`, `obl`, `side`, `once`, `total`, `masks`) and `OwnDep` (a hypothesis,
proved for `OwnMap.own` by `E2E.ownDep`) are used. No premise: no [J], [P] or [W]. No existing statement changed.
-/
import Fl4P2Base.SerialR
import Fl4ProofsA64.P2.GlueAdeqA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2E
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.PathObl
open Fl4Proofs.P2.Serial (Owner ClsOwner Prog RunD OnceD WrIn Adm AdmR Cfg admR_iff onceD_done onceD_rd
  onceD_rds onceD_rdc onceD_wr wrIn_done wrIn_wr)

noncomputable section
open Classical

section rep
variable {S A X : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}
  {R User : U64 → Prop} {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64} {c kb : U64} {mk : U64 × U64}

theorem runD_rdN_inv {Wd : Set U64} {q : U64} {k : U64 → SP} {m m' : U64 → U64}
    (h : RunD (rdN R User cls ko c Wd q k) m m') : RunD (k (m q)) m m' := by
  unfold rdN at h
  split_ifs at h <;> cases h <;> assumption

theorem wrIn_rdN {Q : U64 → Prop} {Wd : Set U64} {q : U64} {k : U64 → SP} {ν : U64 → U64}
    (h : WrIn Q (k (ν q)) ν) : WrIn Q (rdN R User cls ko c Wd q k) ν := by
  unfold rdN; split_ifs <;> exact h

theorem onceD_rdN {Wd T P : Set U64} {q : U64} {k : U64 → SP} {ν : U64 → U64}
    (hPT : P ⊆ T) (ho : Racy R User Wd q → q ∉ T)
    (hk : ∀ P', P' ⊆ tch R User Wd q T → OnceD P' (k (ν q)) ν) :
    OnceD P (rdN R User cls ko c Wd q k) ν := by
  by_cases hr : Racy R User Wd q
  · have hsub : insert q P ⊆ tch R User Wd q T := by
      unfold tch; rw [if_pos hr]; exact Set.insert_subset_insert hPT
    have hq : q ∉ P := fun h => ho hr (hPT h)
    unfold rdN
    rw [if_neg (not_not.mpr hr)]
    split_ifs
    · exact onceD_rdc.mpr ⟨hq, rfl, hk _ hsub⟩
    · exact onceD_rds.mpr ⟨hq, hk _ hsub⟩
  · unfold rdN; rw [if_pos hr]
    exact onceD_rd.mpr (hk P (hPT.trans tch_sub))

/-- A racy read's word is a kernel word or not yet in `T`. -/
theorem nuT {Wd T : Set U64} {q : U64} (ho : Racy R User Wd q → q ∉ T) : ¬ User q ∨ q ∉ T := by
  by_cases hu : User q
  · exact Or.inr (ho fun h => h.1 hu)
  · exact Or.inl hu

/-- **The deterministic run of a translated tree from `ν` follows its store run** (module docstring). -/
theorem rep_tr (hmk : MasksWr st) {Rr Wr : U64 → Prop} (hWr : ∀ x, Wr x → Aligned x) (p : SProg X) :
    ∀ (s : S) (a : A) (Wd T P : Set U64) (ν : U64 → U64) (r : X × S × A),
      interp st ar p s a = ok r → Within st ar (fun b => Aligned b ∧ Rr b) Wr p s a →
      Once st ar R User Wd T p s a →
      st.frame_masks s = ok mk → L.ksb s = kb → L.cpu s = c → P ⊆ T →
      (∀ y ∈ reads (tr R User cls ko c kb mk ar p Wd a) ν, Aligned y → Rr y →
        (¬ User y ∨ y ∉ T) → L.mem s y = ν y) →
      OnceD P (tr R User cls ko c kb mk ar p Wd a) ν ∧ WrIn Wr (tr R User cls ko c kb mk ar p Wd a) ν ∧
        ∀ m', RunD (tr R User cls ko c kb mk ar p Wd a) ν m' →
          ∀ y, Aligned y → ¬ User y → ν y = L.mem s y → m' y = L.mem r.2.1 y := by
  induction p with
  | ret x =>
    intro s a Wd T P ν r h _ _ _ _ _ _ _
    simp only [interp] at h
    obtain rfl := Result.ok_injective h
    simp only [tr]
    refine ⟨onceD_done, wrIn_done, fun m' hm y _ _ hy => ?_⟩
    cases hm; exact hy
  | err e =>
    intro s a Wd T P ν r h
    simp only [interp] at h
    exact absurd h fail_not_ok
  | zero q n k ih =>
    intro s a Wd T P ν r _ _ hN
    simp only [Once] at hN
  | clr q n k ih =>
    intro s a Wd T P ν r _ _ hN
    simp only [Once] at hN
  | rd q k ih =>
    intro s a Wd T P ν r h hW hN hm hk hc hPT hν
    simp only [interp] at h
    obtain ⟨v, hv, hk'⟩ := bok.mp h
    simp only [Within] at hW
    simp only [Once] at hN
    simp only [tr] at hν ⊢
    rw [reads_rdN] at hν
    obtain ⟨⟨hal, hr⟩, hW⟩ := hW
    obtain ⟨ho, hN⟩ := hN
    have e : L.mem s q = ν q := hν q (List.mem_cons_self ..) hal hr (nuT ho)
    have ev : v = ν q := Result.ok_injective (hv.symm.trans (by rw [← e]; exact L.read_eq s q))
    subst ev
    have IH := fun P' (hP' : P' ⊆ tch R User Wd q T) =>
      ih (ν q) s a Wd _ P' ν r hk' (hW _ hv) (hN _ hv) hm hk hc hP'
        (fun y hy hya hyr hyu => hν y (List.mem_cons_of_mem _ hy) hya hyr
          (hyu.imp_right fun h hT => h (tch_sub hT)))
    have hP1 : P ⊆ tch R User Wd q T := hPT.trans tch_sub
    exact ⟨onceD_rdN hPT ho fun P' hP' => (IH P' hP').1, wrIn_rdN (IH P hP1).2.1,
      fun m' hm' => (IH P hP1).2.2 m' (runD_rdN_inv hm')⟩
  | rdp q k ih =>
    intro s a Wd T P ν r h hW hN hm hk hc hPT hν
    simp only [interp] at h
    obtain ⟨v, hv, hk'⟩ := bok.mp h
    simp only [Within] at hW
    simp only [Once] at hN
    simp only [tr] at hν ⊢
    rw [reads_rdN, reads_rdN] at hν
    have hrp := L.read_pair_eq s q
    generalize core.num.U64.wrapping_add q 8#u64 = q8 at *
    obtain ⟨⟨hal, hr⟩, ⟨hal8, hr8⟩, hW⟩ := hW
    obtain ⟨ho, ho8, hN⟩ := hN
    have e : L.mem s q = ν q := hν q (List.mem_cons_self ..) hal hr (nuT ho)
    have e8 : L.mem s q8 = ν q8 := hν q8 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hal8 hr8
      ((nuT ho8).imp_right fun h hT => h (tch_sub hT))
    have ev : v = (ν q, ν q8) := Result.ok_injective (hv.symm.trans (by rw [hrp, e, e8]))
    subst ev
    have IH := fun P'' (hP'' : P'' ⊆ tch R User Wd q8 (tch R User Wd q T)) =>
      ih (ν q, ν q8) s a Wd _ P'' ν r hk' (hW _ hv) (hN _ hv) hm hk hc hP''
        (fun y hy hya hyr hyu => hν y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)) hya hyr
          (hyu.imp_right fun h hT => h (tch_sub (tch_sub hT))))
    have hP2 : P ⊆ tch R User Wd q8 (tch R User Wd q T) := hPT.trans (tch_sub.trans tch_sub)
    exact ⟨onceD_rdN hPT ho fun P' hP' => onceD_rdN hP' ho8 fun P'' hP'' => (IH P'' hP'').1,
      wrIn_rdN (wrIn_rdN (IH P hP2).2.1),
      fun m' hm' => (IH P hP2).2.2 m' (runD_rdN_inv (runD_rdN_inv hm'))⟩
  | wr q v k ih =>
    intro s a Wd T P ν r h hW hN hm hk hc hPT hν
    simp only [interp] at h
    obtain ⟨s', hv, hk'⟩ := bok.mp h
    simp only [Within] at hW
    simp only [Once] at hN
    obtain ⟨hWq, hW⟩ := hW
    have es : s' = L.wr s q v := Result.ok_injective (hv.symm.trans (L.write_eq s q v))
    subst es
    have hal := hWr q hWq
    have hm' : st.frame_masks (L.wr s q v) = ok mk := by rw [hmk]; exact hm
    have hk2 : L.ksb (L.wr s q v) = kb := by rw [L.ksb_wr]; exact hk
    have hc2 : L.cpu (L.wr s q v) = c := by rw [L.cpu_wr]; exact hc
    have hN := hN _ hv
    by_cases hu : User q
    · simp only [if_pos hu] at hN
      simp only [tr, if_pos hu] at hν ⊢
      have hν' : ∀ y ∈ reads (tr R User cls ko c kb mk ar k Wd a) ν, Aligned y → Rr y →
          (¬ User y ∨ y ∉ insert q T) → L.mem (L.wr s q v) y = ν y := by
        intro y hy hya hyr hyu
        have hne : q ≠ y := by
          rintro rfl
          rcases hyu with h | h
          · exact h hu
          · exact h (Set.mem_insert _ _)
        rw [L.mem_wr s q v y hal hya, if_neg hne]
        exact hν y hy hya hyr (hyu.imp_right fun h hT => h (Set.mem_insert_of_mem _ hT))
      obtain ⟨h1, h2, h3⟩ := ih _ a Wd _ P ν r hk' (hW _ hv) hN hm' hk2 hc2
        (hPT.trans (Set.subset_insert _ _)) hν'
      refine ⟨h1, h2, fun m' hr y hy hyu hyν => h3 m' hr y hy hyu ?_⟩
      have hne : q ≠ y := by rintro rfl; exact hyu hu
      rw [L.mem_wr s q v y hal hy, if_neg hne]; exact hyν
    · simp only [if_neg hu] at hN
      simp only [tr, if_neg hu] at hν ⊢
      simp only [reads] at hν
      have hν' : ∀ y ∈ reads (tr R User cls ko c kb mk ar k (insert q Wd) a) (Function.update ν q v),
          Aligned y → Rr y → (¬ User y ∨ y ∉ T) → L.mem (L.wr s q v) y = Function.update ν q v y := by
        intro y hy hya hyr hyu
        rw [L.mem_wr s q v y hal hya]
        by_cases hne : q = y
        · subst hne; rw [if_pos rfl, Function.update_self]
        · rw [if_neg hne, Function.update_of_ne (Ne.symm hne)]; exact hν y hy hya hyr hyu
      obtain ⟨h1, h2, h3⟩ := ih _ a _ T P _ r hk' (hW _ hv) hN hm' hk2 hc2 hPT hν'
      refine ⟨onceD_wr.mpr h1, wrIn_wr.mpr ⟨hWq, h2⟩, fun m' hr y hy hyu hyν => ?_⟩
      cases hr with
      | wr hr =>
        refine h3 m' hr y hy hyu ?_
        rw [L.mem_wr s q v y hal hy]
        by_cases hne : q = y
        · subst hne; rw [if_pos rfl, Function.update_self]
        · rw [if_neg hne, Function.update_of_ne (Ne.symm hne)]; exact hyν
  | ksb k ih =>
    intro s a Wd T P ν r h hW hN hm hk hc hPT hν
    simp only [interp] at h
    obtain ⟨v, hv, hk'⟩ := bok.mp h
    simp only [Within] at hW
    simp only [Once] at hN
    have ev : v = kb := Result.ok_injective (hv.symm.trans (by rw [← hk]; exact L.ks_base_eq s))
    subst ev
    simp only [tr] at hν ⊢
    exact ih _ s a Wd T P ν r hk' (hW _ hv) (hN _ hv) hm hk hc hPT hν
  | cpu k ih =>
    intro s a Wd T P ν r h hW hN hm hk hc hPT hν
    simp only [interp] at h
    obtain ⟨v, hv, hk'⟩ := bok.mp h
    simp only [Within] at hW
    simp only [Once] at hN
    have ev : v = c := Result.ok_injective (hv.symm.trans (by rw [← hc]; exact L.cur_cpu_eq s))
    subst ev
    simp only [tr] at hν ⊢
    exact ih _ s a Wd T P ν r hk' (hW _ hv) (hN _ hv) hm hk hc hPT hν
  | masks k ih =>
    intro s a Wd T P ν r h hW hN hm hk hc hPT hν
    simp only [interp] at h
    obtain ⟨v, hv, hk'⟩ := bok.mp h
    simp only [Within] at hW
    simp only [Once] at hN
    have ev : v = mk := Result.ok_injective (hv.symm.trans hm)
    subst ev
    simp only [tr] at hν ⊢
    exact ih _ s a Wd T P ν r hk' (hW _ hv) (hN _ hv) hm hk hc hPT hν
  | arch op k ih =>
    intro s a Wd T P ν r h hW hN hm hk hc hPT hν
    simp only [interp] at h
    obtain ⟨⟨b, a'⟩, hv, hk'⟩ := bok.mp h
    simp only [Within] at hW
    simp only [Once] at hN
    have hca : ∃ r, callArch ar op a = ok r := ⟨_, hv⟩
    have e2 : hca.choose = (b, a') := Result.ok_injective (hca.choose_spec.symm.trans hv)
    simp only [tr, dif_pos hca] at hν ⊢
    rw [e2] at hν ⊢
    exact ih b s a' Wd T P ν r hk' (hW _ _ hv) (hN _ _ hv) hm hk hc hPT hν

end rep

section path
variable {own : (U64 → U64) → U64 → Owner U64 U64} {cls : U64 → U64 → U64}
  {ko : U64 → ClsOwner U64} {User : U64 → Prop}

/-- **G1 from alternative states, with the accepted / declined write split** (module docstring). -/
theorem LocalPath.rep (P : LocalPath own cls ko User) (hO : OwnDep own User) {σ : P.S} {a : P.A}
    (hpre : P.Pre σ) {μ : U64 → U64} (hμ : ∀ x, Aligned x → ¬ User x → P.L.mem σ x = μ x)
    {ν : U64 → U64} (hν : Adm own cls ko (P.L.cpu σ) (P.Locks σ) μ (fun _ => none) ν) :
    OnceD ∅ (P.body σ a) ν ∧ ∃ (σ' : P.S) (r : P.X × P.S × P.A), P.F P.ar P.st σ' a = ok r ∧
      @AltOf P.S P.st P.L P.Pre P.RS cls ko User σ' ∧
      (∀ m', RunD (P.body σ a) ν m' → ∀ y, Aligned y → ¬ User y → ν y = P.L.mem σ' y →
        m' y = P.L.mem r.2.1 y) ∧
      ((P.Acc r.1 ∧ P.Pre σ' ∧ (∀ x, Aligned x → ¬ User x → P.L.mem σ' x = μ x) ∧
          WrIn (P.WS σ) (P.body σ a) ν) ∨
        (¬ P.Acc r.1 ∧ WrIn (P.DS σ) (P.body σ a) ν)) := by
  letI := P.L
  have e0 : own (P.L.mem σ) = own μ := hO _ _ hμ
  have hνR : ∀ x, ¬ User x → P.RS σ x → ν x = μ x := by
    intro x hu hr
    refine hν.1 x ?_
    rw [← e0]
    rcases P.obl.read_own σ x hpre hr hu with h | h
    · exact Or.inl (heldBy_iff.mp h)
    · exact Or.inr h
  -- the words the run from `ν` reads: the user ones go into a `Pre` state, the kernel ones into an `Alt` state
  let l := reads (P.body σ a) ν
  let ul := l.filter (fun x => decide (Aligned x ∧ User x))
  let kl := l.filter (fun x => decide (Aligned x ∧ ¬ User x))
  have hul : ∀ x, x ∈ ul ↔ x ∈ l ∧ Aligned x ∧ User x := by
    intro x; simp only [ul, List.mem_filter, decide_eq_true_eq]
  have hkl : ∀ x, x ∈ kl ↔ x ∈ l ∧ Aligned x ∧ ¬ User x := by
    intro x; simp only [kl, List.mem_filter, decide_eq_true_eq]
  obtain ⟨σu, hσu⟩ : ∃ t, t = wrs P.st ν ul σ := ⟨_, rfl⟩
  obtain ⟨uP, -, uR, uW, uD⟩ := wrs_user P.st P.side (ν := ν) ul σ
    (fun x hx => ⟨((hul x).mp hx).2.2, ((hul x).mp hx).2.1⟩) hpre
  obtain ⟨uc, ub, um⟩ := wrs_const P.st (ν := ν) P.masks ul σ
  have uM := wrs_mem P.st (ν := ν) ul σ (fun x hx => ((hul x).mp hx).2.1)
  rw [← hσu] at uP uR uW uD uc ub um uM
  have uMk : ∀ x, Aligned x → ¬ User x → P.L.mem σu x = μ x := by
    intro x hx hu
    rw [uM x hx, if_neg (fun h => hu ((hul x).mp h).2.2)]; exact hμ x hx hu
  have uMu : ∀ x ∈ l, Aligned x → User x → P.L.mem σu x = ν x := by
    intro x hx hxa hu; rw [uM x hxa, if_pos ((hul x).mpr ⟨hx, hxa, hu⟩)]
  have hmσ : P.st.frame_masks σu = ok (masksOf P.st σ) := um.trans (masksOf_eq P.st σ)
  obtain ⟨ru, hru⟩ := P.total σu a
  have gu : AltOf P.st P.Pre P.RS cls ko User σu := AltOf.pre uP
  by_cases hacc : P.Acc ru.1
  · -- accepted at `σu`: the guarded run reads only `RS σ`, where `ν` is `μ`
    have hW := P.obl.acc σu a ru uP hru hacc
    rw [P.isProg _ (Narrow.guard _ _ _) σu gu a] at hW
    have hW := (interp_guard P.p σu a ru hW).2
    have hA := P.side.read_aligned σu σu a ru uP (Alt.refl σu) hru
    rw [P.isProg _ (Narrow.guard _ _ _) σu gu a] at hA
    have hA := (interp_guard P.p σu a ru hA).2
    have hI : interp P.st P.ar P.p σu a = ok ru := by
      rw [← P.isProg _ (Narrow.self _) σu gu a]; exact hru
    have hN := P.once σu σu a ru uP (Alt.refl σu) hI
    rw [uR] at hW hN; rw [uW] at hW
    have hWA := Within.mono (fun _ h => h) (fun _ h => h.2) P.p σu a (within_and P.p σu a hA hW)
    have hag : ∀ y ∈ l, Aligned y → P.RS σ y → (¬ User y ∨ y ∉ (∅ : Set U64)) →
        P.L.mem σu y = ν y := by
      intro y hy hya hyr _
      by_cases hu : User y
      · exact uMu y hy hya hu
      · rw [uMk y hya hu, hνR y hu hyr]
    obtain ⟨h1, h2, h3⟩ := rep_tr (Rr := P.RS σ) (Wr := P.WS σ) P.masks
      (fun x hx => P.obl.aligned σ x hpre (Or.inl hx)) P.p σu a ∅ ∅ ∅ ν ru hI hWA hN hmσ ub uc
      subset_rfl hag
    exact ⟨h1, σu, ru, hru, gu, h3, Or.inl ⟨hacc, uP, uMk, h2⟩⟩
  · -- declined at `σu`: write the kernel words read too, an alternative state
    obtain ⟨σν, hσν⟩ : ∃ t, t = wrs P.st ν kl σu := ⟨_, rfl⟩
    obtain ⟨kc, kk, km⟩ := wrs_const P.st (ν := ν) P.masks kl σu
    have kM := wrs_mem P.st (ν := ν) kl σu (fun x hx => ((hkl x).mp hx).2.1)
    rw [← hσν] at kc kk km kM
    have hAlt : Alt P.st (P.RS σu) cls ko User σu σν := by
      refine ⟨kc, kk, km, fun x hx => ?_, fun x hx hu hko => ?_⟩
      · have hxa := P.side.rs_aligned σu x uP hx
        rw [uR] at hx
        rw [kM x hxa]
        split_ifs with h
        · rw [hνR x ((hkl x).mp h).2.2 hx, uMk x hxa ((hkl x).mp h).2.2]
        · rfl
      · have hxa : Aligned x := P.side.ko_aligned x (by rcases hko with h | h <;> rw [h] <;> simp)
        rw [kM x hxa]
        split_ifs with h
        · rw [uc] at hko
          rw [hν.2.2 x hko, uMk x hxa hu]
        · rfl
    obtain ⟨rν, hrν⟩ := P.total σν a
    have gν : AltOf P.st P.Pre P.RS cls ko User σν := ⟨σu, uP, hAlt⟩
    obtain ⟨hdec, hW, -⟩ := P.obl.dec_alt σu a ru uP hru hacc σν rν hAlt hrν
    rw [P.isProg _ (Narrow.guard _ _ _) σν gν a] at hW
    have hW := (interp_guard P.p σν a rν hW).2
    have hA := P.side.read_aligned σu σν a rν uP hAlt hrν
    rw [P.isProg _ (Narrow.guard _ _ _) σν gν a] at hA
    have hA := (interp_guard P.p σν a rν hA).2
    have hI : interp P.st P.ar P.p σν a = ok rν := by
      rw [← P.isProg _ (Narrow.self _) σν gν a]; exact hrν
    have hN := P.once σu σν a rν uP hAlt hI
    rw [uR] at hN; rw [uD] at hW
    have hWA := Within.mono (fun _ h => h) (fun _ h => h.2) P.p σν a (within_and P.p σν a hA hW)
    have hag : ∀ y ∈ l, Aligned y → True → (¬ User y ∨ y ∉ (∅ : Set U64)) →
        P.L.mem σν y = ν y := by
      intro y hy hya _ _
      rw [kM y hya]
      by_cases hu : User y
      · rw [if_neg (fun h => ((hkl y).mp h).2.2 hu)]; exact uMu y hy hya hu
      · rw [if_pos ((hkl y).mpr ⟨hy, hya, hu⟩)]
    obtain ⟨h1, h2, h3⟩ := rep_tr (Rr := fun _ => True) (Wr := P.DS σ) P.masks
      (fun x hx => P.obl.aligned σ x hpre (Or.inr hx)) P.p σν a ∅ ∅ ∅ ν rν hI hWA hN (km.trans hmσ)
      (kk.trans ub) (kc.trans uc) subset_rfl hag
    exact ⟨h1, σν, rν, hrν, gν, h3, Or.inr ⟨hdec, h2⟩⟩

/-- **The start premise of `SerialR.InvR.step`** for a body the glue starts (`StartAt`) in a `Serial` state whose
ghost maps are the path's: read once from every admissible memory. -/
theorem LocalPath.startOnce (P : LocalPath own cls ko User) (hO : OwnDep own User)
    {s : Cfg U64 U64 U64 U64} {c : U64} {k : SP} (hown : s.own = own) (hcls : s.cls = cls)
    (hko : s.ko = ko) (h : StartAt P c (fun l => s.lk l = some c) s.mem k) :
    ∀ ν, AdmR s c ν → OnceD ∅ k ν := by
  obtain ⟨σ, a, hpre, hc, hl, hμ, rfl⟩ := h
  intro ν hν
  have hA := admR_iff.mp hν
  rw [hown, hcls, hko, ← hl, ← hc] at hA
  exact (P.rep hO hpre hμ hA).1

end path

end
end Fl4ProofsA64.P2.E2E
