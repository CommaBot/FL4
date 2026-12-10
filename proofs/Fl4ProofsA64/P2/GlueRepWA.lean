/-
# P2 (sync, Track D-a2b): **`LocalPath.rep` for a read memory pinned off the user words** (`repW`)

`LocalPath.rep` (`P2/GlueRepA.lean`) takes `Adm`, which pins the start's value on every readable word. Its proof uses
that pin only on non-user words (`hνR`) and the class clause. `repW` is the same statement and proof with exactly
those two hypotheses (`hν1`, `hν3`), so a replay record that leaves user words free (`AdmRU`) can use it. No premise.
-/
import Fl4ProofsA64.P2.GlueRepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2E
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.PathObl
open Fl4Proofs.P2.Serial (Owner ClsOwner Prog RunD OnceD WrIn Adm AdmR Cfg admR_iff onceD_done onceD_rd
  onceD_rds onceD_rdc onceD_wr wrIn_done wrIn_wr PO)

noncomputable section
open Classical

section path
variable {own : (U64 → U64) → U64 → Owner U64 U64} {cls : U64 → U64 → U64}
  {ko : U64 → ClsOwner U64} {User : U64 → Prop}

/-- `LocalPath.rep` with the read memory pinned off the user words only. -/
theorem LocalPath.repW (P : LocalPath own cls ko User) (hO : OwnDep own User) {σ : P.S} {a : P.A}
    (hpre : P.Pre σ) {μ : U64 → U64} (hμ : ∀ x, Aligned x → ¬ User x → P.L.mem σ x = μ x)
    {ν : U64 → U64} (hν1 : ∀ x, ¬ User x → PO (P.L.cpu σ) (P.Locks σ) (own μ x) → ν x = μ x)
    (hν3 : ∀ x, (ko x = .gate ∨ ko x = .core (P.L.cpu σ)) → cls x (ν x) = cls x (μ x)) :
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
    refine hν1 x hu ?_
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
          rw [hν3 x hko, uMk x hxa hu]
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

end path

end
end Fl4ProofsA64.P2.E2E
