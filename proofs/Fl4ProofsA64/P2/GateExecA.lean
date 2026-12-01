/-
# P2 (sync, gate gen 3): **the runtime's executions are FL4 executions** (`serializable_implPA`, DESIGN §9 item 4, Half 2)

`Fl4P2Base/GateImpl.lean` / `GateLock.lean` transcribe `fl4-sync`'s gate and `fl4-store`'s locks (`ICfg`, `IStep`)
and match every runtime step by zero or one weak model step (`impl_sim`, `StepR`). This module closes the
connection to the AArch64 end-to-end chain (`E2EPA.lean`'s `ExecPA`), with racy reads returning stale values
(**[P] MM-RACY**), following the Architect's ruling of 19:10Z (option (a), `SafeW`):

* **`body_safeW`** / **`LocalPath.safeW`**: a started body is `SafeW` (`Fl4P2Base/SafeW.lean`) for the untracked words
  `U := User` (`· ∈ K.user`), from the same per-path obligations as `E2E.body_safe`: its proof with `AdmW` for `Adm`
  (the certificate's admissible memories pinned to the real one only on readable non-user words; `body_safe` uses
  `Adm`'s first clause only on non-user words, through `RpOf` and the declined run's kernel words).
* **`ExecPAR`**: `ExecPA` over `StepR (· ∈ K.user)` (the same `Fl4StepPA` per core step, `HwStepPA` per hardware
  step); **`exec_safeRunPAR`** (every step `Allowed`, `XGReachR`; `ROKP`, `MapsPA` and the epoch agreement kept) and
  **`serializable_e2ePAR`** (`serializable_e2ePA` for it).
* **`IFl4StepPA`**: the premises of a *runtime* step, stated on the runtime alone (its phases through `phOf`, its
  memory, ghost maps and taken objects): `arm` [P], `start` [P], `ser` [J] (at a release's decisive store, `IDec`,
  the ghost maps the body installed are the new layout's), `keep`. **`IExecPA`**: runtime executions with them.
* **`impl_execPA`**: every `IExecPA` from boot is matched by an `ExecPAR` from the related model state, ending in
  states related by `Rel` with `LkInv`. **`serializable_implPA`**: where the runtime has no local path in progress
  and no serial body pending, its memory is the serial run of the completed entries from the boot memory.

## Named premises

* Per runtime step, `IFl4StepPA`: `arm` [P] (an armed program is pure glue: fl4-sync's local attempts), `start` [P]
  (`StartAtEP`: the glue starts one of the paths on its own core's state after its `Pre`), `ser` [J] (a serial entry
  leaves a layout with `ROKP`, its ghost maps that layout's, and the epoch predicate at its memory), `keep` (the
  layout is ghost state only serial entries change). They are `Fl4StepPA`'s, moved to the runtime.
* Per path, `LocalPath`'s ([P]/[W], unchanged).
* The four [P]s of the transcription (`GateImpl.lean`): MM-SB, MM-DRF, MM-RACY, IPI.

No new premise; no [W] added.

## Gate gen 4 (the Architect's ruling of 19:58Z)

* **Hardware writes** (gap 1): `IExecPA.hw` is a runtime hardware write (`GateImpl.IStepHw`) whose word's lock no
  core's path took, with **`IHwPA`** (`HwStepPA`'s [P] on the memory alone) at the runtime's layout. With no serial
  body pending it is one `ExecPAR.hw` step at once (`Rel.hwFree`); while one is pending it is deferred (`Rel.hwDefer`:
  appended to `Rel`'s queue `Qh`, no model step), and at the release's decisive store the simulation takes
  `1 + Qh.length` steps: the model's `serial`, then each deferred write as an `ExecPAR.hw` step at the memory it was
  made at (`replay_execPAR`). No restriction on when guest or MMU writes happen.
* So that a deferred write is checked against the layout the body leaves, a runtime execution switches its layout at
  the serial body (`IBody`), not at the release: `IFl4StepPA.ser` [J] is stated there (changed statement), and
  **`PendPA`** records what the simulation keeps while a body is pending (the model at the old layout; the runtime's
  layout with `ROKP`, the body's ghost maps and the epoch predicate at the memory the body left, and every deferred
  write's `IHwPA`). `impl_execPA` concludes `∃ s Km Qh, ExecPAR … s Km ∧ Rel Qh ι s ∧ LkInv idx ι ∧ PendPA …`;
  `serializable_implPA` concludes `Rel [] ι s` (changed statements).
* **Racy reads of gate- or core-class words** (gap 2, option (a)): `IStepG.rdsC` / `StepR.rdsC` (a value of the
  current class), covered by `SafeW`'s widened `RdW`.
-/
import Fl4P2Base.SafeW
import Fl4P2Base.GateLock
import Fl4ProofsA64.P2.E2EPA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2E
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.PathObl
open Fl4Proofs.P2.Serial (Owner ClsOwner Prog HeldV PO MoveV SafeW MoveHeld AltRun AdmW Diff RInv WrOK)

noncomputable section
open Classical

section body
variable {own : (U64 → U64) → U64 → Owner U64 U64} {cls : U64 → U64 → U64}
  {ko : U64 → ClsOwner U64} {User : U64 → Prop}
  {S A X : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}
  {F : ∀ {A : Type}, machine.Arch A → machine.Store S → S → A → Result (X × S × A)}
  {p : SProg X} {Acc : X → Prop} {Locks : S → U64 → Prop} {Pre : S → Prop}
  {RS WS DS : S → U64 → Prop}

/-- **A body is `SafeW` when it starts** (`body_safe` for weak safety, the untracked words being the user words):
the certificate for every memory equal to the real one on the readable non-user words. -/
theorem body_safeW (hL : MoveHeld own) (hO : OwnDep own User)
    (hp : IsProgOn (F ar) ar st (AltOf st Pre RS cls ko User) p)
    (O : PathObl st (F ar) Acc own cls ko User Locks Pre RS WS DS)
    (Sd : PathSide st (F ar) cls ko User Locks Pre RS WS DS)
    (hN : ReadOnce st ar p cls ko User Pre RS) (hT : ∀ s a, ∃ r, F ar st s a = ok r)
    (hmk : MasksWr st) {σ : S} {a : A} (hpre : Pre σ) {μ : U64 → U64}
    (hμ : ∀ x, Aligned x → ¬ User x → L.mem σ x = μ x) :
    SafeW own cls ko User (L.cpu σ) (Locks σ) μ
      (tr (RS σ) User cls ko (L.cpu σ) (L.ksb σ) (masksOf st σ) ar p ∅ a) := by
  have e0 : own (L.mem σ) = own μ := hO _ _ hμ
  let Hp : U64 → Prop := fun x => ¬ User x ∧ (WS σ x ∨ DS σ x)
  have hRI : RInv own (L.cpu σ) (Locks σ) (RpOf (RS σ) User Hp) Hp μ := by
    have hH : ∀ x, Hp x → HeldV (L.cpu σ) (Locks σ) (own μ x) := fun x hx => by
      rw [← e0]; exact heldBy_iff.mp (O.write_own σ x hpre hx.2 hx.1)
    refine ⟨hH, fun x hx => ?_⟩
    rcases hx with ⟨hu, hr⟩ | hx
    · rw [← e0]
      exact (O.read_own σ x hpre hr hu).imp_left heldBy_iff.mp
    · exact Or.inl (hH x hx)
  refine Fl4Proofs.P2.Serial.safe_of_runsW hL (Rp := RpOf (RS σ) User Hp) (Hp := Hp)
    (fun x hx => Or.elim hx And.left And.left) (fun x hx => And.left hx) _ ∅ μ (fun _ => none)
    ⟨fun ν hν => ?_, fun y u hu => (by cases hu), fun y u hu => (by cases hu),
      fun y u hu => (by cases hu), hRI⟩
  -- `hν.1` is used on non-user words only
  have hνR : ∀ x, ¬ User x → RS σ x → ν x = μ x := fun x hu hr => hν.1 x (hRI.2 x (Or.inl ⟨hu, hr⟩)) hu
  generalize hq : tr (RS σ) User cls ko (L.cpu σ) (L.ksb σ) (masksOf st σ) ar p ∅ a = q
  let rl := (reads q ν).filter (fun x => decide (Aligned x))
  let ul := rl.filter (fun x => decide (User x))
  let kl := rl.filter (fun x => decide (¬ User x))
  have hul : ∀ x, x ∈ ul ↔ (x ∈ reads q ν ∧ Aligned x) ∧ User x := by
    intro x; simp only [ul, rl, List.mem_filter, decide_eq_true_eq]
  have hkl : ∀ x, x ∈ kl ↔ (x ∈ reads q ν ∧ Aligned x) ∧ ¬ User x := by
    intro x; simp only [kl, rl, List.mem_filter, decide_eq_true_eq]
  obtain ⟨σu, hσu⟩ : ∃ s, s = wrs st ν ul σ := ⟨_, rfl⟩
  obtain ⟨σν, hσν⟩ : ∃ s, s = wrs st ν kl σu := ⟨_, rfl⟩
  obtain ⟨uP, uL, uR, uW, uD⟩ := wrs_user st Sd (ν := ν) ul σ
    (fun x hx => ⟨((hul x).mp hx).2, ((hul x).mp hx).1.2⟩) hpre
  obtain ⟨uc, ub, um⟩ := wrs_const st (ν := ν) hmk ul σ
  have uM := wrs_mem st (ν := ν) ul σ (fun x hx => ((hul x).mp hx).1.2)
  rw [← hσu] at uP uL uR uW uD uc ub um uM
  obtain ⟨kc, kb, km⟩ := wrs_const st (ν := ν) hmk kl σu
  have kM := wrs_mem st (ν := ν) kl σu (fun x hx => ((hkl x).mp hx).1.2)
  rw [← hσν] at kc kb km kM
  have hmσ := masksOf_eq st σ
  have uMk : ∀ x, Aligned x → ¬ User x → L.mem σu x = μ x := fun x hx hu => by
    rw [uM x hx, if_neg (fun h => hu ((hul x).mp h).2)]; exact hμ x hx hu
  obtain ⟨ru, hru⟩ := hT σu a
  by_cases hacc : Acc ru.1
  · -- accepted at `σu`: checked at the real memory
    refine ⟨μ, fun y hy => absurd rfl hy, ?_⟩
    have gu : AltOf st Pre RS cls ko User σu := AltOf.pre uP
    have hW := O.acc σu a ru uP hru hacc
    rw [hp _ (Narrow.guard _ _ _) σu gu a] at hW
    have hA := Sd.read_aligned σu σu a ru uP (Alt.refl σu) hru
    rw [hp _ (Narrow.guard _ _ _) σu gu a] at hA
    have hM := O.move_steps hp uP gu hru
    have hO1 := hN σu σu a ru uP (Alt.refl σu) (by rw [← hp _ (Narrow.self st) σu gu a]; exact hru)
    have hW := (interp_guard p σu a ru hW).2
    rw [uR] at hW hO1; rw [uW] at hW; rw [uc, uL] at hM
    rw [← hq]
    refine sim (L := L) hO hmk (Rr := RS σ) (Wr := fun x => True ∧ WS σ x) ?_ p σu a ∅ ∅ ∅ ν μ
      (within_and p σu a (interp_guard p σu a ru hA).2 hW) hM hO1
      (fun x hx => absurd hx (Set.notMem_empty x)) subset_rfl
      (um.trans hmσ) ub uc (fun x hx hu => (uMk x hx hu).symm) ?_
    · exact fun x hx => ⟨O.aligned σ x hpre (Or.inl hx.2), fun hu => ⟨hu, Or.inl hx.2⟩⟩
    · rw [hq]
      intro x hx hxa hxr _
      by_cases hu : User x
      · rw [uM x hxa, if_pos ((hul x).mpr ⟨⟨hx, hxa⟩, hu⟩)]
      · rw [uMk x hxa hu, hνR x hu hxr]
  · -- declined at `σu`: checked at the alternative state's memory
    have hAlt : Alt st (RS σu) cls ko User σu σν := by
      refine ⟨kc, kb, km, fun x hx => ?_, fun x hx hu hko => ?_⟩
      · have hxa := Sd.rs_aligned σu x uP hx
        rw [uR] at hx
        rw [kM x hxa]
        split_ifs with h
        · rw [hνR x ((hkl x).mp h).2 hx, uMk x hxa ((hkl x).mp h).2]
        · rfl
      · have hxa : Aligned x := Sd.ko_aligned x (by rcases hko with h | h <;> rw [h] <;> simp)
        rw [kM x hxa]
        split_ifs with h
        · rw [uc] at hko
          rw [hν.2.2 x hko, uMk x hxa hu]
        · rfl
    obtain ⟨rν, hrν⟩ := hT σν a
    have gν : AltOf st Pre RS cls ko User σν := ⟨σu, uP, hAlt⟩
    obtain ⟨-, hW, hM⟩ := O.dec_alt σu a ru uP hru hacc σν rν hAlt hrν
    rw [hp _ (Narrow.guard _ _ _) σν gν a] at hW
    rw [hp _ (Narrow.mguard _ _) σν gν a] at hM
    have hA := Sd.read_aligned σu σν a rν uP hAlt hrν
    rw [hp _ (Narrow.guard _ _ _) σν gν a] at hA
    have hO1 := hN σu σν a rν uP hAlt (by rw [← hp _ (Narrow.self st) σν gν a]; exact hrν)
    have hW := (interp_guard p σν a rν hW).2
    have hM := (interp_mguard p σν a rν hM).2
    rw [uR] at hO1; rw [uD] at hW; rw [uc, uL] at hM
    refine ⟨fun x => if Aligned x ∧ ¬ User x then L.mem σν x else μ x, fun y hy hpo => hy ?_, ?_⟩
    · beta_reduce
      split_ifs with h
      · rw [kM y h.1, uMk y h.1 h.2]
        split_ifs
        · exact hν.1 y hpo h.2
        · rfl
      · rfl
    · rw [← hq]
      refine sim (L := L) hO hmk (Rr := fun _ => True) (Wr := fun x => True ∧ DS σ x) ?_ p σν a
        ∅ ∅ ∅ ν _ (within_and p σν a (interp_guard p σν a rν hA).2 hW) hM hO1
        (fun x hx => absurd hx (Set.notMem_empty x))
        subset_rfl (km.trans (um.trans hmσ)) (kb.trans ub) (kc.trans uc)
        (fun x hx hu => if_pos ⟨hx, hu⟩) ?_
      · exact fun x hx => ⟨O.aligned σ x hpre (Or.inr hx.2), fun hu => ⟨hu, Or.inr hx.2⟩⟩
      · rw [hq]
        intro x hx hxa _ _
        rw [kM x hxa]
        by_cases hu : User x
        · rw [if_neg (fun h => ((hkl x).mp h).2 hu), uM x hxa, if_pos ((hul x).mpr ⟨⟨hx, hxa⟩, hu⟩)]
        · rw [if_pos ((hkl x).mpr ⟨⟨hx, hxa⟩, hu⟩)]

end body

/-- **A started local path is `SafeW`** (`LocalPath.safe` for weak safety). -/
theorem LocalPath.safeW {own : (U64 → U64) → U64 → Owner U64 U64} {cls : U64 → U64 → U64}
    {ko : U64 → ClsOwner U64} {User : U64 → Prop} (P : LocalPath own cls ko User) (hL : MoveHeld own)
    (hO : OwnDep own User) {c : U64} {hs : U64 → Prop} {μ : U64 → U64} {q : SP}
    (h : StartAt P c hs μ q) : SafeW own cls ko User c hs μ q := by
  obtain ⟨σ, a, hpre, rfl, rfl, hμ, rfl⟩ := h
  let _ := P.L
  exact body_safeW hL hO P.isProg P.obl P.side P.once P.total P.masks hpre hμ

end
end Fl4ProofsA64.P2.E2E

namespace Fl4ProofsA64.P2.GateExecA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2E Fl4ProofsA64.P2.E2EPA
  Fl4ProofsA64.P2.OwnMapP
open Fl4Proofs.P2.Serial (Owner ClsOwner Cfg Step StepR Init ArmInv NoLoc RunAll PureGlue Allowed Phase
  hwCfg SafeW SInvW XGReachR allowed_of_sinvW sinv_stepRW sinvW_hw sinvW_noLoc no_overlapXR
  serializable_quiescentXR heldV_congr)
open Fl4Proofs.P2.GateImpl

noncomputable section
open Classical

/-! ## `ExecPA` with weak racy reads -/

/-- **An execution of FL4 whose racy reads may return stale values** (`ExecPA` over `StepR (· ∈ K.user)`, **[P]
MM-RACY**), from `s0` with layout `K0`, under the epoch predicate `Q`. -/
inductive ExecPAR (Q : KLayoutP → (U64 → U64) → Prop) {J : Type} (LP : PathsPA J) (s0 : Cfg U64 U64 U64 U64)
    (K0 : KLayoutP) : Cfg U64 U64 U64 U64 → KLayoutP → Prop
  | refl : ExecPAR Q LP s0 K0 s0 K0
  | step {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64} :
      ExecPAR Q LP s0 K0 s K → StepR (· ∈ K.user) s c s' → Fl4StepPA Q LP s K c s' K' →
      ExecPAR Q LP s0 K0 s' K'
  | hw {s : Cfg U64 U64 U64 U64} {K : KLayoutP} {v a x : U64} :
      ExecPAR Q LP s0 K0 s K → HwStepPA K s v a x → ExecPAR Q LP s0 K0 (hwCfg s a x) K

section exec
variable {K : KLayoutP} {U : U64 → Prop}

theorem armInv_stepR {s s' : Cfg U64 U64 U64 U64} {c : U64} (I : ArmInv s) (hst : StepR U s c s')
    (h : ∀ p, s'.ph c = .arm p → PureGlue p) : ArmInv s' := by
  intro d p hd
  by_cases hdc : d = c
  · subst hdc; exact h p hd
  · cases hst with
    | step hst => rw [Fl4Proofs.P2.Serial.step_ph_other hst hdc] at hd; exact I d p hd
    | rdsW _ _ _ _ _ => exact I d p ((Function.update_of_ne hdc _ _).symm.trans hd)
    | rdsC _ _ _ _ _ => exact I d p ((Function.update_of_ne hdc _ _).symm.trans hd)

/-- A weak step under a closed gate with no local path leaves no local path. -/
theorem noLoc_stepR {s s' : Cfg U64 U64 U64 U64} {c : U64} (hq : NoLoc s) (hg : s.gate = .closed)
    (hst : StepR U s c s') : NoLoc s' := by
  have loc : ∀ {p0 q W}, s.ph c = .loc p0 q W → False := fun hc => hq c (by rw [hc]; trivial)
  intro d hd
  by_cases hdc : d = c
  · subst hdc
    cases hst with
    | rdsW _ hc => exact loc hc
    | rdsC _ hc => exact loc hc
    | step hst =>
      cases hst with
      | enter _ hgo => rw [hg] at hgo; cases hgo
      | rd hc => exact loc hc
      | rds hc => exact loc hc
      | rdc hc => exact loc hc
      | start hc => exact loc hc
      | wr hc => exact loc hc
      | lock _ hc _ => exact loc hc
      | scan _ _ _ _ => exact hq d hd
      | drain _ _ _ => exact hq d hd
      | _ => simp [Phase.IsLoc] at hd
  · cases hst with
    | rdsW _ _ _ _ _ => exact hq d (by simpa [Function.update_of_ne hdc] using hd)
    | rdsC _ _ _ _ _ => exact hq d (by simpa [Function.update_of_ne hdc] using hd)
    | step hst => exact hq d (by rwa [Fl4Proofs.P2.Serial.step_ph_other hst hdc] at hd)

/-- `maps_stepPA` for a weak step. -/
theorem maps_stepPAR (hK : ROKP K) {s s' : Cfg U64 U64 U64 U64} {c : U64} (hM : MapsPA K s)
    (hal : Allowed s c) (hst : StepR U s c s') (hn : ¬ SerStep s c) : MapsPA K s' := by
  cases hst with
  | step hst => exact maps_stepPA hK hM hal hst hn
  | rdsW _ _ _ _ _ => exact ⟨hM.own, hM.cls, hM.ko⟩
  | rdsC _ _ _ _ _ => exact ⟨hM.own, hM.cls, hM.ko⟩

theorem epAgP_stepR {e : U64 → U64} {s s' : Cfg U64 U64 U64 U64} {c : U64} (hM : MapsPA K s)
    (hal : Allowed s c) (hst : StepR U s c s') (hn : ¬ SerStep s c) (hE : EpAgP K e s.mem) :
    EpAgP K e s'.mem := by
  cases hst with
  | step hst => exact epAgP_step hM hal hst hn hE
  | rdsW _ _ _ _ _ => exact hE
  | rdsC _ _ _ _ _ => exact hE

/-- **Every step of an `ExecPAR` is `Allowed`** (`exec_safeRunPA` for weak steps): the started bodies are `SafeW`
(`LocalPath.safeW`), and `ROKP`, the ghost maps and the epoch agreement are kept. -/
theorem exec_safeRunPAR {Q : KLayoutP → (U64 → U64) → Prop} {J : Type} {LP : PathsPA J}
    {s0 s : Cfg U64 U64 U64 U64} {K0 : KLayoutP} (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : ROKP K0)
    (hM0 : MapsPA K0 s0) (hQ0 : Q K0 s0.mem) (h : ExecPAR Q LP s0 K0 s K) :
    XGReachR s0 s ∧ SInvW (· ∈ K.user) s ∧ ArmInv s ∧ ROKP K ∧ MapsPA K s ∧ ∃ e, Q K e ∧ EpAgP K e s.mem := by
  induction h with
  | refl => exact ⟨.refl, sinvW_noLoc h0.2, hA0, hK0, hM0, s0.mem, hQ0, EpAgP.refl _ _⟩
  | @step s s' K K' c _ hst hF ih =>
    obtain ⟨hr, hS, hA, hK, hM, e, hq, hE⟩ := ih
    have hal := allowed_of_sinvW hS c
    have hno := no_overlapXR h0 hr
    have hS' : SInvW (· ∈ K.user) s' := sinv_stepRW hno hA (fun p0 k W hph => by
      obtain ⟨i, σ, a, hp, hc, hl, hμ, hk⟩ := hF.start p0 k W hph hK
      rw [hM.own, hM.cls, hM.ko]
      exact (LP i K s.mem hK).safeW (moveHeldP hK.1) (ownDepP hK.1 hK.2)
        ⟨σ, a, hp ⟨e, hq, fun x hx ha hu => (hμ x ha hu).trans (hE x hx).1⟩, hc, hl, hμ, hk⟩) hS hal hst
    refine ⟨.step hr hal hst, ?_, armInv_stepR hA hst hF.arm, ?_⟩
    · by_cases hs : SerStep s c
      · exact sinvW_noLoc (noLoc_stepR (hno hs.1) hs.1 hst)
      · rw [hF.keep hs]; exact hS'
    · by_cases hs : SerStep s c
      · obtain ⟨h1, h2, h3⟩ := hF.ser hs
        exact ⟨h1, h2, s'.mem, h3, EpAgP.refl _ _⟩
      · rw [hF.keep hs]
        exact ⟨hK, maps_stepPAR hK hM hal hst hs, e, hq, epAgP_stepR hM hal hst hs hE⟩
  | hw _ hh ih =>
    obtain ⟨hr, hS, hA, hK, hM, e, hq, hE⟩ := ih
    have hw := hh.hwWr hK hM
    exact ⟨.hw hr hw, sinvW_hw hS hw, hA, hK, maps_hwPA hK hM hh, e, hq, epAgP_hw hK hh hE⟩

/-- **End to end with stale racy reads** (`serializable_e2ePA` for `ExecPAR`): where an execution whose racy reads
may return any value of the word reaches a state with no local path in progress, memory is the serial run of the
completed entries, hardware writes included, in completion order. Premises: `serializable_e2ePA`'s. -/
theorem serializable_e2ePAR {Q : KLayoutP → (U64 → U64) → Prop} {J : Type} (LP : PathsPA J)
    {s0 s : Cfg U64 U64 U64 U64} {K0 : KLayoutP} (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : ROKP K0)
    (hM0 : MapsPA K0 s0) (hQ0 : Q K0 s0.mem) (h : ExecPAR Q LP s0 K0 s K) (hq : NoLoc s) :
    RunAll s.log s0.mem s.mem :=
  serializable_quiescentXR h0 (exec_safeRunPAR h0 hA0 hK0 hM0 hQ0 h).1 hq

end exec

/-! ## Runtime executions -/

variable {E : Type} [DecidableEq E]

/-- The model state at boot for the runtime `ι0`: gate open, no holder, every core idle, no lock taken, the
runtime's memory and ghost maps, nothing completed. -/
def bootCfg (ι0 : ICfg U64 U64 U64 U64 E) : Cfg U64 U64 U64 U64 :=
  { mem := ι0.mem, gate := .opn, holder := none, seen := ∅, lk := fun _ => none, ph := fun _ => .idle,
    own := ι0.gh.1, cls := ι0.gh.2.1, ko := ι0.gh.2.2, log := [] }

/-- The ghost maps of the layout `K` at memory `m`. -/
def ghP (K : KLayoutP) (m : U64 → U64) :
    ((U64 → U64) → U64 → Owner U64 U64) × (U64 → U64 → U64) × (U64 → ClsOwner U64) :=
  (ownP K, OwnMap.cls K.toKLayout, OwnMap.ko K.toKLayout m)

/-- **The premises of a runtime step** of core `c` from `ι` with layout `K` to `ι'` with layout `K'`, on the
runtime alone (`Fl4StepPA`'s, through the model's view `phOf` of the runtime's phases):
* `arm` [P]: an armed program is pure glue (fl4-sync's `run_syscall` / `run_vm_fault` / `run_timer_irq` before
  the body);
* `start` [P]: a body the path starts is one of the paths `LP`, started on its own core's state with the objects
  it took, after `Pre` (`StartAtEP`);
* `ser` [J]: at the serial body (`IBody`, gate gen 4: the runtime's layout switches where the body runs, so that the
  hardware writes before its release are checked against the layout it leaves) the layout `K'` has `ROKP`, the
  ghost maps the body installed are `K'`'s, and the epoch predicate holds at the memory the body left;
* `keep`: no other step changes the layout. -/
structure IFl4StepPA (Q : KLayoutP → (U64 → U64) → Prop) {J : Type} (LP : PathsPA J)
    (ι : ICfg U64 U64 U64 U64 E) (K : KLayoutP) (c : U64) (ι' : ICfg U64 U64 U64 U64 E) (K' : KLayoutP) :
    Prop where
  arm : ∀ p, phOf ι'.closed (ι'.pc c) = .arm p → PureGlue p
  start : ∀ p0 k W, phOf ι.closed (ι.pc c) = .loc p0 (.start k) W → ∀ (hK : ROKP K),
    ∃ i, StartAtEP Q (LP i K ι.mem hK) c (· ∈ (ι.pc c).taken) ι.mem k
  ser : IBody ι c ι' → ROKP K' ∧ ι'.gh = ghP K' ι'.mem ∧ Q K' ι'.mem
  keep : ¬ IBody ι c ι' → K' = K

/-- **A runtime hardware write's premise** at memory `m` (gate gen 4): `HwStepPA`'s [P] (`E2EVA.HwStepVA` at the
layout's rule-7/8 part) on the memory alone: while `v`'s bound guest runs, the hardware writes the kernel word
`a := x`, a change `VmRunFrameA` allows. (`HwStepVA`'s fourth field, no core holding `lock v`, is
`IExecPA.hw`'s `∀ d, v ∉ taken`.) -/
structure IHwPA (K : KLayoutP) (m : U64 → U64) (v a x : U64) : Prop where
  frame : Fl4ProofsA64.P2.AvoidWA.VmRunFrameA K.toKLayoutV.toKLayout K.toKLayoutV.vcpus K.toKLayoutV.vcpuOf v m
    (Function.update m a x)
  kern : a ∉ K.toKLayoutV.toKLayout.user
  chg : x ≠ m a

theorem IHwPA.toStep {K : KLayoutP} {m : U64 → U64} {v a x : U64} (h : IHwPA K m v a x)
    {s : Cfg U64 U64 U64 U64} (hm : s.mem = m) (hl : s.lk v = none) : HwStepPA K s v a x := by
  subst hm; exact ⟨h.frame, h.kern, h.chg, hl⟩

/-- **Executions of the runtime** (`IStep` for the layout's user words) whose steps satisfy `IFl4StepPA`, with the
hardware's writes (`IStepHw`, gate gen 4) where no core's path took the word's lock and `IHwPA` holds at the layout
the runtime is in (after a serial body, the layout it leaves: `IFl4StepPA.ser`). -/
inductive IExecPA (Q : KLayoutP → (U64 → U64) → Prop) {J : Type} (LP : PathsPA J) (idx : U64 → E)
    (maxHeld : ℕ) (ι0 : ICfg U64 U64 U64 U64 E) (K0 : KLayoutP) : ICfg U64 U64 U64 U64 E → KLayoutP → Prop
  | refl : IExecPA Q LP idx maxHeld ι0 K0 ι0 K0
  | step {ι ι' : ICfg U64 U64 U64 U64 E} {K K' : KLayoutP} {c : U64} :
      IExecPA Q LP idx maxHeld ι0 K0 ι K → IStep (· ∈ K.user) idx maxHeld ι c ι' →
      IFl4StepPA Q LP ι K c ι' K' → IExecPA Q LP idx maxHeld ι0 K0 ι' K'
  | hw {ι ι' : ICfg U64 U64 U64 U64 E} {K : KLayoutP} {v a x : U64} :
      IExecPA Q LP idx maxHeld ι0 K0 ι K → IStepHw ι a x ι' → (∀ d, v ∉ (ι.pc d).taken) →
      IHwPA K ι.mem v a x → IExecPA Q LP idx maxHeld ι0 K0 ι' K

/-- The model holds `ser p` for the holder of the closed gate. -/
theorem ser_ph {Qh : HwQ U64 U64 U64} {ι : ICfg U64 U64 U64 U64 E} {s : Cfg U64 U64 U64 U64} {c : U64}
    (R : Rel Qh ι s) (hs : SerStep s c) : ∃ p, s.ph c = .ser p := by
  rw [R.ph c]
  exact holds_phOf ((R.hold c).mp hs.2) (R.gate.symm.trans hs.1)

/-- **What the simulation keeps about the layouts** (gate gen 4): with no serial body pending the model's layout `Km`
is the runtime's `K`; while one is pending, the model is still before the body (at the old layout) and the runtime's
layout `K` is the one the body left: `ROKP`, the body's ghost maps and the epoch predicate at the memory the body
left (`hqBase`), and every deferred hardware write's premise at it. -/
structure PendPA (Q : KLayoutP → (U64 → U64) → Prop) (ι : ICfg U64 U64 U64 U64 E) (K : KLayoutP)
    (Qh : HwQ U64 U64 U64) (Km : KLayoutP) : Prop where
  nopend : (∀ d, (ι.pc d).pend = none) → Km = K
  pending : ¬ (∀ d, (ι.pc d).pend = none) → ROKP K ∧ ι.gh = ghP K (hqBase Qh ι.mem) ∧ Q K (hqBase Qh ι.mem) ∧
    ∀ w ∈ Qh, IHwPA K w.1 w.2.2.2 w.2.1 w.2.2.1

/-- The model's step matched to a runtime step that is not a serial entry's: `Fl4StepPA` at the model's layout. -/
theorem fl4Step_of {Q : KLayoutP → (U64 → U64) → Prop} {J : Type} {LP : PathsPA J} {Qh Qh' : HwQ U64 U64 U64}
    {ι ι' : ICfg U64 U64 U64 U64 E} {K K' Km : KLayoutP} {c : U64} {s s1 : Cfg U64 U64 U64 U64}
    (R : Rel Qh ι s) (R1 : Rel Qh' ι' s1) (hF : IFl4StepPA Q LP ι K c ι' K')
    (hKm : (ι.pc c).isLoc → Km = K) (hn : ¬ SerStep s c) : Fl4StepPA Q LP s Km c s1 Km := by
  refine ⟨fun p hp => hF.arm p (by rw [← R1.ph c]; exact hp), fun p0 k W hph hK => ?_, fun hs => absurd hs hn,
    fun _ => rfl⟩
  have hph' := (R.ph c).symm.trans hph
  have hl : (ι.pc c).isLoc := isLoc_of_phOf (by rw [hph']; trivial)
  obtain rfl := hKm hl
  have hm : s.mem = ι.mem := R.memE (R.nopend hl)
  obtain ⟨i, hi⟩ := hF.start p0 k W hph' hK
  have e : (fun l => s.lk l = some c) = (· ∈ (ι.pc c).taken) := funext fun l => propext (R.lk l c)
  exact ⟨i, by rw [hm, e]; exact hi⟩

/-- **Replaying the deferred hardware writes** at the release: each is an `ExecPAR.hw` step at the layout the body
left, at the memory it was made at, no lock being held. -/
theorem replay_execPAR {Q : KLayoutP → (U64 → U64) → Prop} {J : Type} {LP : PathsPA J}
    {s0 : Cfg U64 U64 U64 U64} {K0 K : KLayoutP} {m m' : U64 → U64} {Qh : HwQ U64 U64 U64}
    (hch : HwChain m Qh m') (hW : ∀ w ∈ Qh, IHwPA K w.1 w.2.2.2 w.2.1 w.2.2.1) :
    ∀ {s1 : Cfg U64 U64 U64 U64}, s1.mem = m → (∀ l, s1.lk l = none) → ExecPAR Q LP s0 K0 s1 K →
      ExecPAR Q LP s0 K0 (hwRun s1 Qh) K := by
  induction hch with
  | nil => intro s1 _ _ hx; exact hx
  | @cons m m' a x l r _ ih =>
    intro s1 hm hl hx
    have hw := hW (m, a, x, l) List.mem_cons_self
    exact ih (fun w hw' => hW w (List.mem_cons_of_mem _ hw'))
      (by show Function.update s1.mem a x = _; rw [hm]) hl (.hw hx (hw.toStep hm (hl l)))

/-- A weak step's untracked words matter only at a speculative read, which only a local path makes. -/
theorem stepR_U {U U' : U64 → Prop} {s s1 : Cfg U64 U64 U64 U64} {c : U64} (h : StepR U s c s1)
    (hl : (s.ph c).IsLoc → U = U') : StepR U' s c s1 := by
  cases h with
  | step h => exact .step h
  | rdsW v hc hp hk1 hk2 =>
    obtain rfl := hl (by rw [hc]; trivial)
    exact .rdsW v hc hp hk1 hk2
  | rdsC v hc hp hk hcl =>
    obtain rfl := hl (by rw [hc]; trivial)
    exact .rdsC v hc hp hk hcl

/-- **`impl_execPA`**: every runtime execution from boot satisfying the step premises is matched by an execution
of FL4 with stale racy reads (`ExecPAR`) from the related model state, ending in states related by `Rel` (with the
hardware writes deferred since a pending body, `Qh`) with `LkInv`, the layouts as `PendPA` says. A runtime hardware
write is an `ExecPAR.hw` step at once when no body is pending, else deferred; at the release's decisive store the
model takes `serial` and then replays the deferred writes (`1 + Qh.length` steps; gate gen 4). -/
theorem impl_execPA {Q : KLayoutP → (U64 → U64) → Prop} {J : Type} {LP : PathsPA J} {idx : U64 → E}
    {maxHeld : ℕ} {ι0 ι : ICfg U64 U64 U64 U64 E} {K0 K : KLayoutP} {s0 : Cfg U64 U64 U64 U64}
    (hι : IInit ι0) (htb : ∀ e, ι0.tbl e = none) (hg : s0.gate = .opn) (hh : s0.holder = none)
    (hp : ∀ d, s0.ph d = .idle) (hl : ∀ o, s0.lk o = none) (hm : s0.mem = ι0.mem) (hgh : ghOf s0 = ι0.gh)
    (h : IExecPA Q LP idx maxHeld ι0 K0 ι K) :
    ∃ s Km Qh, ExecPAR Q LP s0 K0 s Km ∧ Rel Qh ι s ∧ LkInv idx ι ∧ PendPA Q ι K Qh Km := by
  induction h with
  | refl =>
    exact ⟨s0, K0, [], .refl, rel_init hι hg hh hp hl hm hgh, lkInv_init hι htb,
      ⟨fun _ => rfl, fun h => absurd (fun d => by rw [hι.idle d]; rfl) h⟩⟩
  | @hw ι ι' K v a x _ hst hfree hH ih =>
    obtain ⟨s, Km, Qh, hx, R, I, P⟩ := ih
    subst hst
    by_cases hpn : ∀ d, (ι.pc d).pend = none
    · have hQ := R.qE hpn
      subst hQ
      have hK := P.nopend hpn
      rw [← hK] at hH
      exact ⟨hwCfg s a x, Km, [], .hw hx (hH.toStep (R.memE hpn) (R.lk_free hfree)), R.hwFree hpn a x, I.hw _,
        ⟨fun _ => hK, fun h => absurd hpn h⟩⟩
    · refine ⟨s, Km, Qh ++ [(ι.mem, a, x, v)], hx, R.hwDefer hpn a x v, I.hw _,
        ⟨fun h => absurd h hpn, fun _ => ?_⟩⟩
      obtain ⟨hK, hG, hQ, hW⟩ := P.pending hpn
      refine ⟨hK, (by rw [hqBase_snoc]; exact hG), (by rw [hqBase_snoc]; exact hQ), fun w hw => ?_⟩
      rcases List.mem_append.mp hw with hw | hw
      · exact hW w hw
      · rw [List.mem_singleton.mp hw]; exact hH
  | @step ι ι' K K' c _ hst hF ih =>
    obtain ⟨s, Km, Qh, hx, R, I, P⟩ := ih
    obtain ⟨s1, h1, hR, I'⟩ := impl_sim R I hst
    have hoth : ∀ d, d ≠ c → ι'.pc d = ι.pc d := fun d hd => hst.pc_other hd
    rcases IStep.pend_cls hst (R.gph c) with hB | ⟨hD, hb, ha⟩ | ⟨hnB, hnD, hiff⟩
    · -- the serial body: the runtime switches to the layout it leaves; the model stays before the body
      have R1 : Rel Qh ι' s1 := hR.elim id fun h => absurd (pend_of_phOf_idle h.1.2.2) hB.2
      have hall : ∀ d, (ι.pc d).pend = none := by
        intro d
        by_cases hdc : d = c
        · rw [hdc]; exact hB.1
        · cases hpd : (ι.pc d).pend with
          | none => rfl
          | some pm =>
            have hd' : (ι'.pc d).pend = some pm := by rw [hoth d hdc]; exact hpd
            obtain ⟨pc', hpc'⟩ := Option.ne_none_iff_exists'.mp hB.2
            exact absurd (R1.uniq (IPc.pend_atSv hd') (IPc.pend_atSv hpc')) hdc
      have hQ := R.qE hall
      subst hQ
      have hK := P.nopend hall
      obtain ⟨hK', hG, hQ'⟩ := hF.ser hB
      have hx' : ExecPAR Q LP s0 K0 s1 Km := by
        rcases h1 with rfl | h1
        · exact hx
        · refine .step hx (stepR_U h1 fun _ => by rw [hK]) (fl4Step_of R R1 hF (fun _ => hK) fun hs => hB.2 ?_)
          exact pend_of_phOf_idle (serStep_dec R R1 h1 hs.1 hs.2).2.2
      exact ⟨s1, Km, [], hx', R1, I', ⟨fun h => absurd (h c) hB.2, fun _ => ⟨hK', hG, hQ', fun w hw => by cases hw⟩⟩⟩
    · -- the release's decisive store: `serial`, then the deferred hardware writes
      have hpn : ¬ ∀ d, (ι.pc d).pend = none := fun h => hb (h c)
      obtain ⟨hK, hG, hQ, hW⟩ := P.pending hpn
      have hKK : K' = K := hF.keep fun h => hb h.1
      have hmg : ι'.mem = ι.mem ∧ ι'.gh = ι.gh := by
        rcases hst.memgh with h | h | h
        · exact h
        · exact absurd (IPc.isLoc_pend h) hb
        · exact absurd h.1 hb
      have hsv : (ι.pc c).atSv := IPc.holds_atSv hD.1
      have hall : ∀ d, (ι'.pc d).pend = none := by
        intro d
        by_cases hdc : d = c
        · rw [hdc]; exact ha
        · rw [hoth d hdc]; exact R.pendOnly hsv d hdc
      obtain ⟨p, hsp⟩ : ∃ p, s.ph c = .ser p := by rw [R.ph c]; exact holds_phOf hD.1 hD.2.1
      -- the model: `serial` from `s` to `s1` at the memory the body left, then the writes
      obtain ⟨hst1, hmb, R2⟩ : StepR (· ∈ K.user) s c s1 ∧ s1.mem = hqBase Qh ι.mem ∧
          Rel [] ι' (hwRun s1 Qh) := by
        rcases hR with R1 | ⟨-, hmb, R2⟩
        · have hQ0 := R1.qE hall
          subst hQ0
          rcases h1 with rfl | h1
          · have := R1.ph c; rw [hsp, hD.2.2] at this; cases this
          · exact ⟨h1, (by rw [R1.memE hall, hmg.1]; rfl), R1⟩
        · rcases h1 with rfl | h1
          · have := R2.ph c; rw [(hwRun_fix _ Qh).2.2.2.2.1, hsp, hD.2.2] at this; cases this
          · exact ⟨h1, hmb, R2⟩
      have hS : SerStep s c := ⟨R.gate.trans hD.2.1, (R.hold c).mpr hD.1⟩
      have hf := hwRun_fix s1 Qh
      have hgs : ghOf s1 = ghP K (hqBase Qh ι.mem) := by rw [← hf.2.2.2.2.2, R2.gh hall, hmg.2, hG]
      have hMs : MapsPA K s1 :=
        ⟨congrArg Prod.fst hgs, congrArg (fun g => g.2.1) hgs, by rw [hmb]; exact congrArg (fun g => g.2.2) hgs⟩
      have hF1 : Fl4StepPA Q LP s Km c s1 K :=
        ⟨fun p' hp' => (by rw [stepR_ser_idle hsp hS.1 hst1] at hp'; cases hp'),
          fun p0 k W hph => (by rw [hsp] at hph; cases hph),
          fun _ => ⟨hK, hMs, by rw [hmb]; exact hQ⟩, fun h => absurd hS h⟩
      obtain ⟨⟨p', m0⟩, hpm⟩ := Option.ne_none_iff_exists'.mp hb
      obtain ⟨-, mb, -, hch⟩ := R.memP c p' m0 hpm
      have htk : ∀ d l, l ∉ (ι.pc d).taken := fun d l hl => R.clo hD.2.1 d (by
        revert hl; cases ι.pc d <;> simp [IPc.taken, IPc.isLoc])
      have hlk : ∀ l, s1.lk l = none := fun l => by
        rw [stepR_ser_lk hsp hst1]; exact R.lk_free fun d => htk d l
      exact ⟨hwRun s1 Qh, K, [],
        replay_execPAR hch hW (hmb.trans hch.base.symm) hlk (.step hx (stepR_U hst1 fun h => by
          rw [hsp] at h; exact (Phase.ser_not_loc _ h).elim) hF1),
        R2, I', ⟨fun _ => hKK.symm, fun h => absurd hall h⟩⟩
    · -- neither: the layout is kept, the pending status too
      have hKK : K' = K := hF.keep hnB
      have R1 : Rel Qh ι' s1 := hR.elim id fun h => absurd h.1 hnD
      have hsame : ∀ d, ((ι'.pc d).pend = none ↔ (ι.pc d).pend = none) := fun d => by
        by_cases hdc : d = c
        · rw [hdc]; exact hiff
        · rw [hoth d hdc]
      have hKm : (ι.pc c).isLoc → Km = K := fun hl => P.nopend (R.nopend hl)
      have hx' : ExecPAR Q LP s0 K0 s1 Km := by
        rcases h1 with rfl | h1
        · exact hx
        · refine .step hx (stepR_U h1 fun hl => ?_)
            (fl4Step_of R R1 hF hKm fun hs => hnD (serStep_dec R R1 h1 hs.1 hs.2))
          rw [hKm (isLoc_of_phOf (by rw [← R.ph c]; exact hl))]
      refine ⟨s1, Km, Qh, hx', R1, I', ⟨fun h => ?_, fun h => ?_⟩⟩
      · rw [hKK]; exact P.nopend fun d => (hsame d).mp (h d)
      · have hpn : ¬ ∀ d, (ι.pc d).pend = none := fun h' => h fun d => (hsame d).mpr (h' d)
        obtain ⟨hK, hG, hQ, hW⟩ := P.pending hpn
        have hmg : ι'.mem = ι.mem ∧ ι'.gh = ι.gh := by
          rcases hst.memgh with h' | h' | h'
          · exact h'
          · exact absurd (R.nopend h') hpn
          · exact absurd h' hnB
        rw [hKK, hmg.1, hmg.2]; exact ⟨hK, hG, hQ, hW⟩

/-- **The runtime is serializable**: from boot (`IInit`, the lock table clear, ghost maps of a layout `K0` with
`ROKP` [J] and the epoch predicate at the boot memory), wherever a runtime execution satisfying the step premises
(`IExecPA`, hardware writes included) reaches a state with no local path in progress and no serial body pending, its
memory is what running the completed entries one after another, in completion order, produces from the boot memory
(`s.log`, the hardware writes included as entries of their own; a speculative read returning any value, as in
`Serial`). -/
theorem serializable_implPA {Q : KLayoutP → (U64 → U64) → Prop} {J : Type} (LP : PathsPA J) {idx : U64 → E}
    {maxHeld : ℕ} {ι0 ι : ICfg U64 U64 U64 U64 E} {K0 K : KLayoutP}
    (hι : IInit ι0) (htb : ∀ e, ι0.tbl e = none) (hK0 : ROKP K0) (hgh : ι0.gh = ghP K0 ι0.mem)
    (hQ0 : Q K0 ι0.mem) (h : IExecPA Q LP idx maxHeld ι0 K0 ι K) (hq : ∀ d, ¬ (ι.pc d).isLoc)
    (hpd : ∀ d, (ι.pc d).pend = none) :
    ∃ s : Cfg U64 U64 U64 U64, ExecPAR Q LP (bootCfg ι0) K0 s K ∧ Rel [] ι s ∧ RunAll s.log ι0.mem ι.mem := by
  obtain ⟨s, Km, Qh, hx, R, -, P⟩ := impl_execPA (idx := idx) (s0 := bootCfg ι0) hι htb rfl rfl (fun _ => rfl)
    (fun _ => rfl) rfl rfl h
  have hQ := R.qE hpd
  subst hQ
  have hK : Km = K := P.nopend hpd
  rw [hK] at hx
  have hM0 : MapsPA K0 (bootCfg ι0) :=
    ⟨congrArg Prod.fst hgh, congrArg (fun g => g.2.1) hgh, congrArg (fun g => g.2.2) hgh⟩
  have hnl : NoLoc s := fun d hd => hq d (isLoc_of_phOf (by rw [← R.ph d]; exact hd))
  refine ⟨s, hx, R, ?_⟩
  rw [← R.memE hpd]
  exact serializable_e2ePAR (s0 := bootCfg ι0) LP ⟨rfl, fun d h => h⟩ (fun d p hd => by cases hd) hK0 hM0 hQ0 hx hnl

end
end Fl4ProofsA64.P2.GateExecA
