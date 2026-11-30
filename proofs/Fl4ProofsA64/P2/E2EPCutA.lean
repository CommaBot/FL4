/-
# P2 (AArch64 integration, P2-A64X gen 18): **an `ownV` path as one for `ownP`** (`liftP`, `cutE`, `cutLiftP`)

The Architect's ruling of 05:59Z (route (b), step 1). The AArch64 counterpart of x86_64's `P2/E2EP.lean` lift
section and `P2/E2EPCut.lean`, over the AArch64 `ownV` (rules 7 / 8, `P2/OwnMapVcpu.lean`) and `ownP` (rule 9, the
leaf PTEs, `P2/OwnMapPte.lean`):

* **`NoPteRd`** (per path): no kernel word of the path's `ReadSet` is a PTE word; **`LocalPath.liftP`**: an `ownV`
  path with `NoPteRd` is an `ownP` path (writes by `wpermP_of_V`, per-write checks by `stepOKP_of_stepOKV`, reads by
  `rpermP_of_V`). The existing slots' read sets are maximal (every readable gate word, PTE words included), so they
  do not have `NoPteRd` themselves: they are cut first.
* **`AvoidE E P`** (per path; x86_64's `AvoidE`, here with the trivial entry condition of `E2EVCutA`'s generic
  lemmas): `acc` (an accepted run is a run on the store guarded to `rsE E RS s`), `dec` (from every alternative of a
  declining entry the run reads no `E` word), `prog` [P] (the program premise at the cut set's alternatives);
  **`LocalPath.cutE hoc hko P hAv`**: `P` with `ReadSet := rsE E P.RS` (the other fields kept), from `E2EVCutA`'s
  `cut_dec_altE` / `cut_read_alignedE` / `cut_onceE` at `Q := fun _ => True`, `WS' := WS`; `avoidE_of_noPre`
  (a path that never starts), **`avoidE_bot`** (`E = ⊥`: every path, from its own obligations).
* Rule 9 (`E := (· ∈ K.ptes)` on an `ownV` path at `K.toKLayoutV`): `ownV_ocP` (`ownV` reads no PTE word), `ko_pte`;
  **`AvoidP K P`** := `AvoidE (· ∈ K.ptes) P`; `avoidP_empty` (`K.ptes = ∅`: no premise); **`LocalPath.cutLiftP`**:
  the cut path has `NoPteRd` by definition, so `liftP` applies; `cutLiftP_startAt`: a start of the `ownV` path's cut
  is a start of its lift (same states, `Pre`, core, locks).

Premises: `RegionOKP` / `UserOKP` [J] (the layout); per lifted path `AvoidP` (a proof obligation of the slot, not a
premise of the top: the Architect's step 2 discharges it per slot from the generalised `AvoidWA` / `AvoidW7A`).
New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.OwnMapPte
import Fl4ProofsA64.P2.E2EVCutA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EPA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2E Fl4ProofsA64.P2.E2EV
  Fl4ProofsA64.P2.OwnMapV Fl4ProofsA64.P2.OwnMapP
open Fl4ProofsA64.P2.E2EVA (rsE PreQ AltCutE AvAccE AvDecE cut_dec_altE cut_read_alignedE cut_onceE
  interp_mguard_monoA)
open Fl4Proofs.P2.Serial (Owner ClsOwner)

noncomputable section
open Classical

/-! ## Lifting a local path from `ownV` to `ownP` -/

section lift
variable {K : KLayoutP} {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64} {User : U64 → Prop}

/-- **`NoPteRd`** (per path): no kernel word of the path's `ReadSet` is a PTE word. Vacuous at `K.ptes = ∅`
(`noPteRd_empty`); by definition for a PTE-cut path (`cutLiftP`). -/
def NoPteRd (K : KLayoutP) (P : LocalPath (ownV K.toKLayoutV) cls ko User) : Prop :=
  ∀ s x, P.Pre s → P.RS s x → ¬ User x → x ∉ K.ptes

theorem noPteRd_empty (h : K.ptes = ∅) (P : LocalPath (ownV K.toKLayoutV) cls ko User) : NoPteRd K P :=
  fun _ x _ _ _ => by rw [h]; exact Set.notMem_empty x

/-- **A local path for `ownV` is one for `ownP`**, given `NoPteRd`. -/
def LocalPath.liftP (hK : RegionOKP K) (P : LocalPath (ownV K.toKLayoutV) cls ko User)
    (hN : NoPteRd K P) : LocalPath (ownP K) cls ko User where
  S := P.S
  A := P.A
  X := P.X
  st := P.st
  L := P.L
  ar := P.ar
  F := P.F
  p := P.p
  Acc := P.Acc
  Locks := P.Locks
  Pre := P.Pre
  RS := P.RS
  WS := P.WS
  DS := P.DS
  isProg := P.isProg
  obl := by
    letI := P.L
    have mono : ∀ (cpu : U64) (lk : U64 → Prop) (s : P.S) (a : P.A) r,
        AltOf P.st P.Pre P.RS cls ko User s →
        P.F P.ar (mguard P.st (fun x y => StepOK (ownV K.toKLayoutV) cls ko User cpu lk
          (P.L.mem x) (P.L.mem y))) s a = ok r →
        P.F P.ar (mguard P.st (fun x y => StepOK (ownP K) cls ko User cpu lk (P.L.mem x) (P.L.mem y)))
          s a = ok r := by
      intro cpu lk s a r hG h
      have e1 := P.isProg _ (Narrow.mguard P.st (fun x y => StepOK (ownV K.toKLayoutV) cls ko User cpu lk
        (P.L.mem x) (P.L.mem y))) s hG a
      have e2 := P.isProg _ (Narrow.mguard P.st (fun x y => StepOK (ownP K) cls ko User cpu lk
        (P.L.mem x) (P.L.mem y))) s hG a
      exact e2.trans (interp_mguard_monoA (fun x y hq => stepOKP_of_stepOKV hq) P.p s a r (e1.symm.trans h))
    exact {
      acc := P.obl.acc
      dec_alt := fun s a r hp h hd s' r' hA h' => by
        obtain ⟨h1, h2, h3⟩ := P.obl.dec_alt s a r hp h hd s' r' hA h'
        exact ⟨h1, h2, mono _ _ _ _ _ ⟨s, hp, hA⟩ h3⟩
      read_own := fun s x hp hr hu => rpermP_of_V (hN s x hp hr hu) (P.obl.read_own s x hp hr hu)
      write_own := fun s x hp hw hu => wpermP_of_V hK (P.obl.write_own s x hp hw hu)
      aligned := P.obl.aligned
      move := fun s a r hp h => mono _ _ _ _ _ (AltOf.pre hp) (P.obl.move s a r hp h) }
  side := P.side
  once := P.once
  total := P.total
  masks := P.masks

end lift

/-! ## Cutting a path's read set off an excluded set `E` -/

section path
variable {own : (U64 → U64) → U64 → Owner U64 U64} {E : U64 → Prop} {cls : U64 → U64 → U64}
  {ko : U64 → ClsOwner U64} {User : U64 → Prop}

/-- **`AvoidE`** (per path): the path's runs read no `E` word (`acc`: the accepted run within `rsE E RS s`; `dec`:
the declining runs from every alternative of the old set outside `E`; `prog` [P]: the program premise at the cut
set's alternatives). `E2EVCutA`'s `AvAccE` / `AvDecE` at the trivial entry condition. -/
structure AvoidE (E : U64 → Prop) (P : LocalPath own cls ko User) : Prop where
  acc : AvAccE E (fun _ => True) P.st (P.F P.ar) P.Acc P.Pre P.RS P.WS
  dec : @AvDecE P.S P.A P.X E (fun _ => True) P.st P.L (P.F P.ar) P.Acc cls ko User P.Pre P.RS
  prog : IsProgOn (P.F P.ar) P.ar P.st (@AltOf P.S P.st P.L P.Pre (rsE E P.RS) cls ko User) P.p

theorem AvoidE.progCut {P : LocalPath own cls ko User} (hAv : AvoidE E P) :
    IsProgOn (P.F P.ar) P.ar P.st (@AltCutE P.S E P.st P.L P.Pre (fun _ => True) P.RS cls ko User) P.p :=
  fun st' N σ g a => g.elim (fun h => P.isProg st' N σ h a)
    (fun ⟨s, hs, hA⟩ => hAv.prog st' N σ ⟨s, hs.1, hA⟩ a)

/-- **The path with its read set cut to `rsE E RS`**, from `AvoidE`. -/
def LocalPath.cutE (hoc : ∀ m m' : U64 → U64, (∀ b, Aligned b → ¬ E b → m b = m' b) → own m = own m')
    (hko : ∀ x, E x → ko x = .free) (P : LocalPath own cls ko User) (hAv : AvoidE E P) :
    LocalPath own cls ko User where
  S := P.S
  A := P.A
  X := P.X
  st := P.st
  L := P.L
  ar := P.ar
  F := P.F
  p := P.p
  Acc := P.Acc
  Locks := P.Locks
  Pre := P.Pre
  RS := rsE E P.RS
  WS := P.WS
  DS := P.DS
  isProg := hAv.prog
  obl := by
    letI := P.L
    exact {
      acc := fun s a r hs h hac => hAv.acc s a r hs trivial h hac
      dec_alt := fun s a r hs h hd s' r' hA h' =>
        cut_dec_altE hoc hko hAv.progCut P.obl P.side P.once P.total P.masks hAv.dec s a r ⟨hs, trivial⟩ h hd
          s' r' hA h'
      read_own := fun s x hp hr hu => P.obl.read_own s x hp hr.1 hu
      write_own := P.obl.write_own
      aligned := P.obl.aligned
      move := P.obl.move }
  side := by
    letI := P.L
    exact {
      read_aligned := fun s s' a r' hs hA h' =>
        cut_read_alignedE hAv.progCut P.obl P.side P.once P.total P.masks (fun _ _ h => h) hAv.acc hAv.dec
          s s' a r' ⟨hs, trivial⟩ hA h'
      rs_aligned := fun s x hp hr => P.side.rs_aligned s x hp hr.1
      ko_aligned := P.side.ko_aligned
      user_free := fun s b v hp hb ha => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := P.side.user_free s b v hp hb ha
        refine ⟨h1, h2, ?_, h4, h5⟩
        funext x; unfold rsE; rw [h3] }
  once := by
    letI := P.L
    intro s s' a r' hs hA h'
    exact cut_onceE hAv.progCut P.obl P.side P.once P.total P.masks (fun _ _ h => h) hAv.acc hAv.dec
      s s' a r' ⟨hs, trivial⟩ hA h'
  total := P.total
  masks := P.masks

/-- **A path that never starts avoids every set.** -/
theorem avoidE_of_noPre {P : LocalPath own cls ko User} (h : ∀ s, ¬ P.Pre s) : AvoidE E P where
  acc s _ _ hs := absurd hs (h s)
  dec s _ _ hs := absurd hs (h s)
  prog _ _ _ g _ := absurd g.choose_spec.1 (h _)

theorem rsE_bot {S : Type} (RS : S → U64 → Prop) : rsE (fun _ => False) RS = RS := by
  funext s x; apply propext; exact ⟨fun h => h.1, fun h => ⟨h, id⟩⟩

/-- `guard st ⊤ ⊤` is the store itself, on every run that succeeds there (`read_aligned`'s form with no read
restriction). -/
theorem avDecE_bot {P : LocalPath own cls ko User} :
    @AvDecE P.S P.A P.X (fun _ => False) (fun _ => True) P.st P.L (P.F P.ar) P.Acc cls ko User P.Pre P.RS := by
  letI := P.L
  intro s a r hs _ h hd s' r' hA h'
  have hp := P.isProg
  have e1 := hp _ (Narrow.guard _ (fun b => ¬ False) (fun _ => True)) s' ⟨s, hs, hA⟩ a
  have e0 := hp _ (Narrow.self P.st) s' ⟨s, hs, hA⟩ a
  have hra := P.side.read_aligned s s' a r' hs hA h'
  have e2 := hp _ (Narrow.guard _ (fun b => Aligned b) (fun _ => True)) s' ⟨s, hs, hA⟩ a
  have w := (interp_guard P.p s' a r' (e2.symm.trans hra)).2
  exact e1.trans (guard_of_within P.p s' a r' (e0.symm.trans h')
    (Within.mono (fun _ _ => id) (fun _ h => h) P.p s' a w))

/-- **`E = ⊥`: every path avoids it**, from its own obligations. -/
theorem avoidE_bot (P : LocalPath own cls ko User) : AvoidE (fun _ => False) P where
  acc s a r hs _ h hac := by letI := P.L; rw [rsE_bot]; exact P.obl.acc s a r hs h hac
  dec := avDecE_bot
  prog := by rw [rsE_bot]; exact P.isProg

end path

/-! ## Rule 9: the PTE cut of an `ownV` path, lifted to `ownP` -/

section pte
variable {K : KLayoutP} {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64} {User : U64 → Prop}

/-- `ownV` reads no PTE word. -/
theorem ownV_ocP (hK : RegionOKP K) (hU : UserOKP K) :
    ∀ m m' : U64 → U64, (∀ b, Aligned b → ¬ b ∈ K.ptes → m b = m' b) →
      ownV K.toKLayoutV m = ownV K.toKLayoutV m' :=
  fun _ _ h => OwnMapV.ownV_congr hK.base fun d hd =>
    h d (OwnMap.decW_ok hU.base.base hd).1 (fun hp => pte_nondec hK hp hd)

/-- **`AvoidP`** (per path and layout): the `ownV` path's runs read no PTE word (`AvoidE` at the PTE set). -/
abbrev AvoidP (K : KLayoutP) (P : LocalPath (ownV K.toKLayoutV) cls ko User) : Prop := AvoidE (· ∈ K.ptes) P

theorem avoidP_empty (h : K.ptes = ∅) (P : LocalPath (ownV K.toKLayoutV) cls ko User) : AvoidP K P := by
  have e : (fun x => x ∈ K.ptes) = fun _ : U64 => False := by
    funext x; rw [h]; exact propext ⟨fun h' => Set.notMem_empty x h', False.elim⟩
  unfold AvoidP
  rw [e]; exact avoidE_bot P

/-- **An `ownV` path, its PTE words cut out of the read set, lifted to `ownP`**. -/
def LocalPath.cutLiftP (hK : RegionOKP K) (hU : UserOKP K) (hko : ∀ x, x ∈ K.ptes → ko x = .free)
    (P : LocalPath (ownV K.toKLayoutV) cls ko User) (hAv : AvoidP K P) : LocalPath (ownP K) cls ko User :=
  LocalPath.liftP hK (LocalPath.cutE (ownV_ocP hK hU) hko P hAv) (fun _ _ _ hr _ => hr.2)

/-- **Starting a cut-and-lifted path**: a state of the `ownV` path's `Pre` (with its core, locks and memory link)
starts its cut lift (same states, `Pre`, core, locks). -/
theorem cutLiftP_startAt (hK : RegionOKP K) (hU : UserOKP K) (hko : ∀ x, x ∈ K.ptes → ko x = .free)
    (P : LocalPath (ownV K.toKLayoutV) cls ko User) (hAv : AvoidP K P) {c : U64} {hs : U64 → Prop}
    {μ : U64 → U64} (σ : P.S) (a : P.A) (hP : P.Pre σ) (hc : P.L.cpu σ = c) (hl : P.Locks σ = hs)
    (hμ : ∀ x, Aligned x → ¬ User x → P.L.mem σ x = μ x) :
    ∃ q, StartAt (LocalPath.cutLiftP hK hU hko P hAv) c hs μ q :=
  ⟨_, σ, a, hP, hc, hl, hμ, rfl⟩

end pte

end
end Fl4ProofsA64.P2.E2EPA
