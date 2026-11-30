/-
# P2 (AArch64 top, stage 2): **the A64 `liftV`**, a local path for `own` as one for the rule-7/8 map

x86_64 lifts its `own`-level paths to `ownV` by cutting the read set (`E2EVCutP.LocalPath.cutV`, `rsV`) and then
`E2EV.LocalPath.liftV` (the write set is kept: under x86_64's rule 7 a word a path may write under `own` is never a
VCPU word). On AArch64 rule 8 also moves the registers and FP/SIMD image of a bound guest from its home core to
`lock (vcpuOf t)`, and those words are in the maximal `own` write sets (`VmWS`, `MaxW`), so the lift cuts **both**
sets (`AvoidWA`'s module docstring):

* read set `rsE VDataA RS` (= `rs7 Vc (rsW K vcpuOf RS)`, `rs7_rsW_eq`): `RS` without rule-7 / rule-8 lock words;
* write set `wsW K Vc vcpuOf WS`: `WS` without rule-7 / rule-8 words; `DecSet` unchanged (`AvoidW7.ds`: no such
  word);
* entry facts `PreQ Pre VQ`: the path's `Pre` with `VcEnt` / `VcOut` (`VQ`), which `AvoidW7` / `AvDecA` take at the
  entry (the start premise `Fl4StepVA.start` [P] provides them with the path's own).

The generic part (any cut predicate `E`, any extra entry condition `Q`, any write cut `WS' ⊆ WS`) is x86_64's
`E2EVCutP` argument (`alt_back`, `dec_within`, `acc_within`, `back_within`, `cut_read_aligned`, `cut_once`,
`stepOK_agoff`, `cut_dec_alt`) restated over `E` / `Q` / `WS'` (`…E` names), on the generated `P2/E2EVCut.lean`
(`AgOff`, `sim_off`, `sim_offM`, `sim_offO`, `guard_of_within`, `mguard_of_withinM`). Then:

* `WithinM.mono`, `interp_mguard_monoA` (x86_64 `E2EV.interp_mguard_mono`, here via `interp_mguard` /
  `mguard_of_withinM`);
* **`LocalPath.cutLiftVA`**: from `P : LocalPath (own K) …`, `AvoidW7` (the accepted runs at the cut sets),
  `AvDecA` (the declines read no cut word), `prog` [P] (the path's program premise at the cut set's alternatives:
  x86_64 `AvoidV.prog`; for a path built with `IsProg.on` it is `IsProg.on` again), `vqU` [J] (an aligned user
  write keeps `VcEnt` / `VcOut`), a `LocalPath ow …` for every map of `OwnVSpec`'s shape (`P2/OwnVA.lean`).
  Obligations: `acc` = `AvoidW7.acc`; `dec_alt` = `cut_dec_altE` and `own`'s check lifted (`stepOKV_of_stepOKA`);
  `read_own` by `rpermV_cut`; `write_own` by `wpermV_ncW` (`wsW` words and `AvoidW7.ds`); `move` lifted; the side
  conditions and `ReadOnce` by `cut_read_alignedE` / `cut_onceE`.

Premises: `RegionOK` / `UserOK` / `VcNone` [J]; `OwnVSpec` (the map instance); per path `AvoidW7`, `AvDecA`, `prog`
[P], `vqU` [J].
-/
import Fl4ProofsA64.P2.E2EVCut
import Fl4ProofsA64.P2.OwnVA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2E Fl4ProofsA64.P2.E2EV
open Fl4ProofsA64.P2.AvoidWA
open Fl4ProofsA64.P2.OwnMap (KLayout own RegionOK DecW)
open Fl4Proofs.P2.Serial (Owner ClsOwner)

noncomputable section
open Classical

/-! ## Monotone per-write checks -/

section mono
variable {S A X : Type} {st : machine.Store S} {ar : machine.Arch A}

theorem WithinM.mono {Q Q' : S → S → Prop} (hQ : ∀ x y, Q x y → Q' x y) (p : SProg X) :
    ∀ (s : S) (a : A), WithinM st ar Q p s a → WithinM st ar Q' p s a := by
  induction p with
  | ret x => intros; trivial
  | err e => intros; trivial
  | rd q k ih => intro s a h; simp only [WithinM] at h ⊢; exact fun v hv => ih v s a (h v hv)
  | rdp q k ih => intro s a h; simp only [WithinM] at h ⊢; exact fun v hv => ih v s a (h v hv)
  | wr q v k ih =>
    intro s a h; simp only [WithinM] at h ⊢
    exact fun s' hs => ⟨hQ _ _ (h s' hs).1, ih s' a (h s' hs).2⟩
  | zero q n k ih =>
    intro s a h; simp only [WithinM] at h ⊢
    exact fun s' hs => ⟨hQ _ _ (h s' hs).1, ih s' a (h s' hs).2⟩
  | clr q n k ih =>
    intro s a h; simp only [WithinM] at h ⊢
    exact fun s' hs => ⟨hQ _ _ (h s' hs).1, ih s' a (h s' hs).2⟩
  | ksb k ih => intro s a h; simp only [WithinM] at h ⊢; exact fun v hv => ih v s a (h v hv)
  | cpu k ih => intro s a h; simp only [WithinM] at h ⊢; exact fun v hv => ih v s a (h v hv)
  | masks k ih => intro s a h; simp only [WithinM] at h ⊢; exact fun v hv => ih v s a (h v hv)
  | arch op k ih => intro s a h; simp only [WithinM] at h ⊢; exact fun v a' hv => ih v s a' (h v a' hv)

/-- A run that passes `mguard`'s check `Q` passes every weaker check `Q'`. -/
theorem interp_mguard_monoA [LawfulStore st] {Q Q' : S → S → Prop} (hQ : ∀ x y, Q x y → Q' x y) (p : SProg X)
    (s : S) (a : A) (r : X × S × A) (h : interp (mguard st Q) ar p s a = ok r) : interp (mguard st Q') ar p s a = ok r := by
  obtain ⟨h1, h2⟩ := interp_mguard p s a r h
  exact mguard_of_withinM p s a r h1 (WithinM.mono hQ p s a h2)

end mono

/-! ## The generic cut, over a cut predicate `E`, an entry condition `Q` and a write cut `WS'` -/

/-- The read set without the words of `E`. -/
def rsE {S : Type} (E : U64 → Prop) (RS : S → U64 → Prop) (s : S) (x : U64) : Prop := RS s x ∧ ¬ E x

/-- `Pre` with the extra entry condition `Q`. -/
def PreQ {S : Type} (Pre Q : S → Prop) (s : S) : Prop := Pre s ∧ Q s

/-- Aligned words outside `E`. -/
def GE (E : U64 → Prop) (b : U64) : Prop := Aligned b ∧ ¬ E b

/-- The states the cut path's program premise covers: alternatives of an entry for the old read set, or of an
entry with `Q` for the cut one. -/
def AltCutE {S : Type} (E : U64 → Prop) (st : machine.Store S) [LawfulStore st] (Pre Q : S → Prop)
    (RS : S → U64 → Prop) (cls : U64 → U64 → U64) (ko : U64 → ClsOwner U64) (User : U64 → Prop) (σ : S) : Prop :=
  AltOf st Pre RS cls ko User σ ∨ AltOf st (PreQ Pre Q) (rsE E RS) cls ko User σ

section cut
variable {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64} {User : U64 → Prop}
  {S A X : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}
  {F : ∀ {A : Type}, machine.Arch A → machine.Store S → S → A → Result (X × S × A)}
  {p : SProg X} {Acc : X → Prop} {Locks : S → U64 → Prop} {Pre Q : S → Prop}
  {RS WS WS' DS : S → U64 → Prop} {E : U64 → Prop}
  {ow0 : (U64 → U64) → U64 → Owner U64 U64}

/-- An accepted run from an entry with `Q` is a run on the store guarded to the cut sets. -/
def AvAccE (E : U64 → Prop) (Q : S → Prop) (st : machine.Store S) (F : machine.Store S → S → A → Result (X × S × A))
    (Acc : X → Prop) (Pre : S → Prop) (RS WS' : S → U64 → Prop) : Prop :=
  ∀ s a r, Pre s → Q s → F st s a = ok r → Acc r.1 → F (guard st (rsE E RS s) (WS' s)) s a = ok r

/-- From every alternative (for the old read set) of a declining entry with `Q`, the run reads no `E` word. -/
def AvDecE (E : U64 → Prop) (Q : S → Prop) (st : machine.Store S) [LawfulStore st]
    (F : machine.Store S → S → A → Result (X × S × A)) (Acc : X → Prop) (cls : U64 → U64 → U64)
    (ko : U64 → ClsOwner U64) (User : U64 → Prop) (Pre : S → Prop) (RS : S → U64 → Prop) : Prop :=
  ∀ s a r, Pre s → Q s → F st s a = ok r → ¬ Acc r.1 → ∀ s' r', Alt st (RS s) cls ko User s s' →
    F st s' a = ok r' → F (guard st (fun b => ¬ E b) (fun _ => True)) s' a = ok r'

theorem alt_backE (Sd : PathSide st (F ar) cls ko User Locks Pre RS WS DS) (hmk : MasksWr st) {s s' : S}
    (hs : Pre s) (hA : Alt st (rsE E RS s) cls ko User s s') :
    ∃ s'', Alt st (RS s) cls ko User s s'' ∧ AgOff st E s' s'' := by
  let D : Set U64 := {x | Aligned x ∧ RS s x ∧ E x}
  let l := (Set.toFinite D).toFinset.toList
  have hl : ∀ x, x ∈ l ↔ x ∈ D := fun x => by
    simp only [l, Finset.mem_toList, Set.Finite.mem_toFinset]
  have hla : ∀ x ∈ l, Aligned x := fun x hx => ((hl x).mp hx).1
  have hm := wrs_mem st (ν := L.mem s) l s' hla
  obtain ⟨c1, c2, c3⟩ := wrs_const st (ν := L.mem s) hmk l s'
  refine ⟨wrs st (L.mem s) l s', ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨c1.symm, c2.symm, c3.symm, ?_⟩⟩
  · rw [c1, hA.cpu]
  · rw [c2, hA.ksb]
  · rw [c3, hA.masks]
  · intro x hx
    have ha := Sd.rs_aligned s x hs hx
    rw [hm x ha]
    split_ifs with h
    · rfl
    · have hv : ¬ E x := fun hv => h ((hl x).mpr ⟨ha, hx, hv⟩)
      exact hA.read x ⟨hx, hv⟩
  · intro x hx hu hk
    have ha : Aligned x := Sd.ko_aligned x (by rcases hk with h | h <;> rw [h] <;> intro e <;> cases e)
    have hnl : x ∉ l := fun h => hx ((hl x).mp h).2.1
    rw [hm x ha, if_neg hnl]
    exact hA.clsEq x (fun h => hx h.1) hu hk
  · intro b hb hv
    have hnl : b ∉ l := fun h => hv ((hl b).mp h).2.2
    rw [hm b hb, if_neg hnl]

theorem dec_withinE (hp : IsProgOn (F ar) ar st (AltCutE E st Pre Q RS cls ko User) p)
    (O : PathObl st (F ar) Acc ow0 cls ko User Locks Pre RS WS DS)
    (Sd : PathSide st (F ar) cls ko User Locks Pre RS WS DS) (hD : AvDecE E Q st (F ar) Acc cls ko User Pre RS)
    {s s'' : S} {a : A} {r r'' : X × S × A} (hs : Pre s) (hq : Q s) (h : F ar st s a = ok r) (hd : ¬ Acc r.1)
    (hA : Alt st (RS s) cls ko User s s'') (h'' : F ar st s'' a = ok r'') :
    Within st ar (GE E) (DS s) p s'' a := by
  have e := fun (st' : machine.Store S) (N : Narrow st st') => hp st' N s'' (.inl ⟨s, hs, hA⟩) a
  have w1 := (interp_guard p s'' a r'' ((e _ (Narrow.guard _ _ _)).symm.trans
    (hD s a r hs hq h hd s'' r'' hA h''))).2
  have w2 := (interp_guard p s'' a r'' ((e _ (Narrow.guard _ _ _)).symm.trans
    (Sd.read_aligned s s'' a r'' hs hA h''))).2
  have w3 := (interp_guard p s'' a r'' ((e _ (Narrow.guard _ _ _)).symm.trans
    (O.dec_alt s a r hs h hd s'' r'' hA h'').2.1)).2
  exact Within.mono (fun b hb => ⟨hb.1.2, hb.1.1⟩) (fun b hb => hb.2) p s'' a
    (within_and p s'' a (within_and p s'' a w1 w2) w3)

theorem acc_withinE (hp : IsProgOn (F ar) ar st (AltCutE E st Pre Q RS cls ko User) p)
    (O : PathObl st (F ar) Acc ow0 cls ko User Locks Pre RS WS DS)
    (Sd : PathSide st (F ar) cls ko User Locks Pre RS WS DS) (hN : ReadOnce st ar p cls ko User Pre RS)
    (hmk : MasksWr st) (hWS : ∀ s x, WS' s x → WS s x) (hAc : AvAccE E Q st (F ar) Acc Pre RS WS')
    {s s'' : S} {a : A} {r : X × S × A} (hs : Pre s) (hq : Q s) (h : F ar st s a = ok r) (hac : Acc r.1)
    (hA : Alt st (RS s) cls ko User s s'') :
    Within st ar (GE E) (WS s) p s'' a := by
  have e := fun (st' : machine.Store S) (N : Narrow st st') (σ : S) (g : AltCutE E st Pre Q RS cls ko User σ) =>
    hp st' N σ g a
  have w := (interp_guard p s a r ((e _ (Narrow.guard _ _ _) s (.inl (AltOf.pre hs))).symm.trans
    (hAc s a r hs hq h hac))).2
  have hO := hN s s a r hs (Alt.refl (R := RS s) (cls := cls) (ko := ko) (User := User) s)
    ((e st (Narrow.self st) s (.inl (AltOf.pre hs))).symm.trans h)
  have hAg : AgOff st (fun b => ¬ RS s b) s'' s :=
    ⟨hA.cpu, hA.ksb, hA.masks, fun b _ hb => hA.read b (not_not.mp hb)⟩
  have w' := (sim_off hmk (G := rsE E RS s) (W := WS' s)
    (fun b hb => ⟨Sd.rs_aligned s b hs hb.1, not_not.mpr hb.1⟩)
    (fun b hb => O.aligned s b hs (Or.inl (hWS s b hb))) p s'' s a ∅ ∅ hAg w hO).1
  exact Within.mono (fun b hb => ⟨Sd.rs_aligned s b hs hb.1, hb.2⟩) (fun b hb => hWS s b hb) p s'' a w'

/-- The run from a written-back state reads only `GE` words and writes only `WS s` / `DS s`. -/
theorem back_withinE (hp : IsProgOn (F ar) ar st (AltCutE E st Pre Q RS cls ko User) p)
    (O : PathObl st (F ar) Acc ow0 cls ko User Locks Pre RS WS DS)
    (Sd : PathSide st (F ar) cls ko User Locks Pre RS WS DS) (hN : ReadOnce st ar p cls ko User Pre RS)
    (hT : ∀ s a, ∃ r, F ar st s a = ok r) (hmk : MasksWr st) (hWS : ∀ s x, WS' s x → WS s x)
    (hAc : AvAccE E Q st (F ar) Acc Pre RS WS') (hD : AvDecE E Q st (F ar) Acc cls ko User Pre RS)
    {s s'' : S} {a : A} (hs : Pre s) (hq : Q s) (hA : Alt st (RS s) cls ko User s s'') :
    Within st ar (GE E) (fun b => WS s b ∨ DS s b) p s'' a := by
  obtain ⟨r, h⟩ := hT s a
  by_cases hac : Acc r.1
  · exact Within.mono (fun _ h => h) (fun _ h => Or.inl h) p s'' a
      (acc_withinE hp O Sd hN hmk hWS hAc hs hq h hac hA)
  · obtain ⟨r'', h''⟩ := hT s'' a
    exact Within.mono (fun _ h => h) (fun _ h => Or.inr h) p s'' a (dec_withinE hp O Sd hD hs hq h hac hA h'')

theorem ge_ok : ∀ b, GE E b → Aligned b ∧ ¬ E b := fun _ h => h

/-- **`read_aligned` for the cut set.** -/
theorem cut_read_alignedE (hp : IsProgOn (F ar) ar st (AltCutE E st Pre Q RS cls ko User) p)
    (O : PathObl st (F ar) Acc ow0 cls ko User Locks Pre RS WS DS)
    (Sd : PathSide st (F ar) cls ko User Locks Pre RS WS DS) (hN : ReadOnce st ar p cls ko User Pre RS)
    (hT : ∀ s a, ∃ r, F ar st s a = ok r) (hmk : MasksWr st) (hWS : ∀ s x, WS' s x → WS s x)
    (hAc : AvAccE E Q st (F ar) Acc Pre RS WS') (hD : AvDecE E Q st (F ar) Acc cls ko User Pre RS)
    (s s' : S) (a : A) (r' : X × S × A) (hs : PreQ Pre Q s) (hA : Alt st (rsE E RS s) cls ko User s s')
    (h' : F ar st s' a = ok r') : F ar (guard st (fun b => Aligned b) (fun _ => True)) s' a = ok r' := by
  have e := fun (st' : machine.Store S) (N : Narrow st st') (σ : S) (g : AltCutE E st Pre Q RS cls ko User σ) =>
    hp st' N σ g a
  obtain ⟨s'', hA'', hAg⟩ := alt_backE Sd hmk hs.1 hA
  obtain ⟨r'', h''⟩ := hT s'' a
  have hO := hN s s'' a r'' hs.1 hA'' ((e st (Narrow.self st) s'' (.inl ⟨s, hs.1, hA''⟩)).symm.trans h'')
  have w := (sim_off hmk ge_ok (fun b hb => hb.elim (fun h => O.aligned s b hs.1 (Or.inl h))
    (fun h => O.aligned s b hs.1 (Or.inr h))) p s' s'' a ∅ ∅ hAg
    (back_withinE hp O Sd hN hT hmk hWS hAc hD hs.1 hs.2 hA'') hO).1
  exact (e _ (Narrow.guard _ _ _) s' (.inr ⟨s, hs, hA⟩)).trans (guard_of_within p s' a r'
      ((e st (Narrow.self st) s' (.inr ⟨s, hs, hA⟩)).symm.trans h')
    (Within.mono (fun b hb => hb.1) (fun _ _ => trivial) p s' a w))

/-- **`ReadOnce` for the cut set.** -/
theorem cut_onceE (hp : IsProgOn (F ar) ar st (AltCutE E st Pre Q RS cls ko User) p)
    (O : PathObl st (F ar) Acc ow0 cls ko User Locks Pre RS WS DS)
    (Sd : PathSide st (F ar) cls ko User Locks Pre RS WS DS) (hN : ReadOnce st ar p cls ko User Pre RS)
    (hT : ∀ s a, ∃ r, F ar st s a = ok r) (hmk : MasksWr st) (hWS : ∀ s x, WS' s x → WS s x)
    (hAc : AvAccE E Q st (F ar) Acc Pre RS WS') (hD : AvDecE E Q st (F ar) Acc cls ko User Pre RS) :
    ReadOnce st ar p cls ko User (PreQ Pre Q) (rsE E RS) := by
  intro s s' a r' hs hA _
  have e := fun (st' : machine.Store S) (N : Narrow st st') (σ : S) (g : AltCutE E st Pre Q RS cls ko User σ) =>
    hp st' N σ g a
  obtain ⟨s'', hA'', hAg⟩ := alt_backE Sd hmk hs.1 hA
  obtain ⟨r'', h''⟩ := hT s'' a
  have hO := hN s s'' a r'' hs.1 hA'' ((e st (Narrow.self st) s'' (.inl ⟨s, hs.1, hA''⟩)).symm.trans h'')
  exact sim_offO ge_ok (fun b hb => hb.elim (fun h => O.aligned s b hs.1 (Or.inl h))
    (fun h => O.aligned s b hs.1 (Or.inr h))) hmk (R1 := rsE E RS s) (R2 := RS s)
    (fun q hq => ⟨fun h => h.1, fun h => ⟨h, hq.2⟩⟩) p s' s'' a ∅ ∅ hAg
    (back_withinE hp O Sd hN hT hmk hWS hAc hD hs.1 hs.2 hA'') hO

/-- **The per-write check is the same at two states equal off `E`**, for an ownership map that reads no `E`
word and value classes untracked on them. -/
theorem stepOK_agoffE {own : (U64 → U64) → U64 → Owner U64 U64}
    (hoc : ∀ m m' : U64 → U64, (∀ b, Aligned b → ¬ E b → m b = m' b) → own m = own m')
    (hko : ∀ x, E x → ko x = .free) (hka : ∀ x, ko x ≠ .free → Aligned x) (hmk : MasksWr st) {c : U64}
    {lk : U64 → Prop} {σ1 σ2 : S} (hA : AgOff st E σ1 σ2) {q v : U64} (hq : Aligned q)
    (h : StepOK own cls ko User c lk (L.mem σ2) (L.mem (L.wr σ2 q v))) :
    StepOK own cls ko User c lk (L.mem σ1) (L.mem (L.wr σ1 q v)) := by
  have hA' := hA.wr hmk hq v
  have oc : ∀ {τ1 τ2 : S}, AgOff st E τ1 τ2 → own (L.mem τ1) = own (L.mem τ2) := fun hh =>
    hoc _ _ fun b hb hE => hh.mem b hb hE
  refine ⟨fun x hx => ?_, fun x hx hu => ?_⟩
  · rw [oc hA, oc hA'] at hx ⊢; exact h.1 x hx
  · by_cases hf : ko x = .free
    · exact Or.inr (Or.inr hf)
    · have ha := hka x hf
      have hv : ¬ E x := fun hv => hf (hko x hv)
      rw [hA'.mem x ha hv, hA.mem x ha hv] at hx ⊢
      exact h.2 x hx hu

/-- **`dec_alt` for the cut set** (at `own`; `cutLiftVA` lifts its per-write check). -/
theorem cut_dec_altE (hoc : ∀ m m' : U64 → U64, (∀ b, Aligned b → ¬ E b → m b = m' b) → ow0 m = ow0 m')
    (hko : ∀ x, E x → ko x = .free)
    (hp : IsProgOn (F ar) ar st (AltCutE E st Pre Q RS cls ko User) p)
    (O : PathObl st (F ar) Acc ow0 cls ko User Locks Pre RS WS DS)
    (Sd : PathSide st (F ar) cls ko User Locks Pre RS WS DS) (hN : ReadOnce st ar p cls ko User Pre RS)
    (hT : ∀ s a, ∃ r, F ar st s a = ok r) (hmk : MasksWr st) (hD : AvDecE E Q st (F ar) Acc cls ko User Pre RS)
    (s : S) (a : A) (r : X × S × A) (hs : PreQ Pre Q s) (h : F ar st s a = ok r) (hd : ¬ Acc r.1)
    (s' : S) (r' : X × S × A) (hA : Alt st (rsE E RS s) cls ko User s s') (h' : F ar st s' a = ok r') :
    ¬ Acc r'.1 ∧ F ar (guard st (fun _ => True) (DS s)) s' a = ok r' ∧
      F ar (mguard st (fun x y => StepOK ow0 cls ko User (L.cpu s) (Locks s)
        (L.mem x) (L.mem y))) s' a = ok r' := by
  have e := fun (st' : machine.Store S) (N : Narrow st st') (σ : S) (g : AltCutE E st Pre Q RS cls ko User σ) =>
    hp st' N σ g a
  obtain ⟨s'', hA'', hAg⟩ := alt_backE Sd hmk hs.1 hA
  obtain ⟨r'', h''⟩ := hT s'' a
  obtain ⟨n1, n2, n3⟩ := O.dec_alt s a r hs.1 h hd s'' r'' hA'' h''
  have hO := hN s s'' a r'' hs.1 hA'' ((e st (Narrow.self st) s'' (.inl ⟨s, hs.1, hA''⟩)).symm.trans h'')
  have hW : ∀ b, DS s b → Aligned b := fun b hb => O.aligned s b hs.1 (Or.inr hb)
  have w := dec_withinE hp O Sd hD hs.1 hs.2 h hd hA'' h''
  have S1 := sim_off hmk ge_ok hW p s' s'' a ∅ ∅ hAg w hO
  obtain ⟨σ1', h1, -⟩ := S1.2 r'' ((e st (Narrow.self st) s'' (.inl ⟨s, hs.1, hA''⟩)).symm.trans h'')
  have er : r' = (r''.1, σ1', r''.2.2) := Result.ok_injective
    (((e st (Narrow.self st) s' (.inr ⟨s, hs, hA⟩)).symm.trans h').symm.trans h1)
  refine ⟨by rw [er]; exact n1, ?_, ?_⟩
  · exact (e _ (Narrow.guard _ _ _) s' (.inr ⟨s, hs, hA⟩)).trans (guard_of_within p s' a r'
      ((e st (Narrow.self st) s' (.inr ⟨s, hs, hA⟩)).symm.trans h')
      (Within.mono (fun _ _ => trivial) (fun _ h => h) p s' a S1.1))
  · have m2 := (interp_mguard p s'' a r'' ((e _ (Narrow.mguard _ _) s'' (.inl ⟨s, hs.1, hA''⟩)).symm.trans n3)).2
    have m1 := sim_offM hmk ge_ok hW
      (Q2 := fun x y => StepOK ow0 cls ko User (L.cpu s) (Locks s) (L.mem x) (L.mem y))
      (Q1 := fun x y => StepOK ow0 cls ko User (L.cpu s) (Locks s) (L.mem x) (L.mem y))
      (fun σ1 σ2 q v hh hq hQ => stepOK_agoffE hoc hko Sd.ko_aligned hmk hh (hW q hq) hQ)
      p s' s'' a ∅ ∅ hAg w hO m2
    exact (e _ (Narrow.mguard _ _) s' (.inr ⟨s, hs, hA⟩)).trans (mguard_of_withinM p s' a r'
      ((e st (Narrow.self st) s' (.inr ⟨s, hs, hA⟩)).symm.trans h') m1)

end cut

/-! ## The A64 lift -/

section lift
variable {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64} {ow : (U64 → U64) → U64 → Owner U64 U64}
  {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64} {User : U64 → Prop}

/-- The rule-7 / rule-8 read cut is the cut by `VDataA`. -/
theorem rs7_rsW_eq {R : U64 → Prop} :
    rs7 Vc (rsW K vcpuOf R) = fun x => R x ∧ ¬ VDataA K Vc vcpuOf x := by
  funext x
  exact propext ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h3 h2⟩,
    fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inr h)⟩, fun h => h2 (Or.inl h)⟩⟩

/-- The entry facts `AvoidW7` / `AvDecA` take: `VcEnt` and `VcOut`. -/
def VQ (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (P : LocalPath (own K) cls ko User) (s : P.S) : Prop :=
  VcQ K vcpuOf P s ∧ VcOutQ Vc P s

/-- `own`'s owners read no rule-7 / rule-8 lock word. -/
theorem own_congr_vd (hK : RegionOK K) (hU : UserOK K) (hVn : VcNone K Vc) (m m' : U64 → U64)
    (h : ∀ b, Aligned b → ¬ VDataA K Vc vcpuOf b → m b = m' b) : own K m = own K m' :=
  OwnMap.own_congr hK fun d hd => h d (OwnMap.decW_ok hU hd).1 (fun hv => vdata_nondec hK hVn hv hd)

/-- **The A64 `liftV`** (module docstring): `P` with its read set cut to `rs7 ∘ rsW`, its write set to `wsW`, its
entry facts with `VcEnt` / `VcOut`, as a local path of any map of `OwnVSpec`'s shape. Premises: `AvoidW7`,
`AvDecA`, `prog` [P] (the program premise at the cut set's alternatives), `vqU` [J] (an aligned user write keeps
`VcEnt` / `VcOut`; the words they read — the TCBs' `VCPU` words, the current-thread word, the ASID table — are no
user words, P1's typed heap). -/
def LocalPath.cutLiftVA (hS : OwnVSpec K Vc vcpuOf ow) (hK : RegionOK K) (hU : UserOK K) (hVn : VcNone K Vc)
    (hko : ∀ x, VDataA K Vc vcpuOf x → ko x = .free) (P : LocalPath (own K) cls ko User)
    (hW : AvoidW7 K Vc vcpuOf P) (hD : AvDecA K Vc vcpuOf P)
    (prog : IsProgOn (P.F P.ar) P.ar P.st
      (@AltOf P.S P.st P.L (PreQ P.Pre (VQ K Vc vcpuOf P)) (rsE (VDataA K Vc vcpuOf) P.RS) cls ko User) P.p)
    (vqU : ∀ s b v, P.Pre s → VQ K Vc vcpuOf P s → User b → Aligned b → VQ K Vc vcpuOf P (P.L.wr s b v)) :
    LocalPath ow cls ko User where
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
  Pre := PreQ P.Pre (VQ K Vc vcpuOf P)
  RS := rsE (VDataA K Vc vcpuOf) P.RS
  WS := fun s => wsW K Vc vcpuOf (P.WS s)
  DS := P.DS
  isProg := prog
  obl := by
    letI := P.L
    have hp : IsProgOn (P.F P.ar) P.ar P.st
        (AltCutE (VDataA K Vc vcpuOf) P.st P.Pre (VQ K Vc vcpuOf P) P.RS cls ko User) P.p :=
      fun st' N σ g a => g.elim (fun h => P.isProg st' N σ h a) (fun h => prog st' N σ h a)
    have hD' : AvDecE (VDataA K Vc vcpuOf) (VQ K Vc vcpuOf P) P.st (P.F P.ar) P.Acc cls ko User P.Pre P.RS :=
      fun s a r hp hq h hd s' r' hA h' => hD s a r hp hq.1 hq.2 h hd s' r' hA h'
    have mono : ∀ (lk : U64 → Prop) (s0 s : P.S) (a : P.A) r,
        AltCutE (VDataA K Vc vcpuOf) P.st P.Pre (VQ K Vc vcpuOf P) P.RS cls ko User s →
        P.F P.ar (mguard P.st (fun x y => StepOK (own K) cls ko User (P.L.cpu s0) lk
          (P.L.mem x) (P.L.mem y))) s a = ok r →
        P.F P.ar (mguard P.st (fun x y => StepOK ow cls ko User (P.L.cpu s0) lk (P.L.mem x) (P.L.mem y)))
          s a = ok r := by
      intro lk s0 s a r hG h
      have e1 := hp _ (Narrow.mguard P.st (fun x y => StepOK (own K) cls ko User (P.L.cpu s0) lk
        (P.L.mem x) (P.L.mem y))) s hG a
      have e2 := hp _ (Narrow.mguard P.st (fun x y => StepOK ow cls ko User (P.L.cpu s0) lk
        (P.L.mem x) (P.L.mem y))) s hG a
      exact e2.trans (interp_mguard_monoA (fun x y hq => stepOKV_of_stepOKA hS hq) P.p s a r (e1.symm.trans h))
    exact {
      acc := fun s a r hs h hac => by
        have e := hW.acc s a r hs.1 hs.2.1 hs.2.2 h hac
        rw [rs7_rsW_eq] at e
        exact e
      dec_alt := fun s a r hs h hd s' r' hA h' => by
        obtain ⟨n1, n2, n3⟩ := cut_dec_altE (own_congr_vd hK hU hVn) hko hp P.obl P.side P.once P.total
          P.masks hD' s a r hs h hd s' r' hA h'
        exact ⟨n1, n2, mono _ s s' a r' (.inr ⟨s, hs, hA⟩) n3⟩
      read_own := fun s x hs hr hu => rpermV_cut hS (P.obl.read_own s x hs.1 hr.1 hu)
        (fun h => hr.2 (Or.inr h)) (fun h => hr.2 (Or.inl h))
      write_own := fun s x hs hw hu => by
        rcases hw with hw | hw
        · exact wpermV_ncW hS (P.obl.write_own s x hs.1 (Or.inl hw.1) hu) hw.2
        · exact wpermV_ncW hS (P.obl.write_own s x hs.1 (Or.inr hw) hu) (hW.ds s x hs.1 hs.2.1 hw)
      aligned := fun s x hs hw => P.obl.aligned s x hs.1 (hw.imp (fun h => h.1) id)
      move := fun s a r hs h => mono _ s s a r (.inl (AltOf.pre hs.1)) (P.obl.move s a r hs.1 h) }
  side := by
    letI := P.L
    have hp : IsProgOn (P.F P.ar) P.ar P.st
        (AltCutE (VDataA K Vc vcpuOf) P.st P.Pre (VQ K Vc vcpuOf P) P.RS cls ko User) P.p :=
      fun st' N σ g a => g.elim (fun h => P.isProg st' N σ h a) (fun h => prog st' N σ h a)
    have hAc : AvAccE (VDataA K Vc vcpuOf) (VQ K Vc vcpuOf P) P.st (P.F P.ar) P.Acc P.Pre P.RS
        (fun s => wsW K Vc vcpuOf (P.WS s)) := fun s a r hs hq h hac => by
      have e := hW.acc s a r hs hq.1 hq.2 h hac
      rw [rs7_rsW_eq] at e
      exact e
    exact {
      read_aligned := cut_read_alignedE hp P.obl P.side P.once P.total P.masks (fun _ _ h => h.1) hAc
        (fun s a r hp hq h hd s' r' hA h' => hD s a r hp hq.1 hq.2 h hd s' r' hA h')
      rs_aligned := fun s x hs hr => P.side.rs_aligned s x hs.1 hr.1
      ko_aligned := P.side.ko_aligned
      user_free := fun s b v hs hb ha => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := P.side.user_free s b v hs.1 hb ha
        refine ⟨⟨h1, vqU s b v hs.1 hs.2 hb ha⟩, h2, ?_, ?_, h5⟩
        · funext x; unfold rsE; rw [h3]
        · show wsW K Vc vcpuOf (P.WS (P.L.wr s b v)) = wsW K Vc vcpuOf (P.WS s)
          rw [h4] }
  once := by
    letI := P.L
    have hp : IsProgOn (P.F P.ar) P.ar P.st
        (AltCutE (VDataA K Vc vcpuOf) P.st P.Pre (VQ K Vc vcpuOf P) P.RS cls ko User) P.p :=
      fun st' N σ g a => g.elim (fun h => P.isProg st' N σ h a) (fun h => prog st' N σ h a)
    have hAc : AvAccE (VDataA K Vc vcpuOf) (VQ K Vc vcpuOf P) P.st (P.F P.ar) P.Acc P.Pre P.RS
        (fun s => wsW K Vc vcpuOf (P.WS s)) := fun s a r hs hq h hac => by
      have e := hW.acc s a r hs hq.1 hq.2 h hac
      rw [rs7_rsW_eq] at e
      exact e
    exact cut_onceE hp P.obl P.side P.once P.total P.masks (fun _ _ h => h.1) hAc
      (fun s a r hp hq h hd s' r' hA h' => hD s a r hp hq.1 hq.2 h hd s' r' hA h')
  total := P.total
  masks := P.masks

end lift

end
end Fl4ProofsA64.P2.E2EVA
