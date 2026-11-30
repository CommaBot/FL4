/-
# P2 (AArch64 integration, P2-A64X gen 18): **the route-C lift with an excluded set `Ex`** (`cutLiftVE`, `cutLiftPA`)

The Architect's ruling of 05:59Z, step 2 (route (b)): `AvoidW7` / `AvDecA` generalised to an arbitrary excluded set
`Ex` beside the rule-7 / rule-8 lock words, so that one no-excluded-read proof per path covers both the VCPU data
words and the PTE words. A route-C path (an `own`-level path, `P2/E2EFamVA.lean`'s `SlotCA`) is cut **once** by
`VEx := VDataA ∨ Ex`: its declines are then argued from the alternatives of its own (uncut) read set, as the
existing `AvDecA` proofs are (cutting by `VDataA` first and by the PTEs after would ask the PTE decline from the
alternatives of the already-cut set).

* **`VEx K Vc vcpuOf Ex`** := `VDataA K Vc vcpuOf ∨ Ex`; `own_congr_ve` (`own` reads no `VEx` word, given that no
  deciding word is an `Ex` word: `hExD`).
* **`CutOKE Ex K Vc vcpuOf P`** (`CutOK` with `Ex`): `ds` (`AvoidW7.ds`), `acc` (an accepted run from `Pre ∧ VcEnt ∧
  VcOut` on the store guarded to `rsE (VEx …) RS` / `wsW WS`), `dec` (a declining run's alternatives read no `VEx`
  word), `prog` [P] (the program premise at the cut set's alternatives), `vqU` [J] (an aligned user write keeps
  `VcEnt` / `VcOut`). At `Ex := ⊥` the fields are `AvoidW7` / `AvDecA` / `CutOK`'s up to `VDataA ∨ False ↔ VDataA`.
* **`LocalPath.cutLiftVE`**: `E2EVCutA.cutLiftVA` with the cut `VEx` (same proof, `E := VEx`), a local path of any
  map of `OwnVSpec`'s shape.
* **`LocalPath.cutLiftPA`**: at a rule-9 layout `K : KLayoutP` with `Ex := (· ∈ K.ptes)`: `cutLiftVE` for `ownV`
  (`vmapV`), then `LocalPath.liftP` (`P2/E2EPCutA.lean`), whose `NoPteRd` holds by the cut.
* **`SlotCP ι`**: a route-C slot of `vmapV` (`SlotCA vmapV ι`, its `Prem` and `path` unchanged) with a `CutOKE` at the
  PTE set for every rule-9 layout; `SlotCP.lift` (`PathsPA`), `SlotCP.startAt`.

(P2-A64X gen 19) The lift is stated once over the lifted path's entry condition `Qe` (beside `Pre`): **`CutOKG Ex K Vc
vcpuOf P Qe`** (`CutOKE`'s fields with `Qe s` for `VcEnt ∧ VcOut`), **`LocalPath.cutLiftVG`**, **`LocalPath.cutLiftPG`**,
**`SlotCPG`** (`Qe` per slot). `CutOKE.toG` (at `Qe := VQ`), and `cutLiftVE` / `cutLiftPA` / `SlotCP.lift` (same
statements) are their instances at `VQ`. The VM paths take `Qe := VQ ∧ TabNoEA` (`P2/CutVmP.lean`).

Premises: `RegionOKP` / `UserOKP` [J] (`ROKP`); per slot its `Prem` and the `CutOKE` fields (proved per path: `ds`,
`acc`, `dec` from the set-generic walks, `prog` by `IsProg.on`, `vqU` [J] as before). New module; no existing
statement changes.
-/
import Fl4ProofsA64.P2.E2EPA
import Fl4ProofsA64.P2.E2EFamVA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EPA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2E Fl4ProofsA64.P2.E2EV
  Fl4ProofsA64.P2.OwnMapV Fl4ProofsA64.P2.OwnMapP Fl4ProofsA64.P2.AvoidWA
open Fl4ProofsA64.P2.OwnMap (KLayout own RegionOK DecW)
open Fl4ProofsA64.P2.E2EVA (rsE PreQ AltCutE AvAccE AvDecE cut_dec_altE cut_read_alignedE cut_onceE
  interp_mguard_monoA VQ SlotCA)
open Fl4Proofs.P2.Serial (Owner ClsOwner)

noncomputable section
open Classical

/-- **The joint excluded set**: the rule-7 / rule-8 lock words and `Ex`. -/
def VEx (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (Ex : U64 → Prop) (b : U64) : Prop :=
  VDataA K Vc vcpuOf b ∨ Ex b

section lift
variable {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64} {ow : (U64 → U64) → U64 → Owner U64 U64}
  {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64} {User : U64 → Prop} {Ex : U64 → Prop}

/-- `own`'s owners read no `VEx` word (no deciding word is an `Ex` word). -/
theorem own_congr_ve (hK : RegionOK K) (hU : UserOK K) (hVn : VcNone K Vc) (hExD : ∀ d, DecW K d → ¬ Ex d)
    (m m' : U64 → U64) (h : ∀ b, Aligned b → ¬ VEx K Vc vcpuOf Ex b → m b = m' b) : own K m = own K m' :=
  OwnMap.own_congr hK fun d hd => h d (OwnMap.decW_ok hU hd).1
    (fun hv => Or.elim hv (fun hv => vdata_nondec hK hVn hv hd) (hExD d hd))

/-- **What the joint lift takes of a path** (`CutOK` with `Ex`; module docstring). -/
structure CutOKE (Ex : U64 → Prop) (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64)
    (P : LocalPath (own K) cls ko User) : Prop where
  ds : ∀ s x, P.Pre s → VcQ K vcpuOf P s → P.DS s x → NcW K Vc vcpuOf x
  acc : ∀ s a r, P.Pre s → VcQ K vcpuOf P s → VcOutQ Vc P s → P.F P.ar P.st s a = ok r → P.Acc r.1 →
    P.F P.ar (guard P.st (rsE (VEx K Vc vcpuOf Ex) P.RS s) (wsW K Vc vcpuOf (P.WS s))) s a = ok r
  dec : ∀ s a r, P.Pre s → VcQ K vcpuOf P s → VcOutQ Vc P s → P.F P.ar P.st s a = ok r → ¬ P.Acc r.1 →
    ∀ s' r', @Alt P.S P.st P.L (P.RS s) cls ko User s s' → P.F P.ar P.st s' a = ok r' →
      P.F P.ar (guard P.st (fun b => ¬ VEx K Vc vcpuOf Ex b) (fun _ => True)) s' a = ok r'
  /-- [P] the program premise at the cut set's alternatives. -/
  prog : IsProgOn (P.F P.ar) P.ar P.st
    (@AltOf P.S P.st P.L (PreQ P.Pre (VQ K Vc vcpuOf P)) (rsE (VEx K Vc vcpuOf Ex) P.RS) cls ko User) P.p
  /-- [J] an aligned user write keeps `VcEnt` / `VcOut`. -/
  vqU : ∀ s b v, P.Pre s → VQ K Vc vcpuOf P s → User b → Aligned b → VQ K Vc vcpuOf P (P.L.wr s b v)

/-- **`CutOKE` with the lifted path's entry condition `Qe`** (P2-A64X gen 19): the fields take `Qe s` where `CutOKE`'s
take `VcEnt` and `VcOut`, and `vqU` keeps `Qe`. -/
structure CutOKG (Ex : U64 → Prop) (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64)
    (P : LocalPath (own K) cls ko User) (Qe : P.S → Prop) : Prop where
  ds : ∀ s x, P.Pre s → Qe s → P.DS s x → NcW K Vc vcpuOf x
  acc : ∀ s a r, P.Pre s → Qe s → P.F P.ar P.st s a = ok r → P.Acc r.1 →
    P.F P.ar (guard P.st (rsE (VEx K Vc vcpuOf Ex) P.RS s) (wsW K Vc vcpuOf (P.WS s))) s a = ok r
  dec : ∀ s a r, P.Pre s → Qe s → P.F P.ar P.st s a = ok r → ¬ P.Acc r.1 →
    ∀ s' r', @Alt P.S P.st P.L (P.RS s) cls ko User s s' → P.F P.ar P.st s' a = ok r' →
      P.F P.ar (guard P.st (fun b => ¬ VEx K Vc vcpuOf Ex b) (fun _ => True)) s' a = ok r'
  /-- [P] the program premise at the cut set's alternatives. -/
  prog : IsProgOn (P.F P.ar) P.ar P.st
    (@AltOf P.S P.st P.L (PreQ P.Pre Qe) (rsE (VEx K Vc vcpuOf Ex) P.RS) cls ko User) P.p
  /-- [J] an aligned user write keeps `Qe`. -/
  vqU : ∀ s b v, P.Pre s → Qe s → User b → Aligned b → Qe (P.L.wr s b v)

/-- `CutOKE` is `CutOKG` at `Qe := VQ`. -/
theorem CutOKE.toG {P : LocalPath (own K) cls ko User} (C : CutOKE Ex K Vc vcpuOf P) :
    CutOKG Ex K Vc vcpuOf P (VQ K Vc vcpuOf P) where
  ds := fun s x hp hq => C.ds s x hp hq.1
  acc := fun s a r hp hq => C.acc s a r hp hq.1 hq.2
  dec := fun s a r hp hq => C.dec s a r hp hq.1 hq.2
  prog := C.prog
  vqU := C.vqU

/-- **The route-C lift with the joint cut `VEx` and the entry condition `Qe`** (`cutLiftVA`'s construction at
`E := VEx`, `Q := Qe`). -/
def LocalPath.cutLiftVG (hS : OwnVSpec K Vc vcpuOf ow) (hK : RegionOK K) (hU : UserOK K) (hVn : VcNone K Vc)
    (hExD : ∀ d, DecW K d → ¬ Ex d) (hko : ∀ x, VEx K Vc vcpuOf Ex x → ko x = .free)
    (P : LocalPath (own K) cls ko User) (Qe : P.S → Prop) (C : CutOKG Ex K Vc vcpuOf P Qe) :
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
  Pre := PreQ P.Pre Qe
  RS := rsE (VEx K Vc vcpuOf Ex) P.RS
  WS := fun s => wsW K Vc vcpuOf (P.WS s)
  DS := P.DS
  isProg := C.prog
  obl := by
    letI := P.L
    have hp : IsProgOn (P.F P.ar) P.ar P.st
        (AltCutE (VEx K Vc vcpuOf Ex) P.st P.Pre Qe P.RS cls ko User) P.p :=
      fun st' N σ g a => g.elim (fun h => P.isProg st' N σ h a) (fun h => C.prog st' N σ h a)
    have hD' : AvDecE (VEx K Vc vcpuOf Ex) Qe P.st (P.F P.ar) P.Acc cls ko User P.Pre P.RS :=
      fun s a r hp hq h hd s' r' hA h' => C.dec s a r hp hq h hd s' r' hA h'
    have mono : ∀ (lk : U64 → Prop) (s0 s : P.S) (a : P.A) r,
        AltCutE (VEx K Vc vcpuOf Ex) P.st P.Pre Qe P.RS cls ko User s →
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
      acc := fun s a r hs h hac => C.acc s a r hs.1 hs.2 h hac
      dec_alt := fun s a r hs h hd s' r' hA h' => by
        obtain ⟨n1, n2, n3⟩ := cut_dec_altE (own_congr_ve hK hU hVn hExD) hko hp P.obl P.side P.once P.total
          P.masks hD' s a r hs h hd s' r' hA h'
        exact ⟨n1, n2, mono _ s s' a r' (.inr ⟨s, hs, hA⟩) n3⟩
      read_own := fun s x hs hr hu => rpermV_cut hS (P.obl.read_own s x hs.1 hr.1 hu)
        (fun h => hr.2 (Or.inl (Or.inr h))) (fun h => hr.2 (Or.inl (Or.inl h)))
      write_own := fun s x hs hw hu => by
        rcases hw with hw | hw
        · exact wpermV_ncW hS (P.obl.write_own s x hs.1 (Or.inl hw.1) hu) hw.2
        · exact wpermV_ncW hS (P.obl.write_own s x hs.1 (Or.inr hw) hu) (C.ds s x hs.1 hs.2 hw)
      aligned := fun s x hs hw => P.obl.aligned s x hs.1 (hw.imp (fun h => h.1) id)
      move := fun s a r hs h => mono _ s s a r (.inl (AltOf.pre hs.1)) (P.obl.move s a r hs.1 h) }
  side := by
    letI := P.L
    have hp : IsProgOn (P.F P.ar) P.ar P.st
        (AltCutE (VEx K Vc vcpuOf Ex) P.st P.Pre Qe P.RS cls ko User) P.p :=
      fun st' N σ g a => g.elim (fun h => P.isProg st' N σ h a) (fun h => C.prog st' N σ h a)
    have hAc : AvAccE (VEx K Vc vcpuOf Ex) Qe P.st (P.F P.ar) P.Acc P.Pre P.RS
        (fun s => wsW K Vc vcpuOf (P.WS s)) := fun s a r hs hq h hac => C.acc s a r hs hq h hac
    exact {
      read_aligned := cut_read_alignedE hp P.obl P.side P.once P.total P.masks (fun _ _ h => h.1) hAc
        (fun s a r hp hq h hd s' r' hA h' => C.dec s a r hp hq h hd s' r' hA h')
      rs_aligned := fun s x hs hr => P.side.rs_aligned s x hs.1 hr.1
      ko_aligned := P.side.ko_aligned
      user_free := fun s b v hs hb ha => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := P.side.user_free s b v hs.1 hb ha
        refine ⟨⟨h1, C.vqU s b v hs.1 hs.2 hb ha⟩, h2, ?_, ?_, h5⟩
        · funext x; unfold rsE; rw [h3]
        · show wsW K Vc vcpuOf (P.WS (P.L.wr s b v)) = wsW K Vc vcpuOf (P.WS s)
          rw [h4] }
  once := by
    letI := P.L
    have hp : IsProgOn (P.F P.ar) P.ar P.st
        (AltCutE (VEx K Vc vcpuOf Ex) P.st P.Pre Qe P.RS cls ko User) P.p :=
      fun st' N σ g a => g.elim (fun h => P.isProg st' N σ h a) (fun h => C.prog st' N σ h a)
    have hAc : AvAccE (VEx K Vc vcpuOf Ex) Qe P.st (P.F P.ar) P.Acc P.Pre P.RS
        (fun s => wsW K Vc vcpuOf (P.WS s)) := fun s a r hs hq h hac => C.acc s a r hs hq h hac
    exact cut_onceE hp P.obl P.side P.once P.total P.masks (fun _ _ h => h.1) hAc
      (fun s a r hp hq h hd s' r' hA h' => C.dec s a r hp hq h hd s' r' hA h')
  total := P.total
  masks := P.masks


/-- **The route-C lift with the joint cut `VEx`** (`cutLiftVA`'s construction at `E := VEx`). -/
def LocalPath.cutLiftVE (hS : OwnVSpec K Vc vcpuOf ow) (hK : RegionOK K) (hU : UserOK K) (hVn : VcNone K Vc)
    (hExD : ∀ d, DecW K d → ¬ Ex d) (hko : ∀ x, VEx K Vc vcpuOf Ex x → ko x = .free)
    (P : LocalPath (own K) cls ko User) (C : CutOKE Ex K Vc vcpuOf P) : LocalPath ow cls ko User :=
  LocalPath.cutLiftVG hS hK hU hVn hExD hko P (VQ K Vc vcpuOf P) C.toG

end lift

/-! ## At a rule-9 layout: the PTE words as `Ex`, lifted to `ownP` -/

section pte
variable {K : KLayoutP} {m : U64 → U64}

/-- **A route-C path at a rule-9 layout, cut by `VDataA ∨ PTE` and lifted to `ownP`, with the entry condition
`Qe`** (module docstring). -/
def LocalPath.cutLiftPG (hK : ROKP K)
    (P : LocalPath (own K.toKLayout) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user))
    (Qe : P.S → Prop) (C : CutOKG (· ∈ K.ptes) K.toKLayout K.vcpus K.vcpuOf P Qe) :
    LocalPath (ownP K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) :=
  LocalPath.liftP hK.1
    (LocalPath.cutLiftVG (K := K.toKLayout) (Vc := K.vcpus) (vcpuOf := K.vcpuOf) (ow := ownV K.toKLayoutV)
      (vmapV.spec K.toKLayoutV hK.v) hK.1.base.base hK.2.base.base
      (vmapV.vn K.toKLayoutV hK.v) (fun _ hd hp => pte_nondec hK.1 hp hd)
      (fun x hx => OwnMap.ko_free_of_nondec hK.1.base.base
        (Or.elim hx (vdata_nondec hK.1.base.base (vmapV.vn K.toKLayoutV hK.v)) (pte_nondec hK.1)) m) P Qe C)
    (fun _ _ _ hr _ hp => hr.2 (Or.inr hp))

/-- **A route-C path at a rule-9 layout, cut by `VDataA ∨ PTE` and lifted to `ownP`** (module docstring). -/
def LocalPath.cutLiftPA (hK : ROKP K)
    (P : LocalPath (own K.toKLayout) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user))
    (C : CutOKE (· ∈ K.ptes) K.toKLayout K.vcpus K.vcpuOf P) :
    LocalPath (ownP K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) :=
  LocalPath.cutLiftPG hK P _ C.toG

/-- **A route-C slot of `vmapV` at the rule-9 layouts with an entry condition per path** (P2-A64X gen 19): the slot
with, wherever its `Prem` holds, an entry condition `Qe` and a `CutOKG` at the PTE set. -/
structure SlotCPG (ι : Type) : Type 1 where
  X : SlotCA vmapV ι
  Qe : ∀ i (K : KLayoutP) m (hK : ROKP K) (h : X.Prem i K.toKLayoutV m), (X.path i K.toKLayoutV m hK.v h).S → Prop
  E : ∀ i (K : KLayoutP) m (hK : ROKP K) (h : X.Prem i K.toKLayoutV m),
    CutOKG (· ∈ K.ptes) K.toKLayout K.vcpus K.vcpuOf (X.path i K.toKLayoutV m hK.v h) (Qe i K m hK h)

/-- The slot cut, lifted to `ownP`, completed by the empty path. -/
def SlotCPG.lift {ι : Type} (D : E2EA.DfltA) (Y : SlotCPG ι) : PathsPA ι :=
  fun i K m hK => if h : Y.X.Prem i K.toKLayoutV m then
      LocalPath.cutLiftPG hK (Y.X.path i K.toKLayoutV m hK.v h) (Y.Qe i K m hK h) (Y.E i K m hK h)
    else E2EA.LocalPath.void D (OwnMap.ko_aligned hK.1.base.base hK.2.base.base m)

theorem SlotCPG.lift_pos {ι : Type} (D : E2EA.DfltA) (Y : SlotCPG ι) {i : ι} {K : KLayoutP} {m : U64 → U64}
    {hK : ROKP K} (h : Y.X.Prem i K.toKLayoutV m) :
    Y.lift D i K m hK =
      LocalPath.cutLiftPG hK (Y.X.path i K.toKLayoutV m hK.v h) (Y.Qe i K m hK h) (Y.E i K m hK h) :=
  dif_pos h

/-- **Starting a slot at a rule-9 layout**: where its premises hold, a start state of the slot's path (its `Pre` with
`Qe`, core, locks, memory link) is a start of the lifted slot. -/
theorem SlotCPG.startAt {ι : Type} (D : E2EA.DfltA) (Y : SlotCPG ι) {i : ι} {K : KLayoutP} {m : U64 → U64}
    {hK : ROKP K} (h : Y.X.Prem i K.toKLayoutV m) {c : U64} {hs : U64 → Prop} {μ : U64 → U64}
    (σ : (Y.X.path i K.toKLayoutV m hK.v h).S) (a : (Y.X.path i K.toKLayoutV m hK.v h).A)
    (hP : (Y.X.path i K.toKLayoutV m hK.v h).Pre σ) (hQ : Y.Qe i K m hK h σ)
    (hc : (Y.X.path i K.toKLayoutV m hK.v h).L.cpu σ = c) (hl : (Y.X.path i K.toKLayoutV m hK.v h).Locks σ = hs)
    (hμ : ∀ x, Aligned x → x ∉ K.user → (Y.X.path i K.toKLayoutV m hK.v h).L.mem σ x = μ x) :
    ∃ q, StartAt (Y.lift D i K m hK) c hs μ q := by
  rw [Y.lift_pos D h]
  exact ⟨_, σ, a, ⟨hP, hQ⟩, hc, hl, hμ, rfl⟩

/-- **A route-C slot of `vmapV` at the rule-9 layouts**: the slot (its `Prem` and paths at `K.toKLayoutV`) with a
`CutOKE` at the PTE set wherever its `Prem` holds. -/
structure SlotCP (ι : Type) : Type 1 where
  X : SlotCA vmapV ι
  E : ∀ i (K : KLayoutP) m (hK : ROKP K) (h : X.Prem i K.toKLayoutV m),
    CutOKE (· ∈ K.ptes) K.toKLayout K.vcpus K.vcpuOf (X.path i K.toKLayoutV m hK.v h)

/-- `SlotCP` is `SlotCPG` at `Qe := VQ`. -/
def SlotCP.toG {ι : Type} (Y : SlotCP ι) : SlotCPG ι where
  X := Y.X
  Qe i K m hK h := VQ K.toKLayout K.vcpus K.vcpuOf (Y.X.path i K.toKLayoutV m hK.v h)
  E i K m hK h := (Y.E i K m hK h).toG

/-- The slot cut, lifted to `ownP`, completed by the empty path. -/
def SlotCP.lift {ι : Type} (D : E2EA.DfltA) (Y : SlotCP ι) : PathsPA ι :=
  Y.toG.lift D

theorem SlotCP.lift_pos {ι : Type} (D : E2EA.DfltA) (Y : SlotCP ι) {i : ι} {K : KLayoutP} {m : U64 → U64}
    {hK : ROKP K} (h : Y.X.Prem i K.toKLayoutV m) :
    Y.lift D i K m hK = LocalPath.cutLiftPA hK (Y.X.path i K.toKLayoutV m hK.v h) (Y.E i K m hK h) :=
  Y.toG.lift_pos D h

/-- **Starting a route-C slot at a rule-9 layout**: where its premises hold, a start state of the slot's path (its
`Pre` with `VcEnt` / `VcOut`, core, locks, memory link) is a start of the lifted slot. -/
theorem SlotCP.startAt {ι : Type} (D : E2EA.DfltA) (Y : SlotCP ι) {i : ι} {K : KLayoutP} {m : U64 → U64}
    {hK : ROKP K} (h : Y.X.Prem i K.toKLayoutV m) {c : U64} {hs : U64 → Prop} {μ : U64 → U64}
    (σ : (Y.X.path i K.toKLayoutV m hK.v h).S) (a : (Y.X.path i K.toKLayoutV m hK.v h).A)
    (hP : (Y.X.path i K.toKLayoutV m hK.v h).Pre σ)
    (hQ : VQ K.toKLayout K.vcpus K.vcpuOf (Y.X.path i K.toKLayoutV m hK.v h) σ)
    (hc : (Y.X.path i K.toKLayoutV m hK.v h).L.cpu σ = c) (hl : (Y.X.path i K.toKLayoutV m hK.v h).Locks σ = hs)
    (hμ : ∀ x, Aligned x → x ∉ K.user → (Y.X.path i K.toKLayoutV m hK.v h).L.mem σ x = μ x) :
    ∃ q, StartAt (Y.lift D i K m hK) c hs μ q :=
  Y.toG.startAt D h σ a hP hQ hc hl hμ

end pte

end
end Fl4ProofsA64.P2.E2EPA
