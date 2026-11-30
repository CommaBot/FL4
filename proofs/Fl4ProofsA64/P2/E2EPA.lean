/-
# P2 (AArch64 integration, P2-A64X gen 18): **end to end with rule 9 (leaf PTEs) and the hardware step** (`serializable_e2ePA`)

The Architect's ruling of 05:59Z (route (b), step 1): the AArch64 top is restated over `KLayoutP` / `ownP`
(`P2/OwnMapPte.lean`) by a separate chain beside `E2EVA`'s, which stays as it is (`VMapA`, `OwnVSpec` untouched:
`ownP` is no `VMapA`, since `OwnVSpec.off` asks `ow = own` off the rule-7 / rule-8 words and a PTE word is `lock e`'s
under `ownP`, the gate's under `own`). The AArch64 counterpart of x86_64's `P2/E2EP.lean` chain, with `E2EVA`'s
hardware step and epoch contract:

* **`ROKP K`** [J] = `RegionOKP K ∧ UserOKP K`; `ROKP.v`: `vmapV.ROK K.toKLayoutV`.
* `PathsPA ι` / **`MapsPA`**: `PathsVA` / `MapsVA` for `ownP K` (ghost maps `ownP K`, `cls`, `ko` of the layout).
* **`HwStepPA K`** [P] := `E2EVA.HwStepVA vmapV K.toKLayoutV` (the same hardware step: the written word is a rule-7 /
  rule-8 lock word, so no PTE word: `hw_facts`); **`HwStepPA.hwWr`** (a `Serial.HwWr` for `ownP`).
* **`EpAgP`**, **`GateEpPA`**, **`StartAtEP`**: `EpAg` / `GateEpA` / `StartAtE` over `ownP K`'s gate words (an epoch
  predicate `Q : KLayoutP → (U64 → U64) → Prop`; the integration's is the `EpochA` at `KLayoutP` of the ruling's
  step 3); `StartAt.toEP`.
* **`Fl4StepPA`** (`arm` [P], `start` [P], `ser` [J], `keep`), **`ExecPA`** (core and hardware steps);
  `ko_updP`, `maps_stepPA`, `maps_hwPA`, `epAgP_step`, `epAgP_hw`, **`exec_safeRunPA`**;
* **`serializable_e2ePA`**: where an `ExecPA` reaches a state with no local path in progress, memory is the serial
  run of the completed entries, hardware writes included, in completion order. Soundness needs of rule 9 only
  `moveHeldP` / `ownDepP`.
* **`PathsPA.ofVA LP hAv`**: a family of `vmapV` (`ownV`) paths, each PTE-cut and lifted (`cutLiftP`,
  `P2/E2EPCutA.lean`) given `AvoidP` at every layout; **`ofVA_startAt`**: a start of the `ownV` path (`StartAtE` for
  `vmapV` and an epoch predicate `Q'`) is one of the lifted path for `Q`, given that `GateEpPA Q` at its state gives
  `GateEpA vmapV Q'` there (`hG`; for a path whose `Pre` asks no `GateEpA`, e.g. a start from `StartAt.toE`, any `hG`
  is unused: `ofVA_startAt'`).

Premises: `serializable_e2eVA`'s with `ROKP` [J] for `vmapV.ROK`; per hardware step `HwStepPA` [P] (= `HwStepVA`);
per core step `Fl4StepPA`; per path, `LocalPath`'s. No [W]. New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.E2EPCutA
import Fl4ProofsA64.P2.OwnVInstA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EPA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2E
  Fl4ProofsA64.P2.OwnMapV Fl4ProofsA64.P2.OwnMapP Fl4ProofsA64.P2.AvoidWA
open Fl4ProofsA64.P2.OwnMap (KLayout own RegionOK DecW)
open Fl4ProofsA64.P2.E2EVA (VMapA PathsVA HwStepVA GateEpA StartAtE)
open Fl4Proofs.P2.Serial (Owner ClsOwner Cfg Step Init ArmInv NoLoc RunAll PureGlue Allowed
  HwWr hwCfg XSafeRun xsafeRun_greach serializable_safeX allowed_of_sinv)

noncomputable section
open Classical

/-- **The layout facts of rule 9** [J] (`RegionOKP ∧ UserOKP`). -/
def ROKP (K : KLayoutP) : Prop := RegionOKP K ∧ UserOKP K

theorem ROKP.v {K : KLayoutP} (h : ROKP K) : vmapV.ROK K.toKLayoutV := ⟨h.1.base, h.2.base⟩

/-- The local paths with their obligations for `ownP`, for every layout. -/
abbrev PathsPA (ι : Type) : Type 1 :=
  ι → ∀ (K : KLayoutP) (m : U64 → U64), ROKP K →
    LocalPath (ownP K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user)

/-- The ghost maps are `ownP`'s for the layout `K`. -/
structure MapsPA (K : KLayoutP) (s : Cfg U64 U64 U64 U64) : Prop where
  own : s.own = ownP K
  cls : s.cls = OwnMap.cls K.toKLayout
  ko : s.ko = OwnMap.ko K.toKLayout s.mem

/-! ## The epoch agreement and the epoch data at an entry state, for `ownP` -/

/-- **The epoch agreement** for `ownP`: every word `ownP K` gives the gate at `e` is the gate's at `m` and holds
`e`'s value. -/
def EpAgP (K : KLayoutP) (e m : U64 → U64) : Prop :=
  ∀ x, GateOnly (ownP K) e x → m x = e x ∧ GateOnly (ownP K) m x

theorem EpAgP.refl (K : KLayoutP) (e : U64 → U64) : EpAgP K e e := fun _ h => ⟨rfl, h⟩

section hook
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **`GateEpPA`, the epoch data at an entry state** (`GateEpA` over `ownP`): an epoch start `e` with `Q K e` and
`s` agreeing with `e` on the aligned non-user words `ownP K` gives the gate at `e`. -/
def GateEpPA (Q : KLayoutP → (U64 → U64) → Prop) (K : KLayoutP) (s : S) : Prop :=
  ∃ e, Q K e ∧ ∀ x, GateOnly (ownP K) e x → Aligned x → x ∉ K.user → L.mem s x = e x

end hook

/-- **A start of `P` under the epoch predicate `Q`** (`StartAtE` over `ownP`). -/
def StartAtEP (Q : KLayoutP → (U64 → U64) → Prop) {K : KLayoutP} {m : U64 → U64}
    (P : LocalPath (ownP K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user))
    (c : U64) (hs : U64 → Prop) (μ : U64 → U64) (q : SP) : Prop :=
  ∃ (σ : P.S) (a : P.A), (@GateEpPA P.S P.st P.L Q K σ → P.Pre σ) ∧ P.L.cpu σ = c ∧ P.Locks σ = hs ∧
    (∀ x, Aligned x → x ∉ K.user → P.L.mem σ x = μ x) ∧ q = P.body σ a

theorem StartAt.toEP (Q : KLayoutP → (U64 → U64) → Prop) {K : KLayoutP} {m : U64 → U64}
    {P : LocalPath (ownP K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user)}
    {c : U64} {hs : U64 → Prop} {μ : U64 → U64} {q : SP} (h : StartAt P c hs μ q) : StartAtEP Q P c hs μ q :=
  let ⟨σ, a, hp, hc, hl, hμ, hq⟩ := h
  ⟨σ, a, fun _ => hp, hc, hl, hμ, hq⟩

/-! ## Steps and executions with rule 9 -/

/-- **A step of FL4 with rules 7, 8 and 9**: `Fl4StepVA`'s fields for `ownP` (`arm` [P], `start` [P], `ser` [J] with
the epoch predicate `Q` at the step's memory, `keep`). -/
structure Fl4StepPA (Q : KLayoutP → (U64 → U64) → Prop) {ι : Type} (LP : PathsPA ι) (s : Cfg U64 U64 U64 U64)
    (K : KLayoutP) (c : U64) (s' : Cfg U64 U64 U64 U64) (K' : KLayoutP) : Prop where
  arm : ∀ p, s'.ph c = .arm p → PureGlue p
  start : ∀ p0 k W, s.ph c = .loc p0 (.start k) W → ∀ (hK : ROKP K),
    ∃ i, StartAtEP Q (LP i K s.mem hK) c (fun l => s.lk l = some c) s.mem k
  ser : SerStep s c → ROKP K' ∧ MapsPA K' s' ∧ Q K' s'.mem
  keep : ¬ SerStep s c → K' = K

/-- **A hardware step** [P]: `E2EVA.HwStepVA` at the layout's rule-7/8 part (`vmapV`). -/
abbrev HwStepPA (K : KLayoutP) (s : Cfg U64 U64 U64 U64) (v a x : U64) : Prop :=
  HwStepVA vmapV K.toKLayoutV s v a x

/-- **An execution of FL4 with rules 7, 8 and 9**, from `s0` with layout `K0`, under the epoch predicate `Q`. -/
inductive ExecPA (Q : KLayoutP → (U64 → U64) → Prop) {ι : Type} (LP : PathsPA ι) (s0 : Cfg U64 U64 U64 U64)
    (K0 : KLayoutP) : Cfg U64 U64 U64 U64 → KLayoutP → Prop
  | refl : ExecPA Q LP s0 K0 s0 K0
  | step {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64} :
      ExecPA Q LP s0 K0 s K → Step s c s' → Fl4StepPA Q LP s K c s' K' → ExecPA Q LP s0 K0 s' K'
  | hw {s : Cfg U64 U64 U64 U64} {K : KLayoutP} {v a x : U64} :
      ExecPA Q LP s0 K0 s K → HwStepPA K s v a x → ExecPA Q LP s0 K0 (hwCfg s a x) K

section exec
variable {K : KLayoutP}

/-- The hardware's word is no PTE word, decides no `own` owner and is `lock v`'s under `ownV`. -/
theorem hw_facts (hK : ROKP K) {s : Cfg U64 U64 U64 U64} {v a x : U64} (h : HwStepPA K s v a x) :
    a ∉ K.ptes ∧ ¬ DecW K.toKLayout a ∧ ownV K.toKLayoutV s.mem a = .lock v := by
  obtain ⟨hv, ho⟩ := HwStepVA.vcpu (M := vmapV) hK.v h
  have hnd : ¬ DecW K.toKLayout a :=
    hv.elim (vc_nondec (vmapV.base _ hK.v) (vmapV.vn _ hK.v)) (greg_nondecA (vmapV.base _ hK.v))
  refine ⟨fun hp => ?_, hnd, ho⟩
  rcases hv with ⟨w, hw, hb⟩ | ⟨t, hr, -, -⟩
  · exact hK.1.novcpu a hp ⟨w, hw, hb⟩
  · have hr' : OwnMap.region K.toKLayout a = .tcb t := hr
    rw [hK.1.none a hp] at hr'
    cases hr'

/-- **A hardware step is a `Serial.HwWr`** for `ownP`. -/
theorem HwStepPA.hwWr (hK : ROKP K) {s : Cfg U64 U64 U64 U64} {v a x : U64} (h : HwStepPA K s v a x)
    (hM : MapsPA K s) : HwWr s a x v where
  own := by rw [hM.own, ownP_off (hw_facts hK h).1]; exact (hw_facts hK h).2.2
  free := h.free
  keep := by rw [hM.own]; exact ownP_upd_nondec hK.1 (hw_facts hK h).2.1 _ _
  ko := by rw [hM.ko]; exact OwnMap.ko_free_of_nondec hK.1.base.base (hw_facts hK h).2.1 _

/-- A write of a word `ownP` does not give the gate keeps `ko`. -/
theorem ko_updP (hK : ROKP K) {m : U64 → U64} {a v : U64} (ha : ownP K m a ≠ .gate) :
    OwnMap.ko K.toKLayout (Function.update m a v) = OwnMap.ko K.toKLayout m := by
  by_cases hp : a ∈ K.ptes
  · exact ko_upd_nondec hK.1.base.base (pte_nondec hK.1 hp) m v
  · rw [ownP_off hp] at ha
    exact ko_updVA (vmapV.spec _ hK.v) (vmapV.base _ hK.v) (vmapV.vn _ hK.v) ha

/-- A step other than a serial entry's body keeps the ghost maps `ownP`'s. -/
theorem maps_stepPA (hK : ROKP K) {s s' : Cfg U64 U64 U64 U64} {c : U64} (hM : MapsPA K s)
    (hal : Allowed s c) (hst : Step s c s') (hn : ¬ SerStep s c) : MapsPA K s' := by
  obtain ⟨h1, h2, h3⟩ := hM
  cases hst with
  | serial _ _ _ _ hh hg _ _ => exact absurd ⟨hg, hh⟩ hn
  | @wr p0 a v k W hc =>
    refine ⟨h1, h2, ?_⟩
    simp only [Allowed, hc] at hal
    have ha : ownP K s.mem a ≠ .gate := by
      rw [← h1]; intro e; have := hal.1; rw [e] at this; exact this
    show s.ko = OwnMap.ko K.toKLayout (Function.update s.mem a v)
    rw [ko_updP hK ha]; exact h3
  | _ => exact ⟨h1, h2, h3⟩

/-- A hardware step keeps the ghost maps. -/
theorem maps_hwPA (hK : ROKP K) {s : Cfg U64 U64 U64 U64} {v a x : U64} (hM : MapsPA K s)
    (h : HwStepPA K s v a x) : MapsPA K (hwCfg s a x) := by
  refine ⟨hM.own, hM.cls, ?_⟩
  show s.ko = OwnMap.ko K.toKLayout (Function.update s.mem a x)
  rw [ko_updP hK (by rw [ownP_off (hw_facts hK h).1, (hw_facts hK h).2.2]; intro e; cases e)]
  exact hM.ko

/-- **A core step other than a serial entry's keeps the epoch agreement** (`epAg_step` for `ownP`). -/
theorem epAgP_step {e : U64 → U64} {s s' : Cfg U64 U64 U64 U64} {c : U64} (hM : MapsPA K s)
    (hal : Allowed s c) (hst : Step s c s') (hn : ¬ SerStep s c) (hE : EpAgP K e s.mem) :
    EpAgP K e s'.mem := by
  cases hst with
  | serial _ _ _ _ hh hg _ _ => exact absurd ⟨hg, hh⟩ hn
  | @wr p0 a v k W hc =>
    simp only [Allowed, hc] at hal
    obtain ⟨h1, h2, -⟩ := hal
    rw [hM.own] at h1 h2
    intro x hx
    obtain ⟨ex, gx⟩ := hE x hx
    have hxa : x ≠ a := by
      rintro rfl; unfold GateOnly at gx; rw [gx] at h1; exact h1
    refine ⟨by show Function.update s.mem a v x = e x; rw [Function.update_of_ne hxa]; exact ex, ?_⟩
    show ownP K (Function.update s.mem a v) x = .gate
    by_contra hne
    have := (h2 x (by rw [show ownP K s.mem x = .gate from gx]; exact hne)).1
    unfold GateOnly at gx; rw [gx] at this; exact this
  | _ => exact hE

/-- **A hardware step keeps the epoch agreement**: its word is `lock v`'s and the map is kept. -/
theorem epAgP_hw (hK : ROKP K) {e : U64 → U64} {s : Cfg U64 U64 U64 U64} {v a x : U64}
    (h : HwStepPA K s v a x) (hE : EpAgP K e s.mem) : EpAgP K e (hwCfg s a x).mem := by
  have hf := hw_facts hK h
  have hk : ownP K (Function.update s.mem a x) = ownP K s.mem := ownP_upd_nondec hK.1 hf.2.1 _ _
  intro y hy
  obtain ⟨ey, gy⟩ := hE y hy
  have hya : y ≠ a := by
    rintro rfl; unfold GateOnly at gy; rw [ownP_off hf.1, hf.2.2] at gy; cases gy
  refine ⟨by show Function.update s.mem a x y = e y; rw [Function.update_of_ne hya]; exact ey, ?_⟩
  show ownP K (Function.update s.mem a x) y = .gate
  rw [hk]; exact gy

/-- The execution is safe, keeps `ROKP` and the ghost maps, and every reachable state has an epoch start `e` with
`Q K e` agreeing with it on `ownP`'s gate words. -/
theorem exec_safeRunPA {Q : KLayoutP → (U64 → U64) → Prop} {ι : Type} {LP : PathsPA ι}
    {s0 s : Cfg U64 U64 U64 U64} {K0 : KLayoutP} (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : ROKP K0)
    (hM0 : MapsPA K0 s0) (hQ0 : Q K0 s0.mem) (h : ExecPA Q LP s0 K0 s K) :
    XSafeRun s0 s ∧ ROKP K ∧ MapsPA K s ∧ ∃ e, Q K e ∧ EpAgP K e s.mem := by
  induction h with
  | refl => exact ⟨.refl, hK0, hM0, s0.mem, hQ0, EpAgP.refl _ _⟩
  | @step s s' K K' c _ hst hF ih =>
    obtain ⟨hr, hK, hM, e, hq, hE⟩ := ih
    obtain ⟨_, hS, _⟩ := xsafeRun_greach h0 hA0 hr
    refine ⟨.step hr hst ⟨hF.arm, fun p0 k W hph => ?_⟩, ?_⟩
    · obtain ⟨i, σ, a, hp, hc, hl, hμ, hk⟩ := hF.start p0 k W hph hK
      rw [hM.own, hM.cls, hM.ko]
      exact (LP i K s.mem hK).safe (moveHeldP hK.1) (ownDepP hK.1 hK.2)
        ⟨σ, a, hp ⟨e, hq, fun x hx ha hu => (hμ x ha hu).trans (hE x hx).1⟩, hc, hl, hμ, hk⟩
    · by_cases hs : SerStep s c
      · obtain ⟨h1, h2, h3⟩ := hF.ser hs
        exact ⟨h1, h2, s'.mem, h3, EpAgP.refl _ _⟩
      · rw [hF.keep hs]
        exact ⟨hK, maps_stepPA hK hM (allowed_of_sinv hS c) hst hs, e, hq,
          epAgP_step hM (allowed_of_sinv hS c) hst hs hE⟩
  | hw _ hh ih =>
    obtain ⟨hr, hK, hM, e, hq, hE⟩ := ih
    exact ⟨.hw hr (hh.hwWr hK hM), hK, maps_hwPA hK hM hh, e, hq, epAgP_hw hK hh hE⟩

/-- **End to end with rules 7, 8 and 9 and the hardware**: FL4's local paths `LP` (each with its `LocalPath`
obligations for `ownP`, for every layout) and the hardware's writes to running VCPUs and their bound guests run
beside the serial gate exactly as some serial order of the completed entries. Premises: at the start `Init`,
`ArmInv`, `ROKP` [J], the ghost maps and the epoch predicate `Q`; per core step `Fl4StepPA` (`arm`, `start` [P],
`ser` [J]); per hardware step `HwStepPA` [P]; per path, `LocalPath`'s. -/
theorem serializable_e2ePA {Q : KLayoutP → (U64 → U64) → Prop} {ι : Type} (LP : PathsPA ι)
    {s0 s : Cfg U64 U64 U64 U64} {K0 : KLayoutP} (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : ROKP K0)
    (hM0 : MapsPA K0 s0) (hQ0 : Q K0 s0.mem) (h : ExecPA Q LP s0 K0 s K) (hq : NoLoc s) :
    RunAll s.log s0.mem s.mem :=
  serializable_safeX h0 hA0 (exec_safeRunPA h0 hA0 hK0 hM0 hQ0 h).1 hq

end exec

/-! ## The `ownV` family, PTE-cut and lifted -/

/-- **A family of `vmapV` paths, each PTE-cut and lifted to `ownP`** (`LocalPath.cutLiftP`), given `AvoidP` of each
at every layout. -/
def PathsPA.ofVA {ι : Type} (LP : PathsVA vmapV ι)
    (hAv : ∀ i (K : KLayoutP) m (hK : ROKP K), AvoidP K (LP i K.toKLayoutV m hK.v)) : PathsPA ι :=
  fun i K m hK => LocalPath.cutLiftP hK.1 hK.2 (fun x hx => ko_pte hK.1 hx m) (LP i K.toKLayoutV m hK.v)
    (hAv i K m hK)

/-- **A start of an `ownV` path is a start of its PTE-cut lift**, given that `GateEpPA Q` at the start state gives
the `ownV` path's `GateEpA vmapV Q'` there (`hG`). -/
theorem ofVA_startAt {ι : Type} {LP : PathsVA vmapV ι}
    {hAv : ∀ i (K : KLayoutP) m (hK : ROKP K), AvoidP K (LP i K.toKLayoutV m hK.v)}
    {Q : KLayoutP → (U64 → U64) → Prop} {Q' : KLayoutV → (U64 → U64) → Prop}
    {i : ι} {K : KLayoutP} {m : U64 → U64} {hK : ROKP K} {c : U64} {hs : U64 → Prop} {μ : U64 → U64} {q : SP}
    (hG : ∀ σ : (LP i K.toKLayoutV m hK.v).S,
      @GateEpPA _ (LP i K.toKLayoutV m hK.v).st (LP i K.toKLayoutV m hK.v).L Q K σ →
      @GateEpA _ (LP i K.toKLayoutV m hK.v).st (LP i K.toKLayoutV m hK.v).L vmapV Q' K.toKLayoutV σ)
    (h : StartAtE vmapV Q' (LP i K.toKLayoutV m hK.v) c hs μ q) :
    ∃ q', StartAtEP Q (PathsPA.ofVA LP hAv i K m hK) c hs μ q' := by
  obtain ⟨σ, a, hp, hc, hl, hμ, -⟩ := h
  exact ⟨_, σ, a, fun g => hp (hG σ g), hc, hl, hμ, rfl⟩

/-- `ofVA_startAt` for a plain start (a `Pre` that asks no `GateEpA`). -/
theorem ofVA_startAt' {ι : Type} {LP : PathsVA vmapV ι}
    {hAv : ∀ i (K : KLayoutP) m (hK : ROKP K), AvoidP K (LP i K.toKLayoutV m hK.v)}
    (Q : KLayoutP → (U64 → U64) → Prop)
    {i : ι} {K : KLayoutP} {m : U64 → U64} {hK : ROKP K} {c : U64} {hs : U64 → Prop} {μ : U64 → U64} {q : SP}
    (h : StartAt (LP i K.toKLayoutV m hK.v) c hs μ q) :
    ∃ q', StartAtEP Q (PathsPA.ofVA LP hAv i K m hK) c hs μ q' := by
  obtain ⟨σ, a, hp, hc, hl, hμ, -⟩ := h
  exact ⟨_, σ, a, fun _ => hp, hc, hl, hμ, rfl⟩

end
end Fl4ProofsA64.P2.E2EPA
