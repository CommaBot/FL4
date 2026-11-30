/-
# P2 (AArch64 top, stage 2): **end to end with rules 7 and 8 and the hardware step** (`serializable_e2eVA`)

The AArch64 counterpart of x86_64's `P2/E2EV.lean` (`PathsV`, `MapsV`, `Fl4StepV`, `HwStepV`, `ExecV`,
`serializable_e2eV`), stated over a **map instance** `M : VMapA` instead of P2-A64V's `KLayoutV` / `ownV` (not on
this branch, `P2/OwnVA.lean`): `M` names the layout type, its `own` layout (`toK`), VCPU set, `vcpuOf` record, the
ownership map `ow`, the layout facts `ROK` [J] and the facts the chain uses (`RegionOK` / `UserOK` / `VcNone` of
the base layout, `OwnVSpec` of the map).

**Integration instance** (`OwnMapV`): `KV := KLayoutV`, `toK := KLayoutV.toKLayout`, `Vc := vcpus`, `vcpuOf :=
vcpuOf`, `ow := ownV`, `ROK K := RegionOKV K ∧ UserOKV K`; `base` / `user` / `vn` are `RegionOKV.base` /
`UserOKV.base` / `RegionOKV.none`; `spec` is `OwnVA`'s list of `OwnMapVcpu` theorems (rule 8 widened by `FpOffA`).

* `PathsVA M ι` / `MapsVA` / `Fl4StepVA`: `E2E.Paths` / `Maps` / `Fl4Step` for `M.ow` (`arm` [P], `start` [P],
  `ser` [J], `keep`).
* **`HwStepVA`** [P] (x86_64 `HwStepV` over `VmRunFrameA`, P2-A64E gen 2): while `v`'s bound guest runs, the
  hardware writes the kernel word `a := x`, a change `VmRunFrameA` allows, and no core holds `lock v`.
  `HwStepVA.vcpu` (the word is a rule-7 / rule-8 lock word, `lock v`'s, `VmRunFrameA.kernelV`), **`HwStepVA.hwWr`**
  (a `Serial.HwWr`, `SerialHw` now in `Fl4P2Base`).
* `ExecVA`: core steps and hardware steps; `maps_stepVA`, `maps_hwA`, `exec_safeRunVA`;
* **`serializable_e2eVA`**: where an `ExecVA` reaches a state with no local path in progress, memory is the serial
  run of the completed entries, hardware writes included, in completion order.

Premises: `serializable_e2e`'s with `M.ROK` [J] for `RegionOK` / `UserOK`; `HwStepVA` [P] per hardware step
(`VmRunFrameA`'s sources and that no core holds `lock v` while the guest runs, `SerialHw`'s module docstring); per
path, `LocalPath`'s.

## The epoch contract (P2-A64X gen 14, the Architect's ruling of 04:17Z)

`Fl4StepVA` and `ExecVA` take an **epoch predicate** `Q : M.KV → (U64 → U64) → Prop`: the facts the serial gate
leaves at the memory where an epoch starts (the integration's `EpochA` [J], S1a; `fun _ _ => True` for the older
tops). It is asked at boot (`hQ0 : Q K0 s0.mem`) and as a conjunct of `Fl4StepVA.ser` (one serial-step contract).
**`EpAg M K e m`** (moved here from `P2/GateAgA.lean`): every word `M.ow K` gives the gate at `e` holds `e`'s value
and is the gate's at `m`; **`epAg_step`** / **`epAg_hw`**: steps other than serial entries keep it.
`exec_safeRunVA` carries, beside `XSafeRun` / `ROK` / the ghost maps, an epoch start `e` with `Q K e` and `EpAg M K
e s.mem`. **`GateEpA st M Q K σ`** (also moved): an entry state `σ` agreeing with such an `e` on its aligned non-user
gate words; `gateEpA_userWr`. **`StartAtE M Q P`**: `Fl4StepVA.start` asks each entry state's `Pre` only given its
`GateEpA` for `Q` (`StartAt.toE` from a plain start); `exec_safeRunVA` builds the `GateEpA` half from `EpAg` and
the start's memory link, so a path's entry set may carry the epoch facts (`P2/CutVtA.lean`'s VM-timer path).
-/
import Fl4ProofsA64.P2.OwnVA
import Fl4P2Base.SerialHw
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2E
open Fl4ProofsA64.P2.AvoidWA
open Fl4ProofsA64.P2.OwnMap (KLayout own RegionOK)
open Fl4Proofs.P2.Serial (Owner ClsOwner Cfg Step Init ArmInv NoLoc RunAll PureGlue Allowed Held
  HwWr hwCfg XSafeRun xsafeRun_greach serializable_safeX allowed_of_sinv)

noncomputable section
open Classical

/-- **A map instance** (module docstring): the layouts with VCPUs, their `own` layout, VCPU set, `vcpuOf` record
and rule-7/8 map, the layout facts `ROK` [J], and what the chain needs of them. -/
structure VMapA : Type 1 where
  KV : Type
  toK : KV → KLayout
  Vc : KV → Set U64
  vcpuOf : KV → U64 → U64
  ow : KV → (U64 → U64) → U64 → Owner U64 U64
  /-- [J] the layout facts (`RegionOKV ∧ UserOKV` at integration). -/
  ROK : KV → Prop
  base : ∀ K, ROK K → RegionOK (toK K)
  user : ∀ K, ROK K → UserOK (toK K)
  vn : ∀ K, ROK K → VcNone (toK K) (Vc K)
  spec : ∀ K, ROK K → OwnVSpec (toK K) (Vc K) (vcpuOf K) (ow K)

variable (M : VMapA)

/-- The local paths with their obligations for `M.ow`, for every layout. -/
abbrev PathsVA (ι : Type) : Type 1 :=
  ι → ∀ (K : M.KV) (m : U64 → U64), M.ROK K →
    LocalPath (M.ow K) (OwnMap.cls (M.toK K)) (OwnMap.ko (M.toK K) m) (· ∈ (M.toK K).user)

/-- Two families side by side. -/
def PathsVA.sum {M : VMapA} {ι κ : Type} (LP : PathsVA M ι) (LQ : PathsVA M κ) : PathsVA M (ι ⊕ κ)
  | .inl i => LP i
  | .inr j => LQ j

/-- The ghost maps are `M.ow`'s for the layout `K`. -/
structure MapsVA (K : M.KV) (s : Cfg U64 U64 U64 U64) : Prop where
  own : s.own = M.ow K
  cls : s.cls = OwnMap.cls (M.toK K)
  ko : s.ko = OwnMap.ko (M.toK K) s.mem

/-! ## The epoch agreement and the epoch data at an entry state (module docstring, gen 14) -/

/-- **The epoch agreement**: every word `M.ow K` gives the gate at `e` is the gate's at `m` and holds `e`'s value. -/
def EpAg (M : VMapA) (K : M.KV) (e m : U64 → U64) : Prop :=
  ∀ x, GateOnly (M.ow K) e x → m x = e x ∧ GateOnly (M.ow K) m x

theorem EpAg.refl {M : VMapA} (K : M.KV) (e : U64 → U64) : EpAg M K e e := fun _ h => ⟨rfl, h⟩

section hook
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **`GateEpA`, the epoch data at an entry state** (x86_64 `InvPmLP.GateEp`'s shape over `M.ow`): an epoch start
`e` with the epoch's facts `Q K e` and `s` agreeing with `e` on the aligned non-user words `M.ow K` gives the gate
at `e`. -/
def GateEpA (M : VMapA) (Q : M.KV → (U64 → U64) → Prop) (K : M.KV) (s : S) : Prop :=
  ∃ e, Q K e ∧ ∀ x, GateOnly (M.ow K) e x → Aligned x → x ∉ (M.toK K).user → L.mem s x = e x

variable {st}

/-- `GateEpA` survives a write of an aligned user word. -/
theorem gateEpA_userWr {M : VMapA} {Q : M.KV → (U64 → U64) → Prop} {K : M.KV} {s : S} (h : GateEpA st M Q K s)
    {b v : U64} (hb : b ∈ (M.toK K).user) (ha : Aligned b) : GateEpA st M Q K (L.wr s b v) := by
  obtain ⟨e, hq, hg⟩ := h
  refine ⟨e, hq, fun x hx hxa hxu => ?_⟩
  have hne : ¬ b = x := fun e => hxu (by rw [← e]; exact hb)
  rw [L.mem_wr s b v x ha hxa, if_neg hne]
  exact hg x hx hxa hxu

end hook

/-- **A start of `P` under the epoch predicate `Q`** (gen 14, item (b)): `E2E.StartAt` with the entry state's `Pre`
asked only given `GateEpA` for `Q` at it (the execution supplies that half, `exec_safeRunVA`), so a path whose entry
set is `Pre⁻ ∧ GateEpA` (the VM-timer slot, `P2/CutVtA.lean`) is started on `Pre⁻` alone. -/
def StartAtE (M : VMapA) (Q : M.KV → (U64 → U64) → Prop) {K : M.KV} {m : U64 → U64}
    (P : LocalPath (M.ow K) (OwnMap.cls (M.toK K)) (OwnMap.ko (M.toK K) m) (· ∈ (M.toK K).user))
    (c : U64) (hs : U64 → Prop) (μ : U64 → U64) (q : SP) : Prop :=
  ∃ (σ : P.S) (a : P.A), (@GateEpA P.S P.st P.L M Q K σ → P.Pre σ) ∧ P.L.cpu σ = c ∧ P.Locks σ = hs ∧
    (∀ x, Aligned x → x ∉ (M.toK K).user → P.L.mem σ x = μ x) ∧ q = P.body σ a

/-- A start is a start under any epoch predicate (the slots' glue, `SlotCA.startAt` / `SlotNA.startAt`). -/
theorem StartAt.toE {M : VMapA} (Q : M.KV → (U64 → U64) → Prop) {K : M.KV} {m : U64 → U64}
    {P : LocalPath (M.ow K) (OwnMap.cls (M.toK K)) (OwnMap.ko (M.toK K) m) (· ∈ (M.toK K).user)}
    {c : U64} {hs : U64 → Prop} {μ : U64 → U64} {q : SP} (h : StartAt P c hs μ q) : StartAtE M Q P c hs μ q :=
  let ⟨σ, a, hp, hc, hl, hμ, hq⟩ := h
  ⟨σ, a, fun _ => hp, hc, hl, hμ, hq⟩

/-- **A step of FL4 with rules 7 and 8**: `E2E.Fl4Step`'s fields for `M.ow` (`arm` [P], `start` [P], `ser` [J],
`keep`); gen 14: `ser` also gives the epoch predicate `Q` at the step's memory (the serial-step contract), and
`start` asserts `StartAtE` (the entry state's `Pre` given its `GateEpA`, which the execution supplies). -/
structure Fl4StepVA (Q : M.KV → (U64 → U64) → Prop) {ι : Type} (LP : PathsVA M ι) (s : Cfg U64 U64 U64 U64) (K : M.KV)
    (c : U64) (s' : Cfg U64 U64 U64 U64) (K' : M.KV) : Prop where
  arm : ∀ p, s'.ph c = .arm p → PureGlue p
  start : ∀ p0 k W, s.ph c = .loc p0 (.start k) W → ∀ (hK : M.ROK K),
    ∃ i, StartAtE M Q (LP i K s.mem hK) c (fun l => s.lk l = some c) s.mem k
  ser : SerStep s c → M.ROK K' ∧ MapsVA M K' s' ∧ Q K' s'.mem
  keep : ¬ SerStep s c → K' = K

/-- **A hardware step** [P] (module docstring): while `v`'s bound guest runs, the hardware writes the kernel word
`a := x`, a change `VmRunFrameA` allows, and no core holds `lock v`. -/
structure HwStepVA (K : M.KV) (s : Cfg U64 U64 U64 U64) (v a x : U64) : Prop where
  frame : VmRunFrameA (M.toK K) (M.Vc K) (M.vcpuOf K) v s.mem (Function.update s.mem a x)
  kern : a ∉ (M.toK K).user
  chg : x ≠ s.mem a
  free : s.lk v = none

/-- **An execution of FL4 with rules 7 and 8**, from `s0` with layout `K0`: core steps and hardware steps (gen 14:
under the epoch predicate `Q`). -/
inductive ExecVA (Q : M.KV → (U64 → U64) → Prop) {ι : Type} (LP : PathsVA M ι) (s0 : Cfg U64 U64 U64 U64)
    (K0 : M.KV) : Cfg U64 U64 U64 U64 → M.KV → Prop
  | refl : ExecVA Q LP s0 K0 s0 K0
  | step {s s' : Cfg U64 U64 U64 U64} {K K' : M.KV} {c : U64} :
      ExecVA Q LP s0 K0 s K → Step s c s' → Fl4StepVA M Q LP s K c s' K' → ExecVA Q LP s0 K0 s' K'
  | hw {s : Cfg U64 U64 U64 U64} {K : M.KV} {v a x : U64} :
      ExecVA Q LP s0 K0 s K → HwStepVA M K s v a x → ExecVA Q LP s0 K0 (hwCfg s a x) K

section exec
variable {M}

/-- The hardware's word is a rule-7 / rule-8 lock word, `lock v`'s. -/
theorem HwStepVA.vcpu {K : M.KV} (hK : M.ROK K) {s : Cfg U64 U64 U64 U64} {v a x : U64}
    (h : HwStepVA M K s v a x) :
    (InVcA (M.Vc K) a ∨ GRegA (M.toK K) (M.vcpuOf K) a) ∧ M.ow K s.mem a = .lock v := by
  have hb : Function.update s.mem a x a ≠ s.mem a := by rw [Function.update_self]; exact h.chg
  exact h.frame.kernelV (M.spec K hK) hb h.kern

/-- **A hardware step is a `Serial.HwWr`.** -/
theorem HwStepVA.hwWr {K : M.KV} (hK : M.ROK K) {s : Cfg U64 U64 U64 U64} {v a x : U64}
    (h : HwStepVA M K s v a x) (hM : MapsVA M K s) : HwWr s a x v where
  own := by rw [hM.own]; exact (h.vcpu hK).2
  free := h.free
  keep := by rw [hM.own]; exact ownV_upd_vcpuA (M.spec K hK) (M.base K hK) (M.vn K hK) (h.vcpu hK).1 _ _
  ko := by
    rw [hM.ko]
    exact OwnMap.ko_free_of_nondec (M.base K hK)
      ((h.vcpu hK).1.elim (vc_nondec (M.base K hK) (M.vn K hK)) (greg_nondecA (M.base K hK))) _

/-- A step other than a serial entry's body keeps the ghost maps `M.ow`'s. -/
theorem maps_stepVA {K : M.KV} (hK : M.ROK K) {s s' : Cfg U64 U64 U64 U64}
    {c : U64} (hM : MapsVA M K s) (hal : Allowed s c) (hst : Step s c s') (hn : ¬ SerStep s c) :
    MapsVA M K s' := by
  obtain ⟨h1, h2, h3⟩ := hM
  cases hst with
  | serial _ _ _ _ hh hg _ _ => exact absurd ⟨hg, hh⟩ hn
  | @wr p0 a v k W hc =>
    refine ⟨h1, h2, ?_⟩
    simp only [Allowed, hc] at hal
    have ha : M.ow K s.mem a ≠ .gate := by
      rw [← h1]; intro e; have := hal.1; rw [e] at this; exact this
    show s.ko = OwnMap.ko (M.toK K) (Function.update s.mem a v)
    rw [ko_updVA (M.spec K hK) (M.base K hK) (M.vn K hK) ha]; exact h3
  | _ => exact ⟨h1, h2, h3⟩

/-- A hardware step keeps the ghost maps. -/
theorem maps_hwA {K : M.KV} (hK : M.ROK K) {s : Cfg U64 U64 U64 U64} {v a x : U64} (hM : MapsVA M K s)
    (h : HwStepVA M K s v a x) : MapsVA M K (hwCfg s a x) := by
  refine ⟨hM.own, hM.cls, ?_⟩
  show s.ko = OwnMap.ko (M.toK K) (Function.update s.mem a x)
  rw [ko_updVA (M.spec K hK) (M.base K hK) (M.vn K hK) (by rw [(h.vcpu hK).2]; intro e; cases e)]
  exact hM.ko

/-- **A core step other than a serial entry's keeps the epoch agreement**: a write's word is held, so not the
gate's, and every word whose owner it changes is held, so no gate word moves. -/
theorem epAg_step {K : M.KV} {e : U64 → U64} {s s' : Cfg U64 U64 U64 U64} {c : U64} (hM : MapsVA M K s)
    (hal : Allowed s c) (hst : Step s c s') (hn : ¬ SerStep s c) (hE : EpAg M K e s.mem) :
    EpAg M K e s'.mem := by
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
    show M.ow K (Function.update s.mem a v) x = .gate
    by_contra hne
    have := (h2 x (by rw [show M.ow K s.mem x = .gate from gx]; exact hne)).1
    unfold GateOnly at gx; rw [gx] at this; exact this
  | _ => exact hE

/-- **A hardware step keeps the epoch agreement**: its word is `lock v`'s and the map is kept. -/
theorem epAg_hw {K : M.KV} (hK : M.ROK K) {e : U64 → U64} {s : Cfg U64 U64 U64 U64} {v a x : U64}
    (h : HwStepVA M K s v a x) (hE : EpAg M K e s.mem) : EpAg M K e (hwCfg s a x).mem := by
  have hv := h.vcpu hK
  have hk : M.ow K (Function.update s.mem a x) = M.ow K s.mem :=
    ownV_upd_vcpuA (M.spec K hK) (M.base K hK) (M.vn K hK) hv.1 _ _
  intro y hy
  obtain ⟨ey, gy⟩ := hE y hy
  have hya : y ≠ a := by
    rintro rfl; unfold GateOnly at gy; rw [hv.2] at gy; cases gy
  refine ⟨by show Function.update s.mem a x y = e y; rw [Function.update_of_ne hya]; exact ey, ?_⟩
  show M.ow K (Function.update s.mem a x) y = .gate
  rw [hk]; exact gy

/-- The execution is safe, keeps `ROK` and the ghost maps, and (gen 14) every reachable state has an epoch start
`e` with `Q K e` agreeing with it on the gate's words (`EpAg`): the last `SerStep`'s memory, or `s0`'s. -/
theorem exec_safeRunVA {Q : M.KV → (U64 → U64) → Prop} {ι : Type} {LP : PathsVA M ι} {s0 s : Cfg U64 U64 U64 U64}
    {K0 K : M.KV} (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : M.ROK K0) (hM0 : MapsVA M K0 s0) (hQ0 : Q K0 s0.mem)
    (h : ExecVA M Q LP s0 K0 s K) :
    XSafeRun s0 s ∧ M.ROK K ∧ MapsVA M K s ∧ ∃ e, Q K e ∧ EpAg M K e s.mem := by
  induction h with
  | refl => exact ⟨.refl, hK0, hM0, s0.mem, hQ0, EpAg.refl _ _⟩
  | @step s s' K K' c _ hst hF ih =>
    obtain ⟨hr, hK, hM, e, hq, hE⟩ := ih
    obtain ⟨_, hS, _⟩ := xsafeRun_greach h0 hA0 hr
    refine ⟨.step hr hst ⟨hF.arm, fun p0 k W hph => ?_⟩, ?_⟩
    · obtain ⟨i, σ, a, hp, hc, hl, hμ, hk⟩ := hF.start p0 k W hph hK
      rw [hM.own, hM.cls, hM.ko]
      exact (LP i K s.mem hK).safe (M.spec K hK).mh (M.spec K hK).od
        ⟨σ, a, hp ⟨e, hq, fun x hx ha hu => (hμ x ha hu).trans (hE x hx).1⟩, hc, hl, hμ, hk⟩
    · by_cases hs : SerStep s c
      · obtain ⟨h1, h2, h3⟩ := hF.ser hs
        exact ⟨h1, h2, s'.mem, h3, EpAg.refl _ _⟩
      · rw [hF.keep hs]
        exact ⟨hK, maps_stepVA hK hM (allowed_of_sinv hS c) hst hs, e, hq,
          epAg_step hM (allowed_of_sinv hS c) hst hs hE⟩
  | hw _ hh ih =>
    obtain ⟨hr, hK, hM, e, hq, hE⟩ := ih
    exact ⟨.hw hr (hh.hwWr hK hM), hK, maps_hwA hK hM hh, e, hq, epAg_hw hK hh hE⟩

/-- **End to end with rules 7 and 8 and the hardware** (`serializable_e2e`'s statement for `ExecVA`): FL4's local
paths `LP` (each with its `LocalPath` obligations for `M.ow`, for every layout) and the hardware's writes to running
VCPUs and their bound guests run beside the serial gate exactly as some serial order of the completed entries.
Premises: at the start `Init`, `ArmInv`, `M.ROK` [J], the ghost maps and (gen 14) the epoch predicate `Q`; per core
step `Fl4StepVA` (`arm`, `start` [P], `ser` [J]); per hardware step `HwStepVA` [P]; per path, `LocalPath`'s. -/
theorem serializable_e2eVA {Q : M.KV → (U64 → U64) → Prop} {ι : Type} (LP : PathsVA M ι)
    {s0 s : Cfg U64 U64 U64 U64} {K0 K : M.KV} (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : M.ROK K0)
    (hM0 : MapsVA M K0 s0) (hQ0 : Q K0 s0.mem) (h : ExecVA M Q LP s0 K0 s K) (hq : NoLoc s) :
    RunAll s.log s0.mem s.mem :=
  serializable_safeX h0 hA0 (exec_safeRunVA h0 hA0 hK0 hM0 hQ0 h).1 hq

end exec

end
end Fl4ProofsA64.P2.E2EVA
