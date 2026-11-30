/-
# P2 (AArch64 integration): **the epoch gate agreement** (`GateAgA`)

P2-A64X gen 13 (the Architect's ruling of 04:00Z, items 1 and 5). Between two serial entries no core writes a word
the gate owns, and no step moves a word to or from the gate: a local write needs its word's owner held
(`Allowed`'s first conjunct; `Held _ _ .gate` is `False`) and every word whose owner the write changes held before
and after (its second conjunct); a hardware write (`HwStepVA`) writes a rule-7 / rule-8 lock word and keeps the map
(`HwWr.keep`); every other step leaves memory alone. So in an `ExecVA` the words `M.ow K` gives the gate at the
memory `e` at which the current epoch started (the end of the last step the gate holder took with the gate closed,
`SerStep`, or the start `s0`) keep `e`'s values and stay the gate's, and by `StartAt`'s memory link every entry
state agrees with `e` on those of them that are aligned and not user words.

The gate-owned predicate is `PathObl.GateOnly (M.ow K) e` (`M.ow K e x = .gate`; for `vmapV` this is `ownV K`:
OwnMap's rule 3 `GateField` TCB words, `AFFINITY` among them, the SC `CORE` words, the notifications'
`BOUND_TCB`, non-Null/Frame CNode cap words, TCB slots' cap words, and every word of region `.none` outside the
VCPUs, the ASID table and pool words among them).

* **`EpAg M K e m`**: every word of `M.ow K`'s gate at `e` is the gate's at `m` and holds `e`'s value.
* **`epAg_step`** / **`epAg_hw`**: a core step that is not `SerStep` (with `Allowed`, the ghost maps `M.ow K`'s)
  and a hardware step keep `EpAg`.
* **`ExecVA.gateAg`**: for any epoch predicate `Q` that holds at `(K0, s0.mem)` and after every `SerStep` step of
  the execution, every reachable `(s, K)` has an epoch start `e` with `Q K e` and `EpAg M K e s.mem`. No premise
  beyond `exec_safeRunVA`'s and the two about `Q`.
* **`StartAt.gateAg`** / **`gateAgA`** (the shared theorem): at every entry state `σ` of a body started in the
  epoch (`Fl4StepVA.start`), `∀ x, GateOnly (M.ow K) e x → Aligned x → x ∉ (M.toK K).user → L.mem σ x = e x`.
* **`GateEpA`** (hook for P2-A64I's `GateEp` wiring, x86_64 `InvPmLP.GateEp`'s shape over `M.ow`): an entry state
  with an epoch start `e` of facts `Q K e` and the aligned non-user gate words of `e`; `gateEpA_userWr` (kept by
  an aligned user write), `gateEpA_of_start` (from `gateAgA`).

What `Q` is, i.e. which facts hold at the epoch start, is not given by this module: it is the premise `hQs`
(S1a's, after every serial entry) and `hQ0` (at boot). Premises: those of `exec_safeRunVA`; `hQ0`, `hQs`.
-/
import Fl4ProofsA64.P2.E2EVA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2E Fl4ProofsA64.P2.AvoidWA
open Fl4Proofs.P2.Serial (Owner ClsOwner Cfg Step Init ArmInv Allowed Held hwCfg xsafeRun_greach
  allowed_of_sinv)

noncomputable section
open Classical

variable {M : VMapA}

/-- **The epoch agreement** (module docstring): every word `M.ow K` gives the gate at `e` is the gate's at `m` and
holds `e`'s value. -/
def EpAg (M : VMapA) (K : M.KV) (e m : U64 → U64) : Prop :=
  ∀ x, GateOnly (M.ow K) e x → m x = e x ∧ GateOnly (M.ow K) m x

theorem EpAg.refl (K : M.KV) (e : U64 → U64) : EpAg M K e e := fun _ h => ⟨rfl, h⟩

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

/-- **Every reachable state has an epoch start** (module docstring): for an epoch predicate `Q` that holds at the
start and after every `SerStep` step, some `e` with `Q K e` agrees with the state on its gate words. -/
theorem ExecVA.gateAg {ι : Type} {LP : PathsVA M ι} {s0 s : Cfg U64 U64 U64 U64} {K0 K : M.KV}
    (Q : M.KV → (U64 → U64) → Prop) (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : M.ROK K0) (hM0 : MapsVA M K0 s0)
    (hQ0 : Q K0 s0.mem)
    (hQs : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : M.KV} {c : U64}, ExecVA M LP s0 K0 s K → Step s c s' →
      Fl4StepVA M LP s K c s' K' → SerStep s c → Q K' s'.mem)
    (h : ExecVA M LP s0 K0 s K) : ∃ e, Q K e ∧ EpAg M K e s.mem := by
  induction h with
  | refl => exact ⟨s0.mem, hQ0, EpAg.refl _ _⟩
  | @step s s' K K' c hx hst hF ih =>
    by_cases hs : SerStep s c
    · exact ⟨s'.mem, hQs hx hst hF hs, EpAg.refl _ _⟩
    · obtain ⟨e, hq, hE⟩ := ih
      obtain ⟨hr, -, hM⟩ := exec_safeRunVA h0 hA0 hK0 hM0 hx
      obtain ⟨-, hS, -⟩ := xsafeRun_greach h0 hA0 hr
      rw [hF.keep hs]
      exact ⟨e, hq, epAg_step hM (allowed_of_sinv hS c) hst hs hE⟩
  | @hw s K v a x hx hh ih =>
    obtain ⟨e, hq, hE⟩ := ih
    obtain ⟨-, hK, -⟩ := exec_safeRunVA h0 hA0 hK0 hM0 hx
    exact ⟨e, hq, epAg_hw hK hh hE⟩

/-- **A start in the epoch agrees with the epoch start on its aligned non-user gate words** (`StartAt`'s memory
link, `EpAg`). -/
theorem StartAt.gateAg {K : M.KV} {m : U64 → U64}
    {P : LocalPath (M.ow K) (OwnMap.cls (M.toK K)) (OwnMap.ko (M.toK K) m) (· ∈ (M.toK K).user)}
    {c : U64} {hs : U64 → Prop} {μ e : U64 → U64} {q : SP} (h : StartAt P c hs μ q) (hE : EpAg M K e μ) :
    ∃ (σ : P.S) (a : P.A), P.Pre σ ∧ P.L.cpu σ = c ∧ P.Locks σ = hs ∧ q = P.body σ a ∧
      ∀ x, GateOnly (M.ow K) e x → Aligned x → x ∉ (M.toK K).user → P.L.mem σ x = e x := by
  obtain ⟨σ, a, hp, hc, hl, hμ, hq⟩ := h
  exact ⟨σ, a, hp, hc, hl, hq, fun x hx ha hu => (hμ x ha hu).trans (hE x hx).1⟩

/-- **`GateAgA`, the epoch gate agreement** (module docstring): in an `ExecVA` whose epoch starts satisfy `Q`
(`hQ0`, `hQs`), a body core `c` starts at `s` (`Fl4StepVA.start`) runs from an entry state `σ` of one of the paths
that agrees on every aligned non-user word the gate owns at the epoch start `e` with `e`, and `Q K e`. -/
theorem gateAgA {ι : Type} {LP : PathsVA M ι} {s0 s s' : Cfg U64 U64 U64 U64} {K0 K K' : M.KV}
    (Q : M.KV → (U64 → U64) → Prop) (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : M.ROK K0) (hM0 : MapsVA M K0 s0)
    (hQ0 : Q K0 s0.mem)
    (hQs : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : M.KV} {c : U64}, ExecVA M LP s0 K0 s K → Step s c s' →
      Fl4StepVA M LP s K c s' K' → SerStep s c → Q K' s'.mem)
    (h : ExecVA M LP s0 K0 s K) {c : U64} (hF : Fl4StepVA M LP s K c s' K') {p0 k : Fl4Proofs.P2.Serial.Prog U64 U64 U64}
    {W : Set U64} (hph : s.ph c = .loc p0 (.start k) W) :
    ∃ e, Q K e ∧ ∃ (hK : M.ROK K) (i : ι) (σ : (LP i K s.mem hK).S) (a : (LP i K s.mem hK).A),
      (LP i K s.mem hK).Pre σ ∧ (LP i K s.mem hK).L.cpu σ = c ∧ k = (LP i K s.mem hK).body σ a ∧
      ∀ x, GateOnly (M.ow K) e x → Aligned x → x ∉ (M.toK K).user → (LP i K s.mem hK).L.mem σ x = e x := by
  obtain ⟨e, hq, hE⟩ := ExecVA.gateAg Q h0 hA0 hK0 hM0 hQ0 hQs h
  have hK := (exec_safeRunVA h0 hA0 hK0 hM0 h).2.1
  obtain ⟨i, hP⟩ := hF.start p0 k W hph hK
  obtain ⟨σ, a, hp, hc, -, hk, hg⟩ := Fl4ProofsA64.P2.E2EVA.StartAt.gateAg hP hE
  exact ⟨e, hq, hK, i, σ, a, hp, hc, hk, hg⟩

/-! ## The hook for P2-A64I's `GateEp` -/

section hook
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **`GateEpA`, the epoch data at an entry state** (hook for P2-A64I's `GateEp`; x86_64 `InvPmLP.GateEp`'s shape
over `M.ow`): an epoch start `e` with the epoch's facts `Q K e` (A64I: no VCPU and the PTE set the reachability
convention of `e`; this line: S1a's `EntryInvA` facts at `e`) and `s` agreeing with `e` on the aligned non-user
words `M.ow K` gives the gate at `e`. `gateEpA_of_start` gives it at every entry state from `gateAgA`, for the
`Q` the execution's epoch starts satisfy. -/
def GateEpA (M : VMapA) (Q : M.KV → (U64 → U64) → Prop) (K : M.KV) (s : S) : Prop :=
  ∃ e, Q K e ∧ ∀ x, GateOnly (M.ow K) e x → Aligned x → x ∉ (M.toK K).user → L.mem s x = e x

variable {st}

/-- `GateEpA` survives a write of an aligned user word. -/
theorem gateEpA_userWr {Q : M.KV → (U64 → U64) → Prop} {K : M.KV} {s : S} (h : GateEpA st M Q K s) {b v : U64}
    (hb : b ∈ (M.toK K).user) (ha : Aligned b) : GateEpA st M Q K (L.wr s b v) := by
  obtain ⟨e, hq, hg⟩ := h
  refine ⟨e, hq, fun x hx hxa hxu => ?_⟩
  have hne : ¬ b = x := fun e => hxu (by rw [← e]; exact hb)
  rw [L.mem_wr s b v x ha hxa, if_neg hne]
  exact hg x hx hxa hxu

end hook

/-- **`GateEpA` at every entry state** (`gateAgA`): the entry state of a body started in an `ExecVA` whose epoch
starts satisfy `Q` has `GateEpA` for that `Q`, in its path's store. -/
theorem gateEpA_of_start {ι : Type} {LP : PathsVA M ι} {s0 s s' : Cfg U64 U64 U64 U64} {K0 K K' : M.KV}
    (Q : M.KV → (U64 → U64) → Prop) (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : M.ROK K0) (hM0 : MapsVA M K0 s0)
    (hQ0 : Q K0 s0.mem)
    (hQs : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : M.KV} {c : U64}, ExecVA M LP s0 K0 s K → Step s c s' →
      Fl4StepVA M LP s K c s' K' → SerStep s c → Q K' s'.mem)
    (h : ExecVA M LP s0 K0 s K) {c : U64} (hF : Fl4StepVA M LP s K c s' K') {p0 k : Fl4Proofs.P2.Serial.Prog U64 U64 U64}
    {W : Set U64} (hph : s.ph c = .loc p0 (.start k) W) :
    ∃ (hK : M.ROK K) (i : ι) (σ : (LP i K s.mem hK).S),
      (LP i K s.mem hK).Pre σ ∧ @GateEpA _ (LP i K s.mem hK).st (LP i K s.mem hK).L M Q K σ := by
  obtain ⟨e, hq, hK, i, σ, -, hp, -, -, hg⟩ := gateAgA Q h0 hA0 hK0 hM0 hQ0 hQs h hF hph
  exact ⟨hK, i, σ, hp, e, hq, hg⟩

end
end Fl4ProofsA64.P2.E2EVA
