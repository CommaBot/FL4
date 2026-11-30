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

* (gen 14: moved to `P2/E2EVA.lean`, the exec carries them) **`EpAg M K e m`**: every word of `M.ow K`'s gate at
  `e` is the gate's at `m` and holds `e`'s value; **`epAg_step`** / **`epAg_hw`**; **`GateEpA`** (hook for
  P2-A64I's `GateEp` wiring, x86_64 `InvPmLP.GateEp`'s shape over `M.ow`), `gateEpA_userWr`.
* **`ExecVA.gateAg`**: every reachable `(s, K)` has an epoch start `e` with `Q K e` and `EpAg M K e s.mem` (gen 14:
  `Q` is the execution's epoch predicate, `hQ0` at boot and `Fl4StepVA.ser`'s conjunct, so no `hQs` premise).
* **`StartAtE.gateAg`** (gen 14: of `StartAtE`, `Pre` from the `GateEpA` it builds) / **`gateAgA`** (the shared theorem): at every entry state `σ` of a body started in the
  epoch (`Fl4StepVA.start`), `∀ x, GateOnly (M.ow K) e x → Aligned x → x ∉ (M.toK K).user → L.mem σ x = e x`;
  `gateEpA_of_start` (`GateEpA` at every entry state).

What `Q` is, i.e. which facts hold at the epoch start, is the execution's epoch predicate (the integration's
`EpochA` [J], S1a: `P2/CutVtA.lean`). Premises: those of `exec_safeRunVA` (with `hQ0`).
-/
import Fl4ProofsA64.P2.E2EVA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2E Fl4ProofsA64.P2.AvoidWA
open Fl4Proofs.P2.Serial (Owner ClsOwner Cfg Init ArmInv)

noncomputable section
open Classical

variable {M : VMapA}

/-- **Every reachable state has an epoch start** (module docstring; gen 14: `Q` is the execution's epoch predicate,
asked at boot and by `Fl4StepVA.ser`, so this is `exec_safeRunVA`'s last conjunct). -/
theorem ExecVA.gateAg {Q : M.KV → (U64 → U64) → Prop} {ι : Type} {LP : PathsVA M ι} {s0 s : Cfg U64 U64 U64 U64}
    {K0 K : M.KV} (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : M.ROK K0) (hM0 : MapsVA M K0 s0) (hQ0 : Q K0 s0.mem)
    (h : ExecVA M Q LP s0 K0 s K) : ∃ e, Q K e ∧ EpAg M K e s.mem :=
  (exec_safeRunVA h0 hA0 hK0 hM0 hQ0 h).2.2.2

/-- **A start in the epoch agrees with the epoch start on its aligned non-user gate words** (`StartAtE`'s memory
link, `EpAg`; gen 14: so its `GateEpA` holds and with it the entry state's `Pre`). -/
theorem StartAtE.gateAg {Q : M.KV → (U64 → U64) → Prop} {K : M.KV} {m : U64 → U64}
    {P : LocalPath (M.ow K) (OwnMap.cls (M.toK K)) (OwnMap.ko (M.toK K) m) (· ∈ (M.toK K).user)}
    {c : U64} {hs : U64 → Prop} {μ e : U64 → U64} {q : SP} (h : StartAtE M Q P c hs μ q) (hq : Q K e)
    (hE : EpAg M K e μ) :
    ∃ (σ : P.S) (a : P.A), P.Pre σ ∧ P.L.cpu σ = c ∧ P.Locks σ = hs ∧ q = P.body σ a ∧
      ∀ x, GateOnly (M.ow K) e x → Aligned x → x ∉ (M.toK K).user → P.L.mem σ x = e x := by
  obtain ⟨σ, a, hp, hc, hl, hμ, hk⟩ := h
  have hg : ∀ x, GateOnly (M.ow K) e x → Aligned x → x ∉ (M.toK K).user → P.L.mem σ x = e x :=
    fun x hx ha hu => (hμ x ha hu).trans (hE x hx).1
  exact ⟨σ, a, hp ⟨e, hq, hg⟩, hc, hl, hk, hg⟩

/-- **`GateAgA`, the epoch gate agreement** (module docstring): in an `ExecVA` under the epoch predicate `Q`
(`hQ0`, `Fl4StepVA.ser`), a body core `c` starts at `s` (`Fl4StepVA.start`) runs from an entry state `σ` of one of
the paths that agrees on every aligned non-user word the gate owns at the epoch start `e` with `e`, and `Q K e`. -/
theorem gateAgA {Q : M.KV → (U64 → U64) → Prop} {ι : Type} {LP : PathsVA M ι} {s0 s s' : Cfg U64 U64 U64 U64}
    {K0 K K' : M.KV} (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : M.ROK K0) (hM0 : MapsVA M K0 s0) (hQ0 : Q K0 s0.mem)
    (h : ExecVA M Q LP s0 K0 s K) {c : U64} (hF : Fl4StepVA M Q LP s K c s' K')
    {p0 k : Fl4Proofs.P2.Serial.Prog U64 U64 U64} {W : Set U64} (hph : s.ph c = .loc p0 (.start k) W) :
    ∃ e, Q K e ∧ ∃ (hK : M.ROK K) (i : ι) (σ : (LP i K s.mem hK).S) (a : (LP i K s.mem hK).A),
      (LP i K s.mem hK).Pre σ ∧ (LP i K s.mem hK).L.cpu σ = c ∧ k = (LP i K s.mem hK).body σ a ∧
      ∀ x, GateOnly (M.ow K) e x → Aligned x → x ∉ (M.toK K).user → (LP i K s.mem hK).L.mem σ x = e x := by
  obtain ⟨-, hK, -, e, hq, hE⟩ := exec_safeRunVA h0 hA0 hK0 hM0 hQ0 h
  obtain ⟨i, hP⟩ := hF.start p0 k W hph hK
  obtain ⟨σ, a, hp, hc, -, hk, hg⟩ := Fl4ProofsA64.P2.E2EVA.StartAtE.gateAg hP hq hE
  exact ⟨e, hq, hK, i, σ, a, hp, hc, hk, hg⟩

/-- **`GateEpA` at every entry state** (`gateAgA`): the entry state of a body started in an `ExecVA` under the
epoch predicate `Q` has `GateEpA` for that `Q`, in its path's store. -/
theorem gateEpA_of_start {Q : M.KV → (U64 → U64) → Prop} {ι : Type} {LP : PathsVA M ι}
    {s0 s s' : Cfg U64 U64 U64 U64} {K0 K K' : M.KV} (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : M.ROK K0)
    (hM0 : MapsVA M K0 s0) (hQ0 : Q K0 s0.mem) (h : ExecVA M Q LP s0 K0 s K) {c : U64}
    (hF : Fl4StepVA M Q LP s K c s' K') {p0 k : Fl4Proofs.P2.Serial.Prog U64 U64 U64} {W : Set U64}
    (hph : s.ph c = .loc p0 (.start k) W) :
    ∃ (hK : M.ROK K) (i : ι) (σ : (LP i K s.mem hK).S),
      (LP i K s.mem hK).Pre σ ∧ @GateEpA _ (LP i K s.mem hK).st (LP i K s.mem hK).L M Q K σ := by
  obtain ⟨e, hq, hK, i, σ, -, hp, -, -, hg⟩ := gateAgA h0 hA0 hK0 hM0 hQ0 h hF hph
  exact ⟨hK, i, σ, hp, e, hq, hg⟩

end
end Fl4ProofsA64.P2.E2EVA
