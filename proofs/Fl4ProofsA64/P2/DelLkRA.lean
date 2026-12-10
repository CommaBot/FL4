/-
# P2 (sync, w10 S1): **the Delete-with-PTE start along the weak executions** (`ExecPAR`, `ExecPARSer`)

`delSlotPL_startExec` (`P2/DelLkA.lean`) is proved along `ExecPA`. This module proves it along the weak executions of
the runtime's model, through `WireIU.cdtAtL` (`P2/SerRefLkA.lean`):

* **`delSlotPL_startExecR`**: along an `ExecPAR` of `fl4LocPBL`; `hSer` as `serializable_fl4_localVPL_mdbR`
  (serial entries keep `MdbSH`), the [J] `bufU` at σ as `delSlotPL_startExec`.
* **`delSlotPL_startExecSer`**: along an `ExecPARSer`: `hSer` is the execution's own `SerKeep`, and `BufU` at σ is
  **discharged**: `wireIU_execSer` returns `BufSH` of the memory, `bufU_start` gives `BufU` at every σ agreeing with
  it. The only start fact beyond the execution's is `BufSH` of the first memory (`hBu0`, as `serializable_ser`).

* **`startSer_facts`**, **`w0_startSer`**, **`w1_startSer`** (non-vacuity): from `w0` / `w1`, core 0 arms and enters a body
  that starts along an `ExecPARSer`, and `CdtAtL` at its locks and `BufU` hold at the boot store state. The Delete
  leaf's own facts (`InvQFP`, `InvJA` of a real Delete) are not built at boot: the witness covers the execution side.

No [J], [P] or [W] beyond `delSlotPL_startAt`'s start facts, `hSer` (`ExecPAR`) and `hBu0` (`ExecPARSer`).
-/
import Fl4ProofsA64.P2.SerRefLkA
import Fl4ProofsA64.P2.BufBootRA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2EA
open Fl4ProofsA64.P2.OwnMapP (KLayoutP ownP)
open Fl4ProofsA64.P2.E2EP
open Fl4ProofsA64.P2.E2EPA (ROKP MapsPA Fl4StepPA StartAtEP PathsPA)
open Fl4ProofsA64.P2.GateExecA (ExecPAR exec_safeRunPAR)
open Fl4Proofs.P2.Serial (Cfg Step Init ArmInv)

noncomputable section
open Classical

section fl4R
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {hA : P0.ArchTotal ar} {hm : E2E.MasksWr st}

/-- **The Delete-with-PTE start of `fl4LocPBL` along an `ExecPAR`** (module docstring). -/
theorem delSlotPL_startExecR {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hB0 : EpochAP st K0 s0.mem) (hM0 : MapsPA K0 s0)
    (hMd0 : MdbSH st K0.toKLayout s0.mem)
    (hSer : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64},
      ExecPAR (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s K → Step s c s' →
      Fl4StepPA (EpochAP st) (fl4LocPBL st ar hA hm) s K c s' K' → E2E.SerStep s c →
      MdbSH st K.toKLayout s.mem → MdbSH st K'.toKLayout s'.mem)
    (h : ExecPAR (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s K) {c : U64} {p0 k : E2E.SP} {W : Set U64}
    (hc0 : s.ph c = .loc p0 (.start k) W) (hK : ROKP K) {i : InvArgP S} (hD : DelPremP st i K s.mem) (σ : S) (a : A)
    (hJ : InvJA (L := L) K.toKLayout σ) (hQ : InvQFP st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K.toKLayout s.mem σ)
    (hub : CurUnbound K.vcpuOf (L.curW σ)) (hB : BufU st K.toKLayout.heap.tcbs K.toKLayout.user σ)
    (hc : L.cpu σ = c) (hl : i.Locks σ = fun l => s.lk l = some c)
    (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = s.mem x) :
    ∃ q, StartAtEP (EpochAP st)
      (fl4LocPBL st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))))) K s.mem hK)
      c (fun l => s.lk l = some c) s.mem q := by
  obtain ⟨H, R, hW⟩ := wire_execR (fl4LocPBL_wire st ar hA hm) h0 hA0 hB0.rok hM0 hB0 hMd0 hSer h
  obtain ⟨-, -, -, hK', hM, e, hq, -⟩ := exec_safeRunPAR h0 hA0 hB0.rok hM0 hB0 h
  have hcd := hW.cdtAtL hK'.1 hq.vmLay hM hc0 hμ
  show ∃ q, StartAtEP (EpochAP st) (delSlotPL st ar hA hm i K s.mem hK) c (fun l => s.lk l = some c) s.mem q
  exact delSlotPL_startAt hD σ a hJ hQ hub (by rw [hl]; exact hcd) hB hc hl hμ

/-- **The Delete-with-PTE start of `fl4LocPBL` along an `ExecPARSer`** (module docstring): no `hSer` (the execution's
`SerKeep`), no `BufU` at σ (`BufSH` of the memory from the execution, `bufU_start`). -/
theorem delSlotPL_startExecSer {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hB0 : EpochAP st K0 s0.mem) (hM0 : MapsPA K0 s0)
    (hMd0 : MdbSH st K0.toKLayout s0.mem) (hBu0 : BufSH st K0.toKLayout s0.mem)
    (h : ExecPARSer st (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s K) {c : U64} {p0 k : E2E.SP} {W : Set U64}
    (hc0 : s.ph c = .loc p0 (.start k) W) (hK : ROKP K) {i : InvArgP S} (hD : DelPremP st i K s.mem) (σ : S) (a : A)
    (hJ : InvJA (L := L) K.toKLayout σ) (hQ : InvQFP st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K.toKLayout s.mem σ)
    (hub : CurUnbound K.vcpuOf (L.curW σ)) (hc : L.cpu σ = c) (hl : i.Locks σ = fun l => s.lk l = some c)
    (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = s.mem x) :
    ∃ q, StartAtEP (EpochAP st)
      (fl4LocPBL st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))))) K s.mem hK)
      c (fun l => s.lk l = some c) s.mem q := by
  obtain ⟨hB, H, R, hW⟩ := wireIU_execSer (fl4LocPBL_wire st ar hA hm) (fun _ _ he => he.vmLay) h0 hA0 hB0.rok hM0 hB0
    hMd0 hBu0 h
  obtain ⟨-, -, -, hK', hM, e, hq, -⟩ := exec_safeRunPAR h0 hA0 hB0.rok hM0 hB0 h.toExec
  have hcd := hW.cdtAtL hK'.1 hq.vmLay hM hc0 hμ
  show ∃ q, StartAtEP (EpochAP st) (delSlotPL st ar hA hm i K s.mem hK) c (fun l => s.lk l = some c) s.mem q
  exact delSlotPL_startAt hD σ a hJ hQ hub (by rw [hl]; exact hcd) (bufU_start hq.vmLay hB hμ) hc hl hμ

end fl4R

/-! ## Non-vacuity: a start along an `ExecPARSer`, then `CdtAtL` and `BufU` at σ -/

section wit
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {hA : P0.ArchTotal ar} {hm : E2E.MasksWr st}

/-- **Core 0 arms and enters a body that starts, from any open-gate start** (`ExecPARSer`); `CdtAtL` at its locks and
`BufU` at every σ agreeing with the memory follow (`delSlotPL_startExecSer`'s derivation). -/
theorem startSer_facts {s0 : Cfg U64 U64 U64 U64} {K0 : KLayoutP} (h0 : Init s0) (hA0 : ArmInv s0)
    (hB0 : EpochAP st K0 s0.mem) (hM0 : MapsPA K0 s0) (hMd0 : MdbSH st K0.toKLayout s0.mem)
    (hBu0 : BufSH st K0.toKLayout s0.mem) (hi : s0.ph 0#u64 = .idle) (hg : s0.gate = .opn) (k : E2E.SP) {σ : S}
    (hμ : ∀ x, Aligned x → x ∉ K0.user → L.mem σ x = s0.mem x) :
    ∃ s, ExecPARSer st (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s K0 ∧
      s.ph 0#u64 = .loc (.start k) (.start k) ∅ ∧ CdtAtL st K0.toKLayout (fun l => s.lk l = some 0#u64) σ ∧
      BufU st K0.toKLayout.heap.tcbs K0.toKLayout.user σ := by
  let s1 : Cfg U64 U64 U64 U64 := { s0 with ph := Function.update s0.ph 0#u64 (.arm (.start k)) }
  let s2 : Cfg U64 U64 U64 U64 := { s1 with ph := Function.update s1.ph 0#u64 (.loc (.start k) (.start k) ∅) }
  have p1 : s1.ph 0#u64 = .arm (.start k) := by simp [s1]
  have p2 : s2.ph 0#u64 = .loc (.start k) (.start k) ∅ := by simp [s2]
  have n0 : ¬ E2E.SerStep s0 0#u64 := fun h => by have h1 : s0.gate = .closed := h.1; rw [hg] at h1; cases h1
  have n1 : ¬ E2E.SerStep s1 0#u64 := fun h => by have h1 : s0.gate = .closed := h.1; rw [hg] at h1; cases h1
  have f1 : Fl4StepPA (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 0#u64 s1 K0 :=
    ⟨fun _ h => (by rw [p1] at h; cases h; exact .start _), fun _ _ _ h => (by rw [hi] at h; cases h),
      fun h => absurd h n0, fun _ => rfl⟩
  have f2 : Fl4StepPA (EpochAP st) (fl4LocPBL st ar hA hm) s1 K0 0#u64 s2 K0 :=
    ⟨fun _ h => (by rw [p2] at h; cases h), fun _ _ _ h => (by rw [p1] at h; cases h), fun h => absurd h n1, fun _ => rfl⟩
  have x1 : ExecPARSer st (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s1 K0 :=
    .step .refl (.step (.arm _ hi)) f1 fun h => absurd h n0
  have x2 : ExecPARSer st (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s2 K0 :=
    .step x1 (.step (.enter p1 hg)) f2 fun h => absurd h n1
  obtain ⟨hB, H, R, hW⟩ := wireIU_execSer (fl4LocPBL_wire st ar hA hm) (fun _ _ he => he.vmLay) h0 hA0 hB0.rok hM0 hB0
    hMd0 hBu0 x2
  obtain ⟨-, -, -, hK', hM, e, hq, -⟩ := exec_safeRunPAR h0 hA0 hB0.rok hM0 hB0 x2.toExec
  exact ⟨s2, x2, p2, hW.cdtAtL hK'.1 hq.vmLay hM p2 hμ, bufU_start hq.vmLay hB hμ⟩

end wit

section boot
open Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit
open Fl4ProofsA64.P2.BootEpP (bootKP w1KP boot_epochAP w1_epochAP)
open Fl4ProofsA64.P2.BufBootRA (w0_bufSH w1_bufSH)
open Fl4ProofsA64.P2.OwnMap (cls ko)
variable {A : Type} {ar : machine.Arch A} {hA : P0.ArchTotal ar} {hm : E2E.MasksWr bst}
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

set_option maxRecDepth 20000 in
/-- **`w1`: a body starts along an `ExecPARSer`, `CdtAtL` and `BufU` at `w1`'s own store state follow.** -/
theorem w1_startSer (P : BootLay1 kb ib nc) (k : E2E.SP) :
    ∃ s0 s : Cfg U64 U64 U64 U64, Init s0 ∧ ArmInv s0 ∧ s0.mem = (w1S kb ib nc r now mt sl uw).m ∧
      MapsPA (w1KP kb ib nc r now mt sl uw) s0 ∧
      ExecPARSer bst (EpochAP bst) (fl4LocPBL bst ar hA hm) s0 (w1KP kb ib nc r now mt sl uw) s
        (w1KP kb ib nc r now mt sl uw) ∧ s.ph 0#u64 = .loc (.start k) (.start k) ∅ ∧
      CdtAtL bst (w1KP kb ib nc r now mt sl uw).toKLayout (fun l => s.lk l = some 0#u64) (w1S kb ib nc r now mt sl uw) ∧
      BufU bst (w1KP kb ib nc r now mt sl uw).toKLayout.heap.tcbs (w1KP kb ib nc r now mt sl uw).toKLayout.user
        (w1S kb ib nc r now mt sl uw) := by
  let K0 := w1KP kb ib nc r now mt sl uw
  let s0 : Cfg U64 U64 U64 U64 :=
    { mem := (w1S kb ib nc r now mt sl uw).m, gate := .opn, holder := none, seen := ∅, lk := fun _ => none,
      ph := fun _ => .idle, own := ownP K0, cls := cls K0.toKLayout, ko := ko K0.toKLayout (w1S kb ib nc r now mt sl uw).m,
      log := [] }
  obtain ⟨s, x, hs, hc, hb⟩ := startSer_facts (ar := ar) (hA := hA) (hm := hm) (s0 := s0) (K0 := K0)
    ⟨rfl, fun _ h => h⟩ (fun _ _ h => by cases h) (w1_epochAP P) ⟨rfl, rfl, rfl⟩
    ⟨w1S kb ib nc r now mt sl uw, fun b _ _ => rfl, (w1_mdbST (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).mdbS⟩
    (w1_bufSH P) rfl rfl k (σ := w1S kb ib nc r now mt sl uw) (fun _ _ _ => rfl)
  exact ⟨s0, s, ⟨rfl, fun _ h => h⟩, (fun _ _ h => by cases h), rfl, ⟨rfl, rfl, rfl⟩, x, hs, hc, hb⟩

set_option maxRecDepth 20000 in
/-- **`w0`: the same from the kernel's boot state.** -/
theorem w0_startSer (P : BootLay kb ib nc) (k : E2E.SP) :
    ∃ s0 s : Cfg U64 U64 U64 U64, Init s0 ∧ ArmInv s0 ∧ s0.mem = (bootS kb ib nc r now mt).m ∧
      MapsPA (bootKP kb ib nc r now mt) s0 ∧
      ExecPARSer bst (EpochAP bst) (fl4LocPBL bst ar hA hm) s0 (bootKP kb ib nc r now mt) s
        (bootKP kb ib nc r now mt) ∧ s.ph 0#u64 = .loc (.start k) (.start k) ∅ ∧
      CdtAtL bst (bootKP kb ib nc r now mt).toKLayout (fun l => s.lk l = some 0#u64) (bootS kb ib nc r now mt) ∧
      BufU bst (bootKP kb ib nc r now mt).toKLayout.heap.tcbs (bootKP kb ib nc r now mt).toKLayout.user
        (bootS kb ib nc r now mt) := by
  let K0 := bootKP kb ib nc r now mt
  let s0 : Cfg U64 U64 U64 U64 :=
    { mem := (bootS kb ib nc r now mt).m, gate := .opn, holder := none, seen := ∅, lk := fun _ => none,
      ph := fun _ => .idle, own := ownP K0, cls := cls K0.toKLayout, ko := ko K0.toKLayout (bootS kb ib nc r now mt).m,
      log := [] }
  obtain ⟨s, x, hs, hc, hb⟩ := startSer_facts (ar := ar) (hA := hA) (hm := hm) (s0 := s0) (K0 := K0)
    ⟨rfl, fun _ h => h⟩ (fun _ _ h => by cases h) (boot_epochAP P) ⟨rfl, rfl, rfl⟩
    ⟨bootS kb ib nc r now mt, fun b _ _ => rfl, (boot_mdbST (r := r) (now := now) (mt := mt) P).mdbS⟩
    (w0_bufSH P) rfl rfl k (σ := bootS kb ib nc r now mt) (fun _ _ _ => rfl)
  exact ⟨s0, s, ⟨rfl, fun _ h => h⟩, (fun _ _ h => by cases h), rfl, ⟨rfl, rfl, rfl⟩, x, hs, hc, hb⟩

end boot

end

end Fl4ProofsA64.P2.E2EVA
