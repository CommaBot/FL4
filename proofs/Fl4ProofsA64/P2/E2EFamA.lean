/-
# P2 (AArch64 top, stage 1): **the shape of FL4's local-path family under `OwnMap.own`**

AArch64's own text, the `own`-level counterpart of x86_64's `P2/E2EVFam.lean` (which is stated under rule 7,
`ownV`). A64 `E2E.serializable_e2e` (`P2/E2E.lean`) asks a `Paths ι` family: a path for *every* layout `K`, so a
path's own premises would have to hold at every `K`. As on x86_64:

* **Conditional slots** `SlotA ι`: a path given only where its premise record `Prem i K m` holds. `SlotA.fam`
  completes it to every layout with the empty path `LocalPath.void` (`Pre := False`, never started), so the
  premises are asked only at the layouts and memories where the glue starts the path (`Fl4Step.start` [P] has to
  produce `StartAt` of the slot's path, impossible for `void`): `SlotA.startAt`. Under `own` there is no lift
  (x86_64's `liftV` / `cutLiftV` and their `NoVcpuRW` / `AvoidV` [W]), so x86_64's route-U / route-C slots
  (`SlotU` / `SlotC`) are one kind here. `SlotA.none`: the slot of a path A64 does not have yet (index `Empty`).
* **`Fl4LocA`**: FL4's local paths, one slot each, in x86_64's order: VM fault (`vmF`), VM ReplyRecv (`vmR`), I/O
  port (`io`), `TCB_SetTimer` (`st`), timer interrupt (`irq`), syscall_local (`sl`). x86_64's `vq : PathsV ν` (paths
  stated for `ownV`, e.g. `vxa_localPath`) has no `own`-level counterpart: stage 2 (`own → ownV`). `Fl4IxA`
  indexes the union; `Fl4LocA.paths : E2E.Paths (Fl4IxA …)`.
* **`serializable_fl4_localGA`**: every `E2E.Exec` over `Fl4LocA.paths` that reaches a state with no local path in
  progress is serializable (`RunAll`). The concrete slots are in `P2/E2EFl4A.lean` (top theorem
  `serializable_fl4_localA` and its premise table).

Premises: `E2E.serializable_e2e`'s (`Init`, `ArmInv`, `RegionOK` / `UserOK` [J] and `Maps` at the start; per step
`Fl4Step`: `arm` [P], `start` [P], `ser` [J], `keep`); per slot its `Prem`, asked only where the slot's path starts.
-/
import Fl4ProofsA64.P2.E2E
import Fl4ProofsA64.P2.MoveOwn
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2E
open Fl4ProofsA64.P2.OwnMap (KLayout RegionOK)
open Fl4Proofs.P2.Serial (Owner ClsOwner Cfg Init ArmInv NoLoc RunAll)

noncomputable section
open Classical

/-! ## The empty path -/

/-- A store and an Arch instance to build the empty path on (FL4's own: any `LawfulStore` with `MasksWr` [P]). -/
structure DfltA : Type 1 where
  S : Type
  A : Type
  st : machine.Store S
  L : LawfulStore st
  ar : machine.Arch A
  masks : @MasksWr S st L

section void
variable {own : (U64 → U64) → U64 → Owner U64 U64} {cls : U64 → U64 → U64}
  {ko : U64 → ClsOwner U64} {User : U64 → Prop}

/-- **The empty path**: `Pre := False`, so it is never started (`StartAt` asks `Pre`); every obligation is vacuous
but `ko_aligned`, a fact about the layout. -/
def LocalPath.void (D : DfltA) (hko : ∀ x, ko x ≠ .free → Aligned x) : LocalPath own cls ko User where
  S := D.S
  A := D.A
  X := Unit
  st := D.st
  L := D.L
  ar := D.ar
  F := fun _ _ s a => ok ((), s, a)
  p := .ret ()
  Acc := fun _ => False
  Locks := fun _ _ => False
  Pre := fun _ => False
  RS := fun _ _ => False
  WS := fun _ _ => False
  DS := fun _ _ => False
  isProg := fun _ _ _ h _ => by obtain ⟨_, h0, _⟩ := h; exact h0.elim
  obl := by
    letI := D.L
    exact { acc := fun _ _ _ h => h.elim
            dec_alt := fun _ _ _ h => h.elim
            read_own := fun _ _ h => h.elim
            write_own := fun _ _ h => h.elim
            aligned := fun _ _ h => h.elim
            move := fun _ _ _ h => h.elim }
  side := by
    letI := D.L
    exact { read_aligned := fun _ _ _ _ h => h.elim
            rs_aligned := fun _ _ h => h.elim
            ko_aligned := hko
            user_free := fun _ _ _ h => h.elim }
  once := fun _ _ _ _ h => h.elim
  total := fun _ _ => ⟨_, rfl⟩
  masks := D.masks

theorem LocalPath.void_pre (D : DfltA) (hko : ∀ x, ko x ≠ .free → Aligned x) {σ : D.S} :
    ¬ (LocalPath.void (own := own) (cls := cls) (User := User) D hko).Pre σ := id

/-- The empty path is never started. -/
theorem LocalPath.void_startAt (D : DfltA) (hko : ∀ x, ko x ≠ .free → Aligned x) {c : U64} {hs : U64 → Prop}
    {μ : U64 → U64} {q : SP} :
    ¬ StartAt (LocalPath.void (own := own) (cls := cls) (User := User) D hko) c hs μ q :=
  fun ⟨_, _, hP, _⟩ => hP

end void

/-! ## Conditional slots -/

/-- **A slot**: a path at `K` where `Prem i K m` holds. -/
structure SlotA (ι : Type) : Type 1 where
  Prem : ι → KLayout → (U64 → U64) → Prop
  path : ∀ i (K : KLayout) m, RegionOK K → UserOK K → Prem i K m →
    LocalPath (OwnMap.own K) (OwnMap.cls K) (OwnMap.ko K m) (· ∈ K.user)

/-- The slot completed to every layout by the empty path. -/
def SlotA.fam {ι : Type} (D : DfltA) (X : SlotA ι) : Paths ι :=
  fun i K m hK hU => if h : X.Prem i K m then X.path i K m hK hU h else
    LocalPath.void D (OwnMap.ko_aligned hK hU m)

theorem SlotA.fam_pos {ι : Type} (D : DfltA) (X : SlotA ι) {i : ι} {K : KLayout} {m : U64 → U64}
    {hK : RegionOK K} {hU : UserOK K} (h : X.Prem i K m) : X.fam D i K m hK hU = X.path i K m hK hU h :=
  dif_pos h

/-- Off its premises a slot is the empty path, never started. -/
theorem SlotA.fam_neg {ι : Type} (D : DfltA) (X : SlotA ι) {i : ι} {K : KLayout} {m : U64 → U64}
    {hK : RegionOK K} {hU : UserOK K} (h : ¬ X.Prem i K m) {c : U64} {hs : U64 → Prop} {μ : U64 → U64}
    {q : SP} : ¬ StartAt (X.fam D i K m hK hU) c hs μ q := by
  unfold SlotA.fam
  rw [dif_neg h]
  exact LocalPath.void_startAt _ _

/-- **Starting a slot**: where its premises hold, a start state of the slot's path (its `Pre`, core, locks,
memory link) is a start of the slot (the glue's `Fl4Step.start` [P] for this slot). -/
theorem SlotA.startAt {ι : Type} (D : DfltA) (X : SlotA ι) {i : ι} {K : KLayout} {m : U64 → U64}
    {hK : RegionOK K} {hU : UserOK K} (h : X.Prem i K m) {c : U64} {hs : U64 → Prop} {μ : U64 → U64}
    (σ : (X.path i K m hK hU h).S) (a : (X.path i K m hK hU h).A) (hP : (X.path i K m hK hU h).Pre σ)
    (hc : (X.path i K m hK hU h).L.cpu σ = c) (hl : (X.path i K m hK hU h).Locks σ = hs)
    (hμ : ∀ x, Aligned x → x ∉ K.user → (X.path i K m hK hU h).L.mem σ x = μ x) :
    ∃ q, StartAt (X.fam D i K m hK hU) c hs μ q := by
  rw [X.fam_pos D h]
  exact ⟨_, σ, a, hP, hc, hl, hμ, rfl⟩

/-- **The slot of a path A64 does not have yet**: no index, so never started. -/
def SlotA.none : SlotA Empty where
  Prem i := i.elim
  path i := i.elim

/-! ## FL4's local paths -/

/-- **FL4's local-path family under `own`** (module docstring): six slots, x86_64's order. -/
structure Fl4LocA (ιF ιR ιI ιS ιT ιL : Type) : Type 1 where
  /-- VM fault (`handle_vm_fault_local`). -/
  vmF : SlotA ιF
  /-- VM ReplyRecv (`handle_reply_recv_vm_local`). -/
  vmR : SlotA ιR
  /-- I/O port (x86_64 only). -/
  io : SlotA ιI
  /-- `TCB_SetTimer` (`handle_set_timer_local`). -/
  st : SlotA ιS
  /-- The timer interrupt (`handle_timer_irq_local`). -/
  irq : SlotA ιT
  /-- syscall_local (`handle_syscall_local`: trap arm and ReplyRecv fast path). -/
  sl : SlotA ιL

/-- Which local path, with which arguments. -/
inductive Fl4IxA (ιF ιR ιI ιS ιT ιL : Type) : Type where
  | vmF (i : ιF) | vmR (i : ιR) | io (i : ιI) | st (i : ιS) | irq (i : ιT) | sl (i : ιL)

/-- **The family**: every slot completed by the empty path. -/
def Fl4LocA.paths {ιF ιR ιI ιS ιT ιL : Type} (D : DfltA) (F : Fl4LocA ιF ιR ιI ιS ιT ιL) :
    Paths (Fl4IxA ιF ιR ιI ιS ιT ιL)
  | .vmF i => F.vmF.fam D i
  | .vmR i => F.vmR.fam D i
  | .io i => F.io.fam D i
  | .st i => F.st.fam D i
  | .irq i => F.irq.fam D i
  | .sl i => F.sl.fam D i

/-- **End to end over FL4's local-path family under `own`** (module docstring; generic in the slots). -/
theorem serializable_fl4_localGA {ιF ιR ιI ιS ιT ιL : Type} (D : DfltA) (F : Fl4LocA ιF ιR ιI ιS ιT ιL)
    {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayout} (h0 : Init s0) (hA0 : ArmInv s0)
    (hK0 : RegionOK K0) (hU0 : UserOK K0) (hM0 : Maps K0 s0)
    (h : Exec (F.paths D) s0 K0 s K) (hq : NoLoc s) :
    RunAll s.log s0.mem s.mem :=
  serializable_e2e _ h0 hA0 hK0 hU0 hM0 h hq

end
end Fl4ProofsA64.P2.E2EA
