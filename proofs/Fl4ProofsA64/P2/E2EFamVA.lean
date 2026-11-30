/-
# P2 (AArch64 top, stage 2): **the shape of FL4's AArch64 local-path family under rules 7 and 8**

The AArch64 counterpart of x86_64's `P2/E2EVFam.lean`, over a map instance `M : E2EVA.VMapA` (`P2/E2EVA.lean`):

* **`CutOK`**: what `LocalPath.cutLiftVA` takes of an `own`-level path: `AvoidW7`, `AvDecA`, `prog` [P], `vqU` [J];
* **`SlotCA M ι`** (x86_64 `SlotC`, route C): a path at `M.toK K` where `Prem i K m` holds, with `CutOK` there;
  `SlotCA.lift`: the path cut and lifted to `M.ow` (`cutLiftVA`), the empty path (`E2EA.LocalPath.void`) off
  `Prem`; `SlotCA.startAt`: a start state of the path with `VcEnt` / `VcOut` is a start of the lifted slot;
* **`SlotNA M ν`**, the **`vq` slot** (x86_64 `SlotN` / `Fl4Loc.vq`): paths stated directly for `M.ow`, where their
  premises hold. At integration P2-A64V's `vxa_localPathV` (`P2/VexitAUserWr.lean` on `par/p2-a64v`: the
  `ARMVCPURun` exit as `E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user)`
  over `VxPreV`) is the `path` of a `SlotNA` for the `OwnMapV` instance (`M.ow K = ownV K` by definition), with
  `Prem` its premise record (`VxLay` / `VcLink` / `hmA` [J], `VcOK`, `WcetConst` / `hg0` / `hlk` [P]);
* **`VcUF`** [J] (moved here from `P2/E2EFl4VA.lean` in P2-A64X gen 4, statement unchanged): an aligned user write
  keeps `VcEnt` / `VcOut` at a path's entry states;
* **`Fl4LocVA`**: the route-C slots (`vmF vmR io st irq sl`, x86_64's order, then `nbw`, AArch64's NBWait: P2-A64X
  gen 4) and `vq`; `Fl4IxVA`, `Fl4LocVA.paths : PathsVA M (Fl4IxVA …)`;
* **`serializable_fl4_localGVA`**: every `ExecVA` over `Fl4LocVA.paths` (core steps and hardware steps) that
  reaches a state with no local path in progress is serializable (gen 14: under an epoch predicate `Q` that holds
  at boot, `hQ0`).

Premises: `serializable_e2eVA`'s; per slot its `Prem` (asked only where the slot's path starts) and `CutOK` under
it.
-/
import Fl4ProofsA64.P2.E2EVCutA
import Fl4ProofsA64.P2.E2EVA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2E Fl4ProofsA64.P2.E2EA
open Fl4ProofsA64.P2.AvoidWA
open Fl4ProofsA64.P2.OwnMap (KLayout own RegionOK)
open Fl4Proofs.P2.Serial (Owner ClsOwner Cfg Init ArmInv NoLoc RunAll)

noncomputable section
open Classical

/-- **What the A64 lift takes of a path** (`LocalPath.cutLiftVA`'s premises). -/
structure CutOK {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64} {User : U64 → Prop}
    (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (P : LocalPath (own K) cls ko User) : Prop where
  av : AvoidW7 K Vc vcpuOf P
  dec : AvDecA K Vc vcpuOf P
  /-- [P] the program premise at the cut set's alternatives. -/
  prog : IsProgOn (P.F P.ar) P.ar P.st
    (@AltOf P.S P.st P.L (PreQ P.Pre (VQ K Vc vcpuOf P)) (rsE (VDataA K Vc vcpuOf) P.RS) cls ko User) P.p
  /-- [J] an aligned user write keeps `VcEnt` / `VcOut`. -/
  vqU : ∀ s b v, P.Pre s → VQ K Vc vcpuOf P s → User b → Aligned b → VQ K Vc vcpuOf P (P.L.wr s b v)

/-- **`VcUF`** [J]: at the entry states `Pre`, an aligned user write keeps `VcEnt` and `VcOut`. -/
def VcUF {S : Type} (st : machine.Store S) [L : LawfulStore st] (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64)
    (Pre : S → Prop) : Prop :=
  ∀ s b v, Pre s → VcEnt K vcpuOf (L.mem s) (L.curW s) → VcOut Vc (L.ksb s) (L.mem s) → b ∈ K.user → Aligned b →
    VcEnt K vcpuOf (L.mem (L.wr s b v)) (L.curW (L.wr s b v)) ∧ VcOut Vc (L.ksb (L.wr s b v)) (L.mem (L.wr s b v))

variable {M : VMapA}

/-- The lift of a path with `CutOK`, at a layout of `M`. -/
def LocalPath.liftA {K : M.KV} (hK : M.ROK K) {m : U64 → U64}
    (P : LocalPath (own (M.toK K)) (OwnMap.cls (M.toK K)) (OwnMap.ko (M.toK K) m) (· ∈ (M.toK K).user))
    (C : CutOK (M.toK K) (M.Vc K) (M.vcpuOf K) P) :
    LocalPath (M.ow K) (OwnMap.cls (M.toK K)) (OwnMap.ko (M.toK K) m) (· ∈ (M.toK K).user) :=
  LocalPath.cutLiftVA (M.spec K hK) (M.base K hK) (M.user K hK) (M.vn K hK)
    (fun _ hx => ko_vdataA (M.base K hK) (M.vn K hK) hx m) P C.av C.dec C.prog C.vqU

/-! ## Conditional slots -/

/-- **A route-C slot**: a path at `M.toK K` where `Prem i K m` holds, with `CutOK` there. -/
structure SlotCA (M : VMapA) (ι : Type) : Type 1 where
  Prem : ι → M.KV → (U64 → U64) → Prop
  path : ∀ i (K : M.KV) m, M.ROK K → Prem i K m →
    LocalPath (own (M.toK K)) (OwnMap.cls (M.toK K)) (OwnMap.ko (M.toK K) m) (· ∈ (M.toK K).user)
  C : ∀ i K m hK h, CutOK (M.toK K) (M.Vc K) (M.vcpuOf K) (path i K m hK h)

/-- **The `vq` slot**: paths stated for `M.ow`, where `Prem i K m` holds. -/
structure SlotNA (M : VMapA) (ν : Type) : Type 1 where
  Prem : ν → M.KV → (U64 → U64) → Prop
  path : ∀ j (K : M.KV) m, M.ROK K → Prem j K m →
    LocalPath (M.ow K) (OwnMap.cls (M.toK K)) (OwnMap.ko (M.toK K) m) (· ∈ (M.toK K).user)

/-- The slot cut and lifted, completed by the empty path. -/
def SlotCA.lift {ι : Type} (D : DfltA) (X : SlotCA M ι) : PathsVA M ι :=
  fun i K m hK => if h : X.Prem i K m then LocalPath.liftA hK (X.path i K m hK h) (X.C i K m hK h) else
    E2EA.LocalPath.void D (OwnMap.ko_aligned (M.base K hK) (M.user K hK) m)

/-- The `vq` slot completed by the empty path. -/
def SlotNA.fam {ν : Type} (D : DfltA) (X : SlotNA M ν) : PathsVA M ν :=
  fun j K m hK => if h : X.Prem j K m then X.path j K m hK h else
    E2EA.LocalPath.void D (OwnMap.ko_aligned (M.base K hK) (M.user K hK) m)

theorem SlotCA.lift_pos {ι : Type} (D : DfltA) (X : SlotCA M ι) {i : ι} {K : M.KV} {m : U64 → U64}
    {hK : M.ROK K} (h : X.Prem i K m) :
    X.lift D i K m hK = LocalPath.liftA hK (X.path i K m hK h) (X.C i K m hK h) :=
  dif_pos h

theorem SlotNA.fam_pos {ν : Type} (D : DfltA) (X : SlotNA M ν) {j : ν} {K : M.KV} {m : U64 → U64}
    {hK : M.ROK K} (h : X.Prem j K m) : X.fam D j K m hK = X.path j K m hK h :=
  dif_pos h

/-- **Starting a route-C slot**: where its premises hold, a start state of the slot's path (its `Pre` with `VcEnt`
/ `VcOut`, core, locks, memory link) is a start of the lifted slot (the glue's `Fl4StepVA.start` [P] for this
slot). -/
theorem SlotCA.startAt {ι : Type} (D : DfltA) (X : SlotCA M ι) {i : ι} {K : M.KV} {m : U64 → U64}
    {hK : M.ROK K} (h : X.Prem i K m) {c : U64} {hs : U64 → Prop} {μ : U64 → U64}
    (σ : (X.path i K m hK h).S) (a : (X.path i K m hK h).A) (hP : (X.path i K m hK h).Pre σ)
    (hQ : VQ (M.toK K) (M.Vc K) (M.vcpuOf K) (X.path i K m hK h) σ)
    (hc : (X.path i K m hK h).L.cpu σ = c) (hl : (X.path i K m hK h).Locks σ = hs)
    (hμ : ∀ x, Aligned x → x ∉ (M.toK K).user → (X.path i K m hK h).L.mem σ x = μ x) :
    ∃ q, StartAt (X.lift D i K m hK) c hs μ q := by
  rw [X.lift_pos D h]
  exact ⟨_, σ, a, ⟨hP, hQ⟩, hc, hl, hμ, rfl⟩

theorem SlotNA.startAt {ν : Type} (D : DfltA) (X : SlotNA M ν) {j : ν} {K : M.KV} {m : U64 → U64}
    {hK : M.ROK K} (h : X.Prem j K m) {c : U64} {hs : U64 → Prop} {μ : U64 → U64}
    (σ : (X.path j K m hK h).S) (a : (X.path j K m hK h).A) (hP : (X.path j K m hK h).Pre σ)
    (hc : (X.path j K m hK h).L.cpu σ = c) (hl : (X.path j K m hK h).Locks σ = hs)
    (hμ : ∀ x, Aligned x → x ∉ (M.toK K).user → (X.path j K m hK h).L.mem σ x = μ x) :
    ∃ q, StartAt (X.fam D j K m hK) c hs μ q := by
  rw [X.fam_pos D h]
  exact ⟨_, σ, a, hP, hc, hl, hμ, rfl⟩

/-- The route-C slot of a path A64 does not have yet: no index. -/
def SlotCA.none : SlotCA M Empty where
  Prem i := i.elim
  path i := i.elim
  C i := i.elim

/-- The `vq` slot with no path. -/
def SlotNA.none : SlotNA M Empty where
  Prem j := j.elim
  path j := j.elim

/-! ## FL4's local paths -/

/-- **FL4's AArch64 local-path family under rules 7 and 8** (module docstring). -/
structure Fl4LocVA (M : VMapA) (ιF ιR ιI ιS ιT ιL ιN ν : Type) : Type 1 where
  /-- VM fault (`handle_vm_fault_local`). -/
  vmF : SlotCA M ιF
  /-- VM ReplyRecv (`handle_reply_recv_vm_local`). -/
  vmR : SlotCA M ιR
  /-- I/O port (x86_64 only). -/
  io : SlotCA M ιI
  /-- `TCB_SetTimer` (`handle_set_timer_local`). -/
  st : SlotCA M ιS
  /-- The timer interrupt (`handle_timer_irq_local`). -/
  irq : SlotCA M ιT
  /-- syscall_local (`handle_syscall_local`). -/
  sl : SlotCA M ιL
  /-- NBWait (`handle_nbwait_local`; AArch64). -/
  nbw : SlotCA M ιN
  /-- Paths stated for `M.ow` (P2-A64V's `vxa_localPathV` at integration). -/
  vq : SlotNA M ν

/-- Which local path, with which arguments. -/
inductive Fl4IxVA (ιF ιR ιI ιS ιT ιL ιN ν : Type) : Type where
  | vmF (i : ιF) | vmR (i : ιR) | io (i : ιI) | st (i : ιS) | irq (i : ιT) | sl (i : ιL) | nbw (i : ιN) | vq (j : ν)

/-- **The family**: every route-C slot cut and lifted, `vq` as it is. -/
def Fl4LocVA.paths {ιF ιR ιI ιS ιT ιL ιN ν : Type} (D : DfltA) (F : Fl4LocVA M ιF ιR ιI ιS ιT ιL ιN ν) :
    PathsVA M (Fl4IxVA ιF ιR ιI ιS ιT ιL ιN ν)
  | .vmF i => F.vmF.lift D i
  | .vmR i => F.vmR.lift D i
  | .io i => F.io.lift D i
  | .st i => F.st.lift D i
  | .irq i => F.irq.lift D i
  | .sl i => F.sl.lift D i
  | .nbw i => F.nbw.lift D i
  | .vq j => F.vq.fam D j

/-- **End to end over FL4's AArch64 local-path family under rules 7 and 8** (generic in the slots). -/
theorem serializable_fl4_localGVA {Q : M.KV → (U64 → U64) → Prop} {ιF ιR ιI ιS ιT ιL ιN ν : Type} (D : DfltA)
    (F : Fl4LocVA M ιF ιR ιI ιS ιT ιL ιN ν)
    {s0 s : Cfg U64 U64 U64 U64} {K0 K : M.KV} (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : M.ROK K0)
    (hM0 : MapsVA M K0 s0) (hQ0 : Q K0 s0.mem) (h : ExecVA M Q (F.paths D) s0 K0 s K) (hq : NoLoc s) :
    RunAll s.log s0.mem s.mem :=
  serializable_e2eVA _ h0 hA0 hK0 hM0 hQ0 h hq

end
end Fl4ProofsA64.P2.E2EVA
