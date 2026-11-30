/-
# P2 (AArch64 integration): **the VM-timer and VM-entry-ready paths at the integration's premises** (`CutVtA`)

P2-A64X gen 10 (the Architect's CutVtA plan). P2-A64VT's `vt_localPathG` (`P2/VtLP.lean`) and `vre_localPathG`
(`P2/VreLP.lean`) are stated for `ownV` directly (no cut), with VT-specific premises. Here they are restated over what
the A64 top already carries:

* **`E2E.LocalPath.restrict`**: a local path with its entry states narrowed to `Q ⊆ Pre` (`Q` kept by aligned user
  writes); same body, sets and obligations.
* **`vfar_ntfnA`** (x86_64 `vfar_ntfn`, `P2/E2EVHeap.lean`): a notification's `TAIL_STATE` is `VFar`, from P1's `BXI`.
* **`VtEntB`**: `VtEntA` less **`iqV`** and **`nfar`**; **`VtEntB.toA`** derives both:
  - `iqV` (the IRQ's state word, `ksb + 224 + 8 irq`, is in no VCPU) from P1's VCPU typing at the layout's typing
    state (`VcTy.ks`: no VCPU word is a word of the first 223488 bytes of the kernel-state block; `VcOK.fit`), with
    `VxLay.vA` and `IrqLayC.iq`'s alignment (`vlj_down`);
  - `nfar` from the entry's `BXI` (`vfar_ntfnA`; the bound notification is in `Nt`, `XInv`'s `bnd`) and `Nt` typed
    in the heap.
* **`LayVt`** [J] (S1a): `E2EFl4VXS`'s `LayVb'` with the index heap `i.H` as the typing heap (so `Nt = H.ntfns` types
  P1's notifications in `i.H`); **`LayVt.facts`**: `VxLay`, `LayIxb`, `hNt`, `VcTy.ks`, `VcOK.fit`.
* **`VtPremVB`** / **`vt_localPathX`**: `vt_localPathG` with `hLay` / `hNt` / `iqV` / `nfar` from `LayVt`,
  **`hlk`** from **`rd : LkKernelReadsA`** [P] (`kd_of_kernelReads_Ub` at `LayVt`'s `LayIxb`), `MasksWr` the top's,
  entry states `VtEntB`;
  **`VrePremVB`** / **`vre_localPathX`**: `vre_localPathG` likewise (`hLay` from `LayVt`, `hlk` from `rd`).

Premises of `vt_localPathX` (no [W]): `hm` [P] (`MasksWr`, the top's), `hA`, `RegionOKV` / `UserOKV` (the map
instance's `ROK`); `VtPremVB`: `lv : LayVt` [J] (S1a), `hmA` [J], `hEU` [J] (at `VtEntB`), `rd` [P]
(`LkKernelReadsA`); entry states `VtEntB`: `VrePre`'s (`VBase`, `ntw` [J]), `hub` [P], `sl` / `ly` / `aff` [J].
`iqV`, `nfar`, `hLay`, `hNt`, `hlk` discharged. `vre_localPathX`: `lv` [J], `hEU` [J], `rd` [P]; entry states `VrePre`.
-/
import Fl4ProofsA64.P2.VtLP
import Fl4ProofsA64.P2.E2EFl4VX
import Fl4ProofsA64.P2.KernDetA
import Fl4ProofsA64.P2.S1bIrq
import Fl4ProofsA64.P2.VcpuLayJ
open Aeneas Aeneas.Std Result

set_option autoImplicit false

/-! ## Narrowing a local path's entry states -/

namespace Fl4ProofsA64.P2.E2E
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.PathObl
open Fl4Proofs.P2.Serial (Owner ClsOwner)

variable {own : (U64 → U64) → U64 → Owner U64 U64} {cls : U64 → U64 → U64}
  {ko : U64 → ClsOwner U64} {User : U64 → Prop}

/-- **`P` with its entry states narrowed to `Q`** (module docstring). -/
def LocalPath.restrict (P : LocalPath own cls ko User) (Q : P.S → Prop) (hQ : ∀ s, Q s → P.Pre s)
    (hQu : ∀ s b v, Q s → User b → Aligned b → Q (P.L.wr s b v)) : LocalPath own cls ko User where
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
  Pre := Q
  RS := P.RS
  WS := P.WS
  DS := P.DS
  isProg st' hn s hs a := P.isProg st' hn s (let ⟨s0, h0, hA⟩ := hs; ⟨s0, hQ s0 h0, hA⟩) a
  obl := by
    letI := P.L
    exact
      { acc := fun s a r h => P.obl.acc s a r (hQ s h)
        dec_alt := fun s a r h => P.obl.dec_alt s a r (hQ s h)
        read_own := fun s x h => P.obl.read_own s x (hQ s h)
        write_own := fun s x h => P.obl.write_own s x (hQ s h)
        aligned := fun s x h => P.obl.aligned s x (hQ s h)
        move := fun s a r h => P.obl.move s a r (hQ s h) }
  side := by
    letI := P.L
    exact
      { read_aligned := fun s s' a r h => P.side.read_aligned s s' a r (hQ s h)
        rs_aligned := fun s x h => P.side.rs_aligned s x (hQ s h)
        ko_aligned := P.side.ko_aligned
        user_free := fun s b v h hb ha => ⟨hQu s b v h hb ha, (P.side.user_free s b v (hQ s h) hb ha).2⟩ }
  once s s' a r h := P.once s s' a r (hQ s h)
  total := P.total
  masks := P.masks

end Fl4ProofsA64.P2.E2E

/-! ## `iqV` and `nfar` -/

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P1.W7.R.ST (VcW)
open Fl4ProofsA64.P2.OwnMap (KLayout region fld)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV InVcpu)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {irq : U64} {s : S}

/-- **A notification's `TAIL_STATE` is `VFar`** (x86_64 `vfar_ntfn`): outside the TCBs and nodes (`EpsWit`'s
placement), apart from the SCs (`ObjsOK.ntOSc`). -/
theorem vfar_ntfnA (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) {n : U64} (hn : n ∈ Nt)
    (hnH : H n = some .ntfn) :
    VFar st T Cs Scs Z s (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE) := by
  obtain ⟨⟨Q, R, hq⟩, -, hX, -, -⟩ := hI
  obtain ⟨E, EQ, w1, -, -, -, -, ty⟩ := hq.eps
  have hE : n ∈ E := (ty.2.2.1 n).2 (Or.inr hnH)
  obtain ⟨hP, hON, -⟩ := w1 n hE
  have hO := hX.1
  obtain ⟨hal, hfit⟩ := hO.ntP n hn
  have e8 : layout.ntfn.TAIL_STATE.val = 8 := by simp [layout.ntfn.TAIL_STATE]
  have hb : (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE).val = n.val + 8 := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, e8]; omega
  have p12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  refine ⟨⟨?_, fun t ht => ?_, fun c hc => ?_⟩, fun c hc hin => ?_⟩
  · show (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE).val % 8 = 0
    rw [hb]; omega
  · rw [hb, p12]
    rcases hP.disj t ht with h | h
    · rw [p12] at h; exact Or.inr (by omega)
    · exact Or.inl (by omega)
  · rw [hb]
    rcases hON.1 c hc with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · have h := hO.ntOSc n hn c hc
    unfold InSC at hin
    rw [hb] at hin
    omega

variable (st) in
/-- **The VM-timer entry facts less `iqV` and `nfar`** (module docstring; fields as `VtEntA`'s). -/
structure VtEntB (K : KLayoutV) (T Cs Ω : Set U64) (H : Heap) (Sg Rp Scs Nt : Set U64) (Z : U64 → Nat)
    (Ac : Set U64) (irq : U64) (s : S) : Prop extends VrePre st K T Cs Ω H Sg Rp Scs Nt Z Ac s where
  /-- [P] the current thread has no bound VCPU (FL4 PR #134; `VtEntA.hub`). -/
  hub : CurUnbound K.vcpuOf (L.curW s)
  /-- [J] P2-A64T's timer-path layout facts (`VtEntA.sl`). -/
  sl : StLay K.toKLayout st T Scs Z s
  /-- [J] the IRQ layout without `RUN_VCPU = 0` (`VtEntA.ly`). -/
  ly : IrqLayC K.toKLayout st Nt irq s
  /-- [J] p2j `AffSc` (`VtEntA.aff`). -/
  aff : ∀ t ∈ T, L.mem s (scA t) ≠ 0#u64 → L.mem s (scCoreA (L.mem s (scA t))) = L.mem s (affA t)

/-- `VtEntA` gives `VtEntB` (forgetting `iqV`, `nfar`). -/
theorem VtEntA.toB (E : VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s) :
    VtEntB st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s :=
  ⟨E.toVrePre, E.hub, E.sl, E.ly, E.aff⟩

/-- **`VtEntB` gives `VtEntA`** (module docstring): `iqV` from `VcTy.ks` / `VcOK.fit` at the layout's base, `nfar`
from `BXI` (`vfar_ntfnA`) and `Nt` typed in `H`. -/
theorem VtEntB.toA
    (hks : ∀ b, VcW K.vcpus b → ∀ o : U64, o.val < 223488 → core.num.U64.wrapping_add K.ksb o ≠ b)
    (hfit : ∀ v ∈ K.vcpus, v.val + 4096 ≤ 2 ^ 64) (hNt : ∀ q ∈ Nt, H q = some .ntfn)
    (E : VtEntB st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s) : VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s where
  toVrePre := E.toVrePre
  hub := E.hub
  sl := E.sl
  ly := E.ly
  aff := E.aff
  iqV := by
    rintro hb i hi ⟨v, hv, h1, h2⟩
    obtain ⟨q1, -⟩ := E.ly.iq hb i hi
    have hvA : v.val % 8 = 0 := E.lay.vA v hv
    obtain ⟨a, ha, hW⟩ := vlj_down hv (hfit v hv) hvA h1 h2
    have hiv := S1b.state_off_val hb hi
    have q1' : (core.num.U64.wrapping_add (L.ksb s) i).val % 8 = 0 := q1
    have e : a = core.num.U64.wrapping_add (L.ksb s) i := UScalar.eq_of_val_eq (by omega)
    exact hks a hW i (by omega) (by rw [E.kb, e])
  nfar := fun hb =>
    have hn := E.bxi.2.2.1.2.2.bnd _ E.toVBase.cT hb
    vfar_ntfnA E.bxi hn (hNt _ hn)

end

end Fl4ProofsA64.P2.PathObl

/-! ## The premise records and the corollaries -/

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P1.W7.R.ST (VcW)
open Fl4ProofsA64.P2.S1b (LayIxb UbA EntryInvA PlaceA layoutVA vxLay_Ub LkKernelReadsA kd_of_kernelReads_Ub)
open Fl4ProofsA64.P2.OwnMap (fld oAFFINITY)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV)

noncomputable section

/-- The VM-timer interrupt: the `ARMVCPURun` index (P1's sets, the locks) and the run's arguments. -/
structure VtArgA (S : Type) : Type where
  x : VxArgA S
  irq : U64
  pl : localtimer.TimerIrqPlan
  n : U64

/-- `arm_vm_entry_ready`: the `ARMVCPURun` index and the notification argument. -/
structure VreArgA (S : Type) : Type where
  x : VxArgA S
  n : U64

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)

/-- **[J] (S1a) the layout is the bridge layout at `i.Ub` of a typing state whose heap is `i.H`** (`LayVb'` with the
heap fixed to the index's: P1's sets `i.Nt` / `i.T` / `i.Scs` / `i.Z` are `i.H`'s). -/
def LayVt (i : VxArgA S) (K : KLayoutV) : Prop :=
  ∃ (s : S) (U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (n : Nat) (m : U64 → U64),
    K = layoutVA i.H (L.ksb s) n i.OS i.Ub i.Vc m ∧ EntryInvA st i.H i.Cs i.OS U Ac Pp Tb Lv s ∧
      PlaceA st i.H i.OS U Pp s ∧ UbA st i.H i.Cs i.OS i.Vc Pp i.Ub s ∧ (∀ c : U64, c ∈ i.Cs ↔ c.val < n) ∧
      n ≤ 128 ∧ i.Nt = i.H.ntfns ∧ i.T = i.H.tcbs ∧ i.Scs = i.H.scs ∧ i.Z = i.H.scBits

variable {st}

/-- **What `LayVt` gives** (module docstring): `VxLay` (`vxLay_Ub`), a `LayIxb` (`LayIxb.of`), `Nt` typed in `i.H`,
and P1's VCPU typing at the layout's base (`VcTy.ks`, `VcOK.fit`). -/
theorem LayVt.facts {i : VxArgA S} {K : KLayoutV} (h : LayVt st i K) :
    VxLay K ∧ LayIxb st K.toKLayout i.T i.Cs i.H i.H.frame i.Scs i.Z ∧ (∀ q ∈ i.Nt, i.H q = some .ntfn) ∧
      (∀ b, VcW K.vcpus b → ∀ o : U64, o.val < 223488 → core.num.U64.wrapping_add K.ksb o ≠ b) ∧
      ∀ v ∈ K.vcpus, v.val + 4096 ≤ 2 ^ 64 := by
  obtain ⟨s, U, Ac, Pp, Tb, Lv, n, m, rfl, E, P, W, hcs, hn, hN, hT, hS, hZ⟩ := h
  refine ⟨vxLay_Ub E P W hcs hn m, ?_, fun q hq => by rw [hN] at hq; exact hq, W.vty.ks, W.vc.fit⟩
  rw [hT, hS, hZ]
  exact Fl4ProofsA64.P2.S1b.LayIxb.of E P W hcs hn

variable (st)

/-- **The VM-timer path's premises at `(K, m)`** (module docstring). -/
structure VtPremVB (j : VtArgA S) (K : KLayoutV) (m : U64 → U64) : Prop where
  /-- [J] (S1a) the layout is the bridge layout of a typing state with heap `j.x.H` (`LayVt`). -/
  lv : LayVt st j.x K
  /-- [J] the snapshot's `AFFINITY` words (`vt_localPathG`'s `hmA`, at `VtEntB` states). -/
  hmA : ∀ s, VtEntB st K j.x.T j.x.Cs j.x.Ω j.x.H j.x.Sg j.x.Rp j.x.Scs j.x.Nt j.x.Z j.x.Ac j.irq s →
    ∀ d, K.heap d = some .tcb → m (fld d oAFFINITY) = L.mem s (fld d oAFFINITY)
  /-- [J] an aligned user write keeps the entry facts (`vt_localPathG`'s `hEU`, at `VtEntB`). -/
  hEU : ∀ s b v, VtEntB st K j.x.T j.x.Cs j.x.Ω j.x.H j.x.Sg j.x.Rp j.x.Scs j.x.Nt j.x.Z j.x.Ac j.irq s →
    b ∈ K.user → Aligned b →
    VtEntB st K j.x.T j.x.Cs j.x.Ω j.x.H j.x.Sg j.x.Rp j.x.Scs j.x.Nt j.x.Z j.x.Ac j.irq (L.wr s b v)
  /-- [P] the lock map reads only aligned kernel words (the shared `LkKernelReadsA`; `hlk` from it). -/
  rd : LkKernelReadsA (L := L) K.toKLayout j.x.Locks

/-- **`arm_vm_entry_ready`'s premises at `(K, m)`** (module docstring). -/
structure VrePremVB (j : VreArgA S) (K : KLayoutV) (m : U64 → U64) : Prop where
  /-- [J] (S1a) `LayVt`. -/
  lv : LayVt st j.x K
  /-- [J] an aligned user write keeps the entry facts (`vre_localPathG`'s `hEU`). -/
  hEU : ∀ s b v, VrePre st K j.x.T j.x.Cs j.x.Ω j.x.H j.x.Sg j.x.Rp j.x.Scs j.x.Nt j.x.Z j.x.Ac s →
    b ∈ K.user → Aligned b →
    VrePre st K j.x.T j.x.Cs j.x.Ω j.x.H j.x.Sg j.x.Rp j.x.Scs j.x.Nt j.x.Z j.x.Ac (L.wr s b v)
  /-- [P] `LkKernelReadsA`. -/
  rd : LkKernelReadsA (L := L) K.toKLayout j.x.Locks

variable {st}
variable (hm : E2E.MasksWr st) (hA : P0.ArchTotal ar)

/-- **The VM-timer run as a local path at the integration's premises** (module docstring): `vt_localPathG` with
`hLay` / `hNt` / `hlk` from `VtPremVB`, entry states narrowed to `VtEntB` (`iqV`, `nfar` by `VtEntB.toA`). -/
def vt_localPathX {j : VtArgA S} {K : KLayoutV} {m : U64 → U64} (hK : RegionOKV K) (hU : UserOKV K)
    (h : VtPremVB st j K m) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) :=
  have F := h.lv.facts
  (vt_localPathG (st := st) (T := j.x.T) (Cs := j.x.Cs) (Ω := j.x.Ω) (H := j.x.H) (Sg := j.x.Sg) (Rp := j.x.Rp)
      (Scs := j.x.Scs) (Nt := j.x.Nt) (Z := j.x.Z) (Ac := j.x.Ac) (Locks := j.x.Locks)
      ar hm hA hK hU F.1 F.2.2.1 m j.irq j.pl j.n (fun s E => h.hmA s E.toB)
      (fun s b v E hb hba => (h.hEU s b v E.toB hb hba).toA F.2.2.2.1 F.2.2.2.2 F.2.2.1)
      (fun s _ v hb hba => (kd_of_kernelReads_Ub F.2.1 h.rd s).wr hb hba v)).restrict
    (VtEntB (L := L) st K j.x.T j.x.Cs j.x.Ω j.x.H j.x.Sg j.x.Rp j.x.Scs j.x.Nt j.x.Z j.x.Ac j.irq)
    (fun _ E => E.toA F.2.2.2.1 F.2.2.2.2 F.2.2.1) h.hEU

/-- **`arm_vm_entry_ready` as a local path at the integration's premises** (`vre_localPathG`, `hLay` / `hlk` from
`VrePremVB`). -/
def vre_localPathX {j : VreArgA S} {K : KLayoutV} {m : U64 → U64} (hK : RegionOKV K) (hU : UserOKV K)
    (h : VrePremVB st j K m) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) :=
  have F := h.lv.facts
  vre_localPathG (st := st) (T := j.x.T) (Cs := j.x.Cs) (Ω := j.x.Ω) (H := j.x.H) (Sg := j.x.Sg) (Rp := j.x.Rp)
    (Scs := j.x.Scs) (Nt := j.x.Nt) (Z := j.x.Z) (Ac := j.x.Ac) (Locks := j.x.Locks)
    ar j.n hK hU F.1 hm m h.hEU (fun s _ v hb hba => (kd_of_kernelReads_Ub F.2.1 h.rd s).wr hb hba v)

end

end

end Fl4ProofsA64.P2.E2EVA
