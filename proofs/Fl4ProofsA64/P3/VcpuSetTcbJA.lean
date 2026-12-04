/-
P3 (aarch64, A64-P3 S4 W2b-3): **Label 60 (`ARMVCPUSetTCB`) refinement** on `VcpuTopPostA`.

Provides:
- `fl4ReadStateToFrame_updKScA`, `fl4CompleteRun_updKScA`: pure spec commutation of
  `fl4ReadStateToFrame` and `fl4CompleteRun` with disjoint `kheap` updates (`updKSc`).
- `fl4SetTcb_rust_order_eqA`: equivalence between `vcpu.decode_set_tcb`'s Rust execution order
  (`fl4VcpuUnbindExt vc` → optional `fl4VcpuUnbindExt oldV` → optional `complete_run`/`cancel_run` →
  associate `(vc, t)`) and `fl4PerformVcpuInv (.setTcb vc t)` (`fl4VcpuSetTcbPre` →
  `fl4AssociateVcpuTcb`).
- `vcpu_set_tcb_jA`: `vcpu.decode_set_tcb` refines `decodeVcpuSetTcb` + `fl4PerformVcpuInv (.setTcb)`
  on `VcpuTopPostA`, for both `t = cur_thread` and `t ≠ cur_thread`, updating `Z.hw` via
  `VcpuVmRootA`.

Named premises: `[P] VcpuPlatAgreeA ar`, `[P] VcpuArchKeepsA ar AR`, `[P] VcpuVmRootA st ar AR`,
`[S]` local-core `remote_tcb_stall` affinity.
-/
import Fl4ProofsA64.P3.VcpuUnbindJA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Section 1: Pure spec commutation with disjoint `updKSc` -/

private theorem updKSc_commA (σ : State Unit) {p q : ObjRef} {o1 o2 : KernelObject} (hne : p ≠ q) :
    updKSc (updKSc σ p o1) q o2 = updKSc (updKSc σ q o2) p o1 := by
  cases σ with
  | mk a ex =>
    cases a
    unfold updKSc
    dsimp only
    rw [Function.update_comm hne]

private theorem updKSc_idemA (σ : State Unit) {p : ObjRef} {o1 o2 : KernelObject} :
    updKSc (updKSc σ p o1) p o2 = updKSc σ p o2 := by
  cases σ with
  | mk a ex =>
    cases a
    unfold updKSc
    dsimp only
    rw [Function.update_idem]

private theorem getCap_tcbIpcframeA {σ : State Unit} {c : ObjRef} {xc : Tcb}
    (hkc : σ.kheap c = some (.tcb xc)) :
    getCap (Z := Unit) (c, tcbCnodeIndex 2) σ = ({(xc.tcbIpcframe, σ)}, False) := by
  unfold getCap; dsimp only
  have hobj : getObject (Z := Unit) c σ = ({(.tcb xc, σ)}, False) := by
    unfold getObject NonDet.getsThe readObject
    simp [NonDet.gets, hkc, NonDet.assertOpt]; rfl
  have hmap2 : tcbCnodeMap xc (tcbCnodeIndex 2) = some xc.tcbIpcframe := by
    unfold tcbCnodeMap tcbCnodeIndex; rfl
  rw [nd_bind_oneSc hobj]; dsimp only
  rw [nd_bind_oneSc (m := pure (tcbCnodeMap xc)) rfl, hmap2]; rfl

private theorem inUserFrame_updKSc_iffA {σ : State Unit} {p : ObjRef} {o0 o1 : KernelObject}
    (hk0 : σ.kheap p = some o0)
    (h0 : ∀ sz, o0 ≠ .archObj (.dataPage false sz))
    (h1 : ∀ sz, o1 ≠ .archObj (.dataPage false sz)) (q : ObjRef) :
    inUserFrame q (updKSc σ p o1) ↔ inUserFrame q σ := by
  constructor
  · intro hq
    have hback : updKSc (updKSc σ p o1) p o0 = σ := by
      have hkh : (updKSc (updKSc σ p o1) p o0).kheap = σ.kheap := by
        funext r; by_cases hr : r = p
        · subst hr; rw [updKSc_same, hk0]
        · rw [updKSc_other _ hr, updKSc_other _ hr]
      cases σ with | mk a ex => cases a; dsimp only [updKSc] at hkh ⊢; rw [hkh]
    rw [← hback]
    exact inUserFrame_updKScA (updKSc_same σ p o1) h1 hq
  · exact inUserFrame_updKScA hk0 h0

private theorem nd_bind_failA {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} {σ : State Unit}
    (hm : m σ = (∅, True)) : (m >>= f) σ = (∅, True) := by
  change NonDet.bind m f σ = (∅, True)
  unfold NonDet.bind; rw [hm]
  exact Prod.ext (by ext x; simp) (by simp)

private theorem storeWordOffs_failA (frame : ObjRef) (off : Nat) (w : Word) (τ : State Unit)
    (h : ¬ (bufAddr frame off &&& mask 3 = 0 ∧ inUserFrame (bufAddr frame off) τ)) :
    storeWordOffs (Z := Unit) frame off w τ = (∅, True) := by
  unfold storeWordOffs
  rw [nd_bind_oneSc (m := NonDet.get) rfl, show frame + BitVec.ofNat 64 (off * wordSize) = bufAddr frame off from rfl]
  by_cases hu : inUserFrame (bufAddr frame off) τ
  · have hal : ¬ (bufAddr frame off &&& mask 3 = 0) := fun ha => h ⟨ha, hu⟩
    have ha1 : NonDet.assert (inUserFrame (bufAddr frame off) τ) τ = ({((), τ)}, False) := by
      unfold NonDet.assert; exact Prod.ext (by ext x; simp [hu]) (by simp [hu])
    rw [nd_bind_oneSc ha1]
    have hsw : storeWord (bufAddr frame off) w τ.machineState = (∅, True) := by
      unfold storeWord
      have ha2 : NonDet.assert (bufAddr frame off &&& mask 3 = 0) τ.machineState = (∅, True) := by
        unfold NonDet.assert; exact Prod.ext (by ext x; simp [show bufAddr frame off &&& mask 3 ≠ 0#64 from hal]) (by simp [show bufAddr frame off &&& mask 3 ≠ 0#64 from hal])
      change NonDet.bind (NonDet.assert _) _ τ.machineState = (∅, True)
      unfold NonDet.bind; rw [ha2]
      exact Prod.ext (by ext x; simp) (by simp)
    unfold doMachineOp NonDet.selectF
    rw [nd_bind_oneSc (m := NonDet.gets _) rfl]
    change NonDet.bind (fun s => _) _ τ = (∅, True)
    unfold NonDet.bind; simp only [hsw]
    exact Prod.ext (by ext x; simp) (by simp)
  · have ha1 : NonDet.assert (inUserFrame (bufAddr frame off) τ) τ = (∅, True) := by
      unfold NonDet.assert; exact Prod.ext (by ext x; simp [hu]) (by simp [hu])
    exact nd_bind_failA ha1

private theorem storeWordOffs_msA (frame : ObjRef) (off : Nat) (w : Word) (τ : State Unit)
    (hal : bufAddr frame off &&& mask 3 = 0) (huf : inUserFrame (bufAddr frame off) τ) :
    storeWordOffs (Z := Unit) frame off w τ =
      ({((), { τ with machineState := { τ.machineState with
        underlyingMemory := storeMem τ.machineState.underlyingMemory (bufAddr frame off) w } })}, False) := by
  rw [storeWordOffs_eqA frame off w τ hal huf]
  cases τ with | mk a ex => cases a; rfl

private theorem storeWordOffs_ms_updA (frame : ObjRef) (off : Nat) (w : Word) (τ : State Unit) (p : ObjRef) (o : KernelObject)
    (hal : bufAddr frame off &&& mask 3 = 0) (huf : inUserFrame (bufAddr frame off) (updKSc τ p o)) :
    storeWordOffs (Z := Unit) frame off w (updKSc τ p o) =
      ({((), updKSc { τ with machineState := { τ.machineState with
        underlyingMemory := storeMem τ.machineState.underlyingMemory (bufAddr frame off) w } } p o)}, False) := by
  rw [storeWordOffs_eqA frame off w (updKSc τ p o) hal huf]
  cases τ with | mk a ex => cases a; rfl

private theorem storeWordOffs_ms_commA (frame : ObjRef) (off : Nat) (w : Word) (τ : State Unit)
    (p : ObjRef) (o : KernelObject)
    (huf_iff : ∀ q, inUserFrame q (updKSc τ p o) ↔ inUserFrame q τ) :
    (∃ ms', storeWordOffs (Z := Unit) frame off w τ = ({((), { τ with machineState := ms' })}, False) ∧
      storeWordOffs (Z := Unit) frame off w (updKSc τ p o) = ({((), updKSc { τ with machineState := ms' } p o)}, False)) ∨
    (storeWordOffs (Z := Unit) frame off w τ = (∅, True) ∧
      storeWordOffs (Z := Unit) frame off w (updKSc τ p o) = (∅, True)) := by
  by_cases h : bufAddr frame off &&& mask 3 = 0 ∧ inUserFrame (bufAddr frame off) τ
  · exact Or.inl ⟨_, storeWordOffs_msA frame off w τ h.1 h.2,
      storeWordOffs_ms_updA frame off w τ p o h.1 ((huf_iff _).2 h.2)⟩
  · exact Or.inr ⟨storeWordOffs_failA frame off w τ h,
      storeWordOffs_failA frame off w (updKSc τ p o) (fun ⟨ha, hu⟩ => h ⟨ha, (huf_iff _).1 hu⟩)⟩

private theorem copyRegsToFrame_updKScA {vc frame p : ObjRef} {v : Vcpu} {o : KernelObject}
    (hne : p ≠ vc) (rs : List Nat) :
    ∀ (σ : State Unit), σ.kheap vc = some (.archObj (.vcpu v)) →
      (∀ q, inUserFrame q (updKSc σ p o) ↔ inUserFrame q σ) →
      (∃ ms', copyRegsToFrame (Z := Unit) vc frame rs σ = ({((), { σ with machineState := ms' })}, False) ∧
        copyRegsToFrame (Z := Unit) vc frame rs (updKSc σ p o) =
          ({((), updKSc { σ with machineState := ms' } p o)}, False)) ∨
      (copyRegsToFrame (Z := Unit) vc frame rs σ = (∅, True) ∧
        copyRegsToFrame (Z := Unit) vc frame rs (updKSc σ p o) = (∅, True)) := by
  induction rs with
  | nil =>
    intro σ _ _
    exact Or.inl ⟨σ.machineState, rfl, rfl⟩
  | cons r rs ih =>
    intro σ hkv huf_iff
    have hkv' : (updKSc σ p o).kheap vc = some (.archObj (.vcpu v)) := by
      rw [updKSc_other _ hne.symm]; exact hkv
    rcases storeWordOffs_ms_commA frame r (fl4VcpuRegGet v r) σ p o huf_iff with ⟨ms1, h1, h1'⟩ | ⟨hf, hf'⟩
    · have huf1 : ∀ q, inUserFrame q (updKSc { σ with machineState := ms1 } p o) ↔ inUserFrame q { σ with machineState := ms1 } :=
        fun q => huf_iff q
      rcases ih { σ with machineState := ms1 } hkv huf1 with ⟨ms', h2, h2'⟩ | ⟨hf2, hf2'⟩
      · have hms_eq : ∀ (m2 : MachineState), { ({ σ with machineState := ms1 } : State Unit) with machineState := m2 } = { σ with machineState := m2 } := by
          intro m2; cases σ with | mk a ex => cases a; rfl
        rw [hms_eq] at h2 h2'
        refine Or.inl ⟨ms', ?_, ?_⟩
        · unfold copyRegsToFrame NonDet.mapMx
          change ((fl4VcpuGet vc r >>= fun w => storeWordOffs frame r w) >>= fun _ => copyRegsToFrame vc frame rs) σ = _
          rw [nd_bind_oneSc (by rw [nd_bind_oneSc (fl4VcpuGet_eqA r hkv)]; exact h1)]
          exact h2
        · unfold copyRegsToFrame NonDet.mapMx
          change ((fl4VcpuGet vc r >>= fun w => storeWordOffs frame r w) >>= fun _ => copyRegsToFrame vc frame rs) (updKSc σ p o) = _
          rw [nd_bind_oneSc (by rw [nd_bind_oneSc (fl4VcpuGet_eqA r hkv')]; exact h1')]
          exact h2'
      · refine Or.inr ⟨?_, ?_⟩
        · unfold copyRegsToFrame NonDet.mapMx
          change ((fl4VcpuGet vc r >>= fun w => storeWordOffs frame r w) >>= fun _ => copyRegsToFrame vc frame rs) σ = _
          rw [nd_bind_oneSc (by rw [nd_bind_oneSc (fl4VcpuGet_eqA r hkv)]; exact h1)]
          exact hf2
        · unfold copyRegsToFrame NonDet.mapMx
          change ((fl4VcpuGet vc r >>= fun w => storeWordOffs frame r w) >>= fun _ => copyRegsToFrame vc frame rs) (updKSc σ p o) = _
          rw [nd_bind_oneSc (by rw [nd_bind_oneSc (fl4VcpuGet_eqA r hkv')]; exact h1')]
          exact hf2'
    · refine Or.inr ⟨?_, ?_⟩
      · unfold copyRegsToFrame NonDet.mapMx
        change ((fl4VcpuGet vc r >>= fun w => storeWordOffs frame r w) >>= fun _ => copyRegsToFrame vc frame rs) σ = _
        exact nd_bind_failA (by rw [nd_bind_oneSc (fl4VcpuGet_eqA r hkv)]; exact hf)
      · unfold copyRegsToFrame NonDet.mapMx
        change ((fl4VcpuGet vc r >>= fun w => storeWordOffs frame r w) >>= fun _ => copyRegsToFrame vc frame rs) (updKSc σ p o) = _
        exact nd_bind_failA (by rw [nd_bind_oneSc (fl4VcpuGet_eqA r hkv')]; exact hf')

private theorem mapMx_ms_updKScA {α : Type} {f : α → SMonad Unit Unit} {p : ObjRef} {o : KernelObject}
    {P : State Unit → Prop}
    (hstep : ∀ a σ, P σ →
      (∃ ms', P { σ with machineState := ms' } ∧
        f a σ = ({((), { σ with machineState := ms' })}, False) ∧
        f a (updKSc σ p o) = ({((), updKSc { σ with machineState := ms' } p o)}, False)) ∨
      (f a σ = (∅, True) ∧ f a (updKSc σ p o) = (∅, True)))
    (xs : List α) :
    ∀ σ, P σ →
      (∃ ms', P { σ with machineState := ms' } ∧
        NonDet.mapMx f xs σ = ({((), { σ with machineState := ms' })}, False) ∧
        NonDet.mapMx f xs (updKSc σ p o) = ({((), updKSc { σ with machineState := ms' } p o)}, False)) ∨
      (NonDet.mapMx f xs σ = (∅, True) ∧ NonDet.mapMx f xs (updKSc σ p o) = (∅, True)) := by
  induction xs with
  | nil => intro σ hP; exact Or.inl ⟨σ.machineState, hP, rfl, rfl⟩
  | cons a xs ih =>
    intro σ hP
    rcases hstep a σ hP with ⟨ms1, hP1, h1, h1'⟩ | ⟨hf, hf'⟩
    · rcases ih { σ with machineState := ms1 } hP1 with ⟨ms2, hP2, h2, h2'⟩ | ⟨hf2, hf2'⟩
      · have hms_eq : { ({ σ with machineState := ms1 } : State Unit) with machineState := ms2 } = { σ with machineState := ms2 } := by
          cases σ with | mk a ex => cases a; rfl
        rw [hms_eq] at hP2 h2 h2'
        exact Or.inl ⟨ms2, hP2,
          by unfold NonDet.mapMx; change (f a >>= fun _ => NonDet.mapMx f xs) σ = _; rw [nd_bind_oneSc h1]; exact h2,
          by unfold NonDet.mapMx; change (f a >>= fun _ => NonDet.mapMx f xs) (updKSc σ p o) = _; rw [nd_bind_oneSc h1']; exact h2'⟩
      · exact Or.inr
          ⟨by unfold NonDet.mapMx; change (f a >>= fun _ => NonDet.mapMx f xs) σ = _; rw [nd_bind_oneSc h1]; exact hf2,
           by unfold NonDet.mapMx; change (f a >>= fun _ => NonDet.mapMx f xs) (updKSc σ p o) = _; rw [nd_bind_oneSc h1']; exact hf2'⟩
    · exact Or.inr
        ⟨by unfold NonDet.mapMx; change (f a >>= fun _ => NonDet.mapMx f xs) σ = _; exact nd_bind_failA hf,
         by unfold NonDet.mapMx; change (f a >>= fun _ => NonDet.mapMx f xs) (updKSc σ p o) = _; exact nd_bind_failA hf'⟩

private theorem nd_when_trueA {c : Prop} [Decidable c] {m : SMonad Unit Unit} (h : c) :
    NonDet.when c m = m := by unfold NonDet.when; exact if_pos h

private theorem nd_when_falseA {c : Prop} [Decidable c] {m : SMonad Unit Unit} (h : ¬ c) :
    NonDet.when c m = pure () := by unfold NonDet.when; exact if_neg h

private theorem nd_bind_assocA {α β γ : Type} (m : SMonad Unit α) (f : α → SMonad Unit β) (g : β → SMonad Unit γ)
    (σ : State Unit) :
    ((m >>= f) >>= g) σ = (m >>= fun a => f a >>= g) σ := by
  change NonDet.bind (NonDet.bind m f) g σ = NonDet.bind m (fun a => NonDet.bind (f a) g) σ
  unfold NonDet.bind
  ext1
  · ext ⟨c, s'⟩; simp only [Set.mem_setOf_eq]; constructor
    · rintro ⟨⟨b, s1⟩, ⟨⟨a, s0⟩, ha, hb⟩, hc⟩; exact ⟨⟨a, s0⟩, ha, ⟨b, s1⟩, hb, hc⟩
    · rintro ⟨⟨a, s0⟩, ha, ⟨b, s1⟩, hb, hc⟩; exact ⟨⟨b, s1⟩, ⟨⟨a, s0⟩, ha, hb⟩, hc⟩
  · simp only [eq_iff_iff]; constructor
    · rintro ((hm | ⟨⟨a, s0⟩, ha, hf⟩) | ⟨⟨b, s1⟩, ⟨⟨a, s0⟩, ha, hb⟩, hg⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨⟨a, s0⟩, ha, Or.inl hf⟩
      · exact Or.inr ⟨⟨a, s0⟩, ha, Or.inr ⟨⟨b, s1⟩, hb, hg⟩⟩
    · rintro (hm | ⟨⟨a, s0⟩, ha, hf | ⟨⟨b, s1⟩, hb, hg⟩⟩)
      · exact Or.inl (Or.inl hm)
      · exact Or.inl (Or.inr ⟨⟨a, s0⟩, ha, hf⟩)
      · exact Or.inr ⟨⟨b, s1⟩, ⟨⟨a, s0⟩, ha, hb⟩, hg⟩

private theorem asUser_getRegA {σ : State Unit} {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (r : Register) :
    asUser t (getRegister r) σ = ({(x.tcbArch.tcbContext.userRegs r, σ)}, False) := by
  have hg : NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(x, σ)}, False) := by
    simp [NonDet.getsThe, getTcb, readObject, hk, NonDet.assertOpt]; rfl
  have ho : getObject (Z := Unit) t σ = ({(.tcb x, σ)}, False) := by
    simp [getObject, NonDet.getsThe, readObject, hk, NonDet.assertOpt]; rfl
  have hsel : NonDet.selectF (getRegister r (archTcbContextGet x.tcbArch)) σ =
      ({((x.tcbArch.tcbContext.userRegs r, x.tcbArch.tcbContext), σ)}, False) := by
    have h1 : getRegister r (archTcbContextGet x.tcbArch) =
        ({(x.tcbArch.tcbContext.userRegs r, x.tcbArch.tcbContext)}, False) := rfl
    rw [h1]
    simp only [NonDet.selectF, Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨Set.ext fun y => ?_, trivial⟩
    simp [Prod.ext_iff]
  have hso : setObject (Z := Unit) t (.tcb { x with tcbArch := archTcbContextSet x.tcbArch.tcbContext x.tcbArch }) σ =
      ({((), σ)}, False) := by
    unfold setObject
    rw [nd_bind_oneSc ho, nd_bind_oneSc (show (NonDet.assert (aType (.tcb x) = aType (.tcb _)) :
        NonDet (State Unit) Unit) σ = ({((), σ)}, False) by simp [NonDet.assert, aType]),
      nd_bind_oneSc (show NonDet.get σ = ({(σ, σ)}, False) from rfl)]
    have hupd : { σ with kheap := Function.update σ.kheap t (some (.tcb { x with tcbArch := archTcbContextSet x.tcbArch.tcbContext x.tcbArch })) } = σ := by
      have hkh : Function.update σ.kheap t (some (.tcb { x with tcbArch := archTcbContextSet x.tcbArch.tcbContext x.tcbArch })) = σ.kheap := by
        funext q; by_cases eq : q = t
        · subst eq; simp [Function.update, hk, archTcbContextSet]
        · simp [Function.update, eq]
      cases σ with | mk a ex => cases a; dsimp only at hkh ⊢; rw [hkh]
    rw [hupd]; rfl
  unfold asUser
  rw [nd_bind_oneSc (show NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(x, σ)}, False) from hg),
      nd_bind_oneSc (show (pure (archTcbContextGet x.tcbArch) : SMonad Unit UserContext) σ = _ from rfl),
      nd_bind_oneSc hsel]
  dsimp only
  rw [nd_bind_oneSc (show (pure _ : SMonad Unit Tcb) σ = _ from rfl), nd_bind_oneSc hso]
  rfl

private theorem fl4ReadStateToFrame_updKScA {vc frame p : ObjRef} {v : Vcpu} {o : KernelObject}
    {σ : State Unit} (m : Word)
    (hne : p ≠ vc) (hkv : σ.kheap vc = some (.archObj (.vcpu v)))
    (huf_iff : ∀ q, inUserFrame q (updKSc σ p o) ↔ inUserFrame q σ)
    (htcb : ∀ t, v.vcpuTcb = some t → p ≠ t ∧ ∃ xt, σ.kheap t = some (.tcb xt)) :
    (∃ ms', fl4ReadStateToFrame (Z := Unit) vc frame m σ = ({((), { σ with machineState := ms' })}, False) ∧
      fl4ReadStateToFrame (Z := Unit) vc frame m (updKSc σ p o) =
        ({((), updKSc { σ with machineState := ms' } p o)}, False)) ∨
    (fl4ReadStateToFrame (Z := Unit) vc frame m σ = (∅, True) ∧
      fl4ReadStateToFrame (Z := Unit) vc frame m (updKSc σ p o) = (∅, True)) := by
  let Good (f : SMonad Unit Unit) (ms0 : MachineState) : Prop :=
    (∃ ms1, f { σ with machineState := ms0 } = ({((), { σ with machineState := ms1 })}, False) ∧
            f (updKSc { σ with machineState := ms0 } p o) = ({((), updKSc { σ with machineState := ms1 } p o)}, False)) ∨
    (f { σ with machineState := ms0 } = (∅, True) ∧ f (updKSc { σ with machineState := ms0 } p o) = (∅, True))
  have hms_idem : ∀ (m1 m2 : MachineState),
      { ({ σ with machineState := m1 } : State Unit) with machineState := m2 } = { σ with machineState := m2 } := by
    intro m1 m2; cases σ with | mk a ex => cases a; rfl
  have hcomp : ∀ {f g : SMonad Unit Unit} {ms0 : MachineState},
      Good f ms0 → (∀ ms1, Good g ms1) → Good (f >>= fun _ => g) ms0 := by
    intro f g ms0 hf hg
    rcases hf with ⟨ms1, hf1, hf1'⟩ | ⟨hff, hff'⟩
    · rcases hg ms1 with ⟨ms2, hg1, hg1'⟩ | ⟨hgf, hgf'⟩
      · exact Or.inl ⟨ms2, by rw [nd_bind_oneSc hf1]; exact hg1, by rw [nd_bind_oneSc hf1']; exact hg1'⟩
      · exact Or.inr ⟨by rw [nd_bind_oneSc hf1]; exact hgf, by rw [nd_bind_oneSc hf1']; exact hgf'⟩
    · exact Or.inr ⟨nd_bind_failA hff, nd_bind_failA hff'⟩
  have hwhen : ∀ (c : Prop) [Decidable c] (f : SMonad Unit Unit) (ms0 : MachineState),
      (c → Good f ms0) → Good (NonDet.when c f) ms0 := by
    intro c _ f ms0 hf
    dsimp only [Good]; unfold NonDet.when
    by_cases hc : c
    · rw [if_pos hc]; exact hf hc
    · rw [if_neg hc]; exact Or.inl ⟨ms0, rfl, rfl⟩
  have hcopy : ∀ (rs : List Nat) (ms0 : MachineState), Good (copyRegsToFrame (Z := Unit) vc frame rs) ms0 := fun rs ms0 => by
    rcases copyRegsToFrame_updKScA (o := o) hne rs { σ with machineState := ms0 } hkv (fun q => huf_iff q) with
      ⟨ms1, h1, h1'⟩ | ⟨hf, hf'⟩
    · rw [hms_idem] at h1 h1'; exact Or.inl ⟨ms1, h1, h1'⟩
    · exact Or.inr ⟨hf, hf'⟩
  have hsw : ∀ (off : Nat) (w : Word) (ms0 : MachineState), Good (storeWordOffs (Z := Unit) frame off w) ms0 := fun off w ms0 => by
    rcases storeWordOffs_ms_commA frame off w { σ with machineState := ms0 } p o (fun q => huf_iff q) with
      ⟨ms1, h1, h1'⟩ | ⟨hf, hf'⟩
    · rw [hms_idem] at h1 h1'; exact Or.inl ⟨ms1, h1, h1'⟩
    · exact Or.inr ⟨hf, hf'⟩
  have hσ_eq : { σ with machineState := σ.machineState } = σ := by cases σ with | mk a ex => cases a; rfl
  rw [← hσ_eq]
  change Good (fl4ReadStateToFrame (Z := Unit) vc frame m) σ.machineState
  unfold fl4ReadStateToFrame
  apply hcomp
  · apply hwhen; intro _
    exact hcomp (hcopy _ _) (fun ms1 => hcopy _ ms1)
  intro ms1
  apply hcomp
  · apply hwhen; intro _
    exact hcomp (hcopy _ ms1) fun ms2 => hcomp (hcopy _ ms2) fun ms3 => hcopy _ ms3
  intro ms2
  apply hcomp
  · apply hwhen; intro _
    refine hcomp (hcopy _ ms2) fun ms3 => ?_
    have hkv' : (updKSc { σ with machineState := ms3 } p o).kheap vc = some (.archObj (.vcpu v)) := by
      rw [updKSc_other _ hne.symm]; exact hkv
    rcases hsw vppiWord (if v.vcpuVppiMasked .vppiEventIRQ_VTimer then 1 else 0) ms3 with ⟨ms4, hs1, hs2⟩ | ⟨hf, hf'⟩
    · exact Or.inl ⟨ms4, by rw [nd_bind_oneSc (getVcpu_eqA (σ := { σ with machineState := ms3 }) hkv)]; exact hs1,
        by rw [nd_bind_oneSc (getVcpu_eqA hkv')]; exact hs2⟩
    · exact Or.inr ⟨by rw [nd_bind_oneSc (getVcpu_eqA (σ := { σ with machineState := ms3 }) hkv)]; exact hf,
        by rw [nd_bind_oneSc (getVcpu_eqA hkv')]; exact hf'⟩
  intro ms3
  have hgprs : ∀ ms4, Good (NonDet.when (m &&& smGprs ≠ 0) (do
      let v ← getVcpu vc
      NonDet.mapMx (fun (i, r) => do
        let w ← match v.vcpuTcb with
          | some t => asUser t (getRegister r)
          | none => pure 0
        storeWordOffs frame (64 + i) w) (List.range fl4UserRegs.length |>.zip fl4UserRegs))) ms4 := fun ms4 => by
    apply hwhen; intro _
    have hkv' : (updKSc { σ with machineState := ms4 } p o).kheap vc = some (.archObj (.vcpu v)) := by
      rw [updKSc_other _ hne.symm]; exact hkv
    cases hvt : v.vcpuTcb with
    | none =>
      rcases mapMx_ms_updKScA (P := fun τ => ∀ q, inUserFrame q (updKSc τ p o) ↔ inUserFrame q τ)
        (f := fun ir : Nat × Register => (pure 0 : SMonad Unit Word) >>= fun w => storeWordOffs frame (64 + ir.1) w)
        (fun ir τ hτ => by
          rcases storeWordOffs_ms_commA frame (64 + ir.1) 0 τ p o hτ with ⟨ms', h1, h1'⟩ | ⟨hf, hf'⟩
          · exact Or.inl ⟨ms', hτ,
              by rw [nd_bind_oneSc (m := pure 0) rfl]; exact h1,
              by rw [nd_bind_oneSc (m := pure 0) rfl]; exact h1'⟩
          · exact Or.inr ⟨by rw [nd_bind_oneSc (m := pure 0) rfl]; exact hf,
              by rw [nd_bind_oneSc (m := pure 0) rfl]; exact hf'⟩)
        (List.range fl4UserRegs.length |>.zip fl4UserRegs) { σ with machineState := ms4 } (fun q => huf_iff q) with
        ⟨ms', -, h1, h1'⟩ | ⟨hf, hf'⟩
      · rw [hms_idem] at h1 h1'
        exact Or.inl ⟨ms', by rw [nd_bind_oneSc (getVcpu_eqA (σ := { σ with machineState := ms4 }) hkv), hvt]; exact h1,
          by rw [nd_bind_oneSc (getVcpu_eqA hkv'), hvt]; exact h1'⟩
      · exact Or.inr ⟨by rw [nd_bind_oneSc (getVcpu_eqA (σ := { σ with machineState := ms4 }) hkv), hvt]; exact hf,
          by rw [nd_bind_oneSc (getVcpu_eqA hkv'), hvt]; exact hf'⟩
    | some t =>
      obtain ⟨hpt, xt, hkt⟩ := htcb t hvt
      rcases mapMx_ms_updKScA (P := fun τ => τ.kheap t = some (.tcb xt) ∧ ∀ q, inUserFrame q (updKSc τ p o) ↔ inUserFrame q τ)
        (f := fun ir : Nat × Register => asUser t (getRegister ir.2) >>= fun w => storeWordOffs frame (64 + ir.1) w)
        (fun ir τ ⟨hτ, hτu⟩ => by
          have hτ' : (updKSc τ p o).kheap t = some (.tcb xt) := by rw [updKSc_other _ hpt.symm]; exact hτ
          rcases storeWordOffs_ms_commA frame (64 + ir.1) (xt.tcbArch.tcbContext.userRegs ir.2) τ p o hτu with ⟨ms', h1, h1'⟩ | ⟨hf, hf'⟩
          · exact Or.inl ⟨ms', ⟨hτ, hτu⟩,
              by rw [nd_bind_oneSc (asUser_getRegA hτ ir.2)]; exact h1,
              by rw [nd_bind_oneSc (asUser_getRegA hτ' ir.2)]; exact h1'⟩
          · exact Or.inr ⟨by rw [nd_bind_oneSc (asUser_getRegA hτ ir.2)]; exact hf,
              by rw [nd_bind_oneSc (asUser_getRegA hτ' ir.2)]; exact hf'⟩)
        (List.range fl4UserRegs.length |>.zip fl4UserRegs) { σ with machineState := ms4 } ⟨hkt, fun q => huf_iff q⟩ with
        ⟨ms', -, h1, h1'⟩ | ⟨hf, hf'⟩
      · rw [hms_idem] at h1 h1'
        exact Or.inl ⟨ms', by rw [nd_bind_oneSc (getVcpu_eqA (σ := { σ with machineState := ms4 }) hkv), hvt]; exact h1,
          by rw [nd_bind_oneSc (getVcpu_eqA hkv'), hvt]; exact h1'⟩
      · exact Or.inr ⟨by rw [nd_bind_oneSc (getVcpu_eqA (σ := { σ with machineState := ms4 }) hkv), hvt]; exact hf,
          by rw [nd_bind_oneSc (getVcpu_eqA hkv'), hvt]; exact hf'⟩
  have hlr : ∀ ms0, Good (NonDet.mapMx (fun i => do
      let w ← if i < fl4NumLrs then fl4VcpuGet (Z := Unit) vc (vrVgicLr0 + i) else pure 0
      storeWordOffs frame (vrVgicLr0 + i) w) (List.range 16)) ms0 := fun ms0 => by
    rcases mapMx_ms_updKScA (P := fun τ => τ.kheap vc = some (.archObj (.vcpu v)) ∧ ∀ q, inUserFrame q (updKSc τ p o) ↔ inUserFrame q τ)
      (f := fun i : Nat => do
        let w ← if i < fl4NumLrs then fl4VcpuGet (Z := Unit) vc (vrVgicLr0 + i) else pure 0
        storeWordOffs frame (vrVgicLr0 + i) w)
      (fun i τ ⟨hτ, hτu⟩ => by
        have hτ' : (updKSc τ p o).kheap vc = some (.archObj (.vcpu v)) := by rw [updKSc_other _ hne.symm]; exact hτ
        by_cases hi : i < fl4NumLrs
        · rcases storeWordOffs_ms_commA frame (vrVgicLr0 + i) (fl4VcpuRegGet v (vrVgicLr0 + i)) τ p o hτu with ⟨ms', h1, h1'⟩ | ⟨hf, hf'⟩
          · exact Or.inl ⟨ms', ⟨hτ, hτu⟩,
              by dsimp only; rw [if_pos hi, nd_bind_oneSc (fl4VcpuGet_eqA (vrVgicLr0 + i) hτ)]; exact h1,
              by dsimp only; rw [if_pos hi, nd_bind_oneSc (fl4VcpuGet_eqA (vrVgicLr0 + i) hτ')]; exact h1'⟩
          · exact Or.inr ⟨by dsimp only; rw [if_pos hi, nd_bind_oneSc (fl4VcpuGet_eqA (vrVgicLr0 + i) hτ)]; exact hf,
              by dsimp only; rw [if_pos hi, nd_bind_oneSc (fl4VcpuGet_eqA (vrVgicLr0 + i) hτ')]; exact hf'⟩
        · rcases storeWordOffs_ms_commA frame (vrVgicLr0 + i) 0 τ p o hτu with ⟨ms', h1, h1'⟩ | ⟨hf, hf'⟩
          · exact Or.inl ⟨ms', ⟨hτ, hτu⟩,
              by dsimp only; rw [if_neg hi, nd_bind_oneSc (m := pure 0) rfl]; exact h1,
              by dsimp only; rw [if_neg hi, nd_bind_oneSc (m := pure 0) rfl]; exact h1'⟩
          · exact Or.inr ⟨by dsimp only; rw [if_neg hi, nd_bind_oneSc (m := pure 0) rfl]; exact hf,
              by dsimp only; rw [if_neg hi, nd_bind_oneSc (m := pure 0) rfl]; exact hf'⟩)
      (List.range 16) { σ with machineState := ms0 } ⟨hkv, fun q => huf_iff q⟩ with
      ⟨ms', -, h1, h1'⟩ | ⟨hf, hf'⟩
    · rw [hms_idem] at h1 h1'; exact Or.inl ⟨ms', h1, h1'⟩
    · exact Or.inr ⟨hf, hf'⟩
  by_cases hvg : m &&& smVgic ≠ 0
  · simp only [if_pos hvg]
    refine hcomp (hsw vrVgicVtr abiVgicVtr ms3) fun ms4 =>
      hcomp (hcopy _ ms4) fun ms5 => hcomp ?_ fun ms6 => hcomp (hlr ms6) hgprs
    rcases mapMx_ms_updKScA (P := fun τ => τ.kheap vc = some (.archObj (.vcpu v)) ∧ ∀ q, inUserFrame q (updKSc τ p o) ↔ inUserFrame q τ)
      (f := fun r : Nat => do
        let w ← if fl4GicV3 then fl4VcpuGet (Z := Unit) vc r else pure 0
        storeWordOffs frame r w)
      (fun r τ ⟨hτ, hτu⟩ => by
        have hτ' : (updKSc τ p o).kheap vc = some (.archObj (.vcpu v)) := by rw [updKSc_other _ hne.symm]; exact hτ
        by_cases hg3 : fl4GicV3
        · rcases storeWordOffs_ms_commA frame r (fl4VcpuRegGet v r) τ p o hτu with ⟨ms', h1, h1'⟩ | ⟨hf, hf'⟩
          · exact Or.inl ⟨ms', ⟨hτ, hτu⟩,
              by dsimp only; rw [if_pos hg3, nd_bind_oneSc (fl4VcpuGet_eqA r hτ)]; exact h1,
              by dsimp only; rw [if_pos hg3, nd_bind_oneSc (fl4VcpuGet_eqA r hτ')]; exact h1'⟩
          · exact Or.inr ⟨by dsimp only; rw [if_pos hg3, nd_bind_oneSc (fl4VcpuGet_eqA r hτ)]; exact hf,
              by dsimp only; rw [if_pos hg3, nd_bind_oneSc (fl4VcpuGet_eqA r hτ')]; exact hf'⟩
        · rcases storeWordOffs_ms_commA frame r 0 τ p o hτu with ⟨ms', h1, h1'⟩ | ⟨hf, hf'⟩
          · exact Or.inl ⟨ms', ⟨hτ, hτu⟩,
              by dsimp only; rw [if_neg hg3, nd_bind_oneSc (m := pure 0) rfl]; exact h1,
              by dsimp only; rw [if_neg hg3, nd_bind_oneSc (m := pure 0) rfl]; exact h1'⟩
          · exact Or.inr ⟨by dsimp only; rw [if_neg hg3, nd_bind_oneSc (m := pure 0) rfl]; exact hf,
              by dsimp only; rw [if_neg hg3, nd_bind_oneSc (m := pure 0) rfl]; exact hf'⟩)
      (idxRange vrVgicAp1r0 vrVgicAp1r3) { σ with machineState := ms5 } ⟨hkv, fun q => huf_iff q⟩ with
      ⟨ms', -, h1, h1'⟩ | ⟨hf, hf'⟩
    · rw [hms_idem] at h1 h1'; exact Or.inl ⟨ms', h1, h1'⟩
    · exact Or.inr ⟨hf, hf'⟩
  · simp only [if_neg hvg]
    refine hcomp ?_ hgprs
    apply hwhen; intro _
    exact hcomp (hcopy _ ms3) hlr

private theorem asUser_det_oneA {σ : State Unit} {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) {f : NonDet UserContext Unit} {uc' : UserContext}
    (hf : f (archTcbContextGet x.tcbArch) = ({((), uc')}, False)) :
    asUser (Z := Unit) t f σ = ({((), ctxUpdA σ t x uc')}, False) := by
  have hg : NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(x, σ)}, False) := by
    simp [NonDet.getsThe, getTcb, readObject, hk, NonDet.assertOpt]; rfl
  have ho : getObject (Z := Unit) t σ = ({(.tcb x, σ)}, False) := by
    simp [getObject, NonDet.getsThe, readObject, hk, NonDet.assertOpt]; rfl
  have hsel : NonDet.selectF (f (archTcbContextGet x.tcbArch)) σ = ({(((), uc'), σ)}, False) := by
    rw [hf]
    simp only [NonDet.selectF, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨Set.ext fun y => by simp [Prod.ext_iff], trivial⟩
  have hso : setObject (Z := Unit) t (.tcb { x with tcbArch := archTcbContextSet uc' x.tcbArch }) σ =
      ({((), ctxUpdA σ t x uc')}, False) := by
    unfold setObject
    rw [nd_bind_oneSc ho, nd_bind_oneSc (show (NonDet.assert (aType (.tcb x) = aType (.tcb _)) :
        NonDet (State Unit) Unit) σ = ({((), σ)}, False) by simp [NonDet.assert, aType]),
      nd_bind_oneSc (show NonDet.get σ = ({(σ, σ)}, False) from rfl)]
    rfl
  unfold asUser
  rw [nd_bind_oneSc hg, nd_bind_oneSc (show (pure (archTcbContextGet x.tcbArch) : SMonad Unit UserContext) σ = _ from rfl),
    nd_bind_oneSc hsel]
  dsimp only
  rw [nd_bind_oneSc (show (pure _ : SMonad Unit Tcb) σ = _ from rfl), nd_bind_oneSc hso]
  rfl

private theorem schedulable_updKScA {σ : State Unit} {c p : ObjRef} {xc : Tcb} {o : KernelObject}
    (hkc : σ.kheap c = some (.tcb xc)) (hpc : p ≠ c)
    (hsc : ∀ sc, xc.tcbSchedContext = some sc → p ≠ sc) :
    schedulable c (updKSc σ p o) = schedulable c σ := by
  have hkc' : (updKSc σ p o).kheap c = some (.tcb xc) := by rw [updKSc_other _ hpc.symm]; exact hkc
  have ht1 : tcbsOf (updKSc σ p o) c = some xc := by simp [tcbsOf, tcbsOfKh, optMap, hkc', tcbOf]
  have ht2 : tcbsOf σ c = some xc := by simp [tcbsOf, tcbsOfKh, optMap, hkc, tcbOf]
  unfold schedulable
  have h1 : optMapSome (tcbsOf (updKSc σ p o)) Tcb.tcbState c = optMapSome (tcbsOf σ) Tcb.tcbState c := by
    simp [optMapSome, optMap, ht1, ht2]
  have h2 : optMap (optMap (tcbsOf (updKSc σ p o)) Tcb.tcbSchedContext) (scsOf (updKSc σ p o)) c =
      optMap (optMap (tcbsOf σ) Tcb.tcbSchedContext) (scsOf σ) c := by
    simp only [optMap, ht1, ht2]
    cases hsc0 : xc.tcbSchedContext with
    | none => rfl
    | some sc =>
      have hks : (updKSc σ p o).kheap sc = σ.kheap sc := updKSc_other _ (hsc sc hsc0).symm
      simp [scsOf, scsOfKh, optMap, hks]
  have h3 : (updKSc σ p o).releaseQueue = σ.releaseQueue := rfl
  apply decide_eq_decide.2
  unfold optPred
  rw [h1, h2, h3]

private theorem setThreadStateAct_eqA (τ : State Unit) (c : ObjRef) :
    setThreadStateAct (Z := Unit) c τ =
      ({((), if c = τ.curThread ∧ τ.schedulerAction = .resumeCurThread ∧ ¬schedulable c τ
             then { τ with schedulerAction := .chooseNewThread } else τ)}, False) := by
  unfold setThreadStateAct
  rw [nd_bind_oneSc (show NonDet.gets (fun s : State Unit => s.curThread) τ = ({(τ.curThread, τ)}, False) from rfl)]
  rw [nd_bind_oneSc (show NonDet.gets (fun s : State Unit => s.schedulerAction) τ = ({(τ.schedulerAction, τ)}, False) from rfl)]
  rw [nd_bind_oneSc (show NonDet.gets (schedulable c) τ = ({(schedulable c τ, τ)}, False) from rfl)]
  unfold NonDet.when
  by_cases h : c = τ.curThread ∧ τ.schedulerAction = .resumeCurThread ∧ ¬schedulable c τ
  · rw [if_pos h, if_pos h]; unfold setSchedulerAction NonDet.modify; rfl
  · rw [if_neg h, if_neg h]; rfl

/-- `fl4CompleteRun` commutes with a single disjoint `updKSc`. -/
private theorem fl4CompleteRun_updKScA {c ov p : ObjRef} {xc : Tcb} {vov : Vcpu} {o : KernelObject}
    {σ : State Unit} {stop : RunStop} {w1 w2 w3 : Word}
    (hcur : σ.archState.armCurrentVcpu = none)
    (hkc : σ.kheap c = some (.tcb xc)) (hrun : xc.tcbExt.tcbRunVcpu = some ov)
    (hkov : σ.kheap ov = some (.archObj (.vcpu vov)))
    (hpc : p ≠ c) (hpov : p ≠ ov)
    (huf_iff : ∀ q, inUserFrame q (updKSc σ p o) ↔ inUserFrame q σ)
    (hsc_ne : ∀ sc, xc.tcbSchedContext = some sc → p ≠ sc)
    (htcb : ∀ t, vov.vcpuTcb = some t → p ≠ t ∧ ∃ xt, σ.kheap t = some (.tcb xt)) :
    (∃ σ', fl4CompleteRun (Z := Unit) c stop w1 w2 w3 σ = ({((), σ')}, False) ∧
      fl4CompleteRun (Z := Unit) c stop w1 w2 w3 (updKSc σ p o) = ({((), updKSc σ' p o)}, False) ∧
      σ'.archState = σ.archState ∧
      σ'.kheap ov = some (.archObj (.vcpu { vov with vcpuExt := { vov.vcpuExt with runCaller := none } })) ∧
      (∃ xc', σ'.kheap c = some (.tcb xc') ∧ xc'.tcbArch.tcbVcpu = xc.tcbArch.tcbVcpu ∧ xc'.tcbExt.tcbRunVcpu = none) ∧
      (∀ q, q ≠ c → q ≠ ov → σ'.kheap q = σ.kheap q)) ∨
    (fl4CompleteRun (Z := Unit) c stop w1 w2 w3 σ = (∅, True) ∧
      fl4CompleteRun (Z := Unit) c stop w1 w2 w3 (updKSc σ p o) = (∅, True)) := by
  have hne_c_ov : c ≠ ov := fun e => by rw [e, hkov] at hkc; cases hkc
  have hkc' : (updKSc σ p o).kheap c = some (.tcb xc) := by rw [updKSc_other _ hpc.symm]; exact hkc
  have hkov' : (updKSc σ p o).kheap ov = some (.archObj (.vcpu vov)) := by rw [updKSc_other _ hpov.symm]; exact hkov
  have hgetCap : getCap (Z := Unit) (c, tcbCnodeIndex 2) σ = ({(xc.tcbIpcframe, σ)}, False) :=
    getCap_tcbIpcframeA hkc
  have hgetCap' : getCap (Z := Unit) (c, tcbCnodeIndex 2) (updKSc σ p o) = ({(xc.tcbIpcframe, updKSc σ p o)}, False) :=
    getCap_tcbIpcframeA hkc'
  -- Step A: optional `fl4ReadStateToFrame` only changes `machineState` (or both fail)
  have hRead : (∃ ms1,
      (NonDet.when (vov.vcpuExt.runOutMask ≠ 0) do
        let buf ← getCap (Z := Unit) (c, tcbCnodeIndex 2)
        match frameRightsDev buf, stateWindow buf vov.vcpuExt.runOffset with
        | some (R, false), some (some frame) =>
          NonDet.when (R = vmReadWrite) <| fl4ReadStateToFrame ov frame vov.vcpuExt.runOutMask
        | _, _ => pure ()) σ = ({((), { σ with machineState := ms1 })}, False) ∧
      (NonDet.when (vov.vcpuExt.runOutMask ≠ 0) do
        let buf ← getCap (Z := Unit) (c, tcbCnodeIndex 2)
        match frameRightsDev buf, stateWindow buf vov.vcpuExt.runOffset with
        | some (R, false), some (some frame) =>
          NonDet.when (R = vmReadWrite) <| fl4ReadStateToFrame ov frame vov.vcpuExt.runOutMask
        | _, _ => pure ()) (updKSc σ p o) = ({((), updKSc { σ with machineState := ms1 } p o)}, False)) ∨
      ((NonDet.when (vov.vcpuExt.runOutMask ≠ 0) do
        let buf ← getCap (Z := Unit) (c, tcbCnodeIndex 2)
        match frameRightsDev buf, stateWindow buf vov.vcpuExt.runOffset with
        | some (R, false), some (some frame) =>
          NonDet.when (R = vmReadWrite) <| fl4ReadStateToFrame ov frame vov.vcpuExt.runOutMask
        | _, _ => pure ()) σ = (∅, True) ∧
      (NonDet.when (vov.vcpuExt.runOutMask ≠ 0) do
        let buf ← getCap (Z := Unit) (c, tcbCnodeIndex 2)
        match frameRightsDev buf, stateWindow buf vov.vcpuExt.runOffset with
        | some (R, false), some (some frame) =>
          NonDet.when (R = vmReadWrite) <| fl4ReadStateToFrame ov frame vov.vcpuExt.runOutMask
        | _, _ => pure ()) (updKSc σ p o) = (∅, True)) := by
    by_cases hm : vov.vcpuExt.runOutMask ≠ 0
    · unfold NonDet.when; rw [if_pos hm, nd_bind_oneSc hgetCap, nd_bind_oneSc hgetCap']
      cases frameRightsDev xc.tcbIpcframe with
      | none => exact Or.inl ⟨σ.machineState, rfl, rfl⟩
      | some rd =>
        cases rd with
        | mk R dev =>
          cases dev with
          | true => exact Or.inl ⟨σ.machineState, rfl, rfl⟩
          | false =>
            cases stateWindow xc.tcbIpcframe vov.vcpuExt.runOffset with
            | none => exact Or.inl ⟨σ.machineState, rfl, rfl⟩
            | some fopt =>
              cases fopt with
              | none => exact Or.inl ⟨σ.machineState, rfl, rfl⟩
              | some frame =>
                dsimp only
                by_cases hR : R = vmReadWrite
                · rw [if_pos hR]
                  exact fl4ReadStateToFrame_updKScA vov.vcpuExt.runOutMask hpov hkov huf_iff htcb
                · rw [if_neg hR]; exact Or.inl ⟨σ.machineState, rfl, rfl⟩
    · unfold NonDet.when; rw [if_neg hm]; exact Or.inl ⟨σ.machineState, rfl, rfl⟩
  rcases hRead with ⟨ms1, hR1, hR1'⟩ | ⟨hRf, hRf'⟩
  swap
  · refine Or.inr ⟨?_, ?_⟩
    · unfold fl4CompleteRun
      rw [nd_bind_oneSc (getRunVcpu_eqA hkc), hrun]; dsimp only
      rw [nd_bind_oneSc (fl4VcpuFlush_noneA hcur ov), nd_bind_oneSc (getVcpu_eqA hkov)]
      exact nd_bind_failA hRf
    · unfold fl4CompleteRun
      rw [nd_bind_oneSc (getRunVcpu_eqA hkc'), hrun]; dsimp only
      rw [nd_bind_oneSc (fl4VcpuFlush_noneA (σ := updKSc σ p o) hcur ov), nd_bind_oneSc (getVcpu_eqA hkov')]
      exact nd_bind_failA hRf'
  left
  set σ1 := { σ with machineState := ms1 }
  -- Step B: tail updates only `ov` and `c` in `kheap`
  let vov' : Vcpu := { vov with vcpuExt := { vov.vcpuExt with runCaller := none } }
  let xc0 : Tcb := { xc with tcbExt := { xc.tcbExt with tcbRunVcpu := none } }
  let u0 := xc0.tcbArch.tcbContext
  let u1 := { u0 with userRegs := Function.update u0.userRegs badge_register 0 }
  let u2 := { u1 with userRegs := Function.update u1.userRegs .x2 stop.word }
  let u3 := { u2 with userRegs := Function.update u2.userRegs .x3 w1 }
  let u4 := { u3 with userRegs := Function.update u3.userRegs .x4 w2 }
  let u5 := { u4 with userRegs := Function.update u4.userRegs .x5 w3 }
  let u6 := { u5 with userRegs := Function.update u5.userRegs msg_info_register (messageInfoToData ⟨4, 0, 0, 0⟩) }
  let u7 := { u6 with userRegs := Function.update u6.userRegs faultRegister (u6.userRegs nextInstructionRegister) }
  let xc_fin : Tcb := { xc0 with tcbArch := { xc0.tcbArch with tcbContext := u7 }, tcbState := .running }
  let σ_pre := updKSc (updKSc σ1 ov (.archObj (.vcpu vov'))) c (.tcb xc_fin)
  let σ_fin := if c = σ_pre.curThread ∧ σ_pre.schedulerAction = .resumeCurThread ∧ ¬schedulable c σ_pre
    then { σ_pre with schedulerAction := .chooseNewThread } else σ_pre
  have htail : ∀ τ : State Unit,
      τ.kheap ov = some (.archObj (.vcpu vov)) → τ.kheap c = some (.tcb xc) →
      (do
        fl4VcpuExtUpdate (Z := Unit) ov fun e => { e with runCaller := none }
        setRunVcpu c none
        asUser c (setRegister badge_register 0)
        asUser c do
          setRegister .x2 stop.word
          setRegister .x3 w1
          setRegister .x4 w2
          setRegister .x5 w3
        setMessageInfo c ⟨4, 0, 0, 0⟩
        asUser c do
          let ip ← getRegister nextInstructionRegister
          setRegister faultRegister ip
        setThreadState c .running) τ =
        (let τf := updKSc (updKSc τ ov (.archObj (.vcpu vov'))) c (.tcb xc_fin)
         ({((), if c = τf.curThread ∧ τf.schedulerAction = .resumeCurThread ∧ ¬schedulable c τf
                then { τf with schedulerAction := .chooseNewThread } else τf)}, False)) := by
    intro τ hτv hτc
    have hτc1 : (updKSc τ ov (.archObj (.vcpu vov'))).kheap c = some (.tcb xc) := by
      rw [updKSc_other _ hne_c_ov]; exact hτc
    rw [nd_bind_oneSc (fl4VcpuExtUpdate_eqA _ hτv)]
    rw [nd_bind_oneSc (setRunVcpu_eqA none hτc1)]
    have hctx_upd : ∀ (τ' : State Unit) (x : Tcb) (uc : UserContext),
        ctxUpdA τ' c x uc = updKSc τ' c (.tcb { x with tcbArch := { x.tcbArch with tcbContext := uc } }) :=
      fun _ _ _ => rfl
    rw [nd_bind_oneSc (asUser_setReg_oneA (updKSc_same _ _ _) badge_register 0), hctx_upd, updKSc_idemA]
    have h4_uc : (do setRegister .x2 stop.word; setRegister .x3 w1; setRegister .x4 w2; setRegister .x5 w3) u1 =
        ({((), u5)}, False) := by
      rw [nd_bind_oneSc (m := setRegister .x2 stop.word) rfl,
          nd_bind_oneSc (m := setRegister .x3 w1) rfl,
          nd_bind_oneSc (m := setRegister .x4 w2) rfl]; rfl
    have h4 : asUser (Z := Unit) c (do setRegister .x2 stop.word; setRegister .x3 w1; setRegister .x4 w2; setRegister .x5 w3)
        (updKSc (updKSc τ ov (.archObj (.vcpu vov'))) c (.tcb { xc0 with tcbArch := { xc0.tcbArch with tcbContext := u1 } })) =
        ({((), updKSc (updKSc τ ov (.archObj (.vcpu vov'))) c (.tcb { xc0 with tcbArch := { xc0.tcbArch with tcbContext := u5 } }))}, False) := by
      rw [asUser_det_oneA (updKSc_same _ _ _) h4_uc, hctx_upd, updKSc_idemA]
    rw [nd_bind_oneSc h4]
    have hmi : setMessageInfo (Z := Unit) c ⟨4, 0, 0, 0⟩
        (updKSc (updKSc τ ov (.archObj (.vcpu vov'))) c (.tcb { xc0 with tcbArch := { xc0.tcbArch with tcbContext := u5 } })) =
        ({((), updKSc (updKSc τ ov (.archObj (.vcpu vov'))) c (.tcb { xc0 with tcbArch := { xc0.tcbArch with tcbContext := u6 } }))}, False) := by
      unfold setMessageInfo
      rw [asUser_setReg_oneA (updKSc_same _ _ _) msg_info_register (messageInfoToData ⟨4, 0, 0, 0⟩), hctx_upd, updKSc_idemA]
    rw [nd_bind_oneSc hmi]
    have hpc_uc : (do let ip ← getRegister nextInstructionRegister; setRegister faultRegister ip) u6 =
        ({((), u7)}, False) := by
      rw [nd_bind_oneSc (m := getRegister nextInstructionRegister) rfl]; rfl
    have hpc_set : asUser (Z := Unit) c (do let ip ← getRegister nextInstructionRegister; setRegister faultRegister ip)
        (updKSc (updKSc τ ov (.archObj (.vcpu vov'))) c (.tcb { xc0 with tcbArch := { xc0.tcbArch with tcbContext := u6 } })) =
        ({((), updKSc (updKSc τ ov (.archObj (.vcpu vov'))) c (.tcb { xc0 with tcbArch := { xc0.tcbArch with tcbContext := u7 } }))}, False) := by
      rw [asUser_det_oneA (updKSc_same _ _ _) hpc_uc, hctx_upd, updKSc_idemA]
    rw [nd_bind_oneSc hpc_set]
    unfold setThreadState
    rw [nd_bind_oneSc (threadSet_eqA _ (updKSc_same _ _ _)), updKSc_idemA]
    exact setThreadStateAct_eqA _ c
  have hcomm_pre : updKSc (updKSc (updKSc σ1 p o) ov (.archObj (.vcpu vov'))) c (.tcb xc_fin) = updKSc σ_pre p o := by
    rw [updKSc_commA σ1 hpov, updKSc_commA _ hpc]
  have hsch_eq : schedulable c (updKSc σ_pre p o) = schedulable c σ_pre :=
    schedulable_updKScA (updKSc_same _ _ _) hpc hsc_ne
  have hcomm_fin :
      (if c = (updKSc σ_pre p o).curThread ∧ (updKSc σ_pre p o).schedulerAction = .resumeCurThread ∧ ¬schedulable c (updKSc σ_pre p o)
       then { updKSc σ_pre p o with schedulerAction := .chooseNewThread } else updKSc σ_pre p o) =
      updKSc σ_fin p o := by
    dsimp only [σ_fin]
    have hcur_eq : (updKSc σ_pre p o).curThread = σ_pre.curThread := rfl
    have hsa_eq : (updKSc σ_pre p o).schedulerAction = σ_pre.schedulerAction := rfl
    rw [hcur_eq, hsa_eq, hsch_eq]
    split_ifs <;> rfl
  have hfin_kheap : σ_fin.kheap = σ_pre.kheap := by dsimp only [σ_fin]; split_ifs <;> rfl
  have hfin_arch : σ_fin.archState = σ.archState := by dsimp only [σ_fin]; split_ifs <;> rfl
  refine ⟨σ_fin, ?_, ?_, hfin_arch, by rw [hfin_kheap, updKSc_other _ hne_c_ov.symm, updKSc_same],
    ⟨xc_fin, by rw [hfin_kheap, updKSc_same], rfl, rfl⟩,
    fun q hqc hqov => by rw [hfin_kheap, updKSc_other _ hqc, updKSc_other _ hqov]⟩
  · unfold fl4CompleteRun
    rw [nd_bind_oneSc (getRunVcpu_eqA hkc), hrun]; dsimp only
    rw [nd_bind_oneSc (fl4VcpuFlush_noneA hcur ov), nd_bind_oneSc (getVcpu_eqA hkov)]
    exact (nd_bind_oneSc hR1 _).trans (htail σ1 hkov hkc)
  · unfold fl4CompleteRun
    rw [nd_bind_oneSc (getRunVcpu_eqA hkc'), hrun]; dsimp only
    rw [nd_bind_oneSc (fl4VcpuFlush_noneA (σ := updKSc σ p o) hcur ov), nd_bind_oneSc (getVcpu_eqA hkov')]
    refine (nd_bind_oneSc hR1' _).trans ?_
    rw [htail (updKSc σ1 p o) hkov' hkc']
    dsimp only; rw [hcomm_pre, hcomm_fin]

/-- `fl4VcpuEndRun` commutes with a single disjoint `updKSc`. -/
private theorem fl4VcpuEndRun_updKScA {ov p : ObjRef} {vov : Vcpu} {o : KernelObject}
    {σ : State Unit}
    (hcur : σ.archState.armCurrentVcpu = none)
    (hkov : σ.kheap ov = some (.archObj (.vcpu vov)))
    (hpov : p ≠ ov)
    (huf_iff : ∀ q, inUserFrame q (updKSc σ p o) ↔ inUserFrame q σ)
    (hrc : ∀ c, vov.vcpuExt.runCaller = some c → p ≠ c ∧
      ∃ xc, σ.kheap c = some (.tcb xc) ∧ xc.tcbExt.tcbRunVcpu = some ov ∧
        (∀ sc, xc.tcbSchedContext = some sc → p ≠ sc))
    (htcb : ∀ t, vov.vcpuTcb = some t → p ≠ t ∧ ∃ xt, σ.kheap t = some (.tcb xt)) :
    (∃ σ', fl4VcpuEndRun (Z := Unit) ov σ = ({((), σ')}, False) ∧
      fl4VcpuEndRun (Z := Unit) ov (updKSc σ p o) = ({((), updKSc σ' p o)}, False) ∧
      σ'.archState = σ.archState ∧
      σ'.kheap ov = some (.archObj (.vcpu { vov with vcpuExt := { vov.vcpuExt with runCaller := none } })) ∧
      (∀ q, q ≠ ov → vov.vcpuExt.runCaller ≠ some q → σ'.kheap q = σ.kheap q) ∧
      (∀ c xc, vov.vcpuExt.runCaller = some c → σ.kheap c = some (.tcb xc) →
        ∃ xc', σ'.kheap c = some (.tcb xc') ∧ xc'.tcbArch.tcbVcpu = xc.tcbArch.tcbVcpu ∧ xc'.tcbExt.tcbRunVcpu = none)) ∨
    (fl4VcpuEndRun (Z := Unit) ov σ = (∅, True) ∧
      fl4VcpuEndRun (Z := Unit) ov (updKSc σ p o) = (∅, True)) := by
  have hkov' : (updKSc σ p o).kheap ov = some (.archObj (.vcpu vov)) := by rw [updKSc_other _ hpov.symm]; exact hkov
  cases hrc0 : vov.vcpuExt.runCaller with
  | none =>
    have hvov_eq : { vov with vcpuExt := { vov.vcpuExt with runCaller := none } } = vov := by
      cases vov with | mk s t vm e => cases e; cases hrc0; rfl
    exact Or.inl ⟨σ, fl4VcpuEndRun_noneA hkov hrc0, fl4VcpuEndRun_noneA hkov' hrc0, rfl,
      by rw [hvov_eq]; exact hkov,
      fun _ _ _ => rfl, fun _ _ h => by cases h⟩
  | some c =>
    obtain ⟨hpc, xc, hkc, hcrv, hsc_ne⟩ := hrc c hrc0
    have hkc' : (updKSc σ p o).kheap c = some (.tcb xc) := by rw [updKSc_other _ hpc.symm]; exact hkc
    have hne_c_ov : c ≠ ov := fun e => by rw [e, hkov] at hkc; cases hkc
    by_cases hvm : xc.tcbState = .ext .runningVM
    · rcases fl4CompleteRun_updKScA (o := o) (stop := .interrupt) (w1 := 0) (w2 := 0) (w3 := 0)
          hcur hkc hcrv hkov hpc hpov huf_iff hsc_ne htcb with
        ⟨σ', hcr, hcr', harch', hkov_f, ⟨xc', hkc_f, htv_f, hrv_f⟩, hkh_f⟩ | ⟨hf, hf'⟩
      · refine Or.inl ⟨σ', by rw [fl4VcpuEndRun_runningVmA hkov hkc hrc0 hvm]; exact hcr,
          by rw [fl4VcpuEndRun_runningVmA hkov' hkc' hrc0 hvm]; exact hcr',
          harch', hkov_f,
          fun q hqov hqc => hkh_f q (fun e => hqc (by rw [e])) hqov,
          fun c' xc' hc' hkc0 => by
            cases hc'; rw [hkc] at hkc0; cases hkc0
            exact ⟨xc', hkc_f, htv_f, hrv_f⟩⟩
      · exact Or.inr ⟨by rw [fl4VcpuEndRun_runningVmA hkov hkc hrc0 hvm]; exact hf,
          by rw [fl4VcpuEndRun_runningVmA hkov' hkc' hrc0 hvm]; exact hf'⟩
    · let vov' : Vcpu := { vov with vcpuExt := { vov.vcpuExt with runCaller := none } }
      let xc' : Tcb := { xc with tcbExt := { xc.tcbExt with tcbRunVcpu := none } }
      let σ' := updKSc (updKSc σ ov (.archObj (.vcpu vov'))) c (.tcb xc')
      have hcomm : updKSc (updKSc (updKSc σ p o) ov (.archObj (.vcpu vov'))) c (.tcb xc') = updKSc σ' p o := by
        rw [updKSc_commA σ hpov, updKSc_commA _ hpc]
      refine Or.inl ⟨σ', fl4VcpuEndRun_staleA hkov hkc hrc0 hvm,
        by rw [fl4VcpuEndRun_staleA hkov' hkc' hrc0 hvm, hcomm],
        rfl, by rw [updKSc_other _ hne_c_ov.symm, updKSc_same],
        fun q hqov hqc => by
          have hqc' : q ≠ c := fun e => hqc (by rw [e])
          rw [updKSc_other _ hqc', updKSc_other _ hqov],
        fun c' xc0 hc' hkc0 => by
          cases hc'; rw [hkc] at hkc0; cases hkc0
          exact ⟨xc', updKSc_same _ _ _, rfl, rfl⟩⟩

/-- Rust execution order of `vcpu.decode_set_tcb` (after `TS_RESTART`). -/
def fl4VcpuSetTcbRustOrder (vc t : ObjRef) : SMonad Unit (List Data) := do
  fl4VcpuUnbindExt vc
  let oldV ← archThreadGet ArchTcb.tcbVcpu t
  match oldV with
  | some ov => fl4VcpuUnbindExt ov
  | none => pure ()
  let rv ← getRunVcpu t
  NonDet.when (rv ≠ none) do
    let st ← getThreadState t
    if st = .ext .runningVM then fl4CompleteRun t .interrupt 0 0 0 else fl4CancelRun t
  archThreadSet (fun atcb => { atcb with tcbVcpu := some vc }) t
  vcpuUpdate vc fun v => { v with vcpuTcb := some t }
  return []

private theorem fl4Assoc_tail_none_noneA {σ : State Unit} {vc t : ObjRef} {v : Vcpu} {xt : Tcb}
    (hkv : σ.kheap vc = some (.archObj (.vcpu v))) (hkt : σ.kheap t = some (.tcb xt))
    (hvt : v.vcpuTcb = none) (htv : xt.tcbArch.tcbVcpu = none) :
    (fl4AssociateVcpuTcb (Z := Unit) vc t >>= fun _ => pure ([] : List Data)) σ =
      (do
        archThreadSet (Z := Unit) (fun atcb => { atcb with tcbVcpu := some vc }) t
        vcpuUpdate (Z := Unit) vc fun v => { v with vcpuTcb := some t }
        pure ([] : List Data)) σ := by
  unfold fl4AssociateVcpuTcb
  rw [nd_bind_assocA, nd_bind_oneSc (archThreadGet_eqA _ hkt), htv]
  dsimp only
  rw [nd_bind_assocA, nd_bind_oneSc (getVcpu_eqA hkv), hvt]
  dsimp only
  rw [nd_bind_assocA]

set_option maxHeartbeats 400000 in
/-- **Pure spec equivalence**: on any well-formed VCPU state (bijective bind/run links and
`bind_run_disj`), `fl4VcpuSetTcbRustOrder vc t` produces the exact same result as
`fl4PerformVcpuInv (.setTcb vc t)`. -/
theorem fl4SetTcb_rust_order_eqA {σ : State Unit} {vc t : ObjRef} {v0 : Vcpu} {xt0 : Tcb}
    (inT : ObjRef → Prop) (ht_in : inT t)
    (hcur : σ.archState.armCurrentVcpu = none)
    (hkv0 : σ.kheap vc = some (.archObj (.vcpu v0)))
    (hkt0 : σ.kheap t = some (.tcb xt0))
    (hbind_v2t : ∀ v' xv p, σ.kheap v' = some (.archObj (.vcpu xv)) → xv.vcpuTcb = some p →
      inT p ∧ ∃ xp, σ.kheap p = some (.tcb xp) ∧ xp.tcbArch.tcbVcpu = some v')
    (hbind_t2v : ∀ p xp v', inT p → σ.kheap p = some (.tcb xp) → xp.tcbArch.tcbVcpu = some v' →
      ∃ xv, σ.kheap v' = some (.archObj (.vcpu xv)) ∧ xv.vcpuTcb = some p)
    (hrun_v2c : ∀ v' xv c, σ.kheap v' = some (.archObj (.vcpu xv)) → xv.vcpuExt.runCaller = some c →
      inT c ∧ ∃ xc, σ.kheap c = some (.tcb xc) ∧ xc.tcbExt.tcbRunVcpu = some v')
    (hrun_c2v : ∀ c xc v', inT c → σ.kheap c = some (.tcb xc) → xc.tcbExt.tcbRunVcpu = some v' →
      ∃ xv, σ.kheap v' = some (.archObj (.vcpu xv)) ∧ xv.vcpuExt.runCaller = some c)
    (hdisj : ∀ p xp, inT p → σ.kheap p = some (.tcb xp) → xp.tcbArch.tcbVcpu ≠ none → xp.tcbExt.tcbRunVcpu = none)
    (hsc_ty : ∀ p xp sc, inT p → σ.kheap p = some (.tcb xp) → xp.tcbSchedContext = some sc → ∃ y n, σ.kheap sc = some (.schedContext y n))
    {σ' : State Unit}
    (hrust : fl4VcpuSetTcbRustOrder vc t σ = ({([], σ')}, False)) :
    fl4PerformVcpuInv (Z := Unit) (.setTcb vc t) σ = ({([], σ')}, False) := by
  have hne_vc_t : vc ≠ t := fun e => by rw [e, hkt0] at hkv0; cases hkv0
  -- Helper: evaluate `fl4VcpuEndRun vc` from `σ` to `σ1`
  have hend1 : ∃ σ1 v1 xt1,
      fl4VcpuEndRun (Z := Unit) vc σ = ({((), σ1)}, False) ∧
      σ1.archState = σ.archState ∧
      σ1.kheap vc = some (.archObj (.vcpu v1)) ∧
      v1.vcpuTcb = v0.vcpuTcb ∧ v1.vcpuExt.runCaller = none ∧
      σ1.kheap t = some (.tcb xt1) ∧
      xt1.tcbArch.tcbVcpu = xt0.tcbArch.tcbVcpu ∧
      (∀ q, q ≠ vc → (v0.vcpuExt.runCaller ≠ some q) → σ1.kheap q = σ.kheap q) ∧
      (v0.vcpuExt.runCaller = some t → xt1.tcbExt.tcbRunVcpu = none) ∧
      (v0.vcpuExt.runCaller ≠ some t → xt1 = xt0) := by
    cases hrc0 : v0.vcpuExt.runCaller with
    | none =>
      exact ⟨σ, v0, xt0, fl4VcpuEndRun_noneA hkv0 hrc0, rfl, hkv0, rfl, hrc0, hkt0, rfl,
        fun _ _ _ => rfl, (fun h => by cases h), fun _ => rfl⟩
    | some c =>
      obtain ⟨hc_in, xc, hkc, hcrv⟩ := hrun_v2c vc v0 c hkv0 hrc0
      have hne_vc_c : vc ≠ c := fun e => by rw [e, hkc] at hkv0; cases hkv0
      by_cases hvm : xc.tcbState = .ext .runningVM
      · -- Reuse `fl4CompleteRun_updKScA` with `p := c`? No, `p ≠ c`, so use `p := vc`? No, `p ≠ ov`!
        -- Wait: just invoke `fl4CompleteRun_updKScA` with a dummy or evaluate directly!
        -- Actually we only need `fl4VcpuEndRun vc σ` (no `updKSc`!), let's evaluate `fl4CompleteRun` cleanly!
        have hgetCap : getCap (Z := Unit) (c, tcbCnodeIndex 2) σ = ({(xc.tcbIpcframe, σ)}, False) :=
          getCap_tcbIpcframeA hkc
        have hRead : ∃ ms1,
            (NonDet.when (v0.vcpuExt.runOutMask ≠ 0) do
              let buf ← getCap (Z := Unit) (c, tcbCnodeIndex 2)
              match frameRightsDev buf, stateWindow buf v0.vcpuExt.runOffset with
              | some (R, false), some (some frame) =>
                NonDet.when (R = vmReadWrite) <| fl4ReadStateToFrame vc frame v0.vcpuExt.runOutMask
              | _, _ => pure ()) σ = ({((), { σ with machineState := ms1 })}, False) := by
          by_cases hm : v0.vcpuExt.runOutMask ≠ 0
          · unfold NonDet.when; rw [if_pos hm, nd_bind_oneSc hgetCap]
            cases hfrd : frameRightsDev xc.tcbIpcframe with
            | none => exact ⟨σ.machineState, rfl⟩
            | some rd =>
              cases rd with
              | mk R dev =>
                cases dev with
                | true => exact ⟨σ.machineState, rfl⟩
                | false =>
                  cases hsw : stateWindow xc.tcbIpcframe v0.vcpuExt.runOffset with
                  | none => exact ⟨σ.machineState, rfl⟩
                  | some fopt =>
                    cases fopt with
                    | none => exact ⟨σ.machineState, rfl⟩
                    | some frame =>
                      dsimp only
                      by_cases hR : R = vmReadWrite
                      · rw [if_pos hR]
                        have hpt' : ∀ u, v0.vcpuTcb = some u → c ≠ u ∧ ∃ xu, σ.kheap u = some (.tcb xu) := fun u hu => by
                          obtain ⟨hu_in, xu, hku, htvu⟩ := hbind_v2t vc v0 u hkv0 hu
                          refine ⟨fun ecu => ?_, xu, hku⟩
                          subst ecu; rw [hku] at hkc; cases hkc
                          have hnr := hdisj c xc hc_in hku (by rw [htvu]; simp)
                          rw [hcrv] at hnr; cases hnr
                        rcases fl4ReadStateToFrame_updKScA (p := c) (o := .tcb xc) v0.vcpuExt.runOutMask hne_vc_c.symm hkv0
                            (inUserFrame_updKSc_iffA hkc (fun _ h => by cases h) (fun _ h => by cases h)) hpt' with
                          ⟨ms1, hrf, -⟩ | ⟨hfail, -⟩
                        · exact ⟨ms1, hrf⟩
                        · exfalso
                          have hcr_fail : fl4CompleteRun (Z := Unit) c .interrupt 0 0 0 σ = (∅, True) := by
                            unfold fl4CompleteRun
                            rw [nd_bind_oneSc (getRunVcpu_eqA hkc), hcrv]; dsimp only
                            rw [nd_bind_oneSc (fl4VcpuFlush_noneA hcur vc), nd_bind_oneSc (getVcpu_eqA hkv0)]
                            refine nd_bind_failA ?_
                            unfold NonDet.when; rw [if_pos hm, nd_bind_oneSc hgetCap, hfrd, hsw]; dsimp only
                            rw [if_pos hR]; exact hfail
                          have hend_fail : fl4VcpuEndRun (Z := Unit) vc σ = (∅, True) := by
                            rw [fl4VcpuEndRun_runningVmA hkv0 hkc hrc0 hvm]; exact hcr_fail
                          unfold fl4VcpuSetTcbRustOrder fl4VcpuUnbindExt at hrust
                          rw [nd_bind_assocA, nd_bind_failA hend_fail] at hrust
                          have hne_f := (Prod.mk.inj hrust).2; simp at hne_f
                      · rw [if_neg hR]; exact ⟨σ.machineState, rfl⟩
          · unfold NonDet.when; rw [if_neg hm]; exact ⟨σ.machineState, rfl⟩
        obtain ⟨ms1, hR1⟩ := hRead
        set σm := { σ with machineState := ms1 }
        let v1 : Vcpu := { v0 with vcpuExt := { v0.vcpuExt with runCaller := none } }
        let xc0 : Tcb := { xc with tcbExt := { xc.tcbExt with tcbRunVcpu := none } }
        let u0 := xc0.tcbArch.tcbContext
        let u1 := { u0 with userRegs := Function.update u0.userRegs badge_register 0 }
        let u2 := { u1 with userRegs := Function.update u1.userRegs .x2 RunStop.interrupt.word }
        let u3 := { u2 with userRegs := Function.update u2.userRegs .x3 0 }
        let u4 := { u3 with userRegs := Function.update u3.userRegs .x4 0 }
        let u5 := { u4 with userRegs := Function.update u4.userRegs .x5 0 }
        let u6 := { u5 with userRegs := Function.update u5.userRegs msg_info_register (messageInfoToData ⟨4, 0, 0, 0⟩) }
        let u7 := { u6 with userRegs := Function.update u6.userRegs faultRegister (u6.userRegs nextInstructionRegister) }
        let xc_fin : Tcb := { xc0 with tcbArch := { xc0.tcbArch with tcbContext := u7 }, tcbState := .running }
        let σ1_pre := updKSc (updKSc σm vc (.archObj (.vcpu v1))) c (.tcb xc_fin)
        let σ1 := if c = σ1_pre.curThread ∧ σ1_pre.schedulerAction = .resumeCurThread ∧ ¬schedulable c σ1_pre
          then { σ1_pre with schedulerAction := .chooseNewThread } else σ1_pre
        have hσ1_kh : σ1.kheap = σ1_pre.kheap := by dsimp only [σ1]; split_ifs <;> rfl
        have hσ1_arch : σ1.archState = σ.archState := by dsimp only [σ1]; split_ifs <;> rfl
        have hcomp : fl4VcpuEndRun (Z := Unit) vc σ = ({((), σ1)}, False) := by
          rw [fl4VcpuEndRun_runningVmA hkv0 hkc hrc0 hvm]
          unfold fl4CompleteRun
          rw [nd_bind_oneSc (getRunVcpu_eqA hkc), hcrv]; dsimp only
          rw [nd_bind_oneSc (fl4VcpuFlush_noneA hcur vc), nd_bind_oneSc (getVcpu_eqA hkv0)]
          refine (nd_bind_oneSc hR1 _).trans ?_
          have hctx_upd : ∀ (τ' : State Unit) (x : Tcb) (uc : UserContext),
              ctxUpdA τ' c x uc = updKSc τ' c (.tcb { x with tcbArch := { x.tcbArch with tcbContext := uc } }) :=
            fun _ _ _ => rfl
          have hkc1 : (updKSc σm vc (.archObj (.vcpu v1))).kheap c = some (.tcb xc) := by
            rw [updKSc_other _ hne_vc_c.symm]; exact hkc
          rw [nd_bind_oneSc (fl4VcpuExtUpdate_eqA (σ := σm) _ hkv0), nd_bind_oneSc (setRunVcpu_eqA none hkc1)]
          rw [nd_bind_oneSc (asUser_setReg_oneA (updKSc_same _ _ _) badge_register 0), hctx_upd, updKSc_idemA]
          have h4_uc : (do setRegister .x2 RunStop.interrupt.word; setRegister .x3 0; setRegister .x4 0; setRegister .x5 0) u1 =
              ({((), u5)}, False) := by
            rw [nd_bind_oneSc (m := setRegister .x2 RunStop.interrupt.word) rfl,
                nd_bind_oneSc (m := setRegister .x3 0) rfl,
                nd_bind_oneSc (m := setRegister .x4 0) rfl]; rfl
          rw [nd_bind_oneSc (by rw [asUser_det_oneA (updKSc_same _ _ _) h4_uc, hctx_upd, updKSc_idemA])]
          have hmi : setMessageInfo (Z := Unit) c ⟨4, 0, 0, 0⟩
              (updKSc (updKSc σm vc (.archObj (.vcpu v1))) c (.tcb { xc0 with tcbArch := { xc0.tcbArch with tcbContext := u5 } })) =
              ({((), updKSc (updKSc σm vc (.archObj (.vcpu v1))) c (.tcb { xc0 with tcbArch := { xc0.tcbArch with tcbContext := u6 } }))}, False) := by
            unfold setMessageInfo
            rw [asUser_setReg_oneA (updKSc_same _ _ _) msg_info_register (messageInfoToData ⟨4, 0, 0, 0⟩), hctx_upd, updKSc_idemA]
          rw [nd_bind_oneSc hmi]
          have hpc_uc : (do let ip ← getRegister nextInstructionRegister; setRegister faultRegister ip) u6 =
              ({((), u7)}, False) := by
            rw [nd_bind_oneSc (m := getRegister nextInstructionRegister) rfl]; rfl
          rw [nd_bind_oneSc (by rw [asUser_det_oneA (updKSc_same _ _ _) hpc_uc, hctx_upd, updKSc_idemA])]
          unfold setThreadState
          rw [nd_bind_oneSc (threadSet_eqA _ (updKSc_same _ _ _)), updKSc_idemA]
          exact setThreadStateAct_eqA _ c
        by_cases ect : c = t
        · subst ect
          rw [hkt0] at hkc; cases hkc
          exact ⟨σ1, v1, xc_fin, hcomp, hσ1_arch, by rw [hσ1_kh, updKSc_other _ hne_vc_c, updKSc_same], rfl, rfl,
            by rw [hσ1_kh, updKSc_same], rfl,
            fun q hqv hqc => by
              have hqc' : q ≠ c := fun e => hqc (by rw [e])
              rw [hσ1_kh, updKSc_other _ hqc', updKSc_other _ hqv],
            fun _ => rfl, fun h => absurd rfl h⟩
        · exact ⟨σ1, v1, xt0, hcomp, hσ1_arch, by rw [hσ1_kh, updKSc_other _ hne_vc_c, updKSc_same], rfl, rfl,
            by rw [hσ1_kh, updKSc_other _ (Ne.symm ect), updKSc_other _ hne_vc_t.symm]; exact hkt0, rfl,
            fun q hqv hqc => by
              have hqc' : q ≠ c := fun e => hqc (by rw [e])
              rw [hσ1_kh, updKSc_other _ hqc', updKSc_other _ hqv],
            fun h => absurd (Option.some.inj h) ect, fun _ => rfl⟩
      · let v1 : Vcpu := { v0 with vcpuExt := { v0.vcpuExt with runCaller := none } }
        let xc1 : Tcb := { xc with tcbExt := { xc.tcbExt with tcbRunVcpu := none } }
        let σ1 := updKSc (updKSc σ vc (.archObj (.vcpu v1))) c (.tcb xc1)
        have hst := fl4VcpuEndRun_staleA hkv0 hkc hrc0 hvm
        by_cases ect : c = t
        · subst ect; rw [hkt0] at hkc; cases hkc
          exact ⟨σ1, v1, xc1, hst, rfl, by rw [updKSc_other _ hne_vc_c, updKSc_same], rfl, rfl,
            updKSc_same _ _ _, rfl,
            fun q hqv hqc => by
              have hqc' : q ≠ c := fun e => hqc (by rw [e])
              rw [updKSc_other _ hqc', updKSc_other _ hqv],
            fun _ => rfl, fun h => absurd rfl h⟩
        · exact ⟨σ1, v1, xt0, hst, rfl, by rw [updKSc_other _ hne_vc_c, updKSc_same], rfl, rfl,
            by rw [updKSc_other _ (Ne.symm ect), updKSc_other _ hne_vc_t.symm]; exact hkt0, rfl,
            fun q hqv hqc => by
              have hqc' : q ≠ c := fun e => hqc (by rw [e])
              rw [updKSc_other _ hqc', updKSc_other _ hqv],
            fun h => absurd (Option.some.inj h) ect, fun _ => rfl⟩
  obtain ⟨σ1, v1, xt1, hend1_eq, harch1, hkv1, hvt1, hrc1, hkt1, htv1, hkh1_other, hrv1_eq, hxt1_ne⟩ := hend1
  have hcur1 : σ1.archState.armCurrentVcpu = none := by rw [harch1]; exact hcur
  -- Now split on `v0.vcpuTcb`
  cases hv0_tcb : v0.vcpuTcb with
  | none =>
    -- Rust Step 1 (`fl4VcpuUnbindExt vc`) does ONLY `fl4VcpuEndRun vc`!
    have hvt1_none : v1.vcpuTcb = none := by rw [hvt1, hv0_tcb]
    have hub1 : fl4VcpuUnbindExt vc σ = ({((), σ1)}, False) := by
      unfold fl4VcpuUnbindExt
      rw [nd_bind_oneSc hend1_eq, nd_bind_oneSc (getVcpu_eqA hkv1), hvt1_none]; rfl
    unfold fl4VcpuSetTcbRustOrder at hrust
    rw [nd_bind_oneSc hub1, nd_bind_oneSc (archThreadGet_eqA _ hkt1)] at hrust
    unfold fl4PerformVcpuInv fl4VcpuSetTcbPre
    dsimp only
    rw [nd_bind_assocA, nd_bind_oneSc hend1_eq, nd_bind_assocA, nd_bind_oneSc (archThreadGet_eqA _ hkt1)]
    cases hxt1_v : xt1.tcbArch.tcbVcpu with
    | none =>
      rw [hxt1_v] at hrust; dsimp only at hrust ⊢
      rw [nd_bind_assocA]
      rw [nd_bind_oneSc (getRunVcpu_eqA hkt1)] at hrust ⊢
      cases hrv1 : xt1.tcbExt.tcbRunVcpu with
      | none =>
        rw [hrv1] at hrust
        rw [nd_when_falseA (by simp)] at hrust ⊢
        rw [nd_bind_oneSc (m := pure ()) rfl] at hrust ⊢
        rw [fl4Assoc_tail_none_noneA hkv1 hkt1 hvt1_none hxt1_v]
        exact hrust
      | some rv =>
        rw [hrv1] at hrust
        rw [nd_when_trueA (by simp)] at hrust ⊢
        rw [nd_bind_assocA] at hrust ⊢
        unfold getThreadState at hrust ⊢
        rw [nd_bind_oneSc (threadGet_eqSc _ hkt1)] at hrust ⊢
        -- `rv ≠ vc` because `v1.vcpuExt.runCaller = none` (if `rv = vc`, then `v0.runCaller = some t` so `xt1.runVcpu = none`, contradiction!)
        have hne_c_t : v0.vcpuExt.runCaller ≠ some t := fun h => by have := hrv1_eq h; rw [hrv1] at this; cases this
        have hxt_eq : xt1 = xt0 := hxt1_ne hne_c_t
        have hrv0 : xt0.tcbExt.tcbRunVcpu = some rv := by rw [← hxt_eq]; exact hrv1
        obtain ⟨vrv0, hkvrv0, hrcrv0⟩ := hrun_c2v t xt0 rv ht_in hkt0 hrv0
        have hne_rv_vc : rv ≠ vc := fun e => by subst e; rw [hkv0] at hkvrv0; cases hkvrv0; exact hne_c_t hrcrv0
        have hne_rv_c : v0.vcpuExt.runCaller ≠ some rv := fun e => by
          obtain ⟨-, xc, hkc, -⟩ := hrun_v2c vc v0 rv hkv0 e; rw [hkvrv0] at hkc; cases hkc
        have hkvrv1 : σ1.kheap rv = some (.archObj (.vcpu vrv0)) := by
          rw [hkh1_other rv hne_rv_vc hne_rv_c]; exact hkvrv0
        by_cases hvm : xt1.tcbState = .ext .runningVM
        · rw [if_pos hvm] at hrust ⊢
          rcases fl4CompleteRun_updKScA (p := vc) (o := .archObj (.vcpu v1))
              hcur1 hkt1 hrv1 hkvrv1 hne_vc_t hne_rv_vc.symm
              (inUserFrame_updKSc_iffA hkv1 (fun _ h => by cases h) (fun _ h => by cases h))
              (fun sc hsc => by
                rw [hxt_eq] at hsc; obtain ⟨y, n, hks⟩ := hsc_ty t xt0 sc ht_in hkt0 hsc
                intro e; subst e; rw [hkv0] at hks; cases hks)
              (fun u hu => by
                obtain ⟨hu_in, xu, hku, htvu⟩ := hbind_v2t rv vrv0 u hkvrv0 hu
                have hne_u_vc : vc ≠ u := fun e => by subst e; rw [hku] at hkv0; cases hkv0
                have hne_u_c : v0.vcpuExt.runCaller ≠ some u := fun e => by
                  obtain ⟨-, xc, hkc, hcrv'⟩ := hrun_v2c vc v0 u hkv0 e
                  rw [hku] at hkc; cases hkc
                  have hnr := hdisj u xu hu_in hku (by rw [htvu]; simp)
                  rw [hcrv'] at hnr; cases hnr
                exact ⟨hne_u_vc, xu, by rw [hkh1_other u hne_u_vc.symm hne_u_c]; exact hku⟩) with
            ⟨σ2, hcr2, -, -, -, ⟨xt2, hkt2, htv2, -⟩, hkh2⟩ | ⟨hcr_fail, -⟩
          swap
          · exfalso; rw [nd_bind_failA hcr_fail] at hrust; have hne_f := (Prod.mk.inj hrust).2; simp at hne_f
          have hkv2 : σ2.kheap vc = some (.archObj (.vcpu v1)) := by
            rw [hkh2 vc hne_vc_t hne_rv_vc.symm]; exact hkv1
          rw [hxt1_v] at htv2
          rw [nd_bind_oneSc hcr2] at hrust ⊢
          rw [fl4Assoc_tail_none_noneA hkv2 hkt2 hvt1_none htv2]
          exact hrust
        · rw [if_neg hvm] at hrust ⊢
          have hcan := fl4CancelRun_someA hkt1 hkvrv1 hrv1
          rw [nd_bind_oneSc hcan] at hrust ⊢
          have hkt2 : (updKSc (updKSc σ1 rv (.archObj (.vcpu { vrv0 with vcpuExt := { vrv0.vcpuExt with runCaller := none } })))
              t (.tcb { xt1 with tcbExt := { xt1.tcbExt with tcbRunVcpu := none } })).kheap t =
              some (.tcb { xt1 with tcbExt := { xt1.tcbExt with tcbRunVcpu := none } }) := updKSc_same _ _ _
          have hkv2 : (updKSc (updKSc σ1 rv (.archObj (.vcpu { vrv0 with vcpuExt := { vrv0.vcpuExt with runCaller := none } })))
              t (.tcb { xt1 with tcbExt := { xt1.tcbExt with tcbRunVcpu := none } })).kheap vc =
              some (.archObj (.vcpu v1)) := by
            rw [updKSc_other _ hne_vc_t, updKSc_other _ hne_rv_vc.symm]; exact hkv1
          rw [fl4Assoc_tail_none_noneA hkv2 hkt2 hvt1_none hxt1_v]
          exact hrust
    | some ov =>
      rw [hxt1_v] at hrust; dsimp only at hrust ⊢
      have htv0 : xt0.tcbArch.tcbVcpu = some ov := by rw [← htv1, hxt1_v]
      obtain ⟨vov0, hkov0, hov_tcb⟩ := hbind_t2v t xt0 ov ht_in hkt0 htv0
      have hne_ov_vc : ov ≠ vc := fun e => by subst e; rw [hkv0] at hkov0; cases hkov0; rw [hv0_tcb] at hov_tcb; cases hov_tcb
      have hrv0_none : xt0.tcbExt.tcbRunVcpu = none := hdisj t xt0 ht_in hkt0 (by rw [htv0]; simp)
      have hne_c_t : v0.vcpuExt.runCaller ≠ some t := fun e => by
        obtain ⟨-, xc, hkc, hcrv⟩ := hrun_v2c vc v0 t hkv0 e; rw [hkt0] at hkc; cases hkc; rw [hrv0_none] at hcrv; cases hcrv
      have hxt_eq : xt1 = xt0 := hxt1_ne hne_c_t
      have hrv1_none : xt1.tcbExt.tcbRunVcpu = none := by rw [hxt_eq]; exact hrv0_none
      have hne_ov_c : v0.vcpuExt.runCaller ≠ some ov := fun e => by
        obtain ⟨-, xc, hkc, -⟩ := hrun_v2c vc v0 ov hkv0 e; rw [hkov0] at hkc; cases hkc
      have hkov1 : σ1.kheap ov = some (.archObj (.vcpu vov0)) := by
        rw [hkh1_other ov hne_ov_vc hne_ov_c]; exact hkov0
      rcases fl4VcpuEndRun_updKScA (p := vc) (o := .archObj (.vcpu v1)) hcur1 hkov1 hne_ov_vc.symm
          (inUserFrame_updKSc_iffA hkv1 (fun _ h => by cases h) (fun _ h => by cases h))
          (fun c hc => by
            obtain ⟨hc_in, xc, hkc, hcrv⟩ := hrun_v2c ov vov0 c hkov0 hc
            have hne_vc_c : vc ≠ c := fun e => by rw [e, hkc] at hkv0; cases hkv0
            have hne_c0 : v0.vcpuExt.runCaller ≠ some c := fun e => by
              obtain ⟨-, xc', hkc', hcrv'⟩ := hrun_v2c vc v0 c hkv0 e
              rw [hkc] at hkc'; cases hkc'; rw [hcrv] at hcrv'; exact hne_ov_vc (Option.some.inj hcrv')
            exact ⟨hne_vc_c, xc, by rw [hkh1_other c hne_vc_c.symm hne_c0]; exact hkc, hcrv,
              fun sc hsc => by obtain ⟨y, n, hks⟩ := hsc_ty c xc sc hc_in hkc hsc; intro e; subst e; rw [hkv0] at hks; cases hks⟩)
          (fun u hu => by
            rw [hov_tcb] at hu; cases hu
            exact ⟨hne_vc_t, xt1, hkt1⟩) with
        ⟨σ2, hend2, -, harch2, hkov2, hkh2, -⟩ | ⟨hend_fail, -⟩
      swap
      · exfalso; unfold fl4VcpuUnbindExt at hrust; rw [nd_bind_assocA, nd_bind_failA hend_fail] at hrust; have hne_f := (Prod.mk.inj hrust).2; simp at hne_f
      have hne_ov_t : ov ≠ t := fun e => by rw [e, hkt0] at hkov0; cases hkov0
      have hne_rc_t : vov0.vcpuExt.runCaller ≠ some t := fun e => by
        obtain ⟨-, xc, hkc, hcrv⟩ := hrun_v2c ov vov0 t hkov0 e; rw [hkt0] at hkc; cases hkc; rw [hrv0_none] at hcrv; cases hcrv
      have hne_rc_vc : vov0.vcpuExt.runCaller ≠ some vc := fun e => by
        obtain ⟨-, xc, hkc, -⟩ := hrun_v2c ov vov0 vc hkov0 e; rw [hkv0] at hkc; cases hkc
      have hkt2 : σ2.kheap t = some (.tcb xt1) := by rw [hkh2 t hne_ov_t.symm hne_rc_t]; exact hkt1
      have hkv2 : σ2.kheap vc = some (.archObj (.vcpu v1)) := by rw [hkh2 vc hne_ov_vc.symm hne_rc_vc]; exact hkv1
      have hcur2 : σ2.archState.armCurrentVcpu = none := by rw [harch2]; exact hcur1
      let vov2 : Vcpu := { vov0 with vcpuExt := { vov0.vcpuExt with runCaller := none } }
      have hdis_ov := fl4DissociateVcpuTcb_eqA hcur2 hkov2 hkt2 hov_tcb hxt1_v
      let σ3 := updKSc (updKSc σ2 t (.tcb (dissociateTcbA xt1))) ov
        (.archObj (.vcpu { vov2 with vcpuTcb := none, vcpuExt := { vov2.vcpuExt with ownerCpu := 0 } }))
      have hub_ov : fl4VcpuUnbindExt ov σ1 = ({((), σ3)}, False) := by
        unfold fl4VcpuUnbindExt
        rw [nd_bind_oneSc hend2, nd_bind_oneSc (getVcpu_eqA hkov2)]; dsimp only
        rw [hov_tcb]; exact hdis_ov
      have hkt3 : σ3.kheap t = some (.tcb (dissociateTcbA xt1)) := by
        rw [updKSc_other _ hne_ov_t.symm, updKSc_same]
      have hkv3 : σ3.kheap vc = some (.archObj (.vcpu v1)) := by
        rw [updKSc_other _ hne_ov_vc.symm, updKSc_other _ hne_vc_t]; exact hkv2
      rw [nd_bind_oneSc hub_ov, nd_bind_oneSc (getRunVcpu_eqA hkt3)] at hrust
      change (NonDet.when (xt1.tcbExt.tcbRunVcpu ≠ none) _ >>= _) σ3 = _ at hrust
      rw [hrv1_none, nd_when_falseA (by simp), nd_bind_oneSc (m := pure ()) rfl] at hrust
      rw [nd_bind_assocA, nd_bind_oneSc hend2, nd_bind_assocA, nd_bind_oneSc (getRunVcpu_eqA hkt2), hrv1_none,
          nd_when_falseA (by simp), nd_bind_oneSc (m := pure ()) rfl]
      unfold fl4AssociateVcpuTcb
      rw [nd_bind_assocA, nd_bind_oneSc (archThreadGet_eqA _ hkt2), hxt1_v]; dsimp only
      rw [nd_bind_assocA, nd_bind_oneSc hdis_ov, nd_bind_assocA, nd_bind_oneSc (getVcpu_eqA hkv3), hvt1_none]
      dsimp only; rw [nd_bind_assocA]
      exact hrust
  | some p0 =>
    obtain ⟨hp0_in, xp0, hkp0, hp0v⟩ := hbind_v2t vc v0 p0 hkv0 hv0_tcb
    have hp0_rv0 : xp0.tcbExt.tcbRunVcpu = none := hdisj p0 xp0 hp0_in hkp0 (by rw [hp0v]; simp)
    have hne_p0_vc : p0 ≠ vc := fun e => by rw [e, hkv0] at hkp0; cases hkp0
    have hne_rc0_p0 : v0.vcpuExt.runCaller ≠ some p0 := fun e => by
      obtain ⟨-, xc, hkc, hcrv⟩ := hrun_v2c vc v0 p0 hkv0 e; rw [hkp0] at hkc; cases hkc; rw [hp0_rv0] at hcrv; cases hcrv
    have hkp0_1 : σ1.kheap p0 = some (.tcb xp0) := by rw [hkh1_other p0 hne_p0_vc hne_rc0_p0]; exact hkp0
    have hvt1_some : v1.vcpuTcb = some p0 := by rw [hvt1, hv0_tcb]
    have hdis1 := fl4DissociateVcpuTcb_eqA hcur1 hkv1 hkp0_1 hvt1_some hp0v
    let o_p0 : KernelObject := .tcb (dissociateTcbA xp0)
    let o_vc : KernelObject := .archObj (.vcpu { v1 with vcpuTcb := none, vcpuExt := { v1.vcpuExt with ownerCpu := 0 } })
    let σ1d := updKSc (updKSc σ1 p0 o_p0) vc o_vc
    have hub1 : fl4VcpuUnbindExt vc σ = ({((), σ1d)}, False) := by
      unfold fl4VcpuUnbindExt
      rw [nd_bind_oneSc hend1_eq, nd_bind_oneSc (getVcpu_eqA hkv1), hvt1_some]; exact hdis1
    unfold fl4VcpuSetTcbRustOrder at hrust
    rw [nd_bind_oneSc hub1] at hrust
    unfold fl4PerformVcpuInv fl4VcpuSetTcbPre
    dsimp only
    rw [nd_bind_assocA, nd_bind_oneSc hend1_eq, nd_bind_assocA, nd_bind_oneSc (archThreadGet_eqA _ hkt1)]
    by_cases ep0t : p0 = t
    · -- Self-rebind (`p0 = t`): both sides dissociate `(vc, t)` then associate `(vc, t)`
      subst ep0t
      rw [hkt0] at hkp0; cases hkp0
      have hxt_eq : xt1 = xt0 := hxt1_ne hne_rc0_p0
      have hxt1_v : xt1.tcbArch.tcbVcpu = some vc := by rw [hxt_eq]; exact hp0v
      have hxt1_rv : xt1.tcbExt.tcbRunVcpu = none := by rw [hxt_eq]; exact hp0_rv0
      have hkt1d : σ1d.kheap p0 = some o_p0 := by rw [updKSc_other _ hne_p0_vc, updKSc_same]
      have hkv1d : σ1d.kheap vc = some o_vc := updKSc_same _ _ _
      rw [nd_bind_oneSc (archThreadGet_eqA _ hkt1d)] at hrust
      have hd_v : (dissociateTcbA xt0).tcbArch.tcbVcpu = none := rfl
      rw [hd_v] at hrust; dsimp only at hrust
      rw [nd_bind_oneSc (getRunVcpu_eqA hkt1d)] at hrust
      change (NonDet.when (xt0.tcbExt.tcbRunVcpu ≠ none) _ >>= _) σ1d = _ at hrust
      rw [hp0_rv0, nd_when_falseA (by simp), nd_bind_oneSc (m := pure ()) rfl] at hrust
      rw [hxt1_v]; dsimp only
      rw [nd_bind_assocA, nd_bind_oneSc (fl4VcpuEndRun_noneA hkv1 hrc1), nd_bind_assocA,
          nd_bind_oneSc (getRunVcpu_eqA hkt1), hxt1_rv,
          nd_when_falseA (by simp), nd_bind_oneSc (m := pure ()) rfl]
      unfold fl4AssociateVcpuTcb
      rw [nd_bind_assocA, nd_bind_oneSc (archThreadGet_eqA _ hkt1), hxt1_v]; dsimp only
      rw [nd_bind_assocA, nd_bind_oneSc hdis1, nd_bind_assocA, nd_bind_oneSc (getVcpu_eqA hkv1d)]
      dsimp only; rw [nd_bind_assocA]
      exact hrust
    · -- Disjoint `p0 ≠ t`: commute `o_p0` and `o_vc` past `oldV` / `rv` steps!
      have hkt1d : σ1d.kheap t = some (.tcb xt1) := by
        rw [updKSc_other _ hne_vc_t.symm, updKSc_other _ (Ne.symm ep0t)]; exact hkt1
      rw [nd_bind_oneSc (archThreadGet_eqA _ hkt1d)] at hrust
      cases hxt1_v : xt1.tcbArch.tcbVcpu with
      | none =>
        rw [hxt1_v] at hrust; dsimp only at hrust ⊢
        rw [nd_bind_assocA]
        rw [nd_bind_oneSc (getRunVcpu_eqA hkt1d)] at hrust
        rw [nd_bind_oneSc (getRunVcpu_eqA hkt1)]
        cases hrv1 : xt1.tcbExt.tcbRunVcpu with
        | none =>
          rw [hrv1] at hrust
          rw [nd_when_falseA (by simp), nd_bind_oneSc (m := pure ()) rfl] at hrust ⊢
          unfold fl4AssociateVcpuTcb
          rw [nd_bind_assocA, nd_bind_oneSc (archThreadGet_eqA _ hkt1), hxt1_v]; dsimp only
          rw [nd_bind_assocA, nd_bind_oneSc (getVcpu_eqA hkv1), hvt1_some]; dsimp only
          rw [nd_bind_assocA, nd_bind_oneSc hdis1, nd_bind_assocA]
          exact hrust
        | some rv =>
          rw [hrv1] at hrust
          rw [nd_when_trueA (by simp)] at hrust ⊢
          rw [nd_bind_assocA] at hrust ⊢
          unfold getThreadState at hrust ⊢
          rw [nd_bind_oneSc (threadGet_eqSc _ hkt1d)] at hrust
          rw [nd_bind_oneSc (threadGet_eqSc _ hkt1)]
          have hne_c_t : v0.vcpuExt.runCaller ≠ some t := fun h => by have := hrv1_eq h; rw [hrv1] at this; cases this
          have hxt_eq : xt1 = xt0 := hxt1_ne hne_c_t
          have hrv0 : xt0.tcbExt.tcbRunVcpu = some rv := by rw [← hxt_eq]; exact hrv1
          obtain ⟨vrv0, hkvrv0, hrcrv0⟩ := hrun_c2v t xt0 rv ht_in hkt0 hrv0
          have hne_rv_vc : rv ≠ vc := fun e => by subst e; rw [hkv0] at hkvrv0; cases hkvrv0; exact hne_c_t hrcrv0
          have hne_rv_p0 : rv ≠ p0 := fun e => by rw [e, hkp0] at hkvrv0; cases hkvrv0
          have hne_rv_c : v0.vcpuExt.runCaller ≠ some rv := fun e => by
            obtain ⟨-, xc, hkc, -⟩ := hrun_v2c vc v0 rv hkv0 e; rw [hkvrv0] at hkc; cases hkc
          have hkvrv1 : σ1.kheap rv = some (.archObj (.vcpu vrv0)) := by
            rw [hkh1_other rv hne_rv_vc hne_rv_c]; exact hkvrv0
          by_cases hvm : xt1.tcbState = .ext .runningVM
          · rw [if_pos hvm] at hrust ⊢
            -- Commute `o_p0` then `o_vc` across `fl4CompleteRun t`
            have htcb_p0 : ∀ u, vrv0.vcpuTcb = some u → p0 ≠ u ∧ ∃ xu, σ1.kheap u = some (.tcb xu) := fun u hu => by
              obtain ⟨hu_in, xu, hku, htvu⟩ := hbind_v2t rv vrv0 u hkvrv0 hu
              have hne_p0_u : p0 ≠ u := fun e => by
                subst e; rw [hkp0] at hku; cases hku; rw [hp0v] at htvu; exact hne_rv_vc (Option.some.inj htvu).symm
              have hne_u_vc : u ≠ vc := fun e => by rw [e, hkv0] at hku; cases hku
              have hne_u_c : v0.vcpuExt.runCaller ≠ some u := fun e => by
                obtain ⟨-, xc, hkc, hcrv'⟩ := hrun_v2c vc v0 u hkv0 e
                rw [hku] at hkc; cases hkc
                have hnr := hdisj u xu hu_in hku (by rw [htvu]; simp)
                rw [hcrv'] at hnr; cases hnr
              exact ⟨hne_p0_u, xu, by rw [hkh1_other u hne_u_vc hne_u_c]; exact hku⟩
            have hkt1_p0 : (updKSc σ1 p0 o_p0).kheap t = some (.tcb xt1) := by rw [updKSc_other _ (Ne.symm ep0t)]; exact hkt1
            have hkvrv1_p0 : (updKSc σ1 p0 o_p0).kheap rv = some (.archObj (.vcpu vrv0)) := by rw [updKSc_other _ hne_rv_p0]; exact hkvrv1
            have hkv1_p0 : (updKSc σ1 p0 o_p0).kheap vc = some (.archObj (.vcpu v1)) := by rw [updKSc_other _ hne_p0_vc.symm]; exact hkv1
            have htcb_vc : ∀ u, vrv0.vcpuTcb = some u → vc ≠ u ∧ ∃ xu, (updKSc σ1 p0 o_p0).kheap u = some (.tcb xu) := fun u hu => by
              obtain ⟨hne_p0_u, xu, hku1⟩ := htcb_p0 u hu
              have hne_vc_u : vc ≠ u := fun e => by subst e; rw [hkv1] at hku1; cases hku1
              exact ⟨hne_vc_u, xu, by rw [updKSc_other _ hne_p0_u.symm]; exact hku1⟩
            rcases fl4CompleteRun_updKScA (p := p0) (o := o_p0) hcur1 hkt1 hrv1 hkvrv1 ep0t hne_rv_p0.symm
                (inUserFrame_updKSc_iffA hkp0_1 (fun _ h => by cases h) (fun _ h => by dsimp only [o_p0] at h; cases h))
                (fun sc hsc => by
                  rw [hxt_eq] at hsc; obtain ⟨y, n, hks⟩ := hsc_ty t xt0 sc ht_in hkt0 hsc
                  intro e; subst e; rw [hkp0] at hks; cases hks)
                htcb_p0 with
              ⟨σ2, hcr2, hcr2_p0, harch2, -, ⟨xt2, hkt2, htv2, -⟩, hkh2⟩ | ⟨-, hcr2_p0_fail⟩
            swap
            · exfalso
              rcases fl4CompleteRun_updKScA (σ := updKSc σ1 p0 o_p0) (p := vc) (o := o_vc) hcur1 hkt1_p0 hrv1 hkvrv1_p0 hne_vc_t hne_rv_vc.symm
                  (inUserFrame_updKSc_iffA hkv1_p0 (fun _ h => by cases h) (fun _ h => by dsimp only [o_vc] at h; cases h))
                  (fun sc hsc => by
                    rw [hxt_eq] at hsc; obtain ⟨y, n, hks⟩ := hsc_ty t xt0 sc ht_in hkt0 hsc
                    intro e; subst e; rw [hkv0] at hks; cases hks)
                  htcb_vc with
                ⟨_, hcr2_p0', -, -, -, -, -⟩ | ⟨-, hcr2_d_fail⟩
              · rw [hcr2_p0_fail] at hcr2_p0'; have hne_f := (Prod.mk.inj hcr2_p0').2; simp at hne_f
              · rw [nd_bind_failA hcr2_d_fail] at hrust; have hne_f := (Prod.mk.inj hrust).2; simp at hne_f
            rcases fl4CompleteRun_updKScA (σ := updKSc σ1 p0 o_p0) (p := vc) (o := o_vc) hcur1 hkt1_p0 hrv1 hkvrv1_p0 hne_vc_t hne_rv_vc.symm
                (inUserFrame_updKSc_iffA hkv1_p0 (fun _ h => by cases h) (fun _ h => by dsimp only [o_vc] at h; cases h))
                (fun sc hsc => by
                  rw [hxt_eq] at hsc; obtain ⟨y, n, hks⟩ := hsc_ty t xt0 sc ht_in hkt0 hsc
                  intro e; subst e; rw [hkv0] at hks; cases hks)
                htcb_vc with
              ⟨σ2_p0, hcr2_p0', hcr2_d, -, -, -, -⟩ | ⟨-, hcr2_d_fail⟩
            swap
            · exfalso; rw [nd_bind_failA hcr2_d_fail] at hrust; have hne_f := (Prod.mk.inj hrust).2; simp at hne_f
            have hσ2p0_eq : σ2_p0 = updKSc σ2 p0 o_p0 := by
              rw [hcr2_p0] at hcr2_p0'
              exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hcr2_p0').1)).2.symm
            rw [hσ2p0_eq] at hcr2_d
            have hkv2 : σ2.kheap vc = some (.archObj (.vcpu v1)) := by rw [hkh2 vc hne_vc_t hne_rv_vc.symm]; exact hkv1
            have hkp0_2 : σ2.kheap p0 = some (.tcb xp0) := by rw [hkh2 p0 ep0t hne_rv_p0.symm]; exact hkp0_1
            have hcur2 : σ2.archState.armCurrentVcpu = none := by rw [harch2]; exact hcur1
            rw [hxt1_v] at htv2
            rw [nd_bind_oneSc hcr2_d] at hrust
            unfold fl4AssociateVcpuTcb
            rw [nd_bind_oneSc hcr2, nd_bind_assocA, nd_bind_oneSc (archThreadGet_eqA _ hkt2), htv2]; dsimp only
            rw [nd_bind_assocA, nd_bind_oneSc (getVcpu_eqA hkv2), hvt1_some]; dsimp only
            rw [nd_bind_assocA, nd_bind_oneSc (fl4DissociateVcpuTcb_eqA hcur2 hkv2 hkp0_2 hvt1_some hp0v), nd_bind_assocA]
            exact hrust
          · rw [if_neg hvm] at hrust ⊢
            have hkvrv1d : σ1d.kheap rv = some (.archObj (.vcpu vrv0)) := by
              rw [updKSc_other _ hne_rv_vc, updKSc_other _ hne_rv_p0]; exact hkvrv1
            have hcan := fl4CancelRun_someA hkt1 hkvrv1 hrv1
            have hcan_d := fl4CancelRun_someA hkt1d hkvrv1d hrv1
            let o_rv : KernelObject := .archObj (.vcpu { vrv0 with vcpuExt := { vrv0.vcpuExt with runCaller := none } })
            let o_t : KernelObject := .tcb { xt1 with tcbExt := { xt1.tcbExt with tcbRunVcpu := none } }
            let σ2 := updKSc (updKSc σ1 rv o_rv) t o_t
            have hcomm : updKSc (updKSc σ1d rv o_rv) t o_t = updKSc (updKSc σ2 p0 o_p0) vc o_vc := by
              dsimp only [σ1d, σ2]
              rw [updKSc_commA (updKSc σ1 p0 o_p0) hne_rv_vc.symm, updKSc_commA σ1 hne_rv_p0.symm]
              rw [updKSc_commA _ hne_vc_t, updKSc_commA _ ep0t]
            have hkt2 : σ2.kheap t = some o_t := updKSc_same _ _ _
            have hkv2 : σ2.kheap vc = some (.archObj (.vcpu v1)) := by
              rw [updKSc_other _ hne_vc_t, updKSc_other _ hne_rv_vc.symm]; exact hkv1
            have hkp0_2 : σ2.kheap p0 = some (.tcb xp0) := by
              rw [updKSc_other _ ep0t, updKSc_other _ hne_rv_p0.symm]; exact hkp0_1
            rw [nd_bind_oneSc hcan_d, hcomm] at hrust
            unfold fl4AssociateVcpuTcb
            rw [nd_bind_oneSc hcan, nd_bind_assocA, nd_bind_oneSc (archThreadGet_eqA _ hkt2)]
            dsimp only; rw [hxt1_v]; dsimp only
            rw [nd_bind_assocA, nd_bind_oneSc (getVcpu_eqA hkv2), hvt1_some]; dsimp only
            rw [nd_bind_assocA, nd_bind_oneSc (fl4DissociateVcpuTcb_eqA (σ := σ2) hcur1 hkv2 hkp0_2 hvt1_some hp0v), nd_bind_assocA]
            exact hrust
      | some ov =>
        rw [hxt1_v] at hrust; dsimp only at hrust ⊢
        have htv0 : xt0.tcbArch.tcbVcpu = some ov := by rw [← htv1, hxt1_v]
        obtain ⟨vov0, hkov0, hov_tcb⟩ := hbind_t2v t xt0 ov ht_in hkt0 htv0
        have hne_ov_vc : ov ≠ vc := fun e => by
          subst e; rw [hkv0] at hkov0; cases hkov0; rw [hv0_tcb] at hov_tcb; exact ep0t (Option.some.inj hov_tcb)
        have hne_ov_p0 : ov ≠ p0 := fun e => by rw [e, hkp0] at hkov0; cases hkov0
        have hne_ov_t : ov ≠ t := fun e => by rw [e, hkt0] at hkov0; cases hkov0
        have hrv0_none : xt0.tcbExt.tcbRunVcpu = none := hdisj t xt0 ht_in hkt0 (by rw [htv0]; simp)
        have hne_c_t : v0.vcpuExt.runCaller ≠ some t := fun e => by
          obtain ⟨-, xc, hkc, hcrv⟩ := hrun_v2c vc v0 t hkv0 e; rw [hkt0] at hkc; cases hkc; rw [hrv0_none] at hcrv; cases hcrv
        have hxt_eq : xt1 = xt0 := hxt1_ne hne_c_t
        have hrv1_none : xt1.tcbExt.tcbRunVcpu = none := by rw [hxt_eq]; exact hrv0_none
        have hne_ov_c : v0.vcpuExt.runCaller ≠ some ov := fun e => by
          obtain ⟨-, xc, hkc, -⟩ := hrun_v2c vc v0 ov hkv0 e; rw [hkov0] at hkc; cases hkc
        have hkov1 : σ1.kheap ov = some (.archObj (.vcpu vov0)) := by
          rw [hkh1_other ov hne_ov_vc hne_ov_c]; exact hkov0
        have hrc_p0 : ∀ c, vov0.vcpuExt.runCaller = some c → p0 ≠ c ∧ ∃ xc, σ1.kheap c = some (.tcb xc) ∧ xc.tcbExt.tcbRunVcpu = some ov ∧
            (∀ sc, xc.tcbSchedContext = some sc → p0 ≠ sc) :=
          fun c hc => by
            obtain ⟨hc_in, xc, hkc, hcrv⟩ := hrun_v2c ov vov0 c hkov0 hc
            have hne_p0_c : p0 ≠ c := fun e => by
              subst e; rw [hkp0] at hkc; cases hkc; rw [hp0_rv0] at hcrv; cases hcrv
            have hne_c_vc : c ≠ vc := fun e => by rw [e, hkv0] at hkc; cases hkc
            have hne_c0 : v0.vcpuExt.runCaller ≠ some c := fun e => by
              obtain ⟨-, xc', hkc', hcrv'⟩ := hrun_v2c vc v0 c hkv0 e
              rw [hkc] at hkc'; cases hkc'; rw [hcrv] at hcrv'; exact hne_ov_vc (Option.some.inj hcrv')
            exact ⟨hne_p0_c, xc, by rw [hkh1_other c hne_c_vc hne_c0]; exact hkc, hcrv,
              fun sc hsc => by obtain ⟨y, n, hks⟩ := hsc_ty c xc sc hc_in hkc hsc; intro e; subst e; rw [hkp0] at hks; cases hks⟩
        have hkov1_p0 : (updKSc σ1 p0 o_p0).kheap ov = some (.archObj (.vcpu vov0)) := by
          rw [updKSc_other _ hne_ov_p0]; exact hkov1
        have hkv1_p0 : (updKSc σ1 p0 o_p0).kheap vc = some (.archObj (.vcpu v1)) := by
          rw [updKSc_other _ hne_p0_vc.symm]; exact hkv1
        have hrc_vc : ∀ c, vov0.vcpuExt.runCaller = some c → vc ≠ c ∧ ∃ xc, (updKSc σ1 p0 o_p0).kheap c = some (.tcb xc) ∧ xc.tcbExt.tcbRunVcpu = some ov ∧
            (∀ sc, xc.tcbSchedContext = some sc → vc ≠ sc) :=
          fun c hc => by
            obtain ⟨hne_p0_c, xc, hkc1, hcrv, -⟩ := hrc_p0 c hc
            have hne_vc_c : vc ≠ c := fun e => by subst e; rw [hkv1] at hkc1; cases hkc1
            obtain ⟨hc_in, xc0, hkc0, hcrv0⟩ := hrun_v2c ov vov0 c hkov0 hc
            have hne_c0 : v0.vcpuExt.runCaller ≠ some c := fun e => by
              obtain ⟨-, xc', hkc', hcrv'⟩ := hrun_v2c vc v0 c hkv0 e
              rw [hkc0] at hkc'; cases hkc'
              rw [hcrv0] at hcrv'; exact hne_ov_vc (Option.some.inj hcrv')
            have hxc_eq : xc = xc0 := by
              rw [hkh1_other c hne_vc_c.symm hne_c0, hkc0] at hkc1
              exact KernelObject.tcb.inj (Option.some.inj hkc1.symm)
            exact ⟨hne_vc_c, xc, by rw [updKSc_other _ hne_p0_c.symm]; exact hkc1, hcrv,
              fun sc hsc => by rw [hxc_eq] at hsc; obtain ⟨y, n, hks⟩ := hsc_ty c xc0 sc hc_in hkc0 hsc; intro e; subst e; rw [hkv0] at hks; cases hks⟩
        rcases fl4VcpuEndRun_updKScA (p := p0) (o := o_p0) hcur1 hkov1 hne_ov_p0.symm
            (inUserFrame_updKSc_iffA hkp0_1 (fun _ h => by cases h) (fun _ h => by dsimp only [o_p0] at h; cases h)) hrc_p0
            (fun u hu => by rw [hov_tcb] at hu; cases hu; exact ⟨ep0t, xt1, hkt1⟩) with
          ⟨σ2, hend2, hend2_p0, harch2, hkov2, hkh2, -⟩ | ⟨-, hend2_p0_fail⟩
        swap
        · exfalso
          rcases fl4VcpuEndRun_updKScA (σ := updKSc σ1 p0 o_p0) (p := vc) (o := o_vc) hcur1 hkov1_p0 hne_ov_vc.symm
              (inUserFrame_updKSc_iffA hkv1_p0 (fun _ h => by cases h) (fun _ h => by dsimp only [o_vc] at h; cases h)) hrc_vc
              (fun u hu => by rw [hov_tcb] at hu; cases hu; exact ⟨hne_vc_t, xt1, by rw [updKSc_other _ (Ne.symm ep0t)]; exact hkt1⟩) with
            ⟨_, hend2_p0', -, -, -, -, -⟩ | ⟨-, hend2_d_fail⟩
          · rw [hend2_p0_fail] at hend2_p0'; have hne_f := (Prod.mk.inj hend2_p0').2; simp at hne_f
          · unfold fl4VcpuUnbindExt at hrust; rw [nd_bind_assocA, nd_bind_failA hend2_d_fail] at hrust; have hne_f := (Prod.mk.inj hrust).2; simp at hne_f
        rcases fl4VcpuEndRun_updKScA (σ := updKSc σ1 p0 o_p0) (p := vc) (o := o_vc) hcur1 hkov1_p0 hne_ov_vc.symm
            (inUserFrame_updKSc_iffA hkv1_p0 (fun _ h => by cases h) (fun _ h => by dsimp only [o_vc] at h; cases h)) hrc_vc
            (fun u hu => by rw [hov_tcb] at hu; cases hu; exact ⟨hne_vc_t, xt1, by rw [updKSc_other _ (Ne.symm ep0t)]; exact hkt1⟩) with
          ⟨σ2_p0, hend2_p0', hend2_d, -, -, -, -⟩ | ⟨-, hend2_d_fail⟩
        swap
        · exfalso; unfold fl4VcpuUnbindExt at hrust; rw [nd_bind_assocA, nd_bind_failA hend2_d_fail] at hrust; have hne_f := (Prod.mk.inj hrust).2; simp at hne_f
        have hσ2p0_eq : σ2_p0 = updKSc σ2 p0 o_p0 := by
          rw [hend2_p0] at hend2_p0'
          exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hend2_p0').1)).2.symm
        rw [hσ2p0_eq] at hend2_d
        have hne_rc_t : vov0.vcpuExt.runCaller ≠ some t := fun e => by
          obtain ⟨-, xc, hkc, hcrv⟩ := hrun_v2c ov vov0 t hkov0 e; rw [hkt0] at hkc; cases hkc; rw [hrv0_none] at hcrv; cases hcrv
        have hne_rc_vc : vov0.vcpuExt.runCaller ≠ some vc := fun e => by
          obtain ⟨-, xc, hkc, -⟩ := hrun_v2c ov vov0 vc hkov0 e; rw [hkv0] at hkc; cases hkc
        have hne_rc_p0 : vov0.vcpuExt.runCaller ≠ some p0 := fun e => by
          obtain ⟨hne_p0_c, -⟩ := hrc_p0 p0 e; exact hne_p0_c rfl
        have hkt2 : σ2.kheap t = some (.tcb xt1) := by rw [hkh2 t hne_ov_t.symm hne_rc_t]; exact hkt1
        have hkv2 : σ2.kheap vc = some (.archObj (.vcpu v1)) := by rw [hkh2 vc hne_ov_vc.symm hne_rc_vc]; exact hkv1
        have hkp0_2 : σ2.kheap p0 = some (.tcb xp0) := by rw [hkh2 p0 hne_ov_p0.symm hne_rc_p0]; exact hkp0_1
        have hcur2 : σ2.archState.armCurrentVcpu = none := by rw [harch2]; exact hcur1
        let vov2 : Vcpu := { vov0 with vcpuExt := { vov0.vcpuExt with runCaller := none } }
        let o_t : KernelObject := .tcb (dissociateTcbA xt1)
        let o_ov : KernelObject := .archObj (.vcpu { vov2 with vcpuTcb := none, vcpuExt := { vov2.vcpuExt with ownerCpu := 0 } })
        let σ3 := updKSc (updKSc σ2 t o_t) ov o_ov
        have hkov2d : (updKSc (updKSc σ2 p0 o_p0) vc o_vc).kheap ov = some (.archObj (.vcpu vov2)) := by
          rw [updKSc_other _ hne_ov_vc, updKSc_other _ hne_ov_p0]; exact hkov2
        have hkt2d : (updKSc (updKSc σ2 p0 o_p0) vc o_vc).kheap t = some (.tcb xt1) := by
          rw [updKSc_other _ hne_vc_t.symm, updKSc_other _ (Ne.symm ep0t)]; exact hkt2
        have hdis_ov := fl4DissociateVcpuTcb_eqA hcur2 hkov2 hkt2 hov_tcb hxt1_v
        have hdis_ov_d := fl4DissociateVcpuTcb_eqA (σ := updKSc (updKSc σ2 p0 o_p0) vc o_vc) hcur2 hkov2d hkt2d hov_tcb hxt1_v
        have hcomm3 : updKSc (updKSc (updKSc (updKSc σ2 p0 o_p0) vc o_vc) t o_t) ov o_ov =
            updKSc (updKSc σ3 p0 o_p0) vc o_vc := by
          dsimp only [σ3]
          rw [updKSc_commA (updKSc σ2 p0 o_p0) hne_vc_t, updKSc_commA σ2 ep0t]
          rw [updKSc_commA _ hne_ov_vc.symm, updKSc_commA _ hne_ov_p0.symm]
        have hub_ov_d : fl4VcpuUnbindExt ov σ1d = ({((), updKSc (updKSc σ3 p0 o_p0) vc o_vc)}, False) := by
          unfold fl4VcpuUnbindExt
          rw [nd_bind_oneSc hend2_d, nd_bind_oneSc (getVcpu_eqA hkov2d)]
          have hov2 : vov2.vcpuTcb = some t := hov_tcb
          change (match vov2.vcpuTcb with | some t => fl4DissociateVcpuTcb ov t | none => pure ()) _ = _
          rw [hov2]
          exact hdis_ov_d.trans (by rw [hcomm3])
        have hkt3d : (updKSc (updKSc σ3 p0 o_p0) vc o_vc).kheap t = some o_t := by
          rw [updKSc_other _ hne_vc_t.symm, updKSc_other _ (Ne.symm ep0t), updKSc_other _ hne_ov_t.symm, updKSc_same]
        have hkv3 : σ3.kheap vc = some (.archObj (.vcpu v1)) := by
          rw [updKSc_other _ hne_ov_vc.symm, updKSc_other _ hne_vc_t]; exact hkv2
        have hkp0_3 : σ3.kheap p0 = some (.tcb xp0) := by
          rw [updKSc_other _ hne_ov_p0.symm, updKSc_other _ ep0t]; exact hkp0_2
        rw [nd_bind_oneSc hub_ov_d, nd_bind_oneSc (getRunVcpu_eqA hkt3d)] at hrust
        change (NonDet.when (xt1.tcbExt.tcbRunVcpu ≠ none) _ >>= _) _ = _ at hrust
        rw [hrv1_none, nd_when_falseA (by simp), nd_bind_oneSc (m := pure ()) rfl] at hrust
        rw [nd_bind_assocA, nd_bind_oneSc hend2, nd_bind_assocA, nd_bind_oneSc (getRunVcpu_eqA hkt2), hrv1_none,
            nd_when_falseA (by simp), nd_bind_oneSc (m := pure ()) rfl]
        unfold fl4AssociateVcpuTcb
        rw [nd_bind_assocA, nd_bind_oneSc (archThreadGet_eqA _ hkt2), hxt1_v]; dsimp only
        rw [nd_bind_assocA, nd_bind_oneSc hdis_ov, nd_bind_assocA, nd_bind_oneSc (getVcpu_eqA hkv3), hvt1_some]; dsimp only
        rw [nd_bind_assocA, nd_bind_oneSc (fl4DissociateVcpuTcb_eqA (σ := σ3) hcur2 hkv3 hkp0_3 hvt1_some hp0v), nd_bind_assocA]
        exact hrust

/-! ## Section 2: `vcpu_set_tcb_jA` (label 60 `ARMVCPUSetTCB` on `VcpuTopPostA`) -/

/-- Spec decoder for label 60 (`ARMVCPUSetTCB`) matching `fl4ArchDecodeInvocation`. -/
def decodeFl4VcpuSetTcb (v : ObjRef) (extras : List (Cap × CslotPtr)) :
    SEMonad Unit Fl4ArchInvocation := do
  let i ← decodeVcpuSetTcb (.vcpuCap v) extras
  match i with
  | .invokeVCPU (.vcpuSetTCB v' t) => NonDetE.returnOk (.vcpu (.setTcb v' t))
  | i => NonDetE.returnOk (.spec i)

section set_tcb_j
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

private theorem lift_vcpu_setTcb_errA {v : ObjRef} {extras : List (Cap × CslotPtr)}
    {σ : State Unit} {e : SyscallError}
    (h : (decodeVcpuSetTcb (Z := Unit) (.vcpuCap v) extras).run σ = ({(.error e, σ)}, False)) :
    (decodeFl4VcpuSetTcb v extras).run σ = ({(.error e, σ)}, False) := by
  unfold decodeFl4VcpuSetTcb ExceptT.run
  change ((decodeVcpuSetTcb (Z := Unit) (.vcpuCap v) extras).run >>= _) σ = _
  rw [nd_bind_oneSc h]; rfl

private theorem lift_vcpu_setTcb_okA {v t : ObjRef} {extras : List (Cap × CslotPtr)}
    {σ : State Unit}
    (h : (decodeVcpuSetTcb (Z := Unit) (.vcpuCap v) extras).run σ = ({(.ok (.invokeVCPU (.vcpuSetTCB v t)), σ)}, False)) :
    (.ok (.vcpu (.setTcb v t)), σ) ∈ ((decodeFl4VcpuSetTcb v extras).run σ).1 ∧
      ¬ ((decodeFl4VcpuSetTcb v extras).run σ).2 := by
  have heq : (decodeFl4VcpuSetTcb v extras).run σ = ({(.ok (.vcpu (.setTcb v t)), σ)}, False) := by
    unfold decodeFl4VcpuSetTcb ExceptT.run
    change ((decodeVcpuSetTcb (Z := Unit) (.vcpuCap v) extras).run >>= _) σ = _
    rw [nd_bind_oneSc h]; rfl
  rw [heq]; exact ⟨Set.mem_singleton _, not_false⟩

/-- Helper: `VcpuXferStateA` and `VcpuRunPresA` preserved across `TS_RESTART` on `L.curW s`. -/
private theorem vcpuXferStateA_of_restart_setTcbA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb Ub : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {s : S} {a : A} {σ : State Unit} {m : Fl4SpecA64.McState} {vc : U64}
    (C : VcpuDecCtxA (L := L) (ar := ar) AR Z H OS U Ac Pp Tb Ub Lv ia ie s a σ m vc)
    (hCar : CarryA Z (L.mem s) σ)
    (hF : FrameMemRelA Z OS Ub (L.ksb s) (L.mem s) σ.machineState.underlyingMemory)
    (hR : TcbRegsRelA (L.mem s) σ Z.T)
    (hU : UbFootDisjA Z OS Ub)
    (hSc_st : ∀ t ∈ Z.T, ∀ c ∈ Z.C, stA t ≠ wa c 24#u64 ∧ stA t ≠ wa c 72#u64)
    {xct : Tcb} (hkct : σ.kheap σ.curThread = some (.tcb xct))
    (hJ1 : JAtZAX (L := L) AR Z (L.wr s (stA (L.curW s)) sched.TS_RESTART) a
      (stUpdA σ σ.curThread xct .restart) m)
    (hos1 : OSKeep st OS s (L.wr s (stA (L.curW s)) sched.TS_RESTART)) :
    VcpuXferStateA (L := L) AR Z OS Ub m a (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (stUpdA σ σ.curThread xct .restart) ∧
    VcpuRunPresA L Z OS s (L.wr s (stA (L.curW s)) sched.TS_RESTART) σ
      (stUpdA σ σ.curThread xct .restart) := by
  have hcurT : L.curW s ∈ Z.T := C.E.j.1.curT (L.cpu s) C.E.j.1.sch.cpuCs
  have hta : TcbAddr (L.curW s) := hU.tcb_al (L.curW s) hcurT
  have hst_al : Aligned (stA (L.curW s)) := by
    rw [stA_eq]; apply aligned_wa (by unfold Aligned; have := hta.align; omega); decide
  set s2 := L.wr s (stA (L.curW s)) sched.TS_RESTART
  set σ1 := stUpdA σ σ.curThread xct .restart
  have hTr1 : TreeA st OS Z.G.chains Z.G.par s2 := C.hTr.keepO hos1
  have hcap_os : ∀ y ∈ OS, capAtA (L.mem s2) y = capAtA (L.mem s) y := by
    intro y hy; obtain ⟨h0, h8, -, -⟩ := hos1 y hy; unfold capAtA; rw [h0, h8]
  have hTy : TyKeepA σ σ1 :=
    TyKeepA.upd hkct (fun _ _ e => by cases e) (fun _ _ => ⟨xct, rfl⟩)
  have hCar1 : CarryA Z (L.mem s2) σ1 := by
    refine ⟨hCar.1.of_capsA rfl (fun _ h => h) (fun _ h => h) (fun y hy => Or.inl (hcap_os y (C.hsub y hy))),
      hCar.2.of_keepA hTy.1 hTy.2 fun y hy => ?_⟩
    rw [hcap_os y ((C.hTr.lk.members y).1 hy).1]; exact CapFinEqA.refl _
  have hvc_mem : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s2 (wa v o) = L.mem s (wa v o) := fun v hv o ho ho8 =>
    mem_wr_neA hst_al (aligned_wa (C.hV.place.vc_al hv) o ho8)
      (by rw [stA_eq]; exact (C.hV.place.disj_tcb v hv (L.curW s) hcurT o 3328#u64 ho (by decide)).symm)
  have hwa0 : ∀ v : U64, wa v 0#u64 = v := fun v => by
    apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
  have hvc0 : ∀ v ∈ Z.V, L.mem s2 v = L.mem s v := fun v hv => by
    rw [← hwa0 v]; exact hvc_mem v hv 0#u64 (by decide) (by decide)
  have htcb_other : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → o ≠ 3328#u64 →
      L.mem s2 (wa t o) = L.mem s (wa t o) := fun t ht o ho ho8 hne =>
    mem_wr_neA hst_al (aligned_wa (C.hV.place.al_t t ht) o ho8)
      (by rw [stA_eq]; exact field_ne hta (hU.tcb_al t ht) (by decide) ho (fun _ e => hne (UScalar.eq_of_val_eq e.symm)))
  have hrun_mem : ∀ t ∈ Z.T, L.mem s2 (runVcpuA t) = L.mem s (runVcpuA t) := fun t ht => by
    have hreq : runVcpuA t = wa t 3672#u64 := by unfold runVcpuA; rfl
    rw [hreq]; exact htcb_other t ht 3672#u64 (by decide) (by decide) (by decide)
  have hkv_eq : ∀ v ∈ Z.V, ∀ x, σ1.kheap (specPtr v) = some (.archObj (.vcpu x)) →
      σ.kheap (specPtr v) = some (.archObj (.vcpu x)) := fun v hv x hkx => by
    obtain ⟨v0, hkv0, -, -⟩ := C.hV.core.obj v hv
    have hne : specPtr v ≠ σ.curThread := fun h => by rw [h, hkct] at hkv0; cases hkv0
    unfold σ1 stUpdA setObjA at hkx; simpa [Function.update, hne] using hkx
  have hV1 : VcpuRelA (L := L) Z OS Ub s2 σ1 := by
    refine ⟨hJ1.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, C.hV.arch, by rw [L.ksb_wr]; exact C.hV.place⟩
    · intro v hv; rw [hvc_mem v hv 8#u64 (by decide) (by decide)]; exact C.hV.owner v hv
    · intro v hv x hkx; rw [hvc_mem v hv 16#u64 (by decide) (by decide)]; exact C.hV.vppi v hv x (hkv_eq v hv x hkx)
    · intro v hv x hkx; rw [hvc_mem v hv 32#u64 (by decide) (by decide)]; exact C.hV.runOff v hv x (hkv_eq v hv x hkx)
    · intro v hv x hkx; rw [hvc_mem v hv 40#u64 (by decide) (by decide)]; exact C.hV.runOut v hv x (hkv_eq v hv x hkx)
    · intro v hv x hkx i hi
      have hlt : (vcpuRegOffA i).val < 4096 := by rw [vcpuRegOffA_val hi]; omega
      have h8 : (vcpuRegOffA i).val % 8 = 0 := by rw [vcpuRegOffA_val hi]; omega
      rw [vcpuRegWA, hvc_mem v hv (vcpuRegOffA i) hlt h8]; exact C.hV.regs v hv x (hkv_eq v hv x hkx) i hi
    · intro v hv t ht hne; rw [hvc0 v hv] at ht
      obtain ⟨htT, htv⟩ := C.hV.bind_v2t v hv t ht hne
      exact ⟨htT, by rw [htcb_other t htT 3664#u64 (by decide) (by decide) (by decide)]; exact htv⟩
    · intro t ht v hv hne; rw [htcb_other t ht 3664#u64 (by decide) (by decide) (by decide)] at hv
      obtain ⟨hvV, hvt⟩ := C.hV.bind_t2v t ht v hv hne; exact ⟨hvV, by rw [hvc0 v hvV]; exact hvt⟩
    · intro v hv c hc hne; rw [hvc_mem v hv 24#u64 (by decide) (by decide)] at hc
      obtain ⟨hcT, hcv⟩ := C.hV.run_v2c v hv c hc hne; exact ⟨hcT, by rw [hrun_mem c hcT]; exact hcv⟩
    · intro c hc v hv hne; rw [hrun_mem c hc] at hv
      obtain ⟨hvV, hvc'⟩ := C.hV.run_c2v c hc v hv hne
      exact ⟨hvV, by rw [hvc_mem v hvV 24#u64 (by decide) (by decide)]; exact hvc'⟩
    · intro c hc hne; rw [hrun_mem c hc] at hne
      have hnc : c ≠ L.curW s := fun h => by subst h; exact hne C.hCurNoRun
      rw [mem_wr_neA hst_al (by rw [stA_eq]; exact aligned_wa (C.hV.place.al_t c hc) 3328#u64 (by decide))
        (by rw [stA_eq, stA_eq]; exact field_ne hta (hU.tcb_al c hc) (by decide) (by decide) (fun e _ => hnc e.symm))]
      exact C.hV.run_state c hc hne
    · intro t ht hne; rw [htcb_other t ht 3664#u64 (by decide) (by decide) (by decide)] at hne
      rw [hrun_mem t ht]; exact C.hV.bind_run_disj t ht hne
    · intro c hc
      have hal_idle : Aligned (L.nodeAt s c layout.node.IDLE_THREAD) :=
        C.hfa _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
      have hne_idle : L.nodeAt s c layout.node.IDLE_THREAD ≠ stA (L.curW s) := by
        rw [stA_eq]; exact node_ne_field (C.E.sq.nodes c hc) (by simp [layout.node.IDLE_THREAD]) C.E.sq.curT hta (by decide)
      rw [nodeAt_wrA, mem_wr_neA hst_al hal_idle hne_idle.symm]
      exact ⟨(htcb_other _ (C.hIdleT c hc) 3664#u64 (by decide) (by decide) (by decide)).trans (C.hV.idle_no_vcpu c hc).1,
             (hrun_mem _ (C.hIdleT c hc)).trans (C.hV.idle_no_vcpu c hc).2⟩
    · intro v hv hor
      have hor0 : L.mem s v ≠ 0#u64 ∨ L.mem s (wa v 24#u64) ≠ 0#u64 := by
        rcases hor with h | h
        · rw [hvc0 v hv] at h; exact Or.inl h
        · rw [hvc_mem v hv 24#u64 (by decide) (by decide)] at h; exact Or.inr h
      obtain ⟨y, hy, hcap⟩ := C.hV.live v hv hor0
      exact ⟨y, hy, by rw [hcap_os y hy]; exact hcap⟩
  have hF1 : FrameMemRelA Z OS Ub (L.ksb s2) (L.mem s2) σ1.machineState.underlyingMemory := by
    refine ⟨hF.aligned, ?_, ?_, hF.disj_os, hF.disj_slots, hF.disj_tcb, hF.disj_sc, by rw [L.ksb_wr]; exact hF.disj_ks⟩
    · intro q hq
      have hne : stA (L.curW s) ≠ q := fun e => hF.disj_tcb q hq (L.curW s) hcurT 3328#u64 (by decide) (by rw [← stA_eq]; exact e.symm)
      rw [mem_wr_neA hst_al (hF.aligned q hq) hne]; exact hF.agree q hq
    · intro y hy p sz r m_f d asid va hc; rw [hcap_os y hy] at hc; exact hF.frames y hy p sz r m_f d asid va hc
  have hR1 : TcbRegsRelA (L.mem s2) σ1 Z.T := by
    intro t ht xt hkt r
    obtain ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA t r; have hlt := regIdxA_lt r
    have hta_t := hU.tcb_al t ht
    have hal_r : Aligned (Endp.regA t (regIdxA r)) := by
      rw [hreg_eq]; exact aligned_wa (by unfold Aligned; have := hta_t.align; omega) _ (by omega)
    have h3328 : (3328#u64 : U64).val = 3328 := rfl
    rw [mem_wr_neA hst_al hal_r (by rw [stA_eq, hreg_eq]; exact field_ne hta hta_t (by decide) (by omega) (fun _ => by omega))]
    by_cases et : specPtr t = σ.curThread
    · unfold σ1 stUpdA setObjA at hkt; rw [et] at hkt; simp [Function.update] at hkt; subst hkt
      exact hR t ht xct (et ▸ hkct) r
    · unfold σ1 stUpdA setObjA at hkt; simp [Function.update, et] at hkt; exact hR t ht xt hkt r
  have hpres : VcpuRunPresA L Z OS s s2 σ σ1 := by
    refine ⟨hos1, ?_, ?_, ?_, fun q hq => inUserFrame_updKScA hkct (fun _ h => by cases h) hq,
      fun u hu hne => by rwa [hrun_mem u hu] at hne⟩
    · intro t ht
      exact ⟨by unfold inqA; exact htcb_other t ht 3592#u64 (by decide) (by decide) (by decide),
             by unfold scA; exact htcb_other t ht 3464#u64 (by decide) (by decide) (by decide)⟩
    · intro c hc
      have hma_al : Aligned (maxA c) := by rw [maxA_eqA]; exact C.hfa _ (.nslot _ (.sc2 c hc))
      exact mem_wr_neA hst_al hma_al (by rw [maxA_eqA]; exact (hSc_st (L.curW s) hcurT c hc).2)
    · intro c hc
      have hal_idle : Aligned (L.nodeAt s c layout.node.IDLE_THREAD) :=
        C.hfa _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
      have hne_idle : L.nodeAt s c layout.node.IDLE_THREAD ≠ stA (L.curW s) := by
        rw [stA_eq]; exact node_ne_field (C.E.sq.nodes c hc) (by simp [layout.node.IDLE_THREAD]) C.E.sq.curT hta (by decide)
      rw [nodeAt_wrA, mem_wr_neA hst_al hal_idle hne_idle.symm]
  exact ⟨⟨hJ1, hTr1, hCar1, hV1, hF1, hR1⟩, hpres⟩

/-- Helper: lift `hUbUser`, `hBufNotS2`, `hRunSched` across `VcpuRunPresA`. -/
private theorem pres_lift_setTcbA {AR : A → HwRootA → Prop} {Z : XSetsA} {OS Ub : Set U64}
    {m : Fl4SpecA64.McState} {a a' : A} {s s' : S} {σ σ' : State Unit} {hw' : HwRootA}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (X' : VcpuXferStateA (L := L) AR { Z with hw := hw' } OS Ub m a' s' σ')
    (hcpu' : L.cpu s' = L.cpu s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hpres : VcpuRunPresA L Z OS s s' σ σ')
    (hUbUser : ∀ q ∈ Ub, inUserFrame (specPtr q) σ)
    (hBufNotS2 : ∀ u ∈ Z.T, ∀ p sz r d mp asid va,
      capAtA (L.mem s) (sbWordA u) ≠ .Frame p sz r d mp true asid va)
    (hRunSched : ∀ u ∈ Z.T, L.mem s (runVcpuA u) ≠ 0#u64 →
      L.mem s (scA u) ≠ 0#u64 ∧ L.rmax s (L.mem s (scA u)) ≠ 0#u64 ∧
      (L.mem s (inqA u) &&& sched.Q_RELEASE) = 0#u64 ∧
      specPtr u ∉ σ.releaseQueue ∧
      Aligned (maxA (L.mem s (scA u))) ∧ stA u ≠ maxA (L.mem s (scA u))) :
    (∀ q ∈ Ub, inUserFrame (specPtr q) σ') ∧
    (∀ u ∈ Z.T, ∀ p sz r d mp asid va,
      capAtA (L.mem s') (sbWordA u) ≠ .Frame p sz r d mp true asid va) ∧
    (∀ u ∈ Z.T, L.mem s' (runVcpuA u) ≠ 0#u64 →
      L.mem s' (scA u) ≠ 0#u64 ∧ L.rmax s' (L.mem s' (scA u)) ≠ 0#u64 ∧
      (L.mem s' (inqA u) &&& sched.Q_RELEASE) = 0#u64 ∧
      specPtr u ∉ σ'.releaseQueue ∧
      Aligned (maxA (L.mem s' (scA u))) ∧ stA u ≠ maxA (L.mem s' (scA u))) := by
  refine ⟨fun q hq => hpres.user_frame _ (hUbUser q hq), ?_, ?_⟩
  · intro u hu p sz r d mp asid va
    have hth_u : Z.th u = some .tcb := (X.j.1.thT u).2 hu
    have hos_u : sbWordA u ∈ OS := hsub _ ⟨u, Or.inr ⟨hth_u, 2, by decide, (bufSlot_eqA u).symm⟩⟩
    obtain ⟨h0, h8, -, -⟩ := hpres.os (sbWordA u) hos_u
    have hcap : capAtA (L.mem s') (sbWordA u) = capAtA (L.mem s) (sbWordA u) := by unfold capAtA; rw [h0, h8]
    rw [hcap]; exact hBufNotS2 u hu p sz r d mp asid va
  · intro u hu hrv'
    obtain ⟨hsc0, hrm0, hiq0, hnr0, hma0, hmx0⟩ := hRunSched u hu (hpres.run_mon u hu hrv')
    obtain ⟨hiq_eq, hsc_eq⟩ := hpres.tcb_meta u hu
    have hscC : L.mem s (scA u) ∈ Z.C := X.j.1.rest.scMem u hu hsc0
    refine ⟨by rw [hsc_eq]; exact hsc0,
      by unfold LawfulStore.rmax at hrm0 ⊢; rw [hsc_eq, hpres.sc_max _ hscC]; exact hrm0,
      by rw [hiq_eq]; exact hiq0,
      by rw [X'.j.1.rest.rel, hcpu', ← X.j.1.rest.rel]; exact hnr0,
      by rw [hsc_eq]; exact hma0,
      by rw [hsc_eq]; exact hmx0⟩

set_option maxHeartbeats 800000 in
/-- **Label 60 (`ARMVCPUSetTCB`) refinement on `VcpuTopPostA`**:
`vcpu.decode_set_tcb` refines `decodeFl4VcpuSetTcb` + `fl4PerformVcpuInv (.setTcb)` for both
`t = cur_thread` and `t ≠ cur_thread`, updating `Z.hw` via `VcpuVmRootA`. -/
theorem vcpu_set_tcb_jA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb Ub : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {s : S} {a : A} {σ : State Unit} {m : Fl4SpecA64.McState} {vc : U64}
    (C : VcpuDecCtxA (L := L) (ar := ar) AR Z H OS U Ac Pp Tb Ub Lv ia ie s a σ m vc)
    (hCar : CarryA Z (L.mem s) σ)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR) (hAR : AR a Z.hw)
    (hF : FrameMemRelA Z OS Ub (L.ksb s) (L.mem s) σ.machineState.underlyingMemory)
    (hR : TcbRegsRelA (L.mem s) σ Z.T)
    (hU : UbFootDisjA Z OS Ub) (hLD : TcbLinkDisjA Z (L.ksb s))
    (hUbUser : ∀ q ∈ Ub, inUserFrame (specPtr q) σ)
    (hksTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ o : U64, o.val < ksSizeA → wa t K ≠ wa (L.ksb s) o)
    (hSlotTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ y, SlotWA Z.th y → wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    (hOS_tcb : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) → ∀ y ∈ OS,
      wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    (hStall : ∀ t ∈ Z.T, ∀ s' a', smp.remote_tcb_stall st ar s' a' t = ok (s', a'))
    (hBufNotS2 : ∀ t ∈ Z.T, ∀ p sz r d mp asid va,
      capAtA (L.mem s) (sbWordA t) ≠ .Frame p sz r d mp true asid va)
    (hRunSched : ∀ t ∈ Z.T, L.mem s (runVcpuA t) ≠ 0#u64 →
      L.mem s (scA t) ≠ 0#u64 ∧ L.rmax s (L.mem s (scA t)) ≠ 0#u64 ∧
      (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 ∧
      specPtr t ∉ σ.releaseQueue ∧
      Aligned (maxA (L.mem s (scA t))) ∧ stA t ≠ maxA (L.mem s (scA t)))
    (hSlotSt : ∀ t ∈ Z.T, ∀ y, SlotWA Z.th y → stA t ≠ y ∧ stA t ≠ wa y 8#u64 ∧ stA t ≠ wa y 16#u64 ∧ stA t ≠ wa y 24#u64)
    (hOS_st : ∀ t ∈ Z.T, ∀ y ∈ OS, stA t ≠ y ∧ stA t ≠ wa y 8#u64 ∧ stA t ≠ wa y 16#u64 ∧ stA t ≠ wa y 24#u64)
    (hKs_st : ∀ t ∈ Z.T, ∀ o : U64, o.val < ksSizeA → stA t ≠ wa (L.ksb s) o)
    (hSc_st : ∀ t ∈ Z.T, ∀ c ∈ Z.C, stA t ≠ wa c 24#u64 ∧ stA t ≠ wa c 72#u64)
    (hVs_st : ∀ t ∈ Z.T, ¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) (stA t))
    (hExt_st : ∀ t ∈ Z.T, ¬ ExtFootE Z.X Z.Y Z.T2 (stA t))
    (hvc_cap : ∃ y ∈ OS, capAtA (L.mem s) y = .Vcpu vc)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (Pl : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    {ex : Array obj.Slot 3#usize}
    {extras : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)}
    (hEx : ExtraOKA Z.th (L.mem s) ex extras)
    (hExSlot : extras ≠ [] → exAtA ex 0 ≠ 0#u64 ∧ exAtA ex 0 ∈ OS)
    (hExTcb : ∀ ptr, capAtA (L.mem s) (exAtA ex 0) = .Thread ptr →
      ptr ∈ Z.T ∧ ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ≠ ptr)
    (call : Bool) :
    vcpu.decode_set_tcb st ar s a vc ex ⦃ res =>
      VcpuTopPostA (L := L) AR Z OS m call σ
        ((decodeFl4VcpuSetTcb (specPtr vc) extras).run σ) s res ⦄ := by
  unfold vcpu.decode_set_tcb
  refine WP.spec_bind (Array.index_usize_spec ex 0#usize (by change 0 < ex.val.length; rw [ex.property]; decide)) ?_
  rintro s0 hs0_eq
  have hs0_at : s0 = exAtA ex 0 := by simpa [exAtA] using hs0_eq
  have hnull_ok : obj.Slot.is_null s0 = ok (decide (s0 = 0#u64)) := by unfold obj.Slot.is_null; rfl
  rw [hnull_ok, bind_ok]
  cases hex_eq : extras with
  | nil =>
    have h0 : s0 = 0#u64 := by rw [hs0_at]; exact hEx.2.2 0 (by simp [hex_eq]) (by decide)
    rw [if_pos (by simp [h0])]
    unfold error.truncated; rw [bind_ok, WP.spec_ok]
    exact ⟨rfl, hAR, .truncatedMessage, lift_vcpu_setTcb_errA rfl, Or.inl trivial⟩
  | cons ep rest_ex =>
    obtain ⟨hnz0, -⟩ := hExSlot (by simp [hex_eq])
    have hne0 : s0 ≠ 0#u64 := hs0_at ▸ hnz0
    rw [if_neg (by simp [hne0])]
    have hcap_ok : obj.Slot.cap st s0 s = ok (capAtA (L.mem s) s0) := by
      rw [Fl4ProofsA64.P1.W7.R.ST.capA_eq, ← capAtA_eq]
    rw [hcap_ok, bind_ok]
    obtain ⟨ps, hps, -, -, hcapRel⟩ := hEx.2.1 0 (by simp [hex_eq])
    rw [← hs0_at] at hcapRel
    simp only [hex_eq, List.getElem_cons_zero] at hcapRel
    have hIll : (∀ t, ep.1 ≠ .threadCap t) →
        (do let r ← error.illegal Unit; ok (r, s, a)) ⦃ res =>
          VcpuTopPostA (L := L) AR Z OS m call σ
            ((decodeFl4VcpuSetTcb (specPtr vc) (ep :: rest_ex)).run σ) s res ⦄ := by
      intro hnt
      unfold error.illegal; rw [bind_ok, WP.spec_ok]
      have hd : (decodeVcpuSetTcb (Z := Unit) (.vcpuCap (specPtr vc)) (ep :: rest_ex)).run σ =
          ({(.error .illegalOperation, σ)}, False) := by
        rcases ep with ⟨ep1, ep2⟩
        unfold decodeVcpuSetTcb
        cases hep : ep1 with
        | threadCap t => exact absurd hep (hnt t)
        | _ => rfl
      exact ⟨rfl, hAR, .illegalOperation, lift_vcpu_setTcb_errA hd, Or.inl trivial⟩
    rcases hcapRel with ⟨hwf, habs⟩
    cases hc_eq : capAtA (L.mem s) s0 with
    | Thread ptr =>
      dsimp only
      rw [hc_eq] at habs
      have hep1 : ep.1 = .threadCap (specPtr ptr) := by rw [← habs]; rfl
      obtain ⟨hptrT, hptrNotIdle⟩ := hExTcb ptr (hs0_at ▸ hc_eq)
      have hct_ok : sched.cur_thread st s = ok (L.curW s) := eq_of_spec_fd (sched.cur_thread.spec s)
      rw [hct_ok, bind_ok]
      have hcurT : L.curW s ∈ Z.T := C.E.j.1.curT (L.cpu s) C.E.j.1.sch.cpuCs
      have hvc_st : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64 := fun v hv => by
        have hwa0 : wa v 0#u64 = v := by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
        rw [stA_eq]
        exact ⟨by rw [← hwa0]; exact (C.hV.place.disj_tcb v hv _ hcurT 0#u64 3328#u64 (by decide) (by decide)).symm,
               (C.hV.place.disj_tcb v hv _ hcurT 24#u64 3328#u64 (by decide) (by decide)).symm⟩
      have hCs128 : ∀ c ∈ Z.Cs, c.val < 128 := by
        obtain ⟨n, -, hn128, hcn⟩ := C.E.j.1.csN; intro c hc; have := (hcn c).1 hc; omega
      obtain ⟨xct, hkct, hst_ok, hst_spec, E1, -, hos1, -, -⟩ := C.E.restartA Pl Y hrun hcur hvs hvc_st
      rw [hst_ok, bind_ok]
      set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART
      set σ1 := stUpdA σ σ.curThread xct .restart
      have hJ1 : JAtZAX (L := L) AR Z s1 a σ1 m := ⟨{ E1.j.1 with ar := hAR }, E1.j.2⟩
      obtain ⟨X1, hpres1⟩ := vcpuXferStateA_of_restart_setTcbA C hCar hF hR hU hSc_st hkct hJ1 hos1
      have hksb1 : L.ksb s1 = L.ksb s := L.ksb_wr _ _ _
      have hcpu1 : L.cpu s1 = L.cpu s := L.cpu_wr _ _ _
      have hfa1 : ∀ q, FootA (L := L) Z s1 q → Aligned q :=
        fun q hq => C.hfa q (footA_of_ksb_cpuA hksb1 hcpu1 hq)
      have hcpu1_128 : (L.cpu s1).val < 128 := by rw [hcpu1]; exact hCs128 _ C.E.j.1.sch.cpuCs
      have hX0 : VcpuXferStateA (L := L) AR Z OS Ub m a s σ :=
        ⟨⟨{ C.E.j.1 with ar := hAR }, C.E.j.2⟩, C.hTr, hCar, C.hV, hF, hR⟩
      obtain ⟨hUbUser1, hBufNotS2_1, hRunSched1⟩ :=
        pres_lift_setTcbA hX0 (hw' := Z.hw) X1 hcpu1 C.hsub hpres1 hUbUser hBufNotS2 hRunSched
      have hU_hw : ∀ hw', UbFootDisjA { Z with hw := hw' } OS Ub := fun _ =>
        ⟨hU.al_os, hU.disj_slotW, hU.disj_vs, hU.disj_ext, hU.tcb_al, hU.tcb_offVs, hU.tcb_offExt,
         hU.tcb_offOs, hU.tcb_offKs, hU.tcb_offSc⟩
      have hLD_hw : ∀ hw' s', L.ksb s' = L.ksb s → TcbLinkDisjA { Z with hw := hw' } (L.ksb s') := fun _ _ hk => by
        rw [hk]; exact ⟨hLD.offSlot, hLD.offKs, hLD.offSc, hLD.offVs, hLD.offExt⟩
      have hfa_hw : ∀ hw' s', L.ksb s' = L.ksb s → L.cpu s' = L.cpu s →
          ∀ q, FootA (L := L) { Z with hw := hw' } s' q → Aligned q := fun _ s' hk hc q hq => by
        have hq' : FootA (L := L) Z s' q := by
          match hq with
          | .slot y _ hy hw => exact .slot y q hy hw
          | .nslot _ hn =>
            refine .nslot q ?_
            match hn with
            | .node c _ hc ho => exact .node c q hc ho
            | .cur _ ho => exact .cur q ho
            | .tcb t _ ht ho => exact .tcb t q ht ho
            | .sc c hc => exact .sc c hc
            | .vcpu v _ hv ho => exact .vcpu v q hv ho
            | .irq i hi => exact .irq i hi
            | .cur2 _ ho => exact .cur2 q ho
            | .glob _ ho => exact .glob q ho
            | .tcb2 t _ ht ho => exact .tcb2 t q ht ho
            | .sc2 c hc => exact .sc2 c hc
            | .vs _ hv => exact .vs q hv
            | .ext _ he => exact .ext q he
        exact C.hfa q (footA_of_ksb_cpuA hk hc hq')
      -- Step 1: `vcpu.unbind s1 a vc`
      refine WP.spec_bind (unbind_refinesA X1 hP hAK hVR hU (by rw [hksb1]; exact hLD)
        hUbUser1 hCs128 hcpu1_128 C.hExt C.hSw hfa1 C.hsub (fun c hc => X1.j.1.idleT c hc)
        (by rw [hksb1]; exact hksTcb) hSlotTcb hOS_tcb C.hvc hStall hBufNotS2_1 hRunSched1
        hSlotSt hOS_st (by rw [hksb1]; exact hKs_st) hSc_st (by rw [hksb1]; exact hVs_st) hExt_st) ?_
      rintro ⟨s2, a1⟩ ⟨hw1, σ2, hsp_ub1, X2, hksb2', hcpu2', hvc0_2, -, -, -, hpres2⟩
      have hksb2 : L.ksb s2 = L.ksb s := hksb2'.trans hksb1
      have hcpu2 : L.cpu s2 = L.cpu s := hcpu2'.trans hcpu1
      have hpres12 : VcpuRunPresA L Z OS s s2 σ σ2 := hpres1.trans hpres2
      obtain ⟨hUbUser2, hBufNotS2_2, hRunSched2⟩ :=
        pres_lift_setTcbA hX0 X2 hcpu2 C.hsub hpres12 hUbUser hBufNotS2 hRunSched
      -- Step 2: `old_v ← vcpu.bound s2 ptr; if old_v ≠ 0 then vcpu.unbind s2 a1 old_v else ok (s2, a1)`
      show (Std.bind (vcpu.bound st s2 ptr) _) ⦃ _ ⦄
      have hbound_ok : vcpu.bound st s2 ptr = ok (L.mem s2 (wa ptr 3664#u64)) := by
        unfold vcpu.bound; rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec, bind_ok, lift_ok, bind_ok, L.read_eq]
      rw [hbound_ok, bind_ok]
      obtain ⟨xt2, hkt2, htv2_spec, -⟩ := X2.vcpu.core.tcb ptr hptrT
      refine WP.spec_bind (Pₘ := fun r2 =>
        ∃ hw2 σ3,
          (do let oldV ← archThreadGet (Z := Unit) ArchTcb.tcbVcpu (specPtr ptr)
              match oldV with | some ov => fl4VcpuUnbindExt ov | none => pure ()) σ2 = ({((), σ3)}, False) ∧
          VcpuXferStateA (L := L) AR { Z with hw := hw2 } OS Ub m r2.2 r2.1 σ3 ∧
          L.ksb r2.1 = L.ksb s ∧ L.cpu r2.1 = L.cpu s ∧
          L.mem r2.1 vc = 0#u64 ∧ L.mem r2.1 (wa ptr 3664#u64) = 0#u64 ∧
          VcpuRunPresA L Z OS s r2.1 σ σ3) ?_ ?_
      · by_cases hov_nz : (L.mem s2 (wa ptr 3664#u64) != 0#u64) = true
        · have hov_ne0 : L.mem s2 (wa ptr 3664#u64) ≠ 0#u64 := fun e => by rw [e] at hov_nz; exact absurd hov_nz (by decide)
          rw [if_pos hov_nz]
          set ov := L.mem s2 (wa ptr 3664#u64)
          obtain ⟨hovV, hov_back⟩ := X2.vcpu.bind_t2v ptr hptrT ov rfl hov_ne0
          have hov_ne_vc : ov ≠ vc := fun e => by
            subst e; rw [hvc0_2] at hov_back; exact (hU.tcb_al ptr hptrT).ne0 (congrArg UScalar.val hov_back.symm)
          have hsome_ov : xt2.tcbArch.tcbVcpu = some (specPtr ov) := by rw [htv2_spec]; unfold optRefA; rw [if_neg hov_ne0]
          refine WP.spec_mono (unbind_refinesA X2 hP hAK hVR (hU_hw hw1) (hLD_hw hw1 s2 hksb2)
            hUbUser2 hCs128 (by rw [hcpu2]; exact hCs128 _ C.E.j.1.sch.cpuCs)
            C.hExt C.hSw (hfa_hw hw1 s2 hksb2 hcpu2) C.hsub (fun c hc => X2.j.1.idleT c hc)
            (by rw [hksb2]; exact hksTcb) hSlotTcb hOS_tcb hovV hStall hBufNotS2_2 hRunSched2
            hSlotSt hOS_st (by rw [hksb2]; exact hKs_st) hSc_st (by rw [hksb2]; exact hVs_st) hExt_st) ?_
          rintro ⟨s3, a2⟩ ⟨hw2, σ3, hsp_ub2, X3, hksb3', hcpu3', -, -, hv_other3, htv_clr3, hpres3⟩
          have hvc0_3 : L.mem s3 vc = 0#u64 := (hv_other3 vc C.hvc hov_ne_vc.symm).trans hvc0_2
          have htv0_3 : L.mem s3 (wa ptr 3664#u64) = 0#u64 := by
            have h := htv_clr3 (by rw [hov_back]; exact fun e => (hU.tcb_al ptr hptrT).ne0 (congrArg UScalar.val e))
            rwa [hov_back] at h
          refine ⟨hw2, σ3, ?_, X3, hksb3'.trans hksb2, hcpu3'.trans hcpu2, hvc0_3, htv0_3,
            hpres12.trans ⟨hpres3.os, hpres3.tcb_meta, hpres3.sc_max, hpres3.idle, hpres3.user_frame, hpres3.run_mon⟩⟩
          rw [nd_bind_oneSc (archThreadGet_eqA _ hkt2), hsome_ov]; exact hsp_ub2
        · have hov_eq0 : L.mem s2 (wa ptr 3664#u64) = 0#u64 := by by_contra hne; exact hov_nz (bne_iff_ne.2 hne)
          rw [if_neg hov_nz, WP.spec_ok]
          have hnone_ov : xt2.tcbArch.tcbVcpu = none := by rw [htv2_spec, hov_eq0]; rfl
          refine ⟨hw1, σ2, ?_, X2, hksb2, hcpu2, hvc0_2, hov_eq0, hpres12⟩
          rw [nd_bind_oneSc (archThreadGet_eqA _ hkt2), hnone_ov]; rfl
      -- Step 3: `remote_tcb_stall`, optional `complete_run` / `cancel_run`, `assoc_bind`, optional `set_vm_root`
      rintro ⟨s3, a2⟩ ⟨hw2, σ3, hsp_ov, X3, hksb3, hcpu3, hvc0_3, htv0_3, hpres13⟩
      show (Std.bind (smp.remote_tcb_stall st ar s3 a2 ptr) _) ⦃ _ ⦄
      rw [hStall ptr hptrT s3 a2, bind_ok]
      show (Std.bind layout.tcb.RUN_VCPU _) ⦃ _ ⦄
      have hrun_eq : wa ptr 3672#u64 = runVcpuA ptr := by unfold runVcpuA; rfl
      rw [layout_tcb_run_vcpu_eqA, bind_ok, lift_ok, bind_ok, hrun_eq, L.read_eq, bind_ok]
      obtain ⟨hUbUser3, hBufNotS2_3, hRunSched3⟩ :=
        pres_lift_setTcbA hX0 X3 hcpu3 C.hsub hpres13 hUbUser hBufNotS2 hRunSched
      obtain ⟨xt3, hkt3, -, hrv3_spec⟩ := X3.vcpu.core.tcb ptr hptrT
      refine WP.spec_bind (Pₘ := fun r3 =>
        ∃ hw3 σ4,
          (do let rv ← getRunVcpu (Z := Unit) (specPtr ptr)
              NonDet.when (rv ≠ none) do
                let st ← getThreadState (specPtr ptr)
                if st = ThreadState.ext .runningVM then fl4CompleteRun (specPtr ptr) .interrupt 0 0 0 else fl4CancelRun (specPtr ptr)) σ3 =
            ({((), σ4)}, False) ∧
          VcpuXferStateA (L := L) AR { Z with hw := hw3 } OS Ub m r3.2 r3.1 σ4 ∧
          L.ksb r3.1 = L.ksb s ∧ L.cpu r3.1 = L.cpu s ∧
          L.mem r3.1 vc = 0#u64 ∧ L.mem r3.1 (wa ptr 3664#u64) = 0#u64 ∧
          L.mem r3.1 (runVcpuA ptr) = 0#u64 ∧
          VcpuRunPresA L Z OS s r3.1 σ σ4) ?_ ?_
      · by_cases hrv_nz : (L.mem s3 (runVcpuA ptr) != 0#u64) = true
        · have hrv_ne0 : L.mem s3 (runVcpuA ptr) ≠ 0#u64 := fun e => by rw [e] at hrv_nz; exact absurd hrv_nz (by decide)
          rw [if_pos hrv_nz]
          have hst_ok3 : obj.Tcb.state st ptr s3 = ok (L.mem s3 (stA ptr)) := by
            unfold obj.Tcb.state stA; rw [lift_ok, bind_ok, L.read_eq]
          rw [hst_ok3, bind_ok]
          have hst_vm : L.mem s3 (stA ptr) = sched.TS_RUNNING_VM := X3.vcpu.run_state ptr hptrT hrv_ne0
          rw [if_pos hst_vm]
          have hxt3_vm : xt3.tcbState = .ext .runningVM := by
            obtain ⟨xt0', hkt0', hst_rel, _⟩ := X3.j.1.sch.tcb ptr hptrT
            have hx_eq : xt0' = xt3 := KernelObject.tcb.inj (Option.some.inj (hkt0'.symm.trans hkt3))
            rw [hx_eq, hst_vm] at hst_rel
            cases hst_x : xt3.tcbState with
            | ext e => cases e <;> simp [hst_x, tsCodeA] at hst_rel ⊢
            | _ => simp [hst_x, tsCodeA] at hst_rel
          have hint_bv : fl4_abi.consts.vcpu_run_stop.INTERRUPT.bv = RunStop.interrupt.word := by
            unfold fl4_abi.consts.vcpu_run_stop.INTERRUPT RunStop.word; rfl
          refine WP.spec_mono (complete_run_refinesA X3 hP hAK hVR (hU_hw hw2) (hLD_hw hw2 s3 hksb3)
            hUbUser3 hCs128 (by rw [hcpu3]; exact hCs128 _ C.E.j.1.sch.cpuCs)
            C.hExt C.hSw (hfa_hw hw2 s3 hksb3 hcpu3) C.hsub (fun c hc => X3.j.1.idleT c hc)
            (by rw [hksb3]; exact hksTcb) hSlotTcb hOS_tcb hptrT (hBufNotS2_3 ptr hptrT)
            (hRunSched3 ptr hptrT) (hRunSched3 ptr hptrT hrv_ne0).2.2.2.1
            (hSlotSt ptr hptrT) (hOS_st ptr hptrT) (by rw [hksb3]; exact hKs_st ptr hptrT)
            (hSc_st ptr hptrT) (by rw [hksb3]; exact hVs_st ptr hptrT) (hExt_st ptr hptrT)
            hint_bv 0#u64 0#u64 0#u64) ?_
          rintro ⟨s4, a3⟩ ⟨hw3, σ4, hsp_cr, X4, hksb4', hcpu4', hrv0_4, -, hv_pres4, htv_pres4, hpres4⟩
          refine ⟨hw3, σ4, ?_, X4, hksb4'.trans hksb3, hcpu4'.trans hcpu3,
            (hv_pres4 vc C.hvc).trans hvc0_3, (htv_pres4 ptr hptrT).trans htv0_3, hrv0_4,
            hpres13.trans ⟨hpres4.os, hpres4.tcb_meta, hpres4.sc_max, hpres4.idle, hpres4.user_frame, hpres4.run_mon⟩⟩
          have hsome_rv : xt3.tcbExt.tcbRunVcpu = some (specPtr (L.mem s3 (runVcpuA ptr))) := by
            rw [hrv3_spec]; unfold optRefA; rw [if_neg hrv_ne0]
          rw [nd_bind_oneSc (getRunVcpu_eqA hkt3), hsome_rv, nd_when_trueA (by simp)]
          unfold getThreadState
          rw [nd_bind_oneSc (threadGet_eqSc _ hkt3), if_pos hxt3_vm]; exact hsp_cr
        · have hrv_eq0 : L.mem s3 (runVcpuA ptr) = 0#u64 := by by_contra hne; exact hrv_nz (bne_iff_ne.2 hne)
          rw [if_neg hrv_nz, WP.spec_ok]
          have hnone_rv : xt3.tcbExt.tcbRunVcpu = none := by rw [hrv3_spec, hrv_eq0]; rfl
          refine ⟨hw2, σ3, ?_, X3, hksb3, hcpu3, hvc0_3, htv0_3, hrv_eq0, hpres13⟩
          rw [nd_bind_oneSc (getRunVcpu_eqA hkt3), hnone_rv, nd_when_falseA (by simp)]; rfl
      -- Step 4: write `vc.TCB := ptr` and `ptr.VCPU := vc`, optional `set_vm_root`
      rintro ⟨s4, a3⟩ ⟨hw3, σ4, hsp_rv, X4, hksb4, hcpu4, hvc0_4, htv0_4, hrv0_4, hpres14⟩
      show (Std.bind (lift (wa vc vcpu.TCB)) _) ⦃ _ ⦄
      have htcb_const : vcpu.TCB = 0#u64 := by unfold vcpu.TCB; rfl
      have hwa0 : wa vc 0#u64 = vc := by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
      rw [htcb_const, lift_ok, bind_ok, hwa0, L.write_eq, bind_ok]
      have hset_b : vcpu.set_bound st (L.wr s4 vc ptr) ptr vc =
          ok (L.wr (L.wr s4 vc ptr) (wa ptr 3664#u64) vc) := by
        unfold vcpu.set_bound; rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec, bind_ok, lift_ok, bind_ok, L.write_eq]
      rw [hset_b, bind_ok]
      obtain ⟨v4, hkv4, -, -⟩ := X4.vcpu.core.obj vc C.hvc
      obtain ⟨xt4, hkt4, -, -⟩ := X4.vcpu.core.tcb ptr hptrT
      have hvc_cap4 : ∃ y ∈ OS, capAtA (L.mem s4) y = .Vcpu vc := by
        obtain ⟨y, hy, hcap⟩ := hvc_cap
        obtain ⟨h0, h8, -, -⟩ := hpres14.os y hy
        exact ⟨y, hy, by unfold capAtA; rw [h0, h8]; exact hcap⟩
      have hptr_not_idle4 : ∀ c ∈ Z.Cs, L.mem s4 (L.nodeAt s4 c layout.node.IDLE_THREAD) ≠ ptr := fun c hc => by
        rw [hpres14.idle c hc]; exact hptrNotIdle c hc
      have X5 := X4.assoc_bind (hU_hw hw3) (hLD_hw hw3 s4 hksb4) hCs128
        (by rw [hcpu4]; exact hCs128 _ C.E.j.1.sch.cpuCs)
        C.hExt C.hSw (hfa_hw hw3 s4 hksb4 hcpu4) C.hsub (fun c hc => X4.j.1.idleT c hc)
        hOS_tcb C.hvc hptrT (X4.vcpu.place.al vc C.hvc).1 (fun e => (hU.tcb_al ptr hptrT).ne0 (congrArg UScalar.val e))
        hvc0_4 htv0_4 hrv0_4 hptr_not_idle4 hvc_cap4 hkv4 hkt4
      set s5 := L.wr (L.wr s4 vc ptr) (wa ptr 3664#u64) vc
      set σ5 := updKSc (updKSc σ4 (specPtr ptr) (.tcb { xt4 with tcbArch := { xt4.tcbArch with tcbVcpu := some (specPtr vc) } }))
        (specPtr vc) (.archObj (.vcpu { v4 with vcpuTcb := some (specPtr ptr) }))
      -- Combine spec steps into `fl4VcpuSetTcbRustOrder` and convert to `fl4PerformVcpuInv (.setTcb)`
      have hrust : fl4VcpuSetTcbRustOrder (specPtr vc) (specPtr ptr) σ1 = ({([], σ5)}, False) := by
        unfold fl4VcpuSetTcbRustOrder
        rw [nd_bind_oneSc hsp_ub1]
        rw [nd_bind_oneSc (archThreadGet_eqA _ hkt2)] at hsp_ov ⊢
        dsimp only at hsp_ov ⊢
        have htail_rv : (do
            let rv ← getRunVcpu (Z := Unit) (specPtr ptr)
            NonDet.when (rv ≠ none) do
              let st ← getThreadState (specPtr ptr)
              if st = ThreadState.ext .runningVM then fl4CompleteRun (specPtr ptr) .interrupt 0 0 0 else fl4CancelRun (specPtr ptr)
            archThreadSet (fun atcb => { atcb with tcbVcpu := some (specPtr vc) }) (specPtr ptr)
            vcpuUpdate (specPtr vc) fun v => { v with vcpuTcb := some (specPtr ptr) }
            return ([] : List Data)) σ3 = ({(([] : List Data), σ5)}, False) := by
          rw [nd_bind_oneSc (getRunVcpu_eqA hkt3)] at hsp_rv ⊢
          rw [nd_bind_oneSc hsp_rv]
          have hne_vc_ptr : specPtr vc ≠ specPtr ptr := fun e => by rw [e, hkt4] at hkv4; cases hkv4
          have hkv4' : (updKSc σ4 (specPtr ptr) (.tcb { xt4 with tcbArch := { xt4.tcbArch with tcbVcpu := some (specPtr vc) } })).kheap (specPtr vc) =
              some (.archObj (.vcpu v4)) := by rw [updKSc_other _ hne_vc_ptr]; exact hkv4
          rw [nd_bind_oneSc (archThreadSet_eqA _ hkt4), nd_bind_oneSc (vcpuUpdate_eqA _ hkv4')]; rfl
        cases hov : xt2.tcbArch.tcbVcpu with
        | none =>
          rw [hov] at hsp_ov
          have hσ3_eq : σ3 = σ2 := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hsp_ov).1)).2.symm
          rw [← hσ3_eq]; exact htail_rv
        | some ov =>
          rw [hov] at hsp_ov
          dsimp only at hsp_ov ⊢
          rw [nd_bind_oneSc hsp_ov]; exact htail_rv
      obtain ⟨v1_0, hkv1_0, -, -⟩ := X1.vcpu.core.obj vc C.hvc
      obtain ⟨xt1_0, hkt1_0, -, -⟩ := X1.vcpu.core.tcb ptr hptrT
      have hperf : fl4PerformVcpuInv (Z := Unit) (.setTcb (specPtr vc) (specPtr ptr)) σ1 = ({([], σ5)}, False) :=
        fl4SetTcb_rust_order_eqA (fun p => ∃ u ∈ Z.T, specPtr u = p) ⟨ptr, hptrT, rfl⟩
          X1.vcpu.arch hkv1_0 hkt1_0
          (fun v' xv p hkv' hvt' => by
            obtain ⟨v0, hv0V, rfl⟩ := X1.vcpu.core.back v' xv hkv'
            obtain ⟨xv0, hkv0', hvt0', -⟩ := X1.vcpu.core.obj v0 hv0V
            rw [hkv'] at hkv0'; cases hkv0'
            have hnz : L.mem s1 v0 ≠ 0#u64 := by intro e; rw [e] at hvt0'; rw [hvt0'] at hvt'; cases hvt'
            obtain ⟨hpT, hp_back⟩ := X1.vcpu.bind_v2t v0 hv0V _ rfl hnz
            obtain ⟨xp, hkp, htvp, -⟩ := X1.vcpu.core.tcb _ hpT
            have hp_eq : p = specPtr (L.mem s1 v0) := by
              rw [hvt0'] at hvt'; unfold optRefA at hvt'; rw [if_neg hnz] at hvt'; exact (Option.some.inj hvt').symm
            subst hp_eq
            exact ⟨⟨_, hpT, rfl⟩, xp, hkp, by rw [htvp, hp_back]; unfold optRefA; rw [if_neg (X1.vcpu.place.al v0 hv0V).1]⟩)
          (fun p xp v' hp hkp htvp => by
            rcases hp with ⟨u, huT, rfl⟩
            obtain ⟨xp0, hkp0, htvp0, -⟩ := X1.vcpu.core.tcb u huT
            rw [hkp] at hkp0; cases hkp0
            have hnz : L.mem s1 (wa u 3664#u64) ≠ 0#u64 := by intro e; rw [e] at htvp0; rw [htvp0] at htvp; cases htvp
            obtain ⟨hvV, hv_back⟩ := X1.vcpu.bind_t2v u huT _ rfl hnz
            obtain ⟨xv, hkv', hvt', -⟩ := X1.vcpu.core.obj _ hvV
            have hv_eq : v' = specPtr (L.mem s1 (wa u 3664#u64)) := by
              rw [htvp0] at htvp; unfold optRefA at htvp; rw [if_neg hnz] at htvp; exact (Option.some.inj htvp).symm
            subst hv_eq
            exact ⟨xv, hkv', by rw [hvt', hv_back]; unfold optRefA; rw [if_neg (fun e => (hU.tcb_al u huT).ne0 (congrArg UScalar.val e))]⟩)
          (fun v' xv c hkv' hrc' => by
            obtain ⟨v0, hv0V, rfl⟩ := X1.vcpu.core.back v' xv hkv'
            obtain ⟨xv0, hkv0', -, hrc0'⟩ := X1.vcpu.core.obj v0 hv0V
            rw [hkv'] at hkv0'; cases hkv0'
            have hnz : L.mem s1 (wa v0 24#u64) ≠ 0#u64 := by intro e; rw [e] at hrc0'; rw [hrc0'] at hrc'; cases hrc'
            obtain ⟨hcT, hc_back⟩ := X1.vcpu.run_v2c v0 hv0V _ rfl hnz
            obtain ⟨xc, hkc, -, hcrv⟩ := X1.vcpu.core.tcb _ hcT
            have hc_eq : c = specPtr (L.mem s1 (wa v0 24#u64)) := by
              rw [hrc0'] at hrc'; unfold optRefA at hrc'; rw [if_neg hnz] at hrc'; exact (Option.some.inj hrc').symm
            subst hc_eq
            exact ⟨⟨_, hcT, rfl⟩, xc, hkc, by rw [hcrv, hc_back]; unfold optRefA; rw [if_neg (X1.vcpu.place.al v0 hv0V).1]⟩)
          (fun c xc v' hc hkc hcrv => by
            rcases hc with ⟨u, huT, rfl⟩
            obtain ⟨xc0, hkc0, -, hcrv0⟩ := X1.vcpu.core.tcb u huT
            rw [hkc] at hkc0; cases hkc0
            have hnz : L.mem s1 (runVcpuA u) ≠ 0#u64 := by intro e; rw [e] at hcrv0; rw [hcrv0] at hcrv; cases hcrv
            obtain ⟨hvV, hv_back⟩ := X1.vcpu.run_c2v u huT _ rfl hnz
            obtain ⟨xv, hkv', -, hrc'⟩ := X1.vcpu.core.obj _ hvV
            have hv_eq : v' = specPtr (L.mem s1 (runVcpuA u)) := by
              rw [hcrv0] at hcrv; unfold optRefA at hcrv; rw [if_neg hnz] at hcrv; exact (Option.some.inj hcrv).symm
            subst hv_eq
            exact ⟨xv, hkv', by rw [hrc', hv_back]; unfold optRefA; rw [if_neg (fun e => (hU.tcb_al u huT).ne0 (congrArg UScalar.val e))]⟩)
          (fun p xp hp hkp htvp => by
            rcases hp with ⟨u, huT, rfl⟩
            obtain ⟨xp0, hkp0, htvp0, hrvp0⟩ := X1.vcpu.core.tcb u huT
            rw [hkp] at hkp0; cases hkp0
            have hnz : L.mem s1 (wa u 3664#u64) ≠ 0#u64 := by intro e; rw [e] at htvp0; exact htvp (by rw [htvp0]; rfl)
            rw [hrvp0, X1.vcpu.bind_run_disj u huT hnz]; rfl)
          (fun p xp sc hp hkp hsc => by
            rcases hp with ⟨u, huT, rfl⟩
            obtain ⟨xp0, hkp0, _, hsc0⟩ := X1.j.1.sch.tcb u huT
            have hx_eq : xp0 = xp := KernelObject.tcb.inj (Option.some.inj (hkp0.symm.trans hkp))
            rw [← hx_eq, hsc0] at hsc
            have hnz : L.mem s1 (scA u) ≠ 0#u64 := by intro e; unfold optScA at hsc; rw [e, if_pos rfl] at hsc; cases hsc
            have hscC := X1.j.1.rest.scMem u huT hnz
            obtain ⟨y, n, hks, -⟩ := X1.j.1.sch.sc _ hscC
            unfold optScA at hsc; rw [if_neg hnz] at hsc
            rw [← Option.some.inj hsc]; exact ⟨y, n, hks⟩)
          hrust
      have hd_ok : (decodeVcpuSetTcb (Z := Unit) (.vcpuCap (specPtr vc)) (ep :: rest_ex)).run σ =
          ({(.ok (.invokeVCPU (.vcpuSetTCB (specPtr vc) (specPtr ptr))), σ)}, False) := by
        unfold decodeVcpuSetTcb
        rw [show ep = (.threadCap (specPtr ptr), ep.2) from Prod.ext hep1 rfl]; rfl
      have hperf_mem : (.ok ([] : List Data), σ5) ∈
          ((fl4ArchPerformInvocation (Z := Unit) (.vcpu (.setTcb (specPtr vc) (specPtr ptr)))).run σ1).1 := by
        unfold fl4ArchPerformInvocation NonDetE.liftE
        change (Except.ok [], σ5) ∈ ((fl4PerformVcpuInv _ >>= _) _).1
        rw [nd_bind_oneSc hperf]; exact Set.mem_singleton _
      have hcur_ok5 : sched.cur_thread st s5 = ok (L.curW s5) := eq_of_spec_fd (sched.cur_thread.spec s5)
      have heq_ok5 : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq ptr (L.curW s5) = ok (decide (ptr = L.curW s5)) := by
        unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq; rfl
      rw [hcur_ok5, bind_ok, heq_ok5, bind_ok]
      by_cases hcur_eq : ptr = L.curW s5
      · rw [if_pos (by simp [hcur_eq])]
        refine WP.spec_bind (hVR.set_vm_root s5 a3 hw3 ptr X5.j.1.ar) ?_
        rintro ⟨s6, a5⟩ ⟨hs6, hw5, hAR5⟩
        dsimp only at hs6; subst hs6
        change (ok (core.result.Result.Ok (), s5, a5) : Result _) ⦃ _ ⦄
        rw [WP.spec_ok]
        have X5' := X5.of_hw hAR5
        exact ⟨.vcpu (.setTcb (specPtr vc) (specPtr ptr)), lift_vcpu_setTcb_okA hd_ok,
          σ1, hst_spec, σ5, [], hperf_mem, Or.inl ⟨{ Z with hw := hw5 }, X5'.j, X5'.tr, fun _ => X5'.car⟩⟩
      · rw [if_neg (by simp [hcur_eq]), WP.spec_ok]
        exact ⟨.vcpu (.setTcb (specPtr vc) (specPtr ptr)), lift_vcpu_setTcb_okA hd_ok,
          σ1, hst_spec, σ5, [], hperf_mem, Or.inl ⟨{ Z with hw := hw3 }, X5.j, X5.tr, fun _ => X5.car⟩⟩
    | PageTable p m_pt asid va =>
      rw [hc_eq] at habs; dsimp only
      cases m_pt <;> exact hIll (fun t e => by rw [e] at habs; cases habs)
    | _ =>
      rw [hc_eq] at habs hwf
      dsimp only
      first
      | exact False.elim hwf
      | exact hIll (fun t e => by rw [e] at habs; cases habs)

end set_tcb_j

end

end Fl4ProofsA64.P3.Vcpu
