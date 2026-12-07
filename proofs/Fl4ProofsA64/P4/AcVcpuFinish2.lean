/-
P4 (DESIGN.md §9), S4 (`AcVcpuFinish`, part 2), AArch64: **`fl4ReadStateToFrame` writes only inside its 1024-byte window**
(public lemma `fl4ReadStateToFrame_memWin`, for E2 / E3).

`MemWin W σ σ'`: `σ'` is `σ` with its memory replaced by one that agrees with `σ`'s outside `W`. `MWm W m`: every outcome of `m`
is such a step; closed under the monad combinators. `vmWin frame` is `WindowOk`'s address set. The copy of the VCPU state
(`copyRegsToFrame`, `storeWordOffs`, the register reads through `asUser … getRegister`, which rewrite the TCB with itself)
is `MWm (vmWin frame)` with no premise on authority: `IntegrityMem.vmRunBuf` (S0 delta 6) is what authorises it for a thread
outside the subjects. No premises.
-/
import Fl4ProofsA64.P4.AcVcpuFinish1
import Fl4ProofsA64.P4.AcFinRun

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

/-- The `1024` bytes from `frame` (`WindowOk`'s addresses). -/
def vmWin (frame : ObjRef) : Set ObjRef :=
  {a | ∃ k i : Nat, k < 128 ∧ i < 8 ∧ a = frame + BitVec.ofNat 64 (k * wordSize) + BitVec.ofNat 64 i}

/-- `σ'` is `σ` with its memory replaced by one that agrees outside `W`. -/
def MemWin (W : Set ObjRef) (σ σ' : State Unit) : Prop :=
  ∃ m, σ' = { σ with machineState := { σ.machineState with underlyingMemory := m } } ∧
    ∀ a, a ∉ W → m a = σ.machineState.underlyingMemory a

theorem MemWin.refl (W : Set ObjRef) (σ : State Unit) : MemWin W σ σ := ⟨_, rfl, fun _ _ => rfl⟩

theorem MemWin.trans {W : Set ObjRef} {σ σ' σ'' : State Unit} (h1 : MemWin W σ σ') (h2 : MemWin W σ' σ'') :
    MemWin W σ σ'' := by
  obtain ⟨m1, e1, w1⟩ := h1
  obtain ⟨m2, e2, w2⟩ := h2
  subst e1
  refine ⟨m2, e2, fun a ha => (w2 a ha).trans (w1 a ha)⟩

theorem MemWin.of_eq {W : Set ObjRef} {σ σ' : State Unit} (h : σ' = σ) : MemWin W σ σ' := by subst h; exact MemWin.refl _ _

def MWm (W : Set ObjRef) {α : Type} (m : SMonad Unit α) : Prop := ∀ σ, ∀ x ∈ (m σ).1, MemWin W σ x.2

theorem MWm.same {W : Set ObjRef} {α : Type} {m : SMonad Unit α} (h : ∀ σ, ∀ x ∈ (m σ).1, x.2 = σ) : MWm W m :=
  fun σ x hx => MemWin.of_eq (h σ x hx)

theorem MWm.pure {W : Set ObjRef} {α : Type} (a : α) : MWm W (Pure.pure a : SMonad Unit α) :=
  MWm.same fun σ x hx => by rw [pure_mem hx]

theorem MWm.bind {W : Set ObjRef} {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : MWm W m)
    (h2 : ∀ a, MWm W (f a)) : MWm W (m >>= f) := fun σ x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact (h1 σ y hy).trans (h2 y.1 y.2 x hx')

theorem MWm.when {W : Set ObjRef} {c : Prop} [Decidable c] {m : SMonad Unit Unit} (h : MWm W m) :
    MWm W (NonDet.when c m) := fun σ x hx => by
  rcases when_mem hx with g | g
  · exact h σ x g
  · subst g; exact MemWin.refl _ _

theorem MWm.mapMx {W : Set ObjRef} {α β : Type} {f : α → SMonad Unit β} :
    ∀ l : List α, (∀ a ∈ l, MWm W (f a)) → MWm W (NonDet.mapMx f l)
  | [], _ => MWm.pure ()
  | a :: l, h => MWm.bind (h a (List.mem_cons_self ..)) fun _ =>
      MWm.mapMx l fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem MWm.getVcpu {W : Set ObjRef} (vc : ObjRef) : MWm W (getVcpu vc : SMonad Unit Vcpu) :=
  MWm.same fun _ _ h => getVcpu_same h

theorem MWm.fl4VcpuGet {W : Set ObjRef} (vc : ObjRef) (i : Nat) : MWm W (fl4VcpuGet vc i : SMonad Unit Word) := by
  unfold Fl4SpecA64.fl4VcpuGet
  exact MWm.bind (MWm.getVcpu vc) fun _ => MWm.pure _

/-- A register read through `asUser` rewrites the TCB with itself. -/
theorem MWm.asUserGet {W : Set ObjRef} (t : ObjRef) (r : Register) :
    MWm W (Fl4SpecA64.asUser t (getRegister r) : SMonad Unit Word) := by
  refine MWm.same fun σ x hx => ?_
  unfold Fl4SpecA64.asUser at hx
  obtain ⟨⟨tc, s0⟩, h1, g1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getsTheTcb_mem h1
  dsimp only at hk es g1
  subst es
  obtain ⟨y2, h2, g2⟩ := bind_mem g1
  have e2 := pure_mem h2
  subst e2
  obtain ⟨⟨⟨a, uc'⟩, s3⟩, h3, g3⟩ := bind_mem g2
  have es3 : s3 = s0 := by
    unfold NonDet.selectF at h3
    exact h3.2
  subst es3
  have hu : (a, uc') = ((archTcbContextGet tc.tcbArch).userRegs r, archTcbContextGet tc.tcbArch) := h3.1
  obtain ⟨-, hu'⟩ := Prod.mk.inj hu
  subst hu'
  obtain ⟨y4, h4, g4⟩ := bind_mem g3
  have e4 := pure_mem h4
  subst e4
  obtain ⟨⟨u, s5⟩, h5, g5⟩ := bind_mem g4
  obtain ⟨-, -, e5⟩ := setObject_memC h5
  cases e5
  have e6 := pure_mem g5
  rw [e6]
  have et : ({ tc with tcbArch := archTcbContextSet (archTcbContextGet tc.tcbArch) tc.tcbArch } : Tcb) = tc := by
    cases tc; rfl
  simp only [updHeap, et, ← hk, Function.update_eq_self]

theorem storeWord_shape {p w : Word} {ms ms' : MachineState} {a : Unit} (h : (a, ms') ∈ (storeWord p w ms).1) :
    ∃ m, ms' = { ms with underlyingMemory := m } := by
  unfold storeWord at h
  obtain ⟨y1, hy1, h1⟩ := nbind_mem h
  have e1 : y1 = ((), ms) := hy1.2
  subst e1
  have e3 := (Prod.mk.inj (show (a, ms') = _ from h1)).2
  exact ⟨(intUpto 0 7).foldl (fun m i => Function.update m (p + BitVec.ofInt 64 i)
    ((wordRsplit w : List Word8).getD (7 - i.toNat) 0)) ms.underlyingMemory, e3⟩

theorem MWm.storeWordOffs {frame : ObjRef} {k : Nat} (hk : k < 128) (w : Word) :
    MWm (vmWin frame) (storeWordOffs frame k w : SMonad Unit Unit) := by
  intro σ x hx
  unfold Fl4SpecA64.storeWordOffs at hx
  obtain ⟨y1, hy1, g1⟩ := bind_mem hx
  have e1 : y1 = (σ, σ) := hy1
  subst e1
  obtain ⟨y2, hy2, g2⟩ := bind_mem g1
  obtain ⟨-, e2⟩ := hy2
  subst e2
  dsimp only at g2
  obtain ⟨y, hy, hx1⟩ := g2
  have hy' : y = (σ.machineState, σ) := hy
  subst hy'
  obtain ⟨z, hz, hx2⟩ := hx1
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨w', hw', hx3⟩ := hx2
  have hw'' : w' = ((), { σ with machineState := z.1.2 }) := by
    have : z.2 = σ := hz2
    simpa [NonDet.modify, this] using hw'
  subst hw''
  have hx3' : x = (z.1.1, { σ with machineState := z.1.2 }) := hx3
  subst hx3'
  obtain ⟨m, hm⟩ := storeWord_shape hz1
  obtain ⟨-, -, hch⟩ := storeWord_spec (a := z.1.1) (ms' := z.1.2) hz1
  refine ⟨m, by rw [hm], fun a ha => ?_⟩
  by_contra hne
  have hne' : z.1.2.underlyingMemory a ≠ σ.machineState.underlyingMemory a := by rw [hm]; exact hne
  obtain ⟨i, hi, e⟩ := hch a hne'
  exact ha ⟨k, i, hk, hi, by rw [e, BitVec.add_assoc]⟩

theorem MWm.copyRegsToFrame {vc frame : ObjRef} {rs : List Nat} (h : ∀ r ∈ rs, r < 128) :
    MWm (vmWin frame) (copyRegsToFrame vc frame rs : SMonad Unit Unit) := by
  unfold Fl4SpecA64.copyRegsToFrame
  exact MWm.mapMx _ fun r hr => MWm.bind (MWm.fl4VcpuGet _ _) fun _ => MWm.storeWordOffs (h r hr) _

/-- **`fl4ReadStateToFrame` writes only the 1024 bytes of its window** (public; no premise). -/
theorem fl4ReadStateToFrame_memWin (vc frame : ObjRef) (m : Word) :
    MWm (vmWin frame) (fl4ReadStateToFrame vc frame m : SMonad Unit Unit) := by
  have rng : ∀ a b, b < 128 → a ≤ 128 → MWm (vmWin frame) (copyRegsToFrame vc frame (idxRange a b) : SMonad Unit Unit) :=
    fun a b hb ha => MWm.copyRegsToFrame fun r hr => idxRange_lt hr hb ha
  have lrs : MWm (vmWin frame) (NonDet.mapMx (fun i => do
      let w ← if i < fl4NumLrs then fl4VcpuGet vc (vrVgicLr0 + i) else pure 0
      storeWordOffs frame (vrVgicLr0 + i) w) (List.range 16) : SMonad Unit Unit) := by
    refine MWm.mapMx _ fun i hi => ?_
    have hk : vrVgicLr0 + i < 128 := by rw [List.mem_range] at hi; show 48 + i < 128; omega
    split
    · exact MWm.bind (MWm.fl4VcpuGet _ _) fun _ => MWm.storeWordOffs hk _
    · exact MWm.bind (MWm.pure _) fun _ => MWm.storeWordOffs hk _
  unfold fl4ReadStateToFrame
  refine MWm.bind (MWm.when (MWm.bind (rng _ _ (by decide) (by decide)) fun _ => rng _ _ (by decide) (by decide)))
    fun _ => ?_
  refine MWm.bind (MWm.when (MWm.bind (MWm.copyRegsToFrame (by decide)) fun _ =>
    MWm.bind (rng _ _ (by decide) (by decide)) fun _ => rng _ _ (by decide) (by decide))) fun _ => ?_
  refine MWm.bind (MWm.when (MWm.bind (rng _ _ (by decide) (by decide)) fun _ => MWm.bind (MWm.getVcpu _) fun _ =>
    MWm.storeWordOffs (by decide) _)) fun _ => ?_
  have gprs : MWm (vmWin frame) (do
      let v ← getVcpu vc
      NonDet.mapMx (fun (i, r) => do
        let w ← match v.vcpuTcb with
          | some t => asUser t (getRegister r)
          | none => pure 0
        storeWordOffs frame (64 + i) w) (List.range fl4UserRegs.length |>.zip fl4UserRegs) : SMonad Unit Unit) := by
    refine MWm.bind (MWm.getVcpu _) fun v => MWm.mapMx _ fun p hp' => ?_
    obtain ⟨i, r⟩ := p
    have hi : i < fl4UserRegs.length := List.mem_range.1 (List.of_mem_zip hp').1
    have hlen : fl4UserRegs.length ≤ 64 := by decide
    have hk64 : 64 + i < 128 := by omega
    cases ht : v.vcpuTcb with
    | none => exact MWm.bind (MWm.pure _) fun _ => MWm.storeWordOffs hk64 _
    | some t => exact MWm.bind (MWm.asUserGet t r) fun _ => MWm.storeWordOffs hk64 _
  have G := MWm.when (c := m &&& smGprs ≠ 0) gprs
  dsimp only
  split
  · refine MWm.bind (MWm.storeWordOffs (by decide) _) fun _ => MWm.bind (rng _ _ (by decide) (by decide)) fun _ =>
      MWm.bind (MWm.mapMx _ fun r hr => ?_) fun _ => MWm.bind lrs fun _ => G
    have hk : r < 128 := idxRange_lt hr (by decide) (by decide)
    split
    · exact MWm.bind (MWm.fl4VcpuGet _ _) fun _ => MWm.storeWordOffs hk _
    · exact MWm.bind (MWm.pure _) fun _ => MWm.storeWordOffs hk _
  · exact MWm.bind (MWm.when (MWm.bind (MWm.copyRegsToFrame (by decide)) fun _ => lrs)) fun _ => G

end

end Fl4ProofsA64.P4
