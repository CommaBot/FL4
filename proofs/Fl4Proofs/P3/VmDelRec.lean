/-
P3 (line mmuAD, gen 42b51, the Architect's ruling item 1, design note 23:39Z): **the deletion loop's record at
`VmEptState`** — `VmEptDelSt`, a structure wrapping `VmEptState` (unchanged but for gen 42b51's item 0: no
`VcpuCore.noIoTcb`) with only the three spec facts the loop's steps carry and `VmEptState` lacks: `NoSwitch`,
`SpecGlob`, `PPR0`. The other two extras of the 21:28Z ruling, `DbgWF` and `NullOrig`, are not fields: they are
projections of the base's `JAtZB.live` (`LiveDN = LiveJ ∧ DbgWF ∧ NullOrig`), so the record keeps them through
`JAtZB` (`VmEptDelSt.dbgWF`, `VmEptDelSt.nullOrig`).

Per-step carries, each `W` pre to `W` post (rule (2) of the 21:28Z ruling: never assumed and dropped):
* **`VmEptDelSt.zombie`** — the loop's zombie write (`ZombieHypWZ`'s data): P3/XTopJointWJL's `JAtZB.zombieWL`
  (the base, `NoSwitch`, `SpecGlob`, `PPR0`), P3/VmDelSlot's `VcpuCore.ofZombie` and `EptCore.ofZombie`. The slot fact
  handed over by the finalisation (`Rz`) is P3/XTopJointWJL's `RzJ` plus **the thread's VCPU word 0** (a final thread
  cap's finalisation detaches its VCPU, vcpu.rs `detach`): with `JExtVcpu.back` it gives `ofZombie`'s `hxt` (no VCPU
  of `V` names the TCB; a thread cap names a TCB, `JAtZB.thrCap`, and address 0 is no TCB, `DetPl.h0`).
* **`VmEptDelSt.swap`** — the loop's `cap_swap_for_delete` (`SwapHypWZ`'s data): `JAtZB.swapWL`,
  `VcpuCore.ofSwap` (no side condition since item 0), `EptCore.ofSwap`; the zombie's first slot a slot
  (P3/VmDelSlot's `JAtZB.zFirst`).
* `VcpuCore.reZ`: a `VcpuCore` moves to any `XSets` with the same typed heap and ghost (it reads no VSpace set);
  the base's existential VSpace sets after a step need it.

No named premise. New file; the in-place change it uses is P3/VmDelSlot's `JAtZB.zFirst` (out of `EptCore.ofSwap`'s
proof, statement unchanged).
-/
import Fl4Proofs.P3.VmDelSlot
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)

/-- **The deletion loop's record at `VmEptState`** (module docstring). -/
structure VmEptDelSt (V X : Set U64) (XL : U64 → Nat) (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap)
    (Cs Ac : Set U64) (Lst : U64 → List U64) (D : Set U64) (s : S) (a : A) (σ : Fl4Spec.State Unit) : Prop where
  st : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ
  ns : Vs.NoSwitch σ
  sg : SpecGlob σ
  pp : PPR0 σ

end

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P1

/-- **A `VcpuCore` at any `XSets` with the same typed heap and ghost** (module docstring). -/
theorem VcpuCore.reZ {Z' : XSets} (C : VcpuCore (L := L) V Z H s σ) (hth : Z.th = Z'.th) (hG : Z.G = Z'.G) :
    VcpuCore (L := L) V Z' H s σ := by
  cases Z
  cases Z'
  dsimp only at hth hG
  subst hth hG
  exact ⟨C.extv, C.vo, C.vr, C.rngOne, C.rvm, C.vm, C.vl, C.vb, C.vcap, C.tcap⟩

/-- `DbgWF` at the record (a projection of the base's `live`). -/
theorem VmEptDelSt.dbgWF (J : VmEptDelSt (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) :
    DbgWF (P1.Heap.tcbs H) Cs (L.mem s) (dbgHd (L := L) s) :=
  J.st.1.1.live.2.1

/-- `NullOrig` at the record (a projection of the base's `live`). -/
theorem VmEptDelSt.nullOrig (J : VmEptDelSt (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) :
    NullOrig Z.th (L.mem s) σ :=
  J.st.1.1.live.2.2

set_option maxHeartbeats 4000000 in
/-- **The record across the loop's zombie write** (module docstring). -/
theorem VmEptDelSt.zombie {s' : S} {σ' : Fl4Spec.State Unit} {G : MdbGhost} {Vv : XVs}
    (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) {sl : Fl4Spec.CslotPtr} {p zt n : U64}
    (hRz : ∀ q, capV (L.mem s) (cslotAddr sl) = .Thread q →
      DeadP (L := L) H s q ∧ (∀ k, dbgNth (L.mem s) k (dbgHead (L := L) s) ≠ q) ∧ DeadX (L := L) H Cs s q ∧
        L.mem s (tVcpuA q) = 0#u64)
    (hcd : ∀ p' zt' n', capV (L.mem s) (cslotAddr sl) = .Zombie p' zt' n' → p' = p ∧ zt' = zt ∧
      (n'.val = n.val ∨ (n'.val = n.val + 1 ∧ capV (L.mem s) (cslotAddr (zSlot p zt n.val)) = .Null)))
    (hZF : isZb (capV (L.mem s) (cslotAddr sl)) = false → (∀ i, IsSlotAt Z.th p i → i < n.val) ∧
      ((∃ q, capV (L.mem s) (cslotAddr sl) = .Thread q) ∨ ∃ q r gs g, capV (L.mem s) (cslotAddr sl) = .CNode q r gs g))
    (hD1 : DState (L := L) Z.th s σ G) (hD2 : DState (L := L) Z.th s' σ' G) (hF : Vs.SlotFrame2 (L := L) Z.th s s')
    (hsc : Fl4Spec.setCap (Z := Unit) (absCap (.Zombie p zt n)) sl σ = ({((), σ')}, False)) (hA : AbsSlot Z.th sl)
    (hxn : capV (L.mem s) (cslotAddr sl) ≠ .Null) (hz : capV (L.mem s') (cslotAddr sl) = .Zombie p zt n)
    (hal : CapAlike (.Zombie p zt n) (capV (L.mem s) (cslotAddr sl)))
    (hoth : ∀ y, IsSlot Z.th y → y ≠ cslotAddr sl → capV (L.mem s') y = capV (L.mem s) y)
    (hmS : MdbStep (L.mem s) G (L.mem s') G) :
    ∃ (V2 : XVs) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
      VmEptDelSt (L := L) arI V X XL AR (Z.mv G V2) H Cs Ac' Lst' D' s' a σ' ∧ L.ksb s' = L.ksb s := by
  obtain ⟨⟨⟨B, C⟩, E⟩, hns, hsg, hp0⟩ := J
  obtain ⟨V2, Ac', Lst', D', B', hks, hns', hsg', hpp, -⟩ := B.zombieWL arI hns hsg hp0
    (fun q h => ⟨(hRz q h).1, (hRz q h).2.1, (hRz q h).2.2.1⟩) hcd hZF hD1 hD2 hF hsc hA hxn hz hal hoth hmS
  have hcn := Ipc.nkn_setCap _ _ σ ((), σ') (mem_of_single hsc)
  have hw := SlotFrame2.writesIn hF
  have hTN : ∀ c, c = capV (L.mem s) (cslotAddr sl) → (∃ q, c = .Thread q) ∨ (∃ q r gs g, c = .CNode q r gs g) ∨
      ∃ p' zt' n', c = .Zombie p' zt' n' := by
    intro c hc
    cases hzb : isZb (capV (L.mem s) (cslotAddr sl))
    · rcases (hZF hzb).2 with h | h
      · exact Or.inl (hc ▸ h)
      · exact Or.inr (Or.inl (hc ▸ h))
    · rw [← hc] at hzb
      cases c <;> simp [isZb] at hzb
      exact Or.inr (Or.inr ⟨_, _, _, rfl⟩)
  have hxv : ∀ v, capV (L.mem s) (cslotAddr sl) ≠ .Vcpu v := fun v hv => by
    rcases hTN _ rfl with ⟨q, hq⟩ | ⟨q, r, gs, g, hq⟩ | ⟨q, r, g, hq⟩ <;> rw [hq] at hv <;> cases hv
  have hxe : ∀ p l (mm : Bool) a v, capV (L.mem s) (cslotAddr sl) ≠ .Ept p l mm a v := fun p l mm a v hv => by
    rcases hTN _ rfl with ⟨q, hq⟩ | ⟨q, r, gs, g, hq⟩ | ⟨q, r, g, hq⟩ <;> rw [hq] at hv <;> cases hv
  have hxt : ∀ t, capV (L.mem s) (cslotAddr sl) = .Thread t → ∀ v ∈ V, L.mem s (vTcbA v) ≠ t := by
    intro t ht v hv e
    have h0 := (hRz t ht).2.2.2
    rcases C.extv.back v hv with h | ⟨-, h2⟩
    · have e0 : t = 0#u64 := e.symm.trans h
      subst e0
      exact (B.detPl C.vm).h0 (B.thrCap hA.isSlot _ ht)
    · rw [e, h0] at h2
      exact C.extv.nz v hv h2.symm
  exact ⟨V2, Ac', Lst', D', ⟨⟨⟨B', (C.ofZombie B hw hoth hz hxv hxt hmS hcn).reZ rfl rfl⟩,
    E.ofZombie B hw hoth hz hxn hxe hcn⟩, hns', hsg', hpp⟩, hks⟩

set_option maxHeartbeats 4000000 in
/-- **The record across the loop's swap** (module docstring). -/
theorem VmEptDelSt.swap {s' : S} {σ' : Fl4Spec.State Unit} {G : MdbGhost} {Vv : XVs}
    (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) {sl : Fl4Spec.CslotPtr} {p zt n : U64}
    (hn1 : 1 ≤ n.val)
    (hD1 : DState (L := L) Z.th s σ G) (hD2 : DState (L := L) Z.th s' σ' (renG G (Equiv.swap p (cslotAddr sl))))
    (hF : Vs.SlotFrame2 (L := L) Z.th s s')
    (hsw : Fl4Spec.capSwapForDelete (Z := Unit) (homeSl p zt) sl σ = ({((), σ')}, False)) (hA : AbsSlot Z.th sl)
    (hz : capV (L.mem s) (cslotAddr sl) = .Zombie p zt n) (hpx : p ≠ cslotAddr sl)
    (hcap : ∀ y, IsSlot Z.th y → capV (L.mem s') y = if y = cslotAddr sl then capV (L.mem s) p
      else if y = p then capV (L.mem s) (cslotAddr sl) else capV (L.mem s) y)
    (hmS : MdbStep (L.mem s) G (L.mem s') (renG G (Equiv.swap p (cslotAddr sl)))) :
    ∃ (V2 : XVs) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
      VmEptDelSt (L := L) arI V X XL AR (Z.mv (renG G (Equiv.swap p (cslotAddr sl))) V2) H Cs Ac' Lst' D' s' a σ' ∧
        L.ksb s' = L.ksb s := by
  obtain ⟨⟨⟨B, C⟩, E⟩, hns, hsg, hp0⟩ := J
  obtain ⟨V2, Ac', Lst', D', B', hks, hns', hsg', hpp, -⟩ :=
    B.swapWL arI hns hsg hp0 hn1 hD1 hD2 hF hsw hA hz hpx hcap hmS
  have hcn := capSwapForDelete_nkn _ _ σ ((), σ') (mem_of_single hsw)
  have hw := SlotFrame2.writesIn hF
  obtain ⟨hp, -⟩ := B.zFirst hA.isSlot hz
  exact ⟨V2, Ac', Lst', D', ⟨⟨⟨B', (C.ofSwap B hA.isSlot hp hw hcap hmS hcn).reZ rfl rfl⟩,
    E.ofSwap B hA.isSlot hz hw hcap hcn⟩, hns', hsg', hpp⟩, hks⟩

end

end

end Fl4Proofs.P3
