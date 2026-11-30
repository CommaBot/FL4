/-
P3 (line mmuAD, gen 42b50, the Architect's ruling item 2): **the VCPU and EPT records across the deletion loop's slot
edits** — the zombie write (`ZombieHypWZ`: one slot `x` now holding a `Zombie`, its old cap a thread, CNode or zombie
cap) and the swap (`SwapHypWZ`: `cap_swap_for_delete` of a zombie at `x` with its first slot `p`).

* **`VcpuCore.ofZombie`**: from P3/EptDelRoot's **`VcpuCore.ofSlots`** (gen 42b50: `ofSetW`'s proof generalised in
  place to any slot changes, the caps' facts after given). The old cap at `x` is no `Vcpu` cap (`hxv`); if it was a
  thread cap, no VCPU of `V` names its TCB (`hxt`: a final thread cap's finalisation detaches its VCPU).
* **`VcpuCore.ofSwap`**: the caps permuted along `Equiv.swap p x` (`swapRen`), no side condition. (Gen 42b50 had
  `hxi` / `hpi` for `VcpuCore.noIoTcb`, which the swap does not keep: a TCB's CTable slot holding a final CNode cap
  becomes that CNode's zombie, which the loop swaps with the CNode's slot 0, possibly an owned `IoPort` cap; gen
  42b51, ruling item 0 option (b): the field is dropped, and with it both hypotheses.)
* **`EptCore.ofRen`**: `EptCore` across slot-word writes whose `Ept` caps after are those of an injective
  relabelling `g` of the slots before (and back), mapped EPT frame caps likewise, the TCBs' `SLOT_EPT` steps given:
  through P3/EptCore's **`EptCore.frameG`** (gen 42b50: `frameI` generalised in place to an unmapped cap moved along
  `g`, `UnmappedEmpty.keepG`) and `EptNamed.frameA`. **`EptCore.ofZombie`** (`g = id`; `x`'s old cap no `Ept`
  cap and not null, so no TCB's `SLOT_EPT`) and **`EptCore.ofSwap`** (`g = Equiv.swap p x`; a TCB's `SLOT_EPT` is
  neither `x`, which holds the zombie, nor `p`, an object's base: `JAtZB.eptSlot_ne_obj`) are its instances.

Gen 42b51: **`JAtZB.zFirst`** (a zombie's first slot is a slot, its object an `H` object) out of
`EptCore.ofSwap`'s proof, for P3/VmDelRec.

No named premise; the side conditions are hypotheses of these lemmas.
-/
import Fl4Proofs.P3.EptDelRoot
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P1

/-- **The swap of two slots as a relabelling**: the caps after are the caps before along `Equiv.swap p x`, which maps
slots to slots. -/
theorem swapRen {th : TypedHeap} {m m' : U64 → U64} {x p : U64} (hx : IsSlot th x) (hp : IsSlot th p)
    (hcap : ∀ y, IsSlot th y → capV m' y = if y = x then capV m p else if y = p then capV m x else capV m y) :
    (∀ y, IsSlot th y → IsSlot th (Equiv.swap p x y)) ∧
      ∀ y, IsSlot th y → capV m' y = capV m (Equiv.swap p x y) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · by_cases h1 : y = x
    · rw [h1, Equiv.swap_apply_right]; exact hp
    · by_cases h2 : y = p
      · rw [h2, Equiv.swap_apply_left]; exact hx
      · rw [Equiv.swap_apply_of_ne_of_ne h2 h1]; exact hy
  · rw [hcap y hy]
    by_cases h1 : y = x
    · rw [if_pos h1, h1, Equiv.swap_apply_right]
    · by_cases h2 : y = p
      · rw [if_neg h1, if_pos h2, h2, Equiv.swap_apply_left]
      · rw [if_neg h1, if_neg h2, Equiv.swap_apply_of_ne_of_ne h2 h1]

/-! ## `VcpuCore` -/

set_option maxHeartbeats 4000000 in
/-- **`VcpuCore` across the loop's zombie write** (module docstring). -/
theorem VcpuCore.ofZombie (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : VcpuCore (L := L) V Z H s σ)
    {s' : S} {σ' : Fl4Spec.State Unit} {G' : MdbGhost} {x p zt n : U64}
    (hw : P1.WritesIn st s s' (SlotWd Z.th))
    (hcp : ∀ y, IsSlot Z.th y → y ≠ x → capV (L.mem s') y = capV (L.mem s) y)
    (hz : capV (L.mem s') x = .Zombie p zt n) (hxv : ∀ v, capV (L.mem s) x ≠ .Vcpu v)
    (hxt : ∀ t, capV (L.mem s) x = .Thread t → ∀ v ∈ V, L.mem s (vTcbA v) ≠ t)
    (hmS : MdbStep (L.mem s) Z.G (L.mem s') G') (hcn : Ipc.CnK σ σ') :
    VcpuCore (L := L) V (Z.mv G' Z.vs) H s' σ' := by
  have Ly := B.jvLay C.vm
  have nV : ∀ u ∈ V, ∀ b, SlotWd Z.th b → b.val < u.val ∨ u.val + 32768 ≤ b.val :=
    fun u hu b hb => B.slotWd_vcpu C.vm hb u hu
  refine C.ofSlots B subset_rfl (U := fun _ => False) (hw.mono fun b h => Or.inl h) (fun b h => h.elim)
    (fun y hy => ?_) (fun w hw' => ?_) (fun v hv hn => ?_) (fun w hw' hn => (hn hw').elim)
    (VirtRngOne.mdbStep_rngOne hmS B.ut C.rngOne).2 (B.vlSlot C.vm subset_rfl C.vl hw)
    (C.vr.frame (fun u _ vs hu => (cnK_arch hcn).1 hu) (v3_agreeW (L := L) hw (fun u hu => (Ly.vfit u hu).2) nV)) hcn
  · by_cases e : y = x
    · rw [e, hz]; trivial
    · rw [hcp y hy e]; exact C.extv.cap y hy
  · obtain ⟨y, hy, hc⟩ := C.vcap w hw'
    have hyx : y ≠ x := by rintro rfl; exact hxv w hc
    exact ⟨y, hy, by rw [hcp y hy hyx]; exact hc⟩
  · obtain ⟨y, hy, hc⟩ := C.tcap v hv hn
    have hyx : y ≠ x := by rintro rfl; exact hxt _ hc v hv rfl
    exact ⟨y, hy, by rw [hcp y hy hyx]; exact hc⟩

set_option maxHeartbeats 4000000 in
/-- **`VcpuCore` across the loop's swap** (module docstring). -/
theorem VcpuCore.ofSwap (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : VcpuCore (L := L) V Z H s σ)
    {s' : S} {σ' : Fl4Spec.State Unit} {G' : MdbGhost} {x p : U64} (hx : IsSlot Z.th x) (hp : IsSlot Z.th p)
    (hw : P1.WritesIn st s s' (SlotWd Z.th))
    (hcap : ∀ y, IsSlot Z.th y → capV (L.mem s') y = if y = x then capV (L.mem s) p
      else if y = p then capV (L.mem s) x else capV (L.mem s) y)
    (hmS : MdbStep (L.mem s) Z.G (L.mem s') G') (hcn : Ipc.CnK σ σ') :
    VcpuCore (L := L) V (Z.mv G' Z.vs) H s' σ' := by
  have Ly := B.jvLay C.vm
  have nV : ∀ u ∈ V, ∀ b, SlotWd Z.th b → b.val < u.val ∨ u.val + 32768 ≤ b.val :=
    fun u hu b hb => B.slotWd_vcpu C.vm hb u hu
  obtain ⟨he, hc'⟩ := swapRen hx hp hcap
  have hee : ∀ y, Equiv.swap p x (Equiv.swap p x y) = y := fun y => Equiv.swap_apply_self _ _ _
  refine C.ofSlots B subset_rfl (U := fun _ => False) (hw.mono fun b h => Or.inl h) (fun b h => h.elim)
    (fun y hy => ?_) (fun w hw' => ?_) (fun v hv hn => ?_) (fun w hw' hn => (hn hw').elim)
    (VirtRngOne.mdbStep_rngOne hmS B.ut C.rngOne).2 (B.vlSlot C.vm subset_rfl C.vl hw)
    (C.vr.frame (fun u _ vs hu => (cnK_arch hcn).1 hu) (v3_agreeW (L := L) hw (fun u hu => (Ly.vfit u hu).2) nV)) hcn
  · rw [hc' y hy]; exact C.extv.cap _ (he y hy)
  · obtain ⟨y, hy, hc⟩ := C.vcap w hw'
    exact ⟨_, he y hy, by rw [hc' _ (he y hy), hee]; exact hc⟩
  · obtain ⟨y, hy, hc⟩ := C.tcap v hv hn
    exact ⟨_, he y hy, by rw [hc' _ (he y hy), hee]; exact hc⟩

/-! ## `EptCore` -/

/-- **A TCB's `SLOT_EPT` is no object's base** (the objects of `H` apart; the slot at offset 160 inside the TCB). -/
theorem JAtZB.eptSlot_ne_obj (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {t : U64} (ht : Z.th t = some .tcb)
    {p : U64} {k : P1.HKind} (hHp : H p = some k) : cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex 5) ≠ p := by
  intro e
  have hP := B.xtop.rel.1
  obtain ⟨Tr, Cq, hJ⟩ := B.jpl
  have hc5 : cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex 5) = slotOf t 5 := by
    show slotAddr t.bv (Fl4Spec.ofBl _) = _
    rw [slotAddr_ofBl, tcbCnodeIndex_blVal 5 (by decide)]
  have hv : (slotOf t 5).val = t.val + 32 * 5 := (show IsSlotAt Z.th t 5 from Or.inr ⟨ht, by decide⟩).val hP
  rw [hc5] at e
  rw [e] at hv
  have hHt : H t = some .tcb := (hJ.tcb t).1 ht
  have hpt : p ≠ t := fun e' => by rw [e'] at hv; omega
  have : 1 ≤ 2 ^ k.bits := Nat.one_le_two_pow
  have h12 : (P1.HKind.tcb).bits = 12 := rfl
  rcases B.kern.heap.disj p k t .tcb hHp hHt hpt with h | h
  · omega
  · rw [h12] at h; omega

set_option maxHeartbeats 4000000 in
/-- **`EptCore` across slot-word writes relabelling the `Ept` caps** (module docstring). -/
theorem EptCore.ofRen (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : EptCore (L := L) X XL Z.th s σ)
    {s' : S} {σ' : Fl4Spec.State Unit} (g : U64 → U64) (hgS : ∀ y, IsSlot Z.th y → IsSlot Z.th (g y))
    (hgi : ∀ y y', IsSlot Z.th y → IsSlot Z.th y' → g y = g y' → y = y')
    (hgs : ∀ y, IsSlot Z.th y → ∃ y', IsSlot Z.th y' ∧ g y' = y)
    (hw : P1.WritesIn st s s' (SlotWd Z.th))
    (hE : ∀ y, IsSlot Z.th y → ∀ p l (mm : Bool) a v,
      capV (L.mem s') y = .Ept p l mm a v ↔ capV (L.mem s) (g y) = .Ept p l mm a v)
    (hF : ∀ y, IsSlot Z.th y → ∀ p sz r d a v, capV (L.mem s') y = .Frame p sz r d true true a v →
      capV (L.mem s) (g y) = .Frame p sz r d true true a v)
    (h5 : EptSlotStep Z.th Z.th (L.mem s) (L.mem s')) (hcn : Ipc.CnK σ σ') :
    EptCore (L := L) X XL Z.th s' σ' := by
  have hpool : ∀ hi lo e, PoolAt σ' hi lo e → e &&& 1 = 1 → PoolAt σ hi lo e :=
    fun _ _ _ ⟨q, f, h1, h2, h3⟩ _ => ⟨q, f, by rw [← cnK_asid hcn]; exact h1, (cnK_arch hcn).1 h2, h3⟩
  refine C.frameG g hgi hw (B.slotWd_ept C)
    (fun y hy p l a v mm hc => ⟨g y, hgS y hy, (hE y hy p l mm a v).1 hc, fun _ => rfl⟩)
    ⟨fun y hy => ?_, ⟨fun y hy p l a v hc => C.exte.vtop.1 _ (hgS y hy) p l a v ((hE y hy p l true a v).1 hc),
      fun y hy p sz r d a v hc => C.exte.vtop.2 _ (hgS y hy) p sz r d a v (hF y hy p sz r d a v hc)⟩,
      fun y hy p l a v hc => C.exte.anz _ (hgS y hy) p l a v ((hE y hy p l true a v).1 hc)⟩
    (fun t ht => ?_) (fun r l es hk => ⟨l, es, (cnK_arch hcn).1 hk⟩) (cnK_entry hcn) (cnK_size hcn) h5
    (C.named.frameA (cnK_asid hcn) hpool (fun r l es hk => (cnK_arch hcn).1 hk)
      (fun y p lv a v hy hc _ => ?_) (fun y p lv mm a v hy hc => ⟨g y, hgS y hy, (hE y hy p lv mm a v).1 hc⟩)
      (fun _ _ _ _ _ _ y p lv a v hy _ hl hc => ?_))
  · by_cases hx : ∃ p l mm a v, capV (L.mem s') y = .Ept p l mm a v
    · obtain ⟨p, l, mm, a, v, hc⟩ := hx
      have h := C.exte.cap _ (hgS y hy)
      rw [(hE y hy p l mm a v).1 hc] at h
      rw [hc]; exact h
    · cases hc : capV (L.mem s') y <;> first | trivial | exact absurd ⟨_, _, _, _, _, hc⟩ hx
  · obtain ⟨es, hxe, -⟩ := C.rel.obj t ht
    rw [hxe]; exact (cnK_arch hcn).2 hxe
  · obtain ⟨y', hy', e⟩ := hgs y hy
    exact ⟨y', hy', (hE y' hy' p lv true a v).2 (by rw [e]; exact hc)⟩
  · obtain ⟨y', hy', e⟩ := hgs y hy
    exact ⟨y', lv, a, v, hy', hl, (hE y' hy' p lv true a v).2 (by rw [e]; exact hc)⟩

/-- **`EptCore` across the loop's zombie write** (module docstring). -/
theorem EptCore.ofZombie (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : EptCore (L := L) X XL Z.th s σ)
    {s' : S} {σ' : Fl4Spec.State Unit} {x p zt n : U64} (hw : P1.WritesIn st s s' (SlotWd Z.th))
    (hcp : ∀ y, IsSlot Z.th y → y ≠ x → capV (L.mem s') y = capV (L.mem s) y)
    (hz : capV (L.mem s') x = .Zombie p zt n) (hxn : capV (L.mem s) x ≠ .Null)
    (hxe : ∀ p l (mm : Bool) a v, capV (L.mem s) x ≠ .Ept p l mm a v) (hcn : Ipc.CnK σ σ') :
    EptCore (L := L) X XL Z.th s' σ' := by
  refine C.ofRen B id (fun _ h => h) (fun _ _ _ _ h => h) (fun y hy => ⟨y, hy, rfl⟩) hw
    (fun y hy p' l mm a v => ?_) (fun y hy p' sz r d a v hc => ?_) (fun t ht => ?_) hcn
  · by_cases e : y = x
    · subst e; rw [hz]
      exact ⟨fun h => (by cases h), fun h => absurd h (hxe p' l mm a v)⟩
    · rw [hcp y hy e]; rfl
  · by_cases e : y = x
    · rw [e, hz] at hc; cases hc
    · rw [hcp y hy e] at hc; exact hc
  · by_cases e : cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex 5) = x
    · rcases C.eslot t ht with h | ⟨q, a', v', h⟩ <;> rw [e] at h
      · exact absurd h hxn
      · exact absurd h (hxe _ _ _ _ _)
    · exact Or.inr (Or.inr ⟨ht, hcp _ (isSlot_eptSlot ht) e⟩)

/-- **A zombie's first slot is a slot, its object an object of `H`** (gen 42b51: out of `EptCore.ofSwap`'s proof,
for P3/VmDelRec's swap). -/
theorem JAtZB.zFirst (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {x p zt n : U64} (hx : IsSlot Z.th x)
    (hz : capV (L.mem s) x = .Zombie p zt n) : IsSlot Z.th p ∧ ∃ k, H p = some k := by
  have hZ : ZOK Z.th p zt n := B.del.zwf _ hx p zt n hz
  obtain ⟨Tr, Cq, hJ⟩ := B.jpl
  have hp0e : slotOf p 0 = p := by show (⟨p.bv + BitVec.ofNat 64 0 * 32#64⟩ : U64) = p; simp
  refine ⟨?_, ?_⟩
  · rcases hZ with ⟨-, ht, -⟩ | ⟨-, hc', -⟩
    · exact ⟨p, 0, Or.inr ⟨ht, by decide⟩, hp0e.symm⟩
    · exact ⟨p, 0, Or.inl ⟨_, hc', by positivity⟩, hp0e.symm⟩
  · rcases hZ with ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact ⟨_, (hJ.tcb p).1 h⟩
    · exact ⟨_, hJ.cnode p _ h⟩

set_option maxHeartbeats 4000000 in
/-- **`EptCore` across the loop's swap** (module docstring): `x` holds a zombie over `p`, its first slot. -/
theorem EptCore.ofSwap (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : EptCore (L := L) X XL Z.th s σ)
    {s' : S} {σ' : Fl4Spec.State Unit} {x p zt n : U64} (hx : IsSlot Z.th x) (hz : capV (L.mem s) x = .Zombie p zt n)
    (hw : P1.WritesIn st s s' (SlotWd Z.th))
    (hcap : ∀ y, IsSlot Z.th y → capV (L.mem s') y = if y = x then capV (L.mem s) p
      else if y = p then capV (L.mem s) x else capV (L.mem s) y)
    (hcn : Ipc.CnK σ σ') :
    EptCore (L := L) X XL Z.th s' σ' := by
  obtain ⟨hp, k, hHk⟩ := B.zFirst hx hz
  obtain ⟨he, hc'⟩ := swapRen hx hp hcap
  have hee : ∀ y, Equiv.swap p x (Equiv.swap p x y) = y := fun y => Equiv.swap_apply_self _ _ _
  refine C.ofRen B (Equiv.swap p x) he (fun y y' _ _ h => (Equiv.swap p x).injective h)
    (fun y hy => ⟨_, he y hy, hee y⟩) hw (fun y hy p' l mm a v => by rw [hc' y hy])
    (fun y hy p' sz r d a v hc => by rw [← hc' y hy]; exact hc) (fun t ht => ?_) hcn
  have h5 := isSlot_eptSlot ht
  have n1 : cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex 5) ≠ x := by
    intro e
    rcases C.eslot t ht with h | ⟨q, a', v', h⟩ <;> rw [e, hz] at h <;> cases h
  have n2 := B.eptSlot_ne_obj ht hHk
  exact Or.inr (Or.inr ⟨ht, by rw [hcap _ h5, if_neg n1, if_neg n2]⟩)

end

end

end Fl4Proofs.P3
