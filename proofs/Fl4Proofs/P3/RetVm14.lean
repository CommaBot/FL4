/-
P3 (line mmuAD, gen 42b28; the Architect's ruling 2026-11-28 20:14Z, item 2): **`VmEptState` across the VCPU retype
(type 14)** — `VcpuCore` grown to `VsI V rb w` (the window's VCPUs), `EptCore` kept (`EptCore.ofRet`, which since this
gen also takes the VCPU type: no table is added, `RetTabs 14 = ∅`).

The body (P3/UtVcpuRet's `JAtZB.utVcpuBodyJ`) ends in the same `UtBodyPostB` as every other retype body, with
* the footprint **`RetWV V th hd A w`**: P3/VirtLoopSharp's `CrL V A w hd` (the window, the list head word `hd`, an old
  VCPU's `PREV` word: `vcpu::init`'s list insertion) and the slot words (P3/VirtRetFrameV's `RetW`, slot spans as
  slot words by `slotSpan_wd`);
* the object predicate **`VcpuObj`**: the spec's new object is the initialised VCPU `initVcpu virtKind`
  (P3/UtVcpuSpec's `invokeUntypedV_noreset_vcpu`);
* the extra conjunct **`VcpuX V A w`**: the VCPU list at `VsI V A w`, the VCPU half of the cap typing at `VsI V A w`
  (P3/VirtRetFullV2's `retype_full_vcpu2`: `VList`, `JExtV2`) and every new VCPU related to its spec object
  (`VRelAt`).

* **`VcpuCore.ofRet14`**: from `JAtZB` / `VcpuCore V` at the entry, `JAtZB` after, the body's `RetWin` at `RetWV` and
  `VcpuObj`, `VcpuX`, and the window's placement (off `V`, every spec object, every typed-heap object, the
  kernel-global area): `VcpuCore (VsI V rb w)` after. The old VCPUs keep their related words (`agreeAL_of_off`: the
  footprint meets an old VCPU only at its `PREV` link, which the relation does not read), the spec keeps their objects;
  the new ones are `initVcpu` (`tcb = none`, the `TCB` word 0 by `JExtVcpu.back` and the old TCBs' `VCPU` words).
* **`hvk : virtKind = .vmx ∨ virtKind = .svm`** is a hypothesis of `ofRet14` (found necessary, see below).
* **`VmEptState.ofRet14`**, **`VmEptState.ofPost14`** (from the body's `UtBodyPostB` with a RAM `AbsSlot` source).

**Found necessary (reported)**: on a platform without x86 virtualization (`virtKind = .none` / `.armEl2`; the spec's
`virtPlatform` is opaque) `VcpuRel virtKind` is `False`, so `VRel (VsI V rb w)` — and `VcpuCore` after any successful
VCPU retype — is false, while FL4's retype body itself has no backend test (FL4 refuses type 14 only at decode,
`untyped.rs` l. 43, `a.virtualization() == 0`). So the hypothesis `hvk` is needed; it belongs at the decode level
(FL4's `virtualization() ≠ 0` related to `virtKind`; `ZvVirtAgree` [P] relates only the value 2 to SVM).

No named premise. No `sorry`; only the three standard axioms.

Gen 42b33: `VcpuCore.ofRet14` proves `VcpuCore.vcap` for `VsI V rb w` (`VCapped.of_retExp`: the window caps),
statement unchanged.
-/
import Fl4Proofs.P3.RetVm
import Fl4Proofs.P3.VirtRetFrameV
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

open VirtLoopSharp VirtRetypeLoop VirtRetypeInit VirtInitWalk VirtRetFrameV in
section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st]

/-- **The VCPU body's footprint** (module docstring): `vcpu::init`'s words (`CrL`) and the slot words. -/
def RetWV (V : Set U64) (th : TypedHeap) (hd : U64) (A w : Nat) (_lo _hi : Nat) (b : U64) : Prop :=
  CrL V A w hd b ∨ Sched.SlotWd th b

/-- **The VCPU body's spec object** (module docstring): the initialised VCPU. -/
def VcpuObj (_t : Fl4Spec.ApiObjectType) (_dev : Bool) (_us : Nat) (_q : Fl4Spec.ObjRef) (ko : Fl4Spec.KernelObject) :
    Prop :=
  ko = .archObj (.vcpu (Fl4Spec.initVcpu Fl4Spec.virtKind))

/-- **What the VCPU body adds to `UtBodyPostB`** (module docstring). -/
def VcpuX (V : Set U64) (A w : Nat) (Z' : XSets) (_H' : P1.Heap) (_Cs' : Set U64) (s' : S)
    (σ' : Fl4Spec.State Unit) : Prop :=
  VList st (VsI V A w) Z'.th s' ∧ JExtVcpu (L := L) (VsI V A w) Z'.th s' ∧
    ∀ j, j < w → VRelAt (memW st s') σ' (vI A j).bv

/-- The relation's word view agrees with FL4's words on a 32 KiB-aligned object. -/
theorem agreeAL_vmemW {m : U64 → U64} {v : U64} (hv : v.val % 32768 = 0) :
    AgreeAtAL (fun w => (m ⟨w⟩).bv) (vmemW m) v.bv := by
  intro o h1 h2 h3 h4
  have hv' : v.bv.toNat = v.val := rfl
  unfold Fl4Proofs.P3.vmemW
  rw [if_pos (by rw [BitVec.toNat_add, hv']; omega)]

/-- `AgreeAtAL` on FL4's words gives it on the word view. -/
theorem vmemW_agreeAL {m m' : U64 → U64} {v : Fl4Spec.Word}
    (h : AgreeAtAL (fun w => (m ⟨w⟩).bv) (fun w => (m' ⟨w⟩).bv) v) : AgreeAtAL (vmemW m) (vmemW m') v := by
  intro o h1 h2 h3 h4
  unfold Fl4Proofs.P3.vmemW
  split_ifs
  · exact h o h1 h2 h3 h4
  · rfl

/-- The VCPU relation of either x86 backend across `AgreeAtAL`. -/
theorem vcpuRel_congrAL {k : Fl4Spec.VirtKind} {mem mem' : Fl4Spec.Word → Fl4Spec.Word} {v : Fl4Spec.Word}
    {vs : Fl4Spec.VcpuState} (hm : AgreeAtAL mem mem' v) (h : Fl4Spec.VcpuRel k mem v vs) :
    Fl4Spec.VcpuRel k mem' v vs := by
  cases k with
  | vmx => exact VcpuRelVmx.congrAL hm h
  | svm => exact VcpuRelSvm.congrAL hm h
  | none => exact False.elim h
  | armEl2 => exact False.elim h

/-- **`VRelAt` is `VcpuRel virtKind` on the word view** for an x86 backend and a 32 KiB-aligned VCPU. -/
theorem vcpuRel_of_at {m : U64 → U64} {σ : Fl4Spec.State Unit} {v : U64} {vs : Fl4Spec.VcpuState}
    (hvk : Fl4Spec.virtKind = .vmx ∨ Fl4Spec.virtKind = .svm) (hv : v.val % 32768 = 0)
    (h : VRelAt (fun w => (m ⟨w⟩).bv) σ v.bv) (hk : σ.kheap v.bv = some (.archObj (.vcpu vs))) :
    Fl4Spec.VcpuRel Fl4Spec.virtKind (vmemW m) v.bv vs := by
  obtain ⟨vs', hvs, h1, h2⟩ := h
  have e : vs' = vs := by
    unfold Fl4Spec.vcpuAt at hvs; rw [hk] at hvs; exact (Option.some.inj hvs).symm
  subst e
  have hA := agreeAL_vmemW (m := m) (v := v) hv
  rcases hvk with e | e
  · have h' := h2 (by rw [e]; decide)
    rw [e]; exact VcpuRelVmx.congrAL hA h'
  · have h' := h1 e
    rw [e]; exact VcpuRelSvm.congrAL hA h'

end

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P1
open VirtLoopSharp VirtRetypeLoop VirtRetypeInit VirtInitWalk VirtRetFrameV

theorem zOf14 (us : Nat) : zOf 14 us = 15 := by simp [zOf]

set_option maxHeartbeats 4000000 in
/-- **`VcpuCore` across the VCPU retype** (module docstring). -/
theorem VcpuCore.ofRet14 (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : VcpuCore (L := L) V Z H s σ)
    {Z' : XSets} {H' : P1.Heap} {Cs' Ac' : Set U64} {Lst' : U64 → List U64} {D' : Set U64} {s' : S} {a' : A}
    {σ' : Fl4Spec.State Unit} (B' : JAtZB (L := L) arI AR Z' H' Cs' Ac' Lst' D' s' a' σ')
    {xs : U64} {us : Nat} {rb : Fl4Spec.ObjRef} {w : Nat} {dev : Bool} {lo hi : Nat}
    (R : RetWin (L := L) Z.th Z'.th Z.G Z'.G H H' σ σ' s s' (RetWV V Z.th (P1.vHeadA st s) rb.toNat w lo hi)
      (VcpuObj (.archObject .vcpuObj) dev us) xs 14 (.archObject .vcpuObj) us rb w dev)
    (hX : VcpuX (L := L) V rb.toNat w Z' H' Cs' s' σ')
    (hvk : Fl4Spec.virtKind = .vmx ∨ Fl4Spec.virtKind = .svm)
    (hVw : ∀ v ∈ V, v.val + 32768 ≤ rb.toNat ∨ rb.toNat + w * 32768 ≤ v.val)
    (hσw : ∀ o ko, σ.kheap o = some ko → o.toNat + 2 ^ Fl4Spec.objBits ko ≤ rb.toNat ∨ rb.toNat + w * 32768 ≤ o.toNat)
    (hTw : ∀ q kd, Z.th q = some kd → q.val + objSize kd ≤ rb.toNat ∨ rb.toNat + w * 32768 ≤ q.val)
    (hKs : rb.toNat + w * 32768 ≤ (L.ksb s).val ∨ (L.ksb s).val + 304384 ≤ rb.toNat)
    (hfit : rb.toNat + w * 32768 ≤ 2 ^ 64) :
    VcpuCore (L := L) (VsI V rb.toNat w) Z' H' s' σ' := by
  obtain ⟨k, dslot, cj, hk, hAk, ⟨uu, -, hcj⟩, hcw, -, hw, hThX, hSt, hE, hcaps, hout, ⟨σB, o, hA, hO, -, hkc⟩,
    -, -, -, -⟩ := R
  obtain ⟨Vl', E', hVR⟩ := hX
  rw [zOf14] at hk
  have hk' : k = 32768 := by rw [hk]; norm_num
  subst hk'
  have hk0 : thKindN 14 us = none := by unfold thKindN; rw [if_neg (by omega), if_neg (by omega)]
  have hth : Z'.th = Z.th := funext fun q => by rw [hThX.1 q, hk0]; simp
  rw [hth] at Vl'
  rw [hth] at E'
  rw [hth] at hcaps
  have Ly := B.jvLay C.vm
  have Pw := B.jwPl C.vm
  have hhd : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val B.kern.ksbFit
  have hFs := B.retFootV_slot C
  -- old words kept
  have keep : ∀ b : U64, P1.Aligned b → ¬ CrL V rb.toNat w (P1.vHeadA st s) b → ¬ Sched.SlotWd Z.th b →
      L.mem s' b = L.mem s b := fun b hb h1 h2 => hw.2.2 b hb fun h => h.elim h1 h2
  have kTV : ∀ t, Z.th t = some .tcb → L.mem s' (tVcpuA t) = L.mem s (tVcpuA t) ∧
      L.mem s' (P1.stA t) = L.mem s (P1.stA t) := by
    intro t ht
    obtain ⟨e1, e2⟩ := B.tcbVS ht
    have hTt := hTw t _ ht
    simp only [objSize] at hTt
    refine ⟨keep _ (Pw.jw _ (Or.inr (Or.inl ⟨t, ht, rfl⟩))) ?_ (fun h => ((hFs _ h).2.2 t ht).1 rfl),
      keep _ (Pw.sw _ ⟨t, ht, rfl⟩) ?_ (fun h => ((hFs _ h).2.2 t ht).2 rfl)⟩
    · rintro (⟨c1, c2⟩ | e | ⟨v, hv, e, -⟩)
      · omega
      · exact C.vl.hd.2.1 (Or.inr (Or.inl ⟨t, ht, e.symm⟩))
      · have := Ly.vap v hv t _ ht; simp only [objSize] at this; omega
    · rintro (⟨c1, c2⟩ | e | ⟨v, hv, e, -⟩)
      · omega
      · exact C.vl.hd.2.2 ⟨t, ht, e.symm⟩
      · have := Ly.vap v hv t _ ht; simp only [objSize] at this; omega
  have kVT : ∀ v ∈ V, L.mem s' (vTcbA v) = L.mem s (vTcbA v) := by
    intro v hv
    have e := lay_vTcb_val (Ly.vfit v hv).2
    refine keep _ (Pw.jw _ (Or.inr (Or.inr ⟨v, hv, rfl⟩))) ?_ (fun h => by
      rcases (hFs _ h).1 v hv with h' | h' <;> omega)
    rintro (⟨c1, c2⟩ | e' | ⟨v', hv', e', -⟩)
    · rcases hVw v hv with h | h <;> omega
    · exact C.vl.hd.2.1 (Or.inr (Or.inr ⟨v, hv, e'.symm⟩))
    · by_cases hvv : v = v'
      · subst hvv; omega
      · rcases Ly.vv v hv v' hv' hvv with h | h <;> omega
  -- the spec: old VCPUs kept, the window's VCPUs initialised
  have hnc : ∀ p ko, σB.kheap p = some ko → (∀ r cs, ko ≠ .cnode r cs) → σ'.kheap p = some ko := by
    intro p ko hp hn
    rcases hkc p with e | ⟨r, cs, cs', e1, -⟩
    · rw [e, hp]
    · rw [hp] at e1; cases e1; exact absurd rfl (hn r cs)
  have hvk' : ∀ u ∈ V, σ'.kheap u.bv = σ.kheap u.bv := fun u hu => by
    obtain ⟨x, hx⟩ := C.vm.spec u hu
    rw [hx]; exact hnc _ _ (hA.kold hx) (fun _ _ h => by cases h)
  have hwin : ∀ j, j < w → (vI rb.toNat j).bv ∈ regionPtrs rb w 32768 ∧ (vI rb.toNat j).val = rb.toNat + j * 32768 := by
    intro j hj
    have hjk : (j + 1) * 32768 ≤ w * 32768 := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at hjk
    have hv : (vI rb.toNat j).val = rb.toNat + j * 32768 := by
      show (BitVec.ofNat 64 (rb.toNat + j * 32768)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨(mem_regionPtrs rb rb.toNat 32768 w rfl (by norm_num) hfit _).2 ⟨j, hj, hv⟩, hv⟩
  have hnew : ∀ j, j < w → σ'.kheap (vI rb.toNat j).bv = some (.archObj (.vcpu (Fl4Spec.initVcpu Fl4Spec.virtKind))) := by
    intro j hj
    have hq := (hwin j hj).1
    have hB := (hA.new _ ⟨hq, by simp⟩).2
    have e : o (vI rb.toNat j).bv = .archObj (.vcpu (Fl4Spec.initVcpu Fl4Spec.virtKind)) := hO _ hq (by simp)
    rw [e] at hB
    exact hnc _ _ hB (fun _ _ h => by cases h)
  have hback : ∀ p ko, σ'.kheap p = some ko → σ.kheap p = some ko ∨ (∃ r cs cs', σB.kheap p = some (.cnode r cs) ∧
      ko = .cnode r cs') ∨ (∃ j, j < w ∧ p = (vI rb.toNat j).bv ∧ ko = .archObj (.vcpu (Fl4Spec.initVcpu Fl4Spec.virtKind))) := by
    intro p ko hp
    rcases hkc p with e | ⟨r, cs, cs', e1, e2⟩
    · rw [e] at hp
      rcases hA.kback hp with h | ⟨⟨hq, -⟩, e'⟩
      · exact Or.inl h
      · obtain ⟨u, hu, rfl⟩ : ∃ u : U64, NewP rb.toNat 32768 w u ∧ u.bv = p :=
          ⟨⟨p⟩, (mem_regionPtrs rb rb.toNat 32768 w rfl (by norm_num) hfit ⟨p⟩).1 hq, rfl⟩
        obtain ⟨j, hj, hjv⟩ := hu
        refine Or.inr (Or.inr ⟨j, hj, ?_, by rw [e']; exact hO _ hq (by simp)⟩)
        have := (hwin j hj).2
        exact congrArg UScalar.bv (UScalar.eq_of_val_eq (by rw [this, hjv]))
    · rw [hp] at e2; exact Or.inr (Or.inl ⟨r, cs, cs', e1, (Option.some.inj e2)⟩)
  have hfV : ∀ v ∈ VsI V rb.toNat w, v.val % 32768 = 0 ∧ v.val + 32768 ≤ 2 ^ 64 := by
    rintro v (hv | ⟨j, hj, rfl⟩)
    · exact Ly.vfit v hv
    · have := (hwin j hj).2
      have hjk : (j + 1) * 32768 ≤ w * 32768 := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at hjk
      exact ⟨(by rw [this]; omega), (by rw [this]; omega)⟩
  -- the fields
  have Vo : VOnly (VsI V rb.toNat w) σ' := by
    intro p vs hp
    rcases hback p _ hp with h | ⟨r, cs, cs', -, e⟩ | ⟨j, hj, rfl, -⟩
    · obtain ⟨v, hv, e⟩ := C.vo p vs h; exact ⟨v, Or.inl hv, e⟩
    · cases e
    · exact ⟨_, Or.inr ⟨j, hj, rfl⟩, rfl⟩
  have Vr : VRel (VsI V rb.toNat w) σ' (L.mem s') := by
    rintro v (hv | ⟨j, hj, rfl⟩) vs hk'
    · rw [hvk' v hv] at hk'
      have hAL : AgreeAtAL (memW st s) (memW st s') v.bv := agreeAL_of_off (Ly.vfit v hv) hw fun b hb hal => by
        unfold P1.Aligned at hal
        have hfv := Ly.vfit v hv
        rcases hb with (⟨c1, c2⟩ | rfl | ⟨v', hv', e, -⟩) | hb
        · rcases hVw v hv with h | h <;> omega
        · rcases C.vm.ks v hv with h | h <;> omega
        · by_cases hvv : v = v'
          · subst hvv; omega
          · rcases Ly.vv v hv v' hv' hvv with h | h <;> omega
        · rcases (hFs _ hb).1 v hv with h | h <;> omega
      exact vcpuRel_congrAL (vmemW_agreeAL (m := L.mem s) (m' := L.mem s') hAL) (C.vr v hv vs hk')
    · exact vcpuRel_of_at (m := L.mem s') hvk (hfV _ (Or.inr ⟨j, hj, rfl⟩)).1 (hVR j hj) hk'
  have hcap' : ∀ y, IsSlot Z.th y → capV (L.mem s') y = .Null ∨
      (∀ f l o, capV (L.mem s') y ≠ .IoPort f l o) ∨ capV (L.mem s') y = capV (L.mem s) y := by
    intro y hy
    by_cases h0 : capV (L.mem s') y = .Null
    · exact Or.inl h0
    rcases hcaps y hy h0 with ⟨j, hj, rfl⟩ | ⟨-, e | ⟨-, p0, sb0, fi0, fi1, d0, -, e⟩⟩
    · right; left; rw [hcw j hj, hcj]; simp [capsOf]
    · exact Or.inr (Or.inr e)
    · right; left; rw [e]; exact fun _ _ _ h => by cases h
  have hNI : NoIoTcb Z.th (L.mem s') := by
    intro y hy f l o' h
    rcases hcap' y (isSlot_thTcb hy) with h0 | h0 | h0
    · rw [h0] at h; cases h
    · exact absurd h (h0 f l o')
    · rw [h0] at h; exact C.noIoTcb y hy f l o' h
  have Rv : RunVmB (L := L) Z.th s' := by
    intro t ht h8
    rw [(kTV t ht).1]; exact C.rvm t ht (by rw [← (kTV t ht).2]; exact h8)
  have Jv : JVm (L := L) (VsI V rb.toNat w) H' s' σ' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro v (hv | ⟨j, hj, rfl⟩)
      · rw [hvk' v hv]; exact C.vm.spec v hv
      · exact ⟨_, hnew j hj⟩
    · rintro v (hv | ⟨j, hj, rfl⟩)
      · have e := hout_old hout rfl rfl (by norm_num) (C.vm.heap v hv) (by
          simp only [P1.HKind.bits, Nat.reducePow]; exact hVw v hv)
        rw [e]
      · exact hout_new hout ⟨j, hj, (hwin j hj).2⟩ (by simp [newKind])
    · rintro v (hv | ⟨j, hj, rfl⟩)
      · rw [hw.1]; exact C.vm.ks v hv
      · rw [hw.1, (hwin j hj).2]
        have hjk : (j + 1) * 32768 ≤ w * 32768 := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, Nat.one_mul] at hjk
        rcases hKs with h | h <;> omega
    · intro v hv o' ko ho hne
      unfold VcpuApart
      rcases hback o' ko ho with h | ⟨r, cs, cs', e1, rfl⟩ | ⟨j', hj', rfl, rfl⟩
      · rcases hv with hv | ⟨j, hj, rfl⟩
        · exact C.vm.sep v hv o' ko h hne
        · have := (hwin j hj).2
          have hjk : (j + 1) * 32768 ≤ w * 32768 := Nat.mul_le_mul_right _ hj
          rw [Nat.add_mul, Nat.one_mul] at hjk
          rcases hσw o' ko h with h' | h' <;> omega
      · rcases hA.kback e1 with h | ⟨⟨hq, -⟩, e'⟩
        · have hb : Fl4Spec.objBits (.cnode r cs') = Fl4Spec.objBits (.cnode r cs) := by simp [Fl4Spec.objBits]
          rw [hb]
          rcases hv with hv | ⟨j, hj, rfl⟩
          · exact C.vm.sep v hv o' _ h hne
          · have := (hwin j hj).2
            have hjk : (j + 1) * 32768 ≤ w * 32768 := Nat.mul_le_mul_right _ hj
            rw [Nat.add_mul, Nat.one_mul] at hjk
            rcases hσw o' _ h with h' | h' <;> omega
        · have e'' : o o' = .archObj (.vcpu (Fl4Spec.initVcpu Fl4Spec.virtKind)) := hO _ hq (by simp)
          rw [e''] at e'; cases e'
      · have e : (2 : Nat) ^ Fl4Spec.objBits (.archObj (.vcpu (Fl4Spec.initVcpu Fl4Spec.virtKind))) = 32768 := by
          simp [Fl4Spec.objBits, Fl4Spec.archKobjSize]
        rw [e]
        have e1 := (hwin j' hj').2
        have hj1 : (j' + 1) * 32768 ≤ w * 32768 := Nat.mul_le_mul_right _ hj'
        rw [Nat.add_mul, Nat.one_mul] at hj1
        have hv' : (vI rb.toNat j').bv.toNat = rb.toNat + j' * 32768 := e1
        rw [hv']
        rcases hv with hv | ⟨j, hj, rfl⟩
        · rcases hVw v hv with h | h <;> omega
        · have e2 := (hwin j hj).2
          have hj2 : (j + 1) * 32768 ≤ w * 32768 := Nat.mul_le_mul_right _ hj
          rw [Nat.add_mul, Nat.one_mul] at hj2
          have hne' : j ≠ j' := fun e => hne (by rw [e])
          rcases Nat.lt_or_gt_of_ne hne' with hl | hl
          · have : (j + 1) * 32768 ≤ j' * 32768 := Nat.mul_le_mul_right _ hl
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          · have : (j' + 1) * 32768 ≤ j * 32768 := Nat.mul_le_mul_right _ hl
            rw [Nat.add_mul, Nat.one_mul] at this; omega
  -- the window's VCPUs are unbound (gen 42b35: shared by `VBind` and `TCappedM`)
  have hz0 : ∀ j, j < w → L.mem s' (vTcbA (vI rb.toNat j)) = 0#u64 := by
    intro j hj
    rcases E'.back _ (Or.inr ⟨j, hj, rfl⟩) with h | ⟨ht, hv⟩
    · exact h
    · exfalso
      rw [(kTV _ ht).1] at hv
      have e2 := (hwin j hj).2
      have hj2 : (j + 1) * 32768 ≤ w * 32768 := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at hj2
      rcases C.extv.bnd _ ht with h0 | ⟨h1, -⟩
      · rw [h0] at hv
        exact E'.nz _ (Or.inr ⟨j, hj, rfl⟩) hv.symm
      · rw [hv] at h1
        rcases hVw _ h1 with h | h <;> rw [e2] at h <;> omega
  have Vb : VBind (VsI V rb.toNat w) σ' (L.mem s') := by
    rintro v (hv | ⟨j, hj, rfl⟩)
    · obtain ⟨vs, hk', h⟩ := C.vb v hv
      exact ⟨vs, (by rw [hvk' v hv]; exact hk'), (by rw [kVT v hv]; exact h)⟩
    · exact ⟨_, hnew j hj, Or.inl ⟨rfl, hz0 j hj⟩⟩
  -- gen 42b33: `VCappedM` with the window's VCPUs, each capped by its window cap (`VCapped.of_retExp`)
  have hcv : cj = VirtLoopFrame.vcj rb.toNat := by
    rw [hcj]; funext j; simp [capsOf, VirtLoopFrame.vcj, vI]
  rw [hcv] at hE
  obtain ⟨-, ⟨-, -, hM, -, -⟩, -⟩ := B.xtop.rel
  obtain ⟨-, ⟨-, -, hM', -, -⟩, -⟩ := B'.xtop.rel
  exact ⟨(by rw [hth]; exact E'), Vo, Vr, (by rw [hth]; exact hNI), (VirtRngOne.mdbStep_rngOne hSt B.ut C.rngOne).2,
    (by rw [hth]; exact Rv), Jv, (by rw [hth]; exact Vl'), Vb,
    VirtVCapped.VCapped.toM hM' (VirtVCapped.VCapped.of_retExp hE (C.vcap.toG hM)),
    C.tcap.of_chains hM hM' (fun v hv hn => by
      rcases hv with hv | ⟨j, hj, rfl⟩
      · exact ⟨hv, kVT v hv⟩
      · exact absurd (hz0 j hj) hn) hE.keep⟩

/-- **`VmEptState` after the VCPU body's `UtBodyPostB`** (RAM source; module docstring): the spec's outcome, `Ok`, and
`VmEptState (VsI V rb w) X XL` at the state after (`VcpuCore.ofRet14`; `EptCore.ofRet` at type 14, no table added;
the window's facts from the source, `JAtZB.winV`, `winX`, `winFree`, `winKs`, `UtCapP3.pfit`). -/
theorem VmEptState.ofPost14 (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {src : Fl4Spec.CslotPtr} {rs : Bool} {pb rb : Fl4Spec.ObjRef} {us : Nat}
    {slots : List Fl4Spec.CslotPtr} {res : core.result.Result Unit error.Exc × S × A}
    (h : UtBodyPostB (L := L) arI AR Z.th Z.G H s σ 14 (VcpuX (L := L) V rb.toNat slots.length)
      (RetWV V Z.th (P1.vHeadA st s) rb.toNat slots.length) VcpuObj
      (.retype src rs pb rb (.archObject .vcpuObj) us slots false) res)
    (hAs : AbsSlot Z.th src) (hvk : Fl4Spec.virtKind = .vmx ∨ Fl4Spec.virtKind = .svm) :
    ∃ σ', (Fl4Spec.fl4InvokeUntypedV (Z := Unit) (.retype src rs pb rb (.archObject .vcpuObj) us slots false)).run σ =
        ({(.ok (), σ')}, False) ∧
      res.1 = .Ok () ∧ ∃ (Z' : XSets) (H' : P1.Heap) (Cs' Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        VmEptState (L := L) arI (VsI V rb.toNat slots.length) X XL AR Z' H' Cs' Ac' Lst' D' res.2.1 res.2.2 σ' := by
  obtain ⟨σ', hrun, hok, -, Z', H', Cs', Ac', Lst', D', B', -, hX, -, hR⟩ := h
  have R := hR _ _ _ _ _ _ _ _ rfl
  have ez : (2 : Nat) ^ zOf 14 us = 32768 := by rw [zOf14]; norm_num
  obtain ⟨k, -, -, hk, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨p, sb, fi, hsrc, h1, h2⟩, -⟩ := id R
  rw [ez] at hk
  subst hk
  have hcap : capAt (L.mem s) (cslotAddr src) = ok (.Untyped p sb fi false) := by rw [capAt_capV, hsrc]
  have hfit := (J.1.1.utc _ p sb fi false hAs hcap rfl).pfit
  have hW := J.1.1.winFree hAs hcap h1 h2
  have hC := VcpuCore.ofRet14 J.1.1 J.1.2 B' R hX hvk (J.1.1.winV J.1.2.vm hAs hcap h1 h2) hW.1 hW.2.1
    (J.1.1.winKs hAs hcap h1 h2) (by omega)
  have hty : objTypeOf 14 = some (.archObject .vcpuObj) := by simp [objTypeOf, Fl4Spec.archDataToObjType]
  have hE := EptCore.ofRet J.1.1 J.2 R ((J.1.1.retFootE_crl J.2 J.1.2.vm hAs hcap h1 h2).union (J.1.1.retFootE_slot J.2))
    hty (by rw [ez]; exact J.1.1.winX J.2 hAs hcap h1 h2)
    (fun _ q ko hko => by
      unfold VcpuObj at hko; subst hko
      rw [zOf14]; simp [Fl4Spec.objBits, Fl4Spec.archKobjSize])
    (by rw [ez]; omega) (fun h _ => absurd h (by norm_num)) (fun h _ => absurd h (by norm_num))
    (fun h _ => absurd h (by norm_num))
  rw [retTabs_none (Or.inl (by norm_num)), retLvl_none (Or.inl (by norm_num)), Set.empty_union] at hE
  exact ⟨σ', hrun, hok, Z', H', Cs', Ac', Lst', D', ⟨B', hC⟩, hE⟩

end

end

end Fl4Proofs.P3
