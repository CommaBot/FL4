import Fl4Proofs.P3.VmEntryS3Pml4
import Fl4Proofs.P3.VmFrameBatchRestart
import Fl4Proofs.P3.VmEntryS3IoControl

/-!
The native FrameBatch steps of a mapped native PML4 batch in the VM refinement.

* `VmEptState.vsLeafStep`: the VM relation after one native leaf step on a frame slot (a
  `batch_map`, or a deferred `unmap_page_unflushed` with the cleared cap's `set_cap`). The step
  writes the native VSpace words and that slot's two cap words. Guest pools and EPT tables are
  unchanged and VCPU contents are framed, as in the native `JAtZ.batchMapJX` and
  `JAtZ.fbDeferStepJ`, with `JAtZB.vsStepJXB` for the base.
* `VmEptState.batchMapV`: `batch_map` at `VmEptState` against `fbMap`, for a native source cap.
* `VmEptState.fbDeferStepV`: the deferred native unmap and the cleared cap's `set_cap`.
* `VmEptState.delFrameNative`: deleting a native-mapped frame matches `capDeleteVF`.

[P] Uses the existing native VSpace architecture refinement and totality contracts.
No existing statement changed.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open Classical fl4_core Fl4Proofs.P1 Vs Notif Endp Ipc Sched

noncomputable section

variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st] {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}
variable {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac D : Set U64}
variable {Lst : U64 → List U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- The architecture objects used by the VM relation. -/
def VmGuestArch : Fl4Spec.ArchKernelObj → Prop
  | .vcpu _ | .ept _ _ | .asidPool _ => True
  | _ => False

theorem fbNativeMapObject {σ' : Fl4Spec.State Unit} {x : U64} {c : capability.Cap} {m' : U64 → U64}
    (B : XTopAt (L := L) AR Z s a σ) (hK : KFoot σ σ')
    (hF : MapLeafF (L.mem s) m' x c σ σ')
    {a' : A} {s' : S} (B' : XTopAt (L := L) AR Z s' a' σ') :
    ∀ o ao, VmGuestArch ao →
      (σ.kheap o = some (.archObj ao) ↔ σ'.kheap o = some (.archObj ao)) := by
  obtain ⟨-, -, -, asid, pm, q, h0, h20, hfind, hko, hW⟩ := hF
  have hpm := VsPath.of_find B.fin.2.1 h0 h20 hfind
  have nativeTable : ∀ t τ (hP : PtRel Z.L4 Z.L3 Z.L2 Z.L1 t τ),
      ∃ ao, τ.kheap q.bv = some (.archObj ao) ∧ ¬ VmGuestArch ao := by
    intro t τ hP
    rcases hW with h | ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨_, hp⟩ := h.path hpm
      obtain ⟨f, hk, -⟩ := hP.l1 q (hp.mem B.fin.2.1 B.fin.2.2.1 B.fin.2.2.2.1)
      exact ⟨_, hk, id⟩
    · obtain ⟨_, hp⟩ := h.path hpm
      obtain ⟨f, hk, -⟩ := hP.l2 q (hp.mem B.fin.2.1 B.fin.2.2.1 B.fin.2.2.2.1)
      exact ⟨_, hk, id⟩
    · obtain ⟨_, hp⟩ := h.path hpm
      obtain ⟨f, hk, -⟩ := hP.l3 q (hp.mem B.fin.2.1 B.fin.2.2.1 B.fin.2.2.2.1)
      exact ⟨_, hk, id⟩
  intro o ao hao
  constructor
  · intro h
    have hn : (⟨o⟩ : U64) ≠ q := by
      intro e
      have e' := congrArg (fun w : U64 => w.bv) e
      obtain ⟨ap, hq, hnap⟩ := nativeTable _ _ B.fin.2.2.1
      change o = q.bv at e'
      rw [← e', h] at hq
      cases hq
      exact hnap hao
    exact (hko ⟨o⟩ ⟨ao, h⟩ hn).trans h
  · intro h
    refine archKept_of hko hK ?_ h
    intro e
    obtain ⟨ap, hq, hnap⟩ := nativeTable _ _ B'.fin.2.2.1
    rw [← e, h] at hq
    cases hq
    exact hnap hao

theorem fbNativeUnmapObject {σ' : Fl4Spec.State Unit}
    (hK : KFoot σ σ') (hS : ArchShr σ σ') :
    ∀ o ao, VmGuestArch ao →
      (σ.kheap o = some (.archObj ao) ↔ σ'.kheap o = some (.archObj ao)) := by
  intro o ao hao
  have heq : ∀ x y, EntShr x y → (VmGuestArch x ∨ VmGuestArch y) → y = x := by
    rintro x y (rfl | ⟨f, g, rfl, rfl, -⟩ | ⟨f, g, rfl, rfl, -⟩ |
      ⟨f, g, rfl, rfl, -⟩ | ⟨f, g, rfl, rfl, -⟩) h
    · rfl
    all_goals exact False.elim (h.elim id id)
  constructor
  · intro h
    obtain ⟨ao', h', hs⟩ := hS.2 o ao h
    rw [heq _ _ hs (Or.inl hao)] at h'
    exact h'
  · intro h
    by_cases e : σ'.kheap o = σ.kheap o
    · rw [← e]; exact h
    rcases hK.2.2.1 o e with ⟨x, y, hx, hy⟩ | ⟨r, cs, cs', -, -, hy⟩ | ⟨t, t', -, hy⟩
    · obtain ⟨z, hy', hs⟩ := hS.2 o x hx
      rw [h] at hy'
      have ez : ao = z := by cases hy'; rfl
      subst z
      rw [← heq _ _ hs (Or.inr hao)] at hx
      exact hx
    · rw [h] at hy; cases hy
    · rw [h] at hy; cases hy

set_option maxHeartbeats 8000000 in
/-- **The VM relation after a native step that rewrites one frame slot** (module docstring): from
the relation `XTopAt` after, the spec step `VsSFr`, FL4's writes in the slot's two cap words and the
native VSpace words, the frame cap after alike to the native frame before, and the spec's guest
objects and ASID table unchanged. -/
theorem VmEptState.nativeSlotLift [Fl4Proofs.P1.PlainStore st]
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {pc : U64} {r : Nat} (hpc : Z.th pc = some (.cnode r)) {idx : List Bool} (hidx : idx.length = r)
    {p rt fa fv : U64} {sz : capability.FrameSize} {d mp ep : Bool}
    (hc : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Frame p sz rt d mp ep fa fv))
    (hn : NativeCap (.Frame p sz rt d mp ep fa fv))
    {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (hX' : XTopAt (L := L) AR Z s' a' σ') (F : VsSFr σ σ')
    (hW : P1.WritesIn st s s' (VsXW Z (L.ksb s) (cslotAddr (pc.bv, idx))))
    (hSF : SlotFoot Z.th (L.mem s) (L.mem s') (cslotAddr (pc.bv, idx)))
    (hLk : VsLike (capV (L.mem s') (cslotAddr (pc.bv, idx))) (.Frame p sz rt d mp ep fa fv))
    (hpostF : IsFrameC (capV (L.mem s') (cslotAddr (pc.bv, idx))))
    (hvn : Z.vx = ∅ → VsNamed Z.th (L.mem s') (L.ksb s'))
    (harch : ∀ o ao, VmGuestArch ao →
      (σ.kheap o = some (.archObj ao) ↔ σ'.kheap o = some (.archObj ao)))
    (hat : σ'.archState.x64AsidTable = σ.archState.x64AsidTable) :
    VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s' a' σ' ∧
      ∀ y, IsSlot Z.th y → y ≠ cslotAddr (pc.bv, idx) → capV (L.mem s') y = capV (L.mem s) y := by
  obtain ⟨⟨B, Cv⟩, C⟩ := J
  set c : capability.Cap := .Frame p sz rt d mp ep fa fv with hcf
  set x := cslotAddr (pc.bv, idx) with hxdef
  have hks' : L.ksb s' = L.ksb s := hW.1
  have hA0 : AbsSlot Z.th (pc.bv, idx) := ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
  have hxsl : IsSlot Z.th x := hA0.isSlot
  have hcv0 : capV (L.mem s) x = c := capV_of_capAt hc
  have hu : isUt c = false := rfl
  -- the slots
  have hcap : ∀ y, IsSlot Z.th y → y ≠ x → capV (L.mem s') y = capV (L.mem s) y := by
    intro y hy hne
    obtain ⟨-, -, h⟩ := hSF y hy
    unfold capV; rw [(h hne).1, (h hne).2]
  have Ap : VsApart (L := L) Z H Cs s := ⟨B.scOut⟩
  have hw1 := B.vsc x hxsl
  rw [hcv0] at hw1
  have hvc : VsSlotsW Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 (L.mem s') := by
    intro y hy
    by_cases e : y = x
    · rw [e]
      exact (hLk.2 _ _ _ _ _ (hw1.okTab trivial)).toW
    · rw [hcap y hy e]
      exact B.vsc y hy
  have hsh : shape (capV (L.mem s') x) = shape (capV (L.mem s) x) := by
    rw [hcv0]; exact hLk.1.1
  have B' : JAtZB (L := L) arI AR Z H Cs Ac Lst D s' a' σ' :=
    B.vsStepJXB Ap hpc hidx (TabsArch.empty σ) (L3' := Z.L3) (L2' := Z.L2) (L1' := Z.L1) hX' F
      (hW.mono fun _ h => Or.inl h) hcap hsh (by rw [hcv0]; exact hLk.1.2.1)
      (hcv0 ▸ hu) (fun y hy => ⟨(hSF y hy).1, (hSF y hy).2.1⟩) hvc
      ⟨subset_rfl, subset_rfl, subset_rfl⟩ hvn
  have sw : ∀ b, (b = x ∨ b = wordOf x 8#u64) → SlotWd Z.th b := by
    rintro b (rfl | rfl)
    · exact ⟨x, hxsl, 0#u64, Or.inl rfl, by rw [wordOf_zero]⟩
    · exact ⟨x, hxsl, 8#u64, Or.inr (Or.inl rfl), rfl⟩
  have nV : ∀ u ∈ V, ∀ b, VsXW Z (L.ksb s) x b → b.val < u.val ∨ u.val + 32768 ≤ b.val := by
    intro u hu b hb
    rcases hb with hb | hb
    · obtain ⟨vx, hvx⟩ := Cv.vm.spec u hu
      have := B.vsW_apart (t := u) (n := 32768) (fun o ko hk hne => Cv.vm.sep u hu o ko hk hne) (Cv.vm.ks u hu)
        (fun q hq e => by
          obtain ⟨ao, hk, -, -, hnv⟩ := B.vsFrSpec hq
          rw [e, hvx] at hk; cases hk; exact hnv vx rfl) hb
      omega
    · exact B.slotWd_vcpu Cv.vm (sw b hb) u hu
  have nX : ∀ b, VsXW Z (L.ksb s) x b → ∀ t ∈ X, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
    intro b hb t ht
    rcases hb with hb | hb
    · obtain ⟨es, hxe, -⟩ := C.rel.obj t ht
      have := B.vsW_apart (t := t) (n := 4096) (fun o ko hk hne => C.sep t ht o ko hk hne) (C.ks t ht)
        (fun q hq e => by
          obtain ⟨ao, hk, -, hne, -⟩ := B.vsFrSpec hq
          rw [e, hxe] at hk; cases hk; exact hne _ es rfl) hb
      omega
    · exact JAtZB.slotWd_ept B C b (sw b hb) t ht
  have hv : VKeep (L := L) Z.th s s' := by
    intro t ht
    have htT := B.thT t ht
    obtain ⟨Q, R0, hcq, -⟩ := B.xtop.fin.1.1.1.lists
    have hT := hcq.tcbs
    have ev := tVcpuA_val hT htT
    refine hW.mem_eq (tVcpuA_aligned hT htT) fun hb => ?_
    rcases hb with hb | hb
    · have hP1 := B.xtop.fin.1.2
      have hO : OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ (tVcpuA t) :=
        Or.inr (Or.inr (Or.inl ⟨t, htT, by omega, by omega⟩))
      have hvo : VObj Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 (L.ksb s) (tVcpuA t) := by
        rcases hb with ⟨q, hq, i, hi, e⟩ | h
        · rw [e]; exact table_vobj hP1.pt hq hi _
        · exact vsWrite_vobj hP1.vs h
      exact hP1.disj _ hO hvo
    · exact B.slotWd_tcb (sw _ hb) ht (by omega) (by omega) rfl
  have hpostN : NativeCap (capV (L.mem s') x) := hn.of_vtF hLk.1.2.2.2
  obtain ⟨pp, ss, rr, dd, mm, ee, aa, vv, hpost⟩ :
      ∃ pp ss rr dd mm ee aa vv, capV (L.mem s') x = .Frame pp ss rr dd mm ee aa vv := by
    generalize h : capV (L.mem s') x = c' at hpostF ⊢
    cases c' <;> first | exact False.elim hpostF | exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  have hvk : ∀ u ∈ V, σ'.kheap u.bv = σ.kheap u.bv := by
    intro u hu
    obtain ⟨v, h⟩ := Cv.vm.spec u hu
    exact ((harch u.bv (.vcpu v) trivial).mp h).trans h.symm
  have hrv : ∀ o x', σ'.kheap o = some (.tcb x') → x'.tcbState = .runningVM →
      ∃ x, σ.kheap o = some (.tcb x) ∧ x.tcbState = .runningVM := fun o x' ho hx => by
    rcases F.kh o with e | ⟨a0, a1, -, h1, -⟩ | ⟨r', cs0, cs1, -, h1⟩ | ⟨y0, y1, h0, h1, hco⟩
    · exact ⟨x', by rw [← e]; exact ho, hx⟩
    · rw [h1] at ho; cases ho
    · rw [h1] at ho; cases ho
    · rw [h1] at ho; cases ho; exact ⟨y0, h0, by rw [← hco.1]; exact hx⟩
  have hnv : ∀ p (vs : Fl4Spec.VcpuState), σ'.kheap p = some (.archObj (.vcpu vs)) →
      σ.kheap p = some (.archObj (.vcpu vs)) := fun o v => (harch o (.vcpu v) trivial).mpr
  have hsz : ∀ o ko', σ'.kheap o = some ko' → ∃ ko, σ.kheap o = some ko ∧
      Fl4Spec.objBits ko' = Fl4Spec.objBits ko := by
    intro o ko' ho
    obtain ⟨ko, hk, ht⟩ := F.ksz o ko' ho
    exact ⟨ko, hk, (objBits_of_aType ht).symm⟩
  have hcs' : ∀ y, IsSlot Z.th y → capV (L.mem s') y = capV (L.mem s) y ∨
      (shape (capV (L.mem s') y) = shape (capV (L.mem s) y) ∧ VcpuCapV V (capV (L.mem s') y) ∧
        ∀ f l o, capV (L.mem s') y ≠ .IoPort f l o) := by
    intro y hy
    by_cases e : y = x
    · subst y
      refine Or.inr ⟨hsh, ?_⟩
      rw [hpost]
      exact ⟨trivial, fun _ _ _ e => by cases e⟩
    · exact Or.inl (hcap y hy e)
  have Cv' : VcpuCore (L := L) V Z H s' σ' :=
    Cv.ofWG B B' hW hcs' nV (fun b hb => by
      rcases hb with hb | hb
      · exact B.vsW_head hb
      · exact B.slotWd_head (sw b hb)) hv hvk hsz hrv hnv
  have hEptSlot : EptSlotStep Z.th Z.th (L.mem s) (L.mem s') := by
    intro t ht
    have h := cnode_slot_ne_tcb B.xtop.rel.1 hpc hidx ht 5 (by decide)
    exact Or.inr (Or.inr ⟨ht, hcap _ (isSlot_eptSlot ht) h.symm⟩)
  have hck : ∀ y, IsSlot Z.th y → ∀ p l a v mm, capV (L.mem s) y = .Ept p l mm a v →
      capV (L.mem s') y = .Ept p l mm a v := by
    intro y hy p l a v mm h
    have hne : y ≠ x := by
      intro e
      rw [e, hcv0, hcf] at h
      cases h
    exact (hcap y hy hne).trans h
  have hcb : ∀ y, IsSlot Z.th y → ∀ p l a v mm, capV (L.mem s') y = .Ept p l mm a v →
      capV (L.mem s) y = .Ept p l mm a v := by
    intro y hy p l a v mm h
    have hne : y ≠ x := by
      intro e
      rw [e, hpost] at h
      cases h
    exact (hcap y hy hne).symm.trans h
  have hpools : ∀ hi lo e, PoolAt σ' hi lo e → PoolAt σ hi lo e := by
    rintro hi lo e ⟨pool, f, htab, hpool, hent⟩
    exact ⟨pool, f, by rw [← hat]; exact htab, (harch pool (.asidPool f) trivial).mpr hpool, hent⟩
  have hepts : ∀ o l es, σ'.kheap o = some (.archObj (.ept l es)) →
      σ.kheap o = some (.archObj (.ept l es)) := fun o l es => (harch o (.ept l es) trivial).mpr
  have hnm := C.named.frameA hat (fun hi lo e he _ => hpools hi lo e he) hepts
    (fun y p l a v hy h _ => ⟨y, hy, hck y hy p l a v true h⟩)
    (fun y p l mm a v hy h => ⟨y, hy, hcb y hy p l a v mm h⟩)
    (fun _ _ _ _ _ _ y p l a v hy _ hl h => ⟨y, l, a, v, hy, hl, hck y hy p l a v true h⟩)
  have hEx : JExtEpt (L := L) X Z.th s' := by
    refine ⟨fun y hy => ?_, ⟨fun y hy p l a v h => C.exte.vtop.1 y hy p l a v (hcb y hy p l a v true h), ?_⟩,
      fun y hy p l a v h => C.exte.anz y hy p l a v (hcb y hy p l a v true h)⟩
    · by_cases e : y = x
      · rw [e, hpost]; trivial
      · rw [hcap y hy e]; exact C.exte.cap y hy
    · intro y hy p sz r d a v h
      by_cases e : y = x
      · have hN := hpostN
        rw [← e, h] at hN
        exact (hN ⟨rfl, rfl⟩).elim
      · rw [hcap y hy e] at h
        exact C.exte.vtop.2 y hy p sz r d a v h
  have C' : EptCore (L := L) X XL Z.th s' σ' := by
    refine C.frame hW nX
      (fun y hy p l a v mm h => ⟨hy, hcb y hy p l a v mm h⟩) hEx
      (fun t ht => ?_) (fun o l es h => ⟨l, es, hepts o l es h⟩)
      (fun e ⟨hi, p, f, lo, htab, hk, hl⟩ => (hpools hi lo e ⟨p, f, htab, hk, hl⟩).guest)
      hsz hEptSlot hnm
    obtain ⟨es, hk, -⟩ := C.rel.obj t ht
    exact ((harch t.bv (.ept (XL t) es) trivial).mp hk).trans hk.symm
  exact ⟨⟨⟨B', Cv'⟩, C'⟩, hcap⟩


set_option maxHeartbeats 8000000 in
/-- **The VM relation after one native leaf step on a frame slot** (module docstring): the
outputs of a native `*_rel` leaf lemma (`batch_map_rel`, or `unmap_unflushed_rel` and the cleared
cap's `set_cap`) at a native frame cap of the selected CNode slot. -/
theorem VmEptState.vsLeafStep [Fl4Proofs.P1.PlainStore st]
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {pc : U64} {r : Nat} (hpc : Z.th pc = some (.cnode r)) {idx : List Bool} (hidx : idx.length = r)
    {p rt fa fv : U64} {sz : capability.FrameSize} {d mp ep : Bool}
    (hc : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Frame p sz rt d mp ep fa fv))
    (hn : NativeCap (.Frame p sz rt d mp ep fa fv))
    {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (hSRq : FootSR st (TopSR st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR) s
      (VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s) s' a' σ')
    (hSt' : StateRel Z.th (L.mem s') σ') (hSV' : SlotsValid Z.th (L.mem s'))
    (hR' : VsRel Z.P (L.mem s') (L.ksb s') σ') (hPt' : PtRel Z.L4 Z.L3 Z.L2 Z.L1 (L.mem s') σ')
    (hSF : SlotFoot Z.th (L.mem s) (L.mem s') (cslotAddr (pc.bv, idx)))
    (hLk : VsLike (capV (L.mem s') (cslotAddr (pc.bv, idx))) (.Frame p sz rt d mp ep fa fv))
    (hK : KFoot σ σ') (F : VsSFr σ σ')
    (hLeaf : MapLeafF (L.mem s) (L.mem s') (cslotAddr (pc.bv, idx)) (.Frame p sz rt d mp ep fa fv) σ σ' ∨
      UnmapLeafF (L.mem s') (cslotAddr (pc.bv, idx)) (.Frame p sz rt d mp ep fa fv) σ σ')
    (hZ0 : ZNoBlk Z.th (L.mem s) (L.ksb s)) :
    VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s' a' σ' ∧
      P1.WritesIn st s s' (VsXW Z (L.ksb s) (cslotAddr (pc.bv, idx))) ∧
      FbFootK (L := L) Z s s' ∧ CnSlotsKept (L := L) Z.th s s' ∧ ZNoBlk Z.th (L.mem s') (L.ksb s') := by
  obtain ⟨⟨B, Cv⟩, C⟩ := J
  set c : capability.Cap := .Frame p sz rt d mp ep fa fv with hcf
  set x := cslotAddr (pc.bv, idx) with hxdef
  have hX := B.xtop
  obtain ⟨hS, hR, hPt, hPI, hCur⟩ := id hX.fin
  obtain ⟨hPl, hCR, hFI, hDR, hMO, hIA, -⟩ := id hX.rel
  have hA0 : AbsSlot Z.th (pc.bv, idx) := ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
  have hxsl : IsSlot Z.th x := hA0.isSlot
  have hcv0 : capV (L.mem s) x = c := capV_of_capAt hc
  have hu : isUt c = false := rfl
  obtain ⟨hCR', hFI', hMO'⟩ := crelM_after hCR hFI hMO hc hSt' hSV' hSF hLk hK hu
  obtain ⟨hTS', hW0⟩ := id hSRq
  have hks' : L.ksb s' = L.ksb s := hW0.1
  obtain ⟨⟨hSch', hEp', hNt', -⟩, -⟩ := id hTS'
  have hIpc' : IpcRel Z.N Z.T Z.E Z.R Z.B (L.mem s') σ' := IpcRel.of hNt' hEp' (sched_sc hSch')
  -- the TCBs' state words and the action word, pinned
  have pinS : ∀ t, Z.th t = some .tcb → L.mem s' (P1.stA t) = L.mem s (P1.stA t) := by
    intro t ht
    have htT := B.thT t ht
    obtain ⟨y1, hk1, hR1⟩ := B.xtop.ipc.tcb t htT
    obtain ⟨y, hky, hRy⟩ := hIpc'.tcb t htT
    obtain ⟨y', hy', hc'⟩ := F.tcbF hk1
    rw [hky] at hy'; cases hy'
    have h1 : (L.mem s' (tStA t)).val = (L.mem s (tStA t)).val := by rw [hRy.st, hR1.st, hc'.st]
    rw [stA_tStA]; exact UScalar.eq_of_val_eq h1
  have pinA : L.mem s' (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) =
      L.mem s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) := by
    have a1 := B.xtop.fin.1.1.1.act
    have a2 := hSch'.act
    rw [F.act] at a2
    have e := ActRel.det a2 a1
    obtain ⟨Q, R, hcq, -⟩ := B.xtop.fin.1.1.1.lists
    unfold nodeW at e
    rw [P1.nodeAt_of_ksb hks', ← hcq.cur] at e
    exact e
  -- FL4's writes in `VsXW`
  have hW : P1.WritesIn st s s' (VsXW Z (L.ksb s) x) := by
    refine ⟨hks', hW0.2.1, fun b hb hn => ?_⟩
    have hslw : ∀ y, IsSlot Z.th y → ∀ k : U64, Off k → b = wordOf y k → L.mem s' b = L.mem s b := by
      intro y hy k hk e
      subst e
      obtain ⟨h16, h24, hne⟩ := hSF y hy
      rcases hk with rfl | rfl | rfl | rfl
      · by_cases ex : y = x
        · exact (hn (Or.inr (Or.inl (by rw [wordOf_zero, ex])))).elim
        · rw [wordOf_zero]; exact (hne ex).1
      · by_cases ex : y = x
        · exact (hn (Or.inr (Or.inr (by rw [ex])))).elim
        · exact (hne ex).2
      · exact h16
      · exact h24
    by_cases hb0 : VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s b
    · rcases hb0 with ⟨y, hy, e | e⟩ | ⟨y, k, hy, hk, e⟩ | hpt | ⟨t, ht, e⟩ | e
      · exact hslw y hy 0#u64 (Or.inl rfl) (by rw [wordOf_zero]; exact e)
      · exact hslw y hy 8#u64 (Or.inr (Or.inl rfl)) e
      · exact hslw y hy k hk e
      · exact (hn (Or.inl (Or.inl hpt))).elim
      · subst e; exact pinS t ht
      · subst e; exact pinA
    · exact hW0.2.2 b hb hb0
  -- the domain schedule's words (in `OObj`, so outside `VsXW`)
  have hD' : DomRel (L.mem s') (L.ksb s') σ' := by
    rw [hks']
    refine DomRel.frame hDR (fun o ho => ?_) F.dl F.dsi
    have ho' : o.val < 256 ∧ o.val % 8 = 0 := by
      simp only [domOffs, List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hal := ksW_al B.kern.ksbFit B.kern.ksbAl ho'.1 ho'.2
    have hv := ksW_val (kb := L.ksb s) (o := o) (by have := B.kern.ksbFit; omega)
    exact hW.mem_eq hal fun hb => hS.2.disj _ (Or.inr (Or.inl ⟨by omega, by omega, Or.inl (by omega)⟩))
      (vsxw_vobj hPl hS.2.vs hS.2.pt hxsl hb)
  have hFXT := vs_x_afterT hS hPI hCur hSRq hR' hPt' hCR' hFI' hMO' hK
  have hFXR := FinXT.toXR Z.G hX.esa hIA.dom hFXT hD'
  have hX' : XTopAt (L := L) AR Z s' a' σ' := by
    obtain ⟨hFin, ⟨G0, hPl', -, -, hD, -, hIA', hSA⟩, hE⟩ := hFXR
    obtain ⟨⟨⟨hSch, hEp, hNt, -⟩, -⟩, -⟩ := id hFin
    exact ⟨hFin, ⟨hPl', hCR', hFI', hD, by rw [hks']; exact hMO', hIA', hSA⟩, IpcRel.of hNt hEp (sched_sc hSch), hE⟩
  have hvn : Z.vx = ∅ → VsNamed Z.th (L.mem s') (L.ksb s') := fun hvx => by
    have hR'' : VsRel Z.P (L.mem s') (L.ksb s) σ' := by rw [← hks']; exact hR'
    rw [hks']
    exact hLeaf.elim
      (fun h => (B.carry.vsNamed hvx).ofMapLeafF B.vsc B.xtop.fin.2.1 B.xtop.fin.2.2.1
        B.xtop.fin.2.2.2.1 hR'' hPt' hcv0 hSF h)
      (fun h => (B.carry.vsNamed hvx).ofUnmapLeafF B.vsc B.xtop.fin.2.1 B.xtop.fin.2.2.1
        B.xtop.fin.2.2.2.1 hR'' hPt' hcv0 hSF h)
  have harch : ∀ o ao, VmGuestArch ao →
      (σ.kheap o = some (.archObj ao) ↔ σ'.kheap o = some (.archObj ao)) :=
    hLeaf.elim (fun h => fbNativeMapObject B.xtop hK h hX') (fun h => fbNativeUnmapObject hK h.2.2)
  have hat : σ'.archState.x64AsidTable = σ.archState.x64AsidTable :=
    hLeaf.elim (fun h => h.2.2.1) (fun h => h.2.2.1)
  have hpostF : IsFrameC (capV (L.mem s') x) := hLeaf.elim (fun h => h.2.1) (fun h => h.2.1)
  obtain ⟨J', hcap⟩ := VmEptState.nativeSlotLift ⟨⟨B, Cv⟩, C⟩ hpc hidx hc hn hX' F hW hSF hLk hpostF hvn harch hat
  have Ap : VsApart (L := L) Z H Cs s := ⟨B.scOut⟩
  obtain ⟨pp, ss, rr, dd, mm, ee, aa, vv, hpost⟩ :
      ∃ pp ss rr dd mm ee aa vv, capV (L.mem s') x = .Frame pp ss rr dd mm ee aa vv := by
    generalize h : capV (L.mem s') x = c' at hpostF ⊢
    cases c' <;> first | exact False.elim hpostF | exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  -- the batch's own frames
  have hFK : FbFootK (L := L) Z s s' := by
    refine ⟨fun t ht g => ?_, fun wp hw => ?_⟩
    · have hta : P1.TcbAddr t := B.ip.e.tcb t ht
      have hr := regA_val hta (regIdx_lt g)
      have hrl := regIdx_lt g
      have hal := hta.align
      simp only [Nat.reducePow] at hal
      exact hW.mem_eq (by unfold P1.Aligned; rw [hr]; omega) fun hb => by
        rcases B.vsxObjW Ap hpc hidx hb (B.zH.1 t ht) (fun _ e => by cases e) with e | e <;>
          (try simp only [P1.HKind.bits, Nat.reducePow] at e) <;> omega
    · have hal : P1.Aligned wp.1 := (hS.2.ep.balign wp hw).1
      exact hW.mem_eq hal fun hb => hS.2.disj _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨wp, hw, le_refl _, by omega⟩)))))))
        (vsxw_vobj hPl hS.2.vs hS.2.pt hxsl hb)
  have hCSK : CnSlotsKept (L := L) Z.th s s' := by
    intro y hy p' r' gs' g' hy'
    by_cases e : y = x
    · rw [e, hcv0, hcf] at hy'; cases hy'
    · rw [hcap y hy e]; exact hy'
  exact ⟨J', hW, hFK, hCSK,
    hZ0.ofSlot hks' (fun _ _ _ h => by rw [hpost] at h; cases h) hcap⟩

set_option maxHeartbeats 8000000 in
/-- **`batch_map` at `VmEptState`** (module docstring): for a native source cap, an `fbMap`
outcome of the same kind; on success the VM relation, the batch's loop frames and the CNode slots
after. -/
theorem VmEptState.batchMapV [Fl4Proofs.P1.PlainStore st] (hA : ArchRefines arI AR)
    {τ : Fl4Spec.State Unit} (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a τ)
    {pc : U64} {r : Nat} (hpc : Z.th pc = some (.cnode r)) {idx : List Bool} (hidx : idx.length = r)
    {c : capability.Cap} (hc : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok c) (hnat : NativeCap c)
    {p1 as1 : U64} (has1 : as1 ≠ 0#u64) (has2 : as1.val < 2 ^ 20)
    (hf : ExceptT.run (Fl4Spec.findVspaceForAsid (Z := Unit) as1.bv) τ = ({(.ok p1.bv, τ)}, False))
    (op depth a1 cr a2 : U64) (dd : Bool) (cn dcn : capability.Cap) (a0 : U64)
    (b : Fl4Spec.Fl4FrameBatchInvocation) (hbv : b.vspace = p1.bv) (hba : b.asid = as1.bv)
    (hbm : b.mapRights = a1.bv) (hbat : b.attr = a2.bv) (hZ0 : ZNoBlk Z.th (L.mem s) (L.ksb s)) :
    vspace.batch_map st arI s a (cslotAddr (pc.bv, idx)) ⟨p1, as1, op, depth, a1, cr, a2, dd, cn, dcn⟩ a0 ⦃ res =>
      (∃ e e', res.1 = .Err e ∧ MapErrRel e e' ∧
        ExceptT.run (Fl4Spec.fbMap (Z := Unit) b (pc.bv, idx) a0.bv) τ = ({(.error e', τ)}, False) ∧
        res.2.1 = s ∧ res.2.2 = a) ∨
      (res.1 = .Ok () ∧ ∃ τ1, ((.ok (), τ1) : Except Fl4Spec.SyscallError Unit × Fl4Spec.State Unit) ∈
          (ExceptT.run (Fl4Spec.fbMap (Z := Unit) b (pc.bv, idx) a0.bv) τ).1 ∧
        VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D res.2.1 res.2.2 τ1 ∧ FbKeep τ τ1 ∧
        FbFootK (L := L) Z s res.2.1 ∧ CnSlotsKept (L := L) Z.th s res.2.1 ∧
        ZNoBlk Z.th (L.mem res.2.1) (L.ksb res.2.1)) ⦄ := by
  have B := J.1.1
  have hX := B.xtop
  obtain ⟨hS, hR, hPt, hPI, hCur⟩ := id hX.fin
  obtain ⟨hPl, hCR, hFI, hDR, hMO, hIA, -⟩ := id hX.rel
  obtain ⟨hSt, hSV, -, -, -⟩ := id hCR
  have hA0 : AbsSlot Z.th (pc.bv, idx) := ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
  have hxsl : IsSlot Z.th (cslotAddr (pc.bv, idx)) := hA0.isSlot
  have hcv0 : capV (L.mem s) (cslotAddr (pc.bv, idx)) = c := capV_of_capAt hc
  have hok : ∀ p sz rt d m e fa fv, c = .Frame p sz rt d m e fa fv → VCapOK Z.P Z.L4 Z.L3 Z.L2 Z.L1 c := by
    intro p sz rt d m e fa fv he
    have h := B.vsc _ hxsl
    rw [hcv0] at h
    subst he
    exact h.okTab trivial
  have hp1 : p1 ∈ Z.L4 := fb_root_L4 hR hPI has1 hf
  have hH : VsFrameHyps st A arI Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 (FootSR st (TopSR st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1
      Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR) s (VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s)) :=
    (vsFrameHyps_top hA).foot (s0 := s) (W := VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s) (fun _ h => h) hS.2.pl
  have hHL : VsFrameHypsL st A arI Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 (FootSR st (TopSR st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1
      Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR) s (VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s)) :=
    (vsFrameHypsL_top hA).foot (s0 := s) (W := VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s) (fun _ h => h) hS.2.pl
  refine WP.spec_mono (batch_map_rel hH hHL s a τ hS.2.pl hS.2.vs hS.2.sd hS.2.pt hS.2.ps hS.2.pv hS.2.po
    hSt hSV hR hPt ⟨hS, P1.WritesIn.refl _ _⟩ hpc hidx hc hok hnat hp1 has1 has2 hf op depth a1 cr a2 dd cn dcn a0
    b hbv hba hbm hbat) ?_
  rintro ⟨r0, s', a'⟩ (⟨e, e', h1, h2, h3, h4, h5⟩ | ⟨h1, σ', hmem, ⟨pi, hpi⟩, hSt', hSV', hR', hPt', hSRq, hSF, hLk,
    hK, hFK, -, hML, cp, csz, crt, cd, cm, ce, cfa, cfv, hcf⟩)
  · exact Or.inl ⟨e, e', h1, h2, h3, h4, h5⟩
  try simp only at h1 hSt' hSV' hR' hPt' hSRq hSF hLk hML ⊢
  subst hcf
  have F : VsSFr τ σ' := VsSFr.of_fk (fv_performPageInvocation pi) hpi
  obtain ⟨J', -, hFF, hCSK, hZ'⟩ :=
    J.vsLeafStep hpc hidx hc hnat hSRq hSt' hSV' hR' hPt' hSF hLk hK F (Or.inl hML) hZ0
  exact Or.inr ⟨h1, σ', hmem, J', hFK, hFF, hCSK, hZ'⟩

set_option maxHeartbeats 8000000 in
/-- **The deferred native unmap and the cleared cap's `set_cap` at `VmEptState`** (module
docstring; `JAtZ.fbDeferStepJ`'s spec step and frames). -/
theorem VmEptState.fbDeferStepV [Fl4Proofs.P1.PlainStore st] (hA : ArchRefines arI AR)
    {τ : Fl4Spec.State Unit} (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a τ)
    {pc : U64} {idx : List Bool} (hpc : Z.th pc = some (.cnode idx.length)) {p : U64} {sz : capability.FrameSize}
    {rt asd va : U64}
    (hc : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Frame p sz rt false true false asd va))
    {root : U64} (hfv : ExceptT.run (Fl4Spec.findVspaceForAsid (Z := Unit) asd.bv) τ = ({(.ok root.bv, τ)}, False))
    {b2 : Bool} {sU s' : S}
    (hu : vspace.unmap_page_unflushed st s root sz va p = ok (b2, sU))
    (hs : obj.Slot.set_cap st (cslotAddr (pc.bv, idx)) sU (.Frame p sz rt false false false 0#u64 0#u64) = ok s')
    (hZ0 : ZNoBlk Z.th (L.mem s) (L.ksb s)) :
    ∃ τu σ' : Fl4Spec.State Unit,
      (b2, τu) ∈ (Fl4Spec.unmapPageUnflushed (Z := Unit) (frameSizeOf sz) root.bv va.bv p.bv τ).1 ∧
      ((), σ') ∈ (Fl4Spec.setCap (Z := Unit) (.archObjectCap (.pageCap false p.bv (vmRightsOf rt) .vmNoMap
        (frameSizeOf sz) none)) (pc.bv, idx) τu).1 ∧
      VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s' a σ' ∧ L.ksb s' = L.ksb s ∧ FbKeep τ σ' ∧
      σ'.machineState.underlyingMemory = τ.machineState.underlyingMemory ∧ CnSlotsKept (L := L) Z.th s s' ∧
      FbFootK (L := L) Z s s' ∧ ZNoBlk Z.th (L.mem s') (L.ksb s') ∧
      capAt (L.mem s') (cslotAddr (pc.bv, idx)) = ok (.Frame p sz rt false false false 0#u64 0#u64) := by
  set c : capability.Cap := .Frame p sz rt false true false asd va with hcf
  have hidx : idx.length = idx.length := rfl
  have B := J.1.1
  have hX := B.xtop
  obtain ⟨hS, hR, hPt, hPI, hCur⟩ := id hX.fin
  obtain ⟨hPl, hCR, hFI, hDR, hMO, hIA, -⟩ := id hX.rel
  obtain ⟨hSt, hSV, -, -, -⟩ := id hCR
  have hA0 : AbsSlot Z.th (pc.bv, idx) := ⟨pc, rfl, Or.inl hpc⟩
  have hxsl : IsSlot Z.th (cslotAddr (pc.bv, idx)) := hA0.isSlot
  have hcv0 : capV (L.mem s) (cslotAddr (pc.bv, idx)) = c := capV_of_capAt hc
  have hok : VCapOK Z.P Z.L4 Z.L3 Z.L2 Z.L1 c := by
    have h := B.vsc _ hxsl
    rw [hcv0] at h
    exact h.okTab trivial
  have hasd : asd ≠ 0#u64 := hok.1 rfl
  have hvu : UserV va := hok.2.2 rfl
  have hr1 : root ∈ Z.L4 := fb_root_L4 hR hPI hasd hfv
  have hHU : VsUnmapPageHyps st A arI Z.L3 Z.L2 Z.L1 (FootSR st (TopSR st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1
      Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR) s (VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s)) :=
    (vsUnmapPageHyps_top hA).foot (s0 := s) (W := VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s) (fun _ h => h)
  have hHF : VsFrameHyps st A arI Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 (FootSR st (TopSR st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1
      Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR) s (VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s)) :=
    (vsFrameHyps_top hA).foot (s0 := s) (W := VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s) (fun _ h => h) hS.2.pl
  -- the deferred unmap
  have h1 := unmap_unflushed_rel (th := Z.th) (P := Z.P) (L4 := Z.L4) hHU s a τ hS.2.pl hS.2.pt hS.2.ps hS.2.vs hS.2.pv
    ⟨⟨hS, P1.WritesIn.refl _ _⟩, hSt, hSV, hR, hPt⟩ sz root va p hr1 hvu
  rw [hu, WP.spec_ok] at h1
  obtain ⟨τu, hmu, hshape, ⟨hSu, hStu, hSVu, hRu, hPtu⟩, hksu, hKu, hASu, hWu⟩ := h1
  dsimp only at hmu hSu hStu hSVu hRu hPtu hksu hWu
  -- the cleared cap's `set_cap`
  obtain ⟨cs, hkc, hwf, -⟩ := hSt.cnode pc _ hpc
  have hkcu : τu.kheap pc.bv = some (.cnode idx.length cs) := by
    rcases hshape with e | ⟨q, ao, ao', hq, -, -, e⟩
    · rw [e]; exact hkc
    · have hpq : pc.bv ≠ q := fun e' => by rw [e', hq] at hkc; cases hkc
      rw [e, Notif.updK_kheap, Function.update_of_ne hpq]; exact hkc
  obtain ⟨cS, aS, hcS, hcaS, hgS⟩ := hSt.slot_cap (Z := Unit) (sl := (pc.bv, idx)) (p := pc) rfl hpc
  rw [hc] at hcS; cases eq_of_ok_eq hcS
  have hfw : CapWf c := hcaS.1
  have hfe : EncWf c := by have h := hc; rw [capAt_words] at h; exact decode_encWf h
  have hfcv : CapValid Z.th c :=
    hSV.cnode pc _ hpc (blVal 0 idx) (blVal_lt idx) _
      (by rw [show slotAddr pc.bv (BitVec.ofNat 64 (blVal 0 idx)) = cslotAddr (pc.bv, idx) from
        (slotAddr_ofBl pc idx).symm]; exact hc)
  set nc : Fl4Spec.Cap := .archObjectCap (.pageCap false p.bv (vmRightsOf rt) .vmNoMap (frameSizeOf sz) none) with hnc
  have hca : CapRel (.Frame p sz rt false false false 0#u64 0#u64) nc := ⟨hfw, rfl⟩
  have hew : EncWf (.Frame p sz rt false false false 0#u64 0#u64) := ⟨hfe.1, hfe.2.1, by decide, by decide⟩
  have h2 := WP.spec_and (set_cap_refines Z.th sU τu hStu hSVu hS.2.pl hpc rfl _ _ hca (by exact hfcv) hew)
    (WP.spec_and (set_cap_spec (L := L) _ sU _) (set_cap_foot hS.2.pl hxsl sU _ hew))
  rw [hs, WP.spec_ok] at h2
  obtain ⟨⟨σ5, hsc, hSt', hSV', -, -, -, hfr5⟩, hs5, hF5, hcv5⟩ := h2
  have hsc' := hsc
  rw [setCap_cnode nc hkcu hwf rfl] at hsc
  have hσ5 : σ5 = setCnodeSlot τu pc.bv idx.length cs idx nc := by
    have := congrArg Prod.fst hsc
    simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, true_and] at this
    exact this.symm
  subst hσ5
  set σ' := setCnodeSlot τu pc.bv idx.length cs idx nc with hσ'
  have hxs : IsSlotAt Z.th pc (blVal 0 idx) := Or.inl ⟨idx.length, hpc, blVal_lt idx⟩
  have hx0 : cslotAddr (pc.bv, idx) = slotOf pc (blVal 0 idx) := slotAddr_ofBl pc idx
  have hks5 : L.ksb s' = L.ksb sU := by rw [hs5]; simp
  have hks' : L.ksb s' = L.ksb s := hks5.trans hksu
  have hWs : P1.WritesIn st sU s' (SlotW Z.th) := by
    refine ⟨by rw [hs5]; simp, by rw [hs5]; simp, fun b hb hn => ?_⟩
    obtain ⟨h1, h2⟩ := ne_slot_words hS.2.pl hxs hn
    exact hfr5 b hb (by rw [hx0]; exact h1) (by rw [hx0]; exact h2)
  have hSRq := hHF.capStable _ _ a _ _ hSu hWs ⟨pc.bv, idx.length, cs, idx, nc, hkcu, rfl⟩
  have hR' : VsRel Z.P (L.mem s') (L.ksb s') σ' := by
    have hfrV : ∀ b, VsWrite Z.P (L.ksb s) b → L.mem s' b = L.mem sU b := by
      intro b hb
      obtain ⟨h1, h2⟩ := ne_slot_words hS.2.pl hxs (hS.2.sd b hb)
      exact hfr5 b (hb.aligned hS.2.vs) (by rw [hx0]; exact h1) (by rw [hx0]; exact h2)
    have hpools : ∀ q ∈ Z.P, σ'.kheap q.bv = τu.kheap q.bv := by
      intro q hq
      obtain ⟨g, hg, -⟩ := hRu.pool q hq
      have : q.bv ≠ pc.bv := kheap_ne hg hkcu (fun _ h1 h2 => by subst h1; cases h2)
      simp [hσ', setCnodeSlot, this]
    rw [hks5]; rw [hksu] at hRu ⊢
    exact hRu.frame hfrV rfl hpools
  have hPt' : PtRel Z.L4 Z.L3 Z.L2 Z.L1 (L.mem s') σ' := by
    refine hPtu.frame (fun b hb => ?_) (fun q hq => ?_)
    · obtain ⟨h1, h2⟩ := ne_slot_words hS.2.pl hxs (hS.2.ps b hb)
      exact hfr5 b (hb.aligned hS.2.pt) (by rw [hx0]; exact h1) (by rw [hx0]; exact h2)
    · obtain ⟨ao, hao⟩ := hPtu.arch hq
      have : q.bv ≠ pc.bv := kheap_ne hao hkcu (fun _ h1 h2 => by subst h1; cases h2)
      simp [hσ', setCnodeSlot, this]
  have hK : KFoot τ σ' := hKu.trans (KFoot.cnode hkcu hwf idx nc)
  have hSF : SlotFoot Z.th (L.mem s) (L.mem s') (cslotAddr (pc.bv, idx)) :=
    (SlotFoot.of_writes hS.2.pl hWu (fun b hb => hS.2.po b hb) _).trans hF5
  have hLk : VsLike (capV (L.mem s') (cslotAddr (pc.bv, idx))) c := by
    rw [hcv5]
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun P L4 L3 L2 L1 h => ?_⟩
    rw [hcf] at h
    simp only [VCapOK] at h ⊢
    exact ⟨fun e => absurd e (by decide), h.2.1, fun e => absurd e (by decide)⟩
  have F : VsSFr τ σ' := vsSFr_defer hshape hkcu hwf rfl
  have hUL : Vs.UnmapLeafF (L.mem s') (cslotAddr (pc.bv, idx)) c τ σ' :=
    ⟨True.intro, by rw [hcv5]; exact True.intro,
      Vs.ArchShr.keep_right hASu (Vs.cnode_keep hkcu idx nc).1 (Vs.cnode_keep hkcu idx nc).2⟩
  obtain ⟨J', -, hFF, hCSK, hZ'⟩ := J.vsLeafStep hpc hidx hc (by simp [NativeCap]) hSRq hSt' hSV' hR' hPt' hSF hLk
    hK F (Or.inr hUL) hZ0
  have hKs : FbKeep τ σ' := fbKeep_defer hshape hkcu
  have hum : σ'.machineState.underlyingMemory = τ.machineState.underlyingMemory := by
    rcases hshape with e | ⟨q, ao, ao', -, -, -, e⟩ <;> rw [hσ', e] <;> rfl
  refine ⟨τu, σ', hmu, by rw [hsc']; exact Set.mem_singleton _, J', hks', hKs, hum, hCSK, hFF, hZ', ?_⟩
  rw [capAt_capV]; exact congrArg ok hcv5

set_option maxHeartbeats 4000000 in
/-- **Deleting a native-mapped frame** matches the VM-aware finaliser and empties the slot while
keeping the VM relation. [P] Native architecture refinement. -/
theorem VmEptState.delFrameNative [P1.PlainStore st]
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hRef : ArchRefines arI AR)
    {sl : Fl4Spec.CslotPtr} {p rt asid va : U64} {sz : capability.FrameSize} {dev : Bool}
    (hAs : AbsSlot Z.th sl) (hc : capAt (L.mem s) (cslotAddr sl) = ok (.Frame p sz rt dev true false asid va)) :
    cdt.delete st arI s a (cslotAddr sl) true ⦃ r => r.1 = .Ok () ∧
      ∃ σ' G' Ac' Lst' D', (.ok (), σ') ∈ ((Fl4Spec.capDeleteVF (Z := Unit) sl).run σ).1 ∧
        VmEptState (L := L) arI V X XL AR (Z.mv G' Z.vs) H Cs Ac' Lst' D' r.2.1 r.2.2 σ' ∧
        capV (L.mem r.2.1) (cslotAddr sl) = .Null ∧
        (∀ y, IsSlot Z.th y → y ≠ cslotAddr sl → capV (L.mem r.2.1) y = capV (L.mem s) y) ∧
        L.ksb r.2.1 = L.ksb s ⦄ := by
  let c := capability.Cap.Frame p sz rt dev true false asid va
  have B := J.1.1
  have hR := B.xtop.rel.2.1.1
  have hDS : DState (L := L) Z.th s σ Z.G := ⟨B.xtop.rel.2.1, B.del, B.xtop.rel.2.2.1⟩
  obtain ⟨fin, hfin, -, -⟩ := finalHyp_full Z.th B.xtop.rel.1 s σ Z.G sl c hDS hAs hc (by simp [c])
  obtain ⟨⟨⟨rem, cl⟩, s1, a1⟩, hf, hrem, -, hwf, σ1, hm, ⟨E, J1, hE⟩, -, hSS, hks⟩ :=
    spec_exists (J.finVsK arI hRef hDS hAs hc (fun _ _ h => by cases h) rfl ⟨_, rfl⟩ fin
      (Or.inr ⟨p, sz, rt, dev, false, asid, va, rfl⟩))
  change rem = .Null at hrem
  subst rem
  have hE' : E = Z.vx := hE.resolve_right (fun ⟨_, _, e⟩ => by cases e)
  subst E
  have hclose : absCap cl = .nullCap := by
    change ((Fl4Spec.Cap.nullCap, absCap cl), σ1) ∈
      ((Fl4Spec.unmapPage (Z := Unit) (frameSizeOf sz) asid.bv va.bv p.bv >>= fun _ =>
        pure (Fl4Spec.Cap.nullCap, Fl4Spec.Cap.nullCap)) σ).1 at hm
    obtain ⟨_, _, hr⟩ := hm
    exact (Prod.mk.inj (Prod.mk.inj (Set.mem_singleton_iff.1 hr)).1).2
  have hcl := (absCap_eq_null hwf).1 hclose
  subst hcl
  have hfc : ((.nullCap, .nullCap), σ1) ∈
      (Fl4Spec.finaliseCapVF (Z := Unit) (absCap c) (decide (Fl4Spec.isFinalCap' (absCap c) σ)) σ).1 := by
    rw [VirtF13.finaliseCapVF_eq _ _ id]
    exact hm
  have hcv1 : capV (L.mem s1) (cslotAddr sl) = .Frame p sz rt dev true false asid va := by
    rw [hSS.capV hAs.isSlot, capV_of_capAt hc]
  have hap0 : FrApartH H c := by
    have h := J1.1.1.cobj hAs.isSlot
    rw [hcv1] at h
    exact h
  refine WP.spec_mono (JAtZB.delStep arI hAs hc hR (by simp [c]) (by simp [c, absCap])
    (Or.inr hap0) (fun _ h => h) rfl hfin hf hfc J1.1.1 hSS) ?_
  rintro ⟨r1, s2, a2⟩ ⟨hr, σ2, G2, Ac', Lst', D', hdel, B2, hks2, hw2, hcn2, hmS, hnull, hoth⟩
  refine ⟨hr, σ2, G2, Ac', Lst', D', hdel, ⟨⟨B2, J1.1.2.ofEmpty J1.1.1 hw2 hoth hnull ?_ ?_ hmS hcn2⟩,
    J1.2.ofEmpty J1.1.1 hw2 hoth hnull hcn2 ?_ ?_⟩, hnull,
    fun y hy hne => (hoth y hy hne).trans (hSS.capV hy), hks2.trans hks⟩
  · intro v h
    rw [hcv1] at h
    cases h
  · intro t h
    rw [hcv1] at h
    cases h
  · intro p l asid va h _
    rw [hcv1] at h
    cases h
  · intro p l asid va h _
    rw [hcv1] at h
    cases h

/-- The CNode slots after deleting a frame slot. -/
private theorem fbCnKeptOfDel {sl : Fl4Spec.CslotPtr} {c : capability.Cap} {s' : S}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok c) (hnc : ∀ p r gs g, c ≠ .CNode p r gs g)
    (hslot : ∀ y, IsSlot Z.th y → y ≠ cslotAddr sl → capV (L.mem s') y = capV (L.mem s) y) :
    CnSlotsKept (L := L) Z.th s s' := by
  intro y hy pp rad gs guard hcap
  by_cases hne : y = cslotAddr sl
  · subst y
    rw [capV_of_capAt hc] at hcap
    exact (hnc _ _ _ _ hcap).elim
  · exact (hslot y hy hne).trans hcap

set_option maxHeartbeats 16000000 in
/-- **One DELETE entry at `FbMidVE`** (module docstring): the target lookup, a null slot, a
non-frame cap, an unmapped or EPT-mapped frame (`FbMidVE.offOrEptDelete`), a native-mapped frame
deleted directly (`VmEptState.delFrameNative`), and the deferred native unmap of a frame in the
batch's ASID followed by the unmapped frame's delete. -/
theorem FbMidVE.deleteEntry [P1.PlainStore st] {ct buf : U64} {args : List U64}
    {τ : Fl4Spec.State Unit} {bt : vspace.Batch} {b : Fl4Spec.Fl4FrameBatchInvocation}
    (C : FbCtx σ Z.th args bt b) (hct : ct ∈ Z.T) (hbm : buf ≠ 0#u64 → ∃ sp, BufMap Z.B buf sp)
    (mid : FbMidVE (L := L) arI V X XL AR Z H Cs σ ct buf args bt s a τ)
    (hRef : ArchRefines arI AR) (hAT : P0.ArchTotal arI) (hKD : MRKeepD arI AR)
    (hopC : bt.op ≠ vspace.frame_batch.COPY_MAP) (hopR : bt.op ≠ vspace.frame_batch.REMAP)
    (w : Fl4Spec.Data × Fl4Spec.Data × Fl4Spec.Data) (w0 w1 w2 : U64) (hw0 : w0.bv = w.1) (df : Bool) :
    vspace.frame_batch_entry st arI s a bt w0 w1 w2 df ⦃ r => FbEntryWithPost Fl4Spec.capDeleteVF
      (FbMidVE (L := L) arI V X XL AR Z H Cs σ ct buf args bt) b w τ df r ⦄ := by
  have hbop : b.op = .delete := by
    cases e : b.op
    · exact absurd (C.hopC.2 e) hopC
    · exact absurd (C.hopR.2 e) hopR
    · rfl
  obtain ⟨G, E, Ac0, Lst0, D0, J⟩ := mid.rel
  obtain ⟨hR, hV, -, -, -⟩ := J.1.1.xtop.rel.2.1
  obtain ⟨rl, hrl, e, he, hrel⟩ := spec_exists (lookup_slot_for_cnode_op_refines (Z := Unit) Z.th s τ hR hV false
    bt.cnode b.cnode ⟨C.hcw, C.hbc.symm⟩ C.hcv w0 bt.depth)
  have hlk : (Fl4Spec.lookupTargetSlot (Z := Unit) b.cnode (Fl4Spec.dataToCptr w.1) b.depth).run τ =
      ({(e, τ)}, False) := by
    rw [← hw0, C.hdep]; exact he
  have hlt : cspace.lookup_target_slot st s bt.cnode w0 bt.depth = ok rl := hrl
  cases rl with
  | Err err =>
    cases e with
    | ok _ => exact hrel.elim
    | error e' =>
      unfold vspace.frame_batch_entry
      rw [if_neg hopC, if_neg hopR, hlt]
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
        core.convert.FromSame.from, bind_ok, bind_tc_ok, WP.spec_ok]
      refine ⟨τ, mid, Or.inr ⟨err, rfl, rfl, ?_⟩⟩
      cases err with
      | Sys e1 =>
        show error.SysError.code e1 ⦃ _ ⦄
        exact WP.spec_mono (code_fb (Or.inl hrel)) fun c hc => by
          rw [hc]; exact fbEntryWith_del_lookupErr hbop (by rw [hlk]; exact Set.mem_singleton _)
      | _ => cases e' <;> exact hrel.elim
  | Ok sl0 =>
    cases e with
    | error _ => exact hrel.elim
    | ok sl =>
      obtain ⟨rfl, pp, hpp1, hpp, -⟩ := hrel
      have hlkm : (Except.ok sl, τ) ∈ ((Fl4Spec.lookupTargetSlot (Z := Unit) b.cnode (Fl4Spec.dataToCptr w.1)
          b.depth).run τ).1 := by rw [hlk]; exact Set.mem_singleton _
      have hAs : AbsSlot Z.th sl := ⟨pp, hpp1, Or.inl hpp⟩
      obtain ⟨c, ac, hc, hca, hg⟩ := hR.slot_cap (Z := Unit) hpp1 hpp
      have hac : ac = absCap c := hca.abs
      subst hac
      have hgm : (absCap c, τ) ∈ (Fl4Spec.getCap (Z := Unit) sl τ).1 := by rw [hg]; exact Set.mem_singleton _
      by_cases hoe : ∃ p sz rt dv mp ep asd va, c = .Frame p sz rt dv mp ep asd va ∧ (mp = true → ep = true)
      · obtain ⟨p, sz, rt, dv, mp, ep, asd, va, rfl, hept⟩ := hoe
        exact FbMidVE.offOrEptDelete C hct hbm mid hRef hAT hKD hbop hopC hopR hAs hlt hlkm hc hept
      unfold vspace.frame_batch_entry
      rw [if_neg hopC, if_neg hopR, hlt]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [slot_cap_eq, hc]; simp only [bind_ok]
      by_cases hcn : c = .Null
      · subst hcn
        rw [cap_is_null_null]; simp only [bind_ok, ↓reduceIte, WP.spec_ok]
        exact ⟨τ, mid, Or.inl ⟨rfl, false, fbEntryWith_del_null hbop hlkm hgm, by simp⟩⟩
      rw [cap_is_null_ne hcn]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      have hacn : absCap c ≠ .nullCap := fun h => hcn ((absCap_eq_null hca.1).1 h)
      by_cases hfr : ∃ p sz rt dv mp ep asd va, c = .Frame p sz rt dv mp ep asd va
      swap
      · have ho : vspace.as_frame c = ok none := by
          cases c <;> first | rfl | exact absurd ⟨_, _, _, _, _, _, _, _, rfl⟩ hfr
        rw [ho]; simp only [bind_ok, error.illegal, WP.spec_ok]
        refine ⟨τ, mid, Or.inr ⟨_, rfl, rfl, ?_⟩⟩
        show error.SysError.code .IllegalOperation ⦃ _ ⦄
        refine WP.spec_mono (code_fb (e' := .illegalOperation) (Or.inl trivial)) fun cc hcc => ?_
        rw [hcc]
        refine fbEntryWith_del_other hbop hlkm hgm hacn fun dev p R mt sz m h => ?_
        cases c <;> simp [absCap] at h
        exact hfr ⟨_, _, _, _, _, _, _, _, rfl⟩
      obtain ⟨p, sz, rt, dv, mp, ep, asd, va, rfl⟩ := hfr
      have hmp : mp = true := by
        cases mp
        · exact absurd ⟨p, sz, rt, dv, false, ep, asd, va, rfl, fun h => by cases h⟩ hoe
        · rfl
      have hep : ep = false := by
        cases ep
        · rfl
        · exact absurd ⟨p, sz, rt, dv, mp, true, asd, va, rfl, fun _ => rfl⟩ hoe
      subst hmp hep
      simp only [vspace.as_frame, bind_ok]
      have hdd := C.hdd
      have hba := C.hba
      have hpos : bt.asid.bv > 0 := by
        have h := C.h0
        show 0 < bt.asid.bv.toNat
        exact Nat.pos_of_ne_zero (fun e => h (UScalar.eq_of_val_eq (by simpa using e)))
      have hcN : ∀ q r gs g, capability.Cap.Frame p sz rt dv true false asd va ≠ .CNode q r gs g :=
        fun _ _ _ _ h => by cases h
      split_ifs with k1 k2 k3
      all_goals first
        | (obtain ⟨⟨b2, sU⟩, hu, -⟩ := spec_exists (P0.vspace.unmap_page_unflushed.p0 st s bt.root sz va p L.total)
           rw [hu]
           have k1' : bt.defer_delete = true := by assumption
           have k4 : ¬ dv = true := by assumption
           have k5 : asd = bt.asid := by assumption
           have k4' : dv = false := by simpa using k4
           subst k4' k5
           try simp only [bind_ok]
           fbj_red
           obtain ⟨sS, hs, -⟩ := spec_exists (P0.obj.Slot.set_cap.p0 st (cslotAddr sl) sU
             (.Frame p sz rt false false false 0#u64 0#u64) L.total)
           have hfv := mid.keep.findVs hpos C.hf
           obtain ⟨sa, idx⟩ := sl
           simp only at hpp1 hpp
           subst hpp1
           obtain ⟨τu, τs, hmu, hms, J1, hks1, hK1, hum1, hCK1, -, hZ1, hc1⟩ :=
             J.fbDeferStepV hRef hpp hc hfv hu hs mid.znb
           have hdf : b.deferDelete = true ∧
               (if true then (if false then Fl4Spec.VMMapType.vmEptMap else .vmVSpaceMap) else .vmNoMap) =
                 .vmVSpaceMap ∧ false = false ∧ bt.asid.bv = b.asid := ⟨by rw [hdd]; exact k1', rfl, rfl, hba.symm⟩
           have hAs' : AbsSlot Z.th (pp.bv, idx) := hAs
           cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hs] <;> fbj_red <;>
           refine WP.spec_bind (J1.delFrame hRef hAs' hc1 (fun h => by cases h) (fun _ => ⟨L.total, hAT, hKD⟩)) ?_ <;>
           rintro ⟨r1, s4, a4⟩ ⟨hr1, τ1, G', Ac', Lst', D', hd, J', hnull, hslot, hks4⟩ <;>
           fbj_red <;>
           (obtain ⟨c9, a9, hc9, hca9, hg9⟩ := (J1.1.1.xtop.rel.2.1.1).slot_cap (Z := Unit) (sl := (pp.bv, idx))
               (p := pp) rfl hpp
            rw [hc1] at hc9; cases eq_of_ok_eq hc9
            have hac9 : a9 = absCap (.Frame p sz rt false false false 0#u64 0#u64) := hca9.abs
            subst hac9
            have hcap9 := (SInvU.getCap_capAt (show (absCap (.Frame p sz rt false false false 0#u64 0#u64), τs) ∈
              (Fl4Spec.getCap (Z := Unit) (pp.bv, idx) τs).1 by rw [hg9]; exact Set.mem_singleton _)).2
            obtain ⟨hK2, hum2⟩ := fbKeep_capDeleteVF_frame hcap9 (fun h => by cases h) hd
            have hrel' : ∃ G E Ac Lst D, VmEptState (L := L) arI V X XL AR (Z.mv G E) H Cs Ac Lst D
                s4 a4 τ1 := ⟨G', E, Ac', Lst', D', J'⟩
            have hFF := FbFootK.of_relB arI J.1.1 J'.1.1 rfl rfl (hK1.trans hK2) (hum2.trans hum1)
            have hCK2 : CnSlotsKept (L := L) Z.th sS s4 :=
              fbCnKeptOfDel (s := sS) hc1 (fun _ _ _ _ h => by cases h) hslot
            have hZ4 := hZ1.ofSlot hks4 (fun _ _ _ h => by rw [hnull] at h; cases h) hslot
            refine (WP.spec_ok _).2 ⟨τ1, FbMidVE.step C hct hbm mid hrel' (hK1.trans hK2) hFF (hCK1.trans hCK2) hZ4,
              Or.inl ⟨hr1, _, fbEntryWith_del_frameD hbop hlkm hgm hdf (by rw [C.hbv]; exact hmu) hms hd,
                by simp⟩⟩))
        | (have hnot : ¬ (bt.defer_delete = true ∧ dv = false ∧ asd = bt.asid) := by
             rintro ⟨q1, q2, q3⟩; simp_all
           try simp only [bind_ok]
           fbj_red
           refine WP.spec_bind (J.delFrameNative hRef hAs hc) ?_
           rintro ⟨r1, s4, a4⟩ ⟨hr1, σ', G', Ac', Lst', D', hd, J', hnull, hslot, hks4⟩
           fbj_red
           have hcA := (SInvU.getCap_capAt hgm).2
           obtain ⟨hK', hum'⟩ := fbKeep_capDeleteVF_frame hcA (fun h => by cases h) hd
           have hndP : ∀ asid' vaddr, (if true then some (asd.bv, va.bv) else none) = some (asid', vaddr) →
               ¬ (b.deferDelete = true ∧ (if true then (if false then Fl4Spec.VMMapType.vmEptMap else .vmVSpaceMap)
                 else .vmNoMap) = .vmVSpaceMap ∧ dv = false ∧ asid' = b.asid) := by
             intro a' v hm ⟨h1, _, h3, h4⟩
             simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
             obtain ⟨rfl, rfl⟩ := hm
             exact hnot ⟨by rw [← hdd]; exact h1, h3, P1.eq_of_bv (h4.trans hba)⟩
           have hrel' : ∃ G E Ac Lst D, VmEptState (L := L) arI V X XL AR (Z.mv G E) H Cs Ac Lst D
               s4 a4 σ' := ⟨G', E, Ac', Lst', D', J'⟩
           have hFF : FbFootK (L := L) (Z.mv G E) s s4 := FbFootK.of_relB arI J.1.1 J'.1.1 rfl rfl hK' hum'
           exact (WP.spec_ok _).2 ⟨σ', FbMidVE.step C hct hbm mid hrel' hK'
             hFF (fbCnKeptOfDel hc hcN hslot)
             (mid.znb.ofSlot hks4 (fun _ _ _ h => by rw [hnull] at h; cases h) hslot),
             Or.inl ⟨hr1, false, fbEntryWith_del_frame hbop hlkm hgm hndP hd, by simp⟩⟩)

/-- A COPY_MAP or REMAP entry does not use the DELETE finaliser. -/
theorem fbEntryWith_ne_delete {del : Fl4Spec.CslotPtr → Fl4Spec.PMonad Unit Unit}
    {b : Fl4Spec.Fl4FrameBatchInvocation} (h : b.op ≠ .delete) (w : Fl4Spec.Data × Fl4Spec.Data × Fl4Spec.Data) :
    Fl4Spec.fbEntryWith (Z := Unit) del b w = Fl4Spec.fbEntry b w := by
  show Fl4Spec.fbEntryWith del b w = Fl4Spec.fbEntryWith Fl4Spec.capDelete b w
  unfold Fl4Spec.fbEntryWith
  split
  · rfl
  · rfl
  · rename_i hd; exact absurd hd h

set_option maxHeartbeats 4000000 in
/-- **`batch_map` of a non-native source cap**: FL4 and the spec both reject it with
`InvalidCapability 0`, the state unchanged (a VCPU, EPT or owned I/O-port cap is no frame; an
EPT-mapped frame is rejected before the map). -/
theorem VmEptState.batchMapNonNative {τ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a τ)
    {pc : U64} {r : Nat} (hpc : Z.th pc = some (.cnode r)) {idx : List Bool} (hidx : idx.length = r)
    {c : capability.Cap} (hc : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok c) (hnn : ¬ NativeCap c)
    (bt : vspace.Batch) (b : Fl4Spec.Fl4FrameBatchInvocation) (a0 : U64) :
    vspace.batch_map st arI s a (cslotAddr (pc.bv, idx)) bt a0 ⦃ res => ∃ e e', res.1 = .Err e ∧ MapErrRel e e' ∧
        ExceptT.run (Fl4Spec.fbMap (Z := Unit) b (pc.bv, idx) a0.bv) τ = ({(.error e', τ)}, False) ∧
        res.2.1 = s ∧ res.2.2 = a ⦄ := by
  obtain ⟨hSt, -, -, -, -⟩ := J.1.1.xtop.rel.2.1
  obtain ⟨cS, aS, hcS, hcaS, hgS⟩ := hSt.slot_cap (Z := Unit) (sl := (pc.bv, idx)) (p := pc) rfl
    (by simpa [hidx] using hpc)
  rw [hc] at hcS; cases eq_of_ok_eq hcS
  rw [hcaS.abs] at hgS
  unfold vspace.batch_map
  rw [slot_cap_eq, hc]
  cases c with
  | Frame ptr sz rt dev mp ep fa fv =>
    have hme : mp = true ∧ ep = true := by
      by_contra h
      exact hnn h
    obtain ⟨rfl, rfl⟩ := hme
    simp only [bind_ok, vspace.as_frame, ↓reduceIte, error.invalid_cap]
    exact (WP.spec_ok _).2 ⟨_, .invalidCapability 0, rfl, Or.inl (Or.inr ⟨0#u64, rfl, rfl⟩), fbMap_ept hgS, rfl, rfl⟩
  | _ =>
    first
      | exact absurd trivial hnn
      | (simp only [bind_ok, vspace.as_frame, error.invalid_cap]
         exact (WP.spec_ok _).2 ⟨_, .invalidCapability 0, rfl, Or.inl (Or.inr ⟨0#u64, rfl, rfl⟩),
           fbMap_nonPage hgS (fun _ _ _ _ _ _ h => by simp [absCap] at h), rfl, rfl⟩)

/-- **`batch_map` at `VmEptState` for any source cap** (`batchMapV` or `batchMapNonNative`). -/
theorem VmEptState.batchMapAny [Fl4Proofs.P1.PlainStore st] (hA : ArchRefines arI AR)
    {τ : Fl4Spec.State Unit} (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a τ)
    {pc : U64} {r : Nat} (hpc : Z.th pc = some (.cnode r)) {idx : List Bool} (hidx : idx.length = r)
    {c : capability.Cap} (hc : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok c)
    {p1 as1 : U64} (has1 : as1 ≠ 0#u64) (has2 : as1.val < 2 ^ 20)
    (hf : ExceptT.run (Fl4Spec.findVspaceForAsid (Z := Unit) as1.bv) τ = ({(.ok p1.bv, τ)}, False))
    (op depth a1 cr a2 : U64) (dd : Bool) (cn dcn : capability.Cap) (a0 : U64)
    (b : Fl4Spec.Fl4FrameBatchInvocation) (hbv : b.vspace = p1.bv) (hba : b.asid = as1.bv)
    (hbm : b.mapRights = a1.bv) (hbat : b.attr = a2.bv) (hZ0 : ZNoBlk Z.th (L.mem s) (L.ksb s)) :
    vspace.batch_map st arI s a (cslotAddr (pc.bv, idx)) ⟨p1, as1, op, depth, a1, cr, a2, dd, cn, dcn⟩ a0 ⦃ res =>
      (∃ e e', res.1 = .Err e ∧ MapErrRel e e' ∧
        ExceptT.run (Fl4Spec.fbMap (Z := Unit) b (pc.bv, idx) a0.bv) τ = ({(.error e', τ)}, False) ∧
        res.2.1 = s ∧ res.2.2 = a) ∨
      (res.1 = .Ok () ∧ ∃ τ1, ((.ok (), τ1) : Except Fl4Spec.SyscallError Unit × Fl4Spec.State Unit) ∈
          (ExceptT.run (Fl4Spec.fbMap (Z := Unit) b (pc.bv, idx) a0.bv) τ).1 ∧
        VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D res.2.1 res.2.2 τ1 ∧ FbKeep τ τ1 ∧
        FbFootK (L := L) Z s res.2.1 ∧ CnSlotsKept (L := L) Z.th s res.2.1 ∧
        ZNoBlk Z.th (L.mem res.2.1) (L.ksb res.2.1)) ⦄ := by
  by_cases hnat : NativeCap c
  · exact J.batchMapV hA hpc hidx hc hnat has1 has2 hf op depth a1 cr a2 dd cn dcn a0 b hbv hba hbm hbat hZ0
  · exact WP.spec_mono (J.batchMapNonNative hpc hidx hc hnat _ b a0) fun _ h => Or.inl h

set_option maxHeartbeats 8000000 in
/-- **One REMAP entry at `FbMidVE`** (module docstring): the source lookup, then `batch_map`
against `fbMap` (`VmEptState.batchMapAny`). -/
theorem FbMidVE.remapEntry [P1.PlainStore st] {ct buf : U64} {args : List U64}
    {τ : Fl4Spec.State Unit} {bt : vspace.Batch} {b : Fl4Spec.Fl4FrameBatchInvocation}
    (C : FbCtx σ Z.th args bt b) (hct : ct ∈ Z.T) (hbm : buf ≠ 0#u64 → ∃ sp, BufMap Z.B buf sp)
    (mid : FbMidVE (L := L) arI V X XL AR Z H Cs σ ct buf args bt s a τ)
    (hRef : ArchRefines arI AR)
    (hopC : bt.op ≠ vspace.frame_batch.COPY_MAP) (hopR : bt.op = vspace.frame_batch.REMAP)
    (w : Fl4Spec.Data × Fl4Spec.Data × Fl4Spec.Data) (w0 w1 w2 : U64) (hw0 : w0.bv = w.1) (hw1 : w1.bv = w.2.1)
    (df : Bool) :
    vspace.frame_batch_entry st arI s a bt w0 w1 w2 df ⦃ r => FbEntryWithPost Fl4Spec.capDeleteVF
      (FbMidVE (L := L) arI V X XL AR Z H Cs σ ct buf args bt) b w τ df r ⦄ := by
  have hbop : b.op = .remap := C.hopR.1 hopR
  have hE : Fl4Spec.fbEntryWith (Z := Unit) Fl4Spec.capDeleteVF b w = _ :=
    (fbEntryWith_ne_delete (by rw [hbop]; decide) w).trans (fbEntry_remap hbop w)
  have hpos : bt.asid.bv > 0 := by
    have h := C.h0
    show 0 < bt.asid.bv.toNat
    exact Nat.pos_of_ne_zero (fun e => h (UScalar.eq_of_val_eq (by simpa using e)))
  have hf : ExceptT.run (Fl4Spec.findVspaceForAsid (Z := Unit) bt.asid.bv) τ = ({(.ok bt.root.bv, τ)}, False) :=
    mid.keep.findVs hpos C.hf
  obtain ⟨G, E, Ac0, Lst0, D0, J⟩ := mid.rel
  obtain ⟨hSt, hSV, -, -, -⟩ := J.1.1.xtop.rel.2.1
  obtain ⟨p1, as1, op, depth, a1, cr, a2, dd, cn, dcn⟩ := bt
  unfold vspace.frame_batch_entry
  simp only at hopC hopR ⊢
  rw [if_neg hopC, if_pos hopR, lookup_source_eq]
  refine WP.spec_bind (lookup_slot_for_cnode_op_refines (Z := Unit) Z.th s τ hSt hSV true cn (absCap cn)
    ⟨C.hcw, rfl⟩ C.hcv w0 depth) ?_
  rintro r1 ⟨e1, he1, hrel1⟩
  have hls : ExceptT.run (Fl4Spec.lookupSourceSlot (Z := Unit) b.cnode (Fl4Spec.dataToCptr w.1) b.depth) τ =
      ({(e1, τ)}, False) := by rw [C.hbc, C.hdep, ← hw0]; exact he1
  cases r1 with
  | Err e =>
    cases e1 with
    | ok _ => exact hrel1.elim
    | error e' =>
      simp only [fbr_branch_err, bind_ok, fbr_fromResidual]
      refine (WP.spec_ok _).2 ⟨τ, mid, Or.inr ⟨e, rfl, rfl, ?_⟩⟩
      have hrun : ((Fl4Spec.fbEntryWith (Z := Unit) Fl4Spec.capDeleteVF b w).run τ) =
          ({(.error (Fl4Spec.msgFromSyscallError e').1, τ)}, False) := by
        rw [hE]; exact runE_bind_err (fbCode_err hls)
      cases e with
      | Sys e2 =>
        refine WP.spec_mono (fb_code (Or.inl (Or.inl hrel1))) fun c hc => ?_
        rw [hrun, hc]; exact Set.mem_singleton _
      | _ => exact hrel1.elim
  | Ok sl =>
    cases e1 with
    | error _ => exact hrel1.elim
    | ok sl' =>
      obtain ⟨rfl, pc, hpc1, hpc, -⟩ := hrel1
      obtain ⟨sa, idx⟩ := sl'
      simp only at hpc1 hpc
      subst hpc1
      simp only [fbr_branch_ok, bind_ok]
      have hrun1 : (Fl4Spec.fbEntryWith (Z := Unit) Fl4Spec.capDeleteVF b w).run τ =
          ExceptT.run (Fl4Spec.fbCode (Fl4Spec.fbMap (Z := Unit) b (pc.bv, idx) w.2.1) >>= fun _ =>
            Fl4Spec.NonDetE.returnOk false) τ := by
        rw [hE]; exact runE_bind_ok (fbCode_ok hls)
      obtain ⟨c, hc⟩ := capAt_total (L.mem s) (cslotAddr (pc.bv, idx))
      refine WP.spec_bind (J.batchMapAny hRef hpc rfl hc C.h0 C.hasid hf op depth a1 cr a2 dd cn dcn w1 b C.hbv
        C.hba C.hmr C.hat mid.znb) ?_
      rintro ⟨r2, s2, a2'⟩ (⟨e, e', h1, h2, h3, h4, h5⟩ | ⟨h1, τ1, hmem, J', hK1, hF, hCSK, hZ'⟩)
      · simp only at h1 h4 h5
        subst h1 h4 h5
        fbj_red
        refine (WP.spec_ok _).2 ⟨τ, mid, Or.inr ⟨e, rfl, rfl, ?_⟩⟩
        have hrun : ((Fl4Spec.fbEntryWith (Z := Unit) Fl4Spec.capDeleteVF b w).run τ) =
            ({(.error (Fl4Spec.msgFromSyscallError e').1, τ)}, False) := by
          rw [hrun1, ← hw1]; exact runE_bind_err (fbCode_err h3)
        cases e with
        | Sys e2 =>
          have h2' : ErrRel (.Sys e2) e' ∨ (e2 = .AlignmentError ∧ e' = .alignmentError) := by
            rcases h2 with h | ⟨he2, rfl⟩
            · exact Or.inl h
            · cases he2; exact Or.inr ⟨rfl, rfl⟩
          refine WP.spec_mono (fb_code h2') fun c hc => ?_
          rw [hrun, hc]; exact Set.mem_singleton _
        | _ => rcases h2 with (h | ⟨n, h, -⟩) | ⟨h, -⟩ <;> cases h
      · simp only at h1
        subst h1
        fbj_red
        have hrel' : ∃ G E Ac Lst D, VmEptState (L := L) arI V X XL AR (Z.mv G E) H Cs Ac Lst D
            s2 a2' τ1 := ⟨G, E, Ac0, Lst0, D0, J'⟩
        refine (WP.spec_ok _).2 ⟨τ1, FbMidVE.step C hct hbm mid hrel' hK1 hF hCSK hZ',
          Or.inl ⟨rfl, false, ?_, by simp⟩⟩
        rw [hrun1]
        exact mem_bindE_ok (fbCode_mem (by rw [← hw1]; exact hmem)) (Set.mem_singleton _)

set_option maxHeartbeats 8000000 in
/-- **The COPY_MAP insert at `VmEptState`**: `cdt::insert` of the derived (unmapped) frame copy
into an empty CNode slot, by `insert_full_finG` and `VmEptState.insertIssuedS3` (the source slot
keeps its frame cap, `fullF`). -/
theorem VmEptState.fbInsV {τ : Fl4Spec.State Unit} (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a τ)
    (hZ0 : ZNoBlk Z.th (L.mem s) (L.ksb s))
    {ps pd : U64} {rs rd : Nat} (hps : Z.th ps = some (.cnode rs)) (hpd : Z.th pd = some (.cnode rd))
    {idxs idxd : List Bool} (hls : idxs.length = rs) (hld : idxd.length = rd)
    {p : U64} {sz : capability.FrameSize} {rt : U64} {d m e : Bool} {asid va : U64}
    (hsrcC : capAt (L.mem s) (cslotAddr (ps.bv, idxs)) = ok (.Frame p sz rt d m e asid va))
    (hdst : capAt (L.mem s) (cslotAddr (pd.bv, idxd)) = ok .Null) {rt' : U64}
    (hw : CapWf (.Frame p sz rt' d false false 0#u64 0#u64))
    (hcv : CapValid Z.th (.Frame p sz rt' d false false 0#u64 0#u64))
    (he : EncWf (.Frame p sz rt' d false false 0#u64 0#u64))
    (hDd : DestCap Z.th (L.mem s) pd) :
    cdt.insert st s (.Frame p sz rt' d false false 0#u64 0#u64) (cslotAddr (ps.bv, idxs))
      (cslotAddr (pd.bv, idxd)) ⦃ s' => ∃ (σ' : Fl4Spec.State Unit) (G' : MdbGhost) (Ac' : Set U64)
        (Lst' : U64 → List U64),
      Fl4Spec.capInsert (Z := Unit) (absCap (.Frame p sz rt' d false false 0#u64 0#u64)) (ps.bv, idxs) (pd.bv, idxd) τ =
        ({((), σ')}, False) ∧
      VmEptState (L := L) arI V X XL AR (Z.mv G' Z.vs) H Cs Ac' Lst' D s' a σ' ∧ FbKeep τ σ' ∧
      σ'.machineState.underlyingMemory = τ.machineState.underlyingMemory ∧
      capV (L.mem s') (cslotAddr (pd.bv, idxd)) = .Frame p sz rt' d false false 0#u64 0#u64 ∧
      CnSlotsKept (L := L) Z.th s s' ∧ ZNoBlk Z.th (L.mem s') (L.ksb s') ⦄ := by
  set cc : capability.Cap := .Frame p sz rt' d false false 0#u64 0#u64 with hcc
  have B := J.1.1
  have hX := B.xtop
  obtain ⟨hPl, ⟨hSt, hV, hM, hC, hI⟩, hFI, -, hMO, -, -⟩ := hX.rel
  have hAs : AbsSlot Z.th (ps.bv, idxs) := ⟨ps, rfl, Or.inl (by simpa [hls] using hps)⟩
  have hAd : AbsSlot Z.th (pd.bv, idxd) := ⟨pd, rfl, Or.inl (by simpa [hld] using hpd)⟩
  have hsnn : (capability.Cap.Frame p sz rt d m e asid va) ≠ .Null := by simp
  have hsm : cslotAddr (ps.bv, idxs) ∈ Z.G.chains.flatten := (hM.members _).2 ⟨hAs.isSlot, _, hsrcC, hsnn⟩
  have hdnm : cslotAddr (pd.bv, idxd) ∉ Z.G.chains.flatten := fun h => by
    obtain ⟨-, c0, h0, hn⟩ := (hM.members _).1 h; rw [hdst] at h0; exact hn (eq_of_ok_eq h0).symm
  have hnv : ∀ P L4 L3 L2 L1 : Set U64, Vs.VCapOK P L4 L3 L2 L1 (.Frame p sz rt d m e asid va) →
      Vs.VCapOK P L4 L3 L2 L1 cc := by
    intro P L4 L3 L2 L1 h
    exact ⟨fun h' => absurd h' (by simp), h.2.1, fun h' => absurd h' (by simp)⟩
  have hsh : shape cc = shape (.Frame p sz rt d m e asid va) := by simp [hcc, shape]
  have hhuc : isUt (.Frame p sz rt d m e asid va) = true → cc = .Frame p sz rt d m e asid va :=
    fun h => by simp [isUt] at h
  have hkey : okey cc = okey (.Frame p sz rt d m e asid va) := by simp [hcc, okey]
  have hcnn : cc ≠ .Null := by simp [hcc]
  refine WP.spec_mono (WP.spec_and (WP.spec_and (insert_full_finG Z.th s τ Z.G hSt hV hPl hM hC hI hFI hps hpd hls
    hld hsrcC hsnn hdst cc (absCap cc) ⟨hw, rfl⟩ hcv he hcnn hsh (Or.inr rfl) (fun h => by simp [isUt] at h) rfl
    hkey hnv)
    (Vs.insert_trace hPl s Z.G hM hsm hAd.isSlot hdnm hsrcC cc he))
    (insert_delinv_imp hPl s Z.G hM hsm hAd.isSlot hdnm hsrcC cc he hcnn (by rw [isZb_of_shape hsh]; rfl))) ?_
  rintro s' ⟨⟨⟨σ', G', hci, hSt', hV', hM', hC', hI', hFI', hstep, -⟩, hF, hoth, hdc, hsc⟩, hdi⟩
  have hmem : ((), σ') ∈ (Fl4Spec.capInsert (Z := Unit) (absCap cc) (ps.bv, idxs) (pd.bv, idxd) τ).1 := by
    rw [hci]; rfl
  have hcn := capInsert_nkn (absCap cc) _ _ τ _ hmem
  have hMO' : MdbOKV (L.ksb s) (L.mem s') G' := (hstep hhuc).okv hMO
  have hw' : P1.WritesIn st s s' (InSlot Z.th) := by
    refine ⟨hF.1, hF.2.1, fun b hb hn => hF.2.2 b hb fun ⟨y, k, hy, hk', e⟩ => hn ⟨y, hy, ?_⟩⟩
    have hf := hy.fit hPl
    have := hk'.lt
    have hv := wordOf_val (a := y) (k := k) (by omega)
    rw [e, hv]; omega
  have hsv : capV (L.mem s) (cslotAddr (ps.bv, idxs)) = .Frame p sz rt d m e asid va := capV_of_capAt hsrcC
  have hdv : capV (L.mem s) (cslotAddr (pd.bv, idxd)) = .Null := capV_of_capAt hdst
  have hsc' : capV (L.mem s') (cslotAddr (ps.bv, idxs)) = capV (L.mem s) (cslotAddr (ps.bv, idxs)) := by
    rw [hsc, hsv]; rfl
  have hcap : ∀ y, IsSlot Z.th y → y ≠ cslotAddr (pd.bv, idxd) → capV (L.mem s') y = capV (L.mem s) y := by
    intro y hy hne
    by_cases es : y = cslotAddr (ps.bv, idxs)
    · rw [es]; exact hsc'
    · exact hoth y hy es hne
  have hTK := typedKept_ins hAs.isSlot hsv hoth hdc hsc hsh
  have hvT := vsSlotsT_insert hAs.isSlot hoth hdc (by rw [hsv]; exact hsc) (by rw [hsv]; exact hnv)
    (by rw [hsv]; exact fun h => by simp [hcc, Vs.TabUn] at h) (by rw [hsv]; exact hkey)
    (by rw [hsv]; exact fun _ => by simp [hcc, Vs.NativeCap])
  have hVK := Vs.vsKeep_insert hAs.isSlot hoth hdc (by rw [hsv]; exact hsc) (by rw [hdv]; rfl)
    (by rw [hsv]; exact fun h => by rcases h with h | h <;> exact (h rfl).elim)
    (fun h => by simp [hcc, Vs.TabUn] at h)
  obtain ⟨Ac', Lst', J'⟩ := VmEptState.insertIssuedS3 arI J hZ0 hps hpd hld hci hcap hdc hdst
    (by rintro _ _ _ _ h; rw [hcc] at h; cases h) (by intro h; rw [hcc] at h; cases h)
    (by rintro _ _ _ h; rw [hcc] at h; cases h)
    hw' ⟨hSt', hV', hM', hC', hI'⟩ hFI' hMO' hTK (hDd.live _) hdi (hstep hhuc) hvT hVK rfl
  have hK : FbKeep τ σ' := FbKeep.of_cnK hcn
  have hum : σ'.machineState.underlyingMemory = τ.machineState.underlyingMemory := by
    have e := congrArg (fun z => z.machineState.underlyingMemory) hcn.1; exact e
  refine ⟨σ', G', Ac', Lst', hci, J', hK, hum, hdc, ?_,
    hZ0.ofSlot hw'.1 (fun _ _ _ h => by rw [hdc, hcc] at h; cases h) hcap⟩
  intro y hy p0 r0 gs0 g0 h
  by_cases ey : y = cslotAddr (pd.bv, idxd)
  · rw [ey, hdv] at h; cases h
  · rw [hcap y hy ey]; exact h

set_option maxHeartbeats 16000000 in
/-- **One COPY_MAP entry at `FbMidVE`** (module docstring; `fb_entry_copyJ`'s steps): the
destination lookup and emptiness, the source lookup and frame check, mask and derive, the insert
(`VmEptState.fbInsV`), `batch_map` at the copy, and on its error the copy's delete (an unmapped
frame, where `capDeleteVF` is the native `capDelete`). -/
theorem FbMidVE.copyEntry [P1.PlainStore st] {ct buf : U64} {args : List U64}
    {τ : Fl4Spec.State Unit} {bt : vspace.Batch} {b : Fl4Spec.Fl4FrameBatchInvocation}
    (C : FbCtx σ Z.th args bt b) (hct : ct ∈ Z.T) (hbm : buf ≠ 0#u64 → ∃ sp, BufMap Z.B buf sp)
    (mid : FbMidVE (L := L) arI V X XL AR Z H Cs σ ct buf args bt s a τ)
    (hRef : ArchRefines arI AR) (hAT : P0.ArchTotal arI) (hKD : MRKeepD arI AR)
    (hopC : bt.op = vspace.frame_batch.COPY_MAP)
    (w : Fl4Spec.Data × Fl4Spec.Data × Fl4Spec.Data) (w0 w1 w2 : U64) (hw0 : w0.bv = w.1) (hw1 : w1.bv = w.2.1)
    (hw2 : w2.bv = w.2.2) (df : Bool) :
    vspace.frame_batch_entry st arI s a bt w0 w1 w2 df ⦃ r => FbEntryWithPost Fl4Spec.capDeleteVF
      (FbMidVE (L := L) arI V X XL AR Z H Cs σ ct buf args bt) b w τ df r ⦄ := by
  have hbop : b.op = .copyMap := C.hopC.1 hopC
  have hEq : Fl4Spec.fbEntryWith (Z := Unit) Fl4Spec.capDeleteVF b w = Fl4Spec.fbEntry b w :=
    fbEntryWith_ne_delete (by rw [hbop]; decide) w
  have hpos : bt.asid.bv > 0 := by
    have h := C.h0
    show 0 < bt.asid.bv.toNat
    exact Nat.pos_of_ne_zero (fun e => h (UScalar.eq_of_val_eq (by simpa using e)))
  obtain ⟨G, E, Ac0, Lst0, D0, J⟩ := mid.rel
  obtain ⟨hSt, hSV, -, -, -⟩ := J.1.1.xtop.rel.2.1
  have hRt := mid.roots
  obtain ⟨p1, as1, op, depth, a1, cr, a2, dd, cn, dcn⟩ := bt
  unfold vspace.frame_batch_entry
  simp only at hopC ⊢
  rw [if_pos hopC]
  -- the destination's lookup
  rw [show cspace.lookup_target_slot st s dcn w1 depth = cspace.lookup_slot_for_cnode_op st s false dcn w1 depth
    from rfl]
  refine WP.spec_bind (lookup_slot_for_cnode_op_refines (Z := Unit) Z.th s τ hSt hSV false dcn (absCap dcn)
    ⟨C.hdcw, rfl⟩ C.hdcv w1 depth) ?_
  rintro r1 ⟨e1, he1, hrel1⟩
  have hld : ExceptT.run (Fl4Spec.lookupTargetSlot (Z := Unit) b.destCnode (Fl4Spec.dataToCptr w.2.1) b.depth) τ =
      ({(e1, τ)}, False) := by rw [C.hbd, C.hdep, ← hw1]; exact he1
  cases r1
  case Err e =>
    cases e1 with
    | ok _ => exact hrel1.elim
    | error e' =>
      simp only [fbr_branch_err, bind_ok, fbr_fromResidual]
      refine (WP.spec_ok _).2 ⟨τ, mid, Or.inr ⟨e, rfl, rfl, ?_⟩⟩
      have hmem := fbEntry_copy_destErr (w := w) hbop (by rw [hld]; exact Set.mem_singleton _)
      cases e with
      | Sys e2 => exact WP.spec_mono (fb_code (Or.inl (Or.inl hrel1))) fun c hc => by rw [hEq, hc]; exact hmem
      | _ => exact hrel1.elim
  rename_i dsl
  cases e1
  case error => exact hrel1.elim
  rename_i dsl'
  obtain ⟨rfl, pd, hpd1, hpd, hcrd⟩ := hrel1
  obtain ⟨da, idxd⟩ := dsl'
  simp only at hpd1 hpd
  subst hpd1
  have hdm : (.ok (pd.bv, idxd), τ) ∈ (ExceptT.run (Fl4Spec.lookupTargetSlot (Z := Unit) b.destCnode
      (Fl4Spec.dataToCptr w.2.1) b.depth) τ).1 := by rw [hld]; exact Set.mem_singleton _
  simp only [fbr_branch_ok, bind_ok]
  -- the destination must be empty
  unfold cdt.ensure_empty_slot
  rw [slot_cap_eq]
  obtain ⟨cd, ad, hcd, hcad, hgd⟩ := hSt.slot_cap (Z := Unit) (sl := (pd.bv, idxd)) (p := pd) rfl hpd
  rw [hcd, bind_ok]
  have hee := ensureEmpty_run (pd.bv, idxd) τ hgd
  by_cases hdn : cd = .Null
  swap
  · rw [cap_is_null_ne hdn]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, fbr_branch_err, fbr_fromResidual]
    refine (WP.spec_ok _).2 ⟨τ, mid, Or.inr ⟨_, rfl, rfl, ?_⟩⟩
    have hadn : ad ≠ .nullCap := fun h => hdn ((hcad.null_iff).1 h)
    have hmem := fbEntry_copy_full (w := w) hbop hdm (by rw [hee, if_neg hadn]; exact Set.mem_singleton _)
    exact WP.spec_mono (fb_code (Or.inl (Or.inl (show SysErrRel (.Sys .DeleteFirst) .deleteFirst from trivial))))
      fun c hc => by rw [hEq, hc]; exact hmem
  subst hdn
  have hadn : ad = .nullCap := (hcad.null_iff).2 rfl
  have hem : (.ok (), τ) ∈ (ExceptT.run (Fl4Spec.ensureEmpty (Z := Unit) (pd.bv, idxd)) τ).1 := by
    rw [hee, if_pos hadn]; exact Set.mem_singleton _
  rw [cap_is_null_null]
  simp only [bind_ok, ↓reduceIte, fbr_branch_ok]
  -- the source's lookup
  rw [lookup_source_eq]
  refine WP.spec_bind (lookup_slot_for_cnode_op_refines (Z := Unit) Z.th s τ hSt hSV true cn (absCap cn)
    ⟨C.hcw, rfl⟩ C.hcv w0 depth) ?_
  rintro r2 ⟨e2, he2, hrel2⟩
  have hls : ExceptT.run (Fl4Spec.lookupSourceSlot (Z := Unit) b.cnode (Fl4Spec.dataToCptr w.1) b.depth) τ =
      ({(e2, τ)}, False) := by rw [C.hbc, C.hdep, ← hw0]; exact he2
  cases r2
  case Err e =>
    cases e2 with
    | ok _ => exact hrel2.elim
    | error e' =>
      simp only [fbr_branch_err, bind_ok, fbr_fromResidual]
      refine (WP.spec_ok _).2 ⟨τ, mid, Or.inr ⟨e, rfl, rfl, ?_⟩⟩
      have hmem := fbEntry_copy_srcErr (w := w) hbop hdm hem (by rw [hls]; exact Set.mem_singleton _)
      cases e with
      | Sys e3 => exact WP.spec_mono (fb_code (Or.inl (Or.inl hrel2))) fun c hc => by rw [hEq, hc]; exact hmem
      | _ => exact hrel2.elim
  rename_i ssl
  cases e2
  case error => exact hrel2.elim
  rename_i ssl'
  obtain ⟨rfl, ps, hps1, hps, hcrs⟩ := hrel2
  obtain ⟨sa, idxs⟩ := ssl'
  simp only at hps1 hps
  subst hps1
  have hsm : (.ok (ps.bv, idxs), τ) ∈ (ExceptT.run (Fl4Spec.lookupSourceSlot (Z := Unit) b.cnode
      (Fl4Spec.dataToCptr w.1) b.depth) τ).1 := by rw [hls]; exact Set.mem_singleton _
  simp only [fbr_branch_ok, bind_ok]
  -- the source's cap
  have hAd : AbsSlot Z.th (pd.bv, idxd) := ⟨pd, rfl, Or.inl hpd⟩
  rw [slot_cap_eq]
  obtain ⟨srcC, srcA, hsc, hsca, hgs⟩ := hSt.slot_cap (Z := Unit) (sl := (ps.bv, idxs)) (p := ps) rfl hps
  rw [hsc, bind_ok]
  have hgsm : (srcA, τ) ∈ (Fl4Spec.getCap (Z := Unit) (ps.bv, idxs) τ).1 := by rw [hgs]; exact Set.mem_singleton _
  obtain ⟨o, ho⟩ : ∃ o, vspace.as_frame srcC = ok o := by cases srcC <;> simp [vspace.as_frame]
  rw [ho, bind_ok]
  rcases o with _ | f
  · simp only [core.option.Option.is_none, ↓reduceIte, error.invalid_cap, bind_ok]
    refine (WP.spec_ok _).2 ⟨τ, mid, Or.inr ⟨_, rfl, rfl, ?_⟩⟩
    have hmem := fbEntry_copy_notPage (w := w) hbop hdm hem hsm hgsm (by rw [hsca.abs]; exact fbc_notPage ho)
    exact WP.spec_mono (fb_code (Or.inl (Or.inr ⟨0#u64, rfl, rfl⟩))) fun c hc => by rw [hEq, hc]; exact hmem
  obtain ⟨p, sz, rt, d, m, ep, asid, va, rfl⟩ :
      ∃ p sz rt d m ep asid va, srcC = .Frame p sz rt d m ep asid va := by
    cases srcC <;> simp [vspace.as_frame] at ho
    exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte]
  have hp : Fl4Spec.isPageCap srcA = true := by rw [hsca.abs]; rfl
  -- mask and derive
  rw [from_word_eq, bind_ok]
  obtain ⟨c1, hm, hw1', ha1, he1, hv1, -, -⟩ := mask_rel (rightsW cr) _ hsca.1
  rw [hm, bind_ok]
  obtain ⟨rt', rfl⟩ := fbc_mask_frame hm
  have hse : EncWf (capability.Cap.Frame p sz rt d m ep asid va) := by
    have h := hsc; rw [capAt_words] at h; exact decode_encWf h
  have hAs : AbsSlot Z.th (ps.bv, idxs) := ⟨ps, rfl, Or.inl hps⟩
  have hscv : CapValid Z.th (capability.Cap.Frame p sz rt d m ep asid va) := SlotsValid.abs hSV hAs hsc
  obtain ⟨r4, hr4, r', hr', hdr⟩ := derive_rel (Z := Unit) s τ (cslotAddr (ps.bv, idxs)) (ps.bv, idxs) _ hw1'
    (he1 hse) (fun h => False.elim h)
  have hr4' : objects.derive_cap st s (cslotAddr (ps.bv, idxs)) (.Frame p sz rt' d m ep asid va) =
      ok (.Ok (.Frame p sz rt' d false false 0#u64 0#u64)) := rfl
  rw [hr4'] at hr4
  cases eq_of_ok_eq hr4
  cases r'
  case error => exact hdr.elim
  rename_i na
  obtain ⟨hwc, hna, hec, hvc, -⟩ := hdr
  subst hna
  rw [hr4', bind_ok]
  simp only [fbr_branch_ok, bind_ok]
  have hmask : Fl4Spec.maskCap (Fl4Spec.dataToRights b.capRights) srcA =
      absCap (.Frame p sz rt' d m ep asid va) := by rw [hsca.abs, ha1, rightsW_spec, C.hcr]
  have hdvm : (.ok (absCap (.Frame p sz rt' d false false 0#u64 0#u64)), τ) ∈
      (ExceptT.run (Fl4Spec.deriveCap (Z := Unit) (ps.bv, idxs) (Fl4Spec.maskCap (Fl4Spec.dataToRights b.capRights)
        srcA)) τ).1 := by
    rw [hmask, hr']; exact Set.mem_singleton _
  -- the insert
  rw [insert_with_cap_eq s _ _ _ _ hsc]
  have hDd := fbc_destCap hcrd hRt.2
  refine WP.spec_bind (J.fbInsV mid.znb hps hpd rfl rfl hsc hcd hwc (hvc Z.th (hv1 Z.th hscv)) hec hDd) ?_
  rintro s1 ⟨σ1, G1, Ac1, Lst1, hci, J1, hK1, hum1, hdc1, hcn1, hZ1⟩
  have hcim : ((), σ1) ∈ (Fl4Spec.capInsert (Z := Unit) (absCap (.Frame p sz rt' d false false 0#u64 0#u64))
      (ps.bv, idxs) (pd.bv, idxd) τ).1 := by rw [hci]; rfl
  have hf1 : ExceptT.run (Fl4Spec.findVspaceForAsid (Z := Unit) as1.bv) σ1 = ({(.ok p1.bv, σ1)}, False) :=
    (mid.keep.trans hK1).findVs hpos C.hf
  have hc1 : capAt (L.mem s1) (cslotAddr (pd.bv, idxd)) = ok (.Frame p sz rt' d false false 0#u64 0#u64) := by
    rw [capAt_capV, hdc1]
  -- the map
  refine WP.spec_bind (J1.batchMapAny hRef (pc := pd) hpd rfl hc1 C.h0 C.hasid hf1 op depth a1 cr a2 dd cn dcn w2 b
    C.hbv C.hba C.hmr C.hat hZ1) ?_
  rintro ⟨r5, s2, a2'⟩ (⟨e5, e', h1, h2, h3, h4, h5⟩ | ⟨h1, τ2, hmem2, J2, hK2, hF2, hcn2, hZ2⟩)
  · simp only at h1 h4 h5
    subst h1
    subst s2 a2'
    fbj_red
    simp only [core.result.Result.is_err, bind_ok, ↓reduceIte]
    refine WP.spec_bind (J1.delFrame hRef hAd hc1 (fun h => by cases h) (fun _ => ⟨L.total, hAT, hKD⟩)) ?_
    rintro ⟨r6, s3, a3⟩ ⟨-, σ3, G3, Ac3, Lst3, D3, hdelVF, J3, hnull3, hslot3, hks3⟩
    fbj_red
    -- the spec's cap at the destination after the insert, for `FbKeep` across the delete
    obtain ⟨c9, a9, hc9, hca9, hg9⟩ := (J1.1.1.xtop.rel.2.1.1).slot_cap (Z := Unit) (sl := (pd.bv, idxd)) (p := pd)
      rfl hpd
    rw [hc1] at hc9
    cases eq_of_ok_eq hc9
    obtain ⟨-, hcap9⟩ := SInvU.getCap_capAt (show (a9, σ1) ∈ (Fl4Spec.getCap (Z := Unit) (pd.bv, idxd) σ1).1 by
      rw [hg9]; exact Set.mem_singleton _)
    rw [hca9.abs] at hcap9
    have hdel : (.ok (), σ3) ∈ ((Fl4Spec.capDelete (Z := Unit) (pd.bv, idxd)).run σ1).1 := by
      rw [← capDeleteVF_frame_eq_native hcap9 (fun h => by cases h)]; exact hdelVF
    obtain ⟨hKd, hum3⟩ := fbKeep_capDelete_frame hcap9 hdel
    have hrel' : ∃ G E Ac Lst D, VmEptState (L := L) arI V X XL AR (Z.mv G E) H Cs Ac Lst D
        s3 a3 σ3 := ⟨G3, E, Ac3, Lst3, D3, J3⟩
    have hFF := FbFootK.of_relB arI J.1.1 J3.1.1 rfl rfl (hK1.trans hKd) (hum3.trans hum1)
    have hCK3 : CnSlotsKept (L := L) Z.th s1 s3 := fbCnKeptOfDel (s := s1) hc1 (fun _ _ _ _ h => by cases h) hslot3
    have hZ3 := hZ1.ofSlot hks3 (fun _ _ _ h => by rw [hnull3] at h; cases h) hslot3
    refine (WP.spec_ok _).2 ⟨σ3, FbMidVE.step C hct hbm mid hrel' (hK1.trans hKd) hFF (hcn1.trans hCK3) hZ3,
      Or.inr ⟨e5, rfl, rfl, ?_⟩⟩
    have hm3 : (.error e', σ1) ∈ (ExceptT.run (Fl4Spec.fbMap (Z := Unit) b (pd.bv, idxd) w.2.2) σ1).1 := by
      rw [← hw2, h3]; exact Set.mem_singleton _
    have hmem := fbEntry_copy_mapErr (w := w) hbop hdm hem hsm hgsm hp hdvm hcim hm3 hdel
    cases e5 with
    | Sys e6 =>
      have h2' : ErrRel (.Sys e6) e' ∨ (e6 = .AlignmentError ∧ e' = .alignmentError) := by
        rcases h2 with h | ⟨he6, rfl⟩
        · exact Or.inl h
        · cases he6; exact Or.inr ⟨rfl, rfl⟩
      exact WP.spec_mono (fb_code h2') fun c hc => by rw [hEq, hc]; exact hmem
    | _ => rcases h2 with (h | ⟨n, h, -⟩) | ⟨h, -⟩ <;> cases h
  · simp only at h1
    subst h1
    fbj_red
    simp only [core.result.Result.is_err, bind_ok, Bool.false_eq_true, ↓reduceIte]
    have hrel' : ∃ G E Ac Lst D, VmEptState (L := L) arI V X XL AR (Z.mv G E) H Cs Ac Lst D
        s2 a2' τ2 := ⟨G1, E, Ac1, Lst1, D0, J2⟩
    have hFF : FbFootK (L := L) Z s s2 :=
      ⟨fun t ht g => (hF2.1 t ht g).trans
        ((FbFootK.of_relB arI J.1.1 J1.1.1 rfl rfl hK1 hum1).1 t ht g),
       fun wp hw => (hF2.2 wp hw).trans ((FbFootK.of_relB arI J.1.1 J1.1.1 rfl rfl hK1 hum1).2 wp hw)⟩
    refine (WP.spec_ok _).2 ⟨τ2, FbMidVE.step C hct hbm mid hrel' (hK1.trans hK2) hFF (hcn1.trans hcn2) hZ2,
      Or.inl ⟨rfl, false, ?_, by simp⟩⟩
    rw [hEq]
    exact fbEntry_copy_ok hbop hdm hem hsm hgsm hp hdvm hcim (by rw [← hw2]; exact hmem2)

/-! ## The batch's tail and the selected mapped PML4 batch -/

/-- The native batch's deferred invalidation updates the matched machine
state and preserves both guest overlays. -/
theorem VmEptState.fbFlushV (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hA : ArchRefines arI AR) (vs : Fl4Spec.ObjRef) (asid : U64) :
    arI.invalidate_asid a asid ⦃ a' => ∃ σ', ((), σ') ∈ (Fl4Spec.flushAll (Z := Unit) vs asid.bv σ).1 ∧
      FbKeep σ σ' ∧
      VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a' σ' ⦄ := by
  have B := J.1.1
  refine WP.spec_mono (hA.invAsid a _ asid B.xtop.fin.1.1.2.2.2.2.2.2) ?_
  intro a' hAR
  obtain ⟨-, ⟨y, hy⟩, h3⟩ := flushAll_ok vs asid.bv σ
  obtain ⟨ms, e, hum⟩ := h3 _ hy
  obtain ⟨u, σ'⟩ := y
  cases u
  simp only at e
  subst e
  have B' := B.arFrS (σ' := { σ with machineState := ms }) ⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩ (B.xtop.msAR' ms a' hum hAR)
  refine ⟨_, hy, ?_, J.ofB B' (P1.WritesIn.refl s (fun _ => False))
    (fun _ h => h.elim) (fun _ h => h.elim) (fun _ _ => rfl) rfl rfl⟩
  exact ⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The actual return-to-Running of the batch's native caller. -/
private theorem VmEptState.fbRunV (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct : U64} (ht : ct ∈ Z.T) {x : Fl4Spec.Tcb} (hk : σ.kheap ct.bv = some (.tcb x))
    (hr : x.tcbState = .restart ∨ x.tcbState = .running) :
    sched.set_thread_state st s ct sched.TS_RUNNING ⦃ s' => ∃ Lst' : U64 → List U64,
      VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst' D s' a
        (stsAct (updK σ ct.bv (.tcb { x with tcbState := .running })) ct.bv) ⦄ := by
  have B := J.1.1
  rcases hr with h | h
  · exact WP.spec_mono (B.runJ ht hk h) fun _ ⟨l, B', F⟩ => ⟨l, J.ofNat (V' := Z.vs) B' F⟩
  · refine WP.spec_mono (B.runRJDB ht hk h) ?_
    rintro s' ⟨l, B', -, -, hW⟩
    have F := NatFoot.ofT B.xtop hW (fun _ h => B.tfoot_nh h)
      (natK_tcbW (y := { x with tcbState := .running }) hk
        (Notif.stsAct_kheap (updK σ ct.bv (.tcb { x with tcbState := .running })) ct.bv) fun e => by cases e)
    exact ⟨l, J.ofNat (V' := Z.vs) B' F⟩

set_option maxHeartbeats 4000000 in
/-- Match the in-decoder reply words and `TS_RUNNING` after the native
batch loop. `hr` records the reached caller's state. -/
theorem VmEptState.fbTailV [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct : U64} (ht : ct ∈ Z.T) {x : Fl4Spec.Tcb} (hk : σ.kheap ct.bv = some (.tcb x))
    (hr : x.tcbState = .restart ∨ x.tcbState = .running) (call : Bool) (d e : U64) :
    Vs.fbTail (st := st) s ct call d e ⦃ s' =>
      ∃ z ∈ (specTail call ct.bv [d.bv, e.bv]
        (stsAct (updK σ ct.bv (.tcb { x with tcbState := .restart })) ct.bv)).1,
        L.mem s' (P1.stA ct) ≠ sched.TS_RESTART ∧ RelTopM (L := L) s' z.2 ∧
          VEAnyX (L := L) arI AR s' a z.2 ⦄ := by
  have hpost := Vs.specTail_fb σ ct hk call d e
  have tail : Vs.fbTail (st := st) s ct call d e ⦃ s' => ∃ Lst' : U64 → List U64,
      VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst' D s' a (stsAct (updK σ ct.bv
        (.tcb { (if call then Endp.replyTcb2 x d.bv e.bv else x) with tcbState := .running })) ct.bv) ⦄ := by
    unfold Vs.fbTail
    cases call
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      exact J.fbRunV ht hk hr
    · simp only [↓reduceIte]
      refine WP.spec_bind (Vs.fbTail_words s ct d e) ?_
      rintro s5 ⟨w, rfl, hw⟩
      have B := J.1.1
      have hXb := badge_wr_irel B.ip (B.xtop.irelK B.ks B.buf) ht hk 0#u64
      rw [badgeRegA_eq_regA] at hXb
      obtain ⟨B1, F1⟩ := B.regWrJFixed ht hk Fl4Spec.badge_register 0#u64 hXb
      let x1 := setReg x Fl4Spec.badge_register (0#u64 : U64).bv
      have hk1 : (updK σ ct.bv (.tcb x1)).kheap ct.bv = some (.tcb x1) := by simp [updK]
      have hX2 := reg_wr_irel B1.ip (B1.xtop.irelK B1.ks B1.buf) ht hk1 (Endp.mrIdx 0) (by decide) d
      obtain ⟨B2, F2⟩ := B1.regWrJFixed ht hk1 (Endp.mrIdx 0) d hX2
      let x2 := setReg x1 (Endp.mrIdx 0) d.bv
      have hk2 : (updK (updK σ ct.bv (.tcb x1)) ct.bv (.tcb x2)).kheap ct.bv = some (.tcb x2) := by simp [updK]
      have hX3 := reg_wr_irel B2.ip (B2.xtop.irelK B2.ks B2.buf) ht hk2 (Endp.mrIdx 1) (by decide) e
      obtain ⟨B3, F3⟩ := B2.regWrJFixed ht hk2 (Endp.mrIdx 1) e hX3
      let x3 := setReg x2 (Endp.mrIdx 1) e.bv
      have hk3 : (updK (updK (updK σ ct.bv (.tcb x1)) ct.bv (.tcb x2)) ct.bv (.tcb x3)).kheap ct.bv =
          some (.tcb x3) := by simp [updK]
      have hX4 := reg_wr_irel B3.ip (B3.xtop.irelK B3.ks B3.buf) ht hk3 Fl4Spec.msg_info_register (by decide) w
      obtain ⟨B4, F4⟩ := B3.regWrJFixed ht hk3 Fl4Spec.msg_info_register w hX4
      have hxC : setReg x3 Fl4Spec.msg_info_register w.bv = Endp.replyTcb2 x d.bv e.bv := by rw [hw]; rfl
      have F := B.natTrans F1 (B1.natTrans F2 (B2.natTrans F3 F4))
      rw [updK_updK, updK_updK, updK_updK, hxC] at B4 F
      have J4 := J.ofNat (V' := Z.vs) B4 F
      have hkC : (updK σ ct.bv (.tcb (Endp.replyTcb2 x d.bv e.bv))).kheap ct.bv =
          some (.tcb (Endp.replyTcb2 x d.bv e.bv)) := by simp [updK]
      refine WP.spec_mono (J4.fbRunV ht hkC hr) ?_
      rintro s6 ⟨l, J6⟩
      rw [updK_updK] at J6
      exact ⟨l, J6⟩
  refine WP.spec_mono tail ?_
  rintro s' ⟨l, J'⟩
  have B' := J'.1.1
  have hk' : (stsAct (updK σ ct.bv
      (.tcb { (if call then Endp.replyTcb2 x d.bv e.bv else x) with tcbState := .running })) ct.bv).kheap ct.bv =
      some (.tcb { (if call then Endp.replyTcb2 x d.bv e.bv else x) with tcbState := .running }) := by
    simp [stsAct_kheap, updK]
  exact ⟨_, hpost, B'.notRestart ht hk' (fun h => by cases h), B'.xtop.relTop, J'.anyX arI⟩

/-- The code after the batch loop: the optional invalidation, the reply words and `TS_RUNNING`. -/
def FbTailK (st : machine.Store S) (arI : machine.Arch A) (ct asid : U64) (call : Bool)
    (K : S × A × U64 × U64 × Bool → Result (core.result.Result Unit error.Exc × S × A)) : Prop :=
  ∀ s1 a1 done1 err deferred, K (s1, a1, done1, err, deferred) = (do
    let a2 ← if deferred then arI.invalidate_asid a1 asid else ok a1
    let s2 ←
      if call
      then
        do
        let rbuf ← msg.lookup_ipc_buffer st s1 true ct
        let s3 ← obj.Tcb.set_reg st ct s1 layout.reg.BADGE 0#u64
        let (_, s4) ← msg.set_mr st s3 ct rbuf 0#u64 done1
        let (len, s5) ← msg.set_mr st s4 ct rbuf 1#u64 err
        let mi ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 len
        msg.set_msg_info st s5 ct mi
      else ok s1
    let s3 ← sched.set_thread_state st s2 ct sched.TS_RUNNING
    ok (core.result.Result.Ok (), s3, a2))

set_option maxHeartbeats 4000000 in
/-- After the matched loop, flush the native ASID if requested and finish
the in-decoder reply at the paired VM state. -/
theorem VmEptState.fbFinish
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hA : ArchRefines arI AR) {σ0 : Fl4Spec.State Unit} {s0 : S} {ct asid : U64} (ht : ct ∈ Z.T)
    (hcur : σ0.curThread = ct.bv) {x : Fl4Spec.Tcb} (hk : σ0.kheap ct.bv = some (.tcb x))
    (hr : x.tcbState = .running) (b : Fl4Spec.Fl4FrameBatchInvocation) (hAsid : b.asid = asid.bv)
    (d e : U64) (deferred : Bool) (hKeep : FbKeep σ0 σ)
    (hloop : ((d.val, e.bv, deferred), σ) ∈ (Fl4Spec.fbRunWith Fl4Spec.capDeleteVF b b.entries 0 false σ0).1)
    {m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4InvocationV}
    (hDec : DecOut m σ0 (.base (.invokeArchObject (.frameBatch b))))
    (on rc : Fl4Spec.ObjRef → Bool) (blk call don : Bool)
    {K : S × A × U64 × U64 × Bool → Result (core.result.Result Unit error.Exc × S × A)}
    (hK : FbTailK st arI ct asid call K) :
    K (s, a, d, e, deferred) ⦃ res =>
        VDispReplyVEX (L := L) arI (AR := AR) on rc σ0 blk call don m ct s0 res ⦄ := by
  rw [hK]
  have hflush : (if deferred then arI.invalidate_asid a asid else ok a) ⦃ a2 => ∃ τ,
      ((), τ) ∈ (Fl4Spec.NonDet.when (deferred = true) (Fl4Spec.flushAll (Z := Unit) b.vspace b.asid) σ).1 ∧
      FbKeep σ τ ∧ VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a2 τ ⦄ := by
    cases deferred
    · exact (WP.spec_ok _).2 ⟨σ, rfl, FbKeep.refl σ, J⟩
    · refine WP.spec_mono (J.fbFlushV hA b.vspace asid) ?_
      rintro a2 ⟨τ, hτ, hK', J2⟩
      exact ⟨τ, by simpa only [Fl4Spec.NonDet.when, hAsid, ↓reduceIte] using hτ, hK', J2⟩
  refine WP.spec_bind hflush ?_
  rintro a2 ⟨τ, hflush, hK', J2⟩
  have keep := hKeep.trans hK'
  have hd : BitVec.ofNat 64 d.val = d.bv := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have hp : ([d.bv, e.bv], τ) ∈ (Fl4Spec.performFrameBatchVF b σ0).1 := by
    rw [← hd]
    unfold Fl4Spec.performFrameBatchVF Fl4Spec.performFrameBatchWith
    exact ⟨_, hloop, _, hflush, rfl⟩
  obtain ⟨y, hy, -, hp'⟩ := SInv.performFrameBatchVF_restart b hk hp keep
  obtain ⟨y', hy', hsame⟩ := keep.tcb hk
  have eY : y = y' := Fl4Spec.KernelObject.tcb.inj (Option.some.inj (hy.symm.trans hy'))
  subst y'
  have hry : y.tcbState = .running := hsame.1.trans hr
  refine fb_assoc_spec (WP.spec_bind (J2.fbTailV ht hy (Or.inr hry) call d e) ?_)
  rintro s2 ⟨z, hz, hnr, hRt, hVE⟩
  have hst : Fl4Spec.setThreadState (Z := Unit) σ0.curThread .restart σ0 =
      ({((), stsAct (updK σ0 ct.bv (.tcb { x with tcbState := .restart })) ct.bv)}, False) := by
    rw [hcur]
    exact Notif.setThreadState_eq .restart hk
  have hpm := mem_liftE (ε := Unit) (x := (_, _)) hp'
  exact (WP.spec_ok _).2 (Or.inr ⟨rfl, hnr, _, hDec, _, hst, _, _, hpm, z, hz, hRt, hVE⟩)

set_option maxHeartbeats 8000000 in
/-- **The mapped PML4 batch's loop and tail at `VmEptState`** (module docstring): `fb_loopWith` at
`FbMidVE`, each entry by its op (`FbMidVE.copyEntry`, `remapEntry`, `deleteEntry`), then
`VmEptState.fbFinish`. -/
theorem VmEptState.fbLoopV [P1.PlainStore st]
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    (hRef : ArchRefines arI AR) (hAT : P0.ArchTotal arI) (hKD : MRKeepD arI AR)
    {ct : U64} (hct : sched.cur_thread st s = ok ct) (hRun : ZvCtRun σ ct)
    (p asid buf : U64) (args : List U64)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    (b : Fl4Spec.Fl4FrameBatchInvocation)
    (n words op depth mr cr attr : U64) (dd : Bool) (cnode dcnode : capability.Cap)
    (hw : words.val = b.op.words) (hn255 : n.val ≤ 255)
    (hbe : b.entries = Fl4Spec.fbEntries (args.map UScalar.bv) b.op.words n.val)
    (hln : 1 + words.val * n.val ≤ args.length)
    (C : FbCtx σ Z.th args { root := p, asid := asid, op := op, depth := depth, map_rights := mr, cap_rights := cr, attr := attr, defer_delete := dd, cnode := cnode, dest_cnode := dcnode } b)
    (hbm : buf ≠ 0#u64 → ∃ sp, BufMap Z.B buf sp)
    (hRt0 : (∃ y, IsSlot Z.th y ∧ capV (L.mem s) y = cnode) ∧ (∃ y, IsSlot Z.th y ∧ capV (L.mem s) y = dcnode))
    (hZ0 : ZNoBlk Z.th (L.mem s) (L.ksb s))
    {m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4InvocationV} (hDec : DecOut m σ (.base (.invokeArchObject (.frameBatch b))))
    (on rc : Fl4Spec.ObjRef → Bool) (blk call don : Bool)
    {K : S × A × U64 × U64 × Bool → Result (core.result.Result Unit error.Exc × S × A)}
    (hK : FbTailK st arI ct asid call K) :
    (vspace.decode_frame_batch_loop st arI s a buf ct n words p asid op depth mr cr attr dd cnode dcnode
        0#u64 false >>= K) ⦃ res => VDispReplyVEX (L := L) arI (AR := AR) on rc σ blk call don m ct s res ⦄ := by
  obtain ⟨hcur, x, hk, -⟩ := J.1.1.curRunnable hni hct
  have hrx : x.tcbState = .running := hRun x hk
  let bt : vspace.Batch := { root := p, asid := asid, op := op, depth := depth, map_rights := mr, cap_rights := cr, attr := attr, defer_delete := dd, cnode := cnode, dest_cnode := dcnode }
  have hctT : ct ∈ Z.T := J.1.1.thT ct (J.1.1.xtop.curTcb hcur).1
  have hInit : FbMidVE (L := L) arI V X XL AR Z H Cs σ ct buf args bt s a σ :=
    ⟨⟨Z.G, Z.vs, Ac, Lst, D, J⟩, hargs, FbKeep.refl σ, hRt0, hZ0⟩
  refine WP.spec_bind (fb_loopWith arI Fl4Spec.capDeleteVF (FbMidVE (L := L) arI V X XL AR Z H Cs σ ct buf args bt)
    s a σ ct buf n words args bt b hInit hw hn255 hbe hln (fun _ _ _ h => h.words) ?_) ?_
  · intro x' a' τ h w w0 w1 w2 hw0 hw1 hw2 df
    by_cases h1 : bt.op = vspace.frame_batch.COPY_MAP
    · exact FbMidVE.copyEntry C hctT hbm h hRef hAT hKD h1 w w0 w1 w2 hw0 hw1 hw2 df
    by_cases h2 : bt.op = vspace.frame_batch.REMAP
    · exact FbMidVE.remapEntry C hctT hbm h hRef h1 h2 w w0 w1 w2 hw0 hw1 df
    · exact FbMidVE.deleteEntry C hctT hbm h hRef hAT hKD h1 h2 w w0 w1 w2 hw0 df
  rintro ⟨s1, a1, d1, e1, df⟩ ⟨τ, hrun1, hM⟩
  obtain ⟨G1, E1, Ac1, Lst1, D1, J1⟩ := hM.rel
  exact J1.fbFinish hRef hctT hcur hk hrx b C.hba d1 e1 df hM.keep hrun1 hDec on rc blk call don hK

/-- The actual message length is at most `120` words. -/
theorem msgLen_le120 {ct : U64} {info : msginfo.MessageInfo} (hinfo : msg.msg_info st s ct = ok info)
    (buf : U64) : (msgLen info buf).val ≤ 120 := by
  have hm := Endp.msg_info_spec (L := L) s ct
  rw [hinfo, WP.spec_ok] at hm
  have hle := hm.2.2.2
  have h4 : msg.N_MSG_REGISTERS.val = 4 := by simp [msg.N_MSG_REGISTERS]
  unfold msgLen
  split_ifs <;> omega

set_option maxHeartbeats 16000000 in
/-- **FrameBatch on the selected mapped PML4 at `VmEptState`** (module docstring;
`decode_invocation_pml4_fbJVM`'s checks with the VM batch loop and tail): every decode failure
leaves the state unchanged with the spec's error; a decoded batch runs `VmEptState.fbLoopV`.
[J] `SpecGlob` and the running caller at the reached dispatch. -/
theorem VmEptState.selectedFrameBatchMappedS3 [P1.PlainStore st]
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    (hRef : ArchRefines arI AR) (hAT : P0.ArchTotal arI) (hKD : MRKeepD arI AR) (hsg : SpecGlob σ)
    {ct cptr len buf ptr asid : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Pml4 ptr true asid) ex args exs)
    (hbuf : msg.lookup_ipc_buffer st s false ct = ok buf) (hRun : ZvCtRun σ ct) (hlen120 : len.val ≤ 120)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a fl4_abi.label.X86PML4FrameBatch len (cslotAddr sl)
      (.Pml4 ptr true asid) blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp fl4_abi.label.X86PML4FrameBatch.bv args (Fl4Spec.toBl cptr.bv) sl
          (.Pml4 ptr true asid) exs buffer) s res ∨
      VDispReplyVEX (L := L) arI (AR := AR) on rc σ blk call don
        (specDecV fp fl4_abi.label.X86PML4FrameBatch.bv args (Fl4Spec.toBl cptr.bv) sl
          (.Pml4 ptr true asid) exs buffer) ct s res ⦄ := by
  let lbl := fl4_abi.label.X86PML4FrameBatch
  let argsU : List U64 := args.map fun x => (⟨x⟩ : U64)
  have hmap : argsU.map UScalar.bv = args := zv_map_mk args
  have hct := q.current
  have hlen : len.val = argsU.length := q.length
  have hargs : ∀ (i : U64) x, argsU[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x := q.words
  have hl : argsU.length ≤ 120 := by rw [← hlen]; exact hlen120
  have B := J.1.1
  have hR := B.xtop.fin.2.1
  have hPl : Placed Z.th := B.xtop.rel.1
  have hAs := q.absSlot
  have hok := (B.vsc.caps B.xtop.rel.2.1.2.2.1).at B.xtop.rel.2.1.2.2.1 hAs.isSlot q.capAt (by simp)
  have h0' : asid ≠ 0#u64 := (hok.2.2 rfl).1
  have h20 : asid.val < 2 ^ 20 := (hok.2.2 rfl).2
  have hbm : buf ≠ 0#u64 → ∃ sp, BufMap Z.B buf sp := by
    intro hb0
    have hctH : Z.th ct = some .tcb := (B.xtop.curTcb (B.curEq hct).1).1
    have hctT : ct ∈ Z.T := B.thT ct hctH
    obtain ⟨x, hk, hwx⟩ := B.buf ct hctT
    have hL := lookup_buf_full s σ B.xtop.rel.2.1.1 B.xtop.rel.2.1.2.1 hctH hk (JAtZB.xferH B).1 false
    rw [hbuf, WP.spec_ok] at hL
    cases hq : Endp.ipcBufOf false x with
    | none => exact absurd (hL.1.2 hq) hb0
    | some q' => exact ⟨q', (JAtZB.xferH B).2.1 ct hctT x false q' hk hq buf (hL.2 hwx q' hq)⟩
  have hFlush : lbl ≠ fl4_abi.label.X86PML4Flush := by
    dsimp only [lbl]
    unfold fl4_abi.label.X86PML4FrameBatch fl4_abi.label.X86PML4Flush
    decide
  have hsFlush : Fl4Spec.dataToNat lbl.bv ≠ Fl4Spec.fl4Pml4FlushLabel :=
    fun h => hFlush ((pml4_label lbl).1 h)
  have hsBatch : Fl4Spec.dataToNat lbl.bv = Fl4Spec.fl4FrameBatchLabel := (pml4fb_label lbl).2 rfl
  have hAbs : specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Pml4 ptr true asid) exs buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
          (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4ArchInvocation.frameBatch
            (Fl4Spec.decodeFrameBatch (Z := Unit) (argsU.map UScalar.bv) (.pml4Cap ptr.bv (some asid.bv)) exs))) := by
    rw [hmap]
    show Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
          (Fl4Spec.fl4ArchDecodeInvocation (Z := Unit) lbl.bv args (Fl4Spec.toBl cptr.bv) sl
            (.pml4Cap ptr.bv (some asid.bv)) exs)) = _
    simp only [Fl4Spec.fl4ArchDecodeInvocation, if_neg hsFlush, if_pos hsBatch]
  have fail (err : error.Exc) (e : Fl4Spec.SyscallError) (hRel : ErrRel err e)
      (hd : ExceptT.run (Fl4Spec.decodeFrameBatch (Z := Unit) (argsU.map UScalar.bv)
        (.pml4Cap ptr.bv (some asid.bv)) exs) σ = ({(.error e, σ)}, False)) :
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Pml4 ptr true asid) exs buffer) s (.Err err, s, a) ∨
      VDispReplyVEX (L := L) arI (AR := AR) on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Pml4 ptr true asid) exs buffer) ct s
        (.Err err, s, a) := by
    rw [hAbs]
    exact Or.inl (Or.inl ⟨err, rfl, rfl, ⟨e, run_liftME_err (run_liftME_err (run_liftME_err hd)), hRel⟩, J.anyX arI⟩)
  change syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Pml4 ptr true asid)
    blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Pml4 ptr true asid) exs buffer) s res ∨
      VDispReplyVEX (L := L) arI (AR := AR) on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Pml4 ptr true asid) exs buffer) ct s res ⦄
  unfold syscall.decode_invocation
  rw [hct]; simp only [bind_ok]
  unfold vspace.decode
  rw [hct]; simp only [bind_ok]
  rw [if_neg hFlush, if_pos (show lbl = fl4_abi.label.X86PML4FrameBatch from rfl)]
  unfold vspace.decode_frame_batch
  rw [hct]; simp only [bind_ok, ↓reduceIte]
  refine WP.spec_bind (check_vspace_fb s σ hR ptr asid h0') ?_
  rintro r (⟨rfl, hf⟩ | ⟨e, rfl, hdec⟩)
  swap
  · rw [fb_mapErr_err]
    simp only [bind_tc_ok, bind_ok, fb_branch_err, fb_fromResidual, WP.spec_ok]
    exact fail _ _ (Or.inr ⟨0#u64, rfl, rfl⟩) (hdec _ _)
  rw [fb_mapErr_ok]
  simp only [bind_tc_ok, bind_ok, fb_branch_ok]
  try simp only [WP.uncurry'_pair]
  try simp only [uncurry_apply_pair]
  try simp only [Aeneas.Std.uncurry]
  try dsimp only
  have hfd := decodeFrameBatch_run (args := argsU.map UScalar.bv) (ex := exs) hf
  -- no header
  by_cases hl1 : len < 1#u64
  · simp only [hl1, ↓reduceIte, error.truncated, bind_ok, WP.spec_ok]
    have h1 : (argsU.map UScalar.bv).length < 1 := by rw [List.length_map, ← hlen]; scalar_tac
    exact fail _ .truncatedMessage (Or.inl trivial) (by rw [hfd, fbDecP_short h1])
  simp only [hl1, ↓reduceIte]
  have h1 : ¬ (argsU.map UScalar.bv).length < 1 := by rw [List.length_map, ← hlen]; scalar_tac
  obtain ⟨a0, ha0⟩ : ∃ a0, argsU[0]? = some a0 := by
    cases h : argsU with
    | nil => rw [h] at h1; simp at h1
    | cons a r => exact ⟨a, rfl⟩
  have hhd : Fl4Spec.the (argsU.map UScalar.bv : List Fl4Spec.Data)[0]? = a0.bv := by
    rw [List.getElem?_map, ha0]; rfl
  rw [hargs 0#u64 a0 ha0]
  simp only [bind_ok, lift]
  rw [show vspace.frame_batch.COUNT_SHIFT = 8#u64 from (by unfold vspace.frame_batch.COUNT_SHIFT; rfl),
        show a0 >>> (8#u64 : U64) = ok ⟨a0.bv >>> 8⟩ from shr_u64_eq a0 8#u64 (by decide)]
  simp only [bind_ok, lift]
  rw [show vspace.frame_batch.DEPTH_SHIFT = 16#u64 from (by unfold vspace.frame_batch.DEPTH_SHIFT; rfl),
        show a0 >>> (16#u64 : U64) = ok ⟨a0.bv >>> 16⟩ from shr_u64_eq a0 16#u64 (by decide)]
  simp only [bind_ok, lift]
  refine WP.spec_bind (fb_words a0) ?_
  rintro words hw
  refine WP.spec_bind P0.Consts.vspace.frame_batch.DEFINED.spec ?_
  rintro i2 hi2
  try simp only [bind_ok, lift]
  have hdep : Fl4Spec.dataToNat ((a0.bv >>> 16) &&& 0x7f#64) =
      ((⟨a0.bv >>> 16⟩ : U64) &&& 127#u64).val := fb_and_val _ _
  have hnn : Fl4Spec.dataToNat ((a0.bv >>> 8) &&& 0xff#64) = ((⟨a0.bv >>> 8⟩ : U64) &&& 255#u64).val :=
    fb_and_val _ _
  have hIA : ∀ (hh : Fl4Spec.fbOpOf (Fl4Spec.dataToNat (a0.bv &&& 0x3#64)) = none ∨
      (a0.bv &&& ~~~Fl4Spec.fbDefined ≠ 0 ∨ Fl4Spec.dataToNat ((a0.bv >>> 16) &&& 0x7f#64) = 0 ∨
        Fl4Spec.dataToNat ((a0.bv >>> 16) &&& 0x7f#64) > 64)),
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Pml4 ptr true asid) exs buffer) s
        (.Err (.Sys (.InvalidArgument 0#u64)), s, a) ∨
      VDispReplyVEX (L := L) arI (AR := AR) on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Pml4 ptr true asid) exs buffer) ct s
        (.Err (.Sys (.InvalidArgument 0#u64)), s, a) := fun hh =>
    fail _ (.invalidArgument 0) (Or.inl rfl) (by rw [hfd, fbDecP_hdr h1 (by rw [hhd]; exact hh)])
  -- reserved bits
  by_cases hd1 : ((a0 &&& ~~~i2) != 0#u64) = true
  · simp only [hd1, ↓reduceIte, error.invalid_arg, bind_ok, WP.spec_ok]
    exact hIA (Or.inr (Or.inl ((fb_defined' a0 i2 hi2).1 hd1)))
  simp only [hd1, Bool.false_eq_true, ↓reduceIte]
  rcases hw with ⟨rfl, hnone⟩ | ⟨op', hop', hwv, hw0, hcpy⟩
  · simp only [eq_self_iff_true, ↓reduceIte, error.invalid_arg, bind_ok, WP.spec_ok]
    exact hIA (Or.inl hnone)
  simp only [hw0, ↓reduceIte]
  by_cases hd2 : (⟨a0.bv >>> 16⟩ : U64) &&& 127#u64 = 0#u64
  · simp only [hd2, ↓reduceIte, error.invalid_arg, bind_ok, WP.spec_ok]
    exact hIA (Or.inr (Or.inr (Or.inl (by rw [hdep, hd2]; rfl))))
  simp only [hd2, ↓reduceIte]
  by_cases hd3 : (⟨a0.bv >>> 16⟩ : U64) &&& 127#u64 > 64#u64
  · simp only [hd3, ↓reduceIte, error.invalid_arg, bind_ok, WP.spec_ok]
    exact hIA (Or.inr (Or.inr (Or.inr (by rw [hdep]; scalar_tac))))
  simp only [hd3, ↓reduceIte]
  have h2 : ¬ (Fl4Spec.the (argsU.map UScalar.bv : List Fl4Spec.Data)[0]? &&& ~~~Fl4Spec.fbDefined ≠ 0 ∨
      Fl4Spec.dataToNat ((Fl4Spec.the (argsU.map UScalar.bv : List Fl4Spec.Data)[0]? >>> 16) &&& 0x7f#64) = 0 ∨
      Fl4Spec.dataToNat ((Fl4Spec.the (argsU.map UScalar.bv : List Fl4Spec.Data)[0]? >>> 16) &&& 0x7f#64) > 64) := by
    have hd1' : ¬ a0.bv &&& ~~~Fl4Spec.fbDefined ≠ 0 := fun h => hd1 ((fb_defined' a0 i2 hi2).2 h)
    rw [hhd, hdep]
    have : ((⟨a0.bv >>> 16⟩ : U64) &&& 127#u64).val ≠ 0 := fun h => hd2 (UScalar.eq_of_val_eq (by simpa using h))
    have : ¬ ((⟨a0.bv >>> 16⟩ : U64) &&& 127#u64).val > 64 := fun h => hd3 (by scalar_tac)
    tauto
  have hQ := fbDecP_some (p := ptr.bv) (asid := asid.bv) (ex := exs) h1 (by rw [hhd]; exact hop') h2
  -- the entries' words
  have hwn : words.val * ((⟨a0.bv >>> 8⟩ : U64) &&& 255#u64).val ≤ 3 * 255 := by
    have : ((⟨a0.bv >>> 8⟩ : U64) &&& 255#u64).val ≤ 255 := by
      rw [UScalar.val_and]; exact Nat.le_trans Nat.and_le_right (by decide)
    have : words.val ≤ 3 := by rw [hwv]; cases op' <;> decide
    exact Nat.mul_le_mul (by assumption) (by assumption)
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  by_cases hl2 : len < i6
  · simp only [hl2, ↓reduceIte, error.truncated, bind_ok, WP.spec_ok]
    have h3 : (argsU.map UScalar.bv : List Fl4Spec.Data).length < 1 + op'.words *
        Fl4Spec.dataToNat ((Fl4Spec.the (argsU.map UScalar.bv : List Fl4Spec.Data)[0]? >>> 8) &&& 0xff#64) := by
      rw [List.length_map, hhd, hnn, ← hwv, ← hlen]; scalar_tac
    exact fail _ .truncatedMessage (Or.inl trivial) (by rw [hfd, hQ]; unfold fbDecQ; rw [if_pos h3])
  simp only [hl2, ↓reduceIte]
  have h3 : ¬ (argsU.map UScalar.bv : List Fl4Spec.Data).length < 1 + op'.words *
      Fl4Spec.dataToNat ((Fl4Spec.the (argsU.map UScalar.bv : List Fl4Spec.Data)[0]? >>> 8) &&& 0xff#64) := by
    rw [List.length_map, hhd, hnn, ← hwv, ← hlen]; scalar_tac
  -- extra cap 0: the lookup CNode
  obtain ⟨hXl, hXs, hXz⟩ := q.extra
  rw [vsExtra_at ex 0#usize (by decide) _ (exAt_idx0 ex)]
  simp only [bind_ok]
  by_cases hx0 : exAt ex 0 = 0#u64
  · simp only [hx0, ↓reduceIte, error.truncated, bind_ok, WP.spec_ok]
    have hl0 : exs.length < 1 := by
      by_contra hn
      have := (srcOK_facts hPl (hXs 0 (by omega))).1
      exact this hx0
    exact fail _ .truncatedMessage (Or.inl trivial) (by rw [hfd, hQ]; unfold fbDecQ; rw [if_neg h3, if_pos hl0])
  simp only [hx0, ↓reduceIte]
  have hl0 : ¬ exs.length < 1 := fun h => hx0 (hXz 0 (by omega) (by decide))
  obtain ⟨y0, rest, hy⟩ : ∃ y0 rest, exs = y0 :: rest := by
    cases h : exs with
    | nil => rw [h] at hl0; simp at hl0
    | cons a r => exact ⟨a, r, rfl⟩
  obtain ⟨-, hIs0, -, cv, hcv, hy1, hcr0, hcvv0, -⟩ := srcOK_facts hPl (hXs 0 (by omega))
  have hthe0 : (Fl4Spec.the exs[0]?).1 = absCap cv := by subst hy; exact hy1
  rw [slot_cap_eq, hcv]
  simp only [bind_ok]
  cases cv
  case CNode cp cr cg cgs =>
    simp only [bind_ok, ↓reduceIte]
    have h5 : Fl4Spec.isCnodeCap (Fl4Spec.the exs[0]?).1 = true := by rw [hthe0]; rfl
    -- extra cap 1: the destination CNode (`dest_cnode`)
    rw [vsExtra_at ex 1#usize (by decide) _ (exAt_idx1 ex)]
    simp only [bind_ok]
    refine WP.spec_bind (show _ ⦃ dc => (dc = .CNode cp cr cg cgs ∨
        ∃ x, vspace.extra ex 1#usize = ok (some x) ∧ capAt (L.mem s) x = ok dc) ∧
        (if op' = .copyMap ∧ exs.length > 1 then (Fl4Spec.the exs[1]?).1
          else (Fl4Spec.the exs[0]?).1) = absCap dc ∧ CapValid Z.th dc ∧ CapWf dc ∧
        ∃ y, IsSlot Z.th y ∧ capV (L.mem s) y = dc ⦄ from ?_) ?_
    · by_cases hx1 : exAt ex 1 = 0#u64
      · simp only [hx1, ↓reduceIte, WP.spec_ok]
        have hl1 : ¬ exs.length > 1 := fun h => (srcOK_facts hPl (hXs 1 h)).1 hx1
        exact ⟨Or.inl (by first | rfl | trivial), by rw [if_neg (fun h => hl1 h.2)]; exact hthe0, hcvv0, hcr0.1,
          _, hIs0, capV_of_capAt hcv⟩
      simp only [hx1, ↓reduceIte]
      have hl1 : exs.length > 1 := by
        by_contra hn
        exact hx1 (hXz 1 (by omega) (by decide))
      have hx1e : vspace.extra ex 1#usize = ok (some (exAt ex 1)) := by
        rw [vsExtra_at ex 1#usize (by decide) _ (exAt_idx1 ex), if_neg hx1]
      by_cases hcm : op' = .copyMap
      · have hcm' : a0 &&& vspace.frame_batch.OP = vspace.frame_batch.COPY_MAP := hcpy.2 hcm
        simp only [hcm', ↓reduceIte]
        obtain ⟨-, hIs1, -, cv1, hcv1, hy11, hcr1, hcvv1, -⟩ := srcOK_facts hPl (hXs 1 hl1)
        rw [slot_cap_eq, hcv1, WP.spec_ok]
        refine ⟨Or.inr ⟨_, hx1e, hcv1⟩, ?_, hcvv1, hcr1.1, _, hIs1, capV_of_capAt hcv1⟩
        rw [if_pos ⟨hcm, hl1⟩, List.getElem?_eq_getElem hl1]; exact hy11
      · have hcm' : ¬ a0 &&& vspace.frame_batch.OP = vspace.frame_batch.COPY_MAP := fun h => hcm (hcpy.1 h)
        simp only [hcm', ↓reduceIte, WP.spec_ok]
        exact ⟨Or.inl (by first | rfl | trivial), by rw [if_neg (fun h => hcm h.1)]; exact hthe0, hcvv0, hcr0.1,
          _, hIs0, capV_of_capAt hcv⟩
    rintro dc ⟨-, hdeq, hdcv, hdcw, hdcs⟩
    refine WP.spec_bind (show _ ⦃ b1 => b1 = Fl4Spec.isCnodeCap (absCap dc) ⦄ from ?_) ?_
    · cases dc <;> first | exact rfl | (simp only [WP.spec_ok]; rfl) | (simp only [WP.spec_ok]; decide) | simp [WP.spec_ok, absCap, Fl4Spec.isCnodeCap]
    rintro b1 rfl
    by_cases h6 : Fl4Spec.isCnodeCap (absCap dc) = true
    swap
    · simp only [h6, Bool.false_eq_true, ↓reduceIte, error.invalid_cap, bind_ok, WP.spec_ok]
      have h6' : ¬ Fl4Spec.isCnodeCap (if op' = .copyMap ∧ exs.length > 1 then (Fl4Spec.the exs[1]?).1
          else (Fl4Spec.the exs[0]?).1) = true := by rw [hdeq]; exact h6
      exact fail _ (.invalidCapability 2) (Or.inr ⟨2#u64, rfl, rfl⟩)
        (by rw [hfd, hQ]; unfold fbDecQ; rw [if_neg h3, if_neg hl0, if_pos h5, if_neg h6'])
    simp only [h6, ↓reduceIte]
    have h6' : Fl4Spec.isCnodeCap (if op' = .copyMap ∧ exs.length > 1 then (Fl4Spec.the exs[1]?).1
        else (Fl4Spec.the exs[0]?).1) = true := by rw [hdeq]; exact h6
    have hb : fbDecP ptr.bv asid.bv (argsU.map UScalar.bv) exs =
        .ok (fbDecB ptr.bv asid.bv (argsU.map UScalar.bv) exs op') :=
      hQ.trans (fbDecQ_ok h3 hl0 h5 h6')
    have hDs : ExceptT.run (Fl4Spec.decodeFrameBatch (Z := Unit) (argsU.map UScalar.bv)
        (.pml4Cap ptr.bv (some asid.bv)) exs) σ =
        ({(.ok (fbDecB ptr.bv asid.bv (argsU.map UScalar.bv) exs op'), σ)}, False) := by rw [hfd, hb]
    have hDec : DecOut (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Pml4 ptr true asid) exs buffer) σ
        (.base (.invokeArchObject (.frameBatch (fbDecB ptr.bv asid.bv (argsU.map UScalar.bv) exs op')))) := by
      rw [hAbs]; exact DecOut.of_eq (run_liftME_ok (run_liftME_ok (run_liftME_ok hDs)))
    rw [show vspace.frame_batch.MAP_RIGHTS_SHIFT = 24#u64 from (by unfold vspace.frame_batch.MAP_RIGHTS_SHIFT; rfl),
      show a0 >>> (24#u64 : U64) = ok ⟨a0.bv >>> 24⟩ from shr_u64_eq a0 24#u64 (by decide)]
    simp only [bind_ok, lift]
    rw [show vspace.frame_batch.CAP_RIGHTS_SHIFT = 28#u64 from (by unfold vspace.frame_batch.CAP_RIGHTS_SHIFT; rfl),
      show a0 >>> (28#u64 : U64) = ok ⟨a0.bv >>> 28⟩ from shr_u64_eq a0 28#u64 (by decide)]
    simp only [bind_ok, lift]
    rw [show vspace.frame_batch.ATTR_SHIFT = 32#u64 from (by unfold vspace.frame_batch.ATTR_SHIFT; rfl),
      show a0 >>> (32#u64 : U64) = ok ⟨a0.bv >>> 32⟩ from shr_u64_eq a0 32#u64 (by decide)]
    simp only [bind_ok, lift]
    refine WP.spec_bind P0.Consts.vspace.frame_batch.DEFER_DELETE_FLUSH.spec ?_
    rintro i13 hi13
    try simp only [bind_ok, lift]
    have hn255 : ((⟨a0.bv >>> 8⟩ : U64) &&& 255#u64).val ≤ 255 := by
      rw [UScalar.val_and]; exact Nat.le_trans Nat.and_le_right (by decide)
    exact WP.spec_mono (J.fbLoopV hni hRef hAT hKD hct hRun ptr asid buf argsU hargs _ _ words _ _ _ _ _ _ _ _
      hwv hn255
      (by show Fl4Spec.fbEntries _ _ (Fl4Spec.dataToNat ((Fl4Spec.the (argsU.map UScalar.bv : List Fl4Spec.Data)[0]? >>> 8) &&& 0xff#64)) = _
          rw [hhd, hnn]
          try rfl)
      (by have h3' := h3; rw [List.length_map, hhd, hnn, ← hwv] at h3'; omega)
      (fbCtx_mk hni h0' h20 hf hhd hop' hcpy hd2 hd3 hi13 hthe0 hdeq h6 ⟨_, _, _, _, rfl⟩ hcvv0 hcr0.1 hdcv hdcw
        (by omega)) hbm ⟨⟨_, hIs0, capV_of_capAt hcv⟩, hdcs⟩ (B.zNoBlk hsg) hDec on rc blk call don
      (fun _ _ _ _ _ => rfl)) fun _ h => Or.inr h
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, error.invalid_cap, bind_ok, WP.spec_ok]
    have h5 : ¬ Fl4Spec.isCnodeCap (Fl4Spec.the exs[0]?).1 = true := by
      rw [hthe0]
      intro h
      obtain ⟨_, _, _, _, he⟩ := fb_isCN h
      cases he
    exact fail _ (.invalidCapability 1) (Or.inr ⟨1#u64, rfl, rfl⟩)
      (by rw [hfd, hQ]; unfold fbDecQ; rw [if_neg h3, if_neg hl0, if_neg h5])

end

end Fl4Proofs.P3
