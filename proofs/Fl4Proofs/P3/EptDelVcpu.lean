/-
P3 (line mmuAD, gen 42b43, the Architect's ruling item 1): **the delete of a slot holding a `Vcpu` cap at
`VmEptState`**, final or not — FL4's `cdt::delete(slot, true)` (cdt.rs l. 309-316) of a slot holding `Vcpu v` against
the spec's `capDeleteVF` (Ext/VirtKernelF: `finaliseCapVF` of a `vcpuCap` detaches its thread with `vcpuDetachF` when
final, and does nothing otherwise).

* FL4's finalisation (objects.rs l. 265): `vcpu::finalise` iff final (vcpu.rs l. 737-754): `stall` (no write on a
  single-core state, P3/JAtZBDetach's `zv_vcpu_stall_id`), `vcpu_release` (`ARKeep`), the bound thread's `detach`
  (both branches, `TS_RUNNING_VM` included: P3/EptReport's chain, `VmBaseF.detachF2`, paired with the spec's
  `vcpuDetachF` of the thread the spec VCPU names, `VBind`), then the unlink from the VCPU list.
* **`VmEptState.unlinkV`**: the unlink at `VmEptState V` — the list head word (`JAtZB.vheadJD`) or the previous VCPU's
  `NEXT` word, then the next VCPU's `PREV` word (`JAtZB.vcpuWrB`; `VRel` by **`VRel.wrLink`**: a link word is an unread
  offset, P3/JAtZV3's `VUnread.ofRange`); after it `JAtZB` and `EptCore` (`EptCore.ofFoot`: the words are `VFoot`
  words, the slots kept, **`slotsSame_of_nsw`**), `VList (V \ {v})` (P3/JExtVListSteps' `vlist_unlink`), the written
  words **`UnlW`** (none a `JW` / `SW` word: `FinPl.nbr`).
* **`VmEptState.finVcpu`**: `vcpu::finalise` at `VmEptState`: the spec outcome of `finaliseCapVF` (the spec lemmas
  **`finCapVF_vcpu_false`**, **`finCapVF_vcpu_none`**, **`finCapVF_vcpu_bound`**), `VmEptState V` after the detach with
  `v`'s `TCB` word 0, and `unlinkV`'s post after.
* **`VmEptState.delVcpu`**: FL4's delete of a slot holding `Vcpu v` ends in `Ok ()` with an outcome of `capDeleteVF`,
  `VmEptState V'` at the new ghost, the slot null, the other slots and `ksb` kept; `V' = V \ {v}` when the spec cap is
  final (the unbound VCPU leaves `V`; its spec object stays, detached, which the weakened `VOnly` of gen 42b41 allows),
  `V' = V` otherwise. Through P3/EptDelRoot's **`VmEptState.delVcpuStep`** (beside `delEptStep`, both on the shared
  emptying `JAtZB.delStep`); the finality: FL4's `finalHyp_full`, a non-final cap's MDB neighbour (`isFinal_vcpu_false`),
  a final cap alone (`VcpuChunked`, `vcpu_alone`).

Premises: `P0.ArchTotal`, `ZvVirtAgree` [P], `ARKeep` [P] (as P3/EptReport's `detachF2`). No named premise added. No
route through `JAtZV3`. New file; the in-place generalisations it uses are listed in P3/EptDelRoot (`VcpuCore.ofSetW`,
`JAtZB.delStep`), P3/XTopJointFinVt (`JAtZB.vheadJD`) and P3/JAtZBWr (`JAtZB.vcpuWrB`).
-/
import Fl4Proofs.P3.EptDelRoot
import Fl4Proofs.P3.EptReport
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

/-! ## The spec's finalisation of a `vcpuCap` -/

section
open Fl4Spec Classical

/-- `finaliseCapVF` of a final `Vcpu` cap, unfolded. -/
theorem finCapVF_vcpu_true (v : U64) :
    finaliseCapVF (Z := Unit) (absCap (.Vcpu v)) true = (do
      let st ← getVcpu v.bv
      match st.tcb with
      | some t => vcpuDetachF t
      | none => pure ()
      return (.nullCap, .nullCap)) := rfl

/-- A non-final `Vcpu` cap's `finaliseCapVF` does nothing. -/
theorem finCapVF_vcpu_false (v : U64) (σ : State Unit) :
    ((Cap.nullCap, Cap.nullCap), σ) ∈ (finaliseCapVF (Z := Unit) (absCap (.Vcpu v)) false σ).1 :=
  Set.mem_singleton _

/-- A final `Vcpu` cap of a VCPU bound to no thread: nothing. -/
theorem finCapVF_vcpu_none {v : U64} {σ : State Unit} {vs : VcpuState}
    (hk : σ.kheap v.bv = some (.archObj (.vcpu vs))) (ht : vs.tcb = none) :
    ((Cap.nullCap, Cap.nullCap), σ) ∈ (finaliseCapVF (Z := Unit) (absCap (.Vcpu v)) true σ).1 := by
  rw [finCapVF_vcpu_true]
  refine mem_bind_nd (x := (vs, σ)) (by rw [zv_getVcpu_eq hk]; exact Set.mem_singleton _) ?_
  simp only [ht]
  exact Set.mem_singleton _

/-- A final `Vcpu` cap of a VCPU bound to `t`: `vcpuDetachF t`. -/
theorem finCapVF_vcpu_bound {v : U64} {σ σ' : State Unit} {vs : VcpuState} {t : ObjRef}
    (hk : σ.kheap v.bv = some (.archObj (.vcpu vs))) (ht : vs.tcb = some t)
    (hd : vcpuDetachF (Z := Unit) t σ = ({((), σ')}, False)) :
    ((Cap.nullCap, Cap.nullCap), σ') ∈ (finaliseCapVF (Z := Unit) (absCap (.Vcpu v)) true σ).1 := by
  rw [finCapVF_vcpu_true]
  refine mem_bind_nd (x := (vs, σ)) (by rw [zv_getVcpu_eq hk]; exact Set.mem_singleton _) ?_
  simp only [ht]
  exact mem_bind_nd (x := ((), σ')) (by rw [hd]; exact Set.mem_singleton _) (Set.mem_singleton _)

end

/-! ## FL4 helpers -/

section
open Fl4Proofs.P0.Consts
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}

/-- `vcpu.get` reads the VCPU word. -/
theorem dv_vget (s : S) (v o : U64) :
    vcpu.get st s v o ⦃ x => x = L.mem s (core.num.U64.wrapping_add v o) ⦄ := by
  unfold vcpu.get; simp only [lift, bind_ok]; exact P1.LawfulStore.read_spec s _

/-- A final `Vcpu` cap's `finalise_cap` is `vcpu::finalise` (objects.rs l. 265). -/
theorem finCap_vcpu_ok {s : S} {a : A} {v : U64} {s1 : S} {a1 : A}
    (h : vcpu.finalise st arI s a v = ok (s1, a1)) :
    objects.finalise_cap st arI s a (.Vcpu v) true false = ok ((.Null, .Null), s1, a1) := by
  unfold objects.finalise_cap objects.finalise_cap_object
  simp only [bind_ok, ↓reduceIte]
  show (do
      let (s1', a1') ← vcpu.finalise st arI s a v
      ok ((capability.Cap.Null, capability.Cap.Null), s1', a1')) = _
  rw [h]
  simp only [bind_tc_ok, bind_ok]

/-- Writes of no slot word keep every slot. -/
theorem slotsSame_of_nsw {th : TypedHeap} (hP : Placed th) {s s' : S} {W : U64 → Prop}
    (hW : P1.WritesIn st s s' W) (hn : ∀ b, W b → ¬ Sched.SlotWd th b) : SlotsSame th (L.mem s) (L.mem s') := by
  intro y hy
  have g : ∀ k, Off k → L.mem s' (wordOf y k) = L.mem s (wordOf y k) := fun k hk =>
    hW.mem_eq (slot_word_aligned hP hy hk) fun hb => hn _ hb ⟨y, hy, k, hk, rfl⟩
  have g0 := g 0#u64 off0
  rw [wordOf_zero] at g0
  exact ⟨g0, g _ off8, g _ off16, g _ off24⟩

/-- **The words `vcpu::finalise`'s unlink of `v` writes** (vcpu.rs l. 745-753): the list head word or the previous
VCPU's `NEXT` word, and the next VCPU's `PREV` word. -/
def UnlW (st : machine.Store S) [L : P1.LawfulStore st] (s : S) (v b : U64) : Prop :=
  (L.mem s (vPrevA v) = 0#u64 ∧ b = P1.vHeadA st s) ∨
    (L.mem s (vPrevA v) ≠ 0#u64 ∧ b = P1.vNextA (L.mem s (vPrevA v))) ∨
    (L.mem s (P1.vNextA v) ≠ 0#u64 ∧ b = vPrevA (L.mem s (P1.vNextA v)))

/-- **A write of a VCPU's `NEXT` or `PREV` word keeps `VRel`** (an unread offset, `VUnread.ofRange`; the other VCPUs'
images untouched). -/
theorem VRel.wrLink {V : Set U64} {σ : Fl4Spec.State Unit} {s : S} (Vr : VRel V σ (L.mem s))
    (hf : ∀ u ∈ V, u.val % 32768 = 0 ∧ u.val + 32768 ≤ 2 ^ 64)
    (hvv : ∀ u ∈ V, ∀ p ∈ V, u ≠ p → u.val + 32768 ≤ p.val ∨ p.val + 32768 ≤ u.val)
    {p w : U64} (hp : p ∈ V) (hw : w.val = p.val + 20488 ∨ w.val = p.val + 20496) (x : U64) :
    VRel V σ (L.mem (L.wr s w x)) := by
  have hal : P1.Aligned w := by have := (hf p hp).1; unfold P1.Aligned; omega
  have hW : P1.WritesIn st s (L.wr s w x) (· = w) := P1.writesIn_wr hal
  intro u hu vs hk
  have R0 := Vr u hu vs hk
  by_cases e : u = p
  · subst e
    have hfu := (hf u hu).2
    have ht : Fl4Spec.VcpuLay.TCB.toNat = 20480 := rfl
    have ho0 : (BitVec.ofNat 64 (w.val - u.val)).toNat = w.val - u.val := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    exact v3_rel' (mem := vmemW (L.mem s)) (mem' := vmemW (L.mem (L.wr s w x)))
      (o0 := BitVec.ofNat 64 (w.val - u.val))
      (VUnread.ofRange (by rw [ho0]; omega) (by rw [ho0]; omega) (by rw [ho0]; omega) (by rw [ho0]; omega)
        (by rw [ho0]; omega) (by rw [ho0]; omega) (by rw [ho0]; omega))
      (v3_agree hfu fun b hb _ _ hne => hW.mem_eq hb fun e' => hne (by rw [e', ho0]; omega))
      (fun e' => by have h := congrArg BitVec.toNat e'; rw [ho0, ht] at h; omega) R0
  · refine VirtVcpuRel.VcpuRel.congr ?_ R0
    refine v3_agreeAll (hf u hu).2 fun b hb b1 b2 => hW.mem_eq hb fun e' => ?_
    rw [e'] at b1 b2
    rcases hvv u hu p hp e with h | h <;> omega

end

/-! ## The unlink, `vcpu::finalise` and the delete at `VmEptState` -/

section
open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P1
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

set_option maxHeartbeats 4000000 in
/-- **`vcpu::finalise`'s unlink of `v ∈ V` at `VmEptState V`** (module docstring). -/
theorem VmEptState.unlinkV (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {v : U64} (hv : v ∈ V) :
    (do
      let prev ← vcpu.get st s v vcpu.PREV
      let next ← vcpu.get st s v vcpu.NEXT
      let s3 ←
        if prev = 0#u64
        then obj.ks_set st s layout.ks.VCPU_HEAD next
        else vcpu.set st s prev vcpu.NEXT next
      if next != 0#u64
      then
        let s4 ← vcpu.set st s3 next vcpu.PREV prev
        ok (s4, a)
      else ok (s3, a)) ⦃ r => r.2 = a ∧ ∃ (Ac1 : Set U64) (Lst1 : U64 → List U64),
        JAtZB (L := L) arI AR Z H Cs Ac1 Lst1 D r.1 a σ ∧ EptCore (L := L) X XL Z.th r.1 σ ∧
        VList st (V \ {v}) Z.th r.1 ∧ VRel V σ (L.mem r.1) ∧ SlotsSame Z.th (L.mem s) (L.mem r.1) ∧
        P1.WritesIn st s r.1 (UnlW st s v) ∧ (∀ b, UnlW st s v b → ¬ JW V Z.th b ∧ ¬ SW Z.th b) ⦄ := by
  have B := J.1.1
  have C := J.1.2
  have Ly := B.jvLay C.vm
  have hf := Ly.vfit
  have Vl := C.vl
  have hP := B.xtop.rel.1
  have F := B.finPlV C.vm Vl hv
  have hhv := B.hhv C.vm
  have hhd : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val B.kern.ksbFit
  refine WP.spec_bind (dv_vget s v vcpu.PREV) fun pv ep => ?_
  refine WP.spec_bind (dv_vget s v vcpu.NEXT) fun nx en => ?_
  have ep' : pv = L.mem s (vPrevA v) := ep
  have en' : nx = L.mem s (P1.vNextA v) := en
  subst ep' en'
  have pvV : L.mem s (vPrevA v) ≠ 0#u64 → L.mem s (vPrevA v) ∈ V := Vl.hP v hv
  have nxV : L.mem s (P1.vNextA v) ≠ 0#u64 → L.mem s (P1.vNextA v) ∈ V := Vl.next v hv
  -- the written words
  have hU : ∀ b, UnlW st s v b → P1.Aligned b ∧ ¬ JW V Z.th b ∧ ¬ SW Z.th b := by
    rintro b (⟨-, rfl⟩ | h | h)
    · exact F.nbr _ (Or.inl rfl)
    · exact F.nbr _ (Or.inr (Or.inl h))
    · exact F.nbr _ (Or.inr (Or.inr h))
  have hNS : ∀ b, UnlW st s v b → ¬ SlotWd Z.th b := by
    rintro b (⟨-, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩) hb
    · exact B.slotWd_head hb rfl
    · have := lay_next_val (hf _ (pvV h0)).2
      rcases B.slotWd_vcpu C.vm hb _ (pvV h0) with h | h <;> omega
    · have := lay_prev_val (hf _ (nxV h0)).2
      rcases B.slotWd_vcpu C.vm hb _ (nxV h0) with h | h <;> omega
  have hVF : ∀ b, UnlW st s v b → VFoot (L := L) V Z s σ b := by
    rintro b (⟨-, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩)
    · left
      refine Or.inr (Or.inl ⟨?_, ?_, Or.inl ?_⟩) <;> rw [hhd] <;> omega
    · right
      have := lay_next_val (hf _ (pvV h0)).2
      exact ⟨_, pvV h0, by omega, by omega⟩
    · right
      have := lay_prev_val (hf _ (nxV h0)).2
      exact ⟨_, nxV h0, by omega, by omega⟩
  have FIN : ∀ s4, P1.WritesIn st s s4 (UnlW st s v) →
      (L.mem s (vPrevA v) = 0#u64 → L.mem s4 (P1.vHeadA st s) = L.mem s (P1.vNextA v)) →
      (L.mem s (vPrevA v) ≠ 0#u64 → L.mem s4 (P1.vNextA (L.mem s (vPrevA v))) = L.mem s (P1.vNextA v)) →
      (L.mem s (P1.vNextA v) ≠ 0#u64 → L.mem s4 (vPrevA (L.mem s (P1.vNextA v))) = L.mem s (vPrevA v)) →
      (∃ (Ac4 : Set U64) (Lst4 : U64 → List U64), JAtZB (L := L) arI AR Z H Cs Ac4 Lst4 D s4 a σ) →
      VRel V σ (L.mem s4) →
      a = a ∧ ∃ (Ac1 : Set U64) (Lst1 : U64 → List U64),
        JAtZB (L := L) arI AR Z H Cs Ac1 Lst1 D s4 a σ ∧ EptCore (L := L) X XL Z.th s4 σ ∧
        VList st (V \ {v}) Z.th s4 ∧ VRel V σ (L.mem s4) ∧ SlotsSame Z.th (L.mem s) (L.mem s4) ∧
        P1.WritesIn st s s4 (UnlW st s v) ∧ (∀ b, UnlW st s v b → ¬ JW V Z.th b ∧ ¬ SW Z.th b) := by
    intro s4 w4 vH vN vP ⟨Ac4, Lst4, B4⟩ Vr4
    have hSS4 : SlotsSame Z.th (L.mem s) (L.mem s4) := slotsSame_of_nsw hP w4 hNS
    exact ⟨rfl, Ac4, Lst4, B4, J.2.ofFoot B C.vm B4 ⟨hSS4, w4.mono hVF, VmKStep.refl σ⟩,
      vlist_unlink Vl hf Ly.vv hhv hv (fun _ _ => rfl) rfl w4 vH vN vP, Vr4, hSS4, w4,
      fun b hb => (hU b hb).2⟩
  refine WP.spec_bind (Pₘ := fun s3 => (∃ (Ac3 : Set U64) (Lst3 : U64 → List U64),
      JAtZB (L := L) arI AR Z H Cs Ac3 Lst3 D s3 a σ) ∧ VRel V σ (L.mem s3) ∧
      P1.WritesIn st s s3 (fun b => (L.mem s (vPrevA v) = 0#u64 ∧ b = P1.vHeadA st s) ∨
        (L.mem s (vPrevA v) ≠ 0#u64 ∧ b = P1.vNextA (L.mem s (vPrevA v)))) ∧
      (L.mem s (vPrevA v) = 0#u64 → L.mem s3 (P1.vHeadA st s) = L.mem s (P1.vNextA v)) ∧
      (L.mem s (vPrevA v) ≠ 0#u64 → L.mem s3 (P1.vNextA (L.mem s (vPrevA v))) = L.mem s (P1.vNextA v))) ?_
    fun s3 ⟨⟨Ac3, Lst3, B3⟩, Vr3, w3, v3a, v3b⟩ => ?_
  · split
    · rename_i hp0
      refine WP.spec_mono (P1.obj.ks_set.spec s _ _) fun s3 e3 => ?_
      subst e3
      have ea : core.num.U64.wrapping_add (L.ksb s) layout.ks.VCPU_HEAD = P1.vHeadA st s := rfl
      rw [ea]
      have hw0 : P1.WritesIn st s (L.wr s (P1.vHeadA st s) (L.mem s (P1.vNextA v))) (· = P1.vHeadA st s) :=
        P1.writesIn_wr Vl.hd.1
      obtain ⟨⟨Ac3, Lst3, B3⟩, -, -⟩ := B.vheadJD hw0
      exact ⟨⟨Ac3, Lst3, B3⟩, C.vr.frame (fun _ _ _ h => h)
          (v3_agreeW (L := L) hw0 (fun u hu => (hf u hu).2) fun u hu b hb => by subst hb; exact hhv u hu),
        hw0.mono fun b e => Or.inl ⟨hp0, e⟩, fun _ => L.mem_wr_same Vl.hd.1, fun h => absurd hp0 h⟩
    · rename_i hp0
      have hpV := pvV hp0
      have hal := (F.nbr _ (Or.inr (Or.inl ⟨hp0, rfl⟩))).1
      have e := lay_next_val (hf _ hpV).2
      refine WP.spec_mono (vset_eq s _ _ _) fun s3 e3 => ?_
      subst e3
      have ea : core.num.U64.wrapping_add (L.mem s (vPrevA v)) vcpu.NEXT = P1.vNextA (L.mem s (vPrevA v)) := rfl
      rw [ea]
      exact ⟨⟨Ac, Lst, B.vcpuWrB C.vm hpV hal (by omega) (by omega) _⟩,
        C.vr.wrLink hf Ly.vv hpV (Or.inl e) _, (P1.writesIn_wr hal).mono fun b e => Or.inr ⟨hp0, e⟩,
        fun h => absurd h hp0, fun _ => L.mem_wr_same hal⟩
  · have Jv3 : JVm (L := L) V H s3 σ := ⟨C.vm.spec, C.vm.heap, fun u hu => by rw [w3.1]; exact C.vm.ks u hu, C.vm.sep⟩
    split
    · rename_i hn0
      have hn : L.mem s (P1.vNextA v) ≠ 0#u64 := by simpa using hn0
      have hw := nxV hn
      have hal := (F.nbr _ (Or.inr (Or.inr ⟨hn, rfl⟩))).1
      have epn := lay_prev_val (hf _ hw).2
      have fn := (hf _ hw).1
      refine WP.spec_bind (vset_eq s3 _ _ _) fun s4 e4 => ?_
      subst e4
      have ea : core.num.U64.wrapping_add (L.mem s (P1.vNextA v)) vcpu.PREV = vPrevA (L.mem s (P1.vNextA v)) := rfl
      rw [ea]
      refine (WP.spec_ok _).2 (FIN _ ((w3.trans (P1.writesIn_wr hal)).mono fun b h => ?_) ?_ ?_ ?_
        ⟨_, _, B3.vcpuWrB Jv3 hw hal (by omega) (by omega) _⟩ (Vr3.wrLink hf Ly.vv hw (Or.inr epn) _))
      · rcases h with h | e
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨hn, e⟩)
      · intro hp0
        rw [L.mem_wr_ne hal Vl.hd.1 (by have := hhv _ hw; omega)]; exact v3a hp0
      · intro hp0
        have hpw := pvV hp0
        have epp := lay_next_val (hf _ hpw).2
        have fp := (hf _ hpw).1
        rw [L.mem_wr_ne hal (by unfold P1.Aligned; omega) (by omega)]; exact v3b hp0
      · intro _; exact L.mem_wr_same hal
    · rename_i hn0
      have hn : L.mem s (P1.vNextA v) = 0#u64 := UScalar.eq_of_val_eq (by simpa using hn0)
      refine (WP.spec_ok _).2 (FIN s3 (w3.mono fun b h => ?_) v3a v3b (fun h => absurd hn h) ⟨_, _, B3⟩ Vr3)
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

set_option maxHeartbeats 4000000 in
/-- **FL4's `vcpu::finalise` of `v ∈ V` at `VmEptState`** (module docstring): the spec outcome `σ1` of the final
`vcpuCap`'s `finaliseCapVF`, `VmEptState V` at `σ1` after the detach (`v`'s `TCB` word 0), and `unlinkV`'s post. -/
theorem VmEptState.finVcpu (hA : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {v : U64} (hv : v ∈ V) :
    vcpu.finalise st arI s a v ⦃ r => ∃ (σ1 : Fl4Spec.State Unit) (sd : S) (ad : A) (Acd : Set U64)
      (Lstd : U64 → List U64) (Ac1 : Set U64) (Lst1 : U64 → List U64),
      ((.nullCap, .nullCap), σ1) ∈ (Fl4Spec.finaliseCapVF (Z := Unit) (absCap (.Vcpu v)) true σ).1 ∧
      VmEptState (L := L) arI V X XL AR Z H Cs Acd Lstd D sd ad σ1 ∧ L.mem sd (vTcbA v) = 0#u64 ∧
      SlotsSame Z.th (L.mem s) (L.mem sd) ∧ P1.WritesIn st sd r.1 (UnlW st sd v) ∧
      (∀ b, UnlW st sd v b → ¬ JW V Z.th b ∧ ¬ SW Z.th b) ∧
      JAtZB (L := L) arI AR Z H Cs Ac1 Lst1 D r.1 r.2 σ1 ∧ EptCore (L := L) X XL Z.th r.1 σ1 ∧
      VList st (V \ {v}) Z.th r.1 ∧ VRel V σ1 (L.mem r.1) ∧ SlotsSame Z.th (L.mem sd) (L.mem r.1) ∧
      L.ksb r.1 = L.ksb s ⦄ := by
  have B := J.1.1
  have C := J.1.2
  have hS := B.xtop.fin.1.1.1
  have har := B.ar
  have hvt : L.mem s (vTcbA v) = 0#u64 ∨ L.mem s (vTcbA v) ∈ Z.T :=
    (C.extv.back v hv).imp id fun h => B.thT _ h.1
  obtain ⟨vs, hk, hb⟩ := C.vb v hv
  unfold vcpu.finalise
  refine WP.spec_bind (zv_vcpu_stall_id hK hS a har hvt) ?_
  rintro ⟨s1, a1⟩ ⟨e1, h1⟩
  simp only at e1
  subst e1
  try simp only [uncurry_apply_pair]
  refine WP.spec_bind (hK.vcpu_release a1 v _ h1) fun a2 h2 => ?_
  have J2 : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s1 a2 σ := ⟨J.1.archV h2, J.2⟩
  refine WP.spec_bind (dv_vget s1 v vcpu.TCB) fun i ei => ?_
  have ei' : i = L.mem s1 (vTcbA v) := ei
  refine WP.spec_bind (P1.obj.Tcb.is_null.spec i) fun b eb => ?_
  refine WP.spec_bind (Pₘ := fun r : S × A => ∃ (σ1 : Fl4Spec.State Unit) (Acd : Set U64) (Lstd : U64 → List U64),
      ((.nullCap, .nullCap), σ1) ∈ (Fl4Spec.finaliseCapVF (Z := Unit) (absCap (.Vcpu v)) true σ).1 ∧
      VmEptState (L := L) arI V X XL AR Z H Cs Acd Lstd D r.1 r.2 σ1 ∧ L.mem r.1 (vTcbA v) = 0#u64 ∧
      SlotsSame Z.th (L.mem s1) (L.mem r.1) ∧ L.ksb r.1 = L.ksb s1) ?_ ?_
  · split
    · rename_i hb0
      have h0 : i = 0#u64 := by simpa [eb] using hb0
      have hnone : vs.tcb = none := hb.elim (·.1) fun ⟨t, ht0, _, ht⟩ => absurd (ht.symm.trans (ei'.symm.trans h0)) ht0
      exact (WP.spec_ok _).2 ⟨σ, Ac, Lst, finCapVF_vcpu_none hk hnone, J2, ei'.symm.trans h0, SlotsSame.refl _ _, rfl⟩
    · rename_i hb0
      have ht0 : i ≠ 0#u64 := fun e => hb0 (by simp [eb, e])
      obtain ⟨htt, htv⟩ := (C.extv.back v hv).resolve_left (by rw [← ei']; exact ht0)
      rw [← ei'] at htt htv
      obtain ⟨t, -, htcb, htm⟩ := hb.resolve_left fun h => ht0 (ei'.trans h.2)
      have hti : t = i := htm.symm.trans ei'.symm
      rw [hti] at htcb
      refine WP.spec_mono (J2.toF.detachF2 hA hVA hK htt) fun r ⟨σ', Ac', Lst', hd, J', DM⟩ => ?_
      refine ⟨σ', Ac', Lst', finCapVF_vcpu_bound hk htcb hd, J2.ofF J' fun w hw hn => ?_, DM.b0 v hv htv, J'.ss,
        J'.fw.1⟩
      by_cases e : L.mem s1 (tVcpuA i) = w
      · exact absurd (DM.b0 w hw e) hn
      · exact DM.keep _ (Or.inr (Or.inr ⟨w, hw, rfl⟩)) (fun h => (J2.1.1.jwPl J2.1.2.vm).vb i htt w hw h.symm)
          fun w' _ ew h => e (by rw [ew]; exact (vTcbA_inj h).symm)
  · rintro ⟨sd, ad⟩ ⟨σ1, Acd, Lstd, hfc, Jd, h0, hSSd, hksd⟩
    exact WP.spec_mono (Jd.unlinkV hv) fun r ⟨hr2, Ac1, Lst1, B1, E1, Vl1, Vr1, hSS1, hw1, hU1⟩ =>
      ⟨σ1, sd, ad, Acd, Lstd, Ac1, Lst1, hfc, Jd, h0, hSSd, hw1, hU1, by rw [hr2]; exact B1, E1, Vl1, Vr1, hSS1,
        hw1.1.trans hksd⟩

set_option maxHeartbeats 4000000 in
/-- **The delete of a slot holding a `Vcpu v` cap at `VmEptState`, final or not** (module docstring): `V' = V \ {v}`
when the spec cap is final, `V' = V` otherwise. -/
theorem VmEptState.delVcpu [Fl4Proofs.P1.PlainStore st] (hA : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hK : ARKeep arI AR) (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {sl : Fl4Spec.CslotPtr} {v : U64} (hAs : AbsSlot Z.th sl) (hc : capAt (L.mem s) (cslotAddr sl) = ok (.Vcpu v)) :
    cdt.delete st arI s a (cslotAddr sl) true ⦃ r => r.1 = .Ok () ∧
      ∃ (V' : Set U64) (σ' : Fl4Spec.State Unit) (G' : MdbGhost) (Ac' : Set U64) (Lst' : U64 → List U64)
        (D' : Set U64),
        (Fl4Spec.isFinalCap' (absCap (.Vcpu v)) σ → V' = V \ {v}) ∧
        (¬ Fl4Spec.isFinalCap' (absCap (.Vcpu v)) σ → V' = V) ∧
        (.ok (), σ') ∈ ((Fl4Spec.capDeleteVF (Z := Unit) sl).run σ).1 ∧
        VmEptState (L := L) arI V' X XL AR (Z.mv G' Z.vs) H Cs Ac' Lst' D' r.2.1 r.2.2 σ' ∧
        capV (L.mem r.2.1) (cslotAddr sl) = .Null ∧
        (∀ y, IsSlot Z.th y → y ≠ cslotAddr sl → capV (L.mem r.2.1) y = capV (L.mem s) y) ∧
        L.ksb r.2.1 = L.ksb s ⦄ := by
  have B := J.1.1
  have C := J.1.2
  have hP := B.xtop.rel.1
  have hDS : DState (L := L) Z.th s σ Z.G := ⟨B.xtop.rel.2.1, B.del, B.xtop.rel.2.2.1⟩
  obtain ⟨fin, hfin, hNF, -⟩ := finalHyp_full Z.th hP s σ Z.G sl _ hDS hAs hc (fun h => by cases h)
  have hfe : fin = decide (Fl4Spec.isFinalCap' (absCap (.Vcpu v)) σ) := hNF (Or.inl ⟨trivial, rfl⟩)
  have hcv := capV_of_capAt hc
  have hvV : v ∈ V := by
    have h := C.extv.cap _ hAs.isSlot
    rw [hcv] at h; exact h
  obtain ⟨-, ⟨-, -, hM, -, -⟩, -⟩ := B.xtop.rel
  have hxm : cslotAddr sl ∈ Z.G.chains.flatten := (hM.members _).2 ⟨hAs.isSlot, _, hc, fun h => by cases h⟩
  have hfw : cdt.is_final_capability_with_cap st s (cslotAddr sl) (.Vcpu v) = ok fin :=
    (is_final_with_cap_eq s _ _ hc).trans hfin
  -- every other VCPU's cap lies in another slot
  have hoth : ∀ w ∈ V, w ≠ v → ∃ y, IsSlot Z.th y ∧ y ≠ cslotAddr sl ∧ capV (L.mem s) y = .Vcpu w :=
    fun w hw hwv => by
      obtain ⟨y, hy, hcy⟩ := C.vcap w hw
      refine ⟨y, hy, ?_, hcy⟩
      rintro rfl
      rw [hcv] at hcy
      cases hcy
      exact hwv rfl
  cases fin with
  | false =>
    have hf : objects.finalise_cap st arI s a (.Vcpu v) false false = ok ((.Null, .Null), s, a) := by
      simp [objects.finalise_cap, objects.finalise_cap_object]
    have hfc : ((.nullCap, .nullCap), σ) ∈ (Fl4Spec.finaliseCapVF (Z := Unit) (absCap (.Vcpu v))
        (decide (Fl4Spec.isFinalCap' (absCap (.Vcpu v)) σ)) σ).1 := by
      rw [← hfe]; exact finCapVF_vcpu_false v σ
    have hself : ∃ y, IsSlot Z.th y ∧ y ≠ cslotAddr sl ∧ capV (L.mem s) y = .Vcpu v := by
      rcases VirtVCappedDel.isFinal_vcpu_false hfw with ⟨hp, hpc⟩ | ⟨hn, hnc⟩
      · obtain ⟨g1, g2⟩ := VirtVCappedDel.mdb_prev_slot hP hM hxm hAs.isSlot hp
        exact ⟨_, g1, g2, hpc⟩
      · obtain ⟨g1, g2⟩ := VirtVCappedDel.mdb_next_slot hM hxm hn
        exact ⟨_, g1, g2, hnc⟩
    refine WP.spec_mono (VmEptState.delVcpuStep arI hAs hc B.xtop.rel.2.1.1 hfin hf hfc B C subset_rfl
      (U := fun _ => False) (P1.WritesIn.refl s _) (fun b h => h.elim) B J.2 C.vl C.vr (SlotsSame.refl _ _)
      (SlotsSame.refl _ _) rfl (fun w hw => ?_) (fun y _ _ w hw hn => (hn hw).elim)
      (fun w hw hn => (hn hw).elim)) ?_
    · by_cases e : w = v
      · subst e; exact hself
      · exact hoth w hw e
    · rintro r ⟨hr, σ', G', Ac', Lst', D', h1, h2, h3, h4, h5⟩
      refine ⟨hr, V, σ', G', Ac', Lst', D', fun h => ?_, fun _ => rfl, h1, h2, h3, h4, h5⟩
      have e := hfe.trans (decide_eq_true h)
      cases e
  | true =>
    obtain ⟨⟨s1, a1⟩, hr, σ1, sd, ad, Acd, Lstd, Ac1, Lst1, hfc, Jd, h0, hSSd0, hwU, hUj, B1, E1, Vl1, Vr1, hSS1,
      hks1⟩ := spec_exists (J.finVcpu hA hVA hK hvV)
    have hf : objects.finalise_cap st arI s a (.Vcpu v) true false = ok ((.Null, .Null), s1, a1) := finCap_vcpu_ok hr
    have hfc' : ((.nullCap, .nullCap), σ1) ∈ (Fl4Spec.finaliseCapVF (Z := Unit) (absCap (.Vcpu v))
        (decide (Fl4Spec.isFinalCap' (absCap (.Vcpu v)) σ)) σ).1 := by
      rw [← hfe]; exact hfc
    -- a final cap is the only slot naming `v` (`VcpuChunked`)
    obtain ⟨hpn, hnn⟩ := VirtVFinal.isFinal_vcpu_true hfw
    have halone := VirtVChunk.vcpu_alone hP hM J.1.chunked hxm hcv hpn hnn
    refine WP.spec_mono (VmEptState.delVcpuStep arI hAs hc B.xtop.rel.2.1.1 hfin hf hfc' Jd.1.1 Jd.1.2
      (V' := V \ {v}) Set.sdiff_subset hwU hUj B1 E1 Vl1 (fun u hu => Vr1 u hu.1) (hSSd0.trans hSS1) hSS1 hks1
      (fun w hw => hoth w hw.1 hw.2) (fun y hy hne w hw hn hcy => ?_) (fun w hw hn => ?_)) ?_
    · have e : w = v := by
        by_contra h
        exact hn ⟨hw, h⟩
      subst e
      exact hne (halone y ((hM.members y).2 ⟨hy, _, by rw [capAt_capV, hcy], fun h => by cases h⟩) hcy)
    · have e : w = v := by
        by_contra h
        exact hn ⟨hw, h⟩
      subst e
      exact h0
    · rintro r ⟨hr', σ', G', Ac', Lst', D', h1, h2, h3, h4, h5⟩
      refine ⟨hr', V \ {v}, σ', G', Ac', Lst', D', fun _ => rfl, fun h => ?_, h1, h2, h3, h4, h5⟩
      have e := hfe.trans (decide_eq_false h)
      cases e

end

end

end Fl4Proofs.P3
