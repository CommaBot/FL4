/-
P3 (line mmuAD, gen 42b44, the Architect's ruling item 2): **the IO-port cap's finalisation at `VmEptState`, all four
owner cases** — FL4's `finalise_cap` arm `Cap::IoPort { first, last, vcpu: owner }` (objects.rs: `vcpu::revoke_ports(owner,
first, last)` (vcpu.rs l. 767-782), then `(Null, c)` when final, `(Null, Null)` otherwise; final or not) against the
spec's `finaliseCapVF (ioPortCap f l o)` (Ext/VirtKernelF: `ioPortRevoke` (Ext/VirtVcpu), then the ported
`finaliseCap`, which returns the cap as the cleanup cap when final, `archFinaliseCap`).

The four owner cases of `VmEptState.revokeV`:
* **none** (owner word `0`, `ioOwnerOf` is `none`): FL4 returns at once; the spec's revoke does nothing
  (`ioPortRevoke_eq`).
* **a live listed owner `w ∈ V`**: FL4 walks `VCPU_HEAD` (**`revoke_loop_list`**: the list's members are `V`,
  `VList`), at `w` stalls it (`zv_vcpu_stall_id`: no write on a single-core state) and denies `[first, last]` in its
  IO bitmap (`vcpu::ports`: P3/JAtZV3VDio's **`VmBaseF.portsLoop`**, generalised there in place to `VmBaseF` and every
  backend this gen); the rest of the walk reads only `NEXT` words, which the bitmap writes miss (**`IoWOf`**). The
  spec's `ioPortRevoke` finds the VCPU object at `w` and runs `setPorts first last true` on it
  (**`ioPortRevoke_live`**): lockstep.
* **a stale owner that is a detached spec VCPU** (`w ∉ V`, a spec VCPU object at `w`; by the weakened `VOnly` its
  `tcb` is `none`): FL4's walk does not meet `w` (no write); the spec runs `setPorts` on the dead VCPU
  (**`VmEptState.deadSpec`**: `VRel V`, `VBind V`, `JAtZB` (`StateRel`: a VCPU object is an arch object, `arFr_vcpu`)
  and `EptCore` (`EptCore.ofFoot`, a `VmKStep`) kept; the object stays outside `V`).
* **a stale owner absent in the spec** (`vcpuAt σ w = none`): FL4 as above; the spec skips (`ioPortRevoke_eq`).

No case needs `σ'.kheap = σ.kheap` on a stale branch (nothing to stop on).

**`VmEptState.finIoPort`**: FL4's `finalise_cap … (IoPort f l w) fin false` from `VmEptState V`, final or not, ends
with `(Null, if fin then IoPort f l w else Null)`, an outcome of the spec's `finaliseCapVF (absCap (IoPort f l w))
fin` with those abstract caps, `VmEptState V` after, every slot and `ksb` kept. The cap's well-formedness
(`f ≤ l < 2^16`, P3/CapRel's `CapWf`) is a hypothesis of the step.

Premises: `ARKeep arI AR` [P] (existing; the barrier and the stall's arch steps). No named premise added. No route
through `JAtZV3`. New file; the in-place generalisation it uses is P3/JAtZV3VDio's (`VmBaseF.ioWr`,
`VmBaseF.portsLoop`, `zv_ioStore_svm`).
-/
import Fl4Proofs.P3.EptDelVcpu
import Fl4Proofs.P3.JAtZV3VDio
import Fl4Proofs.P3.JAtZV3SlotIo
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

/-! ## The spec side -/

section
open Fl4Spec

/-- **`ioPortRevoke` of a cap whose owner is a spec VCPU**: `setPorts first last true` on it. -/
theorem ioPortRevoke_live {σ : State Unit} {f l : IoPort} {w : ObjRef} {vs : VcpuState}
    (hk : σ.kheap w = some (.archObj (.vcpu vs))) :
    ioPortRevoke (Z := Unit) (.ioPortCap f l (some w)) σ =
      ({((), Notif.updK σ w (.archObj (.vcpu (vs.setPorts (BitVec.setWidth 64 f) (BitVec.setWidth 64 l) true))))},
        False) := by
  unfold ioPortRevoke
  show (NonDet.gets (fun σ : State Unit => (vcpuAt σ w).isSome) >>= fun live =>
    NonDet.when live (vcpuUpdate w (VcpuState.setPorts (BitVec.setWidth 64 f) (BitVec.setWidth 64 l) true))) σ = _
  rw [nd_bind_det _ _ σ _ rfl]
  show NonDet.when ((vcpuAt σ w).isSome = true) _ σ = _
  unfold NonDet.when
  rw [if_pos (by simp [vcpuAt, hk])]
  exact zv_vcpuUpdate_eq hk _

/-- **`finaliseCapVF` of an IO-port cap** from an outcome of its revoke: the null cap and, when final, the cap itself
as the cleanup cap. -/
theorem finCapVF_ioPort {σ σ1 : State Unit} {f l : IoPort} {o : Option ObjRef} (fin : Bool)
    (h : ioPortRevoke (Z := Unit) (.ioPortCap f l o) σ = ({((), σ1)}, False)) :
    ((Cap.nullCap, if fin then Cap.archObjectCap (.ioPortCap f l o) else Cap.nullCap), σ1) ∈
      (finaliseCapVF (Z := Unit) (.archObjectCap (.ioPortCap f l o)) fin σ).1 := by
  show _ ∈ ((ioPortRevoke (.ioPortCap f l o) >>= fun _ => finaliseCap (.archObjectCap (.ioPortCap f l o)) fin) σ).1
  refine mem_bind_nd (x := ((), σ1)) (by rw [h]; exact Set.mem_singleton _) ?_
  cases fin <;> exact Set.mem_singleton _

end

/-! ## FL4's walk of the VCPU list -/

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}

/-- **`revoke_ports`' walk of a VCPU list `l`** (module docstring): along the segment `l` of `s` from its head, the
walk meets `owner` at most once (`l` has no duplicates); before it the state is `s`, at it the matched step `hstep`
ends in `Post`, and after it (or from the start, when `owner ∉ l`) `Post` holds, whose states keep the `NEXT` words of
`l`'s members (`hN`). The fuel bounds `l`'s length. -/
theorem revoke_loop_list {s : S} {owner low high : U64} {Ra : A → Prop} {Post : S × A → Prop}
    (l : List U64) (hnd : l.Nodup) {p0 : U64} (hs : VSeg (L.mem s) p0 l 0#u64)
    (hstep : owner ∈ l → ∀ a2, Ra a2 → (do
        let (s2, a3) ← vcpu.stall st arI s a2 owner
        let s3 ← vcpu.ports st s2 owner low high true
        ok (s3, a3)) ⦃ r => Post r ⦄)
    (hnot : owner ∉ l → ∀ a2, Ra a2 → Post (s, a2))
    (hN : ∀ r, Post r → ∀ u ∈ l, L.mem r.1 (P1.vNextA u) = L.mem s (P1.vNextA u))
    (fuel : U64) (hf : l.length ≤ fuel.val) {a1 : A} (ha1 : Ra a1) :
    vcpu.revoke_ports_loop st arI s a1 owner low high (vhd0 l 0#u64) fuel ⦃ r => Post r ⦄ := by
  have hne0 := hs.ne0
  unfold vcpu.revoke_ports_loop
  apply loop.spec_decr_nat (measure := fun y : S × A × U64 × U64 => y.2.2.2.val)
    (inv := fun y => ∃ l1 l2, l = l1 ++ l2 ∧ y.2.2.1 = vhd0 l2 0#u64 ∧ l2.length ≤ y.2.2.2.val ∧
      ((owner ∈ l2 ∧ y.1 = s ∧ Ra y.2.1) ∨ (owner ∉ l2 ∧ Post (y.1, y.2.1))))
  · rintro ⟨s2, a2, v2, f2⟩ ⟨l1, l2, hl, hv2, hlen, hph⟩
    simp only at hv2 hlen hph ⊢
    unfold vcpu.revoke_ports_loop.body
    -- the post at the end of the walk
    have hend : l2 = [] → Post (s2, a2) := by
      rintro rfl
      rcases hph with ⟨h, -⟩ | ⟨-, h⟩
      · simp at h
      · exact h
    split
    swap
    · rename_i hz
      have hz' : v2 = 0#u64 := UScalar.eq_of_val_eq (by simpa using hz)
      refine (WP.spec_ok _).2 (hend ?_)
      cases l2 with
      | nil => rfl
      | cons w l2' =>
        exfalso
        simp only [vhd0] at hv2
        exact hne0 w (by rw [hl]; simp) (hv2 ▸ hz')
    rename_i hnz
    have hv0 : v2 ≠ 0#u64 := by simpa using hnz
    obtain ⟨w, l2', rfl⟩ : ∃ w l2', l2 = w :: l2' := by
      cases l2 with
      | nil => exact absurd hv2 (by simp only [vhd0]; exact hv0)
      | cons w l2' => exact ⟨w, l2', rfl⟩
    simp only [vhd0] at hv2
    subst v2
    have hfp : 0 < f2.val := by simp at hlen; omega
    split
    swap
    · rename_i hf0
      exfalso; apply hf0; scalar_tac
    step as ⟨f3, hf3⟩
    have hsw : VSeg (L.mem s) p0 (l1 ++ w :: l2') 0#u64 := hl ▸ hs
    have hnw : L.mem s (P1.vNextA w) = vhd0 l2' 0#u64 := (VSeg.at l1 hsw).1
    have hnd' : (l1 ++ w :: l2').Nodup := hl ▸ hnd
    have hwl2 : w ∉ l2' := (List.nodup_cons.1 (List.nodup_append.1 hnd').2.1).1
    have hwl : w ∈ l := by rw [hl]; simp
    -- the matched step or none
    refine WP.spec_bind (Pₘ := fun r : S × A => L.mem r.1 (P1.vNextA w) = L.mem s (P1.vNextA w) ∧
        ((owner ∈ l2' ∧ r.1 = s ∧ Ra r.2) ∨ (owner ∉ l2' ∧ Post r))) ?_ ?_
    · split
      · rename_i he
        subst he
        rcases hph with ⟨-, rfl, hra⟩ | ⟨hno, -⟩
        · exact WP.spec_mono (hstep hwl a2 hra) fun r hr => ⟨hN r hr w hwl, Or.inr ⟨hwl2, hr⟩⟩
        · exact absurd (List.mem_cons_self) hno
      · rename_i he
        rw [WP.spec_ok]
        rcases hph with ⟨hin, rfl, hra⟩ | ⟨hno, hp⟩
        · refine ⟨rfl, Or.inl ⟨?_, rfl, hra⟩⟩
          rcases List.mem_cons.1 hin with e | h
          · exact absurd e.symm he
          · exact h
        · exact ⟨hN _ hp w hwl, Or.inr ⟨fun h => hno (List.mem_cons_of_mem _ h), hp⟩⟩
    · rintro ⟨s3, a3⟩ ⟨hnx, hph3⟩
      try simp only [uncurry_apply_pair]
      unfold vcpu.get
      simp only [lift, bind_ok]
      refine WP.spec_bind (P1.LawfulStore.read_spec s3 _) fun v4 e4 => ?_
      rw [WP.spec_ok]
      have e4' : v4 = L.mem s3 (P1.vNextA w) := e4
      refine ⟨⟨l1 ++ [w], l2', by rw [hl]; simp, by rw [e4', hnx, hnw], ?_, hph3⟩, ?_⟩
      · show l2'.length ≤ f3.val
        simp at hlen; omega
      · show f3.val < f2.val; omega
  · exact ⟨[], l, rfl, rfl, hf, by
      by_cases h : owner ∈ l
      · exact Or.inl ⟨h, rfl, ha1⟩
      · exact Or.inr ⟨h, hnot h a1 ha1⟩⟩

end

/-! ## The revoke at `VmEptState` -/

section
open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P1
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

/-- The IO bitmap words of the VCPU `w` (`vcpu::ports`' writes). -/
def IoWOf (w b : U64) : Prop := ∃ k : U64, k.val < 8192 ∧ k.val % 8 = 0 ∧ b = P1.ioW w k

theorem ioW_val {w k : U64} (hw : w.val + 32768 ≤ 2 ^ 64) (hk : k.val < 8192) :
    (P1.ioW w k).val = w.val + 24576 + k.val := by
  unfold P1.ioW
  have hIO : vcpu.IO.val = 24576 := by simp [vcpu.IO]
  simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, hIO]
  omega

/-- A VCPU word at offset `o < 24576` of a VCPU of `V` is no IO bitmap word of a VCPU of `V`. -/
theorem ioWOf_ne {V : Set U64} (hf : ∀ u ∈ V, u.val % 32768 = 0 ∧ u.val + 32768 ≤ 2 ^ 64)
    (hvv : ∀ u ∈ V, ∀ p ∈ V, u ≠ p → u.val + 32768 ≤ p.val ∨ p.val + 32768 ≤ u.val)
    {w v b : U64} (hw : w ∈ V) (hv : v ∈ V) (hb : v.val ≤ b.val ∧ b.val < v.val + 24576) : ¬ IoWOf w b := by
  rintro ⟨k, hk, -, rfl⟩
  have e := ioW_val (hf w hw).2 hk
  by_cases h : v = w
  · subst h; omega
  · rcases hvv v hv w hw h with g | g <;> omega

/-- **The spec's update of a VCPU object outside `V`** keeps `VmEptState V` (module docstring; FL4's state kept): the
object's `tcb` kept. -/
theorem VmEptState.deadSpec (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {w : U64} (hw : w ∉ V)
    {vs : Fl4Spec.VcpuState} (hk : σ.kheap w.bv = some (.archObj (.vcpu vs))) (vs' : Fl4Spec.VcpuState)
    (ht : Fl4Spec.VcpuState.tcb vs' = Fl4Spec.VcpuState.tcb vs) :
    VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a (Notif.updK σ w.bv (.archObj (.vcpu vs'))) := by
  have B := J.1.1
  have C := J.1.2
  have hne : ∀ u ∈ V, u.bv ≠ w.bv := fun u hu e => hw (by rw [← P1.eq_of_bv e]; exact hu)
  have hku : ∀ u ∈ V, (Notif.updK σ w.bv (.archObj (.vcpu vs'))).kheap u.bv = σ.kheap u.bv := fun u hu => by
    simp [Notif.updK, hne u hu]
  have B' := B.arFrS (arFr_vcpu hk vs') (B.xtop.vcpuSpec hk vs')
  have Jv' : JVm (L := L) V H s (Notif.updK σ w.bv (.archObj (.vcpu vs'))) := by
    refine C.vm.step (fun _ h => h) (fun _ _ => rfl) rfl (fun v hv => ?_) (fun o ko' ho => ?_)
    · rw [hku v hv]; exact C.vm.spec v hv
    · by_cases e : o = w.bv
      · subst e
        simp only [Notif.updK, Function.update_self, Option.some.injEq] at ho
        subst ho
        exact Or.inl ⟨_, hk, rfl⟩
      · exact Or.inl ⟨ko', by simpa [Notif.updK, e] using ho, rfl⟩
  have Vb' : VBind V (Notif.updK σ w.bv (.archObj (.vcpu vs'))) (L.mem s) := fun v hv => by
    rw [hku v hv]; exact C.vb v hv
  have Vo' : VOnly V (Notif.updK σ w.bv (.archObj (.vcpu vs'))) := by
    intro q vq hq
    by_cases e : q = w.bv
    · subst e
      simp only [Notif.updK, Function.update_self, Option.some.injEq, Fl4Spec.KernelObject.archObj.injEq,
        Fl4Spec.ArchKernelObj.vcpu.injEq] at hq
      subst hq
      right
      rcases C.vo _ vs hk with ⟨u, hu, e⟩ | h
      · exact absurd e.symm (hne u hu)
      · rw [ht]; exact h
    · exact C.vo q vq (by simpa [Notif.updK, e] using hq)
  have Vr' : VRel V (Notif.updK σ w.bv (.archObj (.vcpu vs'))) (L.mem s) :=
    C.vr.frame (fun u hu x h => by rw [hku u hu] at h; exact h) (fun _ _ _ _ => rfl)
  have J' : VmBaseF (L := L) arI s σ V AR Z H Cs Ac Lst D s a (Notif.updK σ w.bv (.archObj (.vcpu vs'))) :=
    ⟨⟨B', C.extv, C.rvm, Jv', C.vl, Vb', Vo', Vr'⟩,
      ⟨SlotsSame.refl _ _, P1.WritesIn.refl s _, VmKStep.vcpu hk vs'⟩⟩
  exact J.ofF J' fun _ _ _ => rfl

set_option maxHeartbeats 4000000 in
/-- **The stall and the port denial at a listed owner `w ∈ V`** (module docstring): the spec's `setPorts f l true` on
`w`, `VmEptState V` after, the writes `w`'s IO bitmap words. -/
theorem VmEptState.portsAt (hK : ARKeep arI AR) (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {w : U64} (hw : w ∈ V) {vs : Fl4Spec.VcpuState} (hk : σ.kheap w.bv = some (.archObj (.vcpu vs)))
    {f l : U64} (hfl : f.val ≤ l.val) (hl : l.val < 65536) {a2 : A} (har : AR a2 σ.archState.x64CurrentCr3) :
    (do
      let (s2, a3) ← vcpu.stall st arI s a2 w
      let s3 ← vcpu.ports st s2 w f l true
      ok (s3, a3)) ⦃ r => ∃ (Ac' : Set U64) (Lst' : U64 → List U64),
        VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.1 r.2
          (Notif.updK σ w.bv (.archObj (.vcpu (vs.setPorts (BitVec.setWidth 64 (BitVec.ofNat 16 f.val))
            (BitVec.setWidth 64 (BitVec.ofNat 16 l.val)) true)))) ∧
        SlotsSame Z.th (L.mem s) (L.mem r.1) ∧ L.ksb r.1 = L.ksb s ∧ P1.WritesIn st s r.1 (IoWOf w) ⦄ := by
  have B := J.1.1
  have C := J.1.2
  have Ly := B.jvLay C.vm
  have hS := B.xtop.fin.1.1.1
  have hvt : L.mem s (vTcbA w) = 0#u64 ∨ L.mem s (vTcbA w) ∈ Z.T :=
    (C.extv.back w hw).imp id fun h => B.thT _ h.1
  refine WP.spec_bind (zv_vcpu_stall_id hK hS a2 har hvt) ?_
  rintro ⟨s1, a3⟩ ⟨e1, har3⟩
  simp only at e1 har3
  subst s1
  try simp only [uncurry_apply_pair]
  have hfw := (Ly.vfit w hw).2
  -- the start of the ports loop: `VmBaseF` anchored at `(s, σ)`
  have J0 : VmBaseF (L := L) arI s σ V AR Z H Cs Ac Lst D s a3
      (Notif.updK σ w.bv (.archObj (.vcpu (vsIoLt vs f.val f.val true)))) := by
    rw [vsIoLt_self, v3_updK_self hk]; exact J.toF.archV har3
  unfold vcpu.ports
  refine WP.spec_bind (WP.spec_and (VmBaseF.portsLoop hw hl true hk f.val s f le_rfl (by omega) J0)
    (ports_loop_vt (X := IoWOf w) (port := f) (high := l) (fun k k1 k2 => ⟨⟨k, k1, k2, rfl⟩, by
      unfold P1.Aligned; rw [ioW_val hfw k1]; have := (Ly.vfit w hw).1; omega⟩) (P1.WritesIn.refl s _))) ?_
  rintro s4 ⟨J4, hw4⟩
  rw [WP.spec_ok]
  have eP : vsIoLt vs f.val (l.val + 1) true = vs.setPorts (BitVec.setWidth 64 (BitVec.ofNat 16 f.val))
      (BitVec.setWidth 64 (BitVec.ofNat 16 l.val)) true :=
    vsIoLt_setPorts vs true (by simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
      (by simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
  rw [eP] at J4
  -- the TCB words of `V`'s VCPUs kept (they lie below `IO`)
  have htc : ∀ v ∈ V, L.mem s4 (vTcbA v) ≠ 0#u64 → L.mem s4 (vTcbA v) = L.mem s (vTcbA v) := fun v hv _ => by
    have e := lay_vTcb_val (Ly.vfit v hv).2
    exact hw4.mem_eq (by unfold P1.Aligned; rw [e]; have := (Ly.vfit v hv).1; omega)
      (ioWOf_ne Ly.vfit Ly.vv hw hv (by omega))
  exact ⟨Ac, Lst, J.ofF J4 htc, J4.ss, J4.fw.1, hw4⟩

/-- The decoder walks the same list as finalisation, with the arguments reordered. -/
theorem decode_loop3_eq_revoke (s : S) (a : A) (f l w head fuel : U64) :
    vcpu.decode_loop3 st arI s a f l w head fuel =
      vcpu.revoke_ports_loop st arI s a w f l head fuel := rfl

set_option maxHeartbeats 4000000 in
/-- The list walk shared by finalisation and EnableIOPort. A zero owner is absent from the list. -/
theorem VmEptState.revokeWalk (hK : ARKeep arI AR) (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {f l w : U64} (hfl : f.val ≤ l.val) (hl : l.val < 65536)
    {a1 : A} (har1 : AR a1 σ.archState.x64CurrentCr3) :
    (do
      let head ← obj.ks_get st s layout.ks.VCPU_HEAD
      vcpu.revoke_ports_loop st arI s a1 w f l head layout.WALK_FUEL) ⦃ r => ∃ (σ' : Fl4Spec.State Unit) (Ac' : Set U64) (Lst' : U64 → List U64),
      Fl4Spec.ioPortRevoke (Z := Unit) (.ioPortCap (BitVec.ofNat 16 f.val) (BitVec.ofNat 16 l.val) (ioOwnerOf w)) σ =
        ({((), σ')}, False) ∧
      VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.1 r.2 σ' ∧
      SlotsSame Z.th (L.mem s) (L.mem r.1) ∧ L.ksb r.1 = L.ksb s ⦄ := by
  have B := J.1.1
  have C := J.1.2
  have hown : w ≠ 0#u64 → ioOwnerOf w = some w.bv := fun hw => by
    have hv : w.val ≠ 0 := fun e => hw (UScalar.eq_of_val_eq (by rw [e]; rfl))
    simp [ioOwnerOf, hv]
  refine WP.spec_bind (obj.ks_get.spec s _) fun v ev => ?_
  have ev' : v = L.mem s (P1.vHeadA st s) := ev
  subst ev'
  obtain ⟨lst, hnd, hmem, hhd, hseg⟩ := C.vl.lst
  rw [hhd]
  have hfuel : lst.length ≤ layout.WALK_FUEL.val := by
    have h0 : ∀ x ∈ lst, x ≠ 0#u64 := hseg.ne0
    let g : U64 → Fin (2 ^ 64) := fun x => ⟨x.val, x.hBounds⟩
    have hinj : Function.Injective g := fun a b e => UScalar.eq_of_val_eq (congrArg Fin.val e)
    have hm : (lst.map g).Nodup := hnd.map hinj
    have hsub : (lst.map g).toFinset ⊆ Finset.univ.erase (0 : Fin (2 ^ 64)) := by
      intro y hy
      rw [List.mem_toFinset, List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      refine Finset.mem_erase.2 ⟨fun e => h0 x hx (UScalar.eq_of_val_eq ?_), Finset.mem_univ _⟩
      have e' := congrArg Fin.val e
      simpa [g] using e'
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hm, List.length_map, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin] at hc
    have hW : layout.WALK_FUEL.val = 2 ^ 64 - 1 := by
      first | rfl | simp [layout.WALK_FUEL, U64.rMax] | decide
    omega
  by_cases hwV : w ∈ V
  · -- a live listed owner
    obtain ⟨vs, hk, -⟩ := C.vb w hwV
    have Ly := B.jvLay C.vm
    refine WP.spec_mono (revoke_loop_list (Ra := fun a2 => AR a2 σ.archState.x64CurrentCr3)
      (Post := fun r => ∃ (Ac' : Set U64) (Lst' : U64 → List U64),
        VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.1 r.2
          (Notif.updK σ w.bv (.archObj (.vcpu (vs.setPorts (BitVec.setWidth 64 (BitVec.ofNat 16 f.val))
            (BitVec.setWidth 64 (BitVec.ofNat 16 l.val)) true)))) ∧
        SlotsSame Z.th (L.mem s) (L.mem r.1) ∧ L.ksb r.1 = L.ksb s ∧ P1.WritesIn st s r.1 (IoWOf w))
      lst hnd hseg (fun _ a2 h2 => J.portsAt hK hwV hk hfl hl h2) (fun h => absurd ((hmem w).2 hwV) h)
      (fun r ⟨_, _, _, _, _, hw4⟩ u hu => by
        have huV := (hmem u).1 hu
        have e := lay_next_val (Ly.vfit u huV).2
        exact hw4.mem_eq (by unfold P1.Aligned; rw [e]; have := (Ly.vfit u huV).1; omega)
          (ioWOf_ne Ly.vfit Ly.vv hwV huV (by omega)))
      _ hfuel har1) ?_
    rintro r ⟨Ac', Lst', J', hSS, hks, -⟩
    rw [hown (C.extv.nz w hwV)]
    exact ⟨_, Ac', Lst', ioPortRevoke_live hk, J', hSS, hks⟩
  · -- a stale owner: no FL4 write
    refine WP.spec_mono (revoke_loop_list (Ra := fun a2 => AR a2 σ.archState.x64CurrentCr3)
      (Post := fun r => r.1 = s ∧ AR r.2 σ.archState.x64CurrentCr3) (owner := w) (low := f) (high := l)
      lst hnd hseg (fun h => absurd ((hmem w).1 h) hwV) (fun _ a2 h2 => ⟨rfl, h2⟩)
      (fun r ⟨e, _⟩ u _ => by rw [e]) _ hfuel har1) ?_
    rintro ⟨s', a'⟩ ⟨e, har'⟩
    simp only at e har'
    subst s'
    have J1 : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a' σ := ⟨⟨J.1.1.archV har', J.1.2⟩, J.2⟩
    by_cases hw0 : w = 0#u64
    · subst w
      exact ⟨σ, Ac, Lst, Fl4Spec.ioPortRevoke_eq fun _ h => by simp [Fl4Spec.ioPortOwner, ioOwnerOf] at h,
        J1, SlotsSame.refl _ _, rfl⟩
    rw [hown hw0]
    cases hv : Fl4Spec.vcpuAt σ w.bv with
    | none =>
      exact ⟨σ, Ac, Lst, Fl4Spec.ioPortRevoke_eq fun u h => by
        simp only [Fl4Spec.ioPortOwner, Option.some.injEq] at h; subst h; exact hv, J1, SlotsSame.refl _ _, rfl⟩
    | some vs =>
      have hk : σ.kheap w.bv = some (.archObj (.vcpu vs)) := by
        unfold Fl4Spec.vcpuAt at hv
        split at hv
        · rename_i st' hst; cases hv; exact hst
        · cases hv
      -- a detached spec VCPU (`VOnly`)
      exact ⟨_, Ac, Lst, ioPortRevoke_live hk, J1.deadSpec hwV hk _ rfl, SlotsSame.refl _ _, rfl⟩


set_option maxHeartbeats 4000000 in
/-- **`vcpu::revoke_ports` at `VmEptState`, the four owner cases** (module docstring). -/
theorem VmEptState.revokeV (hK : ARKeep arI AR) (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {f l w : U64} (hfl : f.val ≤ l.val) (hl : l.val < 65536) :
    vcpu.revoke_ports st arI s a w f l ⦃ r => ∃ (σ' : Fl4Spec.State Unit) (Ac' : Set U64) (Lst' : U64 → List U64),
      Fl4Spec.ioPortRevoke (Z := Unit) (.ioPortCap (BitVec.ofNat 16 f.val) (BitVec.ofNat 16 l.val) (ioOwnerOf w)) σ =
        ({((), σ')}, False) ∧
      VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.1 r.2 σ' ∧
      SlotsSame Z.th (L.mem s) (L.mem r.1) ∧ L.ksb r.1 = L.ksb s ⦄ := by
  unfold vcpu.revoke_ports
  split
  · rename_i hw0
    subst w
    rw [WP.spec_ok]
    exact ⟨σ, Ac, Lst, Fl4Spec.ioPortRevoke_eq fun _ h => by simp [Fl4Spec.ioPortOwner, ioOwnerOf] at h,
      J, SlotsSame.refl _ _, rfl⟩
  exact WP.spec_bind (hK.vcpu_barrier a _ J.1.1.ar) fun _ har1 => J.revokeWalk hK hfl hl har1


set_option maxHeartbeats 4000000 in
/-- Write an EnableIOPort owner while retaining the VCPU and EPT relations. -/
theorem VmEptState.ioOwnJ (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {pc : U64} {r : Nat} {idx : List Bool} (hpc : Z.th pc = some (.cnode r)) (hidx : idx.length = r)
    {f l prior : U64} (hcx : capV (L.mem s) (cslotAddr (pc.bv, idx)) = .IoPort f l prior)
    {p : U64} (hcan : Canonical p) :
    obj.Slot.set_cap st (cslotAddr (pc.bv, idx)) s (.IoPort f l p) ⦃ s' =>
      ∃ σ', Fl4Spec.setCap (Z := Unit) (absCap (.IoPort f l p)) (pc.bv, idx) σ = ({((), σ')}, False) ∧
      (∀ u ∈ V, σ'.kheap u.bv = σ.kheap u.bv) ∧
      VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s' a σ' ⦄ := by
  have B := J.1.1
  have C := J.1.2
  have E := J.2
  refine WP.spec_mono (J.toB.ioOwnJ hpc hidx hcx hcan) ?_
  rintro s' ⟨σ', hsc, hvk, J', F, hc', hw⟩
  let x := cslotAddr (pc.bv, idx)
  have hcap : ∀ y, IsSlot Z.th y → ∀ p lv mm a v,
      capV (L.mem s') y = .Ept p lv mm a v ↔ capV (L.mem s) y = .Ept p lv mm a v := by
    intro y hy p lv mm a v
    by_cases e : y = x
    · subst y
      simp [hcx, hc', x]
    · rw [F.cap y hy e]
  have hframe : ∀ y, IsSlot Z.th y → ∀ p sz r d a v,
      capV (L.mem s') y = .Frame p sz r d true true a v → capV (L.mem s) y = .Frame p sz r d true true a v := by
    intro y hy p sz r d a v h
    by_cases e : y = x
    · subst y
      rw [show x = cslotAddr (pc.bv, idx) from rfl, hc'] at h
      cases h
    · rwa [F.cap y hy e] at h
  have hExt : JExtEpt (L := L) X Z.th s' :=
    ⟨fun y hy => by
       by_cases e : y = x
       · rw [e, show x = cslotAddr (pc.bv, idx) from rfl, hc']; trivial
       · rw [F.cap y hy e]; exact E.exte.cap y hy,
      ⟨fun y hy p l a v h => E.exte.vtop.1 y hy p l a v ((hcap y hy p l true a v).1 h),
       fun y hy p sz r d a v h => E.exte.vtop.2 y hy p sz r d a v (hframe y hy p sz r d a v h)⟩,
      fun y hy p l a v h => E.exte.anz y hy p l a v ((hcap y hy p l true a v).1 h)⟩
  have hPool : ∀ hi lo e, PoolAt σ' hi lo e → PoolAt σ hi lo e := by
    rintro hi lo e ⟨p, f, h1, h2, h3⟩
    exact ⟨p, f, by simpa only [F.asid] using h1, (F.archObj p _).1 h2, h3⟩
  have hObj : ∀ q lv es, σ'.kheap q = some (.archObj (.ept lv es)) →
      σ.kheap q = some (.archObj (.ept lv es)) := fun q lv es => (F.archObj q (.ept lv es)).1
  have E' : EptCore (L := L) X XL Z.th s' σ' := by
    refine E.frame hw (fun b hb t ht => ?_) (fun y hy p l a v mm hc => ⟨hy, (hcap y hy p l mm a v).1 hc⟩)
      hExt (fun t ht => ?_) (fun q l es h => ⟨l, es, hObj q l es h⟩)
      (fun e ⟨hi, p, f, lo, h1, h2, h3⟩ => ⟨hi, p, f, lo, by simpa only [F.asid] using h1, (F.archObj p _).1 h2, h3⟩)
      F.size (fun t ht => Or.inr (Or.inr ⟨ht, ?_⟩)) ?_
    · have hH := (B.cslot_other hpc hidx).1
      have hne : pc ≠ t := fun e => by
        subst pc
        obtain ⟨_, ht', _⟩ := E.rel.obj t ht
        obtain ⟨cn, hk, -⟩ := B.xtop.rel.2.1.1.cnode t r hpc
        rw [hk] at ht'
        cases ht'
      have hap := B.eptApartH E ht pc _ hH hne
      obtain ⟨h1, h2, -, -⟩ := B.cslotW_val hpc hidx hb
      simp only [P1.HKind.bits] at hap
      rcases hap with h | h <;> omega
    · obtain ⟨es, hk, -⟩ := E.rel.obj t ht
      exact ((F.archObj t.bv _).2 hk).trans hk.symm
    · have he : cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex 5) = slotOf t 5 := by
        show slotAddr t.bv (Fl4Spec.ofBl _) = _
        rw [slotAddr_ofBl, tcbCnodeIndex_blVal 5 (by decide)]
      rw [he]
      exact F.tcbSlot t ht 5 (by decide)
    · exact E.named.frameA F.asid (fun hi lo e h _ => hPool hi lo e h) hObj
        (fun y p lv a v hy hc _ => ⟨y, hy, (hcap y hy p lv true a v).2 hc⟩)
        (fun y p lv mm a v hy hc => ⟨y, hy, (hcap y hy p lv mm a v).1 hc⟩)
        (fun _ _ _ _ _ _ y p lv a v hy _ hl hc => ⟨y, lv, a, v, hy, hl, (hcap y hy p lv true a v).2 hc⟩)
  refine ⟨σ', hsc, hvk, ⟨⟨J'.base, J'.extv, J'.vo, J'.vr, ?_, J'.rvm, J'.vm, J'.vl, J'.vb, ?_, ?_⟩, E'⟩⟩
  · have hM := B.xtop.rel.2.1.2.2.1
    refine VirtRngOne.rngOne_congr C.rngOne fun y hy _ => ?_
    by_cases e : y = x
    · subst y
      rw [show x = cslotAddr (pc.bv, idx) from rfl, hc', hcx]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [F.cap y ((hM.members y).1 hy).1 e]
      exact NoA.refl _
  · intro u hu
    obtain ⟨y, hy, hc⟩ := C.vcap u hu
    have hne : y ≠ x := by
      rintro rfl
      rw [show x = cslotAddr (pc.bv, idx) from rfl, hcx] at hc
      cases hc
    exact ⟨y, hy, (F.cap y hy hne).trans hc⟩
  · exact C.tcap.of_update F.bound (fun t e => by
      rw [hcx] at e
      cases e) F.cap

/-- FL4's `finalise_cap` of an IO-port cap (objects.rs): `revoke_ports`, then the cap as the cleanup cap when final. -/
theorem finCap_ioPort_eq (s : S) (a : A) (f l w : U64) (fin : Bool) :
    objects.finalise_cap st arI s a (.IoPort f l w) fin false = (do
      let (s1, a1) ← vcpu.revoke_ports st arI s a w f l
      if fin then ok ((capability.Cap.Null, capability.Cap.IoPort f l w), s1, a1)
      else ok ((capability.Cap.Null, capability.Cap.Null), s1, a1)) := by
  unfold objects.finalise_cap objects.finalise_cap_object
  simp only [bind_ok]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The IO-port cap's finalisation at `VmEptState`, final or not** (module docstring). -/
theorem VmEptState.finIoPort (hK : ARKeep arI AR) (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {f l w : U64} (hfl : f.val ≤ l.val) (hl : l.val < 65536) (fin : Bool) :
    objects.finalise_cap st arI s a (.IoPort f l w) fin false ⦃ r =>
      r.1 = (.Null, if fin then .IoPort f l w else .Null) ∧
      ∃ (σ' : Fl4Spec.State Unit) (Ac' : Set U64) (Lst' : U64 → List U64),
        ((absCap r.1.1, absCap r.1.2), σ') ∈ (Fl4Spec.finaliseCapVF (Z := Unit) (absCap (.IoPort f l w)) fin σ).1 ∧
        VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.2.1 r.2.2 σ' ∧
        SlotsSame Z.th (L.mem s) (L.mem r.2.1) ∧ L.ksb r.2.1 = L.ksb s ⦄ := by
  rw [finCap_ioPort_eq]
  refine WP.spec_bind (J.revokeV hK hfl hl) ?_
  rintro ⟨s1, a1⟩ ⟨σ', Ac', Lst', hrv, J', hSS, hks⟩
  try simp only [uncurry_apply_pair]
  have hm := finCapVF_ioPort fin hrv
  cases fin with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [WP.spec_ok]
    exact ⟨rfl, σ', Ac', Lst', hm, J', hSS, hks⟩
  | true =>
    simp only [↓reduceIte]
    rw [WP.spec_ok]
    exact ⟨rfl, σ', Ac', Lst', hm, J', hSS, hks⟩

end

end

end Fl4Proofs.P3
