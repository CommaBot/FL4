/-
# P2 (AArch64 top, stage-2 prep): **`vm_avoidW`, the rule-7/8 cut for the VM-fault local path**

`AvoidW` (`P2/AvoidWA.lean`) for `vm_localPath` (`P2/AccessVmObl.lean`): an accepted run of
`syscall.handle_vm_fault_local` from a `VmPre` / `VcEnt` entry state is the same run on the store guarded to the
cut sets `rsW VmRS` / `wsW VmWS` (it reads no rule-8 lock word and writes no rule-7 / rule-8 word), and a declined
run's `VmDS` (two node words) holds no rule-7 / rule-8 word.

Why it holds: the run touches the caller `L.curW s` (unbound, `VcEnt.ctub` [P]), the handler `d` the fast path
dequeues (checked unbound by the fast path, `FaultChecks.vcpu`, `fastpath_vm.rs:50`, read back through `VcEnt.vof`
[J]), this core's node, the handler endpoint and the reply object, the queue links of the handler's successor
(offset 3504, outside rule 8's offsets), SC words, the earliest timer thread's `TIMER_DEADLINE` (3528), the release
head's `SC` (3464), the kernel globals below 256 (region `.none`) and `set_vm_root`'s kernel root and ASID words
(kernel words of `Ω`, outside every TCB of `T`).

The walk (gen-2 plan, P2-A64E handoff):

* `vm_rdCut`: `VmRd` at the cut read set for **`UbT T vcpuOf`** (the threads of `T` with no bound VCPU), built
  field-wise from `vm_rdOf`; its endpoint head is unbound for an accepted run (`vm_head_ub`, from `vm_local_inv` /
  `vm_fault_acc` as `vm_headRd_acc`);
* `vm_headRdCut`: `HeadRd` at the cut read set (`vm_headRd_acc`, offsets 3360 / 3592);
* `vtailCut`: a field-wise transfer of `VmPre.tailAcc`'s `VmTailAcc` to the cut sets (`vmRootR_cut`, `vscCut`);
* **`vm_acc_cut`**: `vm_local_gs_of` with the cut sets; its `hfin` is a single-function port of
  `vm_acc_of_tailG`'s tail (`P2/AccessVmAcc.lean`, from "the current thread and the handler at the entry state" to
  the end), each read / write fact paired with its not-cut proof, ending in `faultTail3.guardVm` (as `vm_accG`);
* **`vm_avoidW`**: `AvoidW` of `vm_localPath`.

Premises: `VcNone` [J], `VcEnt.vof` [J], `VcEnt.ctub` [P] (at each entry), **`hTT` [J]** (the layout's TCBs are
P1's: `K.heap t = some .tcb → t ∈ T`; at P3's `layoutJ` `K.heap = H`, whose TCBs are `T`) — used only to place
`set_vm_root`'s kernel-root and ASID words (`Ω`, `OutsideObjs`) outside every TCB region — and `vm_localPath`'s own
(`VmPre`'s, `hLay`, `hmA`, `huf`, `hm`). No [W].
-/
import Fl4ProofsA64.P2.AvoidWA
import Fl4ProofsA64.P2.AccessVmObl
import Fl4ProofsA64.P2.OwnLayout
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2
open Fl4Proofs.P2.Serial (Owner ClsOwner)
open Fl4ProofsA64.P2.OwnMap
open Fl4ProofsA64.P2.PathObl

noncomputable section
open Classical

/-! ## Words by region -/

section region
variable {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64}

theorem ngR_rnode {b c : U64} (hr : region K b = .node c) : ¬ GRegA K vcpuOf b :=
  ngR_of_ne fun t => by rw [hr]; intro e; cases e

theorem ngR_robj {b p : U64} (hr : region K b = .obj p) : ¬ GRegA K vcpuOf b :=
  ngR_of_ne fun t => by rw [hr]; intro e; cases e

theorem ngR_rsc {b p : U64} (hr : region K b = .sc p) : ¬ GRegA K vcpuOf b :=
  ngR_of_ne fun t => by rw [hr]; intro e; cases e

theorem ngR_rslot {b p : U64} (hr : region K b = .slot p) : ¬ GRegA K vcpuOf b :=
  ngR_of_ne fun t => by rw [hr]; intro e; cases e

theorem ncW_rnode (hVn : VcNone K Vc) {b c : U64} (hr : region K b = .node c) : NcW K Vc vcpuOf b :=
  ncW_of_ne hVn (fun t => by rw [hr]; intro e; cases e) (by rw [hr]; intro e; cases e)

theorem ncW_robj (hVn : VcNone K Vc) {b p : U64} (hr : region K b = .obj p) : NcW K Vc vcpuOf b :=
  ncW_of_ne hVn (fun t => by rw [hr]; intro e; cases e) (by rw [hr]; intro e; cases e)

theorem ncW_rsc (hVn : VcNone K Vc) {b p : U64} (hr : region K b = .sc p) : NcW K Vc vcpuOf b :=
  ncW_of_ne hVn (fun t => by rw [hr]; intro e; cases e) (by rw [hr]; intro e; cases e)

end region

/-! ## The cut sets and the unbound threads -/

section sets
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- The VM path's cut read set at `s`. -/
abbrev vRS (K : KLayout) (vcpuOf : U64 → U64) (Locks : S → U64 → Prop) (s : S) : U64 → Prop :=
  rsW K vcpuOf (VmRS (st := st) K Locks s)

/-- The VM path's cut write set at `s`. -/
abbrev vWS (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (Locks : S → U64 → Prop) (s : S) : U64 → Prop :=
  wsW K Vc vcpuOf (VmWS (st := st) K Locks s)

end sets

/-- The threads of `T` with no bound VCPU. -/
def UbT (T : Set U64) (vcpuOf : U64 → U64) : Set U64 := {d | d ∈ T ∧ vcpuOf d = 0#u64}

theorem ubT_mem {T : Set U64} {vcpuOf : U64 → U64} {d : U64} : d ∈ UbT T vcpuOf ↔ d ∈ T ∧ vcpuOf d = 0#u64 :=
  Iff.rfl

section vm
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {Vc : Set U64} {vcpuOf : U64 → U64}
variable {A : Type} {ar : machine.Arch A} {s : S}

/-! ## Words of `VmPre`'s layout -/

theorem vngR_fld (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {y off : U64}
    (hy : K.heap y = some .tcb) (h1 : 192 ≤ off.val) (h2 : off.val < 4096)
    (h : vcpuOf y = 0#u64 ∨ ¬ RegOffA off.val) : ¬ GRegA K vcpuOf (fld y off) :=
  ngR_of_tcb (P.lay.tcbw y hy off h1 h2) (by rw [P.fldv hy h2]; exact h)

theorem vncW_fld (hVn : VcNone K Vc) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {y off : U64}
    (hy : K.heap y = some .tcb) (h1 : 192 ≤ off.val) (h2 : off.val < 4096)
    (h : vcpuOf y = 0#u64 ∨ ¬ GuestOffA off.val) : NcW K Vc vcpuOf (fld y off) :=
  ncW_of_tcb hVn (P.lay.tcbw y hy off h1 h2) (by rw [P.fldv hy h2]; exact h)

theorem vngR_reg (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {y q : U64}
    (hy : K.heap y = some .tcb) (h0 : vcpuOf y = 0#u64) (hq : q.val < 384) : ¬ GRegA K vcpuOf (regA y q) := by
  obtain ⟨K', hK', e⟩ := regA_eq (P.lay.tcbA y hy) hq
  rw [e]
  exact vngR_fld P hy (off := K') (by omega) (by omega) (Or.inl h0)

theorem vncW_reg (hVn : VcNone K Vc) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {y q : U64}
    (hy : K.heap y = some .tcb) (h0 : vcpuOf y = 0#u64) (hq : q.val < 384) : NcW K Vc vcpuOf (regA y q) := by
  obtain ⟨K', hK', e⟩ := regA_eq (P.lay.tcbA y hy) hq
  rw [e]
  exact vncW_fld hVn P hy (off := K') (by omega) (by omega) (Or.inl h0)

/-- A TCB's own capability slot (two words) is a slot region's. -/
theorem vngR_tslot (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {y i sl : U64}
    (hy : K.heap y = some .tcb) (h : obj.Tcb.slot y i = ok sl) (hi : i.val < 6) :
    ¬ GRegA K vcpuOf sl ∧ ¬ GRegA K vcpuOf (core.num.U64.wrapping_add sl 8#u64) := by
  obtain ⟨hs, -⟩ := P.lay.tslot _ hy _ sl h hi
  have hf := P.lay.slotf sl hs
  have hv : (core.num.U64.wrapping_add sl 8#u64).val = sl.val + 8 := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  exact ⟨ngR_rslot (P.lay.slotw sl hs sl ⟨le_refl _, by omega⟩),
    ngR_rslot (P.lay.slotw sl hs _ ⟨by rw [hv]; omega, by rw [hv]; omega⟩)⟩

/-- A kernel global below 256 lies in region `.none`. -/
theorem vngR_ks (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {o : U64} (ho : o.val < 256)
    (h8 : o.val % 8 = 0) : ¬ GRegA K vcpuOf (core.num.U64.wrapping_add (L.ksb s) o) := by
  have hf := P.lay.ksf
  rw [P.kb] at hf
  have hv : (core.num.U64.wrapping_add (L.ksb s) o).val = (L.ksb s).val + o.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  exact ngR_none (P.lay.ks _ (P.rdKs ho h8).1 (by rw [hv, P.kb]; omega) (by rw [hv, P.kb]; omega))

/-- A kernel word outside every TCB of `T` is in no TCB region, when the layout's TCBs are `T`'s (`hTT` [J]). -/
theorem ngR_out (hTT : ∀ t, K.heap t = some .tcb → t ∈ T) {X : S} {b : U64} (hO : OutsideObjs st T Cs X b) :
    ¬ GRegA K vcpuOf b := by
  rintro ⟨t, hr, -, -⟩
  obtain ⟨hk, h1, h2⟩ := region_tcb_inv hr
  have h2' : b.val < t.val + 4096 := by simpa using h2
  rcases hO.2.1 t (hTT t hk) with h | h <;> omega

/-- An SC's words are its region's. -/
theorem vsc_reg (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {c b : U64} (hc : c ∈ Scs)
    (hb : InSC c (Z c) b) : region K b = .sc c :=
  P.lay.scw c (Z c) (P.hSc c hc) b hb

/-- `ScAcc` at the cut sets. -/
theorem vscCut (hVn : VcNone K Vc) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {c : U64}
    (hc : c ∈ Scs) (h : ScAcc (VmRS (st := st) K Locks s) (VmWS (st := st) K Locks s) c (Z c)) :
    ScAcc (vRS st K vcpuOf Locks s) (vWS st K Vc vcpuOf Locks s) c (Z c) := by
  obtain ⟨hP, hz⟩ := P.bxi.2.2.1.1.sc c hc
  obtain ⟨-, h128, -⟩ := sc_lo hP hz
  have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
  have hcv : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
  exact ⟨fun b ha hb => ⟨h.rd b ha hb, ngR_rsc (vsc_reg P hc hb)⟩,
    fun b ha hb => ⟨h.wr b ha hb, ncW_rsc hVn (vsc_reg P hc hb.inSC)⟩,
    ⟨h.cons, ncW_rsc hVn (vsc_reg P hc ⟨by rw [hv]; omega, by rw [hv, hcv]; omega⟩)⟩⟩

/-- An SC's refill-head words (`ScRd`) at the cut read set. -/
theorem vrdHead (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {c : U64} (h : ScRd (st := st) K s c) :
    RdHead (L := L) (vRS st K vcpuOf Locks s) s c := by
  obtain ⟨g1, g2, g3⟩ := P.rdHead h
  obtain ⟨-, hw⟩ := h
  exact ⟨⟨g1, ngR_rsc (hw _ (Or.inl rfl)).2⟩, ⟨g2, ngR_rsc (hw _ (Or.inr (Or.inl rfl))).2⟩,
    ⟨g3, ngR_rsc (hw _ (Or.inr (Or.inr rfl))).2⟩⟩

/-- The handler the fast path checked unbound (`vcpu.bound … = 0`) has no bound VCPU in the record (`vof`). -/
theorem vub_of (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) (hQ : VcEnt K vcpuOf (L.mem s) (L.curW s))
    (n : U64) {d : U64} (hd : K.heap d = some .tcb) (h : vcpu.bound st (utW (L := L) s n) d = ok 0#u64) :
    vcpuOf d = 0#u64 := by
  rw [eq_of_spec_fd (vcpu.bound.spec _ d)] at h
  have e0 := ok_inj_ff h
  rw [← hQ.vof d hd]
  show L.mem s (fld d 3664#u64) = 0#u64
  rw [← P.utTcb n (off := 3664#u64) hd (by simp) (by simp) (by simp)]
  exact e0

/-! ## The decline-relevant reads at the cut read set -/

/-- **The endpoint head an accepted run dequeues is unbound** (`vm_headRd_acc`'s argument: the fault-handler cap
at the post-`update_timestamp` state is the accepted run's, whose checks read the head's `VCPU` as 0). -/
theorem vm_head_ub (hA : P0.ArchTotal ar) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
    (hQ : VcEnt K vcpuOf (L.mem s) (L.curW s)) {a : A} {addr code : U64} {s' : S} {a' : A}
    (h : syscall.handle_vm_fault_local st ar s a addr code = ok (true, s', a')) :
    ∀ X1 a1, sched.update_timestamp st ar s a = ok (X1, a1) → ∀ sl ptr badge x y g gr,
      obj.Tcb.slot (L.curW X1) layout.tcb.SLOT_FAULT_HANDLER = ok sl →
      obj.Slot.cap st sl X1 = ok (capability.Cap.Endpoint ptr badge x y g gr) →
      L.epState X1 ptr = obj.EP_RECV → vcpuOf (L.mem X1 (epHeadA ptr)) = 0#u64 := by
  intro X1 a1 eu sl ptr' badge' x' y' g' gr' hsl hcap hst
  have D := vm_rdOf hA P eu
  have hdT := (D.ep sl ptr' badge' x' y' g' gr' hsl hcap).2.2 hst
  obtain ⟨X, a2, b, eu', -, hb0, hb1⟩ := vm_local_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff (eu.symm.trans eu'))
  have hb : b = true := by
    cases b
    · have := hb0 rfl; simp at this
    · rfl
  obtain ⟨_, _, f, -, -, -, hv⟩ := hb1 hb
  obtain ⟨ptr, badge, dest, rr, C, -⟩ := vm_fault_acc st ar hv
  obtain ⟨sl0, x, y, g, gr, hsl0, hcap0, -⟩ := C.cap
  obtain rfl : sl = sl0 := ok_inj_ff (hsl.symm.trans hsl0)
  have ec := ok_inj_ff (hcap.symm.trans hcap0)
  injection ec with e1
  subst e1
  have hhd := C.head
  rw [ep_head_ok] at hhd
  have edest := ok_inj_ff hhd
  rw [edest] at hdT ⊢
  obtain ⟨⟨n, a3⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  have eu2 := eu
  rw [update_timestamp_ok ar P.np hn] at eu2
  obtain ⟨eX, -⟩ := Prod.mk.inj (ok_inj_ff eu2)
  have hv0 := C.vcpu
  rw [← eX] at hv0
  exact vub_of P hQ n (P.hT dest hdT) hv0

/-- **`VmRd` at the cut read set** after the entry's `update_timestamp`, for the unbound threads `UbT T vcpuOf`
(`vm_rdOf` field-wise; `hhd`: the endpoint head is unbound, `vm_head_ub` for an accepted run). -/
theorem vm_rdCut (hA : P0.ArchTotal ar) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {a a1 : A} {X : S}
    (eu : sched.update_timestamp st ar s a = ok (X, a1))
    (hhd : ∀ sl ptr badge x y g gr, obj.Tcb.slot (L.curW X) layout.tcb.SLOT_FAULT_HANDLER = ok sl →
      obj.Slot.cap st sl X = ok (capability.Cap.Endpoint ptr badge x y g gr) →
      L.epState X ptr = obj.EP_RECV → vcpuOf (L.mem X (epHeadA ptr)) = 0#u64) :
    VmRd (st := st) (vRS st K vcpuOf Locks s) (UbT T vcpuOf) X := by
  have D := vm_rdOf hA P eu
  have eu0 := eu
  obtain ⟨⟨n, a2⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  rw [update_timestamp_ok ar P.np hn] at eu
  have eS := (Prod.mk.inj (ok_inj_ff eu)).1
  subst eS
  have etm : L.mem (utW (L := L) s n) (tmA (L := L) (utW (L := L) s n)) = L.mem s (tmA (L := L) s) := by
    show L.mem (utW (L := L) s n) (L.nodeAt (utW (L := L) s n) (L.cpu (utW (L := L) s n)) layout.node.TIMER_MIN) = _
    rw [ut_nodeAt]
    exact P.utNode n (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
      (by simp [layout.node.TIMER_MIN, layout.node.CUR_TIME]) (by simp [layout.node.TIMER_MIN, layout.node.CONSUMED])
  have erh : L.mem (utW (L := L) s n) (rhA (L := L) (utW (L := L) s n)) = L.mem s (rhA (L := L) s) := by
    show L.mem (utW (L := L) s n) (L.nodeAt (utW (L := L) s n) (L.cpu (utW (L := L) s n)) layout.node.RELEASE_HEAD) = _
    rw [ut_nodeAt]
    exact P.utNode n (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
      (by simp [layout.node.RELEASE_HEAD, layout.node.CUR_TIME])
      (by simp [layout.node.RELEASE_HEAD, layout.node.CONSUMED])
  refine
    { nd := fun o ho h8 => ⟨D.nd o ho h8, by rw [ut_nodeAt]; exact ngR_rnode (P.lay.node _ _ (P.inNode o ho))⟩
      ks := fun o ho h8 => ⟨D.ks o ho h8, by rw [utW_ksb]; exact vngR_ks P ho h8⟩
      fh := fun sl hsl => ?_
      ep := fun sl ptr badge x y g gr hsl hcap => ?_
      gate := fun d hd off h1 h2 h8 hg => ⟨D.gate d (ubT_mem.1 hd).1 off h1 h2 h8 hg,
        vngR_fld P (P.hT d (ubT_mem.1 hd).1) h1 h2 (Or.inl (ubT_mem.1 hd).2)⟩
      home := fun d hd haff off h1 h2 h8 hg htm hG => ⟨D.home d (ubT_mem.1 hd).1 haff off h1 h2 h8 hg htm hG,
        vngR_fld P (P.hT d (ubT_mem.1 hd).1) h1 h2 (Or.inl (ubT_mem.1 hd).2)⟩
      td := fun h0 => ⟨D.td h0, ?_⟩
      rs := fun h0 => ?_
      suf := by rw [P.utCsc n]; exact P.utRdHead n P.cscR (vrdHead P P.cscR) }
  · have g := D.fh sl hsl
    rw [P.utCur n] at hsl
    have k := vngR_tslot (vcpuOf := vcpuOf) P (P.hT _ P.cT) hsl (by simp [layout.tcb.SLOT_FAULT_HANDLER])
    exact ⟨⟨g.1, k.1⟩, g.2, k.2⟩
  · obtain ⟨-, -, -, -, rTS, rHd, -⟩ := P.epAt eu0 hsl hcap
    obtain ⟨g1, g2, g3⟩ := D.ep sl ptr badge x y g gr hsl hcap
    exact ⟨⟨g1, ngR_robj rTS⟩, ⟨g2, ngR_robj rHd⟩,
      fun hst => ubT_mem.2 ⟨g3 hst, hhd sl ptr badge x y g gr hsl hcap hst⟩⟩
  · rw [etm] at h0 ⊢
    exact vngR_fld P (P.hT _ (P.tmcT h0).1) (off := 3528#u64) (by simp) (by simp)
      (Or.inr (by unfold RegOffA FpOffA; simp))
  · rw [erh] at h0 ⊢
    obtain ⟨hT, hsc⟩ := P.rhR h0
    have esc : L.mem (utW (L := L) s n) (scA (L.mem s (rhA (L := L) s))) =
        L.mem s (scA (L.mem s (rhA (L := L) s))) :=
      P.utTcb n (off := 3464#u64) (P.hT _ hT) (by simp) (by simp) (by simp)
    rw [esc]
    exact ⟨⟨P.rdGate (off := 3464#u64) (P.hT _ hT) (by simp) (by simp) (by simp) (by simp [GateField]),
        vngR_fld P (P.hT _ hT) (off := 3464#u64) (by simp) (by simp) (Or.inr (by unfold RegOffA FpOffA; simp))⟩,
      P.utRdHead n hsc (vrdHead P hsc)⟩

/-- **`HeadRd` at the cut read set** (`vm_headRd_acc`; `REPLY_OBJ` 3360 and `IN_QUEUES` 3592 are outside rule 8's
offsets). -/
theorem vm_headRdCut (hA : P0.ArchTotal ar) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
    {a : A} {addr code : U64} {s' : S} {a' : A}
    (h : syscall.handle_vm_fault_local st ar s a addr code = ok (true, s', a')) {X1 : S} {a1 : A}
    (eu : sched.update_timestamp st ar s a = ok (X1, a1)) :
    HeadRd (st := st) (vRS st K vcpuOf Locks s) X1 := by
  intro sl ptr badge x y g gr hsl hcap hst
  have k := vm_headRd_acc hA P h X1 a1 eu sl ptr badge x y g gr hsl hcap hst
  have hdT := ((vm_rdOf hA P eu).ep sl ptr badge x y g gr hsl hcap).2.2 hst
  exact ⟨⟨k.1, vngR_fld P (P.hT _ hdT) (off := 3360#u64) (by simp) (by simp)
      (Or.inr (by unfold RegOffA FpOffA; simp))⟩,
    ⟨k.2, vngR_fld P (P.hT _ hdT) (off := 3592#u64) (by simp) (by simp) (Or.inr (by unfold RegOffA FpOffA; simp))⟩⟩

/-! ## The tail's words at the cut sets -/

/-- `VmRootR` at a cut read set, when no word `set_vm_root` reads is cut. -/
theorem vmRootR_cut {R G : U64 → Prop} {X : S} {d : U64} (h : VmRootR (L := L) R X d)
    (hrv : L.mem X (runVcpuA d) = 0#u64) (hg : ∀ b, VmRdW (L := L) X d b → ¬ G b) :
    VmRootR (L := L) (fun x => R x ∧ ¬ G x) X d := by
  have hw : ∀ b, VmRdW (L := L) X d b → ∀ q, VmOff (L := L) X d q → Aligned b ∧ q ≠ b := by
    rintro b (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hi, hhi, rfl | ⟨lo, hlo, hne, rfl⟩⟩) q o
    · exact o.vc
    · exact o.sl.1
    · exact o.sl.2
    · exact o.hv.1
    · exact o.hv.2
    · exact o.kr
    · exact o.st
    · exact o.rv
    · exact (o.tab hi hhi).1
    · exact (o.tab hi hhi).2 lo hlo hne
  obtain ⟨q0, o0⟩ := h.1
  exact vmRootR_of hrv ⟨o0.hA, fun b hb => (hw b hb q0 o0).2⟩
    fun b hb => ⟨(hw b hb q0 o0).1, rd_of_off h.1 h.2 (fun q hq => hw b hb q hq), hg b hb⟩

set_option maxHeartbeats 2000000 in
/-- **`VmTailAcc` at the cut sets** (field-wise from `VmPre.tailAcc`'s, for the unbound handler `d`). -/
theorem vtailCut (hA : P0.ArchTotal ar) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
    (hVn : VcNone K Vc) (hTT : ∀ t, K.heap t = some .tcb → t ∈ T) {a a1 : A} {n : U64}
    (eu : sched.update_timestamp st ar s a = ok (utW (L := L) s n, a1)) {d : U64} (hdT : d ∈ T)
    (hd0 : vcpuOf d = 0#u64) (hsc0 : L.mem (utW (L := L) s n) (scA d) ≠ 0#u64)
    (hrv : L.mem (utW (L := L) s n) (runVcpuA d) = 0#u64)
    (T0 : VmTailAcc (L := L) Z (VmRS (st := st) K Locks s) (VmWS (st := st) K Locks s) (utW (L := L) s n) d) :
    VmTailAcc (L := L) Z (vRS st K vcpuOf Locks s) (vWS st K Vc vcpuOf Locks s) (utW (L := L) s n) d := by
  have HY := P.hyp a _ a1 eu
  have hdK := P.hT d hdT
  have hdA := P.lay.tcbA d hdK
  obtain ⟨⟨Q, Rq, hSQ⟩, -, ⟨-, -, -⟩, hSg, -⟩ := P.bxi
  have hXI := HY.bxi
  obtain ⟨⟨Q', Rq', hSQ'⟩, -, ⟨-, -, hXe'⟩, -, -⟩ := hXI
  have fR : ∀ off : U64, 192 ≤ off.val → off.val < 4096 → ¬ GRegA K vcpuOf (fld d off) :=
    fun off h1 h2 => vngR_fld P hdK h1 h2 (Or.inl hd0)
  have fW : ∀ off : U64, 192 ≤ off.val → off.val < 4096 → NcW K Vc vcpuOf (fld d off) :=
    fun off h1 h2 => vncW_fld hVn P hdK h1 h2 (Or.inl hd0)
  have hnr : ∀ o : U64, o.val < 4288 →
      region K (L.nodeAt (utW (L := L) s n) (L.cpu (utW (L := L) s n)) o) = .node (L.cpu s) := fun o ho => by
    rw [ut_nodeAt]; exact P.lay.node _ _ (P.inNode o ho)
  have hkr : core.num.U64.wrapping_add (L.ksb s) layout.ks.KERNEL_ROOT ∈ Ω :=
    hSg.ksΩ _ (by simp [layout.ks.KERNEL_ROOT]) (by simp [layout.ks.KERNEL_ROOT])
  have hAs := HY.asid
  have hg : ∀ b, VmRdW (L := L) (utW (L := L) s n) d b → ¬ GRegA K vcpuOf b := by
    have hh8 : core.num.U64.wrapping_add (hvA d) 8#u64 = fld d 200#u64 := by
      rw [hvA_eq]; exact wadd_wadd hdA (by simp) (by simp) (by simp)
    have hvt := vngR_tslot (vcpuOf := vcpuOf) P hdK (slot_vt d) (by simp [layout.tcb.SLOT_VTABLE])
    rintro b (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hi, hhi, rfl | ⟨lo, hlo, hne0, rfl⟩⟩)
    · exact fR 3664#u64 (by simp) (by simp)
    · exact hvt.1
    · exact hvt.2
    · rw [hvA_eq]; exact fR 192#u64 (by simp) (by simp)
    · rw [hh8]; exact fR 200#u64 (by simp) (by simp)
    · unfold krA; rw [utW_ksb]; exact ngR_out hTT (hSQ.omega _ hkr)
    · rw [stA_eq]; exact fR 3328#u64 (by simp) (by simp)
    · exact fR 3672#u64 (by simp) (by simp)
    · exact ngR_out hTT (hSQ'.omega _ (hAs hi hhi).1)
    · exact ngR_out hTT (hSQ'.omega _ ((hAs hi hhi).2.2 hne0 lo hlo).1)
  have hdsc : L.mem (utW (L := L) s n) (scA d) ∈ Scs := (hXe'.toScExtra0.bound d hdT hsc0).1
  obtain ⟨hPd, hzd⟩ := P.bxi.2.2.1.1.sc _ hdsc
  have hspv := sc_word_val hPd hzd (o := layout.sc.SPORADIC) (by simp [layout.sc.SPORADIC])
  have hsp8 : layout.sc.SPORADIC.val = 64 := by simp [layout.sc.SPORADIC]
  obtain ⟨-, hd128, -⟩ := sc_lo hPd hzd
  have hcur : L.cscW (utW (L := L) s n) ∈ Scs := hXe'.cur
  exact
  { nd := fun o ho h8 => ⟨⟨(T0.nd o ho h8).1, ngR_rnode (hnr o ho)⟩, ⟨(T0.nd o ho h8).2, ncW_rnode hVn (hnr o ho)⟩⟩
    dt := ⟨T0.dt, by rw [utW_ksb]; exact vngR_ks P (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME])⟩
    vr := vmRootR_cut T0.vr hrv hg
    dsc0 := ⟨T0.dsc0, fR 3464#u64 (by simp) (by simp)⟩
    diq := ⟨T0.diq, fR 3592#u64 (by simp) (by simp)⟩
    dyt := ⟨T0.dyt, fR 3472#u64 (by simp) (by simp)⟩
    dst := ⟨T0.dst, by rw [stA_eq]; exact fR 3328#u64 (by simp) (by simp)⟩
    dfi := ⟨T0.dfi, vngR_reg P hdK hd0 (by simp [layout.reg.FAULT_IP])⟩
    dni := ⟨T0.dni, vncW_reg hVn P hdK hd0 (by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1])⟩
    dsw := ⟨⟨T0.dsw.1, fW 3480#u64 (by simp) (by simp)⟩, ⟨T0.dsw.2, fW 3488#u64 (by simp) (by simp)⟩⟩
    spo := ⟨T0.spo, ngR_rsc (vsc_reg P hdsc
      ⟨by unfold sporA; rw [hspv]; omega, by unfold sporA; rw [hspv, hsp8]; omega⟩)⟩
    dsc := vscCut hVn P hdsc T0.dsc
    csc := vscCut hVn P hcur T0.csc
    tm := fun h0 => ⟨T0.tm h0, by
      obtain ⟨⟨Q2, R2, hq2⟩, -, ⟨-, -, hX2⟩, -⟩ := HY.bxi
      have hT2 : L.mem (utW (L := L) s n) (tmA (L := L) (utW (L := L) s n)) ∈ T :=
        (hX2.tm.min _ hq2.cur).resolve_left h0
      exact vngR_fld P (P.hT _ hT2) (off := 3528#u64) (by simp) (by simp)
        (Or.inr (by unfold RegOffA FpOffA; simp))⟩
    rh := fun h0 => by
      obtain ⟨g1, g2⟩ := T0.rh h0
      have erh : L.mem (utW (L := L) s n) (rhA (L := L) (utW (L := L) s n)) = L.mem s (rhA (L := L) s) := by
        show L.mem (utW (L := L) s n) (L.nodeAt (utW (L := L) s n) (L.cpu (utW (L := L) s n))
          layout.node.RELEASE_HEAD) = _
        rw [ut_nodeAt]
        exact P.utNode n (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
          (by simp [layout.node.RELEASE_HEAD, layout.node.CUR_TIME])
          (by simp [layout.node.RELEASE_HEAD, layout.node.CONSUMED])
      rw [erh] at h0 g1 g2 ⊢
      obtain ⟨hrT, hqS, -, -⟩ := P.rhSc h0
      have e1 : L.mem (utW (L := L) s n) (scA (L.mem s (rhA (L := L) s))) =
          L.mem s (scA (L.mem s (rhA (L := L) s))) :=
        P.utTcb n (P.hT _ hrT) (off := 3464#u64) (by simp) (by simp) (by simp)
      rw [e1] at g2 ⊢
      exact ⟨⟨g1, vngR_fld P (P.hT _ hrT) (off := 3464#u64) (by simp) (by simp)
          (Or.inr (by unfold RegOffA FpOffA; simp))⟩,
        fun b hb hin => ⟨g2 b hb hin, ngR_rsc (vsc_reg P hqS hin)⟩⟩ }

/-! ## The accepted run at the cut sets -/

set_option maxHeartbeats 4000000 in
/-- **The accepted VM-fault local path on the store guarded to the cut sets** ends as the real run.
`vm_local_gs_of` with `vm_rdCut` / `vm_headRdCut`; `hfin` is a single-function port of `vm_acc_of_tailG`'s tail
(`P2/AccessVmAcc.lean`), each read / write fact paired with its not-cut proof (the caller: `ctub`; the handler `d`:
`vub_of`; the successor's `EP_PREV` 3504, object, node and SC words: offsets / regions), ending in
`faultTail3.guardVm` with `vtailCut` (as `vm_accG`). -/
theorem vm_acc_cut (hA : P0.ArchTotal ar) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
    (hQ : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hVn : VcNone K Vc) (hTT : ∀ t, K.heap t = some .tcb → t ∈ T)
    {a : A} {addr code : U64} {r : Bool × S × A}
    (h : syscall.handle_vm_fault_local st ar s a addr code = ok r) (hr : r.1 = true) :
    syscall.handle_vm_fault_local (guard st (vRS st K vcpuOf Locks s) (vWS st K Vc vcpuOf Locks s)) ar s a
      addr code = ok r := by
  obtain ⟨b0, s', a'⟩ := r
  simp only at hr
  subst hr
  have hc := hQ.ctub
  have hnd : ∀ o : U64, o.val < 4288 → region K (L.nodeAt s (L.cpu s) o) = .node (L.cpu s) :=
    fun o ho => P.lay.node _ _ (P.inNode o ho)
  refine vm_local_gs_of (R := vRS st K vcpuOf Locks s) (W := vWS st K Vc vcpuOf Locks s) (T := UbT T vcpuOf)
    ⟨P.rdNode _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]),
      ngR_rnode (hnd _ (by simp [layout.node.CUR_TIME]))⟩
    ⟨P.wsNode _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]),
      ncW_rnode hVn (hnd _ (by simp [layout.node.CUR_TIME]))⟩
    ⟨P.rdNode _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]),
      ngR_rnode (hnd _ (by simp [layout.node.CONSUMED]))⟩
    ⟨P.wsNode _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]),
      ncW_rnode hVn (hnd _ (by simp [layout.node.CONSUMED]))⟩
    (fun X1 a1 eu => vm_rdCut hA P eu (vm_head_ub hA P hQ h X1 a1 eu))
    (fun X1 a1 eu => vm_headRdCut hA P h eu) ?_ h
  intro X1 a1 f eu ⟨ins, ef⟩ ptr badge d rr C hk
  subst ef
  have eu0 := eu
  obtain ⟨⟨n, a2⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  rw [update_timestamp_ok ar P.np hn] at eu
  obtain ⟨eX, -⟩ := Prod.mk.inj (ok_inj_ff eu)
  subst eX
  have HY := P.hyp a _ a1 eu0
  have hlk := P.lk a _ a1 ptr badge d rr eu0 C
  have hy0 := P.hyt a _ a1 ptr badge d rr eu0 C
  obtain ⟨sl, x, y, g, gr, hsl, hcap, -⟩ := C.cap
  obtain ⟨-, -, aTS, aHd, rTS, rHd, -⟩ := P.epAt eu0 hsl hcap
  have hpH : H ptr = some .ep := by
    have h1 := HY.cap
    rw [hsl, WP.spec_ok, hcap, WP.spec_ok] at h1
    exact h1.1 ptr badge x y g gr rfl
  have hst1 : L.epState (utW (L := L) s n) ptr = obj.EP_RECV :=
    ok_inj_ff ((eq_of_spec_fd (obj.Ep.state.spec _ ptr)).symm.trans C.ep)
  have hhd : d = L.mem (utW (L := L) s n) (epHeadA ptr) := ok_inj_ff (C.head.symm.trans (ep_head_ok _ ptr))
  have Q := vm_qf HY.bxi hpH hst1 hhd
  obtain ⟨hdT, hdb, hds⟩ := Q d (Or.inl rfl)
  have hrr : rr = L.mem (utW (L := L) s n) (replyA d) :=
    ok_inj_ff (C.reply.symm.trans (eq_of_spec_fd (obj.Tcb.reply_obj.spec _ d)))
  have hrR : rr ∈ Rp := by
    rw [hrr]; exact (HY.bxi.2.2.1.2.1.recv d hdT hds (by rw [← hrr]; exact C.r0)).1
  have hrP := HY.bxi.2.2.1.1.rp rr hrR
  have HF := here_facts (L := L) C.here
  -- the handler is unbound (`FaultChecks.vcpu`, `vof`)
  have hdK := P.hT d hdT
  have hdA := P.lay.tcbA d hdK
  have hd0 : vcpuOf d = 0#u64 := vub_of P hQ n hdK C.vcpu
  -- the handler's `YIELD_TO` / `RUN_VCPU` at the post-`update_timestamp` state (as `vm_accG`)
  have uT : ∀ off : U64, 192 ≤ off.val → off.val < 4096 → off.val % 8 = 0 →
      L.mem (utW (L := L) s n) (fld d off) = L.mem s (fld d off) := fun off h1 h2 h8 => P.utTcb n hdK h1 h2 h8
  have hy0X : L.mem (utW (L := L) s n) (yieldA d) = 0#u64 := by
    rw [show yieldA d = fld d 3472#u64 from rfl, uT 3472#u64 (by simp) (by simp) (by simp)]; exact hy0
  have eSt : L.mem (utW (L := L) s n) (stA d) = L.mem s (stA d) := by
    rw [stA_eq]; exact uT 3328#u64 (by simp) (by simp) (by simp)
  have hrvX : L.mem (utW (L := L) s n) (runVcpuA d) = 0#u64 := by
    have hb : L.mem s (stA d) ≠ sched.TS_RUNNING_VM := by
      rw [← eSt]; exact blocked_ne_vm (Or.inr (Or.inl hds))
    rw [show runVcpuA d = fld d 3672#u64 from rfl, uT 3672#u64 (by simp) (by simp) (by simp)]
    exact P.rv.zero hdT hb
  have TC := vtailCut hA P hVn hTT eu0 hdT hd0 HF.sc hrvX
    (P.tailAcc hA eu0 hdT HF.aff HF.sc hrvX (W := VmWS (st := st) K Locks s) (fun _ _ hb => hb))
  -- (port of `vm_acc_of_tailG`'s tail from here)
  -- the current thread and the handler at the entry state
  have et : L.curW (utW (L := L) s n) = L.curW s := P.utCur n
  rw [et] at hk ⊢
  have ht := P.hT _ P.cT
  have htA := P.lay.tcbA _ ht
  have hTk : ∀ y ∈ T, ∀ off : U64, 192 ≤ off.val → off.val < 4096 → off.val % 8 = 0 →
      L.mem (utW (L := L) s n) (fld y off) = L.mem s (fld y off) :=
    fun y hy off h1 h2 h8 => P.utTcb n (P.hT y hy) h1 h2 h8
  have hdaff : L.mem s (affA d) = L.cpu s := by
    have e : L.mem (utW (L := L) s n) (affA d) = L.mem s (affA d) := hTk d hdT 3520#u64 (by simp) (by simp) (by simp)
    rw [← e, HF.aff, utW_cpu]
  have qst : ∀ y ∈ T, L.mem (utW (L := L) s n) (stA y) = sched.TS_BLOCKED_ON_RECV →
      L.mem (utW (L := L) s n) (blockA y) = ptr →
      OwnMap.QueuedState (L.mem s (stA y)) ∧ Locks s (L.mem s (blockA y)) := by
    intro y hy h1 h2
    have e1 : L.mem (utW (L := L) s n) (stA y) = L.mem s (stA y) := by
      rw [stA_eq]; exact hTk y hy 3328#u64 (by simp) (by simp) (by simp)
    have e2 : L.mem (utW (L := L) s n) (blockA y) = L.mem s (blockA y) := by
      rw [blockA_eq]; exact hTk y hy 3336#u64 (by simp) (by simp) (by simp)
    rw [← e1, h1, ← e2, h2]
    exact ⟨by unfold OwnMap.QueuedState; simp [sched.TS_BLOCKED_ON_RECV], hlk.1⟩
  have ld := qst d hdT hds hdb
  -- the caller's home fields: readable and writable at the cut sets (`ctub`)
  have wH : ∀ off : U64, 192 ≤ off.val → off.val < 4096 → off.val % 8 = 0 → ¬ GateField off.val →
      ¬ TimerField off.val → ¬ GField off.val →
      vRS st K vcpuOf Locks s (fld (L.curW s) off) ∧ vWS st K Vc vcpuOf Locks s (fld (L.curW s) off) :=
    fun off h1 h2 h8 hg htm hG => ⟨⟨P.rdHome ht P.curAff h1 h2 h8 hg htm hG, vngR_fld P ht h1 h2 (Or.inl hc)⟩,
      ⟨P.wsHome ht P.curAff h1 h2 h8 hg htm hG, vncW_fld hVn P ht h1 h2 (Or.inl hc)⟩⟩
  have wD : ∀ off : U64, 192 ≤ off.val → off.val < 4096 → off.val % 8 = 0 → ¬ GateField off.val →
      ¬ TimerField off.val → ¬ GField off.val →
      VmRS (st := st) K Locks s (fld d off) ∧ VmWS (st := st) K Locks s (fld d off) :=
    fun off h1 h2 h8 hg htm hG => ⟨P.rdHome hdK hdaff h1 h2 h8 hg htm hG, P.wsHome hdK hdaff h1 h2 h8 hg htm hG⟩
  -- `set_fault`
  have h2 := set_fault_vm (st := st) (utW (L := L) s n) (L.curW s) addr code ins
  generalize hs2 : sfG (L := L) (utW (L := L) s n) (L.curW s) fl4_abi.consts.fault.VMFault addr code
    (if ins then 1#u64 else 0#u64) = s2 at h2
  have k2 : ∀ b, Aligned b → (∀ K : U64, (K = 3376#u64 ∨ K = 3384#u64 ∨ K = 3392#u64 ∨ K = 3400#u64) →
      b ≠ core.num.U64.wrapping_add (L.curW s) K) → L.mem s2 b = L.mem (utW (L := L) s n) b := by
    intro b hb hne
    rw [← hs2]
    exact sfG_keep htA hb (hne _ (Or.inl rfl)) (hne _ (Or.inr (Or.inl rfl))) (hne _ (Or.inr (Or.inr (Or.inl rfl))))
      (hne _ (Or.inr (Or.inr (Or.inr rfl))))
  have kObj : ∀ b, Aligned b → region K b = .obj ptr → L.mem s2 b = L.mem (utW (L := L) s n) b :=
    fun b hb hr => k2 b hb fun K hK => P.objNeTcb (t := L.curW s) (off := K) hr ht
      (by rcases hK with rfl | rfl | rfl | rfl <;> simp) (by rcases hK with rfl | rfl | rfl | rfl <;> simp)
  have kFld : ∀ y, TcbAddr y → ∀ K' : U64, K'.val < 4096 → K'.val % 8 = 0 → 3400 < K'.val →
      L.mem s2 (core.num.U64.wrapping_add y K') = L.mem (utW (L := L) s n) (core.num.U64.wrapping_add y K') :=
    fun y hy K' h1 h8 h3 => k2 _ (field_aligned hy h1 h8) fun K hK => field_ne hy htA h1
      (by rcases hK with rfl | rfl | rfl | rfl <;> simp)
      (fun _ => by rcases hK with rfl | rfl | rfl | rfl <;> simp <;> omega)
  have eQ : L.epQ s2 ptr = L.epQ (utW (L := L) s n) ptr := by
    unfold LawfulStore.epQ; rw [kObj _ aHd rHd, kObj _ aTS rTS]
  have eNx : L.mem s2 (nextA .Ep d) = L.mem (utW (L := L) s n) (nextA .Ep d) :=
    kFld d hdA 3496#u64 (by simp) (by simp) (by simp)
  -- the dequeue's words
  have hsucc : (L.epQ s2 ptr).end ≠ d → L.mem s2 (nextA .Ep d) ∈ T ∧
      OwnMap.QueuedState (L.mem s (stA (L.mem s2 (nextA .Ep d)))) ∧
      Locks s (L.mem s (blockA (L.mem s2 (nextA .Ep d)))) := by
    intro hne
    rw [eQ] at hne
    rw [eNx]
    obtain ⟨hyT, hyb, hys⟩ := Q _ (Or.inr ⟨hne, rfl⟩)
    exact ⟨hyT, qst _ hyT hys hyb⟩
  have no3496 : ¬ RegOffA (3496#u64).val := by unfold RegOffA FpOffA; simp
  have no3504 : ¬ GuestOffA (3504#u64).val := by unfold GuestOffA RegOffA FpOffA; simp
  rw [faultTailG.guard_pre (gS := guard st (vRS st K vcpuOf Locks s) (vWS st K Vc vcpuOf Locks s)) ar
    (utW (L := L) s n) a1 (L.curW s) _ _ ptr badge d rr h2
    ⟨(wH 3376#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])).2,
     (wH 3384#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])).2,
     (wH 3392#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])).2,
     (wH 3400#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])).2,
     (wH 3408#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])).2,
     (wH 3416#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])).2,
     (wH 3424#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])).2⟩
    ⟨P.rsObj rTS aTS hlk.1, ngR_robj rTS⟩ ⟨P.wsObj rHd aHd hlk.1, ncW_robj hVn rHd⟩
    ⟨P.wsObj rTS aTS hlk.1, ncW_robj hVn rTS⟩
    ⟨(P.rwLink hdK (off := 3496#u64) (by simp) ld.1 ld.2).1,
      vngR_fld P hdK (off := 3496#u64) (by simp) (by simp) (Or.inr no3496)⟩
    (fun hne => by
      obtain ⟨hyT, hq, hl⟩ := hsucc hne
      exact ⟨(P.rwLink (P.hT _ hyT) (off := 3504#u64) (by simp) hq hl).2,
        vncW_fld hVn P (P.hT _ hyT) (off := 3504#u64) (by simp) (by simp) (Or.inr no3504)⟩)
    ⟨(P.rwLink hdK (off := 3496#u64) (by simp) ld.1 ld.2).2,
      vncW_fld hVn P hdK (off := 3496#u64) (by simp) (by simp) (Or.inl hd0)⟩
    ⟨(P.rwLink hdK (off := 3504#u64) (by simp) ld.1 ld.2).2,
      vncW_fld hVn P hdK (off := 3504#u64) (by simp) (by simp) (Or.inl hd0)⟩]
  rw [faultTailG_eq st ar a1 (L.curW s) _ _ ptr badge d rr h2] at hk
  have hk0 := hk
  unfold faultTail2G at hk
  obtain ⟨rb, hbuf, k1⟩ := bind_eq_ok hk
  obtain ⟨⟨sent, S6⟩, hmrs, k3⟩ := bind_eq_ok k1
  try simp only [uncurry_apply_pair] at k3
  obtain ⟨mi, hmi, k4⟩ := bind_eq_ok k3
  obtain ⟨S7, hS7, k5⟩ := bind_eq_ok k4
  obtain ⟨S8, hS8, -⟩ := bind_eq_ok k5
  rw [faultTail2G_eq ar _ a1 (L.curW s) _ d rr badge hbuf hmrs hmi hS7 hS8] at hk0
  -- the fault type at the dequeue's state
  have hty : obj.Tcb.fault_type st (L.curW s) (epFast (L := L) s2 ptr d) = ok fl4_abi.consts.fault.VMFault := by
    rw [fault_type_ok]
    have hfA : Aligned (faultA (L.curW s)) := field_aligned (K := 3376#u64) htA (by simp) (by simp)
    have nT : ∀ y, TcbAddr y → ∀ K' : U64, K'.val < 4096 → 3400 < K'.val →
        faultA (L.curW s) ≠ core.num.U64.wrapping_add y K' :=
      fun y hy K' h1 h3 => field_ne htA hy (K1 := 3376#u64) (by simp) h1 (fun _ => by simp; omega)
    have nE : ∀ b, region K b = .obj ptr → faultA (L.curW s) ≠ b := fun b hr e =>
      P.objNeTcb (t := L.curW s) (off := 3376#u64) hr ht (by simp) (by simp) e.symm
    rw [epFast_keep hfA aHd aTS (field_aligned (K := 3496#u64) hdA (by simp) (by simp))
      (field_aligned (K := 3504#u64) hdA (by simp) (by simp))
      (fun hne => field_aligned (K := 3504#u64) (P.lay.tcbA _ (P.hT _ (hsucc hne).1)) (by simp) (by simp))
      (nE _ rHd) (nE _ rTS) (nT d hdA 3496#u64 (by simp) (by simp)) (nT d hdA 3504#u64 (by simp) (by simp))
      (fun hne => nT _ (P.lay.tcbA _ (P.hT _ (hsucc hne).1)) 3504#u64 (by simp) (by simp)),
      ← hs2, sfG_fault htA]
  have hrK : K.heap rr = some .reply := P.hRp rr hrR
  have hrt : region K (core.num.U64.wrapping_add rr layout.reply.TCB) = .obj rr := by
    have hv : (rTcbA rr).val = rr.val := rTcbA_val hrP
    exact P.lay.rpw rr hrK _ ⟨by unfold rTcbA at hv; omega, by unfold rTcbA at hv; omega⟩
  have hra : Aligned (core.num.U64.wrapping_add rr layout.reply.TCB) := by
    have hv : (rTcbA rr).val = rr.val := rTcbA_val hrP
    unfold rTcbA at hv; unfold Aligned; omega
  have hreg : ∀ q : U64, q.val < 384 → vWS st K Vc vcpuOf Locks s (regA d q) := by
    intro q hq
    refine ⟨?_, vncW_reg hVn P hdK hd0 hq⟩
    obtain ⟨K', hK', e⟩ := regA_eq hdA hq
    rw [e]
    exact (wD K' (by omega) (by omega) (by omega) (by unfold GateField; omega) (by unfold TimerField; omega)
      (by unfold GField; omega)).2
  have hregT : ∀ q : U64, q.val < 384 → vRS st K vcpuOf Locks s (regA (L.curW s) q) := by
    intro q hq
    obtain ⟨K', hK', e⟩ := regA_eq htA hq
    rw [e]
    exact (wH K' (by omega) (by omega) (by omega) (by unfold GateField; omega) (by unfold TimerField; omega)
      (by unfold GField; omega)).1
  have wSd : vWS st K Vc vcpuOf Locks s (stA d) := by
    rw [stA_eq]
    exact ⟨P.wsHome hdK hdaff (off := 3328#u64) (by simp) (by simp) (by simp) (by simp [GateField])
      (by simp [TimerField]) (by simp [GField]), vncW_fld hVn P hdK (off := 3328#u64) (by simp) (by simp) (Or.inl hd0)⟩
  have wSt : vWS st K Vc vcpuOf Locks s (stA (L.curW s)) := by
    rw [stA_eq]
    exact (wH 3328#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
      (by simp [GField])).2
  have hbs : ∀ sl', obj.Tcb.slot d layout.tcb.SLOT_BUFFER = ok sl' →
      vRS st K vcpuOf Locks s sl' ∧ vRS st K vcpuOf Locks s (core.num.U64.wrapping_add sl' 8#u64) := by
    intro sl' hsl'
    have g1 := P.rdTslot hdK hsl' (by simp [layout.tcb.SLOT_BUFFER])
    have g2 := vngR_tslot (vcpuOf := vcpuOf) P hdK hsl' (by simp [layout.tcb.SLOT_BUFFER])
    exact ⟨⟨g1.1, g2.1⟩, g1.2, g2.2⟩
  rw [faultTail2G.guard_vm (gS := guard st (vRS st K vcpuOf Locks s) (vWS st K Vc vcpuOf Locks s)) ar
    _ a1 (L.curW s) _ d rr badge hbuf hmrs hmi hS7 hS8
    ⟨P.rdGate hdK (off := 3512#u64) (by simp) (by simp) (by simp) (by simp [GateField]),
      vngR_fld P hdK (off := 3512#u64) (by simp) (by simp) (Or.inl hd0)⟩
    hbs hty
    (wH 3376#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])).1
    (wH 3384#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])).1
    (wH 3392#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])).1
    (wH 3400#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])).1
    (hregT _ (by simp [layout.reg.FAULT_IP]))
    (fun i q hi hq => by
      have hq4 : q.val < 384 := by
        unfold msg.msg_register at hq
        by_cases h0 : i = 0#u64
        · rw [if_pos h0] at hq; rw [← ok_inj_ff hq]; simp [layout.reg.X2]
        · rw [if_neg h0] at hq
          by_cases h1 : i = 1#u64
          · rw [if_pos h1] at hq; rw [← ok_inj_ff hq]; simp [layout.reg.X3]
          · rw [if_neg h1] at hq
            by_cases h2 : i = 2#u64
            · rw [if_pos h2] at hq; rw [← ok_inj_ff hq]; simp [layout.reg.X4]
            · rw [if_neg h2] at hq; rw [← ok_inj_ff hq]; simp [layout.reg.X5]
      exact hreg q hq4)
    (hreg _ (by simp [layout.reg.MSG_INFO, layout.reg.X1])) (hreg _ (by simp [layout.reg.BADGE, layout.reg.X0]))
    ⟨P.wsObj hrt hra hlk.2, ncW_robj hVn hrt⟩
    (fun v _ => SWr.of_W wSd) (SWr.of_W wSt)
    (wH 3360#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])).2]
  -- (end of the port) the tail, as `vm_accG`
  have M : VmMid14 st ar (utW (L := L) s n) a1 (L.curW (utW (L := L) s n)) (error.Fault.VmFault addr code ins)
      ptr badge d rr (L.wr (fS13 (L := L) (fS10 (L := L) S8 d rr) (L.curW s) rr) (stA d) sched.TS_RUNNING) := by
    rw [et]; exact ⟨s2, rb, sent, S6, S7, S8, mi, h2, hbuf, hmrs, hmi, hS7, hS8, rfl⟩
  exact faultTail3.guardVm (gS := guard st (vRS st K vcpuOf Locks s) (vWS st K Vc vcpuOf Locks s)) ar hA HY.bxi
    HY.asid hpH C hy0X hrvX TC (SWr.of_W wSd) M hk0

end vm

/-! ## `AvoidW` of the VM-fault local path -/

section path
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64} {Vc : Set U64} {vcpuOf : U64 → U64}
variable {A : Type} (ar : machine.Arch A)

/-- **`AvoidW` for the VM-fault local path** (module docstring): `vm_localPath`'s accepted runs read and write
within the cut sets (`vm_acc_cut`), its declines write two node words. Premises: `VcNone` [J], `hTT` [J], and the
path's own; at each entry `VcEnt` (`vof` [J], `ctub` [P]). No [W]. -/
theorem vm_avoidW (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) (hLay : VmLayA K)
    {addr code : U64} (hm : E2E.MasksWr st)
    (hmA : ∀ s, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s →
      ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s → b ∈ K.user → Aligned b →
      VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        VmRS (st := st) K Locks (L.wr s b v) = VmRS (st := st) K Locks s ∧
        VmWS (st := st) K Locks (L.wr s b v) = VmWS (st := st) K Locks s ∧
        VmDS (st := st) (L.wr s b v) = VmDS (st := st) s)
    (hVn : VcNone K Vc) (hTT : ∀ t, K.heap t = some .tcb → t ∈ T) :
    AvoidW K Vc vcpuOf (vm_localPath (T := T) (Cs := Cs) (Ω := Ω) (U := U) (H := H) (Sg := Sg) (Rp := Rp)
      (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (Locks := Locks) (m0 := m0)
      ar hA hK hU hLay (addr := addr) (code := code) hm hmA huf) where
  acc := fun s a r hE hQ h hr =>
    vm_acc_cut hA (hE : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
      (hQ : VcEnt K vcpuOf (L.mem s) (L.curW s)) hVn hTT h hr
  ds := fun s x hE _ hx => by
    have P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s := hE
    rcases (hx : VmDS (st := st) s x) with rfl | rfl
    · exact ncW_rnode hVn (P.lay.node _ _ (P.inNode _ (by simp [layout.node.CUR_TIME])))
    · exact ncW_rnode hVn (P.lay.node _ _ (P.inNode _ (by simp [layout.node.CONSUMED])))

end path

end
end Fl4ProofsA64.P2.AvoidWA
