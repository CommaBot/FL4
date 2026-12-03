/-
P3 (line mmuAD witness): **`VEAnyX` at the VM witness** `ww` / `σw`: the VCPU record `VcpuCore` at `{vB}`, the empty
guest-table record `EptCore ∅` and the witness architecture `warV`, which returns the platform's `virtualization`
code.

Named premise: [P] `virtKind = .vmx ∨ virtKind = .svm` (a running guest forces a backend, P3/VmWitPlatform).

No sorry. New module; no existing statement changed.
-/
import Fl4Proofs.P3.VmWitJAt
import Fl4Proofs.P3.VmWitPlatform
import Fl4Proofs.P3.VmDispX
import Fl4Proofs.P3.JBootIoa
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3.JBootQ.VWit
open Fl4Proofs.P3.JBoot
open fl4_core Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.Sched Fl4Proofs.P3.Notif Fl4Proofs.P2.Wit Classical

noncomputable section

set_option maxHeartbeats 1000000

/-! ## The VCPU's words -/

/-- Every word of the VCPU other than its `TCB` word is zero. -/
theorem memw_vcpu {a : U64} (h1 : vB.val ≤ a.val) (h2 : a.val / 8 ≠ 18446744071563137024 / 8) :
    wL.mem ww a = 0#u64 := by
  have hv : vB.val = 18446744071563116544 := vB_val
  rw [mem_ww]
  imgwz

theorem vmemW_vcpu (o : BitVec 64) (ho : o.toNat < 32768) (h : o.toNat / 8 ≠ 20480 / 8) :
    vmemW (wL.mem ww) (vB.bv + o) = 0 := by
  have hv : (vB.bv + o).toNat = 18446744071563116544 + o.toNat := by
    rw [BitVec.toNat_add, vB_toNat]; omega
  unfold vmemW
  split
  · have hv' : (⟨vB.bv + o⟩ : U64).val = 18446744071563116544 + o.toNat := hv
    rw [memw_vcpu (a := ⟨vB.bv + o⟩) (by rw [hv', vB_val]; omega) (by rw [hv']; omega)]
    rfl
  · rfl

theorem vmemW_vtcb : vmemW (wL.mem ww) (vB.bv + VcpuLay.TCB) = gT.bv := by
  have hv : (vB.bv + VcpuLay.TCB).toNat = 18446744071563137024 := by decide
  unfold vmemW
  rw [if_pos (by rw [hv]), memw_al (a := ⟨vB.bv + VcpuLay.TCB⟩) (n := 18446744071563137024) hv (by decide)]
  rfl

theorem vmcsIdx_lt (f : BitVec 64) : (vmcsIdx f).toNat < 2048 := by
  unfold vmcsIdx
  simp only [BitVec.toNat_or]
  refine Nat.or_lt_two_pow (n := 11) (Nat.or_lt_two_pow ?_ ?_) ?_
  · have : (f &&& 0xff).toNat ≤ 255 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  · have : ((f >>> 10) &&& 3).toNat ≤ 3 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  · have : ((f >>> 13) &&& 3).toNat ≤ 3 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem msrSlot_le {m i : BitVec 64} (h : msrSlot m = some i) : i.toNat ≤ 4 := by
  unfold msrSlot at h
  split_ifs at h <;> cases h <;> decide

theorem vrelCommon_w : VcpuRelCommon (vmemW (wL.mem ww)) vB.bv vcpuW where
  tcb := by
    rw [vmemW_vtcb]
    show some gT.bv = vcpuTcbRef gT.bv
    unfold vcpuTcbRef
    rw [if_neg (by decide)]
  valid := by rw [vmemW_vcpu VcpuLay.VALID (by decide) (by decide)]; simp [vcpuW, VcpuState.blank]
  pending := by rw [vmemW_vcpu VcpuLay.PENDING (by decide) (by decide)]; simp [vcpuW, VcpuState.blank]
  mrs i := by
    have hi := i.isLt
    have e : (exitOff i).toNat = 20992 + 8 * i.val := by
      unfold exitOff VcpuLay.EXIT
      simp [BitVec.toNat_add, BitVec.toNat_mul]; omega
    unfold exitOff at e ⊢
    rw [vmemW_vcpu _ (by rw [e]; omega) (by rw [e]; omega)]; rfl
  gpr i := by
    have hi := i.isLt
    have e : (gprOff i).toNat = 20736 + 8 * i.val := by
      unfold gprOff VcpuLay.REGS
      simp [BitVec.toNat_add, BitVec.toNat_mul]; omega
    rw [vmemW_vcpu _ (by rw [e]; omega) (by rw [e]; omega)]; rfl
  xcr0 := by rw [vmemW_vcpu VcpuLay.XCR0 (by decide) (by decide)]; rfl
  ibpb := by rw [vmemW_vcpu VcpuLay.VM_IBPB_DEFER (by decide) (by decide)]; rfl

theorem vrelVmx_w : VcpuRelVmx (vmemW (wL.mem ww)) vB.bv vcpuW where
  toVcpuRelCommon := vrelCommon_w
  vmcs f _ := by
    have h := vmcsIdx_lt f
    have e : (vmcsOff f).toNat = 4096 + (vmcsIdx f).toNat * 8 := by
      unfold vmcsOff VcpuLay.SHADOW
      simp [BitVec.toNat_add, BitVec.toNat_mul]; omega
    rw [vmemW_vcpu _ (by rw [e]; omega) (by rw [e]; omega)]; rfl
  msr m i hm := by
    have h := msrSlot_le hm
    have e : (VcpuLay.MSRS + i * 8).toNat = 20864 + i.toNat * 8 := by
      unfold VcpuLay.MSRS
      simp [BitVec.toNat_add, BitVec.toNat_mul]; omega
    rw [vmemW_vcpu _ (by rw [e]; omega) (by rw [e]; omega)]; rfl
  cr2 := by rw [vmemW_vcpu VcpuLay.CR2 (by decide) (by decide)]; rfl
  io p := by
    have h := p.isLt
    have e : (vcpuIoOff p).toNat = 24576 + p.toNat / 64 * 8 := by
      unfold vcpuIoOff VcpuLay.IO
      simp [BitVec.toNat_add, BitVec.toNat_mul]; omega
    rw [vmemW_vcpu _ (by rw [e]; omega) (by rw [e]; omega)]
    simp [vcpuW, VcpuState.blank]

theorem vrelSvm_w : VcpuRelSvm (vmemW (wL.mem ww)) vB.bv vcpuW where
  toVcpuRelCommon := vrelCommon_w
  vmcb off h _ _ := by
    have e : off.toNat < 1768 := by
      unfold Svm.readable at h
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
      have h2 := BitVec.lt_def.1 h.2
      have e2 : Svm.svmEnd.toNat = 1768 := by decide
      omega
    rw [vmemW_vcpu off (by omega) (by omega)]; rfl

/-! ## The VCPU record -/

theorem tVcpuA_val_w {t : U64} (h : t.val + 3664 < 2 ^ 64) : (tVcpuA t).val = t.val + 3664 := by
  unfold tVcpuA; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega

theorem vcpu_tcbOff : vcpu.TCB.val = 20480 := by unfold vcpu.TCB; rfl
theorem vcpu_prevOff : vcpu.PREV.val = 20496 := by unfold vcpu.PREV; rfl
theorem vcpu_nextOff : vcpu.NEXT.val = 20488 := by unfold vcpu.NEXT; rfl

theorem vTcbA_vB : (vTcbA vB).val = 18446744071563137024 := by
  unfold vTcbA
  rw [wa_val (by rw [vB_val, vcpu_tcbOff]; decide), vB_val, vcpu_tcbOff]

theorem mem_vTcb : wL.mem ww (vTcbA vB) = gT :=
  (memw_al vTcbA_vB (by decide)).trans (by decide)

theorem mem_vPrev : wL.mem ww (vPrevA vB) = 0#u64 := by
  have e : (vPrevA vB).val = 18446744071563137040 := by
    unfold vPrevA
    rw [wa_val (by rw [vB_val, vcpu_prevOff]; decide), vB_val, vcpu_prevOff]
  exact memw_vcpu (by rw [e, vB_val]; omega) (by rw [e]; decide)

theorem mem_vNext : wL.mem ww (P1.vNextA vB) = 0#u64 := by
  have e : (P1.vNextA vB).val = 18446744071563137032 := by
    unfold P1.vNextA
    rw [wa_val (by rw [vB_val, vcpu_nextOff]; decide), vB_val, vcpu_nextOff]
  exact memw_vcpu (by rw [e, vB_val]; omega) (by rw [e]; decide)

theorem mem_vcpu_rT : wL.mem ww (tVcpuA rT) = 0#u64 := by
  have e : (tVcpuA rT).val = 18446744071562104400 := by
    rw [tVcpuA_val_w (by rw [rT_val]; decide), rT_val]
  exact (memw_al e (by decide)).trans (by decide)

theorem mem_vcpu_gT : wL.mem ww (tVcpuA gT) = vB := by
  have e : (tVcpuA gT).val = 18446744071562116688 := by
    rw [tVcpuA_val_w (by rw [gT_val]; decide), gT_val]
  exact (memw_al e (by decide)).trans (by decide)

theorem mem_vcpu_idT : wL.mem ww (tVcpuA idT) = 0#u64 := by
  have e : (tVcpuA idT).val = 18446744071562075728 := by
    rw [tVcpuA_val_w (by rw [idT_val]; decide), idT_val]
  exact (memw_al e (by decide)).trans (by decide)

theorem vHead_val : (P1.vHeadA wst ww).val = 18446744071562133584 := by
  unfold P1.vHeadA
  rw [ksb_ww]; unfold layout.ks.VCPU_HEAD
  simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, fkb_val]

theorem mem_vHead : wL.mem ww (P1.vHeadA wst ww) = vB :=
  (memw_al vHead_val (by decide)).trans (by decide)

theorem thWw_tcb {t : U64} (h : thWw t = some .tcb) : t = idT ∨ t = rT ∨ t = gT := memTw (thT_thWw t h)

theorem w_extv : JExtVcpu (L := wL) {vB} thWw ww where
  cap y hy := by
    rcases slotw_cases hy with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | e <;> rw [e] <;>
      first | trivial
  bnd t ht := by
    rcases thWw_tcb ht with rfl | rfl | rfl
    · exact Or.inl mem_vcpu_idT
    · exact Or.inl mem_vcpu_rT
    · exact Or.inr ⟨by rw [mem_vcpu_gT]; exact Set.mem_singleton _, by rw [mem_vcpu_gT, mem_vTcb]⟩
  back v hv := by
    rw [Set.mem_singleton_iff] at hv; subst hv
    exact Or.inr ⟨by rw [mem_vTcb]; exact thWw_gT, by rw [mem_vTcb, mem_vcpu_gT]⟩
  nz v hv := by
    rw [Set.mem_singleton_iff] at hv; subst hv; decide

/-- A boot object is no VCPU. -/
theorem finit_not_vcpu {p : ObjRef} {vs : VcpuState} (h : fInitKheap p = some (.archObj (.vcpu vs))) : False := by
  unfold fInitKheap at h
  simp only [Function.update_apply] at h
  split_ifs at h
  · rw [initKheap_pd] at h; cases h
  · rw [initKheap_pdpt] at h; cases h
  · rw [initKheap_pml4] at h; cases h
  · rw [initKheap_idleS] at h; cases h
  · rw [initKheap_idleT] at h; cases h
  · cases h

theorem σw_vcpu_at {p : ObjRef} {vs : VcpuState} (h : σw.kheap p = some (.archObj (.vcpu vs))) :
    p = vB.bv ∧ vs = vcpuW := by
  rw [σw_kheap] at h
  rcases kh_some h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨e1, e⟩ | h'
  · cases e
  · cases e
  · cases e
  · cases e
  · cases e; exact ⟨e1, rfl⟩
  · exact (finit_not_vcpu h').elim

theorem σw_vB : σw.kheap vB.bv = some (.archObj (.vcpu vcpuW)) := by rw [σw_kheap]; exact kh_vB

theorem w_vo : VOnly {vB} σw := fun _ _ h => Or.inl ⟨vB, Set.mem_singleton _, (σw_vcpu_at h).1⟩

theorem w_vr (hk : virtKind = .vmx ∨ virtKind = .svm) : VRel {vB} σw (wL.mem ww) := by
  intro v hv vs h
  rw [Set.mem_singleton_iff] at hv; subst hv
  rw [(σw_vcpu_at h).2]
  unfold VcpuRel
  rcases hk with e | e <;> rw [e]
  exacts [vrelVmx_w, vrelSvm_w]

theorem w_rngOne : VirtRngOne.RngOne (wL.mem ww) Gw := by
  intro y hy y' hy' k k' hb _
  have e : y = y' := by
    rcases flatw hy with ⟨rfl, ey⟩ | ⟨rfl, ey⟩ | ⟨rfl, ey⟩ | ⟨rfl, ey⟩ | ⟨rfl, ey⟩ | ⟨rfl, ey⟩ | ⟨rfl, ey⟩ <;>
    rcases flatw hy' with ⟨rfl, ey'⟩ | ⟨rfl, ey'⟩ | ⟨rfl, ey'⟩ | ⟨rfl, ey'⟩ | ⟨rfl, ey'⟩ | ⟨rfl, ey'⟩ | ⟨rfl, ey'⟩ <;>
    first
      | rfl
      | (exfalso; rw [ey] at k hb; rw [ey'] at k' hb
         first
           | exact absurd k.2.1 (by decide)
           | exact absurd k'.2.1 (by decide)
           | exact absurd (k.1.symm.trans physF_sctlC) (by decide)
           | exact absurd (k'.1.symm.trans physF_sctlC) (by decide)
           | (simp only [base_cnC, base_thC, base_scC, base_gthC, base_vcC] at hb; omega))
  subst e
  obtain ⟨ch, hch, h⟩ := List.mem_flatten.1 hy
  exact ⟨ch, hch, h, h⟩

theorem w_rvm : RunVmB (L := wL) thWw ww := by
  intro t ht h
  rcases st_ww t (thT_thWw t ht) with ⟨-, e⟩ | ⟨-, e⟩ | ⟨rfl, -⟩
  · rw [e] at h; exact absurd h (by decide)
  · rw [e] at h; exact absurd h (by decide)
  · rw [mem_vcpu_gT]; decide

theorem w_jvm : JVm (L := wL) {vB} Hww ww σw where
  spec v hv := by
    rw [Set.mem_singleton_iff] at hv; subst hv; exact ⟨_, σw_vB⟩
  heap v hv := by
    rw [Set.mem_singleton_iff] at hv; subst hv; exact Hww_vB
  ks v hv := by
    rw [Set.mem_singleton_iff] at hv; subst hv
    right; rw [ksb_ww, fkb_val, vB_val]; omega
  sep v hv o ko h hne := by
    rw [Set.mem_singleton_iff] at hv; subst hv
    unfold VcpuApart
    rw [vB_val]
    rcases obj_ext h with ⟨e, -⟩ | h1 | ⟨-, h1⟩
    · exact absurd e hne
    · left; omega
    · left; omega

theorem w_vl : VList wst {vB} thWw ww where
  lst := by
    refine ⟨[vB], List.nodup_singleton _, fun w => by simp, mem_vHead, ?_⟩
    exact ⟨by decide, mem_vPrev, mem_vNext, trivial⟩
  hd := by
    have hv := vHead_val
    refine ⟨by show _ % 8 = 0; rw [hv], ?_, ?_⟩
    · rintro (⟨y, hy, e | e⟩ | ⟨t, ht, e⟩ | ⟨v, hvv, e⟩)
      · have h := (slot_natw hy 0 (by omega)).1
        rw [← e, hv] at h
        unfold SlotNatw SlotNat at h; omega
      · obtain ⟨h, h32⟩ := slot_natw hy 8 (by omega)
        have e8 : (wordOf y 8#u64).val = y.val + 8 := by
          have hb : y.val + 8 < 2 ^ 64 := by
            unfold SlotNatw SlotNat at h; omega
          unfold wordOf
          exact wa_val (a := y) (b := 8#u64) hb
        rw [← e, hv] at e8
        omega
      · have ht' : t.val + 3664 < 2 ^ 64 ∧ t.val + 3664 ≠ 18446744071562133584 := by
          rcases thWw_tcb ht with rfl | rfl | rfl
          · rw [idT_val]; omega
          · rw [rT_val]; omega
          · rw [gT_val]; omega
        have h := tVcpuA_val_w ht'.1
        rw [← e, hv] at h
        exact ht'.2 h.symm
      · rw [Set.mem_singleton_iff] at hvv; subst hvv
        have h := vTcbA_vB
        rw [← e, hv] at h; omega
    · rintro ⟨t, ht, e⟩
      have h : (P1.stA t).val ≠ 18446744071562133584 := by
        have k : ∀ u : U64, u.val + 3328 < 2 ^ 64 → (P1.stA u).val = u.val + 3328 := fun u hu => by
          rw [P1.stA_eq]; exact wa_val (a := u) (b := 3328#u64) hu
        rcases thWw_tcb ht with rfl | rfl | rfl
        · rw [k _ (by rw [idT_val]; omega), idT_val]; omega
        · rw [k _ (by rw [rT_val]; omega), rT_val]; omega
        · rw [k _ (by rw [gT_val]; omega), gT_val]; omega
      exact h (by rw [← e, hv])

theorem w_vbind : VBind {vB} σw (wL.mem ww) := by
  intro v hv
  rw [Set.mem_singleton_iff] at hv; subst hv
  exact ⟨vcpuW, σw_vB, Or.inr ⟨gT, by decide, rfl, mem_vTcb⟩⟩

theorem w_vcap : VirtVCapped.VCappedM {vB} thWw (wL.mem ww) := by
  intro v hv
  rw [Set.mem_singleton_iff] at hv; subst hv
  exact ⟨rC5, isSlot_rC5, capV_rC5⟩

theorem w_tcap : TCappedM {vB} thWw (wL.mem ww) := by
  intro v hv _
  rw [Set.mem_singleton_iff] at hv; subst hv
  exact ⟨rC4, isSlot_rC4, by rw [capV_rC4, mem_vTcb]⟩

/-- **`VcpuCore {vB}` at the witness** ([P] the backend). -/
theorem vcpuCore_ww (hk : virtKind = .vmx ∨ virtKind = .svm) : VcpuCore (L := wL) {vB} Zw Hww ww σw :=
  ⟨w_extv, w_vo, w_vr hk, w_rngOne, w_rvm, w_jvm, w_vl, w_vbind, w_vcap, w_tcap⟩

/-! ## No guest tables -/

theorem σw_noGuest : NoGuestTag σw := by
  rintro e ⟨hi, p, f, lo, h, -⟩
  simp [σw, σ1, fInitASt, initASt, initArchState] at h

theorem σw_noEpt (r : ObjRef) (l : Nat) (es) : σw.kheap r ≠ some (.archObj (.ept l es)) := by
  intro h
  rw [σw_kheap] at h
  rcases kh_some h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | h'
  · cases e
  · cases e
  · cases e
  · cases e
  · cases e
  · unfold fInitKheap at h'
    simp only [Function.update_apply] at h'
    split_ifs at h'
    · rw [initKheap_pd] at h'; cases h'
    · rw [initKheap_pdpt] at h'; cases h'
    · rw [initKheap_pml4] at h'; cases h'
    · rw [initKheap_idleS] at h'; cases h'
    · rw [initKheap_idleT] at h'; cases h'
    · cases h'

theorem w_jextEpt : JExtEpt (L := wL) ∅ thWw ww := by
  have k : ∀ y, IsSlot thWw y → (∀ p l m a v, capV (wL.mem ww) y ≠ .Ept p l m a v) ∧
      (∀ p sz r d a v, capV (wL.mem ww) y ≠ .Frame p sz r d true true a v) := by
    intro y hy
    rcases slotw_cases hy with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | e <;> rw [e] <;>
      exact ⟨fun _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ h => (by cases h)⟩
  refine ⟨fun y hy => ?_, ⟨fun y hy p l a v h => ((k y hy).1 _ _ _ _ _ h).elim,
    fun y hy p sz r d a v h => ((k y hy).2 _ _ _ _ _ _ h).elim⟩, fun y hy p l a v h => ((k y hy).1 _ _ _ _ _ h).elim⟩
  cases hc : capV (wL.mem ww) y with
  | Ept p l m a v => exact ((k y hy).1 _ _ _ _ _ hc).elim
  | _ => trivial

/-- **`EptCore ∅` at the witness.** -/
theorem eptCore_ww (XL : U64 → Nat) : EptCore (L := wL) ∅ XL thWw ww σw := by
  refine eptCore_empty σw_noEpt σw_noGuest w_jextEpt (fun t ht => ?_) (fun hi hi' p h _ => ?_)
  · have h : cslotAddr (t.bv, tcbCnodeIndex 5) = slotOf t 5 := by
      rcases thWw_tcb ht with rfl | rfl | rfl <;> decide
    have hs : IsSlot thWw (slotOf t 5) := ⟨t, 5, Or.inr ⟨ht, by decide⟩, rfl⟩
    rw [h]
    have hv : (slotOf t 5).val = 18446744071562072064 + 160 ∨ (slotOf t 5).val = 18446744071562100736 + 160 ∨
        (slotOf t 5).val = 18446744071562113024 + 160 := by
      rcases thWw_tcb ht with rfl | rfl | rfl
      · exact Or.inl (slotOf_idT 5 (by omega))
      · exact Or.inr (Or.inl (slotOf_rT 5 (by omega)))
      · exact Or.inr (Or.inr (slotOf_gT 5 (by omega)))
    exact capVw_val hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · simp [σw, σ1, fInitASt, initASt, initArchState] at h

/-! ## The witness architecture and `VEAnyX` -/

/-- The witness architecture: `warI1` (one IOAPIC of 24 pins, as the spec state's), returning the platform's
virtualization code and the platform's VMX capability words (`vcpuCapability`, so `CapAgree` holds). -/
def warV : machine.Arch Fl4Spec.MachineState :=
  { warI1 with
    virtualization := fun _ => ok ⟨BitVec.ofNat 64 virtKind.code⟩
    vcpu_capability := fun _ g => ok ⟨vcpuCapability g.bv⟩ }

theorem warV_virt (a : Fl4Spec.MachineState) : ∀ i, warV.virtualization a = ok i → i.val = virtKind.code := by
  intro i h
  have e := ok_inj h
  subst e
  show (BitVec.ofNat 64 virtKind.code).toNat = _
  rw [BitVec.toNat_ofNat]
  cases virtKind <;> decide

/-- `JAtZB` at the witness architecture (`kern` reads only `tdx_active` / `dma_ram`; `utc` names no field). -/
theorem jAtZB_wv (a : MachineState) :
    JAtZB (L := wL) warV wAR Zw Hww Csw C1 (fun _ => []) Dw ww a σw :=
  { jAtZB_ww a with kern := { (jAtZB_ww a).kern with }, utc := fun sl p sb fi dev hs h hd => { (jAtZB_ww a).utc sl p sb fi dev hs h hd with } }

/-- **The VM-epoch state with guest tables at the witness** ([P] the backend). -/
theorem vmEptState_ww (hk : virtKind = .vmx ∨ virtKind = .svm) (a : MachineState) :
    VmEptState (L := wL) warV {vB} ∅ (fun _ => 0) wAR Zw Hww Csw C1 (fun _ => []) Dw ww a σw :=
  ⟨⟨jAtZB_wv a, vcpuCore_ww hk⟩, eptCore_ww _⟩

/-- **`VEAnyX` at the witness** ([P] the backend). -/
theorem veAnyX_ww (hk : virtKind = .vmx ∨ virtKind = .svm) (a : MachineState) :
    VEAnyX (L := wL) warV wAR ww a σw :=
  haveI := Zw_vx
  (vmEptState_ww hk a).anyX warV

end

end Fl4Proofs.P3.JBootQ.VWit
