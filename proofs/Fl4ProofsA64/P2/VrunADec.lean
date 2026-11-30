/-
# P2 (AArch64 vcpu run, line P2-A64V gen 2): the `ARMVCPURun` entry's decline half under rules 7 and 8

For `localvm.handle_arm_vcpu_run_local` (fl4-sync's `local_arm_vcpu_run`: the VCPU cap slot locked by
`lookup_slot_locked`, then `vm_locks(vc)` = the VCPU `vc` and the current thread's bound notification `n`) over
`OwnMapV.ownV`, the read set `VxRS` (`P2/VexitAPre.lean`) and the decline set `VrDS` (`syscall_prefix`'s
`FAULT_IP` of the current thread and `update_timestamp`'s two node words):

* `VrPre`: `VBase` (shared with the exit), plus `ctub` [P] (the caller has no bound VCPU: fl4-kernel
  `entry.rs` sends every entry of a thread with `bound ≠ 0` to the serial gate), `lks` [P] (the cap slot is a
  capability slot, locked), `lkv` [P] (`vc`'s lock), `ng` [P] (`n` is the caller's `BOUND_NTFN`), `nb` [J] (a
  bound notification's `BOUND_TCB` is its thread), `vcK` [J] (a VCPU cap names a VCPU of the layout), `gbind` [J]
  (a VCPU's bound guest is a TCB whose `VCPU` is that VCPU), `vfit` / `ntw` [J] (a VCPU's 4 KiB do not wrap; a
  notification's `TAIL_STATE` is a word of its region);
* **`vra_rd0`**: `YRd0 (VxRS K Locks s) vc n slot s`; **`vra_rdMid`**: what `vrunA_dec_gs`'s `hmid` asks, after
  `syscall_prefix`;
* **`vra_dec_alt`**: `PathObl.dec_alt` for the entry (the alternative declines, and its run is the same on
  `guard True VrDS` and on `mguard` for `ownV`'s `StepOK`), from `vrunA_dec_gs` and `interp_agr`;
  `vra_read_own`, `vra_write_own`, `vra_aligned`.

The accepted half (`acc`, accepted `move`, `ReadOnce` of accepted runs, `LocalPath`) is out of gen 2's scope until
the `remote_tcb_stall` fix (`arch/aarch64/vcpu.rs:840`) is extracted. Premises: the fields above; `VxLay` [J],
`RegionOKV` / `UserOKV` [J], `MasksWr` [P], `P0.ArchTotal` as hypotheses.
-/
import Fl4ProofsA64.P2.VrunAWalk
import Fl4ProofsA64.P2.VexitAObl
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout own region InW fld RegionOK GateField TimerField GField tcbOwner
  slotOwner ntfnOwner TcbSlot)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV InVcpu Special GuestW GuestOff VcpuGate
  rpermV_of_own wpermV_of_own stepOKV_of_stepOK)

noncomputable section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- What a declined `ARMVCPURun` writes: the caller's `FAULT_IP` and the two timestamp words. -/
def VrDS (s : S) (x : U64) : Prop :=
  x = regA (L.curW s) layout.reg.FAULT_IP ∨ VmDS (st := st) s x

variable (st) in
/-- **The `ARMVCPURun` entry's facts** (module docstring). -/
structure VrPre (K : KLayoutV) (T Cs Ω : Set U64) (H : Heap) (Sg Rp Scs Nt : Set U64) (Z : U64 → Nat)
    (Ac : Set U64) (Locks : S → U64 → Prop) (vc n slot : U64) (s : S) : Prop
    extends VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s where
  /-- [P] fl4-kernel `entry.rs` routes an entry whose current thread has a bound VCPU to the serial gate. -/
  ctub : K.vcpuOf (L.curW s) = 0#u64
  /-- [P] `vcpu_cap_locked`: the cap slot is a capability slot, its lock held. -/
  lks : slot ∈ K.slots ∧ Locks s slot
  /-- [P] `vm_locks(vc)` holds `vc`'s lock. -/
  lkv : vc ≠ 0#u64 → Locks s vc
  /-- [P] `vm_locks(vc)`'s notification is the caller's `BOUND_NTFN`. -/
  ng : n = L.mem s (core.num.U64.wrapping_add (L.curW s) 3368#u64)
  /-- [J] a bound notification is a notification of the layout whose `BOUND_TCB` is its thread. -/
  nb : n ≠ 0#u64 → K.heap n = some .ntfn ∧ L.mem s (fld n 24#u64) = L.curW s
  /-- [J] a VCPU cap names a VCPU of the layout. -/
  vcK : vc ≠ 0#u64 → vc ∈ K.vcpus
  /-- [J] a VCPU's bound guest is a TCB whose `VCPU` is that VCPU (`TCBSetVCPU` / `vcpu::bind` set both). -/
  gbind : vc ≠ 0#u64 → L.mem s vc ≠ 0#u64 → K.heap (L.mem s vc) = some .tcb ∧ K.vcpuOf (L.mem s vc) = vc
  /-- [J] a VCPU's 4 KiB do not wrap. -/
  vfit : vc ≠ 0#u64 → vc.val + 4096 ≤ 2 ^ 64
  /-- [J] a notification's `TAIL_STATE` is an aligned word of its region (P1's typed heap). -/
  ntw : n ≠ 0#u64 → Aligned (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE) ∧
    region K.toKLayout (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE) = .ntfn n ∧
    (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE).val - n.val = 8

variable {A : Type} {ar : machine.Arch A}
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {vc n slot : U64} {s : S}

theorem vtcb_self (vc : U64) : core.num.U64.wrapping_add vc vcpu.TCB = vc :=
  UScalar.eq_of_val_eq (by
    simp only [core.num.U64.wrapping_add_val_eq, Fl4ProofsA64.P0.Consts.vcpu.TCB.val_eq, U64.size_def,
      U64.numBits]; scalar_tac)

section rd
variable (hK : RegionOKV K) (P : VrPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc n slot s)
include hK P

/-- A register word of the (unbound) caller: aligned, in its region, not special, its home core's. -/
theorem VrPre.regOwn {r : U64} (hr : r.val < 37) (m : U64 → U64) :
    Aligned (regA (L.curW s) r) ∧ region K.toKLayout (regA (L.curW s) r) = .tcb (L.curW s) ∧
      (regA (L.curW s) r).val - (L.curW s).val = 256 + 8 * r.val ∧ ¬ Special K (regA (L.curW s) r) ∧
      own K.toKLayout m (regA (L.curW s) r) = .core (m (affA (L.curW s))) := by
  have B := P.toVBase
  have ht := P.hT _ B.cT
  have hta := P.lay.base.tcbA _ ht
  obtain ⟨o, ho, e⟩ := regA_eq hta (r := r) (by omega)
  rw [e]
  change Aligned (fld (L.curW s) o) ∧ region K.toKLayout (fld (L.curW s) o) = .tcb (L.curW s) ∧
      (fld (L.curW s) o).val - (L.curW s).val = 256 + 8 * r.val ∧ ¬ Special K (fld (L.curW s) o) ∧
      own K.toKLayout m (fld (L.curW s) o) = .core (m (affA (L.curW s)))
  have h2 : o.val < 4096 := by omega
  have hr' : region K.toKLayout (fld (L.curW s) o) = .tcb (L.curW s) := P.lay.base.tcbw _ ht o (by omega) h2
  have hv : (fld (L.curW s) o).val - (L.curW s).val = o.val := by
    unfold fld; rw [tcb_wadd_val hta h2]; omega
  refine ⟨field_aligned hta h2 (by omega), hr', by rw [← ho]; exact hv, ?_, ?_⟩
  · rintro (⟨v, hv'⟩ | ⟨t', hr2, hvc, -⟩)
    · rw [hK.none v _ hv'] at hr'; cases hr'
    · rw [hr'] at hr2; cases hr2; exact hvc P.ctub
  · rw [B.ownTcb hK ht (by omega) h2]
    have hg : ¬ GateField o.val := by unfold GateField; omega
    have htm : ¬ TimerField o.val := by unfold TimerField; omega
    have hG : ¬ GField o.val := by unfold GField; omega
    simp only [tcbOwner, if_neg hg, if_neg htm, if_neg hG]
    rfl

/-- A register of the (unbound) caller. -/
theorem VrPre.rdReg {r : U64} (hr : r.val < 37) : VxRS (st := st) K Locks s (regA (L.curW s) r) := by
  obtain ⟨ha, hr', -, hs, ho⟩ := P.regOwn hK hr (L.mem s)
  refine P.toVBase.rdOwn hK ha (P.toVBase.notUser hK (by rw [hr']; simp)) hs (Or.inl ?_)
  show HeldBy (L.cpu s) (Locks s) (own K.toKLayout (L.mem s) _)
  rw [ho]; exact P.curAff

/-- A word of the VCPU `vc` other than its binding word (`lock vc`, held). -/
theorem VrPre.rdVc (hv0 : vc ≠ 0#u64) {o : U64} (ho : 0 < o.val) (ho' : o.val < 4096) (h8 : o.val % 8 = 0) :
    VxRS (st := st) K Locks s (core.num.U64.wrapping_add vc o) := by
  have hvK := P.vcK hv0
  have hf := P.vfit hv0
  have hval : (core.num.U64.wrapping_add vc o).val = vc.val + o.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have hin : InVcpu K vc (core.num.U64.wrapping_add vc o) := ⟨hvK, by unfold InW; omega⟩
  have hA := P.lay.vA vc hvK
  refine ⟨by unfold Aligned at *; omega, P.lay.vuser _ _ hin, Or.inl ?_⟩
  show HeldBy (L.cpu s) (Locks s) (ownV K (L.mem s) _)
  rw [OwnMapV.ownV_data hK hin (by unfold VcpuGate; omega)]
  exact P.lkv hv0

/-- A word among the first 16 bytes of a capability slot that is locked or a TCB's own slot. -/
theorem VrPre.rdSlot {p b : U64} (hp : p ∈ K.slots) (hl : Locks s p ∨ TcbSlot K.toKLayout p) (hb : InW p 16 b)
    (ha : Aligned b) : VxRS (st := st) K Locks s b := by
  have B := P.toVBase
  have hr := P.lay.base.slotw p hp b ⟨hb.1, by have := hb.2; omega⟩
  refine B.rdOwn hK ha (B.notUser hK (by rw [hr]; simp))
    (B.nsp hK (by rw [hr]; simp) (fun t e => by rw [hr] at e; cases e)) ?_
  have ho : ¬ 16 ≤ b.val - p.val := by have := hb.1; have := hb.2; omega
  rcases hl with hl | hts
  · have : own K.toKLayout (L.mem s) b = .lock p ∨ own K.toKLayout (L.mem s) b = .gate := by
      simp only [own, hr, slotOwner, if_neg ho]
      split_ifs <;> simp
    rcases this with e | e
    · left; show HeldBy (L.cpu s) (Locks s) (own K.toKLayout (L.mem s) b); rw [e]; exact hl
    · right; exact e
  · right
    show own K.toKLayout (L.mem s) b = .gate
    simp only [own, hr, slotOwner, if_neg ho, if_pos hts]

theorem VrPre.slotPair {p : U64} (hp : p ∈ K.slots) (hl : Locks s p ∨ TcbSlot K.toKLayout p) :
    VxRS (st := st) K Locks s p ∧ VxRS (st := st) K Locks s (core.num.U64.wrapping_add p 8#u64) := by
  have h8 := P.lay.base.slot8 p hp
  have hf := P.lay.base.slotf p hp
  have hv : (core.num.U64.wrapping_add p 8#u64).val = p.val + 8 := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  exact ⟨P.rdSlot hK hp hl ⟨le_refl _, by omega⟩ h8,
    P.rdSlot hK hp hl ⟨by omega, by omega⟩ (by unfold Aligned at *; omega)⟩

/-- **The `ARMVCPURun` entry's checks read only `VxRS` words.** -/
theorem vra_rd0 : YRd0 (st := st) (VxRS (st := st) K Locks s) vc n slot s := by
  have B := P.toVBase
  have ht := P.hT _ B.cT
  have haff := P.curAff
  have hcur : L.cscW s ∈ Scs := P.bxi.2.2.1.2.2.cur
  refine
    { nd := fun o ho h8 => B.rdNode hK o ho h8
      ks := fun o ho h8 => B.rdKs hK ho h8
      mi := P.rdReg hK (by simp)
      x2 := P.rdReg hK (by simp)
      x3 := P.rdReg hK (by simp)
      nip := P.rdReg hK (by simp)
      fl := B.rdHome hK (off := 3456#u64) ht haff (by simp) (by simp) (by simp)
        (by simp [GateField]) (by simp [TimerField]) (by simp [GField]) (by simp [OwnMapV.FpOff])
      bn := B.rdGate hK (off := 3368#u64) ht (by simp) (by simp) (by simp) (by simp [GateField])
      sta := B.rdHome hK (off := layout.tcb.STATE) ht haff (by simp) (by simp) (by simp)
        (by simp [GateField]) (by simp [TimerField]) (by simp [GField]) (by simp [OwnMapV.FpOff])
      aff := B.rdGate hK (off := 3520#u64) ht (by simp) (by simp) (by simp) (by simp [GateField])
      yt := B.rdHome hK (off := 3472#u64) ht haff (by simp) (by simp) (by simp)
        (by simp [GateField]) (by simp [TimerField]) (by simp [GField]) (by simp [OwnMapV.FpOff])
      sc := B.rdGate hK (off := 3464#u64) ht (by simp) (by simp) (by simp) (by simp [GateField])
      dom := B.rdGate hK (off := 3432#u64) ht (by simp) (by simp) (by simp) (by simp [GateField])
      inq := B.rdHome hK (off := 3592#u64) ht haff (by simp) (by simp) (by simp)
        (by simp [GateField]) (by simp [TimerField]) (by simp [GField]) (by simp [OwnMapV.FpOff])
      vb := B.rdGate hK (off := 3664#u64) ht (by simp) (by simp) (by simp) (by simp [GateField])
      smax := fun hne => by
        obtain ⟨h1, h2⟩ := B.boundSc hK B.cT haff hne
        exact B.rdMax hK h1 h2
      scc := fun hne => B.rdCore hK (B.boundSc hK B.cT haff hne).1
      ccore := B.rdCore hK hcur
      sl := P.slotPair hK P.lks.1 (Or.inl P.lks.2)
      ntq := fun hn => ?_
      vt := fun h0 => by
        rw [vtcb_self]
        have hv := P.vcK h0
        exact ⟨P.lay.vA vc hv, P.lay.vuser vc vc (OwnMapV.vtcb_in hv), OwnMapV.rpermV_vtcb hK hv⟩
      gst := fun h0 hg0 => ?_
      rc := fun h0 => P.rdVc hK h0 (by simp) (by simp) (by simp)
      oc := fun h0 => P.rdVc hK h0 (by simp) (by simp) (by simp) }
  · obtain ⟨ha, hr, hv⟩ := P.ntw hn
    obtain ⟨hnK, hbt⟩ := P.nb hn
    refine B.rdOwn hK ha (B.notUser hK (by rw [hr]; simp))
      (B.nsp hK (by rw [hr]; simp) (fun t e => by rw [hr] at e; cases e)) (Or.inl ?_)
    show HeldBy (L.cpu s) (Locks s) (own K.toKLayout (L.mem s) _)
    simp only [own, hr, hv, ntfnOwner, hbt, ht]
    exact haff
  · rw [vtcb_self] at hg0 ⊢
    obtain ⟨hgt, hgv⟩ := P.gbind h0 hg0
    have hgta := P.lay.base.tcbA _ hgt
    have es : stA (L.mem s vc) = fld (L.mem s vc) OwnMap.oSTATE := by
      unfold stA fld
      congr 1
      exact UScalar.eq_of_val_eq (by rw [OwnMap.oSTATE_val]; simp)
    have hrs := P.lay.base.tcbw _ hgt OwnMap.oSTATE (by rw [OwnMap.oSTATE_val]; omega)
      (by rw [OwnMap.oSTATE_val]; omega)
    rw [es]
    refine ⟨⟨field_aligned hgta (K := OwnMap.oSTATE) (by simp [OwnMap.oSTATE_val])
      (by simp [OwnMap.oSTATE_val]), B.notUser hK (by simp [hrs]), Or.inr ?_⟩,
      B.rdGate hK (off := 3664#u64) hgt (by simp) (by simp) (by simp) (by simp [GateField])⟩
    show ownV K (L.mem s) (fld (L.mem s vc) OwnMap.oSTATE) = .gate
    exact OwnMapV.ownV_gstate hK hgt (by rw [hgv]; exact h0)

/-- **After `syscall_prefix`, the entry's reads are in `VxRS`** (`vrunA_dec_gs`'s `hmid`). -/
theorem vra_mid (hA : P0.ArchTotal ar) {a a1 : A} {X1 : S}
    (ep : localvm.syscall_prefix st ar s a (L.curW s) = ok (X1, a1)) :
    L.cpu X1 = L.cpu s ∧ XRd1 (st := st) (VxRS (st := st) K Locks s) (L.cscW s) X1 ∧
      VxRS (st := st) K Locks s (core.num.U64.wrapping_add (L.curW s) 3512#u64) ∧
      ∀ sl, obj.Tcb.slot (L.curW s) layout.tcb.SLOT_BUFFER = ok sl →
        VxRS (st := st) K Locks s sl ∧ VxRS (st := st) K Locks s (core.num.U64.wrapping_add sl 8#u64) := by
  have B := P.toVBase
  have htT := B.cT
  have ht := P.hT _ htT
  have hta := P.lay.base.tcbA _ ht
  have hN := B.np
  obtain ⟨⟨Q, Rq, hSQ⟩, -⟩ := P.bxi
  have hTp : TcbPlaced T := hSQ.tcbs
  unfold localvm.syscall_prefix at ep
  obtain ⟨nx, -, ep⟩ := bind_eq_ok ep
  obtain ⟨i, -, ep⟩ := bind_eq_ok ep
  obtain ⟨s1, es1, eu⟩ := bind_eq_ok ep
  obtain ⟨-, hW, -⟩ := lvr_prefix ar hTp hN (eq_of_spec_fd (sched.cur_thread.spec s)) htT es1 eu hA
  have r528 : region K.toKLayout (core.num.U64.wrapping_add (L.curW s) 528#u64) = .tcb (L.curW s) :=
    P.lay.base.tcbw _ ht 528#u64 (by simp) (by simp)
  have hk : XKeep (st := st) (K := K) s X1 := by
    refine ⟨hW.1, hW.2.1, fun b ha hr1 hr2 => hW.mem_eq ha ?_, fun o ho h8 h1 h2 => hW.mem_eq
      (nodeAt_aligned hN ho h8) ?_, fun off h1 h2 h8 => hW.mem_eq (field_aligned hta h2 h8) ?_⟩
    · rintro (e | e | e)
      · exact hr2 (by rw [e]; exact r528)
      · exact hr1 (by rw [e]; exact B.nodeReg _ (by simp [layout.node.CUR_TIME]))
      · exact hr1 (by rw [e]; exact B.nodeReg _ (by simp [layout.node.CONSUMED]))
    · rintro (e | e | e)
      · exact OwnMap.Region.noConfusion
          (r528.symm.trans ((congrArg (region K.toKLayout) e).symm.trans (B.nodeReg o ho)))
      · have e' := congrArg UScalar.val e
        unfold ctA at e'
        rw [nodeAt_val hN ho, nodeAt_val hN (by simp [layout.node.CUR_TIME])] at e'
        omega
      · have e' := congrArg UScalar.val e
        unfold cnA at e'
        rw [nodeAt_val hN ho, nodeAt_val hN (by simp [layout.node.CONSUMED])] at e'
        omega
    · have hro : region K.toKLayout (fld (L.curW s) off) = .tcb (L.curW s) :=
        P.lay.base.tcbw _ ht off (by omega) h2
      rintro (e | e | e)
      · have h528 : (core.num.U64.wrapping_add (L.curW s) 528#u64).val = (L.curW s).val + 528 := by
          rw [tcb_wadd_val hta (by simp)]; simp
        have e' : (core.num.U64.wrapping_add (L.curW s) off).val =
            (core.num.U64.wrapping_add (L.curW s) 528#u64).val := congrArg UScalar.val e
        rw [tcb_wadd_val hta h2, h528] at e'
        omega
      · have h1 := B.nodeReg layout.node.CUR_TIME (by simp [layout.node.CUR_TIME])
        exact OwnMap.Region.noConfusion (hro.symm.trans ((congrArg (region K.toKLayout) e).trans h1))
      · have h1 := B.nodeReg layout.node.CONSUMED (by simp [layout.node.CONSUMED])
        exact OwnMap.Region.noConfusion (hro.symm.trans ((congrArg (region K.toKLayout) e).trans h1))
  refine ⟨hW.2.1, vxa_rd1K hK B hk,
    B.rdGate hK (off := 3512#u64) ht (by simp) (by simp) (by simp) (by simp [GateField]), fun sl hsl => ?_⟩
  obtain ⟨hs, hts⟩ := P.lay.base.tslot _ ht _ sl hsl (by simp)
  exact P.slotPair hK hs (Or.inr hts)

end rd

/-! ## The decline half -/

theorem vra_eq (m : machine.Store S) (x : S) (a : A) (number : Std.I64) (slot : obj.Slot) (vc n : U64) (hw_ok : Bool) :
    vrunBodyG m ar x a number slot vc n hw_ok = interp m ar (R.vrunBodyG number slot vc n hw_ok) x a :=
  congrFun (congrFun (vrun_isProg S number slot vc n hw_ok A ar m) x) a

theorem vra_ds (hK : RegionOKV K) (P : VrPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc n slot s) {x : U64}
    (hx : VrDS (st := st) s x) :
    Aligned x ∧ ¬ OwnMap.DecW K.toKLayout x ∧ WPerm (ownV K) (L.cpu s) (Locks s) (L.mem s) x := by
  have B := P.toVBase
  rcases hx with rfl | hx
  · obtain ⟨ha, hr, hv, hs, ho⟩ := P.regOwn hK (r := layout.reg.FAULT_IP) (by simp) (L.mem s)
    have h34 : (layout.reg.FAULT_IP).val = 34 := by simp
    refine ⟨ha, OwnMap.nondec_of_region hK.base (Or.inl ⟨_, hr, by omega, by omega, by omega, by omega, by omega⟩),
      wpermV_of_own hs ?_⟩
    show HeldBy (L.cpu s) (Locks s) (own K.toKLayout (L.mem s) _)
    rw [ho]; exact P.curAff
  · have k : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Aligned (L.nodeAt s (L.cpu s) o) ∧
        ¬ OwnMap.DecW K.toKLayout (L.nodeAt s (L.cpu s) o) ∧
        WPerm (ownV K) (L.cpu s) (Locks s) (L.mem s) (L.nodeAt s (L.cpu s) o) := by
      intro o ho h8
      have hr := B.nodeReg o ho
      refine ⟨nodeAt_aligned B.np ho h8, OwnMap.nondec_of_region hK.base (Or.inr (Or.inl ⟨_, hr⟩)),
        wpermV_of_own (B.nsp hK (by rw [hr]; simp) (fun t e => by rw [hr] at e; cases e)) ?_⟩
      show HeldBy (L.cpu s) (Locks s) (own K.toKLayout (L.mem s) _)
      simp only [own, hr]; rfl
    rcases hx with rfl | rfl
    · exact k _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
    · exact k _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])

theorem vra_read_own : ∀ s x, VrPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc n slot s →
    VxRS (st := st) K Locks s x → x ∉ K.user → RPerm (ownV K) (L.cpu s) (Locks s) (L.mem s) x :=
  fun _ _ _ h _ => h.2.2

theorem vra_write_own (hK : RegionOKV K) : ∀ s x, VrPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc n slot s →
    (VxWS (st := st) K Locks s x ∨ VrDS (st := st) s x) → x ∉ K.user →
    WPerm (ownV K) (L.cpu s) (Locks s) (L.mem s) x := by
  rintro s x P (h | h) hu
  · exact h.2.resolve_left hu
  · exact (vra_ds hK P h).2.2

theorem vra_aligned (hK : RegionOKV K) : ∀ s x, VrPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc n slot s →
    (VxWS (st := st) K Locks s x ∨ VrDS (st := st) s x) → Aligned x := by
  rintro s x P (h | h)
  · exact h.1
  · exact (vra_ds hK P h).1

/-- **`PathObl.dec_alt` for the `ARMVCPURun` entry.** -/
theorem vra_dec_alt (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K)
    (m0 : U64 → U64) (number : Std.I64) (hw_ok : Bool) :
    ∀ s a r, VrPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc n slot s →
      localvm.handle_arm_vcpu_run_local st ar s a number slot vc n hw_ok = ok r → ¬ (r.1 = true) →
      ∀ s' r', Alt st (VxRS (st := st) K Locks s) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user)
          s s' →
        localvm.handle_arm_vcpu_run_local st ar s' a number slot vc n hw_ok = ok r' →
        ¬ (r'.1 = true) ∧
        localvm.handle_arm_vcpu_run_local (guard st (fun _ => True) (VrDS (st := st) s)) ar s' a
          number slot vc n hw_ok = ok r' ∧
        localvm.handle_arm_vcpu_run_local (mguard st (fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout)
          (OwnMap.ko K.toKLayout m0) (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y))) ar s' a
          number slot vc n hw_ok = ok r' := by
  intro s a r P h hr s' r' Al h'
  simp only [vrun_eq_G] at h h' ⊢
  have hz := vrun_noZero number slot vc n hw_ok
  have G : Agr st (VxRS (st := st) K Locks s) s s' := ⟨Al.cpu, Al.ksb, Al.masks, Al.read⟩
  have hg : vrunBodyG (guard st (VxRS (st := st) K Locks s) (VrDS (st := st) s)) ar s a number slot vc n hw_ok =
      ok r :=
    vrunA_dec_gs ar (vra_rd0 hK P) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      (fun X1 a1 ep => vra_mid hK P hA ep) h hr
  rw [vra_eq] at hg
  obtain ⟨hst, hW⟩ := interp_guard _ s a r hg
  obtain ⟨y', hy, -, hW'⟩ := interp_agr hmk (fun _ hq => hq.1) (fun b hq => (vra_ds hK P hq).1) _ hz
    s s' a r G hW hst
  rw [vra_eq] at h'
  have h'' := h'
  rw [hy] at h''
  have er : r' = (r.1, y', r.2.2) := (ok_inj_ff h'').symm
  refine ⟨by rw [er]; exact hr, ?_, ?_⟩
  · rw [vra_eq]
    exact interp_guard_of _ hz s' a r' (Within.mono (fun _ _ => trivial) (fun _ h => h) _ s' a hW') h'
  · rw [vra_eq]
    refine interp_mguard_of (W := VrDS (st := st) s) (fun x b v hb => ?_) _ hz s' a r' hW' h'
    obtain ⟨ha, hd, -⟩ := vra_ds hK P hb
    exact stepOKV_of_stepOK hK (OwnMap.stepOK_nondec hK.base hU.base ha hd)

end

end Fl4ProofsA64.P2.PathObl
