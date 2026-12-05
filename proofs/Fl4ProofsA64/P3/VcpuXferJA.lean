/-
P3 (aarch64, A64-P3 S4 W3): **VCPU state-transfer refinement** (labels 67 `ARMVCPUReadState` /
68 `ARMVCPUWriteState` on `VcpuTopPostA`), re-exporting `VcpuXferBaseA`, `VcpuXferReadJA`,
and `VcpuXferWriteJA`.

No new named premise.
-/
import Fl4ProofsA64.P3.VcpuXferReadJA
import Fl4ProofsA64.P3.VcpuXferWriteJA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Section 4: Labels 67 (`ARMVCPUReadState`) and 68 (`ARMVCPUWriteState`) -/

section decode_xfer
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- Helper: `capability.FrameSize.bits` equals `frameBitsA` and `pageBitsForSize (frameSizeOfA sz)`. -/
private theorem frameSize_bits_eqA (sz : capability.FrameSize) :
    capability.FrameSize.bits sz = ok ⟨BitVec.ofNat 64 (frameBitsA sz)⟩ ∧
    frameBitsA sz = pageBitsForSize (frameSizeOfA sz) ∧
    frameBitsA sz < 64 := by
  cases sz <;>
    exact ⟨by unfold capability.FrameSize.bits frameBitsA; rfl,
           by unfold frameBitsA frameSizeOfA pageBitsForSize; rfl,
           by unfold frameBitsA; decide⟩

/-- Helper: `VcpuXferStateA` preserved across `TS_RESTART` on `L.curW s`. -/
private theorem vcpuXferStateA_of_restartA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb Ub : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {s : S} {a : A} {σ : State Unit} {m : Fl4SpecA64.McState} {vc : U64}
    (C : VcpuDecCtxA (L := L) (ar := ar) AR Z H OS U Ac Pp Tb Ub Lv ia ie s a σ m vc)
    (hCar : CarryA Z (L.mem s) σ)
    (hF : FrameMemRelA Z OS Ub (L.ksb s) (L.mem s) σ.machineState.underlyingMemory)
    (hR : TcbRegsRelA (L.mem s) σ Z.T)
    (hU : UbFootDisjA Z OS Ub)
    {a1 : A} (hAR1 : AR a1 Z.hw)
    {xct : Tcb} (hkct : σ.kheap σ.curThread = some (.tcb xct))
    (hJ1 : JAtZAX (L := L) AR Z (L.wr s (stA (L.curW s)) sched.TS_RESTART) a1
      (stUpdA σ σ.curThread xct .restart) m)
    (hos1 : OSKeep st OS s (L.wr s (stA (L.curW s)) sched.TS_RESTART)) :
    VcpuXferStateA (L := L) AR Z OS Ub m a1 (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (stUpdA σ σ.curThread xct .restart) := by
  have hcurT : L.curW s ∈ Z.T := C.E.j.1.curT (L.cpu s) C.E.j.1.sch.cpuCs
  have hta : TcbAddr (L.curW s) := hU.tcb_al (L.curW s) hcurT
  have hst_al : Aligned (stA (L.curW s)) := by
    rw [stA_eq]; apply aligned_wa (by unfold Aligned; have := hta.align; omega); decide
  have hTr1 : TreeA st OS Z.G.chains Z.G.par (L.wr s (stA (L.curW s)) sched.TS_RESTART) := C.hTr.keepO hos1
  have hcap_os : ∀ y ∈ OS, capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) y = capAtA (L.mem s) y := by
    intro y hy; obtain ⟨h0, h8, -, -⟩ := hos1 y hy; unfold capAtA; rw [h0, h8]
  have hTy : TyKeepA σ (stUpdA σ σ.curThread xct .restart) :=
    TyKeepA.upd hkct (fun _ _ e => by cases e) (fun _ _ => ⟨xct, rfl⟩)
  have hCar1 : CarryA Z (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART))
      (stUpdA σ σ.curThread xct .restart) := by
    refine ⟨hCar.1.of_capsA rfl (fun _ h => h) (fun _ h => h) (fun y hy => Or.inl (hcap_os y (C.hsub y hy))),
      hCar.2.of_keepA hTy.1 hTy.2 fun y hy => ?_⟩
    rw [hcap_os y ((C.hTr.lk.members y).1 hy).1]
    exact CapFinEqA.refl _
  have hV1 : VcpuRelA (L := L) Z OS Ub (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (stUpdA σ σ.curThread xct .restart) := by
    set s2 := L.wr s (stA (L.curW s)) sched.TS_RESTART
    set σ1 := stUpdA σ σ.curThread xct .restart
    have hvc_mem : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
        L.mem s2 (wa v o) = L.mem s (wa v o) := fun v hv o ho ho8 => by
      have hne : stA (L.curW s) ≠ wa v o := by
        rw [stA_eq]; exact (C.hV.place.disj_tcb v hv (L.curW s) hcurT o 3328#u64 ho (by decide)).symm
      exact mem_wr_neA hst_al (aligned_wa (C.hV.place.vc_al hv) o ho8) hne
    have hwa0 : ∀ v : U64, wa v 0#u64 = v := fun v => by
      apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
    have hvc0 : ∀ v ∈ Z.V, L.mem s2 v = L.mem s v := fun v hv => by
      rw [← hwa0 v]; exact hvc_mem v hv 0#u64 (by decide) (by decide)
    have htcb_other : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → o ≠ 3328#u64 →
        L.mem s2 (wa t o) = L.mem s (wa t o) := fun t ht o ho ho8 hne => by
      have hneq : stA (L.curW s) ≠ wa t o := by
        rw [stA_eq]
        exact field_ne hta (hU.tcb_al t ht) (by decide) ho (fun _ e => hne (UScalar.eq_of_val_eq e.symm))
      exact mem_wr_neA hst_al (aligned_wa (C.hV.place.al_t t ht) o ho8) hneq
    have hrun_mem : ∀ t ∈ Z.T, L.mem s2 (runVcpuA t) = L.mem s (runVcpuA t) := fun t ht => by
      have hreq : runVcpuA t = wa t 3672#u64 := by unfold runVcpuA; rfl
      rw [hreq]; exact htcb_other t ht 3672#u64 (by decide) (by decide) (by decide)
    have hkv_eq : ∀ v ∈ Z.V, ∀ x, σ1.kheap (specPtr v) = some (.archObj (.vcpu x)) →
        σ.kheap (specPtr v) = some (.archObj (.vcpu x)) := fun v hv x hkx => by
      obtain ⟨v0, hkv0, -, -⟩ := C.hV.core.obj v hv
      have hne : specPtr v ≠ σ.curThread := fun h => by rw [h, hkct] at hkv0; cases hkv0
      unfold σ1 stUpdA setObjA at hkx
      simpa [Function.update, hne] using hkx
    refine ⟨hJ1.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, C.hV.arch, by rw [L.ksb_wr]; exact C.hV.place⟩
    · intro v hv; rw [hvc_mem v hv 8#u64 (by decide) (by decide)]; exact C.hV.owner v hv
    · intro v hv x hkx; rw [hvc_mem v hv 16#u64 (by decide) (by decide)]; exact C.hV.vppi v hv x (hkv_eq v hv x hkx)
    · intro v hv x hkx; rw [hvc_mem v hv 32#u64 (by decide) (by decide)]; exact C.hV.runOff v hv x (hkv_eq v hv x hkx)
    · intro v hv x hkx; rw [hvc_mem v hv 40#u64 (by decide) (by decide)]; exact C.hV.runOut v hv x (hkv_eq v hv x hkx)
    · intro v hv x hkx i hi
      have hlt : (vcpuRegOffA i).val < 4096 := by rw [vcpuRegOffA_val hi]; omega
      have h8 : (vcpuRegOffA i).val % 8 = 0 := by rw [vcpuRegOffA_val hi]; omega
      rw [vcpuRegWA, hvc_mem v hv (vcpuRegOffA i) hlt h8]
      exact C.hV.regs v hv x (hkv_eq v hv x hkx) i hi
    · intro v hv t ht hne
      rw [hvc0 v hv] at ht
      obtain ⟨htT, htv⟩ := C.hV.bind_v2t v hv t ht hne
      exact ⟨htT, by rw [htcb_other t htT 3664#u64 (by decide) (by decide) (by decide)]; exact htv⟩
    · intro t ht v hv hne
      rw [htcb_other t ht 3664#u64 (by decide) (by decide) (by decide)] at hv
      obtain ⟨hvV, hvt⟩ := C.hV.bind_t2v t ht v hv hne
      exact ⟨hvV, by rw [hvc0 v hvV]; exact hvt⟩
    · intro v hv c hc hne
      rw [hvc_mem v hv 24#u64 (by decide) (by decide)] at hc
      obtain ⟨hcT, hcv⟩ := C.hV.run_v2c v hv c hc hne
      exact ⟨hcT, by rw [hrun_mem c hcT]; exact hcv⟩
    · intro c hc v hv hne
      rw [hrun_mem c hc] at hv
      obtain ⟨hvV, hvc'⟩ := C.hV.run_c2v c hc v hv hne
      exact ⟨hvV, by rw [hvc_mem v hvV 24#u64 (by decide) (by decide)]; exact hvc'⟩
    · intro c hc hne
      rw [hrun_mem c hc] at hne
      have hne_c : c ≠ L.curW s := fun h => by subst h; exact hne C.hCurNoRun
      have hne_st : stA (L.curW s) ≠ stA c := by
        rw [stA_eq, stA_eq]
        exact field_ne hta (hU.tcb_al c hc) (by decide) (by decide) (fun e _ => hne_c e.symm)
      rw [mem_wr_neA hst_al (by rw [stA_eq]; exact aligned_wa (C.hV.place.al_t c hc) 3328#u64 (by decide)) hne_st]
      exact C.hV.run_state c hc hne
    · intro t ht hne
      rw [htcb_other t ht 3664#u64 (by decide) (by decide) (by decide)] at hne
      rw [hrun_mem t ht]; exact C.hV.bind_run_disj t ht hne
    · intro c hc
      have hni : L.nodeAt s2 c layout.node.IDLE_THREAD = L.nodeAt s c layout.node.IDLE_THREAD := by
        unfold LawfulStore.nodeAt; rw [L.ksb_wr]
      have hal_ni : Aligned (L.nodeAt s c layout.node.IDLE_THREAD) :=
        C.hV.place.node_al c layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide)
      have hne_ni : L.nodeAt s c layout.node.IDLE_THREAD ≠ stA (L.curW s) := by
        rw [stA_eq]
        exact node_ne_field (C.E.sq.nodes c hc) (by simp [layout.node.IDLE_THREAD]) C.E.sq.curT hta (by decide)
      have hmem_ni : L.mem s2 (L.nodeAt s2 c layout.node.IDLE_THREAD) =
          L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) := by
        rw [hni]; exact mem_wr_neA hst_al hal_ni hne_ni.symm
      rw [hmem_ni]
      have hidT := C.hIdleT c hc
      rw [htcb_other _ hidT 3664#u64 (by decide) (by decide) (by decide), hrun_mem _ hidT]
      exact C.hV.idle_no_vcpu c hc
    · intro v hv hor
      rw [hvc0 v hv, hvc_mem v hv 24#u64 (by decide) (by decide)] at hor
      obtain ⟨y, hy, hcap⟩ := C.hV.live v hv hor
      exact ⟨y, hy, by rw [hcap_os y hy]; exact hcap⟩
  have hF1 : FrameMemRelA Z OS Ub (L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART))
      (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART))
      (stUpdA σ σ.curThread xct .restart).machineState.underlyingMemory := by
    refine ⟨hF.aligned, fun b hb => ?_, fun y hy ptr sz r mp s2 asid va hc => ?_,
      hF.disj_os, hF.disj_slots, hF.disj_tcb, hF.disj_sc, ?_⟩
    · rw [mem_wr_neA hst_al (hF.aligned b hb)
        (fun e => hF.disj_tcb b hb (L.curW s) hcurT 3328#u64 (by decide) (by rw [← stA_eq]; exact e.symm))]
      exact hF.agree b hb
    · rw [hcap_os y hy] at hc; exact hF.frames y hy ptr sz r mp s2 asid va hc
    · rw [L.ksb_wr]; exact hF.disj_ks
  have hR1 : TcbRegsRelA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART))
      (stUpdA σ σ.curThread xct .restart) Z.T := by
    intro t ht xt hkt r
    have hlt : (regIdxA r).val < 37 := regIdxA_lt r
    set K : U64 := wa 256#u64 (core.num.U64.wrapping_mul (regIdxA r) 8#u64)
    have h8v : (8#u64).val = 8 := rfl
    have h256v : (256#u64).val = 256 := rfl
    have hm : (core.num.U64.wrapping_mul (regIdxA r) 8#u64).val = (regIdxA r).val * 8 := by
      rw [wm_valP, h8v]; exact Nat.mod_eq_of_lt (by omega)
    have hKval : K.val = 256 + (regIdxA r).val * 8 := by
      rw [wa_valP, h256v, hm]; exact Nat.mod_eq_of_lt (by omega)
    have hreg_eq : Endp.regA t (regIdxA r) = wa t K := (regA_eq_wa_KA t r).2
    have hta_t := hU.tcb_al t ht
    have hal_r : Aligned (Endp.regA t (regIdxA r)) := by
      rw [hreg_eq]; apply aligned_wa (by unfold Aligned; have := hta_t.align; omega); rw [hKval]; omega
    have hne : Endp.regA t (regIdxA r) ≠ stA (L.curW s) := by
      rw [hreg_eq, stA_eq]
      exact field_ne hta_t hta (by omega) (by decide) (fun _ e => by
        have h3328 : (3328#u64).val = 3328 := rfl
        omega)
    rw [mem_wr_neA hst_al hal_r hne.symm]
    by_cases et : specPtr t = σ.curThread
    · rw [et] at hkt
      unfold stUpdA setObjA at hkt; simp [Function.update] at hkt; subst hkt
      exact hR t ht xct (et ▸ hkct) r
    · unfold stUpdA setObjA at hkt; dsimp only at hkt; rw [Function.update_of_ne et] at hkt
      exact hR t ht xt hkt r
  exact ⟨hJ1, hTr1, hCar1, hV1, hF1, hR1⟩

/-- Helper: `fl4PerformVcpuInv (.stateTransfer vc frame mask toFrame vg)` produces `([], σ')`
when the underlying read/write transfer produces `((), σ')`. -/
private theorem fl4PerformVcpuInv_stateTransfer_oneA {σ σ' : State Unit}
    (hcur : σ.archState.armCurrentVcpu = none) (vc frame : ObjRef) (mask : Word)
    (toFrame : Bool) (vg : Word × List Word)
    (hsp : (if toFrame then fl4ReadStateToFrame vc frame mask else fl4WriteStateFromFrame vc frame mask vg) σ =
      ({((), σ')}, False)) :
    fl4PerformVcpuInv (.stateTransfer vc frame mask toFrame vg) σ = ({([], σ')}, False) := by
  unfold fl4PerformVcpuInv
  dsimp only
  rw [nd_bind_oneSc (fl4VcpuFlush_noneA hcur vc)]
  cases toFrame
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsp ⊢
    rw [nd_bind_oneSc hsp]; rfl
  · simp only [↓reduceIte] at hsp ⊢
    rw [nd_bind_oneSc hsp]; rfl

set_option maxHeartbeats 400000 in
/-- **Labels 67 (`ARMVCPUReadState`, `to_frame = true`) and 68 (`ARMVCPUWriteState`, `to_frame = false`)**
on `VcpuTopPostA`. -/
theorem vcpu_state_transfer_jA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb Ub : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {s : S} {a : A} {σ : State Unit} {m : Fl4SpecA64.McState} {vc : U64}
    (C : VcpuDecCtxA (L := L) (ar := ar) AR Z H OS U Ac Pp Tb Ub Lv ia ie s a σ m vc)
    (hCar : CarryA Z (L.mem s) σ)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hAR : AR a Z.hw)
    (hF : FrameMemRelA Z OS Ub (L.ksb s) (L.mem s) σ.machineState.underlyingMemory)
    (hR : TcbRegsRelA (L.mem s) σ Z.T)
    (hU : UbFootDisjA Z OS Ub)
    (hUbUser : ∀ q ∈ Ub, inUserFrame (specPtr q) σ)
    (hksTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ o : U64, o.val < ksSizeA → wa t K ≠ wa (L.ksb s) o)
    (hSlotTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ y, SlotWA Z.th y → wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (Pl : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    {length buf : U64} {args : List U64} {ex : Array obj.Slot 3#usize}
    {extras : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)}
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) (w : U64), args[i.val]? = some w → msg.syscall_arg st s (L.curW s) buf i = ok w)
    (hEx : ExtraOKA Z.th (L.mem s) ex extras)
    (hExSlot : extras ≠ [] → exAtA ex 0 ≠ 0#u64 ∧ exAtA ex 0 ∈ OS)
    (hExNotS2 : ∀ p sz r d mp asid va,
      capAtA (L.mem s) (exAtA ex 0) ≠ .Frame p sz r d mp true asid va)
    (to_frame call : Bool) :
    vcpu.decode_state_transfer st ar s a vc length buf ex to_frame ⦃ res =>
      VcpuTopPostA (L := L) AR Z OS m call σ
        ((NonDetE.liftME Fl4ArchInvocation.vcpu <|
          decodeVcpuStateTransfer (Z := Unit) (specPtr vc) (args.map UScalar.bv) extras to_frame).run σ) s res ⦄ := by
  unfold vcpu.decode_state_transfer
  by_cases hlen2 : length < 2#u64
  · rw [if_pos hlen2]
    unfold error.truncated; rw [bind_ok, WP.spec_ok]
    have hlt : (args.map UScalar.bv).length < 2 := by rw [List.length_map, ← hlen]; exact hlen2
    have hd : (decodeVcpuStateTransfer (Z := Unit) (specPtr vc) (args.map UScalar.bv) extras to_frame).run σ =
        ({(.error .truncatedMessage, σ)}, False) := by
      unfold decodeVcpuStateTransfer; exact ndE_whenE_true (Or.inl hlt) _ _ _
    exact ⟨rfl, hAR, .truncatedMessage, liftME_vcpu_errA hd, Or.inl trivial⟩
  · rw [if_neg hlen2]
    have hge2 : 2 ≤ args.length := by have : ¬ length.val < 2 := hlen2; omega
    refine WP.spec_bind (Array.index_usize_spec ex 0#usize (by change 0 < ex.val.length; rw [ex.property]; decide)) ?_
    rintro s0 hs0_eq
    have hs0_at : s0 = exAtA ex 0 := by simpa [exAtA] using hs0_eq
    have hnull_ok : obj.Slot.is_null s0 = ok (decide (s0 = 0#u64)) := by
      unfold obj.Slot.is_null; rfl
    rw [hnull_ok, bind_ok]
    cases hex_eq : extras with
    | nil =>
      have h0 : s0 = 0#u64 := by rw [hs0_at]; exact hEx.2.2 0 (by simp [hex_eq]) (by decide)
      rw [if_pos (by simp [h0])]
      unfold error.truncated; rw [bind_ok, WP.spec_ok]
      have hd : (decodeVcpuStateTransfer (Z := Unit) (specPtr vc) (args.map UScalar.bv) [] to_frame).run σ =
          ({(.error .truncatedMessage, σ)}, False) := by
        unfold decodeVcpuStateTransfer; exact ndE_whenE_true (Or.inr rfl) _ _ _
      exact ⟨rfl, hAR, .truncatedMessage, liftME_vcpu_errA hd, Or.inl trivial⟩
    | cons ep rest_ex =>
      obtain ⟨hnz0, hos0⟩ := hExSlot (by simp [hex_eq])
      have hne0 : s0 ≠ 0#u64 := hs0_at ▸ hnz0
      rw [if_neg (by simp [hne0])]
      have hct : sched.cur_thread st s = ok (L.curW s) := eq_of_spec_fd (sched.cur_thread.spec s)
      rw [hct, bind_ok]
      cases hargs_eq : args with
      | nil => simp [hargs_eq] at hge2
      | cons offset rest1 =>
        cases hrest1 : rest1 with
        | nil => simp [hargs_eq, hrest1] at hge2
        | cons mask rest2 =>
          rw [hargs 0#u64 offset (by simp [hargs_eq]), bind_ok,
              hargs 1#u64 mask (by simp [hargs_eq, hrest1]), bind_ok,
              sm_all_ok, bind_ok, lift_ok, bind_ok, lift_ok, bind_ok]
          have hnot_trunc : ¬ (((offset :: mask :: rest2).map UScalar.bv).length < 2 ∨ ep :: rest_ex = []) := by
            simp
          by_cases hbadm : (mask &&& ~~~63#u64 != 0#u64) = true
          · have hbadm' : mask.bv &&& ~~~smAll ≠ 0 := fun e => by
              have h0 : mask &&& ~~~63#u64 = 0#u64 := u64_eq_of_bv_eq (by unfold smAll at e; exact e)
              rw [h0] at hbadm; exact absurd hbadm (by decide)
            rw [if_pos hbadm]
            unfold error.invalid_arg; rw [bind_ok, WP.spec_ok]
            have hd : (decodeVcpuStateTransfer (Z := Unit) (specPtr vc)
                ((offset :: mask :: rest2).map UScalar.bv) (ep :: rest_ex) to_frame).run σ =
                ({(.error (.invalidArgument 1), σ)}, False) := by
              unfold decodeVcpuStateTransfer
              rw [ndE_whenE_false hnot_trunc]
              exact ndE_whenE_true (by simpa [the] using hbadm') _ _ _
            exact ⟨rfl, hAR, .invalidArgument 1, liftME_vcpu_errA hd, Or.inl rfl⟩
          · have hokm : ¬ (mask.bv &&& ~~~smAll ≠ 0) :=
              fun hne => hbadm (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
            rw [if_neg hbadm]
            have hcap_ok : obj.Slot.cap st s0 s = ok (capAtA (L.mem s) s0) := by
              rw [Fl4ProofsA64.P1.W7.R.ST.capA_eq, ← capAtA_eq]
            rw [hcap_ok, bind_ok]
            obtain ⟨ps, hps, -, -, hcapRel⟩ := hEx.2.1 0 (by simp [hex_eq])
            rw [← hs0_at] at hcapRel
            simp only [hex_eq, List.getElem_cons_zero] at hcapRel
            -- Helper for non-Frame cap -> InvalidCapability 1
            have hInvCap1 : (frameRightsDev ep.1 = none ∨ stateWindow ep.1 offset.bv = none) →
                (do let r ← error.invalid_cap Unit 1#u64; ok (r, s, a)) ⦃ res =>
                  VcpuTopPostA (L := L) AR Z OS m call σ
                    ((NonDetE.liftME Fl4ArchInvocation.vcpu <|
                      decodeVcpuStateTransfer (Z := Unit) (specPtr vc)
                        ((offset :: mask :: rest2).map UScalar.bv) (ep :: rest_ex) to_frame).run σ) s res ⦄ := by
              intro hnone
              unfold error.invalid_cap; rw [bind_ok, WP.spec_ok]
              have hd : (decodeVcpuStateTransfer (Z := Unit) (specPtr vc)
                  ((offset :: mask :: rest2).map UScalar.bv) (ep :: rest_ex) to_frame).run σ =
                  ({(.error (.invalidCapability 1), σ)}, False) := by
                unfold decodeVcpuStateTransfer
                rw [ndE_whenE_false hnot_trunc, ndE_whenE_false (by simpa [the] using hokm)]
                simp only [List.map_cons, List.getElem?_cons_zero, the]
                rcases hnone with h | h <;> simp [h] <;> rfl
              exact ⟨rfl, hAR, .invalidCapability 1, liftME_vcpu_errA hd, Or.inr ⟨1#u64, rfl, rfl⟩⟩
            -- Match on concrete cap
            rcases hcapRel with ⟨hwf, habs⟩
            cases hc_eq : capAtA (L.mem s) s0 with
            | Frame ptr size rights is_device mp is_s2 asid va =>
              have hs2f : is_s2 = false := by
                cases is_s2
                · rfl
                · exfalso; exact hExNotS2 ptr size rights is_device mp asid va (hs0_at ▸ hc_eq)
              subst hs2f
              rw [hc_eq] at habs hwf
              dsimp only
              have hep1 : ep.1 = .archObjectCap (.frameCap (specPtr ptr) (vmRightsOfA rights)
                  (frameSizeOfA size) is_device (mapDataA mp asid va)) := by
                rw [← habs]; rfl
              have hfrd : frameRightsDev ep.1 = some (vmRightsOfA rights, is_device) := by
                rw [hep1]; rfl
              set swOpt : Option ObjRef :=
                if offset.bv &&& 63 ≠ 0 ∨ offset.bv ≥ (1 : Word) <<< pageBitsForSize (frameSizeOfA size) ∨
                   ((1 : Word) <<< pageBitsForSize (frameSizeOfA size)) - offset.bv < smSize
                then none else some (specPtr ptr + offset.bv)
              have hsw_some : stateWindow ep.1 offset.bv = some swOpt := by
                rw [hep1]; unfold stateWindow; dsimp only [swOpt]; split_ifs <;> rfl
              have hwf_r : 1 ≤ rights.val ∧ rights.val ≤ 3 := ⟨hwf.1, hwf.2.1⟩
              -- Rights & device checks
              by_cases hdev : is_device = true
              · rw [if_pos hdev]
                unfold error.invalid_cap; rw [bind_ok, WP.spec_ok]
                have hd : (decodeVcpuStateTransfer (Z := Unit) (specPtr vc)
                    ((offset :: mask :: rest2).map UScalar.bv) (ep :: rest_ex) to_frame).run σ =
                    ({(.error (.invalidCapability 1), σ)}, False) := by
                  unfold decodeVcpuStateTransfer
                  rw [ndE_whenE_false hnot_trunc, ndE_whenE_false (by simpa [the] using hokm)]
                  simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, the, hfrd, hsw_some]
                  unfold NonDetE.whenE; rw [if_pos (Or.inl hdev)]; exact ndE_throw_bind _ _ _
                exact ⟨rfl, hAR, .invalidCapability 1, liftME_vcpu_errA hd, Or.inr ⟨1#u64, rfl, rfl⟩⟩
              · have hdevf : is_device = false := by cases is_device <;> simp_all
                rw [if_neg hdev]
                have hko_iff : rights = capability.VM_KERNEL_ONLY ↔ vmRightsOfA rights = vmKernelOnly := by
                  have h1 : capability.VM_KERNEL_ONLY.val = 1 := by unfold capability.VM_KERNEL_ONLY; rfl
                  unfold vmRightsOfA
                  constructor
                  · intro e; rw [e, h1]; rfl
                  · intro e
                    by_cases h3 : rights.val = 3
                    · rw [if_pos h3] at e; exfalso
                      have hm := (Set.ext_iff.1 e .allowRead).1 (by simp [vmReadWrite])
                      simp [vmKernelOnly] at hm
                    · by_cases h2 : rights.val = 2
                      · rw [if_neg h3, if_pos h2] at e; exfalso
                        have hm := (Set.ext_iff.1 e .allowRead).1 (by simp [vmReadOnly])
                        simp [vmKernelOnly] at hm
                      · exact UScalar.eq_of_val_eq (by omega)
                have hrw_iff : rights = capability.VM_READ_WRITE ↔ vmRightsOfA rights = vmReadWrite := by
                  have h3 : capability.VM_READ_WRITE.val = 3 := by unfold capability.VM_READ_WRITE; rfl
                  unfold vmRightsOfA
                  constructor
                  · intro e; rw [e, h3]; rfl
                  · intro e
                    by_cases hr3 : rights.val = 3
                    · exact UScalar.eq_of_val_eq (by omega)
                    · by_cases hr2 : rights.val = 2
                      · rw [if_neg hr3, if_pos hr2] at e; exfalso
                        have hm := (Set.ext_iff.1 e .allowWrite).2 (by simp [vmReadWrite])
                        simp [vmReadOnly] at hm
                      · rw [if_neg hr3, if_neg hr2] at e; exfalso
                        have hm := (Set.ext_iff.1 e .allowRead).2 (by simp [vmReadWrite])
                        simp [vmKernelOnly] at hm
                by_cases hko : rights = capability.VM_KERNEL_ONLY
                · rw [if_pos hko]
                  unfold error.invalid_cap; rw [bind_ok, WP.spec_ok]
                  have hd : (decodeVcpuStateTransfer (Z := Unit) (specPtr vc)
                      ((offset :: mask :: rest2).map UScalar.bv) (ep :: rest_ex) to_frame).run σ =
                      ({(.error (.invalidCapability 1), σ)}, False) := by
                    unfold decodeVcpuStateTransfer
                    rw [ndE_whenE_false hnot_trunc, ndE_whenE_false (by simpa [the] using hokm)]
                    simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, the, hfrd, hsw_some]
                    unfold NonDetE.whenE; rw [if_pos (Or.inr (Or.inl (hko_iff.1 hko)))]; exact ndE_throw_bind _ _ _
                  exact ⟨rfl, hAR, .invalidCapability 1, liftME_vcpu_errA hd, Or.inr ⟨1#u64, rfl, rfl⟩⟩
                · rw [if_neg hko]
                  -- Shared post-rights-check body (identical for `to_frame = true` with RW and `to_frame = false`)
                  have hBody : ¬ (to_frame = true ∧ vmRightsOfA rights ≠ vmReadWrite) →
                      (do
                        let i3 ← capability.FrameSize.bits size
                        let i4 ← lift (i3 &&& 63#u64)
                        let size1 ← 1#u64 <<< i4
                        let i5 ← lift (offset &&& 63#u64)
                        if i5 != 0#u64 then
                          let r ← error.invalid_arg Unit 0#u64; ok (r, s, a)
                        else if offset >= size1 then
                          let r ← error.invalid_arg Unit 0#u64; ok (r, s, a)
                        else
                          let i6 ← size1 - offset
                          if i6 < fl4_abi.consts.vcpu_state_mask.SIZE then
                            let r ← error.invalid_arg Unit 0#u64; ok (r, s, a)
                          else
                            let frame ← lift (wa ptr offset)
                            let lrs ← vcpu.num_lrs ar a
                            let i7 ← ar.vcpu_gic_version a
                            let a1 := Array.repeat 16#usize 0#u64
                            if to_frame then
                              let (s2, a2) ← vcpu.stall_vcpu st ar s a vc
                              let s3 ← sched.set_thread_state st s2 (L.curW s) sched.TS_RESTART
                              if to_frame then
                                let s4 ← vcpu.read_state_to_frame st ar s3 a2 vc frame mask
                                ok (core.result.Result.Ok (), s4, a2)
                              else
                                let s4 ← vcpu.write_state_from_frame st ar s3 a2 vc frame mask (0#u64, a1)
                                ok (core.result.Result.Ok (), s4, a2)
                            else
                              let i8 ← fl4_abi.consts.vcpu_state_mask.VGIC
                              let i9 ← fl4_abi.consts.vcpu_state_mask.VGIC_LR
                              let i10 ← lift (i8 ||| i9)
                              let i11 ← lift (mask &&& i10)
                              if i11 != 0#u64 then
                                let o ← vcpu.read_vgic_frame st s frame lrs (i7 = 3#u64)
                                match o with
                                | none => let r ← error.invalid_arg Unit 1#u64; ok (r, s, a)
                                | some v =>
                                  let (s2, a2) ← vcpu.stall_vcpu st ar s a vc
                                  let s3 ← sched.set_thread_state st s2 (L.curW s) sched.TS_RESTART
                                  if to_frame then
                                    let s4 ← vcpu.read_state_to_frame st ar s3 a2 vc frame mask
                                    ok (core.result.Result.Ok (), s4, a2)
                                  else
                                    let s4 ← vcpu.write_state_from_frame st ar s3 a2 vc frame mask v
                                    ok (core.result.Result.Ok (), s4, a2)
                              else
                                let (s2, a2) ← vcpu.stall_vcpu st ar s a vc
                                let s3 ← sched.set_thread_state st s2 (L.curW s) sched.TS_RESTART
                                if to_frame then
                                  let s4 ← vcpu.read_state_to_frame st ar s3 a2 vc frame mask
                                  ok (core.result.Result.Ok (), s4, a2)
                                else
                                  let s4 ← vcpu.write_state_from_frame st ar s3 a2 vc frame mask (0#u64, a1)
                                  ok (core.result.Result.Ok (), s4, a2)) ⦃ res =>
                        VcpuTopPostA (L := L) AR Z OS m call σ
                          ((NonDetE.liftME Fl4ArchInvocation.vcpu <|
                            decodeVcpuStateTransfer (Z := Unit) (specPtr vc)
                              ((offset :: mask :: rest2).map UScalar.bv) (ep :: rest_ex) to_frame).run σ) s res ⦄ := by
                    intro hrights_ok
                    have hnot_bad_cap : ¬ (is_device = true ∨ vmRightsOfA rights = vmKernelOnly ∨
                        (to_frame = true ∧ vmRightsOfA rights ≠ vmReadWrite)) := by
                      rintro (h | h | h)
                      · exact hdev h
                      · exact hko (hko_iff.2 h)
                      · exact hrights_ok h
                    obtain ⟨hbits_ok, hbits_eq, hbits_lt64⟩ := frameSize_bits_eqA size
                    have hbits_and : (⟨BitVec.ofNat 64 (frameBitsA size)⟩ &&& 63#u64 : U64) =
                        ⟨BitVec.ofNat 64 (frameBitsA size)⟩ := by
                      cases size <;> exact u64_eq_of_bv_eq (by decide)
                    have hbits_val : (⟨BitVec.ofNat 64 (frameBitsA size)⟩ : U64).val = frameBitsA size := by
                      cases size <;> rfl
                    rw [hbits_ok, bind_ok, lift_ok, bind_ok, hbits_and,
                        u64_shl_u64_ok (by rw [hbits_val]; exact hbits_lt64), hbits_val, bind_ok, lift_ok, bind_ok]
                    set size1 : U64 := ⟨(1#u64 : U64).bv <<< frameBitsA size⟩
                    have hsize1_bv : size1.bv = (1 : Word) <<< pageBitsForSize (frameSizeOfA size) := by
                      rw [← hbits_eq]; rfl
                    have hsize1_val : size1.val = 2 ^ frameBitsA size := by
                      cases size <;> rfl
                    have hsw_bad : ∀ (hcond : offset.bv &&& 63 ≠ 0 ∨ offset.bv ≥ size1.bv ∨ size1.bv - offset.bv < smSize),
                        (do let r ← error.invalid_arg Unit 0#u64; ok (r, s, a)) ⦃ res =>
                          VcpuTopPostA (L := L) AR Z OS m call σ
                            ((NonDetE.liftME Fl4ArchInvocation.vcpu <|
                              decodeVcpuStateTransfer (Z := Unit) (specPtr vc)
                                ((offset :: mask :: rest2).map UScalar.bv) (ep :: rest_ex) to_frame).run σ) s res ⦄ := by
                      intro hcond
                      unfold error.invalid_arg; rw [bind_ok, WP.spec_ok]
                      have hd : (decodeVcpuStateTransfer (Z := Unit) (specPtr vc)
                          ((offset :: mask :: rest2).map UScalar.bv) (ep :: rest_ex) to_frame).run σ =
                          ({(.error (.invalidArgument 0), σ)}, False) := by
                        unfold decodeVcpuStateTransfer
                        rw [ndE_whenE_false hnot_trunc, ndE_whenE_false (by simpa [the] using hokm)]
                        simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, the, hfrd, hsw_some]
                        unfold NonDetE.whenE; rw [if_neg hnot_bad_cap, ndE_pure_bindA]
                        dsimp only [swOpt]; rw [← hsize1_bv, if_pos hcond]; rfl
                      exact ⟨rfl, hAR, .invalidArgument 0, liftME_vcpu_errA hd, Or.inl rfl⟩
                    by_cases hal64 : (offset &&& 63#u64 != 0#u64) = true
                    · rw [if_pos hal64]
                      exact hsw_bad (Or.inl (fun e => by
                        have : offset &&& 63#u64 = 0#u64 := u64_eq_of_bv_eq e; simp [this] at hal64))
                    · rw [if_neg hal64]
                      have hal64' : offset.bv &&& 63 = 0 := by
                        by_contra hne; exact hal64 (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
                      by_cases hge_sz : offset ≥ size1
                      · rw [if_pos hge_sz]; exact hsw_bad (Or.inr (Or.inl hge_sz))
                      · rw [if_neg hge_sz]
                        have hlt_sz : offset.val < size1.val := by
                          have : ¬ size1.val ≤ offset.val := hge_sz; omega
                        rw [u64_sub_ok (by omega), bind_ok]
                        have hsm_sz : fl4_abi.consts.vcpu_state_mask.SIZE.val = 1024 := by
                          unfold fl4_abi.consts.vcpu_state_mask.SIZE; rfl
                        have hsub_val : (⟨BitVec.ofNat 64 (size1.val - offset.val)⟩ : U64).val = size1.val - offset.val := by
                          change (BitVec.ofNat 64 _).toNat = _
                          have hsz_lt : size1.val < 2 ^ 64 := by rw [hsize1_val]; cases size <;> decide
                          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                        have hsub_bv : (⟨BitVec.ofNat 64 (size1.val - offset.val)⟩ : U64).bv = size1.bv - offset.bv := by
                          apply BitVec.eq_of_toNat_eq
                          change (⟨BitVec.ofNat 64 (size1.val - offset.val)⟩ : U64).val = (size1.bv - offset.bv).toNat
                          rw [hsub_val, BitVec.toNat_sub_of_le (by exact le_of_lt hlt_sz)]; rfl
                        have hsmSize_nat : smSize.toNat = 1024 := rfl
                        by_cases hlt1024 : (⟨BitVec.ofNat 64 (size1.val - offset.val)⟩ : U64) < fl4_abi.consts.vcpu_state_mask.SIZE
                        · rw [if_pos hlt1024]
                          exact hsw_bad (Or.inr (Or.inr (by
                            rw [← hsub_bv]; change (⟨BitVec.ofNat 64 (size1.val - offset.val)⟩ : U64).val < smSize.toNat
                            have hlt' : (⟨BitVec.ofNat 64 (size1.val - offset.val)⟩ : U64).val < fl4_abi.consts.vcpu_state_mask.SIZE.val := hlt1024
                            omega)))
                        · rw [if_neg hlt1024, lift_ok, bind_ok, vcpu_num_lrs_eqA hP a, bind_ok]
                          obtain ⟨g, hga, hgb⟩ := hP.gic a
                          rw [hga, bind_ok]
                          have hdec : (decide (g = 3#u64)) = fl4GicV3 := hgb
                          have hge1024 : 1024 ≤ size1.val - offset.val := by
                            have : ¬ (⟨BitVec.ofNat 64 (size1.val - offset.val)⟩ : U64).val < fl4_abi.consts.vcpu_state_mask.SIZE.val := hlt1024
                            omega
                          have hsw_ok : ¬ (offset.bv &&& 63 ≠ 0 ∨ offset.bv ≥ size1.bv ∨ size1.bv - offset.bv < smSize) := by
                            rintro (h | h | h)
                            · exact h hal64'
                            · exact hge_sz h
                            · rw [← hsub_bv] at h
                              have hlt' : (⟨BitVec.ofNat 64 (size1.val - offset.val)⟩ : U64).val < smSize.toNat := h
                              omega
                          -- Derive `FrameWinA Ub (wa ptr offset)` from `hF.frames`!
                          obtain ⟨hptr_al, hptr_fit, hptr_ub⟩ := hF.frames s0 (hs0_at ▸ hos0) ptr size rights mp false asid va (by rwa [hdevf] at hc_eq)
                          have hoff_mod8 : offset.val % 8 = 0 := by
                            have h64 : offset.val % 64 = 0 := by
                              have := congrArg BitVec.toNat hal64'
                              simpa [BitVec.toNat_and, Nat.and_two_pow_sub_one_eq_mod _ 6] using this
                            omega
                          set frame : U64 := wa ptr offset
                          have hframe_val : frame.val = ptr.val + offset.val := by
                            rw [wa_valP, Nat.mod_eq_of_lt (by omega)]
                          have hWin : FrameWinA Ub frame := by
                            refine ⟨by omega, fun k hk => ?_⟩
                            have hwa_eq : wa frame ⟨BitVec.ofNat 64 (8 * k)⟩ = wa ptr ⟨BitVec.ofNat 64 (offset.val + 8 * k)⟩ := by
                              apply UScalar.eq_of_val_eq
                              rw [wa_valP, hframe_val, wa_valP]
                              have h1 : (⟨BitVec.ofNat 64 (8 * k)⟩ : U64).val = 8 * k := by
                                change (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                              have h2 : (⟨BitVec.ofNat 64 (offset.val + 8 * k)⟩ : U64).val = offset.val + 8 * k := by
                                change (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                              rw [h1, h2]; congr 1; omega
                            rw [hwa_eq]
                            have hok_val : (⟨BitVec.ofNat 64 (offset.val + 8 * k)⟩ : U64).val = offset.val + 8 * k := by
                              change (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                            exact hptr_ub _ (by omega) (by omega)
                          have hsp_frame : specPtr frame = specPtr ptr + offset.bv := by
                            have hwa_bv : frame.bv = ptr.bv + offset.bv := by
                              apply BitVec.eq_of_toNat_eq
                              change frame.val = (ptr.bv + offset.bv).toNat
                              rw [hframe_val, BitVec.toNat_add]; exact (Nat.mod_eq_of_lt (by omega)).symm
                            unfold specPtr; rw [hwa_bv, BitVec.add_assoc, BitVec.add_comm offset.bv pptrShiftA, ← BitVec.add_assoc]
                          have hcurT : L.curW s ∈ Z.T := C.E.j.1.curT (L.cpu s) C.E.j.1.sch.cpuCs
                          have hvc_st : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64 := fun v hv => by
                            have hwa0 : wa v 0#u64 = v := by
                              apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
                            rw [stA_eq]
                            exact ⟨by rw [← hwa0]; exact (C.hV.place.disj_tcb v hv _ hcurT 0#u64 3328#u64 (by decide) (by decide)).symm,
                                   (C.hV.place.disj_tcb v hv _ hcurT 24#u64 3328#u64 (by decide) (by decide)).symm⟩
                          have hCs128 : ∀ c ∈ Z.Cs, c.val < 128 := by
                            obtain ⟨n, -, hn128, hcn⟩ := C.E.j.1.csN
                            intro c hc; have := (hcn c).1 hc; omega
                          have hcpu128 : (L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART)).val < 128 := by
                            rw [L.cpu_wr]; exact hCs128 _ C.E.j.1.sch.cpuCs
                          cases to_frame
                          · -- `to_frame = false` (ARMVCPUWriteState, label 68)
                            simp only [Bool.false_eq_true, ↓reduceIte]
                            rw [sm_vgic_ok, bind_ok, sm_vgic_lr_ok, bind_ok, lift_ok, bind_ok, lift_ok, bind_ok]
                            by_cases hvg_m : (mask &&& (8#u64 ||| 32#u64) != 0#u64) = true
                            · have hvg_mb : mask.bv &&& (smVgic ||| smVgicLr) ≠ 0 := fun e => by
                                have : mask &&& (8#u64 ||| 32#u64) = 0#u64 := u64_eq_of_bv_eq e; simp [this] at hvg_m
                              rw [if_pos hvg_m, hdec]
                              refine WP.spec_bind (read_vgic_frame_refinesA hF hWin) ?_
                              rintro res hres
                              cases res with
                              | none =>
                                unfold error.invalid_arg; rw [bind_ok, WP.spec_ok]
                                have hd : (decodeVcpuStateTransfer (Z := Unit) (specPtr vc)
                                    ((offset :: mask :: rest2).map UScalar.bv) (ep :: rest_ex) false).run σ =
                                    ({(.error (.invalidArgument 1), σ)}, False) := by
                                  unfold decodeVcpuStateTransfer
                                  rw [ndE_whenE_false hnot_trunc, ndE_whenE_false (by simpa [the] using hokm)]
                                  simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, the, hfrd, hsw_some]
                                  unfold NonDetE.whenE; rw [if_neg hnot_bad_cap, ndE_pure_bindA]
                                  dsimp only [swOpt]; rw [← hsize1_bv, if_neg hsw_ok, ← hsp_frame]; dsimp only
                                  rw [if_pos ⟨by decide, hvg_mb⟩, ndE_liftE_bind _ _ _ _ none hres]; rfl
                                exact ⟨rfl, hAR, .invalidArgument 1, liftME_vcpu_errA hd, Or.inl rfl⟩
                              | some vg =>
                                rcases vg with ⟨vgHcr, vgArr⟩
                                obtain ⟨lrsList, hlrs_len, hlrs_arr, hread_spec⟩ := hres
                                refine WP.spec_bind (stall_vcpu_localA hAK hAR vc C.hStallT C.hStallC) ?_
                                rintro ⟨s2, a2⟩ ⟨hs2, hAR2⟩
                                dsimp only at hs2; subst s2
                                change (Std.bind (sched.set_thread_state st s (L.curW s) sched.TS_RESTART) _) ⦃ _ ⦄
                                obtain ⟨xct, hkct, hst_ok, hst_spec, E1, -, hos1, -, -⟩ :=
                                  C.E.restartA Pl Y hrun hcur hvs hvc_st
                                rw [hst_ok, bind_ok]
                                have hJ1_a2 : JAtZAX (L := L) AR Z (L.wr s (stA (L.curW s)) sched.TS_RESTART) a2
                                    (stUpdA σ σ.curThread xct .restart) m :=
                                  ⟨{ E1.j.1 with ar := hAR2 }, E1.j.2⟩
                                have X1 := vcpuXferStateA_of_restartA C hCar hF hR hU hAR2 hkct hJ1_a2 hos1
                                have hfa1 : ∀ q, FootA (L := L) Z (L.wr s (stA (L.curW s)) sched.TS_RESTART) q → Aligned q :=
                                  fun q hq => C.hfa q (by simpa [FootA_wr_eqA] using hq)
                                have hIdle1 : ∀ c ∈ Z.Cs,
                                    L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)
                                      (L.nodeAt (L.wr s (stA (L.curW s)) sched.TS_RESTART) c layout.node.IDLE_THREAD) ∈ Z.T := by
                                  intro c hc
                                  have hta : TcbAddr (L.curW s) := hU.tcb_al (L.curW s) hcurT
                                  have hst_al : Aligned (stA (L.curW s)) := by
                                    rw [stA_eq]; apply aligned_wa (by unfold Aligned; have := hta.align; omega); decide
                                  have hal_idle : Aligned (L.nodeAt s c layout.node.IDLE_THREAD) :=
                                    C.hfa _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
                                  have hne_idle : L.nodeAt s c layout.node.IDLE_THREAD ≠ stA (L.curW s) := by
                                    rw [stA_eq]
                                    exact (node_ne_field (C.E.sq.nodes c hc) (by simp [layout.node.IDLE_THREAD])
                                      C.E.sq.curT hta (by decide))
                                  rw [nodeAt_wrA, mem_wr_neA hst_al hal_idle hne_idle.symm]; exact C.hIdleT c hc
                                have hvg_u32 : vgHcr.bv >>> 32 = 0 := by
                                  rw [readVgicFrame_eqA _ _ (al3_of_frameWinA hF hWin)] at hread_spec
                                  split_ifs at hread_spec with h_ok
                                  · have heq := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hread_spec).1)).1
                                    obtain ⟨hvg_eq, -⟩ := Prod.mk.inj (Option.some.inj heq)
                                    rw [← hvg_eq]
                                    have hlt : (sanitizeVgicHcr (loadWordAt σ.machineState.underlyingMemory (bufAddr (specPtr frame) vrVgicHcr)) fl4GicV3).toNat < 2 ^ 32 := by
                                      unfold sanitizeVgicHcr
                                      cases fl4GicV3
                                      · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_and]
                                        exact lt_of_le_of_lt Nat.and_le_right (by decide)
                                      · simp only [↓reduceIte, BitVec.toNat_and]
                                        exact lt_of_le_of_lt Nat.and_le_right (by decide)
                                    apply BitVec.eq_of_toNat_eq
                                    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                                    exact Nat.div_eq_of_lt hlt
                                  · have heq := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hread_spec).1)).1
                                    cases heq
                                refine WP.spec_bind (write_state_from_frame_refinesA X1 hP hU
                                  hCs128 hcpu128
                                  C.hExt C.hSw hfa1 C.hsub hIdle1
                                  (by rw [L.ksb_wr]; exact hksTcb) hSlotTcb C.hvc hWin
                                  (vgicSpec := (vgHcr.bv, lrsList))
                                  (fun _ => ⟨rfl, hvg_u32, hlrs_len, hlrs_arr⟩)) ?_
                                rintro s4 ⟨σ4, hsp4, X4⟩
                                rw [WP.spec_ok]
                                have hd : (decodeVcpuStateTransfer (Z := Unit) (specPtr vc)
                                    ((offset :: mask :: rest2).map UScalar.bv) (ep :: rest_ex) false).run σ =
                                    ({(.ok (.stateTransfer (specPtr vc) (specPtr frame) mask.bv false (vgHcr.bv, lrsList)), σ)}, False) := by
                                  unfold decodeVcpuStateTransfer
                                  rw [ndE_whenE_false hnot_trunc, ndE_whenE_false (by simpa [the] using hokm)]
                                  simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, the, hfrd, hsw_some]
                                  unfold NonDetE.whenE; rw [if_neg hnot_bad_cap, ndE_pure_bindA]
                                  dsimp only [swOpt]; rw [← hsize1_bv, if_neg hsw_ok, ← hsp_frame]; dsimp only
                                  rw [if_pos ⟨by decide, hvg_mb⟩, ndE_liftE_bind _ _ _ _ (some (vgHcr.bv, lrsList)) hread_spec]; rfl
                                refine ⟨.vcpu (.stateTransfer (specPtr vc) (specPtr frame) mask.bv false (vgHcr.bv, lrsList)),
                                  liftME_vcpu_okA hd, stUpdA σ σ.curThread xct .restart, hst_spec, σ4, [], ?_,
                                  Or.inl ⟨Z, X4.j, X4.tr, fun _ => X4.car⟩⟩
                                unfold fl4ArchPerformInvocation NonDetE.liftE
                                change (Except.ok [], σ4) ∈ ((fl4PerformVcpuInv _ >>= _) _).1
                                rw [nd_bind_oneSc (fl4PerformVcpuInv_stateTransfer_oneA X1.vcpu.arch _ _ _ false _ hsp4)]
                                exact Set.mem_singleton _
                            · have hvg_mb : ¬ (mask.bv &&& (smVgic ||| smVgicLr) ≠ 0) :=
                                fun hne => hvg_m (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
                              rw [if_neg hvg_m]
                              refine WP.spec_bind (stall_vcpu_localA hAK hAR vc C.hStallT C.hStallC) ?_
                              rintro ⟨s2, a2⟩ ⟨hs2, hAR2⟩
                              dsimp only at hs2; subst s2
                              change (Std.bind (sched.set_thread_state st s (L.curW s) sched.TS_RESTART) _) ⦃ _ ⦄
                              obtain ⟨xct, hkct, hst_ok, hst_spec, E1, -, hos1, -, -⟩ :=
                                C.E.restartA Pl Y hrun hcur hvs hvc_st
                              rw [hst_ok, bind_ok]
                              have hJ1_a2 : JAtZAX (L := L) AR Z (L.wr s (stA (L.curW s)) sched.TS_RESTART) a2
                                  (stUpdA σ σ.curThread xct .restart) m :=
                                ⟨{ E1.j.1 with ar := hAR2 }, E1.j.2⟩
                              have X1 := vcpuXferStateA_of_restartA C hCar hF hR hU hAR2 hkct hJ1_a2 hos1
                              have hfa1 : ∀ q, FootA (L := L) Z (L.wr s (stA (L.curW s)) sched.TS_RESTART) q → Aligned q :=
                                fun q hq => C.hfa q (by simpa [FootA_wr_eqA] using hq)
                              have hIdle1 : ∀ c ∈ Z.Cs,
                                  L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)
                                    (L.nodeAt (L.wr s (stA (L.curW s)) sched.TS_RESTART) c layout.node.IDLE_THREAD) ∈ Z.T := by
                                intro c hc
                                have hta : TcbAddr (L.curW s) := hU.tcb_al (L.curW s) hcurT
                                have hst_al : Aligned (stA (L.curW s)) := by
                                  rw [stA_eq]; apply aligned_wa (by unfold Aligned; have := hta.align; omega); decide
                                have hal_idle : Aligned (L.nodeAt s c layout.node.IDLE_THREAD) :=
                                  C.hfa _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
                                have hne_idle : L.nodeAt s c layout.node.IDLE_THREAD ≠ stA (L.curW s) := by
                                  rw [stA_eq]
                                  exact (node_ne_field (C.E.sq.nodes c hc) (by simp [layout.node.IDLE_THREAD])
                                    C.E.sq.curT hta (by decide))
                                rw [nodeAt_wrA, mem_wr_neA hst_al hal_idle hne_idle.symm]; exact C.hIdleT c hc
                              refine WP.spec_bind (write_state_from_frame_refinesA X1 hP hU
                                hCs128 hcpu128
                                C.hExt C.hSw hfa1 C.hsub hIdle1
                                (by rw [L.ksb_wr]; exact hksTcb) hSlotTcb C.hvc hWin
                                (vgicSpec := (0, [])) (fun h => absurd h hvg_mb)) ?_
                              rintro s4 ⟨σ4, hsp4, X4⟩
                              rw [WP.spec_ok]
                              have hd : (decodeVcpuStateTransfer (Z := Unit) (specPtr vc)
                                  ((offset :: mask :: rest2).map UScalar.bv) (ep :: rest_ex) false).run σ =
                                  ({(.ok (.stateTransfer (specPtr vc) (specPtr frame) mask.bv false (0, [])), σ)}, False) := by
                                unfold decodeVcpuStateTransfer
                                rw [ndE_whenE_false hnot_trunc, ndE_whenE_false (by simpa [the] using hokm)]
                                simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, the, hfrd, hsw_some]
                                unfold NonDetE.whenE; rw [if_neg hnot_bad_cap, ndE_pure_bindA]
                                dsimp only [swOpt]; rw [← hsize1_bv, if_neg hsw_ok, ← hsp_frame]; dsimp only
                                rw [if_neg (fun h => hvg_mb h.2)]; rfl
                              refine ⟨.vcpu (.stateTransfer (specPtr vc) (specPtr frame) mask.bv false (0, [])),
                                liftME_vcpu_okA hd, stUpdA σ σ.curThread xct .restart, hst_spec, σ4, [], ?_,
                                Or.inl ⟨Z, X4.j, X4.tr, fun _ => X4.car⟩⟩
                              unfold fl4ArchPerformInvocation NonDetE.liftE
                              change (Except.ok [], σ4) ∈ ((fl4PerformVcpuInv _ >>= _) _).1
                              rw [nd_bind_oneSc (fl4PerformVcpuInv_stateTransfer_oneA X1.vcpu.arch _ _ _ false _ hsp4)]
                              exact Set.mem_singleton _
                          · -- `to_frame = true` (ARMVCPUReadState, label 67)
                            simp only [↓reduceIte]
                            refine WP.spec_bind (stall_vcpu_localA hAK hAR vc C.hStallT C.hStallC) ?_
                            rintro ⟨s2, a2⟩ ⟨hs2, hAR2⟩
                            dsimp only at hs2; subst s2
                            change (Std.bind (sched.set_thread_state st s (L.curW s) sched.TS_RESTART) _) ⦃ _ ⦄
                            obtain ⟨xct, hkct, hst_ok, hst_spec, E1, -, hos1, -, -⟩ :=
                              C.E.restartA Pl Y hrun hcur hvs hvc_st
                            rw [hst_ok, bind_ok]
                            have hJ1_a2 : JAtZAX (L := L) AR Z (L.wr s (stA (L.curW s)) sched.TS_RESTART) a2
                                (stUpdA σ σ.curThread xct .restart) m :=
                              ⟨{ E1.j.1 with ar := hAR2 }, E1.j.2⟩
                            have X1 := vcpuXferStateA_of_restartA C hCar hF hR hU hAR2 hkct hJ1_a2 hos1
                            have hfa1 : ∀ q, FootA (L := L) Z (L.wr s (stA (L.curW s)) sched.TS_RESTART) q → Aligned q :=
                              fun q hq => C.hfa q (by simpa [FootA_wr_eqA] using hq)
                            have hIdle1 : ∀ c ∈ Z.Cs,
                                L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)
                                  (L.nodeAt (L.wr s (stA (L.curW s)) sched.TS_RESTART) c layout.node.IDLE_THREAD) ∈ Z.T := by
                              intro c hc
                              have hta : TcbAddr (L.curW s) := hU.tcb_al (L.curW s) hcurT
                              have hst_al : Aligned (stA (L.curW s)) := by
                                rw [stA_eq]; apply aligned_wa (by unfold Aligned; have := hta.align; omega); decide
                              have hal_idle : Aligned (L.nodeAt s c layout.node.IDLE_THREAD) :=
                                C.hfa _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
                              have hne_idle : L.nodeAt s c layout.node.IDLE_THREAD ≠ stA (L.curW s) := by
                                rw [stA_eq]
                                exact (node_ne_field (C.E.sq.nodes c hc) (by simp [layout.node.IDLE_THREAD])
                                  C.E.sq.curT hta (by decide))
                              rw [nodeAt_wrA, mem_wr_neA hst_al hal_idle hne_idle.symm]; exact C.hIdleT c hc
                            have huf1 : ∀ k < 128, inUserFrame (bufAddr (specPtr frame) k) (stUpdA σ σ.curThread xct .restart) := by
                              intro k hk
                              have hq := hUbUser _ (hWin.2 k hk)
                              rw [specPtr_wa_wordA (by have := hWin.1; omega)] at hq
                              rcases hq with ⟨sz, hkb⟩
                              refine ⟨sz, ?_⟩
                              unfold stUpdA setObjA; dsimp only
                              rw [Function.update_of_ne (fun e => by rw [e, hkct] at hkb; cases hkb)]
                              exact hkb
                            refine WP.spec_bind (read_state_to_frame_refinesA X1 hP hU
                              hCs128 hcpu128
                              hfa1 C.hsub hIdle1 C.hvc hWin huf1) ?_
                            rintro s4 ⟨σ4, hsp4, X4, -, -, -, -, -⟩
                            rw [WP.spec_ok]
                            have hd : (decodeVcpuStateTransfer (Z := Unit) (specPtr vc)
                                ((offset :: mask :: rest2).map UScalar.bv) (ep :: rest_ex) true).run σ =
                                ({(.ok (.stateTransfer (specPtr vc) (specPtr frame) mask.bv true (0, [])), σ)}, False) := by
                              unfold decodeVcpuStateTransfer
                              rw [ndE_whenE_false hnot_trunc, ndE_whenE_false (by simpa [the] using hokm)]
                              simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, the, hfrd, hsw_some]
                              unfold NonDetE.whenE; rw [if_neg hnot_bad_cap, ndE_pure_bindA]
                              dsimp only [swOpt]; rw [← hsize1_bv, if_neg hsw_ok, ← hsp_frame]; dsimp only
                              rw [if_neg (fun h => h.1 trivial)]; rfl
                            refine ⟨.vcpu (.stateTransfer (specPtr vc) (specPtr frame) mask.bv true (0, [])),
                              liftME_vcpu_okA hd, stUpdA σ σ.curThread xct .restart, hst_spec, σ4, [], ?_,
                              Or.inl ⟨Z, X4.j, X4.tr, fun _ => X4.car⟩⟩
                            unfold fl4ArchPerformInvocation NonDetE.liftE
                            change (Except.ok [], σ4) ∈ ((fl4PerformVcpuInv _ >>= _) _).1
                            rw [nd_bind_oneSc (fl4PerformVcpuInv_stateTransfer_oneA X1.vcpu.arch _ _ _ true _ hsp4)]
                            exact Set.mem_singleton _
                  by_cases htf : to_frame = true
                  · rw [if_pos htf]
                    by_cases hnrw : (rights != capability.VM_READ_WRITE) = true
                    · rw [if_pos hnrw]
                      unfold error.invalid_cap; rw [bind_ok, WP.spec_ok]
                      have hnrw' : vmRightsOfA rights ≠ vmReadWrite :=
                        fun e => by have := hrw_iff.2 e; simp [this] at hnrw
                      have hd : (decodeVcpuStateTransfer (Z := Unit) (specPtr vc)
                          ((offset :: mask :: rest2).map UScalar.bv) (ep :: rest_ex) to_frame).run σ =
                          ({(.error (.invalidCapability 1), σ)}, False) := by
                        unfold decodeVcpuStateTransfer
                        rw [ndE_whenE_false hnot_trunc, ndE_whenE_false (by simpa [the] using hokm)]
                        simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, the, hfrd, hsw_some]
                        unfold NonDetE.whenE; rw [if_pos (Or.inr (Or.inr ⟨htf, hnrw'⟩))]; exact ndE_throw_bind _ _ _
                      exact ⟨rfl, hAR, .invalidCapability 1, liftME_vcpu_errA hd, Or.inr ⟨1#u64, rfl, rfl⟩⟩
                    · rw [if_neg hnrw]
                      have hrw' : vmRightsOfA rights = vmReadWrite := by
                        apply hrw_iff.1; by_contra hne; exact hnrw (bne_iff_ne.2 hne)
                      exact hBody (fun h => h.2 hrw')
                  · rw [if_neg htf]
                    exact hBody (fun h => htf h.1)
            | PageTable p m asid va =>
              rw [hc_eq] at habs
              cases m
              · exact hInvCap1 (Or.inl (by rw [← habs]; rfl))
              · cases hep1 : ep.1 with
                | archObjectCap ac =>
                  cases ac with
                  | pageTableCap _ _ _ => exact hInvCap1 (Or.inl (by rw [hep1]; rfl))
                  | _ => rw [hep1] at habs; cases habs
                | _ => rw [hep1] at habs; cases habs
            | _ =>
              rw [hc_eq] at habs hwf
              dsimp only
              first
              | exact False.elim hwf
              | exact hInvCap1 (Or.inl (by rw [← habs]; rfl))

/-- **Label 67 (`ARMVCPUReadState`)** on `VcpuTopPostA`. -/
theorem vcpu_read_state_jA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb Ub : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {s : S} {a : A} {σ : State Unit} {m : Fl4SpecA64.McState} {vc : U64}
    (C : VcpuDecCtxA (L := L) (ar := ar) AR Z H OS U Ac Pp Tb Ub Lv ia ie s a σ m vc)
    (hCar : CarryA Z (L.mem s) σ)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hAR : AR a Z.hw)
    (hF : FrameMemRelA Z OS Ub (L.ksb s) (L.mem s) σ.machineState.underlyingMemory)
    (hR : TcbRegsRelA (L.mem s) σ Z.T)
    (hU : UbFootDisjA Z OS Ub)
    (hUbUser : ∀ q ∈ Ub, inUserFrame (specPtr q) σ)
    (hksTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ o : U64, o.val < ksSizeA → wa t K ≠ wa (L.ksb s) o)
    (hSlotTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ y, SlotWA Z.th y → wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (Pl : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    {length buf : U64} {args : List U64} {ex : Array obj.Slot 3#usize}
    {extras : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)}
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) (w : U64), args[i.val]? = some w → msg.syscall_arg st s (L.curW s) buf i = ok w)
    (hEx : ExtraOKA Z.th (L.mem s) ex extras)
    (hExSlot : extras ≠ [] → exAtA ex 0 ≠ 0#u64 ∧ exAtA ex 0 ∈ OS)
    (hExNotS2 : ∀ p sz r d mp asid va,
      capAtA (L.mem s) (exAtA ex 0) ≠ .Frame p sz r d mp true asid va)
    (call : Bool) :
    vcpu.decode_state_transfer st ar s a vc length buf ex true ⦃ res =>
      VcpuTopPostA (L := L) AR Z OS m call σ
        ((NonDetE.liftME Fl4ArchInvocation.vcpu <|
          decodeVcpuStateTransfer (Z := Unit) (specPtr vc) (args.map UScalar.bv) extras true).run σ) s res ⦄ :=
  vcpu_state_transfer_jA C hCar hP hAK hAR hF hR hU hUbUser hksTcb hSlotTcb Pl Y hrun hcur hvs
    hlen hargs hEx hExSlot hExNotS2 true call

/-- **Label 68 (`ARMVCPUWriteState`)** on `VcpuTopPostA`. -/
theorem vcpu_write_state_jA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb Ub : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {s : S} {a : A} {σ : State Unit} {m : Fl4SpecA64.McState} {vc : U64}
    (C : VcpuDecCtxA (L := L) (ar := ar) AR Z H OS U Ac Pp Tb Ub Lv ia ie s a σ m vc)
    (hCar : CarryA Z (L.mem s) σ)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hAR : AR a Z.hw)
    (hF : FrameMemRelA Z OS Ub (L.ksb s) (L.mem s) σ.machineState.underlyingMemory)
    (hR : TcbRegsRelA (L.mem s) σ Z.T)
    (hU : UbFootDisjA Z OS Ub)
    (hUbUser : ∀ q ∈ Ub, inUserFrame (specPtr q) σ)
    (hksTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ o : U64, o.val < ksSizeA → wa t K ≠ wa (L.ksb s) o)
    (hSlotTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ y, SlotWA Z.th y → wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (Pl : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    {length buf : U64} {args : List U64} {ex : Array obj.Slot 3#usize}
    {extras : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)}
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) (w : U64), args[i.val]? = some w → msg.syscall_arg st s (L.curW s) buf i = ok w)
    (hEx : ExtraOKA Z.th (L.mem s) ex extras)
    (hExSlot : extras ≠ [] → exAtA ex 0 ≠ 0#u64 ∧ exAtA ex 0 ∈ OS)
    (hExNotS2 : ∀ p sz r d mp asid va,
      capAtA (L.mem s) (exAtA ex 0) ≠ .Frame p sz r d mp true asid va)
    (call : Bool) :
    vcpu.decode_state_transfer st ar s a vc length buf ex false ⦃ res =>
      VcpuTopPostA (L := L) AR Z OS m call σ
        ((NonDetE.liftME Fl4ArchInvocation.vcpu <|
          decodeVcpuStateTransfer (Z := Unit) (specPtr vc) (args.map UScalar.bv) extras false).run σ) s res ⦄ :=
  vcpu_state_transfer_jA C hCar hP hAK hAR hF hR hU hUbUser hksTcb hSlotTcb Pl Y hrun hcur hvs
    hlen hargs hEx hExSlot hExNotS2 false call

end decode_xfer

end

end Fl4ProofsA64.P3.Vcpu
