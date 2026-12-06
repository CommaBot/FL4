/-
P3 (aarch64, A64-P3 S4 W4): **Label 69 (`ARMVCPURun`) and guest-exit handlers
(`handle_vcpu_run_exit` / `handle_vcpu_run_vppi`) refinement**:
- `VcpuStage2RootA`: `[P]` Stage-2 root-switch premise for `vspace.set_stage2_root`
  (leaves `Store S` and Stage-1 `HwRootA` unchanged).
- `VcpuXferStateA.write_owner_cpu`: `vc.OWNER_CPU := cur_cpu + 1` framing (concrete-only,
  spec unchanged).
- `VcpuXferStateA.write_vppi_masked_bit0`: `vc.VPPI_MASKED |= 1` lockstep with setting
  `vcpuVppiMasked .vppiEventIRQ_VTimer := true`.
- `VcpuXferStateA.enter_run_vm`: lockstep `RUN_CALLER`/`RUN_OFFSET`/`RUN_OUT_MASK`/`RUN_VCPU`,
  `vspace.set_stage2_root`, and `sched.set_thread_state ... TS_RUNNING_VM`.
- `vcpu_run_jA`: `vcpu.decode_run` (label 69 `ARMVCPURun`) on `VcpuTopPostA`.
- `vcpu_run_exit_jA` & `vcpu_run_vppi_jA`: pre-`syscall.finish` bodies of
  `syscall.handle_vcpu_run_exit` and `syscall.handle_vcpu_run_vppi` against `fl4HandleVcpuRunExit`.

Named premises: `[P] VcpuPlatAgreeA ar`, `[P] VcpuArchKeepsA ar AR`, `[P] VcpuVmRootA st ar AR`,
`[P] VcpuStage2RootA st ar AR`, `[P] NowAgreeA ar Clock` (for guest exits),
`[S]` local-core `remote_tcb_stall` affinity.
-/
import Fl4ProofsA64.P3.VcpuCheckJA
import Fl4ProofsA64.P3.ScTimeA
import Fl4ProofsA64.P3.ScCheckA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched
open Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

private theorem runVcpuA_eq (t : U64) : runVcpuA t = wa t 3672#u64 := rfl

/-- `[P]` Architecture Stage-2 root-switch premise for `vspace.set_stage2_root`: leaves `Store S`
unchanged and preserves Stage-1 `AR a h`. -/
structure VcpuStage2RootA {S : Type} (st : machine.Store S) {A : Type} (ar : machine.Arch A)
    (AR : A → HwRootA → Prop) : Prop where
  set_stage2_root : ∀ s a h (t : U64), AR a h →
    vspace.set_stage2_root st ar s a t ⦃ r => r.1 = s ∧ AR r.2 h ⦄

section run_helpers
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

private theorem aligned_of_wa24A {c : U64} (h : Aligned (wa c 24#u64)) : Aligned c := by
  unfold Aligned at h ⊢
  rw [wa_valP] at h
  have hm : (c.val + 24) % 2 ^ 64 % 8 = (c.val + 24) % 8 := Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)
  have h24 : (24#u64).val = 24 := rfl
  rw [h24] at h; omega

private theorem writesIn_reflA {s : S} {W : U64 → Prop} : WritesIn st s s W :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

private theorem writesIn_trans1A {s s1 s2 : S} {W : U64 → Prop}
    (h1 : WritesIn st s s1 W) (h2 : WritesIn st s1 s2 W) : WritesIn st s s2 W :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun b hb hnw => (h2.2.2 b hb hnw).trans (h1.2.2 b hb hnw)⟩

private theorem writesIn_wr1A {s : S} {q v : U64} {W : U64 → Prop} (hal : Aligned q) (hq : W q) :
    WritesIn st s (L.wr s q v) W :=
  ⟨L.ksb_wr _ _ _, L.cpu_wr _ _ _, fun b hb hnw => mem_wr_neA hal hb (fun e => hnw (e ▸ hq))⟩

theorem vc_off_ne {Z : XSetsA} {OS Ub : Set U64} {ksb : U64}
    (P : VcPlacedA Z OS Ub ksb) {v1 v2 : U64} (hv1 : v1 ∈ Z.V) (hv2 : v2 ∈ Z.V)
    {o1 o2 : U64} (ho1 : o1.val < 4096) (ho2 : o2.val < 4096)
    (hne : v1 = v2 → o1 ≠ o2) : wa v1 o1 ≠ wa v2 o2 := by
  by_cases h : v1 = v2
  · subst h; exact P.same_vcpu_ne hv1 ho1 ho2 (hne rfl)
  · exact P.disj_vcpu hv1 hv2 h ho1 ho2

theorem nodeAt_valA (s : S) (c o : U64) :
    (L.nodeAt s c o).val = ((L.ksb s).val + 223488 + c.val * 4288 + o.val) % 2 ^ 64 := by
  unfold LawfulStore.nodeAt
  rw [wa_valP, wa_valP, wa_valP, wm_valP]
  have h1 : (223488#u64).val = 223488 := rfl
  have h2 : (4288#u64).val = 4288 := rfl
  rw [h1, h2]
  simp only [Nat.mod_add_mod, Nat.add_mod_mod]

theorem updKSc_idA {σ : State Unit} {p : ObjRef} {o : KernelObject}
    (hk : σ.kheap p = some o) : updKSc σ p o = σ := by
  cases σ with | mk a ex =>
    cases a
    unfold updKSc; dsimp only
    congr 1; congr 1
    funext q; by_cases hq : q = p
    · subst hq; rw [Function.update_self]; exact hk.symm
    · exact Function.update_of_ne hq _ _

theorem updKSc_commA (σ : State Unit) {p q : ObjRef} {o1 o2 : KernelObject} (hne : p ≠ q) :
    updKSc (updKSc σ p o1) q o2 = updKSc (updKSc σ q o2) p o1 := by
  cases σ with | mk a ex =>
    cases a; unfold updKSc; dsimp only; rw [Function.update_comm hne]

private theorem updKSc_idemA (σ : State Unit) {p : ObjRef} {o1 o2 : KernelObject} :
    updKSc (updKSc σ p o1) p o2 = updKSc σ p o2 := by
  cases σ with | mk a ex =>
    cases a; unfold updKSc; dsimp only; rw [Function.update_idem]

private theorem wa_zeroA (x : U64) : wa x 0#u64 = x := by
  apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]

private theorem frameSize_bits_eqA (sz : capability.FrameSize) :
    capability.FrameSize.bits sz = ok ⟨BitVec.ofNat 64 (frameBitsA sz)⟩ ∧
    frameBitsA sz = pageBitsForSize (frameSizeOfA sz) ∧
    frameBitsA sz < 64 := by
  cases sz <;>
    exact ⟨by unfold capability.FrameSize.bits frameBitsA; rfl,
           by unfold frameBitsA frameSizeOfA pageBitsForSize; rfl,
           by unfold frameBitsA; decide⟩

/-- `sched.set_thread_state ... TS_RUNNING_VM` on a bound thread with an active SC out of the
release queue performs a single state-word write. -/
theorem set_thread_state_vm_wrA {s : S} {t : U64} (hta : TcbAddr t)
    (hsc : L.mem s (scA t) ≠ 0#u64) (hrm : L.rmax s (L.mem s (scA t)) ≠ 0#u64)
    (hiq : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)
    (hma : Aligned (maxA (L.mem s (scA t)))) (hmx : stA t ≠ maxA (L.mem s (scA t))) :
    sched.set_thread_state st s t sched.TS_RUNNING_VM = ok (L.wr s (stA t) sched.TS_RUNNING_VM) := by
  have sA : Aligned (stA t) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  have aS : Aligned (scA t) := field_aligned (K := 3464#u64) hta (by simp) (by simp)
  have aQ : Aligned (inqA t) := field_aligned (K := 3592#u64) hta (by simp) (by simp)
  have nsc : stA t ≠ scA t := by
    rw [stA_eq]; exact field_ne (K2 := 3464#u64) hta hta (by simp) (by simp) (fun _ => by simp)
  have niq : stA t ≠ inqA t := by
    rw [stA_eq]; exact field_ne (K2 := 3592#u64) hta hta (by simp) (by simp) (fun _ => by simp)
  have hs : sched.is_schedulable st (L.wr s (stA t) sched.TS_RUNNING_VM) t = ok true := by
    apply is_schedA
    · rw [L.mem_wr_same sA]; exact Or.inr (Or.inr rfl)
    · rw [mem_wr_ne' sA aS nsc]; exact hsc
    · rw [mem_wr_ne' sA aQ niq]; exact hiq
    · rw [mem_wr_ne' sA aS nsc]
      show L.mem _ (maxA _) ≠ 0#u64
      rw [mem_wr_ne' sA hma hmx]; exact hrm
  unfold sched.set_thread_state
  rw [eq_of_spec_fd (obj.Tcb.set_state.spec (L := L) s t _)]
  simp only [bind_ok]
  exact schedule_tcb_sch _ _ hs

/-- Writing `vc.OWNER_CPU := wa (L.cpu s) 1#u64` preserves `VcpuXferStateA` with `σ` unchanged. -/
theorem VcpuXferStateA.write_owner_cpu {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hExt : ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b)
    (hSw : ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
      b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    {vc : U64} (hvc : vc ∈ Z.V) :
    let me := wa (L.cpu s) 1#u64
    let s' := L.wr s (wa vc 8#u64) me
    VcpuXferStateA (L := L) AR Z OS Ub m a s' σ ∧
    VcpuRunPresA L Z OS s s' σ σ := by
  dsimp only
  set me := wa (L.cpu s) 1#u64
  set s' := L.wr s (wa vc 8#u64) me
  have hal_ow : Aligned (wa vc 8#u64) := aligned_wa (X.vcpu.place.vc_al hvc) 8#u64 (by decide)
  have hpage_ow : VcPage Z.V (wa vc 8#u64) := ⟨vc, hvc, 8#u64, by decide, by decide, rfl⟩
  have hWvc : ∀ b, b = wa vc 8#u64 → VcPage Z.V b ∧ ∀ v ∈ Z.V, b ≠ v ∧ b ≠ wa v 24#u64 := by
    rintro b rfl
    refine ⟨hpage_ow, fun v hv => ⟨?_, ?_⟩⟩
    · rw [← wa_zeroA v]; exact vc_off_ne X.vcpu.place hvc hv (by decide) (by decide) (fun _ => by decide)
    · exact vc_off_ne X.vcpu.place hvc hv (by decide) (by decide) (fun _ => by decide)
  obtain ⟨v0, hkv0, -, -⟩ := X.vcpu.core.obj vc hvc
  have hw : WritesIn st s s' (fun b => b = wa vc 8#u64) :=
    writesIn_wr1A hal_ow rfl
  obtain ⟨hJ', hTr', hCarF⟩ := vcpuNonLinkWr_frameA X.j X.tr X.vcpu.place hCs hcpu hExt hSw hfa
    hw hWvc hvc hkv0 rfl rfl hsub
  rw [updKSc_idA hkv0] at hJ' hCarF
  have hCar' := hCarF X.car
  have hme_le : me.val ≤ 128 := by
    have : me.val = ((L.cpu s).val + 1) % 2 ^ 64 := wa_valP (L.cpu s) 1#u64
    rw [this, Nat.mod_eq_of_lt (by omega)]; omega
  have hvc_ne : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → o ≠ 8#u64 →
      L.mem s' (wa v o) = L.mem s (wa v o) := fun v hv o ho ho8 hne =>
    mem_wr_neA hal_ow (aligned_wa (X.vcpu.place.vc_al hv) o ho8)
      (vc_off_ne X.vcpu.place hvc hv (by decide) ho (fun _ e => hne e.symm))
  have htcb_eq : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s' (wa t o) = L.mem s (wa t o) := fun t ht o ho ho8 =>
    mem_wr_neA hal_ow (aligned_wa (X.vcpu.place.al_t t ht) o ho8)
      (X.vcpu.place.disj_tcb vc hvc t ht 8#u64 o (by decide) ho)
  have hV' : VcpuRelA (L := L) Z OS Ub s' σ := by
    refine ⟨hJ'.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, X.vcpu.arch,
      by rw [L.ksb_wr]; exact X.vcpu.place⟩
    · intro v hv
      by_cases hveq : v = vc
      · subst hveq; rw [L.mem_wr_same hal_ow]; exact hme_le
      · rw [mem_wr_neA hal_ow (aligned_wa (X.vcpu.place.vc_al hv) 8#u64 (by decide))
          (vc_off_ne X.vcpu.place hvc hv (by decide) (by decide) (fun e => absurd e.symm hveq))]
        exact X.vcpu.owner v hv
    · intro v hv x hkx; rw [hvc_ne v hv 16#u64 (by decide) (by decide) (by decide)]; exact X.vcpu.vppi v hv x hkx
    · intro v hv x hkx; rw [hvc_ne v hv 32#u64 (by decide) (by decide) (by decide)]; exact X.vcpu.runOff v hv x hkx
    · intro v hv x hkx; rw [hvc_ne v hv 40#u64 (by decide) (by decide) (by decide)]; exact X.vcpu.runOut v hv x hkx
    · intro v hv x hkx i hi
      have hlt : (vcpuRegOffA i).val < 4096 := by rw [vcpuRegOffA_val hi]; omega
      have h8 : (vcpuRegOffA i).val % 8 = 0 := by rw [vcpuRegOffA_val hi]; omega
      have hne : vcpuRegOffA i ≠ 8#u64 := fun e => by
        have hv8 : (8#u64).val = 8 := rfl
        have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi, hv8] at this; omega
      rw [vcpuRegWA, hvc_ne v hv (vcpuRegOffA i) hlt h8 hne]; exact X.vcpu.regs v hv x hkx i hi
    · intro v hv t ht hne
      rw [← wa_zeroA v, hvc_ne v hv 0#u64 (by decide) (by decide) (by decide), wa_zeroA] at ht
      obtain ⟨htT, htv⟩ := X.vcpu.bind_v2t v hv t ht hne
      exact ⟨htT, by rw [htcb_eq t htT 3664#u64 (by decide) (by decide)]; exact htv⟩
    · intro t ht v hv hne
      rw [htcb_eq t ht 3664#u64 (by decide) (by decide)] at hv
      obtain ⟨hvV, hvt⟩ := X.vcpu.bind_t2v t ht v hv hne
      exact ⟨hvV, by rw [← wa_zeroA v, hvc_ne v hvV 0#u64 (by decide) (by decide) (by decide), wa_zeroA]; exact hvt⟩
    · intro v hv c hc hne
      rw [hvc_ne v hv 24#u64 (by decide) (by decide) (by decide)] at hc
      obtain ⟨hcT, hcv⟩ := X.vcpu.run_v2c v hv c hc hne
      exact ⟨hcT, by rw [runVcpuA_eq, htcb_eq c hcT 3672#u64 (by decide) (by decide), ← runVcpuA_eq]; exact hcv⟩
    · intro c hc v hv hne
      rw [runVcpuA_eq, htcb_eq c hc 3672#u64 (by decide) (by decide), ← runVcpuA_eq] at hv
      obtain ⟨hvV, hvc'⟩ := X.vcpu.run_c2v c hc v hv hne
      exact ⟨hvV, by rw [hvc_ne v hvV 24#u64 (by decide) (by decide) (by decide)]; exact hvc'⟩
    · intro c hc hne
      rw [runVcpuA_eq, htcb_eq c hc 3672#u64 (by decide) (by decide), ← runVcpuA_eq] at hne
      rw [stA_eq, htcb_eq c hc 3328#u64 (by decide) (by decide), ← stA_eq]
      exact X.vcpu.run_state c hc hne
    · intro t ht hne
      rw [htcb_eq t ht 3664#u64 (by decide) (by decide)] at hne
      rw [runVcpuA_eq, htcb_eq t ht 3672#u64 (by decide) (by decide), ← runVcpuA_eq]
      exact X.vcpu.bind_run_disj t ht hne
    · intro c hc
      have hnd : L.nodeAt s' c layout.node.IDLE_THREAD = L.nodeAt s c layout.node.IDLE_THREAD :=
        nodeAt_of_ksb (L.ksb_wr _ _ _) c layout.node.IDLE_THREAD
      have hal_i : Aligned (L.nodeAt s c layout.node.IDLE_THREAD) :=
        hfa _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
      have hne_i : wa vc 8#u64 ≠ L.nodeAt s c layout.node.IDLE_THREAD := fun e =>
        not_footA_of_vcNonLinkA X.vcpu.place X.j.1.ksFit hCs hcpu hExt hSw hpage_ow (hWvc _ rfl).2
          (e ▸ FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
      have hid : L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) := by
        rw [hnd]; exact mem_wr_neA hal_ow hal_i hne_i
      rw [hid, htcb_eq _ (hIdleT c hc) 3664#u64 (by decide) (by decide),
          runVcpuA_eq, htcb_eq _ (hIdleT c hc) 3672#u64 (by decide) (by decide), ← runVcpuA_eq]
      exact X.vcpu.idle_no_vcpu c hc
    · intro v hv hact
      rw [← wa_zeroA v, hvc_ne v hv 0#u64 (by decide) (by decide) (by decide), wa_zeroA,
          hvc_ne v hv 24#u64 (by decide) (by decide) (by decide)] at hact
      obtain ⟨y, hy, hcap⟩ := X.vcpu.live v hv hact
      have hdisj := X.vcpu.place.disj_os _ hpage_ow y hy
      have hal_y := X.vcpu.place.al_os y hy
      refine ⟨y, hy, ?_⟩
      unfold capAtA
      rw [mem_wr_neA hal_ow hal_y hdisj.1,
          mem_wr_neA hal_ow (aligned_wa hal_y 8#u64 (by decide)) hdisj.2.1]
      exact hcap
  have hF' : FrameMemRelA Z OS Ub (L.ksb s') (L.mem s') σ.machineState.underlyingMemory :=
    ⟨X.fmem.aligned,
     fun q hq => by
       rw [mem_wr_neA hal_ow (X.fmem.aligned q hq) (fun e => X.vcpu.place.disj_ub _ hpage_ow (e ▸ hq))]
       exact X.fmem.agree q hq,
     fun y hy ptr sz r mp s2 asid va hcap => by
       have hal_y := X.vcpu.place.al_os y hy
       have hdisj := X.vcpu.place.disj_os _ hpage_ow y hy
       have hcap0 : capAtA (L.mem s) y = .Frame ptr sz r false mp s2 asid va := by
         unfold capAtA at hcap ⊢
         rwa [mem_wr_neA hal_ow hal_y hdisj.1,
              mem_wr_neA hal_ow (aligned_wa hal_y 8#u64 (by decide)) hdisj.2.1] at hcap
       exact X.fmem.frames y hy ptr sz r mp s2 asid va hcap0,
     X.fmem.disj_os, X.fmem.disj_slots, X.fmem.disj_tcb, X.fmem.disj_sc,
     by rw [L.ksb_wr]; exact X.fmem.disj_ks⟩
  have hR' : TcbRegsRelA (L.mem s') σ Z.T := fun t ht x hkx r => by
    obtain ⟨hK, hreg⟩ := regA_eq_wa_KA t r
    rw [hreg, htcb_eq t ht _ (by have := regIdxA_lt r; omega) (by omega), ← hreg]
    exact X.regs t ht x hkx r
  refine ⟨⟨hJ', hTr', hCar', hV', hF', hR'⟩, ?_⟩
  refine ⟨fun y hy => ?_, fun t ht => ?_, fun c hc => ?_, fun c hc => ?_, fun _ h => h, fun u hu h => ?_⟩
  · have hal_y := X.vcpu.place.al_os y hy
    have hdisj := X.vcpu.place.disj_os _ hpage_ow y hy
    exact ⟨mem_wr_neA hal_ow hal_y hdisj.1,
           mem_wr_neA hal_ow (aligned_wa hal_y 8#u64 (by decide)) hdisj.2.1,
           mem_wr_neA hal_ow (aligned_wa hal_y 16#u64 (by decide)) hdisj.2.2.1,
           mem_wr_neA hal_ow (aligned_wa hal_y 24#u64 (by decide)) hdisj.2.2.2⟩
  · exact ⟨by rw [inqA_eq, htcb_eq t ht 3592#u64 (by decide) (by decide), ← inqA_eq],
           by rw [scA_eq, htcb_eq t ht 3464#u64 (by decide) (by decide), ← scA_eq]⟩
  · have hal_c : Aligned (maxA c) := by
      rw [maxA_eqA]; exact aligned_wa (aligned_of_wa24A (hfa _ (FootA.nslot _ (FootNA.sc c hc)))) 72#u64 (by decide)
    rw [maxA_eqA] at hal_c ⊢
    exact mem_wr_neA hal_ow hal_c (X.vcpu.place.disj_sc vc hvc c hc 8#u64 72#u64 (by decide) (by decide))
  · have hnd : L.nodeAt s' c layout.node.IDLE_THREAD = L.nodeAt s c layout.node.IDLE_THREAD :=
      nodeAt_of_ksb (L.ksb_wr _ _ _) c layout.node.IDLE_THREAD
    have hal_i : Aligned (L.nodeAt s c layout.node.IDLE_THREAD) :=
      hfa _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
    have hne_i : wa vc 8#u64 ≠ L.nodeAt s c layout.node.IDLE_THREAD := fun e =>
      not_footA_of_vcNonLinkA X.vcpu.place X.j.1.ksFit hCs hcpu hExt hSw hpage_ow (hWvc _ rfl).2
        (e ▸ FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
    rw [hnd]; exact mem_wr_neA hal_ow hal_i hne_i
  · rwa [runVcpuA_eq, htcb_eq u hu 3672#u64 (by decide) (by decide), ← runVcpuA_eq] at h

/-- Setting bit 0 of `vc.VPPI_MASKED` locksteps with setting `vcpuVppiMasked .vppiEventIRQ_VTimer := true`
and preserves `VcpuXferStateA` and `VcpuRunPresA`. -/
theorem VcpuXferStateA.write_vppi_masked_bit0 {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hExt : ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b)
    (hSw : ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
      b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    {vc : U64} (hvc : vc ∈ Z.V)
    {v0 : Vcpu} (hkv0 : σ.kheap (specPtr vc) = some (.archObj (.vcpu v0))) :
    let s' := L.wr s (wa vc 16#u64) (L.mem s (wa vc 16#u64) ||| 1#u64)
    let v1 := { v0 with vcpuVppiMasked := Function.update v0.vcpuVppiMasked .vppiEventIRQ_VTimer true }
    let σ' := updKSc σ (specPtr vc) (.archObj (.vcpu v1))
    VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ∧
    VcpuRunPresA L Z OS s s' σ σ' := by
  dsimp only
  set s' := L.wr s (wa vc 16#u64) (L.mem s (wa vc 16#u64) ||| 1#u64)
  set v1 := { v0 with vcpuVppiMasked := Function.update v0.vcpuVppiMasked .vppiEventIRQ_VTimer true }
  set σ' := updKSc σ (specPtr vc) (.archObj (.vcpu v1))
  have hal_vp : Aligned (wa vc 16#u64) := aligned_wa (X.vcpu.place.vc_al hvc) 16#u64 (by decide)
  have hpage_vp : VcPage Z.V (wa vc 16#u64) := ⟨vc, hvc, 16#u64, by decide, by decide, rfl⟩
  have hWvc : ∀ b, b = wa vc 16#u64 → VcPage Z.V b ∧ ∀ v ∈ Z.V, b ≠ v ∧ b ≠ wa v 24#u64 := by
    rintro b rfl
    refine ⟨hpage_vp, fun v hv => ⟨?_, ?_⟩⟩
    · rw [← wa_zeroA v]; exact vc_off_ne X.vcpu.place hvc hv (by decide) (by decide) (fun _ => by decide)
    · exact vc_off_ne X.vcpu.place hvc hv (by decide) (by decide) (fun _ => by decide)
  have hw : WritesIn st s s' (fun b => b = wa vc 16#u64) :=
    ⟨L.ksb_wr _ _ _, L.cpu_wr _ _ _, fun b hb hnw => mem_wr_neA hal_vp hb (fun e => hnw e.symm)⟩
  obtain ⟨hJ', hTr', hCarF⟩ := vcpuNonLinkWr_frameA (v' := v1) X.j X.tr X.vcpu.place hCs hcpu hExt hSw hfa
    hw hWvc hvc hkv0 rfl rfl hsub
  have hCar' := hCarF X.car
  have hvc_ne : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → o ≠ 16#u64 →
      L.mem s' (wa v o) = L.mem s (wa v o) := fun v hv o ho ho8 hne =>
    mem_wr_neA hal_vp (aligned_wa (X.vcpu.place.vc_al hv) o ho8)
      (vc_off_ne X.vcpu.place hvc hv (by decide) ho (fun _ e => hne e.symm))
  have htcb_eq : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s' (wa t o) = L.mem s (wa t o) := fun t ht o ho ho8 =>
    mem_wr_neA hal_vp (aligned_wa (X.vcpu.place.al_t t ht) o ho8)
      (X.vcpu.place.disj_tcb vc hvc t ht 16#u64 o (by decide) ho)
  have hV' : VcpuRelA (L := L) Z OS Ub s' σ' := by
    refine ⟨hJ'.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, X.vcpu.arch,
      by rw [L.ksb_wr]; exact X.vcpu.place⟩
    · intro v hv; rw [hvc_ne v hv 8#u64 (by decide) (by decide) (by decide)]; exact X.vcpu.owner v hv
    · intro v hv x hkx
      by_cases hveq : v = vc
      · subst v
        rw [updKSc_same] at hkx
        have hx : x = v1 := ArchKernelObj.vcpu.inj (KernelObject.archObj.inj (Option.some.inj hkx.symm))
        subst hx
        rw [L.mem_wr_same hal_vp, X.vcpu.vppi vc hvc v0 hkv0]
        simp only [v1, Function.update_self]
        cases v0.vcpuVppiMasked .vppiEventIRQ_VTimer <;> decide
      · have hne_p : specPtr v ≠ specPtr vc := fun e => hveq (specPtr_inj e)
        rw [updKSc_other _ hne_p] at hkx
        rw [mem_wr_neA hal_vp (aligned_wa (X.vcpu.place.vc_al hv) 16#u64 (by decide))
          (vc_off_ne X.vcpu.place hvc hv (by decide) (by decide) (fun e => absurd e.symm hveq))]
        exact X.vcpu.vppi v hv x hkx
    · intro v hv x hkx
      rw [hvc_ne v hv 32#u64 (by decide) (by decide) (by decide)]
      by_cases hveq : v = vc
      · subst v; rw [updKSc_same] at hkx
        have hx : x = v1 := ArchKernelObj.vcpu.inj (KernelObject.archObj.inj (Option.some.inj hkx.symm))
        subst hx; exact X.vcpu.runOff vc hvc v0 hkv0
      · rw [updKSc_other _ (fun e => hveq (specPtr_inj e))] at hkx; exact X.vcpu.runOff v hv x hkx
    · intro v hv x hkx
      rw [hvc_ne v hv 40#u64 (by decide) (by decide) (by decide)]
      by_cases hveq : v = vc
      · subst v; rw [updKSc_same] at hkx
        have hx : x = v1 := ArchKernelObj.vcpu.inj (KernelObject.archObj.inj (Option.some.inj hkx.symm))
        subst hx; exact X.vcpu.runOut vc hvc v0 hkv0
      · rw [updKSc_other _ (fun e => hveq (specPtr_inj e))] at hkx; exact X.vcpu.runOut v hv x hkx
    · intro v hv x hkx i hi
      have hlt : (vcpuRegOffA i).val < 4096 := by rw [vcpuRegOffA_val hi]; omega
      have h8 : (vcpuRegOffA i).val % 8 = 0 := by rw [vcpuRegOffA_val hi]; omega
      have hne : vcpuRegOffA i ≠ 16#u64 := fun e => by
        have hv16 : (16#u64).val = 16 := rfl
        have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi, hv16] at this; omega
      rw [vcpuRegWA, hvc_ne v hv (vcpuRegOffA i) hlt h8 hne]
      by_cases hveq : v = vc
      · subst v; rw [updKSc_same] at hkx
        have hx : x = v1 := ArchKernelObj.vcpu.inj (KernelObject.archObj.inj (Option.some.inj hkx.symm))
        subst hx; exact X.vcpu.regs vc hvc v0 hkv0 i hi
      · rw [updKSc_other _ (fun e => hveq (specPtr_inj e))] at hkx; exact X.vcpu.regs v hv x hkx i hi
    · intro v hv t ht hne
      rw [← wa_zeroA v, hvc_ne v hv 0#u64 (by decide) (by decide) (by decide), wa_zeroA] at ht
      obtain ⟨htT, htv⟩ := X.vcpu.bind_v2t v hv t ht hne
      exact ⟨htT, by rw [htcb_eq t htT 3664#u64 (by decide) (by decide)]; exact htv⟩
    · intro t ht v hv hne
      rw [htcb_eq t ht 3664#u64 (by decide) (by decide)] at hv
      obtain ⟨hvV, hvt⟩ := X.vcpu.bind_t2v t ht v hv hne
      exact ⟨hvV, by rw [← wa_zeroA v, hvc_ne v hvV 0#u64 (by decide) (by decide) (by decide), wa_zeroA]; exact hvt⟩
    · intro v hv c hc hne
      rw [hvc_ne v hv 24#u64 (by decide) (by decide) (by decide)] at hc
      obtain ⟨hcT, hcv⟩ := X.vcpu.run_v2c v hv c hc hne
      exact ⟨hcT, by rw [runVcpuA_eq, htcb_eq c hcT 3672#u64 (by decide) (by decide), ← runVcpuA_eq]; exact hcv⟩
    · intro c hc v hv hne
      rw [runVcpuA_eq, htcb_eq c hc 3672#u64 (by decide) (by decide), ← runVcpuA_eq] at hv
      obtain ⟨hvV, hvc'⟩ := X.vcpu.run_c2v c hc v hv hne
      exact ⟨hvV, by rw [hvc_ne v hvV 24#u64 (by decide) (by decide) (by decide)]; exact hvc'⟩
    · intro c hc hne
      rw [runVcpuA_eq, htcb_eq c hc 3672#u64 (by decide) (by decide), ← runVcpuA_eq] at hne
      rw [stA_eq, htcb_eq c hc 3328#u64 (by decide) (by decide), ← stA_eq]
      exact X.vcpu.run_state c hc hne
    · intro t ht hne
      rw [htcb_eq t ht 3664#u64 (by decide) (by decide)] at hne
      rw [runVcpuA_eq, htcb_eq t ht 3672#u64 (by decide) (by decide), ← runVcpuA_eq]
      exact X.vcpu.bind_run_disj t ht hne
    · intro c hc
      have hnd : L.nodeAt s' c layout.node.IDLE_THREAD = L.nodeAt s c layout.node.IDLE_THREAD :=
        nodeAt_of_ksb (L.ksb_wr _ _ _) c layout.node.IDLE_THREAD
      have hal_i : Aligned (L.nodeAt s c layout.node.IDLE_THREAD) :=
        hfa _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
      have hne_i : wa vc 16#u64 ≠ L.nodeAt s c layout.node.IDLE_THREAD := fun e =>
        not_footA_of_vcNonLinkA X.vcpu.place X.j.1.ksFit hCs hcpu hExt hSw hpage_vp (hWvc _ rfl).2
          (e ▸ FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
      have hid : L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) := by
        rw [hnd]; exact mem_wr_neA hal_vp hal_i hne_i
      rw [hid, htcb_eq _ (hIdleT c hc) 3664#u64 (by decide) (by decide),
          runVcpuA_eq, htcb_eq _ (hIdleT c hc) 3672#u64 (by decide) (by decide), ← runVcpuA_eq]
      exact X.vcpu.idle_no_vcpu c hc
    · intro v hv hact
      rw [← wa_zeroA v, hvc_ne v hv 0#u64 (by decide) (by decide) (by decide), wa_zeroA,
          hvc_ne v hv 24#u64 (by decide) (by decide) (by decide)] at hact
      obtain ⟨y, hy, hcap⟩ := X.vcpu.live v hv hact
      have hdisj := X.vcpu.place.disj_os _ hpage_vp y hy
      have hal_y := X.vcpu.place.al_os y hy
      refine ⟨y, hy, ?_⟩
      unfold capAtA
      rw [mem_wr_neA hal_vp hal_y hdisj.1,
          mem_wr_neA hal_vp (aligned_wa hal_y 8#u64 (by decide)) hdisj.2.1]
      exact hcap
  have hF' : FrameMemRelA Z OS Ub (L.ksb s') (L.mem s') σ'.machineState.underlyingMemory :=
    ⟨X.fmem.aligned,
     fun q hq => by
       rw [mem_wr_neA hal_vp (X.fmem.aligned q hq) (fun e => X.vcpu.place.disj_ub _ hpage_vp (e ▸ hq))]
       exact X.fmem.agree q hq,
     fun y hy ptr sz r mp s2 asid va hcap => by
       have hal_y := X.vcpu.place.al_os y hy
       have hdisj := X.vcpu.place.disj_os _ hpage_vp y hy
       have hcap0 : capAtA (L.mem s) y = .Frame ptr sz r false mp s2 asid va := by
         unfold capAtA at hcap ⊢
         rwa [mem_wr_neA hal_vp hal_y hdisj.1,
              mem_wr_neA hal_vp (aligned_wa hal_y 8#u64 (by decide)) hdisj.2.1] at hcap
       exact X.fmem.frames y hy ptr sz r mp s2 asid va hcap0,
     X.fmem.disj_os, X.fmem.disj_slots, X.fmem.disj_tcb, X.fmem.disj_sc,
     by rw [L.ksb_wr]; exact X.fmem.disj_ks⟩
  have hR' : TcbRegsRelA (L.mem s') σ' Z.T := fun t ht x hkx r => by
    have hne : specPtr t ≠ specPtr vc := fun e => by
      obtain ⟨xt0, hkt0, -, -⟩ := X.vcpu.core.tcb t ht
      rw [e, hkv0] at hkt0; cases hkt0
    rw [updKSc_other _ hne] at hkx
    obtain ⟨hK, hreg⟩ := regA_eq_wa_KA t r
    rw [hreg, htcb_eq t ht _ (by have := regIdxA_lt r; omega) (by omega), ← hreg]
    exact X.regs t ht x hkx r
  refine ⟨⟨hJ', hTr', hCar', hV', hF', hR'⟩, ?_⟩
  refine ⟨fun y hy => ?_, fun t ht => ?_, fun c hc => ?_, fun c hc => ?_,
    fun q hq => inUserFrame_updKScA hkv0 (fun _ e => by cases e) hq, fun u hu h => ?_⟩
  · have hal_y := X.vcpu.place.al_os y hy
    have hdisj := X.vcpu.place.disj_os _ hpage_vp y hy
    exact ⟨mem_wr_neA hal_vp hal_y hdisj.1,
           mem_wr_neA hal_vp (aligned_wa hal_y 8#u64 (by decide)) hdisj.2.1,
           mem_wr_neA hal_vp (aligned_wa hal_y 16#u64 (by decide)) hdisj.2.2.1,
           mem_wr_neA hal_vp (aligned_wa hal_y 24#u64 (by decide)) hdisj.2.2.2⟩
  · exact ⟨by rw [inqA_eq, htcb_eq t ht 3592#u64 (by decide) (by decide), ← inqA_eq],
           by rw [scA_eq, htcb_eq t ht 3464#u64 (by decide) (by decide), ← scA_eq]⟩
  · have hal_c : Aligned (maxA c) := by
      rw [maxA_eqA]; exact aligned_wa (aligned_of_wa24A (hfa _ (FootA.nslot _ (FootNA.sc c hc)))) 72#u64 (by decide)
    rw [maxA_eqA] at hal_c ⊢
    exact mem_wr_neA hal_vp hal_c (X.vcpu.place.disj_sc vc hvc c hc 16#u64 72#u64 (by decide) (by decide))
  · have hnd : L.nodeAt s' c layout.node.IDLE_THREAD = L.nodeAt s c layout.node.IDLE_THREAD :=
      nodeAt_of_ksb (L.ksb_wr _ _ _) c layout.node.IDLE_THREAD
    have hal_i : Aligned (L.nodeAt s c layout.node.IDLE_THREAD) :=
      hfa _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
    have hne_i : wa vc 16#u64 ≠ L.nodeAt s c layout.node.IDLE_THREAD := fun e =>
      not_footA_of_vcNonLinkA X.vcpu.place X.j.1.ksFit hCs hcpu hExt hSw hpage_vp (hWvc _ rfl).2
        (e ▸ FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
    rw [hnd]; exact mem_wr_neA hal_vp hal_i hne_i
  · rwa [runVcpuA_eq, htcb_eq u hu 3672#u64 (by decide) (by decide), ← runVcpuA_eq] at h

/-! ## Section 2: Lockstep `enter_run_vm` (`RUN_CALLER`/`RUN_OFFSET`/`RUN_OUT_MASK`/`RUN_VCPU` + `TS_RUNNING_VM`) -/

set_option maxHeartbeats 800000 in
/-- Lockstep entry into `TS_RUNNING_VM`: setting `vc.RUN_CALLER := ct`, `vc.RUN_OFFSET := offset`,
`vc.RUN_OUT_MASK := out_mask`, `ct.RUN_VCPU := vc`, and `ct.STATE := TS_RUNNING_VM` matches
`fl4VcpuExtUpdate` + `setRunVcpu` + `setThreadState ct (.ext .runningVM)` and preserves
`VcpuXferStateA`. -/
theorem VcpuXferStateA.enter_run_vm {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub) (hLD : TcbLinkDisjA Z (L.ksb s))
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hExt : ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b)
    (hSw : ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
      b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    (hOS_tcb : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) → ∀ y ∈ OS,
      wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    (hSlotSt : ∀ y, SlotWA Z.th y → stA (L.curW s) ≠ y ∧ stA (L.curW s) ≠ wa y 8#u64 ∧
      stA (L.curW s) ≠ wa y 16#u64 ∧ stA (L.curW s) ≠ wa y 24#u64)
    (hOS_st : ∀ y ∈ OS, stA (L.curW s) ≠ y ∧ stA (L.curW s) ≠ wa y 8#u64 ∧
      stA (L.curW s) ≠ wa y 16#u64 ∧ stA (L.curW s) ≠ wa y 24#u64)
    (hKs_st : ∀ o : U64, o.val < ksSizeA → stA (L.curW s) ≠ wa (L.ksb s) o)
    (hSc_st : ∀ c ∈ Z.C, stA (L.curW s) ≠ wa c 24#u64 ∧ stA (L.curW s) ≠ wa c 72#u64 ∧
      stA (L.curW s) ≠ maxA c ∧ Aligned (maxA c))
    (hVs_st : ¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) (stA (L.curW s)))
    (hExt_st : ¬ ExtFootE Z.X Z.Y Z.T2 (stA (L.curW s)))
    {vc ct offset out_mask : U64}
    (hct_eq : ct = L.curW s) (hvc : vc ∈ Z.V) (hct : ct ∈ Z.T)
    (hrc0 : L.mem s (wa vc 24#u64) = 0#u64)
    (htv0 : L.mem s (wa ct 3664#u64) = 0#u64)
    (hrv0 : L.mem s (runVcpuA ct) = 0#u64)
    (hct_not_idle : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ≠ ct)
    (hsc : L.mem s (scA ct) ≠ 0#u64)
    (hrm : L.rmax s (L.mem s (scA ct)) ≠ 0#u64)
    (hiq : (L.mem s (inqA ct) &&& sched.Q_RELEASE) = 0#u64)
    (hNotRel : specPtr ct ∉ σ.releaseQueue)
    (hout_mask : out_mask.bv &&& ~~~Fl4SpecA64.smAll = 0)
    (hvc_live : ∃ y ∈ OS, capAtA (L.mem s) y = .Vcpu vc)
    {v0 : Vcpu} {x0 : Tcb}
    (hkv0 : σ.kheap (specPtr vc) = some (.archObj (.vcpu v0)))
    (hkt0 : σ.kheap (specPtr ct) = some (.tcb x0)) :
    let s1 := L.wr s (wa vc 24#u64) ct
    let s2 := L.wr s1 (wa vc 32#u64) offset
    let s3 := L.wr s2 (wa vc 40#u64) out_mask
    let s4 := L.wr s3 (runVcpuA ct) vc
    let s5 := L.wr s4 (stA ct) sched.TS_RUNNING_VM
    let v1 : Vcpu := { v0 with vcpuExt := { v0.vcpuExt with
      runCaller := some (specPtr ct), runOffset := offset.bv, runOutMask := out_mask.bv } }
    let x1 : Tcb := { x0 with tcbState := .ext .runningVM, tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } }
    let σ5 := updKSc (updKSc σ (specPtr vc) (.archObj (.vcpu v1))) (specPtr ct) (.tcb x1)
    sched.set_thread_state st s4 ct sched.TS_RUNNING_VM = ok s5 ∧
    (do fl4VcpuExtUpdate (Z := Unit) (specPtr vc) fun e =>
          { e with runCaller := some (specPtr ct), runOffset := offset.bv, runOutMask := out_mask.bv }
        setRunVcpu (specPtr ct) (some (specPtr vc))
        setThreadState (specPtr ct) (.ext .runningVM)) σ = ({((), σ5)}, False) ∧
    VcpuXferStateA (L := L) AR Z OS Ub m a s5 σ5 ∧
    (∀ y ∈ OS, L.mem s5 y = L.mem s y ∧ L.mem s5 (wa y 8#u64) = L.mem s (wa y 8#u64) ∧
      L.mem s5 (wa y 16#u64) = L.mem s (wa y 16#u64) ∧ L.mem s5 (wa y 24#u64) = L.mem s (wa y 24#u64)) ∧
    (∀ t ∈ Z.T, L.mem s5 (inqA t) = L.mem s (inqA t) ∧ L.mem s5 (scA t) = L.mem s (scA t)) ∧
    (∀ c ∈ Z.C, L.mem s5 (maxA c) = L.mem s (maxA c)) ∧
    (∀ c ∈ Z.Cs, L.mem s5 (L.nodeAt s5 c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD)) := by
  subst hct_eq
  dsimp only
  set ct := L.curW s
  set s1 := L.wr s (wa vc 24#u64) ct
  set s2 := L.wr s1 (wa vc 32#u64) offset
  set s3 := L.wr s2 (wa vc 40#u64) out_mask
  set s4 := L.wr s3 (runVcpuA ct) vc
  set s5 := L.wr s4 (stA ct) sched.TS_RUNNING_VM
  set v1 : Vcpu := { v0 with vcpuExt := { v0.vcpuExt with
    runCaller := some (specPtr ct), runOffset := offset.bv, runOutMask := out_mask.bv } }
  set x1 : Tcb := { x0 with tcbState := .ext .runningVM, tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } }
  set σ1 := updKSc σ (specPtr vc) (.archObj (.vcpu v1))
  set σ2 := updKSc σ1 (specPtr ct) (.tcb { x0 with tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } })
  set σ5 := updKSc σ1 (specPtr ct) (.tcb x1)
  have hta := hU.tcb_al ct hct
  have hal_t : Aligned ct := by unfold Aligned; have := hta.align; omega
  have hal_24 : Aligned (wa vc 24#u64) := aligned_wa (X.vcpu.place.vc_al hvc) 24#u64 (by decide)
  have hal_32 : Aligned (wa vc 32#u64) := aligned_wa (X.vcpu.place.vc_al hvc) 32#u64 (by decide)
  have hal_40 : Aligned (wa vc 40#u64) := aligned_wa (X.vcpu.place.vc_al hvc) 40#u64 (by decide)
  have hal_rv : Aligned (runVcpuA ct) := by rw [runVcpuA_eq]; exact aligned_wa hal_t 3672#u64 (by decide)
  have hal_st : Aligned (stA ct) := by rw [stA_eq]; exact aligned_wa hal_t 3328#u64 (by decide)
  have hct_ne0 : ct ≠ 0#u64 := fun e => hta.ne0 (congrArg UScalar.val e)
  have hvc_ne0 : vc ≠ 0#u64 := (X.vcpu.place.al vc hvc).1
  have hne_vc_ct : specPtr vc ≠ specPtr ct := fun e => by rw [e, hkt0] at hkv0; cases hkv0
  have hksb4 : L.ksb s4 = L.ksb s := by simp [s4, s3, s2, s1, L.ksb_wr]
  have hksb5 : L.ksb s5 = L.ksb s := by rw [L.ksb_wr, hksb4]
  have hcpu4 : L.cpu s4 = L.cpu s := by simp [s4, s3, s2, s1, L.cpu_wr]
  have hcpu5 : L.cpu s5 = L.cpu s := by rw [L.cpu_wr, hcpu4]
  have hmem_other4 : ∀ q, Aligned q →
      q ≠ wa vc 24#u64 → q ≠ wa vc 32#u64 → q ≠ wa vc 40#u64 → q ≠ runVcpuA ct →
      L.mem s4 q = L.mem s q := fun q hq h1 h2 h3 h4 => by
    simp only [s4, s3, s2, s1]
    rw [mem_wr_neA hal_rv hq h4.symm, mem_wr_neA hal_40 hq h3.symm,
        mem_wr_neA hal_32 hq h2.symm, mem_wr_neA hal_24 hq h1.symm]
  have hmem_other5 : ∀ q, Aligned q →
      q ≠ wa vc 24#u64 → q ≠ wa vc 32#u64 → q ≠ wa vc 40#u64 → q ≠ runVcpuA ct → q ≠ stA ct →
      L.mem s5 q = L.mem s q := fun q hq h1 h2 h3 h4 h5 => by
    rw [mem_wr_neA hal_st hq h5.symm]; exact hmem_other4 q hq h1 h2 h3 h4
  have hvc_page : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → VcPage Z.V (wa vc o) :=
    fun o ho ho8 => ⟨vc, hvc, o, ho, ho8, rfl⟩
  -- Disjointness of the 4 writes from any TCB field (except `runVcpuA ct`)
  have htcb_other4 : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → (t = ct → o ≠ 3672#u64) →
      L.mem s4 (wa t o) = L.mem s (wa t o) := fun t ht o ho ho8 hne =>
    hmem_other4 (wa t o) (aligned_wa (X.vcpu.place.al_t t ht) o ho8)
      (X.vcpu.place.disj_tcb vc hvc t ht 24#u64 o (by decide) ho).symm
      (X.vcpu.place.disj_tcb vc hvc t ht 32#u64 o (by decide) ho).symm
      (X.vcpu.place.disj_tcb vc hvc t ht 40#u64 o (by decide) ho).symm
      (by rw [runVcpuA_eq]; exact field_ne (hU.tcb_al t ht) hta ho (by decide) (fun e ev => by subst e; exact hne rfl (UScalar.eq_of_val_eq ev)))
  have htcb_other5 : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      (t = ct → o ≠ 3672#u64 ∧ o ≠ 3328#u64) →
      L.mem s5 (wa t o) = L.mem s (wa t o) := fun t ht o ho ho8 hne =>
    hmem_other5 (wa t o) (aligned_wa (X.vcpu.place.al_t t ht) o ho8)
      (X.vcpu.place.disj_tcb vc hvc t ht 24#u64 o (by decide) ho).symm
      (X.vcpu.place.disj_tcb vc hvc t ht 32#u64 o (by decide) ho).symm
      (X.vcpu.place.disj_tcb vc hvc t ht 40#u64 o (by decide) ho).symm
      (by rw [runVcpuA_eq]; exact field_ne (hU.tcb_al t ht) hta ho (by decide) (fun e ev => by subst e; exact (hne rfl).1 (UScalar.eq_of_val_eq ev)))
      (by rw [stA_eq]; exact field_ne (hU.tcb_al t ht) hta ho (by decide) (fun e ev => by subst e; exact (hne rfl).2 (UScalar.eq_of_val_eq ev)))
  -- 1. `sched.set_thread_state st s4 ct TS_RUNNING_VM = ok s5`
  have hscC : L.mem s (scA ct) ∈ Z.C := X.j.1.rest.scMem ct hct hsc
  have hsc4 : L.mem s4 (scA ct) = L.mem s (scA ct) := by
    rw [scA_eq, htcb_other4 ct hct 3464#u64 (by decide) (by decide) (fun _ => by decide), ← scA_eq]
  have hiq4 : L.mem s4 (inqA ct) = L.mem s (inqA ct) := by
    rw [inqA_eq, htcb_other4 ct hct 3592#u64 (by decide) (by decide) (fun _ => by decide), ← inqA_eq]
  have hsc_max4 : ∀ c ∈ Z.C, L.mem s4 (maxA c) = L.mem s (maxA c) := fun c hc => by
    have hal_m := (hSc_st c hc).2.2.2
    refine hmem_other4 (maxA c) hal_m ?_ ?_ ?_ ?_
    · rw [maxA_eqA]; exact (X.vcpu.place.disj_sc vc hvc c hc 24#u64 72#u64 (by decide) (by decide)).symm
    · rw [maxA_eqA]; exact (X.vcpu.place.disj_sc vc hvc c hc 32#u64 72#u64 (by decide) (by decide)).symm
    · rw [maxA_eqA]; exact (X.vcpu.place.disj_sc vc hvc c hc 40#u64 72#u64 (by decide) (by decide)).symm
    · rw [runVcpuA_eq, maxA_eqA]; exact (hLD.offSc ct hct 3672#u64 (Or.inr rfl) c hc).2.symm
  have hsts_ok : sched.set_thread_state st s4 ct sched.TS_RUNNING_VM = ok s5 :=
    set_thread_state_vm_wrA hta (hsc4 ▸ hsc)
      (by show L.mem s4 (maxA (L.mem s4 (scA ct))) ≠ 0#u64; rw [hsc4, hsc_max4 _ hscC]; exact hrm)
      (hiq4 ▸ hiq) (by rw [hsc4]; exact (hSc_st _ hscC).2.2.2) (by rw [hsc4]; exact (hSc_st _ hscC).2.2.1)
  -- 2. Spec step
  have hsp_step : (do
      fl4VcpuExtUpdate (Z := Unit) (specPtr vc) fun e =>
        { e with runCaller := some (specPtr ct), runOffset := offset.bv, runOutMask := out_mask.bv }
      setRunVcpu (specPtr ct) (some (specPtr vc))
      setThreadState (specPtr ct) (.ext .runningVM)) σ = ({((), σ5)}, False) := by
    have hkt1 : σ1.kheap (specPtr ct) = some (.tcb x0) := by rw [updKSc_other _ hne_vc_ct.symm]; exact hkt0
    have hkt2 : σ2.kheap (specPtr ct) = some (.tcb { x0 with tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } }) :=
      updKSc_same _ _ _
    have hsts_sp : setThreadState (Z := Unit) (specPtr ct) (.ext .runningVM) σ2 = ({((), σ5)}, False) := by
      have hst_eq : stUpdA σ2 (specPtr ct) { x0 with tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } } (.ext .runningVM) = σ5 := by
        unfold stUpdA setObjA; exact updKSc_idemA σ1
      rw [← hst_eq]
      apply setThreadState_eqA σ2 (specPtr ct) _ hkt2 (.ext .runningVM)
      intro _ _
      obtain ⟨x0', hkt0', -, hsc_eq⟩ := X.j.1.sch.tcb ct hct
      rw [hkt0] at hkt0'; cases hkt0'
      have hsc_some : x1.tcbSchedContext = some (scRenA m (L.mem s (scA ct))) := by
        show x0.tcbSchedContext = _; rw [hsc_eq]; unfold optScA; simp [hsc]
      obtain ⟨y, n, hy, hrm_eq⟩ := X.j.1.rest.refillMax _ hscC
      have hne_sc_vc : scRenA m (L.mem s (scA ct)) ≠ specPtr vc := fun e => by rw [e, hkv0] at hy; cases hy
      have hne_sc_ct : scRenA m (L.mem s (scA ct)) ≠ specPtr ct := fun e => by rw [e, hkt0] at hy; cases hy
      have hy5 : σ5.kheap (scRenA m (L.mem s (scA ct))) = some (.schedContext y n) := by
        rw [updKSc_other _ hne_sc_ct, updKSc_other _ hne_sc_vc]; exact hy
      have hpos : 0 < y.scRefillMax := by
        rw [hrm_eq]; by_contra h0; apply hrm; apply UScalar.eq_of_val_eq
        unfold LawfulStore.rmax; rw [maxA_eqA]
        exact Nat.eq_zero_of_not_pos h0
      exact schedulable_ofA
        (by change (stUpdA σ2 (specPtr ct) _ (.ext .runningVM)).kheap _ = _; rw [hst_eq]; exact updKSc_same σ1 (specPtr ct) (.tcb x1))
        rfl hsc_some
        (by change (stUpdA σ2 (specPtr ct) _ (.ext .runningVM)).kheap _ = _; rw [hst_eq]; exact hy5)
        hpos hNotRel
    rw [nd_bind_oneSc (fl4VcpuExtUpdate_eqA _ hkv0),
        nd_bind_oneSc (setRunVcpu_eqA _ hkt1)]
    exact hsts_sp
  -- 3. Disjointness helpers for `jAtZA_of_vcpuLinkStepA` (WAIT: `stA ct` changes! So handle `JAtZAX` via `set_state` style or direct `jAtZA`!)
  -- Even simpler: first preserve `VcpuXferStateA` across `s → s4` and `σ → σ2` (where `stA ct` is UNCHANGED!),
  -- then apply `VcpuXferStateA.set_state` for `s4 → s5` (`TS_RUNNING_VM`)!
  have hslot4 : ∀ y, SlotWA Z.th y →
      L.mem s4 y = L.mem s y ∧ L.mem s4 (wa y 8#u64) = L.mem s (wa y 8#u64) ∧
      L.mem s4 (wa y 16#u64) = L.mem s (wa y 16#u64) ∧ L.mem s4 (wa y 24#u64) = L.mem s (wa y 24#u64) := fun y hy => by
    have hsw24 := hSw _ (hvc_page 24#u64 (by decide) (by decide)) y hy
    have hsw32 := hSw _ (hvc_page 32#u64 (by decide) (by decide)) y hy
    have hsw40 := hSw _ (hvc_page 40#u64 (by decide) (by decide)) y hy
    have hld := hLD.offSlot ct hct 3672#u64 (Or.inr rfl) y hy
    have hal0 : Aligned y := hfa y (FootA.slot y y hy (Or.inl rfl))
    have hal8 : Aligned (wa y 8#u64) := hfa _ (FootA.slot y _ hy (Or.inr (Or.inl rfl)))
    have hal16 : Aligned (wa y 16#u64) := hfa _ (FootA.slot y _ hy (Or.inr (Or.inr (Or.inl rfl))))
    have hal24 : Aligned (wa y 24#u64) := hfa _ (FootA.slot y _ hy (Or.inr (Or.inr (Or.inr rfl))))
    exact ⟨hmem_other4 y hal0 hsw24.1.symm hsw32.1.symm hsw40.1.symm (by rw [runVcpuA_eq]; exact hld.1.symm),
           hmem_other4 _ hal8 hsw24.2.1.symm hsw32.2.1.symm hsw40.2.1.symm (by rw [runVcpuA_eq]; exact hld.2.1.symm),
           hmem_other4 _ hal16 hsw24.2.2.1.symm hsw32.2.2.1.symm hsw40.2.2.1.symm (by rw [runVcpuA_eq]; exact hld.2.2.1.symm),
           hmem_other4 _ hal24 hsw24.2.2.2.symm hsw32.2.2.2.symm hsw40.2.2.2.symm (by rw [runVcpuA_eq]; exact hld.2.2.2.symm)⟩
  have hos4 : ∀ y ∈ OS,
      L.mem s4 y = L.mem s y ∧ L.mem s4 (wa y 8#u64) = L.mem s (wa y 8#u64) ∧
      L.mem s4 (wa y 16#u64) = L.mem s (wa y 16#u64) ∧ L.mem s4 (wa y 24#u64) = L.mem s (wa y 24#u64) := fun y hy => by
    have hal0 := X.vcpu.place.al_os y hy
    have hd24 := X.vcpu.place.disj_os _ (hvc_page 24#u64 (by decide) (by decide)) y hy
    have hd32 := X.vcpu.place.disj_os _ (hvc_page 32#u64 (by decide) (by decide)) y hy
    have hd40 := X.vcpu.place.disj_os _ (hvc_page 40#u64 (by decide) (by decide)) y hy
    have hto := hOS_tcb ct hct 3672#u64 (Or.inr rfl) y hy
    exact ⟨hmem_other4 y hal0 hd24.1.symm hd32.1.symm hd40.1.symm (by rw [runVcpuA_eq]; exact hto.1.symm),
           hmem_other4 _ (aligned_wa hal0 8#u64 (by decide)) hd24.2.1.symm hd32.2.1.symm hd40.2.1.symm (by rw [runVcpuA_eq]; exact hto.2.1.symm),
           hmem_other4 _ (aligned_wa hal0 16#u64 (by decide)) hd24.2.2.1.symm hd32.2.2.1.symm hd40.2.2.1.symm (by rw [runVcpuA_eq]; exact hto.2.2.1.symm),
           hmem_other4 _ (aligned_wa hal0 24#u64 (by decide)) hd24.2.2.2.symm hd32.2.2.2.symm hd40.2.2.2.symm (by rw [runVcpuA_eq]; exact hto.2.2.2.symm)⟩
  have hks_ne4 : ∀ o : U64, o.val < ksSizeA → Aligned (wa (L.ksb s) o) →
      L.mem s4 (wa (L.ksb s) o) = L.mem s (wa (L.ksb s) o) := fun o ho hal_o => by
    have hvc_ks : ∀ k : U64, k.val < 4096 → k.val % 8 = 0 → wa (L.ksb s) o ≠ wa vc k := fun k hk hk8 e => by
      have hfit := X.j.1.ksFit
      have hval : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by
        rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
      exact X.vcpu.place.disj_ks _ (hvc_page k hk hk8) (by rw [← e, hval]; omega)
    exact hmem_other4 _ hal_o (hvc_ks 24#u64 (by decide) (by decide))
      (hvc_ks 32#u64 (by decide) (by decide)) (hvc_ks 40#u64 (by decide) (by decide))
      (by rw [runVcpuA_eq]; exact (hLD.offKs ct hct 3672#u64 (Or.inr rfl) o ho).symm)
  have hnode_eq4 : ∀ c o, c.val < 128 → o.val < 4288 → Aligned (L.nodeAt s c o) →
      L.mem s4 (L.nodeAt s c o) = L.mem s (L.nodeAt s c o) := fun c o hc ho hal_n => by
    have h1 : (L.nodeAt s c o).val = ((L.ksb s).val + (223488 + c.val * 4288 + o.val)) % 2 ^ 64 := by
      have := nodeAt_valA (L := L) s c o
      have hmod : (L.ksb s).val + 223488 + c.val * 4288 + o.val = (L.ksb s).val + (223488 + c.val * 4288 + o.val) := by omega
      rw [this, hmod]
    let k : U64 := ⟨BitVec.ofNat 64 (223488 + c.val * 4288 + o.val)⟩
    have hk : k.val < ksSizeA := by
      have hv : k.val = (223488 + c.val * 4288 + o.val) % 2 ^ 64 := BitVec.toNat_ofNat _ _
      rw [hv, Nat.mod_eq_of_lt (by omega)]; unfold ksSizeA; omega
    have heq : L.nodeAt s c o = wa (L.ksb s) k := by
      apply UScalar.eq_of_val_eq; rw [h1, wa_valP]
      have hv : k.val = 223488 + c.val * 4288 + o.val := by
        change (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [hv]
    rw [heq] at hal_n ⊢; exact hks_ne4 k hk hal_n
  have hTy4 : TyKeepA σ σ2 := by
    have h1 : TyKeepA σ σ1 := TyKeepA.upd hkv0 (fun _ _ e => by cases e) (fun _ e => by cases e)
    have hkt1 : σ1.kheap (specPtr ct) = some (.tcb x0) := by rw [updKSc_other _ hne_vc_ct.symm]; exact hkt0
    have h2 : TyKeepA σ1 σ2 := TyKeepA.upd hkt1 (fun _ _ e => by cases e) (fun _ _ => ⟨x0, rfl⟩)
    exact ⟨fun p n cs h => let ⟨cs1, h1'⟩ := h2.1 p n cs h; h1.1 p n cs1 h1',
           fun p t h => let ⟨t1, h1'⟩ := h2.2 p t h; h1.2 p t1 h1'⟩
  obtain ⟨hJ4, hS2_4, hHV_4, hTr4, hCar4, hF4⟩ := jAtZA_of_vcpuLinkStepA (σ' := σ2) X hksb4 hcpu4
    hslot4 hos4
    (fun c hc => ⟨hnode_eq4 c _ (hCs c hc) (by unfold layout.node.CUR_THREAD; decide) (hfa _ (FootA.nslot _ (FootNA.node c _ hc (Or.inl rfl)))),
                  hnode_eq4 c _ (hCs c hc) (by unfold layout.node.IDLE_THREAD; decide) (hfa _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))),
                  hnode_eq4 c _ (hCs c hc) (by unfold layout.node.CUR_SC; decide) (hfa _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inr (Or.inl rfl)))))),
                  hnode_eq4 c _ (hCs c hc) (by unfold layout.node.IDLE_SC; decide) (hfa _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inr (Or.inr rfl))))))⟩)
    (fun t ht => ⟨by rw [stA_eq, htcb_other4 t ht 3328#u64 (by decide) (by decide) (fun _ => by decide), ← stA_eq],
                  by rw [scA_eq, htcb_other4 t ht 3464#u64 (by decide) (by decide) (fun _ => by decide), ← scA_eq],
                  by unfold affA; exact htcb_other4 t ht 3520#u64 (by decide) (by decide) (fun _ => by decide),
                  by unfold prioA; exact htcb_other4 t ht 3448#u64 (by decide) (by decide) (fun _ => by decide),
                  by unfold domA; exact htcb_other4 t ht 3432#u64 (by decide) (by decide) (fun _ => by decide)⟩)
    (fun c hc => ⟨hmem_other4 _ (hfa _ (FootA.nslot _ (FootNA.sc c hc)))
                    (X.vcpu.place.disj_sc vc hvc c hc 24#u64 24#u64 (by decide) (by decide)).symm
                    (X.vcpu.place.disj_sc vc hvc c hc 32#u64 24#u64 (by decide) (by decide)).symm
                    (X.vcpu.place.disj_sc vc hvc c hc 40#u64 24#u64 (by decide) (by decide)).symm
                    (by rw [runVcpuA_eq]; exact (hLD.offSc ct hct 3672#u64 (Or.inr rfl) c hc).1.symm),
                  hmem_other4 _ (aligned_wa (aligned_of_wa24A (hfa _ (FootA.nslot _ (FootNA.sc c hc)))) 72#u64 (by decide))
                    (X.vcpu.place.disj_sc vc hvc c hc 24#u64 72#u64 (by decide) (by decide)).symm
                    (X.vcpu.place.disj_sc vc hvc c hc 32#u64 72#u64 (by decide) (by decide)).symm
                    (X.vcpu.place.disj_sc vc hvc c hc 40#u64 72#u64 (by decide) (by decide)).symm
                    (by rw [runVcpuA_eq]; exact (hLD.offSc ct hct 3672#u64 (Or.inr rfl) c hc).2.symm)⟩)
    ⟨hnode_eq4 _ _ hcpu (by unfold layout.node.SCHED_ACTION; decide) (hfa _ (FootA.nslot _ (FootNA.cur _ (Or.inl rfl)))),
     hnode_eq4 _ _ hcpu (by unfold layout.node.CUR_TIME; decide) (hfa _ (FootA.nslot _ (FootNA.cur _ (Or.inr rfl)))),
     hnode_eq4 _ _ hcpu (by unfold layout.node.CONSUMED; decide) (hfa _ (FootA.nslot _ (FootNA.cur2 _ (Or.inl rfl)))),
     hnode_eq4 _ _ hcpu (by unfold layout.node.REPROGRAM; decide) (hfa _ (FootA.nslot _ (FootNA.cur2 _ (Or.inr rfl))))⟩
    ⟨hks_ne4 8#u64 (by unfold ksSizeA; decide) (hfa _ (FootA.nslot _ (FootNA.glob _ (Or.inl rfl)))),
     hks_ne4 16#u64 (by unfold ksSizeA; decide) (hfa _ (FootA.nslot _ (FootNA.glob _ (Or.inr rfl))))⟩
    (fun i hi => by
      have hlt_o : (irqOffA i).val < ksSizeA := by
        unfold irqOffA ksSizeA
        simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
          UScalar.size, UScalarTy.numBits]
        have h224 : (224#u64).val = 224 := rfl
        have h8 : (8#u64).val = 8 := rfl
        rw [h224, h8]; omega
      have hal_i : Aligned (irqWordA (L.ksb s) i) := hfa _ (FootA.nslot _ (FootNA.irq i hi))
      unfold irqWordA at hal_i ⊢; exact hks_ne4 (irqOffA i) hlt_o hal_i)
    (fun b hb => hmem_other4 b (hfa b (FootA.nslot b (FootNA.vs b hb)))
      (fun e => X.vcpu.place.disj_vs _ (hvc_page 24#u64 (by decide) (by decide)) (e ▸ hb))
      (fun e => X.vcpu.place.disj_vs _ (hvc_page 32#u64 (by decide) (by decide)) (e ▸ hb))
      (fun e => X.vcpu.place.disj_vs _ (hvc_page 40#u64 (by decide) (by decide)) (e ▸ hb))
      (fun e => hLD.offVs ct hct 3672#u64 (Or.inr rfl) (by rw [← runVcpuA_eq, ← e]; exact hb)))
    (fun b hb => hmem_other4 b (hfa b (FootA.nslot b (FootNA.ext b hb)))
      (fun e => hExt _ (hvc_page 24#u64 (by decide) (by decide)) (e ▸ hb))
      (fun e => hExt _ (hvc_page 32#u64 (by decide) (by decide)) (e ▸ hb))
      (fun e => hExt _ (hvc_page 40#u64 (by decide) (by decide)) (e ▸ hb))
      (fun e => hLD.offExt ct hct 3672#u64 (Or.inr rfl) (by rw [← runVcpuA_eq, ← e]; exact hb)))
    (fun b hb => hmem_other4 b (X.fmem.aligned b hb)
      (fun e => X.vcpu.place.disj_ub _ (hvc_page 24#u64 (by decide) (by decide)) (e ▸ hb))
      (fun e => X.vcpu.place.disj_ub _ (hvc_page 32#u64 (by decide) (by decide)) (e ▸ hb))
      (fun e => X.vcpu.place.disj_ub _ (hvc_page 40#u64 (by decide) (by decide)) (e ▸ hb))
      (fun e => X.fmem.disj_tcb b hb ct hct 3672#u64 (by decide) (by rw [← runVcpuA_eq]; exact e)))
    (SpecGlobA.ofKey rfl)
    rfl rfl ⟨rfl, rfl⟩
    (fun p hpv hpt => by rw [updKSc_other _ (hpt ct hct).symm, updKSc_other _ (hpv vc hvc).symm])
    (fun t ht x hkx => by
      by_cases hteq : t = ct
      · subst hteq; rw [hkt0] at hkx; cases hkx
        exact ⟨_, updKSc_same _ _ _, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
      · have hne1 : specPtr t ≠ specPtr ct := fun e => hteq (specPtr_inj e)
        have hne2 : specPtr t ≠ specPtr vc := fun e => by rw [e, hkv0] at hkx; cases hkx
        exact ⟨x, by rw [updKSc_other _ hne1, updKSc_other _ hne2]; exact hkx, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩)
    hTy4
    (fun p es hkp => by
      have hne1 : p ≠ specPtr ct := fun e => by subst e; rw [updKSc_same] at hkp; cases hkp
      have hne2 : p ≠ specPtr vc := fun e => by subst e; rw [updKSc_other _ hne1, updKSc_same] at hkp; cases hkp
      rwa [updKSc_other _ hne1, updKSc_other _ hne2] at hkp)
    (fun p hv hkp => by
      have hne1 : p ≠ specPtr ct := fun e => by subst e; rw [updKSc_same] at hkp; cases hkp
      have hne2 : p ≠ specPtr vc := fun e => by subst e; rw [updKSc_other _ hne1, updKSc_same] at hkp; cases hkp
      rwa [updKSc_other _ hne1, updKSc_other _ hne2] at hkp)
    hsub
  -- Step `s4 → s5` (`stA ct := TS_RUNNING_VM`) on `JAtZA`, `VcpuRelA`, `TreeA`, `CarryA`, `FrameMemRelA`, `TcbRegsRelA`
  have hnd5_eq : ∀ c : U64, c.val < 128 → ∀ k : U64, k.val < 128 → k.val % 8 = 0 →
      L.mem s5 (L.nodeAt s4 c k) = L.mem s4 (L.nodeAt s4 c k) := fun c hc k hk hk8 => by
    obtain ⟨o, ho, heq⟩ := nodeAt_eq_wa_ksbA (L := L) s4 c k hc (by omega)
    rw [hksb4] at heq
    have hal_nd : Aligned (L.nodeAt s4 c k) := by rw [nodeAt_ksb hksb4]; exact X.vcpu.place.node_al c k hk8
    exact mem_wr_neA hal_st hal_nd (by rw [heq]; exact hKs_st o ho)
  have hcap_os5 : ∀ y ∈ OS, capAtA (L.mem s5) y = capAtA (L.mem s4) y := fun y hy => by
    obtain ⟨h0, h8, -, -⟩ := hOS_st y hy
    have hya := hU.al_os y hy
    unfold capAtA; rw [mem_wr_neA hal_st hya h0, mem_wr_neA hal_st (aligned_wa hya 8#u64 (by decide)) h8]
  have hcap_sl5 : ∀ y, SlotWA Z.th y → capAtA (L.mem s5) y = capAtA (L.mem s4) y := fun y hy => by
    obtain ⟨h0, h8, -, -⟩ := hSlotSt y hy
    unfold capAtA
    rw [mem_wr_neA hal_st (hfa _ (.slot y _ hy (Or.inl rfl))) h0,
        mem_wr_neA hal_st (hfa _ (.slot y _ hy (Or.inr (Or.inl rfl)))) h8]
  have hrev_sl5 : ∀ y, SlotWA Z.th y → revA (L.mem s5) y = revA (L.mem s4) y := fun y hy => by
    obtain ⟨-, -, -, h24⟩ := hSlotSt y hy
    unfold revA; rw [mem_wr_neA hal_st (hfa _ (.slot y _ hy (Or.inr (Or.inr (Or.inr rfl))))) h24]
  have hos5_4 : OSKeep st OS s4 s5 := fun y hy => by
    obtain ⟨h0, h8, h16, h24⟩ := hOS_st y hy
    have hya := hU.al_os y hy
    exact ⟨mem_wr_neA hal_st hya h0,
      mem_wr_neA hal_st (aligned_wa hya 8#u64 (by decide)) h8,
      mem_wr_neA hal_st (aligned_wa hya 16#u64 (by decide)) h16,
      mem_wr_neA hal_st (aligned_wa hya 24#u64 (by decide)) h24⟩
  have hkt2_same : σ2.kheap (specPtr ct) = some (.tcb { x0 with tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } }) :=
    updKSc_same _ _ _
  have hσ5_eq_st : σ5 = stUpdA σ2 (specPtr ct) { x0 with tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } } (.ext .runningVM) := by
    unfold stUpdA setObjA; exact (updKSc_idemA σ1).symm
  have hTy5 : TyKeepA σ2 σ5 := by
    rw [hσ5_eq_st]; exact TyKeepA.upd hkt2_same (fun _ _ e => by cases e) (fun _ _ => ⟨_, rfl⟩)
  have hC5 : ∀ c ∈ Z.C, σ5.kheap (scRenA m c) = σ2.kheap (scRenA m c) := fun c hc => by
    have hne : scRenA m c ≠ specPtr ct := fun e => by
      obtain ⟨xc, n, hkc0, -⟩ := hJ4.sch.sc c hc; rw [e, hkt2_same] at hkc0; cases hkc0
    rw [hσ5_eq_st]; unfold stUpdA setObjA; simp [Function.update, hne]
  have hT5_other : ∀ t ∈ Z.T, t ≠ ct → σ5.kheap (specPtr t) = σ2.kheap (specPtr t) := fun t _ hne => by
    rw [hσ5_eq_st]; unfold stUpdA setObjA; exact Function.update_of_ne (fun e => hne (specPtr_inj e)) _ _
  have hSt5 : StateRelA Z.th (L.mem s5) σ5 := by
    refine ⟨fun p r hp => ?_, fun t ht => ?_⟩
    · obtain ⟨cs, hkc0, hwf, hslots⟩ := hJ4.st.cnode p r hp
      have hne : specPtr p ≠ specPtr ct := fun e => by rw [e, hkt2_same] at hkc0; cases hkc0
      refine ⟨cs, by rw [hσ5_eq_st]; unfold stUpdA setObjA; simp [Function.update, hne, hkc0], hwf, fun idx hidx => ?_⟩
      have hsr := hslots idx hidx
      unfold SlotRelA at hsr ⊢; rw [hcap_sl5 _ (Or.inr ⟨p, r, hp, idx, hidx, rfl⟩)]; exact hsr
    · obtain ⟨xt, hkt, hslots⟩ := hJ4.st.tcb t ht
      have htT : t ∈ Z.T := (hJ4.thT t).1 ht
      by_cases et : t = ct
      · subst t; rw [hkt2_same] at hkt; cases hkt
        refine ⟨x1, updKSc_same _ _ _, fun i hi => ?_⟩
        have hsr := hslots i hi
        unfold SlotRelA at hsr ⊢; rw [hcap_sl5 _ (Or.inl ⟨ct, Or.inr ⟨ht, i, hi, rfl⟩⟩)]; exact hsr
      · refine ⟨xt, by rw [hT5_other t htT et]; exact hkt, fun i hi => ?_⟩
        have hsr := hslots i hi
        unfold SlotRelA at hsr ⊢; rw [hcap_sl5 _ (Or.inl ⟨t, Or.inr ⟨ht, i, hi, rfl⟩⟩)]; exact hsr
  have hCdt5 : CdtRelA st Z.th s5 σ5 Z.G := by
    have h0 := hJ4.cdt
    refine ⟨h0.tree.keepO (fun y hy => by
      obtain ⟨h0w, h8w, h16w, h24w⟩ := hSlotSt y (Or.inl hy)
      exact ⟨mem_wr_neA hal_st (hfa _ (.slot y _ (Or.inl hy) (Or.inl rfl))) h0w,
        mem_wr_neA hal_st (hfa _ (.slot y _ (Or.inl hy) (Or.inr (Or.inl rfl)))) h8w,
        mem_wr_neA hal_st (hfa _ (.slot y _ (Or.inl hy) (Or.inr (Or.inr (Or.inl rfl))))) h16w,
        mem_wr_neA hal_st (hfa _ (.slot y _ (Or.inl hy) (Or.inr (Or.inr (Or.inr rfl))))) h24w⟩),
      h0.cdt, h0.cdt_slot, fun sl hsl => by rw [hrev_sl5 _ (absSlot_w hsl)]; exact h0.orig sl hsl,
      h0.par_slot, fun a' p' hp' => by
        have hp_sl : SlotWA Z.th p' := by
          obtain ⟨sl, hsl, hsl_a⟩ := h0.par_slot a' p' hp'
          have hcdt := h0.cdt sl hsl; rw [hsl_a, hp'] at hcdt
          cases hq : σ2.cdt sl with
          | none => rw [hq] at hcdt; cases hcdt
          | some q =>
            rw [hq] at hcdt; simp only [Option.map_some, Option.some.injEq] at hcdt
            rw [← hcdt]; exact absSlot_w (h0.cdt_slot sl q hq).2
        rw [hrev_sl5 p' hp_sl]; exact h0.prev a' p' hp'⟩
  have hSch5 : SchedRelA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s5 σ5 m := by
    have h0 := hJ4.sch
    have hnode5 : ∀ c ∈ Z.Cs,
        L.mem s5 (L.nodeAt s5 c layout.node.CUR_THREAD) = L.mem s4 (L.nodeAt s4 c layout.node.CUR_THREAD) ∧
        L.mem s5 (L.nodeAt s5 c layout.node.IDLE_THREAD) = L.mem s4 (L.nodeAt s4 c layout.node.IDLE_THREAD) ∧
        L.mem s5 (L.nodeAt s5 c layout.node.CUR_SC) = L.mem s4 (L.nodeAt s4 c layout.node.CUR_SC) ∧
        L.mem s5 (L.nodeAt s5 c layout.node.IDLE_SC) = L.mem s4 (L.nodeAt s4 c layout.node.IDLE_SC) := fun c hc => by
      have hksb5_4 : L.ksb s5 = L.ksb s4 := L.ksb_wr s4 (stA ct) sched.TS_RUNNING_VM
      rw [nodeAt_ksb hksb5_4, nodeAt_ksb hksb5_4, nodeAt_ksb hksb5_4, nodeAt_ksb hksb5_4]
      exact ⟨hnd5_eq c (hCs c hc) layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide) (by unfold layout.node.CUR_THREAD; decide),
        hnd5_eq c (hCs c hc) layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide),
        hnd5_eq c (hCs c hc) layout.node.CUR_SC (by unfold layout.node.CUR_SC; decide) (by unfold layout.node.CUR_SC; decide),
        hnd5_eq c (hCs c hc) layout.node.IDLE_SC (by unfold layout.node.IDLE_SC; decide) (by unfold layout.node.IDLE_SC; decide)⟩
    have hact5 : L.actionW s5 = L.actionW s4 := by
      unfold LawfulStore.actionW; rw [L.cpu_wr, nodeAt_ksb (L.ksb_wr _ _ _)]
      exact hnd5_eq (L.cpu s4) (hcpu4 ▸ hcpu) layout.node.SCHED_ACTION (by unfold layout.node.SCHED_ACTION; decide) (by unfold layout.node.SCHED_ACTION; decide)
    have htime5 : L.curTime s5 = L.curTime s4 := by
      unfold LawfulStore.curTime LawfulStore.nodeA; rw [L.cpu_wr, nodeAt_ksb (L.ksb_wr _ _ _)]
      exact hnd5_eq (L.cpu s4) (hcpu4 ▸ hcpu) layout.node.CUR_TIME (by unfold layout.node.CUR_TIME; decide) (by unfold layout.node.CUR_TIME; decide)
    exact {
      core := by rw [L.cpu_wr]; exact h0.core
      cpuCs := by rw [L.cpu_wr]; exact h0.cpuCs
      curOfW := fun c hc => by rw [(hnode5 c hc).1]; exact h0.curOfW c hc
      curScOfW := fun c hc => by rw [(hnode5 c hc).2.2.1]; exact h0.curScOfW c hc
      cur := h0.cur
      csc := h0.csc
      idle := by unfold LawfulStore.idleW; rw [L.cpu_wr, nodeAt_ksb (L.ksb_wr _ _ _), hnd5_eq (L.cpu s4) (hcpu4 ▸ hcpu) layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide)]; exact h0.idle
      idleOf := fun c hc => by rw [(hnode5 c hc).2.1]; exact h0.idleOf c hc
      idleScOf := fun c hc => by rw [(hnode5 c hc).2.2.2]; exact h0.idleScOf c hc
      act := by rw [hact5]; exact h0.act
      time := by rw [htime5]; exact h0.time
      aff := fun t ht => by
        rw [mem_wr_neA hal_st (by unfold affA; exact aligned_wa (X.vcpu.place.al_t t ht) 3520#u64 (by decide))
          (by rw [stA_eq]; unfold affA; exact field_ne hta (hU.tcb_al t ht) (by decide) (by decide) (fun _ => by decide))]
        exact h0.aff t ht
      affT := h0.affT
      tcb := fun t ht => by
        obtain ⟨xt, hkt, hst0, hsc0⟩ := h0.tcb t ht
        have hsc_eq : L.mem s5 (scA t) = L.mem s4 (scA t) :=
          mem_wr_neA hal_st (by unfold scA; exact aligned_wa (X.vcpu.place.al_t t ht) 3464#u64 (by decide))
            (by rw [stA_eq]; unfold scA; exact field_ne hta (hU.tcb_al t ht) (by decide) (by decide) (fun _ => by decide))
        by_cases et : t = ct
        · subst t; rw [hkt2_same] at hkt; cases hkt
          refine ⟨x1, updKSc_same _ _ _, ?_, by rw [hsc_eq]; exact hsc0⟩
          rw [L.mem_wr_same hal_st]; dsimp only [x1]; unfold sched.TS_RUNNING_VM tsCodeA; decide
        · have hst_eq' : L.mem s5 (stA t) = L.mem s4 (stA t) :=
            mem_wr_neA hal_st (by rw [stA_eq]; exact aligned_wa (X.vcpu.place.al_t t ht) 3328#u64 (by decide))
              (by rw [stA_eq, stA_eq]; exact field_ne hta (hU.tcb_al t ht) (by decide) (by decide) (fun e => absurd e.symm et))
          exact ⟨xt, by rw [hT5_other t ht et]; exact hkt, by rw [hst_eq']; exact hst0, by rw [hsc_eq]; exact hsc0⟩
      sc := fun c hc => by
        rw [hC5 c hc, mem_wr_neA hal_st (hfa _ (.nslot _ (.sc c hc))) (hSc_st c hc).1]
        exact h0.sc c hc
      scOff := h0.scOff }
  have hIrq5 : IrqRelA (L.mem s5) (L.ksb s5) σ5 := by
    have h0 : IrqRelA (L.mem s4) (L.ksb s4) σ5 :=
      hJ4.irq.of_spec (SpecGlobA.ofKey rfl)
    exact {
      st := fun i hi => by
        rw [hksb5, ← hksb4]
        have hlt_o : (irqOffA i).val < ksSizeA := by
          unfold irqOffA ksSizeA
          simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
            UScalar.size, UScalarTy.numBits]
          have h224 : (224#u64).val = 224 := rfl
          have h8 : (8#u64).val = 8 := rfl
          rw [h224, h8]; omega
        rw [mem_wr_neA hal_st (hfa _ (FootA.nslot _ (by rw [hksb4]; exact FootNA.irq i hi)))
          (by unfold irqWordA; rw [hksb4]; exact hKs_st (irqOffA i) hlt_o)]
        exact h0.st i hi
      node := by rw [L.ksb_wr]; exact h0.node
      nodeHi := by rw [L.ksb_wr]; exact h0.nodeHi }
  have hRest5 : SchedRestA (L := L) Z s5 σ5 m := by
    have h0 := hJ4.rest
    exact {
      rq := fun p hp => by rw [L.cpu_wr]; exact h0.rq p hp
      rqDom := h0.rqDom
      rel := by rw [L.cpu_wr]; exact h0.rel
      consumed := by rw [L.cpu_wr, nodeAt_ksb (L.ksb_wr _ _ _), hnd5_eq (L.cpu s4) (hcpu4 ▸ hcpu) layout.node.CONSUMED (by unfold layout.node.CONSUMED; decide) (by unfold layout.node.CONSUMED; decide)]; exact h0.consumed
      repr := by rw [L.cpu_wr, nodeAt_ksb (L.ksb_wr _ _ _), hnd5_eq (L.cpu s4) (hcpu4 ▸ hcpu) layout.node.REPROGRAM (by unfold layout.node.REPROGRAM; decide) (by unfold layout.node.REPROGRAM; decide)]; exact h0.repr
      curDom := by rw [hksb5, mem_wr_neA hal_st (hfa _ (.nslot _ (.glob _ (Or.inl rfl)))) (hKs_st 8#u64 (by unfold ksSizeA; decide)), ← hksb4]; exact h0.curDom
      domTime := by rw [hksb5, mem_wr_neA hal_st (hfa _ (.nslot _ (.glob _ (Or.inr rfl)))) (hKs_st 16#u64 (by unfold ksSizeA; decide)), ← hksb4]; exact h0.domTime
      prio := fun t ht => by
        obtain ⟨xt, hkt, h1, h2, h3⟩ := h0.prio t ht
        have hp_eq : L.mem s5 (prioA t) = L.mem s4 (prioA t) :=
          mem_wr_neA hal_st (by unfold prioA; exact aligned_wa (X.vcpu.place.al_t t ht) 3448#u64 (by decide))
            (by rw [stA_eq]; unfold prioA; exact field_ne hta (hU.tcb_al t ht) (by decide) (by decide) (fun _ => by decide))
        have hd_eq : L.mem s5 (domA t) = L.mem s4 (domA t) :=
          mem_wr_neA hal_st (by unfold domA; exact aligned_wa (X.vcpu.place.al_t t ht) 3432#u64 (by decide))
            (by rw [stA_eq]; unfold domA; exact field_ne hta (hU.tcb_al t ht) (by decide) (by decide) (fun _ => by decide))
        by_cases et : t = ct
        · subst t; rw [hkt2_same] at hkt; cases hkt
          exact ⟨x1, updKSc_same _ _ _, h1, by rw [hd_eq]; exact h2, by rw [hp_eq]; exact h3⟩
        · exact ⟨xt, by rw [hT5_other t ht et]; exact hkt, h1, by rw [hd_eq]; exact h2, by rw [hp_eq]; exact h3⟩
      scMem := fun t ht hne => by
        have hsc_eq : L.mem s5 (scA t) = L.mem s4 (scA t) :=
          mem_wr_neA hal_st (by unfold scA; exact aligned_wa (X.vcpu.place.al_t t ht) 3464#u64 (by decide))
            (by rw [stA_eq]; unfold scA; exact field_ne hta (hU.tcb_al t ht) (by decide) (by decide) (fun _ => by decide))
        rw [hsc_eq] at hne ⊢; exact h0.scMem t ht hne
      refillMax := fun c hc => by
        obtain ⟨y, n, hkc, hrm'⟩ := h0.refillMax c hc
        refine ⟨y, n, by rw [hC5 c hc]; exact hkc, ?_⟩
        rw [← maxA_eqA, mem_wr_neA hal_st (hSc_st c hc).2.2.2 (hSc_st c hc).2.2.1, maxA_eqA]; exact hrm' }
  have hVs_kh5 : ∀ q, q ∈ Z.Pp ∨ q ∈ Z.S1 ∨ q ∈ Z.Y → σ5.kheap (specPtr q) = σ2.kheap (specPtr q) := fun q hq => by
    have hne : specPtr q ≠ specPtr ct := fun e => by
      rcases hq with hq | hq | hq
      · obtain ⟨ap, hkp, -⟩ := hJ4.vs.pool q hq; rw [e, hkt2_same] at hkp; cases hkp
      · obtain ⟨pt, hkp, -⟩ := hJ4.vs.pt q hq; rw [e, hkt2_same] at hkp; cases hkp
      · obtain ⟨l1, hkp⟩ := hHV_4.obj q hq; rw [e, hkt2_same] at hkp; cases hkp
    rw [hσ5_eq_st]; unfold stUpdA setObjA; simp [Function.update, hne]
  have hExt_kh5 : ∀ q, q ∈ Z.Pp ∨ q ∈ Z.X ∨ q ∈ Z.Y ∨ q ∈ Z.T2 → σ5.kheap (specPtr q) = σ2.kheap (specPtr q) := fun q hq => by
    have hne : specPtr q ≠ specPtr ct := fun e => by
      rcases hq with hq | hq | hq | hq
      · obtain ⟨ap, hkp, -⟩ := hJ4.vs.pool q hq; rw [e, hkt2_same] at hkp; cases hkp
      · obtain ⟨es, hkp⟩ := hS2_4.obj q hq; rw [e, hkt2_same] at hkp; cases hkp
      · obtain ⟨l1, hkp⟩ := hHV_4.obj q hq; rw [e, hkt2_same] at hkp; cases hkp
      · obtain ⟨pt, hkp, -⟩ := hJ4.ext.s2pt q hq; rw [e, hkt2_same] at hkp; cases hkp
    rw [hσ5_eq_st]; unfold stUpdA setObjA; simp [Function.update, hne]
  have hJ5 : JAtZA (L := L) AR Z s5 a σ5 m := {
    st := hSt5, cdt := hCdt5, sch := hSch5, irq := hIrq5, rest := hRest5, ar := hJ4.ar,
    place := by rw [L.ksb_wr]; exact hJ4.place, thT := hJ4.thT, csN := hJ4.csN,
    idleT := fun c hc => by
      rw [nodeAt_ksb (L.ksb_wr _ _ _), hnd5_eq c (hCs c hc) layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide)]
      exact hJ4.idleT c hc
    idleC := fun c hc => by
      rw [nodeAt_ksb (L.ksb_wr _ _ _), hnd5_eq c (hCs c hc) layout.node.IDLE_SC (by unfold layout.node.IDLE_SC; decide) (by unfold layout.node.IDLE_SC; decide)]
      exact hJ4.idleC c hc
    curT := fun c hc => by
      rw [nodeAt_ksb (L.ksb_wr _ _ _), hnd5_eq c (hCs c hc) layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide) (by unfold layout.node.CUR_THREAD; decide)]
      exact hJ4.curT c hc
    cscC := fun c hc => by
      rw [nodeAt_ksb (L.ksb_wr _ _ _), hnd5_eq c (hCs c hc) layout.node.CUR_SC (by unfold layout.node.CUR_SC; decide) (by unfold layout.node.CUR_SC; decide)]
      exact hJ4.cscC c hc
    ksFit := by rw [L.ksb_wr]; exact hJ4.ksFit
    scOffD := hJ4.scOffD
    cv := fun o ho => by rw [hcap_sl5 o (Or.inl ho)]; exact hJ4.cv o ho
    pml := fun y hy p mp asid hc => by rw [hcap_sl5 y (Or.inl hy)] at hc; exact hJ4.pml y hy p mp asid hc
    vs := by
      rw [L.ksb_wr]
      exact (hJ4.vs.of_spec (σ' := σ5) rfl (fun p hp => by
        rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · exact hVs_kh5 q (Or.inl hq)
        · exact hVs_kh5 q (Or.inr (Or.inl hq))
        · exact hVs_kh5 q (Or.inr (Or.inr hq)))).of_mem
        (fun b hb => by
          have hb0 : VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b := hksb4 ▸ hb
          exact mem_wr_neA hal_st (hfa b (.nslot b (.vs b hb0))) (fun e => hVs_st (e ▸ hb0)))
    ext :=
      (hJ4.ext.of_spec (σ' := σ5) rfl (fun q hq => hExt_kh5 q (by rcases hq with h | h | h <;> simp [h]))).of_mem
        (fun b hb => mem_wr_neA hal_st (hfa b (.nslot b (.ext b hb))) (fun e => hExt_st (e ▸ hb)))
    vsu := by
      rw [L.ksb_wr]
      exact hJ4.vsu.of_frame hJ4.ext.xal (fun b hb => hb.elim
        (fun hb => mem_wr_neA hal_st (hfa b (.nslot b (.ext b hb))) (fun e => hExt_st (e ▸ hb)))
        (fun hb => by
          have hb0 : VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b := hksb4 ▸ hb
          exact mem_wr_neA hal_st (hfa b (.nslot b (.vs b hb0))) (fun e => hVs_st (e ▸ hb0))))
        ⟨rfl, fun p hp => hVs_kh5 _ (Or.inl hp)⟩
        (PtClosedA.of_cap fun y hy => Or.inl (hcap_sl5 y (Or.inl hy))) }
  have hS2_5 : Stage2CoreA (L := L) Z s5 σ5 :=
    ⟨fun r hr => by rw [hExt_kh5 r (Or.inr (Or.inl hr))]; exact hS2_4.obj r hr,
     fun p es hkp => by
       have hne : p ≠ specPtr ct := fun e => by subst e; rw [updKSc_same] at hkp; cases hkp
       rw [hσ5_eq_st] at hkp; unfold stUpdA setObjA at hkp; simp [Function.update, hne] at hkp
       exact hS2_4.back p es hkp,
     fun y hy p l mp asid va hc => by rw [hcap_sl5 y (Or.inl hy)] at hc; exact hS2_4.cap y hy p l mp asid va hc⟩
  have hHV_5 : HighVSpaceCoreA (L := L) Z s5 σ5 :=
    ⟨fun r hr => by rw [hExt_kh5 r (Or.inr (Or.inr (Or.inl hr)))]; exact hHV_4.obj r hr,
     fun p l1 hkp => by
       have hne : p ≠ specPtr ct := fun e => by subst e; rw [updKSc_same] at hkp; cases hkp
       rw [hσ5_eq_st] at hkp; unfold stUpdA setObjA at hkp; simp [Function.update, hne] at hkp
       exact hHV_4.back p l1 hkp,
     fun y hy p mp asid hc => by rw [hcap_sl5 y (Or.inl hy)] at hc; exact hHV_4.cap y hy p mp asid hc⟩
  have hvc_mem5 : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      (v = vc → o ≠ 24#u64 ∧ o ≠ 32#u64 ∧ o ≠ 40#u64) →
      L.mem s5 (wa v o) = L.mem s (wa v o) := fun v hv o ho ho8 hne =>
    hmem_other5 (wa v o) (aligned_wa (X.vcpu.place.vc_al hv) o ho8)
      (vc_off_ne X.vcpu.place hv hvc ho (by decide) (fun e => by subst e; exact (hne rfl).1))
      (vc_off_ne X.vcpu.place hv hvc ho (by decide) (fun e => by subst e; exact (hne rfl).2.1))
      (vc_off_ne X.vcpu.place hv hvc ho (by decide) (fun e => by subst e; exact (hne rfl).2.2))
      (by rw [runVcpuA_eq]; exact X.vcpu.place.disj_tcb v hv ct hct o 3672#u64 ho (by decide))
      (by rw [stA_eq]; exact X.vcpu.place.disj_tcb v hv ct hct o 3328#u64 ho (by decide))
  have hvc_24 : L.mem s5 (wa vc 24#u64) = ct := by
    have h1 : L.mem s5 (wa vc 24#u64) = L.mem s4 (wa vc 24#u64) :=
      mem_wr_neA hal_st hal_24 (by rw [stA_eq]; exact (X.vcpu.place.disj_tcb vc hvc ct hct 24#u64 3328#u64 (by decide) (by decide)).symm)
    rw [h1]
    simp only [s4, s3, s2, s1]
    rw [mem_wr_neA hal_rv hal_24 (by rw [runVcpuA_eq]; exact (X.vcpu.place.disj_tcb vc hvc ct hct 24#u64 3672#u64 (by decide) (by decide)).symm),
        mem_wr_neA hal_40 hal_24 (vc_off_ne X.vcpu.place hvc hvc (by decide) (by decide) (fun _ => by decide)),
        mem_wr_neA hal_32 hal_24 (vc_off_ne X.vcpu.place hvc hvc (by decide) (by decide) (fun _ => by decide)),
        L.mem_wr_same hal_24]
  have hvc_32 : L.mem s5 (wa vc 32#u64) = offset := by
    have h1 : L.mem s5 (wa vc 32#u64) = L.mem s4 (wa vc 32#u64) :=
      mem_wr_neA hal_st hal_32 (by rw [stA_eq]; exact (X.vcpu.place.disj_tcb vc hvc ct hct 32#u64 3328#u64 (by decide) (by decide)).symm)
    rw [h1]
    simp only [s4, s3, s2]
    rw [mem_wr_neA hal_rv hal_32 (by rw [runVcpuA_eq]; exact (X.vcpu.place.disj_tcb vc hvc ct hct 32#u64 3672#u64 (by decide) (by decide)).symm),
        mem_wr_neA hal_40 hal_32 (vc_off_ne X.vcpu.place hvc hvc (by decide) (by decide) (fun _ => by decide)),
        L.mem_wr_same hal_32]
  have hvc_40 : L.mem s5 (wa vc 40#u64) = out_mask := by
    have h1 : L.mem s5 (wa vc 40#u64) = L.mem s4 (wa vc 40#u64) :=
      mem_wr_neA hal_st hal_40 (by rw [stA_eq]; exact (X.vcpu.place.disj_tcb vc hvc ct hct 40#u64 3328#u64 (by decide) (by decide)).symm)
    rw [h1]
    simp only [s4, s3]
    rw [mem_wr_neA hal_rv hal_40 (by rw [runVcpuA_eq]; exact (X.vcpu.place.disj_tcb vc hvc ct hct 40#u64 3672#u64 (by decide) (by decide)).symm),
        L.mem_wr_same hal_40]
  have hct_rv5 : L.mem s5 (runVcpuA ct) = vc := by
    rw [mem_wr_neA hal_st hal_rv (by rw [stA_eq, runVcpuA_eq]; exact field_ne hta hta (by decide) (by decide) (fun _ => by decide)),
        L.mem_wr_same hal_rv]
  have hVcCore5 : VcpuCoreA (L := L) Z s5 σ5 := by
    refine ⟨fun v hv => ?_, fun p xv hkp => ?_, fun t ht => ?_, fun y hy p hc => ?_⟩
    · by_cases hveq : v = vc
      · subst v
        refine ⟨v1, by rw [updKSc_other _ hne_vc_ct, updKSc_same], ?_, ?_⟩
        · rw [← wa_zeroA vc, hvc_mem5 vc hvc 0#u64 (by decide) (by decide) (fun _ => ⟨by decide, by decide, by decide⟩), wa_zeroA]
          obtain ⟨v0', hkv0', hvt0, -⟩ := X.vcpu.core.obj vc hvc
          rw [hkv0] at hkv0'; cases hkv0'; exact hvt0
        · rw [hvc_24]; unfold optRefA; rw [if_neg hct_ne0]
      · have hne1 : specPtr v ≠ specPtr ct := fun e => by
          obtain ⟨v0', hkv0', -, -⟩ := X.vcpu.core.obj v hv; rw [e, hkt0] at hkv0'; cases hkv0'
        have hne2 : specPtr v ≠ specPtr vc := fun e => hveq (specPtr_inj e)
        obtain ⟨xv, hkv, hvt, hrc⟩ := X.vcpu.core.obj v hv
        refine ⟨xv, by rw [updKSc_other _ hne1, updKSc_other _ hne2]; exact hkv, ?_, ?_⟩
        · rw [← wa_zeroA v, hvc_mem5 v hv 0#u64 (by decide) (by decide) (fun e => absurd e hveq), wa_zeroA]; exact hvt
        · rw [hvc_mem5 v hv 24#u64 (by decide) (by decide) (fun e => absurd e hveq)]; exact hrc
    · by_cases hpc : p = specPtr vc
      · subst hpc; exact ⟨vc, hvc, rfl⟩
      · have hne1 : p ≠ specPtr ct := fun e => by subst e; rw [updKSc_same] at hkp; cases hkp
        rw [updKSc_other _ hne1, updKSc_other _ hpc] at hkp
        exact X.vcpu.core.back p xv hkp
    · by_cases hteq : t = ct
      · subst t
        refine ⟨x1, updKSc_same _ _ _, ?_, ?_⟩
        · rw [htcb_other5 ct hct 3664#u64 (by decide) (by decide) (fun _ => ⟨by decide, by decide⟩)]
          obtain ⟨x0', hkt0', htv0', -⟩ := X.vcpu.core.tcb ct hct
          rw [hkt0] at hkt0'; cases hkt0'; exact htv0'
        · rw [hct_rv5]; unfold optRefA; rw [if_neg hvc_ne0]
      · have hne1 : specPtr t ≠ specPtr ct := fun e => hteq (specPtr_inj e)
        have hne2 : specPtr t ≠ specPtr vc := fun e => by
          obtain ⟨xt', hkt', -, -⟩ := X.vcpu.core.tcb t ht; rw [e, hkv0] at hkt'; cases hkt'
        obtain ⟨xt, hkt, htv, hrv⟩ := X.vcpu.core.tcb t ht
        refine ⟨xt, by rw [updKSc_other _ hne1, updKSc_other _ hne2]; exact hkt, ?_, ?_⟩
        · rw [htcb_other5 t ht 3664#u64 (by decide) (by decide) (fun e => absurd e hteq)]; exact htv
        · rw [runVcpuA_eq, htcb_other5 t ht 3672#u64 (by decide) (by decide) (fun e => absurd e hteq), ← runVcpuA_eq]; exact hrv
    · rw [hcap_sl5 y (Or.inl hy)] at hc
      unfold capAtA at hc; rw [(hslot4 y (Or.inl hy)).1, (hslot4 y (Or.inl hy)).2.1] at hc
      exact X.vcpu.core.cap y hy p hc
  have hidle5 : ∀ c ∈ Z.Cs,
      L.mem s5 (L.nodeAt s5 c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) := fun c hc => by
    rw [nodeAt_ksb (L.ksb_wr _ _ _),
        hnd5_eq c (hCs c hc) layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide),
        nodeAt_ksb hksb4]
    exact hnode_eq4 c _ (hCs c hc) (by unfold layout.node.IDLE_THREAD; decide) (hfa _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl)))))
  have hV5 : VcpuRelA (L := L) Z OS Ub s5 σ5 := by
    refine ⟨hVcCore5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, X.vcpu.arch,
      by rw [hksb5]; exact X.vcpu.place⟩
    · intro v hv; rw [hvc_mem5 v hv 8#u64 (by decide) (by decide) (fun _ => ⟨by decide, by decide, by decide⟩)]; exact X.vcpu.owner v hv
    · intro v hv x hkx
      rw [hvc_mem5 v hv 16#u64 (by decide) (by decide) (fun _ => ⟨by decide, by decide, by decide⟩)]
      by_cases hveq : v = vc
      · subst v; rw [updKSc_other _ hne_vc_ct, updKSc_same] at hkx
        have hx : x = v1 := ArchKernelObj.vcpu.inj (KernelObject.archObj.inj (Option.some.inj hkx.symm))
        subst hx; exact X.vcpu.vppi vc hvc v0 hkv0
      · have hne1 : specPtr v ≠ specPtr ct := fun e => by
          obtain ⟨v0', hkv0', -, -⟩ := X.vcpu.core.obj v hv; rw [e, hkt0] at hkv0'; cases hkv0'
        rw [updKSc_other _ hne1, updKSc_other _ (fun e => hveq (specPtr_inj e))] at hkx; exact X.vcpu.vppi v hv x hkx
    · intro v hv x hkx
      by_cases hveq : v = vc
      · subst v; rw [updKSc_other _ hne_vc_ct, updKSc_same] at hkx
        have hx : x = v1 := ArchKernelObj.vcpu.inj (KernelObject.archObj.inj (Option.some.inj hkx.symm))
        subst hx; rw [hvc_32]
      · have hne1 : specPtr v ≠ specPtr ct := fun e => by
          obtain ⟨v0', hkv0', -, -⟩ := X.vcpu.core.obj v hv; rw [e, hkt0] at hkv0'; cases hkv0'
        rw [updKSc_other _ hne1, updKSc_other _ (fun e => hveq (specPtr_inj e))] at hkx
        rw [hvc_mem5 v hv 32#u64 (by decide) (by decide) (fun e => absurd e hveq)]; exact X.vcpu.runOff v hv x hkx
    · intro v hv x hkx
      by_cases hveq : v = vc
      · subst v; rw [updKSc_other _ hne_vc_ct, updKSc_same] at hkx
        have hx : x = v1 := ArchKernelObj.vcpu.inj (KernelObject.archObj.inj (Option.some.inj hkx.symm))
        subst hx; exact ⟨by rw [hvc_40], hout_mask⟩
      · have hne1 : specPtr v ≠ specPtr ct := fun e => by
          obtain ⟨v0', hkv0', -, -⟩ := X.vcpu.core.obj v hv; rw [e, hkt0] at hkv0'; cases hkv0'
        rw [updKSc_other _ hne1, updKSc_other _ (fun e => hveq (specPtr_inj e))] at hkx
        rw [hvc_mem5 v hv 40#u64 (by decide) (by decide) (fun e => absurd e hveq)]; exact X.vcpu.runOut v hv x hkx
    · intro v hv x hkx i hi
      have hlt : (vcpuRegOffA i).val < 4096 := by rw [vcpuRegOffA_val hi]; omega
      have h8 : (vcpuRegOffA i).val % 8 = 0 := by rw [vcpuRegOffA_val hi]; omega
      rw [vcpuRegWA, hvc_mem5 v hv (vcpuRegOffA i) hlt h8 (fun _ =>
        ⟨fun e => by have h24 : (24#u64).val = 24 := rfl; have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi, h24] at this; omega,
         fun e => by have h32 : (32#u64).val = 32 := rfl; have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi, h32] at this; omega,
         fun e => by have h40 : (40#u64).val = 40 := rfl; have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi, h40] at this; omega⟩)]
      by_cases hveq : v = vc
      · subst v; rw [updKSc_other _ hne_vc_ct, updKSc_same] at hkx
        have hx : x = v1 := ArchKernelObj.vcpu.inj (KernelObject.archObj.inj (Option.some.inj hkx.symm))
        subst hx; exact X.vcpu.regs vc hvc v0 hkv0 i hi
      · have hne1 : specPtr v ≠ specPtr ct := fun e => by
          obtain ⟨v0', hkv0', -, -⟩ := X.vcpu.core.obj v hv; rw [e, hkt0] at hkv0'; cases hkv0'
        rw [updKSc_other _ hne1, updKSc_other _ (fun e => hveq (specPtr_inj e))] at hkx; exact X.vcpu.regs v hv x hkx i hi
    · intro v hv t ht hne
      rw [← wa_zeroA v, hvc_mem5 v hv 0#u64 (by decide) (by decide) (fun _ => ⟨by decide, by decide, by decide⟩), wa_zeroA] at ht
      obtain ⟨htT, htv⟩ := X.vcpu.bind_v2t v hv t ht hne
      exact ⟨htT, by rw [htcb_other5 t htT 3664#u64 (by decide) (by decide) (fun _ => ⟨by decide, by decide⟩)]; exact htv⟩
    · intro t ht v hv hne
      rw [htcb_other5 t ht 3664#u64 (by decide) (by decide) (fun _ => ⟨by decide, by decide⟩)] at hv
      obtain ⟨hvV, hvt⟩ := X.vcpu.bind_t2v t ht v hv hne
      exact ⟨hvV, by rw [← wa_zeroA v, hvc_mem5 v hvV 0#u64 (by decide) (by decide) (fun _ => ⟨by decide, by decide, by decide⟩), wa_zeroA]; exact hvt⟩
    · intro v hv c hc hne
      by_cases hveq : v = vc
      · subst hveq; rw [hvc_24] at hc; subst hc; exact ⟨hct, hct_rv5⟩
      · rw [hvc_mem5 v hv 24#u64 (by decide) (by decide) (fun e => absurd e hveq)] at hc
        obtain ⟨hcT, hcv⟩ := X.vcpu.run_v2c v hv c hc hne
        have hc_ne_ct : c ≠ ct := fun e => by subst e; rw [hrv0] at hcv; exact (X.vcpu.place.al v hv).1 hcv.symm
        exact ⟨hcT, by rw [runVcpuA_eq, htcb_other5 c hcT 3672#u64 (by decide) (by decide) (fun e => absurd e hc_ne_ct), ← runVcpuA_eq]; exact hcv⟩
    · intro c hc v hv hne
      by_cases hceq : c = ct
      · subst hceq; rw [hct_rv5] at hv; subst hv; exact ⟨hvc, hvc_24⟩
      · rw [runVcpuA_eq, htcb_other5 c hc 3672#u64 (by decide) (by decide) (fun e => absurd e hceq), ← runVcpuA_eq] at hv
        obtain ⟨hvV, hvc'⟩ := X.vcpu.run_c2v c hc v hv hne
        have hv_ne_vc : v ≠ vc := fun e => by subst e; rw [hrc0] at hvc'; exact (hU.tcb_al c hc).ne0 (congrArg UScalar.val hvc'.symm)
        exact ⟨hvV, by rw [hvc_mem5 v hvV 24#u64 (by decide) (by decide) (fun e => absurd e hv_ne_vc)]; exact hvc'⟩
    · intro c hc hne
      by_cases hceq : c = ct
      · subst hceq; exact L.mem_wr_same hal_st
      · rw [runVcpuA_eq, htcb_other5 c hc 3672#u64 (by decide) (by decide) (fun e => absurd e hceq), ← runVcpuA_eq] at hne
        rw [stA_eq, htcb_other5 c hc 3328#u64 (by decide) (by decide) (fun e => absurd e hceq), ← stA_eq]
        exact X.vcpu.run_state c hc hne
    · intro t ht hne
      rw [htcb_other5 t ht 3664#u64 (by decide) (by decide) (fun _ => ⟨by decide, by decide⟩)] at hne
      have ht_ne_ct : t ≠ ct := fun e => by subst e; exact hne htv0
      rw [runVcpuA_eq, htcb_other5 t ht 3672#u64 (by decide) (by decide) (fun e => absurd e ht_ne_ct), ← runVcpuA_eq]
      exact X.vcpu.bind_run_disj t ht hne
    · intro c hc
      rw [hidle5 c hc]
      have hidT := hIdleT c hc
      have hid_ne : L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ≠ ct := hct_not_idle c hc
      rw [htcb_other5 _ hidT 3664#u64 (by decide) (by decide) (fun e => absurd e hid_ne),
          runVcpuA_eq, htcb_other5 _ hidT 3672#u64 (by decide) (by decide) (fun e => absurd e hid_ne), ← runVcpuA_eq]
      exact X.vcpu.idle_no_vcpu c hc
    · intro v hv hact
      by_cases hveq : v = vc
      · subst v
        obtain ⟨y, hy, hcap⟩ := hvc_live
        refine ⟨y, hy, ?_⟩
        rw [hcap_os5 y hy]
        obtain ⟨h0, h8, -, -⟩ := hos4 y hy
        unfold capAtA; rw [h0, h8]; exact hcap
      · rw [← wa_zeroA v, hvc_mem5 v hv 0#u64 (by decide) (by decide) (fun e => absurd e hveq), wa_zeroA,
            hvc_mem5 v hv 24#u64 (by decide) (by decide) (fun e => absurd e hveq)] at hact
        obtain ⟨y, hy, hcap⟩ := X.vcpu.live v hv hact
        refine ⟨y, hy, ?_⟩
        rw [hcap_os5 y hy]
        obtain ⟨h0, h8, -, -⟩ := hos4 y hy
        unfold capAtA; rw [h0, h8]; exact hcap
  have hTr5 : TreeA st OS Z.G.chains Z.G.par s5 := hTr4.keepO hos5_4
  have hCar5 : CarryA Z (L.mem s5) σ5 := by
    refine ⟨hCar4.1.of_capsA rfl (fun _ h => h) (fun _ h => h) (fun y hy => Or.inl (hcap_os5 y (hsub y hy))),
      hCar4.2.of_keepA hTy5.1 hTy5.2 fun y hy => ?_⟩
    rw [hcap_os5 y ((hTr4.lk.members y).1 hy).1]; exact CapFinEqA.refl _
  have hF5 : FrameMemRelA Z OS Ub (L.ksb s5) (L.mem s5) σ5.machineState.underlyingMemory :=
    ⟨hF4.aligned,
     fun b hb => by
       rw [mem_wr_neA hal_st (hF4.aligned b hb)
         (fun e => hF4.disj_tcb b hb ct hct 3328#u64 (by decide) (by rw [← stA_eq]; exact e.symm))]
       exact hF4.agree b hb,
     fun y hy ptr sz r mp s2 asid va hcap => by
       rw [hcap_os5 y hy] at hcap; exact hF4.frames y hy ptr sz r mp s2 asid va hcap,
     hF4.disj_os, hF4.disj_slots, hF4.disj_tcb, hF4.disj_sc, by rw [L.ksb_wr]; exact hF4.disj_ks⟩
  have hR5 : TcbRegsRelA (L.mem s5) σ5 Z.T := fun t ht x hkx r => by
    obtain ⟨hK, hreg⟩ := regA_eq_wa_KA t r
    have h3328 : (3328#u64).val = 3328 := rfl
    have h3672 : (3672#u64).val = 3672 := rfl
    rw [hreg, htcb_other5 t ht _ (by have := regIdxA_lt r; omega) (by omega)
      (fun _ => ⟨fun e => by have := congrArg UScalar.val e; rw [h3672] at this; have := regIdxA_lt r; omega,
                 fun e => by have := congrArg UScalar.val e; rw [h3328] at this; have := regIdxA_lt r; omega⟩), ← hreg]
    by_cases hteq : t = ct
    · subst hteq; rw [updKSc_same] at hkx; cases hkx; exact X.regs ct hct x0 hkt0 r
    · have hne1 : specPtr t ≠ specPtr ct := fun e => hteq (specPtr_inj e)
      have hne2 : specPtr t ≠ specPtr vc := fun e => by
        obtain ⟨xt', hkt', -, -⟩ := X.vcpu.core.tcb t ht; rw [e, hkv0] at hkt'; cases hkt'
      rw [updKSc_other _ hne1, updKSc_other _ hne2] at hkx; exact X.regs t ht x hkx r
  refine ⟨hsts_ok, hsp_step, ⟨⟨hJ5, ⟨hVcCore5, hS2_5, hHV_5⟩⟩, hTr5, hCar5, hV5, hF5, hR5⟩,
    fun y hy => ⟨(hos5_4 y hy).1.trans (hos4 y hy).1, (hos5_4 y hy).2.1.trans (hos4 y hy).2.1,
      (hos5_4 y hy).2.2.1.trans (hos4 y hy).2.2.1, (hos5_4 y hy).2.2.2.trans (hos4 y hy).2.2.2⟩,
    fun t ht => ⟨by rw [inqA_eq, htcb_other5 t ht 3592#u64 (by decide) (by decide) (fun _ => ⟨by decide, by decide⟩), ← inqA_eq],
                 by rw [scA_eq, htcb_other5 t ht 3464#u64 (by decide) (by decide) (fun _ => ⟨by decide, by decide⟩), ← scA_eq]⟩,
    fun c hc => by rw [mem_wr_neA hal_st (hSc_st c hc).2.2.2 (hSc_st c hc).2.2.1]; exact hsc_max4 c hc,
    hidle5⟩

end run_helpers

/-! ## Section 3: `write_state_from_frame` write-set framing & `TS_RESTART` commutation -/

section write_frame_comm
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- Address footprint of `vcpu.write_state_from_frame`: VCPU register words `0..63` of `vc`
and TCB register words (`256 ≤ K < 3328`) of `v_tcb`. -/
def VcpuWriteFrameSetA (vc v_tcb : U64) (b : U64) : Prop :=
  b = wa vc 16#u64 ∨
  (∃ i, i < 64 ∧ b = vcpuRegWA vc i) ∨
  (∃ K : U64, 256 ≤ K.val ∧ K.val < 3328 ∧ b = wa v_tcb K)

private theorem reg_set_writesInA {s : S} {vc v_tcb idx val : U64}
    (hal : Aligned vc) (hidx : idx.val < 64) :
    vcpu.reg_set st s vc idx val ⦃ s' => WritesIn st s s' (VcpuWriteFrameSetA vc v_tcb) ⦄ := by
  unfold vcpu.reg_set
  have hidx_eq : idx = ⟨BitVec.ofNat 64 idx.val⟩ := by
    apply UScalar.eq_of_val_eq; change idx.val = (BitVec.ofNat 64 idx.val).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hidx_eq, vcpu_reg_addr_eqA vc hidx, bind_ok, L.write_eq, WP.spec_ok]
  have hal_r : Aligned (vcpuRegWA vc idx.val) := by
    unfold vcpuRegWA; exact aligned_wa hal _ (by rw [vcpuRegOffA_val hidx]; omega)
  exact writesIn_wr1A hal_r (Or.inr (Or.inl ⟨idx.val, hidx, rfl⟩))

private theorem copy_reg_range_from_frame_writesInA {s : S} {vc v_tcb frame start end_ : U64}
    (hal : Aligned vc) (hend : end_.val < 64) :
    vcpu.copy_reg_range_from_frame st s vc frame start end_ ⦃ s' =>
      WritesIn st s s' (VcpuWriteFrameSetA vc v_tcb) ⦄ := by
  unfold vcpu.copy_reg_range_from_frame vcpu.copy_reg_range_from_frame_loop
  let Inv : (S × U64) → Prop := fun (s0, cur) => WritesIn st s s0 (VcpuWriteFrameSetA vc v_tcb)
  apply loop.spec_decr_nat (measure := fun p => end_.val + 1 - p.2.val) (inv := Inv)
    (post := fun s' => WritesIn st s s' (VcpuWriteFrameSetA vc v_tcb))
  swap
  · exact writesIn_reflA
  rintro ⟨s0, cur⟩ hw0
  dsimp only
  unfold vcpu.copy_reg_range_from_frame_loop.body
  by_cases hle : cur ≤ end_
  · rw [ite_eq_left hle]
    have hcur64 : cur.val < 64 := by change cur.val ≤ end_.val at hle; omega
    have h8v : (8#u64).val = 8 := rfl
    have h1v : (1#u64).val = 1 := rfl
    rw [u64_mul_ok (by rw [h8v]; omega), bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
    refine WP.spec_bind (reg_set_writesInA (v_tcb := v_tcb) hal hcur64) ?_
    intro s1 hw1
    rw [u64_add_ok (by rw [h1v]; omega), bind_ok, WP.spec_ok]
    have hc1_val : (⟨BitVec.ofNat 64 (cur.val + (1#u64).val)⟩ : U64).val = cur.val + 1 := by
      change (BitVec.ofNat 64 (cur.val + 1)).toNat = cur.val + 1
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hle' : cur.val ≤ end_.val := hle
    exact ⟨writesIn_trans1A hw0 hw1, by rw [hc1_val]; omega⟩
  · rw [ite_eq_right hle, WP.spec_ok]; exact hw0

private theorem sync_vgic_status_writesInA {s : S} {vc v_tcb lrs : U64} {gic_v3 : Bool}
    (hal : Aligned vc) (hlrs : lrs.val ≤ 16) :
    vcpu.sync_vgic_status st s vc lrs gic_v3 ⦃ s' =>
      WritesIn st s s' (VcpuWriteFrameSetA vc v_tcb) ⦄ := by
  have hrg : ∀ r : U64, r.val < 64 → vcpu.reg_get st s vc r = ok (L.mem s (vcpuRegWA vc r.val)) := fun r hr => by
    unfold vcpu.reg_get
    have heq : r = ⟨BitVec.ofNat 64 r.val⟩ := by
      apply UScalar.eq_of_val_eq; change _ = (BitVec.ofNat 64 _).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    conv_lhs => rw [heq, vcpu_reg_addr_eqA vc hr, bind_ok, L.read_eq]
  have hloop : vcpu.sync_vgic_status_loop st s vc lrs gic_v3 0#u64 0#u64 0#u64 false 0#u64 ⦃ _ => True ⦄ := by
    unfold vcpu.sync_vgic_status_loop
    let Inv : U64 × U64 × U64 × Bool × U64 → Prop :=
      fun p => p.2.2.1.val ≤ p.2.2.2.2.val ∧ p.2.2.2.2.val ≤ lrs.val
    apply loop.spec_decr_nat (measure := fun p => lrs.val - p.2.2.2.2.val) (inv := Inv) (post := fun _ => True)
    swap
    · exact ⟨by decide, Nat.zero_le _⟩
    rintro ⟨elrsr, eisr, valid_lrs, has_pend, cur⟩ ⟨hvl_le, hcur_le⟩
    dsimp only [Inv] at hvl_le hcur_le ⊢
    unfold vcpu.sync_vgic_status_loop.body
    by_cases hlt : cur < lrs
    · rw [ite_eq_left hlt]
      have hcur_lt : cur.val < lrs.val := hlt
      have hcur16 : cur.val < 16 := by omega
      have hvl16 : valid_lrs.val < 16 := by omega
      have hlr0 : fl4_abi.consts.vcpu_reg.VGIC_LR0.val = 48 := by unfold fl4_abi.consts.vcpu_reg.VGIC_LR0; rfl
      have hidx64 : (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 cur).val < 64 := by
        rw [wa_valP, hlr0, Nat.mod_eq_of_lt (by omega)]; omega
      rw [lift_ok, bind_ok, hrg _ hidx64, bind_ok]
      have hshr : ∀ (u : U64) (sh : I32) (hsh : 0 ≤ sh.val ∧ sh.val < 64),
          u >>> sh = ok ⟨u.bv >>> sh.val.toNat⟩ := fun _ _ hsh => u64_shr_i32_ok hsh.1 hsh.2
      have hlf : (if gic_v3 then do
          let i2 ← L.mem s (vcpuRegWA vc (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 cur).val) >>> 62#i32
          let i3 ← lift (i2 &&& 3#u64)
          let i4 ← L.mem s (vcpuRegWA vc (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 cur).val) >>> 61#i32
          let i5 ← lift (i4 &&& 1#u64)
          let i6 ← L.mem s (vcpuRegWA vc (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 cur).val) >>> 41#i32
          let i7 ← lift (i6 &&& 1#u64)
          ok (i3, i5, i7)
        else do
          let i2 ← L.mem s (vcpuRegWA vc (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 cur).val) >>> 28#i32
          let i3 ← lift (i2 &&& 3#u64)
          let i4 ← L.mem s (vcpuRegWA vc (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 cur).val) >>> 31#i32
          let i5 ← lift (i4 &&& 1#u64)
          let i6 ← L.mem s (vcpuRegWA vc (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 cur).val) >>> 19#i32
          let i7 ← lift (i6 &&& 1#u64)
          ok (i3, i5, i7)) ⦃ _ => True ⦄ := by
        cases gic_v3
        · rw [ite_eq_right (by decide), hshr _ 28#i32 (by decide), bind_ok, lift_ok, bind_ok,
              hshr _ 31#i32 (by decide), bind_ok, lift_ok, bind_ok,
              hshr _ 19#i32 (by decide), bind_ok, lift_ok, bind_ok, WP.spec_ok]; trivial
        · rw [ite_eq_left rfl, hshr _ 62#i32 (by decide), bind_ok, lift_ok, bind_ok,
              hshr _ 61#i32 (by decide), bind_ok, lift_ok, bind_ok,
              hshr _ 41#i32 (by decide), bind_ok, lift_ok, bind_ok, WP.spec_ok]; trivial
      refine WP.spec_bind hlf ?_
      rintro ⟨st_lr, hw_lr, eoi_lr⟩ _
      have h1v : (1#u64).val = 1 := rfl
      have hc1_val : (⟨BitVec.ofNat 64 (cur.val + (1#u64).val)⟩ : U64).val = cur.val + 1 := by
        change (BitVec.ofNat 64 (cur.val + 1)).toNat = cur.val + 1
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hv1_val : (⟨BitVec.ofNat 64 (valid_lrs.val + 1)⟩ : U64).val = valid_lrs.val + 1 := by
        change (BitVec.ofNat 64 (valid_lrs.val + 1)).toNat = valid_lrs.val + 1
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hshl := u64_shl_u64_ok (x := 1#u64) (y := cur) (by omega : cur.val < 64)
      have hadd_v := u64_add_ok (x := valid_lrs) (y := 1#u64) (by rw [h1v]; omega)
      have hadd_c := u64_add_ok (x := cur) (y := 1#u64) (by rw [h1v]; omega)
      refine WP.spec_bind (Pₘ := fun p => p.2.2.1.val ≤ cur.val + 1) ?_ ?_
      · split_ifs <;> simp [hshl, hadd_v, lift_ok, bind_ok, WP.spec_ok] <;>
          first | omega | (rw [hv1_val]; omega)
      · rintro ⟨elrsr1, eisr1, valid_lrs1, has_pend1⟩ hvl1
        simp only [hadd_c, bind_ok]
        change ok (ControlFlow.cont (elrsr1, eisr1, valid_lrs1, has_pend1, (⟨BitVec.ofNat 64 (cur.val + (1#u64).val)⟩ : U64))) ⦃ _ => _ ⦄
        rw [WP.spec_ok]
        exact ⟨⟨by rw [hc1_val]; exact hvl1, by rw [hc1_val]; omega⟩, by rw [hc1_val]; omega⟩
    · rw [ite_eq_right hlt, WP.spec_ok]; trivial
  unfold vcpu.sync_vgic_status
  refine WP.spec_bind hloop ?_
  rintro ⟨elrsr, eisr, valid_lrs, has_pend⟩ _
  simp only [hrg fl4_abi.consts.vcpu_reg.VGIC_HCR (by unfold fl4_abi.consts.vcpu_reg.VGIC_HCR; decide),
      hrg fl4_abi.consts.vcpu_reg.VGIC_VMCR (by unfold fl4_abi.consts.vcpu_reg.VGIC_VMCR; decide), bind_ok]
  have hsh : ∀ (k : I32) (hk : 0 ≤ k.val ∧ k.val < 64), 1#u64 <<< k = ok ⟨(1#u64).bv <<< k.val.toNat⟩ :=
    fun _ hk => u64_shl_i32_ok hk.1 hk.2
  have hshr27 := u64_shr_i32_ok (x := L.mem s (vcpuRegWA vc fl4_abi.consts.vcpu_reg.VGIC_HCR.val)) (y := 27#i32) (by decide) (by decide)
  refine WP.spec_bind (Pₘ := fun _ => True) (by split_ifs <;> (try simp only [hsh 0#i32 (by decide), lift_ok, bind_ok]) <;> rw [WP.spec_ok] <;> trivial) fun _ _ => ?_
  rw [hsh 1#i32 (by decide), bind_ok, lift_ok, bind_ok]
  refine WP.spec_bind (Pₘ := fun _ => True) (by split_ifs <;> (try simp only [lift_ok, bind_ok]) <;> (try split_ifs) <;> (try simp only [lift_ok, bind_ok]) <;> rw [WP.spec_ok] <;> trivial) fun _ _ => ?_
  rw [hsh 2#i32 (by decide), bind_ok, lift_ok, bind_ok]
  refine WP.spec_bind (Pₘ := fun _ => True) (by split_ifs <;> (try simp only [hshr27, lift_ok, bind_ok]) <;> (try split_ifs) <;> (try simp only [lift_ok, bind_ok]) <;> rw [WP.spec_ok] <;> trivial) fun _ _ => ?_
  rw [hsh 3#i32 (by decide), bind_ok, lift_ok, bind_ok]
  refine WP.spec_bind (Pₘ := fun _ => True) (by split_ifs <;> (try simp only [lift_ok, bind_ok]) <;> (try split_ifs) <;> (try simp only [lift_ok, bind_ok]) <;> rw [WP.spec_ok] <;> trivial) fun _ _ => ?_
  rw [hsh 4#i32 (by decide), bind_ok, lift_ok, bind_ok]
  refine WP.spec_bind (Pₘ := fun _ => True) (by split_ifs <;> (try simp only [hsh 0#i32 (by decide), lift_ok, bind_ok]) <;> (try split_ifs) <;> (try simp only [lift_ok, bind_ok]) <;> rw [WP.spec_ok] <;> trivial) fun _ _ => ?_
  rw [hsh 5#i32 (by decide), bind_ok, lift_ok, bind_ok]
  refine WP.spec_bind (Pₘ := fun _ => True) (by split_ifs <;> (try simp only [hsh 0#i32 (by decide), lift_ok, bind_ok]) <;> (try split_ifs) <;> (try simp only [lift_ok, bind_ok]) <;> rw [WP.spec_ok] <;> trivial) fun _ _ => ?_
  rw [hsh 6#i32 (by decide), bind_ok, lift_ok, bind_ok]
  refine WP.spec_bind (Pₘ := fun _ => True) (by split_ifs <;> (try simp only [lift_ok, bind_ok]) <;> (try split_ifs) <;> (try simp only [lift_ok, bind_ok]) <;> rw [WP.spec_ok] <;> trivial) fun _ _ => ?_
  rw [hsh 7#i32 (by decide), bind_ok, lift_ok, bind_ok]
  refine WP.spec_bind (Pₘ := fun _ => True) (by split_ifs <;> (try simp only [lift_ok, bind_ok]) <;> (try split_ifs) <;> (try simp only [lift_ok, bind_ok]) <;> rw [WP.spec_ok] <;> trivial) fun _ _ => ?_
  refine WP.spec_bind (reg_set_writesInA (v_tcb := v_tcb) hal (by unfold fl4_abi.consts.vcpu_reg.VGIC_ELRSR; decide)) ?_
  intro s1 hw1
  refine WP.spec_bind (reg_set_writesInA (v_tcb := v_tcb) hal (by unfold fl4_abi.consts.vcpu_reg.VGIC_EISR; decide)) ?_
  intro s2 hw2
  refine WP.spec_mono (reg_set_writesInA (v_tcb := v_tcb) hal (by unfold fl4_abi.consts.vcpu_reg.VGIC_MISR; decide)) ?_
  intro s3 hw3
  exact writesIn_trans1A (writesIn_trans1A hw1 hw2) hw3

private theorem write_loop_lr_writesInA {s : S} {vc v_tcb lrs : U64}
    {vgic : Array U64 16#usize} (hal : Aligned vc) (hlrs : lrs.val ≤ 16) :
    vcpu.write_state_from_frame_loop0 st s vc vgic lrs 0#u64 ⦃ s' =>
      WritesIn st s s' (VcpuWriteFrameSetA vc v_tcb) ⦄ := by
  unfold vcpu.write_state_from_frame_loop0
  apply loop.spec_decr_nat (measure := fun p => lrs.val - p.2.val)
    (inv := fun p => WritesIn st s p.1 (VcpuWriteFrameSetA vc v_tcb))
    (post := fun s' => WritesIn st s s' (VcpuWriteFrameSetA vc v_tcb))
  swap
  · exact writesIn_reflA
  rintro ⟨s0, cur⟩ hw0
  dsimp only
  unfold vcpu.write_state_from_frame_loop0.body
  by_cases hlt : cur < lrs
  · rw [ite_eq_left hlt]
    have hlt_v : cur.val < lrs.val := hlt
    have hcur16 : cur.val < 16 := by omega
    have hlt16 : cur < 16#u64 := hcur16
    rw [ite_eq_left hlt16, lift_ok, bind_ok, lift_ok, bind_ok]
    have hlr0 : fl4_abi.consts.vcpu_reg.VGIC_LR0.val = 48 := by unfold fl4_abi.consts.vcpu_reg.VGIC_LR0; rfl
    have hcast_val : (UScalar.cast .Usize cur).val = cur.val := by
      rw [UScalar.cast_val_eq]
      change cur.val % 2 ^ System.Platform.numBits = cur.val
      exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega)
    have hcast_lt : (UScalar.cast .Usize cur).val < vgic.val.length := by
      rw [vgic.property, hcast_val]; exact hcur16
    refine WP.spec_bind (Array.index_usize_spec vgic (UScalar.cast .Usize cur) hcast_lt) ?_
    intro w _
    have hidx64 : (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 cur).val < 64 := by
      rw [wa_valP, hlr0, Nat.mod_eq_of_lt (by omega)]; omega
    refine WP.spec_bind (reg_set_writesInA (v_tcb := v_tcb) hal hidx64) ?_
    intro s1 hw1
    have h1v : (1#u64).val = 1 := rfl
    rw [u64_add_ok (by rw [h1v]; omega), bind_ok, WP.spec_ok]
    have hc1_val : (⟨BitVec.ofNat 64 (cur.val + (1#u64).val)⟩ : U64).val = cur.val + 1 := by
      change (BitVec.ofNat 64 (cur.val + 1)).toNat = cur.val + 1
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨writesIn_trans1A hw0 hw1, by rw [hc1_val]; omega⟩
  · rw [ite_eq_right hlt, WP.spec_ok]; exact hw0

private theorem write_loop_gprs_writesInA {s : S} {vc v_tcb gprs_base : U64}
    (hta : TcbAddr v_tcb) :
    vcpu.write_state_from_frame_loop1 st s gprs_base v_tcb 0#u64 ⦃ s' =>
      WritesIn st s s' (VcpuWriteFrameSetA vc v_tcb) ⦄ := by
  have hal_t : Aligned v_tcb := by unfold Aligned; have := hta.align; omega
  have hcnt : layout.reg.COUNT.val = 37 := by unfold layout.reg.COUNT; rfl
  unfold vcpu.write_state_from_frame_loop1
  apply loop.spec_decr_nat (measure := fun p => 37 - p.2.val)
    (inv := fun p => WritesIn st s p.1 (VcpuWriteFrameSetA vc v_tcb))
    (post := fun s' => WritesIn st s s' (VcpuWriteFrameSetA vc v_tcb))
  swap
  · exact writesIn_reflA
  rintro ⟨s0, cur⟩ hw0
  dsimp only
  unfold vcpu.write_state_from_frame_loop1.body
  by_cases hlt : cur < layout.reg.COUNT
  · rw [ite_eq_left hlt]
    have hcur37 : cur.val < 37 := by change cur.val < layout.reg.COUNT.val at hlt; omega
    have h8v : (8#u64).val = 8 := rfl
    have h1v : (1#u64).val = 1 := rfl
    have h256v : (256#u64).val = 256 := rfl
    rw [u64_mul_ok (by rw [h8v]; omega), bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
    have hsan : ∀ val, (if cur = layout.reg.SPSR_EL1 then regs.sanitise_vcpu_spsr val else ok val) ⦃ _ => True ⦄ := fun val => by
      by_cases hs : cur = layout.reg.SPSR_EL1
      · rw [ite_eq_left hs, sanitise_vcpu_spsr_eqA, WP.spec_ok]; trivial
      · rw [ite_eq_right hs, WP.spec_ok]; trivial
    refine WP.spec_bind (hsan _) ?_
    intro val _
    rw [eq_of_spec_fd (obj.Tcb.set_reg.spec s0 v_tcb cur val), bind_ok]
    let K : U64 := wa 256#u64 (core.num.U64.wrapping_mul cur 8#u64)
    have hK_val : K.val = 256 + cur.val * 8 := by
      simp only [K, wa_valP, wm_valP, h256v, h8v]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hreg_eq : Endp.regA v_tcb cur = wa v_tcb K := by
      unfold Endp.regA layout.tcb.REGS K
      apply UScalar.eq_of_val_eq
      simp only [wa_valP, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    have hw1 : WritesIn st s0 (L.wr s0 (Endp.regA v_tcb cur) val) (VcpuWriteFrameSetA vc v_tcb) := by
      rw [hreg_eq]
      exact writesIn_wr1A (aligned_wa hal_t K (by omega)) (Or.inr (Or.inr ⟨K, by omega, by omega, rfl⟩))
    rw [u64_add_ok (by rw [h1v]; omega), bind_ok, WP.spec_ok]
    have hc1_val : (⟨BitVec.ofNat 64 (cur.val + (1#u64).val)⟩ : U64).val = cur.val + 1 := by
      change (BitVec.ofNat 64 (cur.val + 1)).toNat = cur.val + 1
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨writesIn_trans1A hw0 hw1, by rw [hc1_val]; omega⟩
  · rw [ite_eq_right hlt, WP.spec_ok]; exact hw0

set_option maxHeartbeats 800000 in
/-- `vcpu.write_state_from_frame` only writes VCPU register words of `vc` (`0..63`) and
TCB register words (`256 ≤ K < 3328`) of `v_tcb = L.mem s vc`. -/
theorem write_state_from_frame_writesInA {s : S} {a : A} {vc v_tcb frame mask : U64}
    {vgic : U64 × Array U64 16#usize}
    (hP : VcpuPlatAgreeA ar) (hal : Aligned vc) (hta : TcbAddr v_tcb)
    (hvc_tcb : L.mem s vc = v_tcb)
    (hne_reg_vc : ∀ i, i < 64 → vcpuRegWA vc i ≠ vc)
    (hne_tcb_vc : ∀ K : U64, 256 ≤ K.val → K.val < 3328 → wa v_tcb K ≠ vc) :
    vcpu.write_state_from_frame st ar s a vc frame mask vgic ⦃ s' =>
      WritesIn st s s' (VcpuWriteFrameSetA vc v_tcb) ⦄ := by
  have hal_t : Aligned v_tcb := by unfold Aligned; have := hta.align; omega
  have hvc_keep : ∀ s0, WritesIn st s s0 (VcpuWriteFrameSetA vc v_tcb) → L.mem s0 vc = v_tcb := fun s0 hw => by
    rw [hw.mem_eq hal (fun h => by
      rcases h with heq | ⟨i, hi, heq⟩ | ⟨K, h1, h2, heq⟩
      · have hv := congrArg UScalar.val heq; rw [wa_valP] at hv
        have h16v : (16#u64).val = 16 := rfl; rw [h16v] at hv; omega
      · exact hne_reg_vc i hi heq.symm
      · exact hne_tcb_vc K h1 h2 heq.symm)]
    exact hvc_tcb
  have hGprs : ∀ s0, WritesIn st s s0 (VcpuWriteFrameSetA vc v_tcb) →
      (do
        let i13 ← fl4_abi.consts.vcpu_state_mask.GPRS
        let i14 ← lift (mask &&& i13)
        if i14 != 0#u64 then do
          let i15 ← 64#u64 * 8#u64
          let gprs_base ← lift (wa frame i15)
          let i16 ← lift (wa vc vcpu.TCB)
          let t_ptr ← st.read s0 i16
          if t_ptr != 0#u64 then do
            let s10 ← vcpu.write_state_from_frame_loop1 st s0 gprs_base t_ptr 0#u64
            let pc ← obj.Tcb.reg st t_ptr s10 layout.reg.ELR_EL1
            obj.Tcb.set_reg st t_ptr s10 layout.reg.FAULT_IP pc
          else ok s0
        else ok s0) ⦃ s' => WritesIn st s s' (VcpuWriteFrameSetA vc v_tcb) ⦄ := fun s0 hw0 => by
    have hsm : fl4_abi.consts.vcpu_state_mask.GPRS = ok 16#u64 := by unfold fl4_abi.consts.vcpu_state_mask.GPRS; rfl
    rw [hsm, bind_ok, lift_ok, bind_ok]
    by_cases hg : (mask &&& 16#u64 != 0#u64) = true
    · rw [if_pos hg, u64_mul_ok (by decide), bind_ok, lift_ok, bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
      have hwa0 : wa vc vcpu.TCB = vc := by unfold vcpu.TCB; exact wa_zeroA vc
      rw [hwa0, hvc_keep s0 hw0]
      by_cases hnz : (v_tcb != 0#u64) = true
      · rw [if_pos hnz]
        refine WP.spec_bind (write_loop_gprs_writesInA (vc := vc) hta) ?_
        intro s1 hw1
        rw [eq_of_spec_fd (obj.Tcb.reg.spec s1 v_tcb layout.reg.ELR_EL1), bind_ok,
            eq_of_spec_fd (obj.Tcb.set_reg.spec s1 v_tcb layout.reg.FAULT_IP _), WP.spec_ok]
        have hreg_fip : Endp.regA v_tcb layout.reg.FAULT_IP = Endp.regA v_tcb (regIdxA .faultIP) := by
          unfold layout.reg.FAULT_IP regIdxA; rfl
        obtain ⟨hK, hwa_fip⟩ := regA_eq_wa_KA v_tcb .faultIP
        have hlt_fip := regIdxA_lt .faultIP
        have hw2 : WritesIn st s1 (L.wr s1 (Endp.regA v_tcb layout.reg.FAULT_IP) (L.mem s1 (Endp.regA v_tcb layout.reg.ELR_EL1))) (VcpuWriteFrameSetA vc v_tcb) := by
          rw [hreg_fip, hwa_fip]
          exact writesIn_wr1A (aligned_wa hal_t _ (by omega)) (Or.inr (Or.inr ⟨_, by omega, by omega, rfl⟩))
        exact writesIn_trans1A (writesIn_trans1A hw0 hw1) hw2
      · rw [ite_eq_right hnz, WP.spec_ok]; exact hw0
    · rw [ite_eq_right hg, WP.spec_ok]; exact hw0
  unfold vcpu.write_state_from_frame
  by_cases hm0 : mask = 0#u64
  · rw [ite_eq_left hm0, WP.spec_ok]; exact writesIn_reflA
  · rw [ite_eq_right hm0]
    -- Step 1: EL1_SYSREGS
    have hsm1 : fl4_abi.consts.vcpu_state_mask.EL1_SYSREGS = ok 1#u64 := by unfold fl4_abi.consts.vcpu_state_mask.EL1_SYSREGS; rfl
    rw [hsm1, bind_ok, lift_ok, bind_ok]
    have hS1 : (if (mask &&& 1#u64 != 0#u64) = true then do
          let s2 ← vcpu.copy_reg_range_from_frame st s vc frame 0#u64 fl4_abi.consts.vcpu_reg.CSSELR_EL1
          vcpu.copy_reg_range_from_frame st s2 vc frame fl4_abi.consts.vcpu_reg.ACTLR_EL1 fl4_abi.consts.vcpu_reg.MDCCINT_EL1
        else ok s) ⦃ s1 => WritesIn st s s1 (VcpuWriteFrameSetA vc v_tcb) ⦄ := by
      by_cases h1 : (mask &&& 1#u64 != 0#u64) = true
      · rw [ite_eq_left h1]
        refine WP.spec_bind (copy_reg_range_from_frame_writesInA (s := s) (v_tcb := v_tcb) hal (by unfold fl4_abi.consts.vcpu_reg.CSSELR_EL1; decide)) ?_
        intro s2 hw2
        refine WP.spec_mono (copy_reg_range_from_frame_writesInA (s := s2) (v_tcb := v_tcb) hal (by unfold fl4_abi.consts.vcpu_reg.MDCCINT_EL1; decide)) ?_
        intro s3 hw3; exact writesIn_trans1A hw2 hw3
      · rw [ite_eq_right h1, WP.spec_ok]; exact writesIn_reflA
    refine WP.spec_bind hS1 ?_
    intro s1 hw1
    -- Step 2: HYP
    have hsm2 : fl4_abi.consts.vcpu_state_mask.HYP = ok 2#u64 := by unfold fl4_abi.consts.vcpu_state_mask.HYP; rfl
    rw [hsm2, bind_ok, lift_ok, bind_ok]
    have hS2 : (if (mask &&& 2#u64 != 0#u64) = true then do
          let i4 ← lift (mask &&& 1#u64)
          let s3 ← if i4 = 0#u64 then do
              let i5 ← fl4_abi.consts.vcpu_reg.VMPIDR_EL2 * 8#u64
              let i6 ← lift (wa frame i5)
              let i7 ← st.read s1 i6
              vcpu.reg_set st s1 vc fl4_abi.consts.vcpu_reg.VMPIDR_EL2 i7
            else ok s1
          let i5 ← fl4_abi.consts.vcpu_reg.VDISR_EL2 * 8#u64
          let i6 ← lift (wa frame i5)
          let i7 ← st.read s3 i6
          let s4 ← vcpu.reg_set st s3 vc fl4_abi.consts.vcpu_reg.VDISR_EL2 i7
          let i8 ← fl4_abi.consts.vcpu_reg.VPIDR_EL2 * 8#u64
          let i9 ← lift (wa frame i8)
          let i10 ← st.read s4 i9
          let s5 ← vcpu.reg_set st s4 vc fl4_abi.consts.vcpu_reg.VPIDR_EL2 i10
          let i11 ← fl4_abi.consts.vcpu_reg.HCR_EL2 * 8#u64
          let i12 ← lift (wa frame i11)
          let i13 ← st.read s5 i12
          let i14 ← vcpu.sanitize_hcr i13
          let s6 ← vcpu.reg_set st s5 vc fl4_abi.consts.vcpu_reg.HCR_EL2 i14
          let i15 ← fl4_abi.consts.vcpu_reg.VSESR_EL2 * 8#u64
          let i16 ← lift (wa frame i15)
          let i17 ← st.read s6 i16
          vcpu.reg_set st s6 vc fl4_abi.consts.vcpu_reg.VSESR_EL2 i17
        else ok s1) ⦃ s2 => WritesIn st s s2 (VcpuWriteFrameSetA vc v_tcb) ⦄ := by
      by_cases h2 : (mask &&& 2#u64 != 0#u64) = true
      · rw [ite_eq_left h2, lift_ok, bind_ok]
        have hVmp : (if mask &&& 1#u64 = 0#u64 then do
              let i5 ← fl4_abi.consts.vcpu_reg.VMPIDR_EL2 * 8#u64
              let i6 ← lift (wa frame i5)
              let i7 ← st.read s1 i6
              vcpu.reg_set st s1 vc fl4_abi.consts.vcpu_reg.VMPIDR_EL2 i7
            else ok s1) ⦃ s3 => WritesIn st s s3 (VcpuWriteFrameSetA vc v_tcb) ⦄ := by
          by_cases he : mask &&& 1#u64 = 0#u64
          · rw [ite_eq_left he, u64_mul_ok (by unfold fl4_abi.consts.vcpu_reg.VMPIDR_EL2; decide), bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
            refine WP.spec_mono (reg_set_writesInA (v_tcb := v_tcb) hal (by unfold fl4_abi.consts.vcpu_reg.VMPIDR_EL2; decide)) ?_
            intro s3 hw3; exact writesIn_trans1A hw1 hw3
          · rw [ite_eq_right he, WP.spec_ok]; exact hw1
        refine WP.spec_bind hVmp ?_; intro s3 hw3
        rw [u64_mul_ok (by unfold fl4_abi.consts.vcpu_reg.VDISR_EL2; decide), bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
        refine WP.spec_bind (reg_set_writesInA (v_tcb := v_tcb) hal (by unfold fl4_abi.consts.vcpu_reg.VDISR_EL2; decide)) ?_; intro s4 hw4
        rw [u64_mul_ok (by unfold fl4_abi.consts.vcpu_reg.VPIDR_EL2; decide), bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
        refine WP.spec_bind (reg_set_writesInA (v_tcb := v_tcb) hal (by unfold fl4_abi.consts.vcpu_reg.VPIDR_EL2; decide)) ?_; intro s5 hw5
        rw [u64_mul_ok (by unfold fl4_abi.consts.vcpu_reg.HCR_EL2; decide), bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok, vcpu_sanitize_hcr_eqA, bind_ok]
        refine WP.spec_bind (reg_set_writesInA (v_tcb := v_tcb) hal (by unfold fl4_abi.consts.vcpu_reg.HCR_EL2; decide)) ?_; intro s6 hw6
        rw [u64_mul_ok (by unfold fl4_abi.consts.vcpu_reg.VSESR_EL2; decide), bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
        refine WP.spec_mono (reg_set_writesInA (v_tcb := v_tcb) hal (by unfold fl4_abi.consts.vcpu_reg.VSESR_EL2; decide)) ?_; intro s7 hw7
        exact writesIn_trans1A (writesIn_trans1A (writesIn_trans1A (writesIn_trans1A hw3 hw4) hw5) hw6) hw7
      · rw [ite_eq_right h2, WP.spec_ok]; exact hw1
    refine WP.spec_bind hS2 ?_
    intro s2 hw2
    -- Step 3: TIMER
    have hsm3 : fl4_abi.consts.vcpu_state_mask.TIMER = ok 4#u64 := by unfold fl4_abi.consts.vcpu_state_mask.TIMER; rfl
    rw [hsm3, bind_ok, lift_ok, bind_ok]
    have hS3 : (if (mask &&& 4#u64 != 0#u64) = true then do
          let s4 ← vcpu.copy_reg_range_from_frame st s2 vc frame fl4_abi.consts.vcpu_reg.CNTV_CTL fl4_abi.consts.vcpu_reg.CNTKCTL_EL1
          let i6 ← 64#u64 + 37#u64
          let i7 ← i6 * 8#u64
          let vppi_addr ← lift (wa frame i7)
          let i8 ← st.read s4 vppi_addr
          let m ← lift (i8 &&& 1#u64)
          let i9 ← lift (wa vc vcpu.VPPI_MASKED)
          st.write s4 i9 m
        else ok s2) ⦃ s3 => WritesIn st s s3 (VcpuWriteFrameSetA vc v_tcb) ⦄ := by
      by_cases h3 : (mask &&& 4#u64 != 0#u64) = true
      · rw [ite_eq_left h3]
        refine WP.spec_bind (copy_reg_range_from_frame_writesInA (s := s2) (v_tcb := v_tcb) hal (by unfold fl4_abi.consts.vcpu_reg.CNTKCTL_EL1; decide)) ?_
        intro s4 hw4
        rw [u64_add_ok (by decide), bind_ok, u64_mul_ok (by decide), bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok,
            lift_ok, bind_ok, lift_ok, bind_ok, L.write_eq, WP.spec_ok]
        have hvp16 : vcpu.VPPI_MASKED = 16#u64 := by unfold vcpu.VPPI_MASKED; rfl
        rw [hvp16]
        exact writesIn_trans1A (writesIn_trans1A hw2 hw4)
          (writesIn_wr1A (aligned_wa hal 16#u64 (by decide)) (Or.inl rfl))
      · rw [ite_eq_right h3, WP.spec_ok]; exact hw2
    refine WP.spec_bind hS3 ?_
    intro s3 hw3
    -- Step 4: VGIC / VGIC_LR + GPRS
    have hsmV : fl4_abi.consts.vcpu_state_mask.VGIC = ok 8#u64 := by unfold fl4_abi.consts.vcpu_state_mask.VGIC; rfl
    have hsmL : fl4_abi.consts.vcpu_state_mask.VGIC_LR = ok 32#u64 := by unfold fl4_abi.consts.vcpu_state_mask.VGIC_LR; rfl
    rw [hsmV, bind_ok, lift_ok, bind_ok]
    by_cases h4 : (mask &&& 8#u64 != 0#u64) = true
    · rw [ite_eq_left h4, vcpu_num_lrs_eqA hP a, bind_ok]
      have hlrs16 : (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val ≤ 16 := by
        change (BitVec.ofNat 64 fl4NumLrs).toNat ≤ 16
        rw [BitVec.toNat_ofNat]; exact Nat.le_trans (Nat.mod_le _ _) fl4NumLrs_le_16
      obtain ⟨gv, hgv, -⟩ := hP.gic a
      rw [hgv, bind_ok]
      refine WP.spec_bind (reg_set_writesInA (v_tcb := v_tcb) hal (by unfold fl4_abi.consts.vcpu_reg.VGIC_HCR; decide)) ?_; intro s4 hw4
      rw [u64_mul_ok (by unfold fl4_abi.consts.vcpu_reg.VGIC_VMCR; decide), bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
      refine WP.spec_bind (reg_set_writesInA (v_tcb := v_tcb) hal (by unfold fl4_abi.consts.vcpu_reg.VGIC_VMCR; decide)) ?_; intro s5 hw5
      refine WP.spec_bind (copy_reg_range_from_frame_writesInA (s := s5) (v_tcb := v_tcb) hal (by unfold fl4_abi.consts.vcpu_reg.VGIC_AP0R3; decide)) ?_; intro s6 hw6
      have hAp1r : (if gv = 3#u64 then
          vcpu.copy_reg_range_from_frame st s6 vc frame fl4_abi.consts.vcpu_reg.VGIC_AP1R0 fl4_abi.consts.vcpu_reg.VGIC_AP1R3
          else ok s6) ⦃ s7 => WritesIn st s s7 (VcpuWriteFrameSetA vc v_tcb) ⦄ := by
        by_cases h3 : gv = 3#u64
        · rw [ite_eq_left h3]
          refine WP.spec_mono (copy_reg_range_from_frame_writesInA (s := s6) (v_tcb := v_tcb) hal (by unfold fl4_abi.consts.vcpu_reg.VGIC_AP1R3; decide)) ?_
          intro s7 hw7; exact writesIn_trans1A (writesIn_trans1A (writesIn_trans1A (writesIn_trans1A hw3 hw4) hw5) hw6) hw7
        · rw [ite_eq_right h3, WP.spec_ok]; exact writesIn_trans1A (writesIn_trans1A (writesIn_trans1A hw3 hw4) hw5) hw6
      refine WP.spec_bind hAp1r ?_; intro s7 hw7
      refine WP.spec_bind (write_loop_lr_writesInA (v_tcb := v_tcb) hal hlrs16) ?_; intro s8 hw8
      refine WP.spec_bind (sync_vgic_status_writesInA (v_tcb := v_tcb) hal hlrs16) ?_; intro s9 hw9
      exact hGprs s9 (writesIn_trans1A (writesIn_trans1A hw7 hw8) hw9)
    · rw [ite_eq_right h4, hsmL, bind_ok, lift_ok, bind_ok]
      by_cases h5 : (mask &&& 32#u64 != 0#u64) = true
      · rw [ite_eq_left h5, vcpu_num_lrs_eqA hP a, bind_ok]
        have hlrs16 : (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val ≤ 16 := by
          change (BitVec.ofNat 64 fl4NumLrs).toNat ≤ 16
          rw [BitVec.toNat_ofNat]; exact Nat.le_trans (Nat.mod_le _ _) fl4NumLrs_le_16
        obtain ⟨gv, hgv, -⟩ := hP.gic a
        rw [hgv, bind_ok]
        refine WP.spec_bind (reg_set_writesInA (v_tcb := v_tcb) hal (by unfold fl4_abi.consts.vcpu_reg.VGIC_HCR; decide)) ?_; intro s4 hw4
        have hloop2 : ∀ (s0 : S) (arr : Array U64 16#usize) (l i : U64),
            vcpu.write_state_from_frame_loop2 st s0 vc arr l i =
            vcpu.write_state_from_frame_loop0 st s0 vc arr l i := fun _ _ _ _ => by
          unfold vcpu.write_state_from_frame_loop2 vcpu.write_state_from_frame_loop0; congr 1
        rw [hloop2]
        refine WP.spec_bind (write_loop_lr_writesInA (v_tcb := v_tcb) hal hlrs16) ?_; intro s5 hw5
        refine WP.spec_bind (sync_vgic_status_writesInA (v_tcb := v_tcb) hal hlrs16) ?_; intro s6 hw6
        have hloop3 : ∀ (s0 : S) (gb tp i : U64),
            vcpu.write_state_from_frame_loop3 st s0 gb tp i =
            vcpu.write_state_from_frame_loop1 st s0 gb tp i := fun _ _ _ _ => by
          unfold vcpu.write_state_from_frame_loop3 vcpu.write_state_from_frame_loop1; congr 1
        simp only [hloop3]
        exact hGprs s6 (writesIn_trans1A (writesIn_trans1A (writesIn_trans1A hw3 hw4) hw5) hw6)
      · rw [if_neg h5]
        have hloop4 : ∀ (s0 : S) (gb tp i : U64),
            vcpu.write_state_from_frame_loop4 st s0 gb tp i =
            vcpu.write_state_from_frame_loop1 st s0 gb tp i := fun _ _ _ _ => by
          unfold vcpu.write_state_from_frame_loop4 vcpu.write_state_from_frame_loop1; congr 1
        simp only [hloop4]
        exact hGprs s3 hw3

/-! ### Pure spec commutation of `fl4WriteStateFromFrame` with `updKSc · ct (.tcb x1)` -/

private theorem loadWordOffs_failA (frame : ObjRef) (k : Nat) (σ : State Unit)
    (h : ¬ (bufAddr frame k &&& Fl4SpecA64.mask 3 = 0)) :
    loadWordOffs (Z := Unit) frame k σ = (∅, True) := by
  unfold loadWordOffs doMachineOp
  have hlw : loadWord (bufAddr frame k) σ.machineState = (∅, True) := by
    unfold loadWord
    rw [nd_bind_oneSc (m := NonDet.gets MachineState.underlyingMemory) rfl]
    have ha : NonDet.assert (bufAddr frame k &&& Fl4SpecA64.mask 3 = 0) σ.machineState = (∅, True) := by
      unfold NonDet.assert
      have h' : ¬ (bufAddr frame k &&& Fl4SpecA64.mask 3 = 0#64) := h
      exact Prod.ext (by ext x; simp [h']) (by simp [h'])
    change NonDet.bind (NonDet.assert _) _ _ = _; unfold NonDet.bind; rw [ha]
    exact Prod.ext (by ext x; simp) (by simp)
  rw [nd_bind_oneSc (m := NonDet.gets _) rfl]
  change NonDet.bind (NonDet.selectF (loadWord (bufAddr frame k) σ.machineState)) _ σ = _
  rw [hlw]; unfold NonDet.selectF NonDet.bind
  exact Prod.ext (by ext x; simp) (by simp)

private theorem getVcpu_failA {vc : ObjRef} {σ : State Unit}
    (h : ∀ v, σ.kheap vc ≠ some (.archObj (.vcpu v))) :
    getVcpu (Z := Unit) vc σ = (∅, True) := by
  unfold getVcpu NonDet.getsMap vcpusOf
  change (NonDet.gets _ >>= _) σ = _
  rw [nd_bind_oneSc (m := NonDet.gets _) rfl]
  cases hkv : σ.kheap vc with
  | none => simp [optMap, aobjsOf, vcpuOf, hkv]; rfl
  | some ko =>
    cases ko with
    | archObj ao =>
      cases ao with
      | vcpu v => exact absurd hkv (h v)
      | _ => simp [optMap, aobjsOf, vcpuOf, hkv]; rfl
    | _ => simp [optMap, aobjsOf, vcpuOf, hkv]; rfl

private theorem getsThe_getTcb_eqA {t : ObjRef} {xt : Tcb} {σ : State Unit}
    (hkt : σ.kheap t = some (.tcb xt)) :
    NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(xt, σ)}, False) := by
  unfold NonDet.getsThe getTcb readObject
  simp [hkt, NonDet.assertOpt]; rfl

private theorem getsThe_getTcb_failA {t : ObjRef} {σ : State Unit}
    (h : ∀ xt, σ.kheap t ≠ some (.tcb xt)) :
    NonDet.getsThe (getTcb (Z := Unit) t) σ = (∅, True) := by
  unfold NonDet.getsThe getTcb readObject
  cases hkt : σ.kheap t with
  | none => simp [NonDet.assertOpt]; rfl
  | some ko =>
    cases ko with
    | tcb xt => exact absurd hkt (h xt)
    | _ => simp [NonDet.assertOpt]; rfl

private theorem setObject_tcb_eqA {t : ObjRef} {xt nt : Tcb} {σ : State Unit}
    (hkt : σ.kheap t = some (.tcb xt)) :
    setObject (Z := Unit) t (.tcb nt) σ = ({((), updKSc σ t (.tcb nt))}, False) := by
  unfold setObject
  have hg : getObject (Z := Unit) t σ = ({(.tcb xt, σ)}, False) := by
    unfold getObject NonDet.getsThe readObject
    simp [hkt, NonDet.assertOpt]; rfl
  rw [nd_bind_oneSc hg]
  have ha : NonDet.assert (aType (.tcb xt) = aType (.tcb nt)) σ = ({((), σ)}, False) := by
    unfold NonDet.assert; simp [aType]
  rw [nd_bind_oneSc ha, nd_bind_oneSc (m := NonDet.get) rfl]
  rfl

/-- Spec predicate preserved by `fl4WriteStateFromFrame vc frame mask vgic` when `ct ≠ vc` and
`ct ≠ v_tcb`: `kheap` at `ct` and all non-`vc`/non-`v_tcb` pointers, `releaseQueue`, `inUserFrame`,
and commutation with updating `ct` to another TCB `x1`. -/
private theorem fl4VcpuSet_comm_updA {vc ct : ObjRef} {idx : Nat} {val : Word} {x0 x1 : Tcb}
    {σ σ' : State Unit} (hne : ct ≠ vc)
    (h : fl4VcpuSet (Z := Unit) vc idx val σ = ({((), σ')}, False)) :
    (∀ p, p ≠ vc → σ'.kheap p = σ.kheap p) ∧
    σ'.machineState = σ.machineState ∧ σ'.releaseQueue = σ.releaseQueue ∧
    (∀ q, inUserFrame q σ → inUserFrame q σ') ∧
    fl4VcpuSet (Z := Unit) vc idx val (updKSc σ ct (.tcb x1)) = ({((), updKSc σ' ct (.tcb x1))}, False) := by
  unfold fl4VcpuSet at h ⊢
  cases hkv : σ.kheap vc with
  | none =>
    have hfail := getVcpu_failA (vc := vc) (σ := σ) (fun _ e => by rw [hkv] at e; cases e)
    change NonDet.bind (getVcpu vc) _ σ = _ at h; unfold NonDet.bind at h; rw [hfail] at h; simp at h
  | some ko =>
    cases ko with
    | archObj ao =>
      cases ao with
      | vcpu v =>
        rw [nd_bind_oneSc (getVcpu_eqA hkv), setVcpu_eqA hkv] at h
        have hσ' : σ' = updKSc σ vc (.archObj (.vcpu (fl4VcpuRegSet idx val v))) :=
          (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj h).1)).2.symm
        subst hσ'
        have hkv1 : (updKSc σ ct (.tcb x1)).kheap vc = some (.archObj (.vcpu v)) := by
          rw [updKSc_other _ hne.symm]; exact hkv
        refine ⟨fun p hp => updKSc_other _ hp, rfl, rfl,
          fun q hq => inUserFrame_updKScA hkv (fun _ e => by cases e) hq, ?_⟩
        rw [nd_bind_oneSc (getVcpu_eqA hkv1), setVcpu_eqA hkv1, updKSc_commA σ hne]
      | _ =>
        have hfail := getVcpu_failA (vc := vc) (σ := σ) (fun _ e => by rw [hkv] at e; cases e)
        change NonDet.bind (getVcpu vc) _ σ = _ at h; unfold NonDet.bind at h; rw [hfail] at h; simp at h
    | _ =>
      have hfail := getVcpu_failA (vc := vc) (σ := σ) (fun _ e => by rw [hkv] at e; cases e)
      change NonDet.bind (getVcpu vc) _ σ = _ at h; unfold NonDet.bind at h; rw [hfail] at h; simp at h

private theorem loadWordOffs_comm_updA {frame ct : ObjRef} {off : Nat} {x1 : Tcb}
    {σ : State Unit} {w : Word}
    (h : loadWordOffs (Z := Unit) frame off σ = ({(w, σ)}, False)) :
    loadWordOffs (Z := Unit) frame off (updKSc σ ct (.tcb x1)) = ({(w, updKSc σ ct (.tcb x1))}, False) := by
  by_cases hal : bufAddr frame off &&& Fl4SpecA64.mask 3 = 0
  · rw [loadWordOffs_eqA frame off (updKSc σ ct (.tcb x1)) hal]
    rw [loadWordOffs_eqA frame off σ hal] at h
    have hw : w = loadWordAt σ.machineState.underlyingMemory (bufAddr frame off) :=
      (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj h).1)).1.symm
    rw [hw]; rfl
  · rw [loadWordOffs_failA frame off σ hal] at h; simp at h

private theorem copyRegsFromFrame_comm_updA {vc frame ct : ObjRef} {idxs : List Nat} {x1 : Tcb}
    {σ σ' : State Unit} (hne : ct ≠ vc)
    (h : copyRegsFromFrame (Z := Unit) vc frame idxs σ = ({((), σ')}, False)) :
    (∀ p, p ≠ vc → σ'.kheap p = σ.kheap p) ∧
    σ'.machineState = σ.machineState ∧ σ'.releaseQueue = σ.releaseQueue ∧
    (∀ q, inUserFrame q σ → inUserFrame q σ') ∧
    copyRegsFromFrame (Z := Unit) vc frame idxs (updKSc σ ct (.tcb x1)) = ({((), updKSc σ' ct (.tcb x1))}, False) := by
  induction idxs generalizing σ with
  | nil =>
    unfold copyRegsFromFrame NonDet.mapMx at h ⊢
    have hσ' : σ' = σ := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj h).1)).2.symm
    subst hσ'; exact ⟨fun _ _ => rfl, rfl, rfl, fun _ h => h, rfl⟩
  | cons i rest ih =>
    unfold copyRegsFromFrame NonDet.mapMx at h ⊢
    change ((do let w ← loadWordOffs frame i; fl4VcpuSet vc i w) >>= fun _ => copyRegsFromFrame vc frame rest) σ = _ at h
    by_cases hal : bufAddr frame i &&& Fl4SpecA64.mask 3 = 0
    · have hl := loadWordOffs_eqA frame i σ hal
      have hl1 := loadWordOffs_eqA frame i (updKSc σ ct (.tcb x1)) hal
      rw [nd_bind_assocSc, nd_bind_oneSc hl] at h
      -- Extract `fl4VcpuSet` step
      cases hkv : σ.kheap vc with
      | none =>
        have hfail : fl4VcpuSet (Z := Unit) vc i (loadWordAt σ.machineState.underlyingMemory (bufAddr frame i)) σ = (∅, True) := by
          unfold fl4VcpuSet; change NonDet.bind (getVcpu vc) _ σ = _; unfold NonDet.bind
          rw [getVcpu_failA (fun _ e => by rw [hkv] at e; cases e)]; exact Prod.ext (by ext x; simp) (by simp)
        change NonDet.bind _ _ σ = _ at h; unfold NonDet.bind at h; rw [hfail] at h; simp at h
      | some ko =>
        cases ko with
        | archObj ao =>
          cases ao with
          | vcpu v =>
            have hset : fl4VcpuSet (Z := Unit) vc i (loadWordAt σ.machineState.underlyingMemory (bufAddr frame i)) σ =
                ({((), updKSc σ vc (.archObj (.vcpu (fl4VcpuRegSet i (loadWordAt σ.machineState.underlyingMemory (bufAddr frame i)) v))))}, False) := by
              unfold fl4VcpuSet; rw [nd_bind_oneSc (getVcpu_eqA hkv), setVcpu_eqA hkv]
            rw [nd_bind_oneSc hset] at h
            obtain ⟨hk1, hms1, hrel1, huf1, hcomm1⟩ := fl4VcpuSet_comm_updA (x0 := x1) (x1 := x1) hne hset
            obtain ⟨hk2, hms2, hrel2, huf2, hcomm2⟩ := ih h
            refine ⟨fun p hp => (hk2 p hp).trans (hk1 p hp), hms2.trans hms1, hrel2.trans hrel1,
              fun q hq => huf2 q (huf1 q hq), ?_⟩
            change ((do let w ← loadWordOffs frame i; fl4VcpuSet vc i w) >>= fun _ => copyRegsFromFrame vc frame rest) _ = _
            have hms_eq : (updKSc σ ct (.tcb x1)).machineState = σ.machineState := rfl
            rw [hms_eq] at hl1
            rw [nd_bind_assocSc, nd_bind_oneSc hl1, nd_bind_oneSc hcomm1]; exact hcomm2
          | _ =>
            have hfail : fl4VcpuSet (Z := Unit) vc i (loadWordAt σ.machineState.underlyingMemory (bufAddr frame i)) σ = (∅, True) := by
              unfold fl4VcpuSet; change NonDet.bind (getVcpu vc) _ σ = _; unfold NonDet.bind
              rw [getVcpu_failA (fun _ e => by rw [hkv] at e; cases e)]; exact Prod.ext (by ext x; simp) (by simp)
            change NonDet.bind _ _ σ = _ at h; unfold NonDet.bind at h; rw [hfail] at h; simp at h
        | _ =>
          have hfail : fl4VcpuSet (Z := Unit) vc i (loadWordAt σ.machineState.underlyingMemory (bufAddr frame i)) σ = (∅, True) := by
            unfold fl4VcpuSet; change NonDet.bind (getVcpu vc) _ σ = _; unfold NonDet.bind
            rw [getVcpu_failA (fun _ e => by rw [hkv] at e; cases e)]; exact Prod.ext (by ext x; simp) (by simp)
          change NonDet.bind _ _ σ = _ at h; unfold NonDet.bind at h; rw [hfail] at h; simp at h
    · have hl_fail := loadWordOffs_failA frame i σ hal
      rw [nd_bind_assocSc] at h
      change NonDet.bind (loadWordOffs frame i) _ σ = _ at h; unfold NonDet.bind at h; rw [hl_fail] at h
      simp at h

private theorem asUser_comm_updA {t ct : ObjRef} {f : UserMonad Unit} {x1 : Tcb}
    {σ σ' : State Unit} (hne : ct ≠ t)
    (h : asUser (Z := Unit) t f σ = ({((), σ')}, False)) :
    (∀ p, p ≠ t → σ'.kheap p = σ.kheap p) ∧
    σ'.machineState = σ.machineState ∧ σ'.releaseQueue = σ.releaseQueue ∧
    (∀ q, inUserFrame q σ → inUserFrame q σ') ∧
    asUser (Z := Unit) t f (updKSc σ ct (.tcb x1)) = ({((), updKSc σ' ct (.tcb x1))}, False) := by
  cases hkt : σ.kheap t with
  | none =>
    have hgf := getsThe_getTcb_failA (t := t) (σ := σ) (fun _ e => by rw [hkt] at e; cases e)
    unfold asUser at h
    change NonDet.bind (NonDet.getsThe (getTcb t)) _ σ = _ at h; unfold NonDet.bind at h; rw [hgf] at h; simp at h
  | some ko =>
    cases ko with
    | tcb xt =>
      have hget := getsThe_getTcb_eqA hkt
      have hkt1 : (updKSc σ ct (.tcb x1)).kheap t = some (.tcb xt) := by rw [updKSc_other _ hne.symm]; exact hkt
      have hget1 := getsThe_getTcb_eqA hkt1
      unfold asUser at h ⊢
      rw [nd_bind_oneSc hget, nd_bind_oneSc (m := pure _) rfl] at h
      rw [nd_bind_oneSc hget1, nd_bind_oneSc (m := pure _) rfl]
      cases hf_eq : f (archTcbContextGet xt.tcbArch) with
      | mk S_f fl_f =>
        rw [hf_eq] at h
        by_cases hfl : fl_f
        · have hflT : fl_f = True := propext ⟨fun _ => trivial, fun _ => hfl⟩
          subst hflT
          unfold NonDet.selectF at h
          change NonDet.bind _ _ σ = _ at h; unfold NonDet.bind at h; simp at h
        · have hfl0 : fl_f = False := propext ⟨fun x => hfl x, False.elim⟩
          subst hfl0
          have hmem_f : ∀ p ∈ S_f, ∀ q ∈ S_f, p = q := by
            intro p hp q hq
            have hp' : (p.1, updKSc σ t (.tcb { xt with tcbArch := archTcbContextSet p.2 xt.tcbArch })) ∈
                ((NonDet.selectF (S_f, False) >>= fun (rv, uc') => do
                  let newTcb ← pure { xt with tcbArch := archTcbContextSet uc' xt.tcbArch }
                  setObject t (.tcb newTcb)
                  return rv) σ).1 := by
              change _ ∈ (NonDet.bind (NonDet.selectF (S_f, False)) _ σ).1
              unfold NonDet.selectF NonDet.bind; simp only [Set.mem_iUnion]
              refine ⟨(p, σ), ⟨hp, rfl⟩, ?_⟩
              dsimp only; rw [nd_bind_oneSc (m := pure _) rfl, nd_bind_oneSc (setObject_tcb_eqA hkt)]; exact Set.mem_singleton _
            have hq' : (q.1, updKSc σ t (.tcb { xt with tcbArch := archTcbContextSet q.2 xt.tcbArch })) ∈
                ((NonDet.selectF (S_f, False) >>= fun (rv, uc') => do
                  let newTcb ← pure { xt with tcbArch := archTcbContextSet uc' xt.tcbArch }
                  setObject t (.tcb newTcb)
                  return rv) σ).1 := by
              change _ ∈ (NonDet.bind (NonDet.selectF (S_f, False)) _ σ).1
              unfold NonDet.selectF NonDet.bind; simp only [Set.mem_iUnion]
              refine ⟨(q, σ), ⟨hq, rfl⟩, ?_⟩
              dsimp only; rw [nd_bind_oneSc (m := pure _) rfl, nd_bind_oneSc (setObject_tcb_eqA hkt)]; exact Set.mem_singleton _
            rw [h] at hp' hq'
            have h1 := Set.mem_singleton_iff.1 hp'
            have h2 := Set.mem_singleton_iff.1 hq'
            have hst_eq := (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
            have hkh_t := congrArg (fun st : State Unit => st.kheap t) hst_eq
            simp only [updKSc_same] at hkh_t
            have harch := congrArg Tcb.tcbArch (KernelObject.tcb.inj (Option.some.inj hkh_t))
            have huc := congrArg ArchTcb.tcbContext harch
            cases p; cases q; exact Prod.ext rfl huc
          have hne_sf : S_f.Nonempty := by
            by_contra hem
            rw [Set.not_nonempty_iff_eq_empty] at hem; subst hem
            unfold NonDet.selectF at h
            have h1 := (Prod.mk.inj h).1; simp [NonDet.bind] at h1
          obtain ⟨⟨u0, uc'⟩, hmem0⟩ := hne_sf
          have hSf_eq : S_f = {(u0, uc')} := by
            ext p; constructor
            · intro hp; exact Set.mem_singleton_iff.2 (hmem_f p hp (u0, uc') hmem0)
            · intro hp; rw [Set.mem_singleton_iff.1 hp]; exact hmem0
          subst hSf_eq
          have hsel : NonDet.selectF ({(u0, uc')}, False) σ = ({((u0, uc'), σ)}, False) := selectF_oneA _ _
          have hsel1 : NonDet.selectF ({(u0, uc')}, False) (updKSc σ ct (.tcb x1)) =
              ({((u0, uc'), updKSc σ ct (.tcb x1))}, False) := selectF_oneA _ _
          rw [nd_bind_oneSc hsel] at h; dsimp only at h
          rw [nd_bind_oneSc (m := pure _) rfl, nd_bind_oneSc (setObject_tcb_eqA hkt)] at h
          have hσ' : σ' = updKSc σ t (.tcb { xt with tcbArch := archTcbContextSet uc' xt.tcbArch }) :=
            (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj h).1)).2.symm
          subst hσ'
          refine ⟨fun p hp => updKSc_other _ hp, rfl, rfl,
            fun q hq => inUserFrame_updKScA hkt (fun _ e => by cases e) hq, ?_⟩
          rw [nd_bind_oneSc hsel1]; dsimp only
          rw [nd_bind_oneSc (m := pure _) rfl, nd_bind_oneSc (setObject_tcb_eqA hkt1), updKSc_commA σ hne]; rfl
    | _ =>
      have hgf := getsThe_getTcb_failA (t := t) (σ := σ) (fun _ e => by rw [hkt] at e; cases e)
      unfold asUser at h
      change NonDet.bind (NonDet.getsThe (getTcb t)) _ σ = _ at h; unfold NonDet.bind at h; rw [hgf] at h; simp at h

set_option maxHeartbeats 800000 in
/-- `fl4WriteStateFromFrame` preserves `kheap` at every pointer other than `vc` and `v_tcb`,
preserves `machineState`, `releaseQueue`, `inUserFrame`, and commutes with `updKSc · ct (.tcb x1)`
whenever `ct ≠ vc` and `ct ≠ v_tcb`. -/
theorem fl4WriteStateFromFrame_comm_updA {vc v_tcb ct frame : ObjRef} {mask : Word}
    {vgic : Word × List Word} {x1 : Tcb} {σ σ' : State Unit}
    (hne_vc : ct ≠ vc) (hne_vt : ct ≠ v_tcb)
    {v0 : Vcpu} (hkv0 : σ.kheap vc = some (.archObj (.vcpu v0))) (hvt0 : v0.vcpuTcb = some v_tcb)
    (h : fl4WriteStateFromFrame (Z := Unit) vc frame mask vgic σ = ({((), σ')}, False)) :
    (∀ p, p ≠ vc → p ≠ v_tcb → σ'.kheap p = σ.kheap p) ∧
    σ'.machineState = σ.machineState ∧ σ'.releaseQueue = σ.releaseQueue ∧
    (∀ q, inUserFrame q σ → inUserFrame q σ') ∧
    fl4WriteStateFromFrame (Z := Unit) vc frame mask vgic (updKSc σ ct (.tcb x1)) =
      ({((), updKSc σ' ct (.tcb x1))}, False) := by
  -- Helper: any single-step `m` with the invariant composes cleanly under `>>=`
  let Inv (τ τ' : State Unit) : Prop :=
    (∀ p, p ≠ vc → p ≠ v_tcb → τ'.kheap p = τ.kheap p) ∧
    (∀ v, τ.kheap vc = some (.archObj (.vcpu v)) → ∃ v', τ'.kheap vc = some (.archObj (.vcpu v')) ∧ v'.vcpuTcb = v.vcpuTcb) ∧
    τ'.machineState = τ.machineState ∧ τ'.releaseQueue = τ.releaseQueue ∧
    (∀ q, inUserFrame q τ → inUserFrame q τ')
  have hInv_refl : ∀ τ, Inv τ τ := fun τ => ⟨fun _ _ _ => rfl, fun v hv => ⟨v, hv, rfl⟩, rfl, rfl, fun _ h => h⟩
  have hInv_trans : ∀ {τ1 τ2 τ3}, Inv τ1 τ2 → Inv τ2 τ3 → Inv τ1 τ3 := fun h1 h2 =>
    ⟨fun p hp1 hp2 => (h2.1 p hp1 hp2).trans (h1.1 p hp1 hp2),
     fun v hv => let ⟨v1, hv1, he1⟩ := h1.2.1 v hv; let ⟨v2, hv2, he2⟩ := h2.2.1 v1 hv1; ⟨v2, hv2, he2.trans he1⟩,
     h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1, fun q hq => h2.2.2.2.2 q (h1.2.2.2.2 q hq)⟩
  -- Helper to extract a deterministic step from `(m >>= f) τ = ({((), τ')}, False)` when `m` is deterministic
  have hDetBind : ∀ {m : SMonad Unit Unit} {f : Unit → SMonad Unit Unit} {τ τ' : State Unit}
      (hm : ∃ τ1, m τ = ({((), τ1)}, False) ∧ Inv τ τ1 ∧ m (updKSc τ ct (.tcb x1)) = ({((), updKSc τ1 ct (.tcb x1))}, False))
      (hf : ∀ τ1, Inv τ τ1 → f () τ1 = ({((), τ')}, False) → Inv τ1 τ' ∧ f () (updKSc τ1 ct (.tcb x1)) = ({((), updKSc τ' ct (.tcb x1))}, False)),
      (m >>= f) τ = ({((), τ')}, False) →
      Inv τ τ' ∧ (m >>= f) (updKSc τ ct (.tcb x1)) = ({((), updKSc τ' ct (.tcb x1))}, False) := by
    intro m f τ τ' ⟨τ1, hm1, hinv1, hcomm1⟩ hf hbf
    rw [nd_bind_oneSc hm1] at hbf
    obtain ⟨hinv2, hcomm2⟩ := hf τ1 hinv1 hbf
    exact ⟨hInv_trans hinv1 hinv2, by rw [nd_bind_oneSc hcomm1]; exact hcomm2⟩
  -- For `fl4WriteStateFromFrame`, each of the 5 stages is deterministic when it succeeds on `σ`!
  -- Rather than re-destructing `fl4WriteStateFromFrame` manually for every branch, observe that
  -- `fl4WriteStateFromFrame` is a sequence of `when` / `if` / `copyRegsFromFrame` / `fl4VcpuSet` /
  -- `vcpuUpdate (syncVgicStatus)` / `asUser v_tcb` — all of which commute with `updKSc · ct (.tcb x1)`.
  have hSet_inv : ∀ (τ : State Unit) (i : Nat) (w : Word) (v : Vcpu),
      τ.kheap vc = some (.archObj (.vcpu v)) →
      ∃ τ1, fl4VcpuSet (Z := Unit) vc i w τ = ({((), τ1)}, False) ∧ Inv τ τ1 ∧
        fl4VcpuSet (Z := Unit) vc i w (updKSc τ ct (.tcb x1)) = ({((), updKSc τ1 ct (.tcb x1))}, False) := by
    intro τ i w v hkv
    refine ⟨updKSc τ vc (.archObj (.vcpu (fl4VcpuRegSet i w v))), ?_, ?_, ?_⟩
    · unfold fl4VcpuSet; rw [nd_bind_oneSc (getVcpu_eqA hkv), setVcpu_eqA hkv]
    · refine ⟨fun p hp _ => updKSc_other _ hp, fun v' hv' => by
        rw [hkv] at hv'; cases hv'; exact ⟨_, updKSc_same _ _ _, by unfold fl4VcpuRegSet; split_ifs <;> rfl⟩,
        rfl, rfl, fun q hq => inUserFrame_updKScA hkv (fun _ e => by cases e) hq⟩
    · have hkv1 : (updKSc τ ct (.tcb x1)).kheap vc = some (.archObj (.vcpu v)) := by rw [updKSc_other _ hne_vc.symm]; exact hkv
      unfold fl4VcpuSet; rw [nd_bind_oneSc (getVcpu_eqA hkv1), setVcpu_eqA hkv1, updKSc_commA τ hne_vc]
  have hSync_inv : ∀ (τ : State Unit) (v : Vcpu),
      τ.kheap vc = some (.archObj (.vcpu v)) →
      ∃ τ1, (do let v ← getVcpu (Z := Unit) vc; setVcpu vc (syncVgicStatus v fl4NumLrs fl4GicV3)) τ = ({((), τ1)}, False) ∧ Inv τ τ1 ∧
        (do let v ← getVcpu (Z := Unit) vc; setVcpu vc (syncVgicStatus v fl4NumLrs fl4GicV3)) (updKSc τ ct (.tcb x1)) = ({((), updKSc τ1 ct (.tcb x1))}, False) := by
    intro τ v hkv
    refine ⟨updKSc τ vc (.archObj (.vcpu (syncVgicStatus v fl4NumLrs fl4GicV3))), ?_, ?_, ?_⟩
    · rw [nd_bind_oneSc (getVcpu_eqA hkv), setVcpu_eqA hkv]
    · refine ⟨fun p hp _ => updKSc_other _ hp, fun v' hv' => by
        rw [hkv] at hv'; cases hv'; exact ⟨_, updKSc_same _ _ _, rfl⟩,
        rfl, rfl, fun q hq => inUserFrame_updKScA hkv (fun _ e => by cases e) hq⟩
    · have hkv1 : (updKSc τ ct (.tcb x1)).kheap vc = some (.archObj (.vcpu v)) := by rw [updKSc_other _ hne_vc.symm]; exact hkv
      rw [nd_bind_oneSc (getVcpu_eqA hkv1), setVcpu_eqA hkv1, updKSc_commA τ hne_vc]
  have hVppi_either : ∀ (τ : State Unit) (v : Vcpu),
      τ.kheap vc = some (.archObj (.vcpu v)) →
      (∃ τ1, (do
        let w ← loadWordOffs (Z := Unit) frame vppiWord
        let v ← getVcpu vc
        let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer (decide (w &&& 1 ≠ 0))
        setVcpu vc { v with vcpuVppiMasked := mk }) τ = ({((), τ1)}, False)) ∨
      (do
        let w ← loadWordOffs (Z := Unit) frame vppiWord
        let v ← getVcpu vc
        let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer (decide (w &&& 1 ≠ 0))
        setVcpu vc { v with vcpuVppiMasked := mk }) τ = (∅, True) := by
    intro τ v hkv
    by_cases hal : bufAddr frame vppiWord &&& Fl4SpecA64.mask 3 = 0
    · rw [nd_bind_oneSc (loadWordOffs_eqA frame vppiWord τ hal), nd_bind_oneSc (getVcpu_eqA hkv), setVcpu_eqA hkv]
      exact Or.inl ⟨_, rfl⟩
    · right; have hl_fail := loadWordOffs_failA frame vppiWord τ hal
      change NonDet.bind (loadWordOffs frame vppiWord) _ τ = _; unfold NonDet.bind; rw [hl_fail]
      exact Prod.ext (by ext x; simp) (by simp)
  have hVppi_comm : ∀ (τ τ1 : State Unit) (v : Vcpu),
      τ.kheap vc = some (.archObj (.vcpu v)) →
      (do
        let w ← loadWordOffs (Z := Unit) frame vppiWord
        let v ← getVcpu vc
        let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer (decide (w &&& 1 ≠ 0))
        setVcpu vc { v with vcpuVppiMasked := mk }) τ = ({((), τ1)}, False) →
      Inv τ τ1 ∧
      (do
        let w ← loadWordOffs (Z := Unit) frame vppiWord
        let v ← getVcpu vc
        let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer (decide (w &&& 1 ≠ 0))
        setVcpu vc { v with vcpuVppiMasked := mk }) (updKSc τ ct (.tcb x1)) = ({((), updKSc τ1 ct (.tcb x1))}, False) := by
    intro τ τ1 v hkv h0
    by_cases hal : bufAddr frame vppiWord &&& Fl4SpecA64.mask 3 = 0
    · rw [nd_bind_oneSc (loadWordOffs_eqA frame vppiWord τ hal), nd_bind_oneSc (getVcpu_eqA hkv), setVcpu_eqA hkv] at h0
      have e : τ1 = updKSc τ vc (.archObj (.vcpu { v with vcpuVppiMasked := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer (decide (loadWordAt τ.machineState.underlyingMemory (bufAddr frame vppiWord) &&& 1 ≠ 0)) })) :=
        (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj h0).1)).2.symm
      subst τ1
      have hkv1 : (updKSc τ ct (.tcb x1)).kheap vc = some (.archObj (.vcpu v)) := by rw [updKSc_other _ hne_vc.symm]; exact hkv
      refine ⟨⟨fun p hp _ => updKSc_other _ hp, fun v' hv' => by rw [hkv] at hv'; cases hv'; exact ⟨_, updKSc_same _ _ _, rfl⟩,
        rfl, rfl, fun q hq => inUserFrame_updKScA hkv (fun _ e => by cases e) hq⟩, ?_⟩
      rw [nd_bind_oneSc (loadWordOffs_eqA frame vppiWord (updKSc τ ct (.tcb x1)) hal),
          nd_bind_oneSc (getVcpu_eqA hkv1), setVcpu_eqA hkv1, updKSc_commA τ hne_vc]; rfl
    · have hl_fail := loadWordOffs_failA frame vppiWord τ hal
      change NonDet.bind (loadWordOffs frame vppiWord) _ τ = _ at h0; unfold NonDet.bind at h0; rw [hl_fail] at h0; simp at h0
  have hCopy_det : ∀ (idxs : List Nat) (τ τ' : State Unit) (v : Vcpu),
      τ.kheap vc = some (.archObj (.vcpu v)) →
      copyRegsFromFrame (Z := Unit) vc frame idxs τ = ({((), τ')}, False) →
      Inv τ τ' ∧ copyRegsFromFrame (Z := Unit) vc frame idxs (updKSc τ ct (.tcb x1)) = ({((), updKSc τ' ct (.tcb x1))}, False) := by
    intro idxs τ τ' v hkv hc
    obtain ⟨hk, hms, hrel, huf, hcomm⟩ := copyRegsFromFrame_comm_updA (x1 := x1) hne_vc hc
    -- Also show `vcpuTcb` preserved across `copyRegsFromFrame`
    have hvt_pres : ∀ (l : List Nat) (τ0 τ1 : State Unit) (v0 : Vcpu),
        τ0.kheap vc = some (.archObj (.vcpu v0)) →
        copyRegsFromFrame (Z := Unit) vc frame l τ0 = ({((), τ1)}, False) →
        ∃ v1, τ1.kheap vc = some (.archObj (.vcpu v1)) ∧ v1.vcpuTcb = v0.vcpuTcb := by
      intro l; induction l with
      | nil => intro τ0 τ1 v0 hkv0 hc0; unfold copyRegsFromFrame NonDet.mapMx at hc0
               have e := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hc0).1)).2.symm; subst e; exact ⟨v0, hkv0, rfl⟩
      | cons i rest ih =>
        intro τ0 τ1 v0 hkv0 hc0
        unfold copyRegsFromFrame NonDet.mapMx at hc0
        change ((do let w ← loadWordOffs frame i; fl4VcpuSet vc i w) >>= fun _ => copyRegsFromFrame vc frame rest) τ0 = _ at hc0
        by_cases hal : bufAddr frame i &&& Fl4SpecA64.mask 3 = 0
        · rw [nd_bind_assocSc, nd_bind_oneSc (loadWordOffs_eqA frame i τ0 hal)] at hc0
          obtain ⟨τm, hset, hinv_m, -⟩ := hSet_inv τ0 i _ v0 hkv0
          rw [nd_bind_oneSc hset] at hc0
          obtain ⟨vm, hkvm, hvm_eq⟩ := hinv_m.2.1 v0 hkv0
          obtain ⟨v1, hkv1, hv1_eq⟩ := ih τm τ1 vm hkvm hc0
          exact ⟨v1, hkv1, hv1_eq.trans hvm_eq⟩
        · have hl_fail := loadWordOffs_failA frame i τ0 hal
          rw [nd_bind_assocSc] at hc0
          change NonDet.bind (loadWordOffs frame i) _ τ0 = _ at hc0; unfold NonDet.bind at hc0; rw [hl_fail] at hc0
          simp at hc0
    exact ⟨⟨fun p hp _ => hk p hp, fun v' hv' => hvt_pres idxs τ τ' v' hv' hc, hms, hrel, huf⟩, hcomm⟩
  -- Helper: general `NonDet.mapMx` of `fl4VcpuSet`
  have hMapLr_det : ∀ (l : List (Nat × Word)) (τ : State Unit) (v : Vcpu),
      τ.kheap vc = some (.archObj (.vcpu v)) →
      ∃ τ1, NonDet.mapMx (fun (i, w) => fl4VcpuSet (Z := Unit) vc (vrVgicLr0 + i) w) l τ = ({((), τ1)}, False) ∧
        Inv τ τ1 ∧
        NonDet.mapMx (fun (i, w) => fl4VcpuSet (Z := Unit) vc (vrVgicLr0 + i) w) l (updKSc τ ct (.tcb x1)) = ({((), updKSc τ1 ct (.tcb x1))}, False) := by
    intro l; induction l with
    | nil => intro τ v _; exact ⟨τ, rfl, hInv_refl τ, rfl⟩
    | cons p rest ih =>
      intro τ v hkv
      obtain ⟨τ1, h1, hinv1, hcomm1⟩ := hSet_inv τ (vrVgicLr0 + p.1) p.2 v hkv
      obtain ⟨v1, hkv1, -⟩ := hinv1.2.1 v hkv
      obtain ⟨τ2, h2, hinv2, hcomm2⟩ := ih τ1 v1 hkv1
      refine ⟨τ2, ?_, hInv_trans hinv1 hinv2, ?_⟩
      · change (fl4VcpuSet (Z := Unit) vc (vrVgicLr0 + p.1) p.2 >>= fun _ => NonDet.mapMx _ rest) τ = _
        rw [nd_bind_oneSc h1]; exact h2
      · change (fl4VcpuSet (Z := Unit) vc (vrVgicLr0 + p.1) p.2 >>= fun _ => NonDet.mapMx _ rest) (updKSc τ ct (.tcb x1)) = _
        rw [nd_bind_oneSc hcomm1]; exact hcomm2
  -- Helper: `NonDet.mapMx` of `loadWordOffs` + `asUser v_tcb`
  have hMapGpr_comm : ∀ (l : List (Nat × Register)) (τ τ' : State Unit),
      NonDet.mapMx (fun (i, r) => do
        let w ← loadWordOffs (Z := Unit) frame (64 + i)
        asUser v_tcb (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr w else w))) l τ = ({((), τ')}, False) →
      Inv τ τ' ∧
      NonDet.mapMx (fun (i, r) => do
        let w ← loadWordOffs (Z := Unit) frame (64 + i)
        asUser v_tcb (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr w else w))) l (updKSc τ ct (.tcb x1)) =
        ({((), updKSc τ' ct (.tcb x1))}, False) := by
    intro l; induction l with
    | nil =>
      intro τ τ' h0; unfold NonDet.mapMx at h0 ⊢
      have e : τ' = τ := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj h0).1)).2.symm; subst τ'
      exact ⟨hInv_refl τ, rfl⟩
    | cons p rest ih =>
      rcases p with ⟨i, r⟩
      intro τ τ' h0; unfold NonDet.mapMx at h0 ⊢; dsimp only at h0 ⊢
      by_cases hal : bufAddr frame (64 + i) &&& Fl4SpecA64.mask 3 = 0
      · have hl := loadWordOffs_eqA frame (64 + i) τ hal
        have hl1 := loadWordOffs_eqA frame (64 + i) (updKSc τ ct (.tcb x1)) hal
        have hms_eq : (updKSc τ ct (.tcb x1)).machineState = τ.machineState := rfl
        rw [hms_eq] at hl1
        change ((do let w ← loadWordOffs frame (64 + i); asUser v_tcb (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr w else w))) >>= fun _ => NonDet.mapMx _ rest) τ = _ at h0
        rw [nd_bind_assocSc, nd_bind_oneSc hl] at h0
        cases hkt : τ.kheap v_tcb with
        | none =>
          have hgf := getsThe_getTcb_failA (t := v_tcb) (σ := τ) (fun _ e => by rw [hkt] at e; cases e)
          have hf : asUser (Z := Unit) v_tcb (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr (loadWordAt τ.machineState.underlyingMemory (bufAddr frame (64 + i))) else loadWordAt τ.machineState.underlyingMemory (bufAddr frame (64 + i)))) τ = (∅, True) := by
            unfold asUser; change NonDet.bind (NonDet.getsThe (getTcb v_tcb)) _ τ = _
            unfold NonDet.bind; rw [hgf]; exact Prod.ext (by ext x; simp) (by simp)
          change NonDet.bind _ _ τ = _ at h0; unfold NonDet.bind at h0; rw [hf] at h0; simp at h0
        | some ko =>
          cases ko with
          | tcb xt =>
            set w_val := if r = Register.spsrEl1 then sanitiseVcpuSpsr (loadWordAt τ.machineState.underlyingMemory (bufAddr frame (64 + i))) else loadWordAt τ.machineState.underlyingMemory (bufAddr frame (64 + i))
            have hset : asUser (Z := Unit) v_tcb (setRegister r w_val) τ =
                ({((), updKSc τ v_tcb (.tcb { xt with tcbArch := archTcbContextSet { xt.tcbArch.tcbContext with userRegs := Function.update xt.tcbArch.tcbContext.userRegs r w_val } xt.tcbArch }))}, False) := by
              unfold asUser; rw [nd_bind_oneSc (getsThe_getTcb_eqA hkt), nd_bind_oneSc (m := pure _) rfl]
              have hs1 : NonDet.selectF (setRegister r w_val (archTcbContextGet xt.tcbArch)) τ = ({(((), { xt.tcbArch.tcbContext with userRegs := Function.update xt.tcbArch.tcbContext.userRegs r w_val }), τ)}, False) := selectF_oneA _ _
              rw [nd_bind_oneSc hs1]; dsimp only; rw [nd_bind_oneSc (m := pure _) rfl, nd_bind_oneSc (setObject_tcb_eqA hkt)]; rfl
            rw [nd_bind_oneSc hset] at h0
            obtain ⟨hk1, hms1, hrel1, huf1, hcomm1⟩ := asUser_comm_updA (x1 := x1) hne_vt hset
            have hinv1 : Inv τ _ := ⟨fun q _ hq => hk1 q hq, fun v hv => by
              have hne_vv : vc ≠ v_tcb := fun e => by rw [e, hkt] at hv; cases hv
              exact ⟨v, by rw [hk1 vc hne_vv]; exact hv, rfl⟩, hms1, hrel1, huf1⟩
            obtain ⟨hinv2, hcomm2⟩ := ih _ τ' h0
            refine ⟨hInv_trans hinv1 hinv2, ?_⟩
            change ((do let w ← loadWordOffs frame (64 + i); asUser v_tcb (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr w else w))) >>= fun _ => NonDet.mapMx _ rest) _ = _
            rw [nd_bind_assocSc, nd_bind_oneSc hl1, nd_bind_oneSc hcomm1]; exact hcomm2
          | _ =>
            have hgf := getsThe_getTcb_failA (t := v_tcb) (σ := τ) (fun _ e => by rw [hkt] at e; cases e)
            have hf : asUser (Z := Unit) v_tcb (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr (loadWordAt τ.machineState.underlyingMemory (bufAddr frame (64 + i))) else loadWordAt τ.machineState.underlyingMemory (bufAddr frame (64 + i)))) τ = (∅, True) := by
              unfold asUser; change NonDet.bind (NonDet.getsThe (getTcb v_tcb)) _ τ = _
              unfold NonDet.bind; rw [hgf]; exact Prod.ext (by ext x; simp) (by simp)
            change NonDet.bind _ _ τ = _ at h0; unfold NonDet.bind at h0; rw [hf] at h0; simp at h0
      · have hl_fail := loadWordOffs_failA frame (64 + i) τ hal
        change ((do let w ← loadWordOffs frame (64 + i); asUser v_tcb (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr w else w))) >>= fun _ => NonDet.mapMx _ rest) τ = _ at h0
        rw [nd_bind_assocSc] at h0
        change NonDet.bind (loadWordOffs frame (64 + i)) _ τ = _ at h0; unfold NonDet.bind at h0; rw [hl_fail] at h0
        simp at h0
  -- Helper: extract `Inv` + comm from `NonDet.when P m` when `m` is `Inv`-preserving and deterministic on success
  have hDetStep : ∀ {m : SMonad Unit Unit} {f : Unit → SMonad Unit Unit} {τ τ' : State Unit}
      (hm : ∀ τ1, m τ = ({((), τ1)}, False) → Inv τ τ1 ∧ m (updKSc τ ct (.tcb x1)) = ({((), updKSc τ1 ct (.tcb x1))}, False))
      (hdet : (∃ τ1, m τ = ({((), τ1)}, False)) ∨ m τ = (∅, True))
      (hf : ∀ τ1, Inv τ τ1 → f () τ1 = ({((), τ')}, False) → Inv τ1 τ' ∧ f () (updKSc τ1 ct (.tcb x1)) = ({((), updKSc τ' ct (.tcb x1))}, False)),
      (m >>= f) τ = ({((), τ')}, False) →
      Inv τ τ' ∧ (m >>= f) (updKSc τ ct (.tcb x1)) = ({((), updKSc τ' ct (.tcb x1))}, False) := by
    intro m f τ τ' hm hdet hf hbf
    rcases hdet with ⟨τ1, hm1⟩ | hfail
    · obtain ⟨hinv1, hcomm1⟩ := hm τ1 hm1
      rw [nd_bind_oneSc hm1] at hbf
      obtain ⟨hinv2, hcomm2⟩ := hf τ1 hinv1 hbf
      exact ⟨hInv_trans hinv1 hinv2, by rw [nd_bind_oneSc hcomm1]; exact hcomm2⟩
    · change NonDet.bind m f τ = _ at hbf; unfold NonDet.bind at hbf; rw [hfail] at hbf; simp at hbf
  -- Helper: `copyRegsFromFrame` is either `({((), τ1)}, False)` or `(∅, True)` when `vc` is a VCPU
  have hCopy_either : ∀ (idxs : List Nat) (τ : State Unit) (v : Vcpu),
      τ.kheap vc = some (.archObj (.vcpu v)) →
      (∃ τ1, copyRegsFromFrame (Z := Unit) vc frame idxs τ = ({((), τ1)}, False)) ∨
        copyRegsFromFrame (Z := Unit) vc frame idxs τ = (∅, True) := by
    intro idxs; induction idxs with
    | nil => intro τ _ _; exact Or.inl ⟨τ, rfl⟩
    | cons i rest ih =>
      intro τ v hkv
      unfold copyRegsFromFrame NonDet.mapMx
      change (∃ τ1, ((do let w ← loadWordOffs frame i; fl4VcpuSet vc i w) >>= fun _ => copyRegsFromFrame vc frame rest) τ = _) ∨
        ((do let w ← loadWordOffs frame i; fl4VcpuSet vc i w) >>= fun _ => copyRegsFromFrame vc frame rest) τ = _
      by_cases hal : bufAddr frame i &&& Fl4SpecA64.mask 3 = 0
      · rw [nd_bind_assocSc, nd_bind_oneSc (loadWordOffs_eqA frame i τ hal)]
        obtain ⟨τ1, hset, hinv1, -⟩ := hSet_inv τ i _ v hkv
        rw [nd_bind_oneSc hset]
        obtain ⟨v1, hkv1, -⟩ := hinv1.2.1 v hkv
        exact ih τ1 v1 hkv1
      · right
        have hl_fail := loadWordOffs_failA frame i τ hal
        rw [nd_bind_assocSc]
        change NonDet.bind (loadWordOffs frame i) _ τ = _; unfold NonDet.bind; rw [hl_fail]
        exact Prod.ext (by ext x; simp) (by simp)
  -- Helper: `loadWordOffs` + `fl4VcpuSet` either succeeds or fails
  have hLdSet_either : ∀ (τ : State Unit) (i : Nat) (fn : Word → Word) (v : Vcpu),
      τ.kheap vc = some (.archObj (.vcpu v)) →
      (∃ τ1, (do let w ← loadWordOffs (Z := Unit) frame i; fl4VcpuSet vc i (fn w)) τ = ({((), τ1)}, False)) ∨
        (do let w ← loadWordOffs (Z := Unit) frame i; fl4VcpuSet vc i (fn w)) τ = (∅, True) := by
    intro τ i fn v hkv
    by_cases hal : bufAddr frame i &&& Fl4SpecA64.mask 3 = 0
    · rw [nd_bind_oneSc (loadWordOffs_eqA frame i τ hal)]
      obtain ⟨τ1, hset, -, -⟩ := hSet_inv τ i _ v hkv; exact Or.inl ⟨τ1, hset⟩
    · right
      have hl_fail := loadWordOffs_failA frame i τ hal
      change NonDet.bind (loadWordOffs frame i) _ τ = _; unfold NonDet.bind; rw [hl_fail]
      exact Prod.ext (by ext x; simp) (by simp)
  have hLdSet_comm : ∀ (τ τ1 : State Unit) (i : Nat) (fn : Word → Word) (v : Vcpu),
      τ.kheap vc = some (.archObj (.vcpu v)) →
      (do let w ← loadWordOffs (Z := Unit) frame i; fl4VcpuSet vc i (fn w)) τ = ({((), τ1)}, False) →
      Inv τ τ1 ∧ (do let w ← loadWordOffs (Z := Unit) frame i; fl4VcpuSet vc i (fn w)) (updKSc τ ct (.tcb x1)) =
        ({((), updKSc τ1 ct (.tcb x1))}, False) := by
    intro τ τ1 i fn v hkv h0
    by_cases hal : bufAddr frame i &&& Fl4SpecA64.mask 3 = 0
    · rw [nd_bind_oneSc (loadWordOffs_eqA frame i τ hal)] at h0
      obtain ⟨τ1', hset, hinv1, hcomm1⟩ := hSet_inv τ i _ v hkv
      rw [hset] at h0
      have e : τ1 = τ1' := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj h0).1)).2.symm; subst τ1
      exact ⟨hinv1, by rw [nd_bind_oneSc (loadWordOffs_eqA frame i (updKSc τ ct (.tcb x1)) hal)]; exact hcomm1⟩
    · have hl_fail := loadWordOffs_failA frame i τ hal
      change NonDet.bind (loadWordOffs frame i) _ τ = _ at h0; unfold NonDet.bind at h0; rw [hl_fail] at h0
      simp at h0
  -- Walk the 5 stages of `fl4WriteStateFromFrame`!
  suffices hInv : Inv σ σ' ∧ fl4WriteStateFromFrame (Z := Unit) vc frame mask vgic (updKSc σ ct (.tcb x1)) =
      ({((), updKSc σ' ct (.tcb x1))}, False) from
    ⟨hInv.1.1, hInv.1.2.2.1, hInv.1.2.2.2.1, hInv.1.2.2.2.2, hInv.2⟩
  unfold fl4WriteStateFromFrame at h ⊢
  -- Stage 1: EL1
  refine hDetStep (m := NonDet.when (mask &&& smEl1 ≠ 0) _) ?_ ?_ ?_ h
  · intro τ1 hm1; unfold NonDet.when at hm1 ⊢
    by_cases hp : mask &&& smEl1 ≠ 0
    · rw [if_pos hp] at hm1 ⊢
      refine hDetStep (fun τm hm => hCopy_det _ σ τm v0 hkv0 hm) (hCopy_either _ σ v0 hkv0)
        (fun τm hinv_m hm2 => let ⟨vm, hkvm, _⟩ := hinv_m.2.1 v0 hkv0; hCopy_det _ τm τ1 vm hkvm hm2) hm1
    · rw [ite_eq_right hp] at hm1 ⊢
      have e : τ1 = σ := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hm1).1)).2.symm; subst τ1
      exact ⟨hInv_refl σ, rfl⟩
  · unfold NonDet.when; by_cases hp : mask &&& smEl1 ≠ 0
    · rw [if_pos hp]
      rcases hCopy_either _ σ v0 hkv0 with ⟨τm, hm⟩ | hf
      · rw [nd_bind_oneSc hm]
        obtain ⟨vm, hkvm, -⟩ := (hCopy_det _ σ τm v0 hkv0 hm).1.2.1 v0 hkv0
        exact hCopy_either _ τm vm hkvm
      · right; change NonDet.bind _ _ σ = _; unfold NonDet.bind; rw [hf]; exact Prod.ext (by ext x; simp) (by simp)
    · rw [if_neg hp]; exact Or.inl ⟨σ, rfl⟩
  intro σ1 hinv1 h1
  obtain ⟨v1, hkv1, hv1_tcb⟩ := hinv1.2.1 v0 hkv0
  -- Stage 2: HYP
  refine hDetStep (m := NonDet.when (mask &&& smHyp ≠ 0) _) ?_ ?_ ?_ h1
  · intro τ2 hm2; unfold NonDet.when at hm2 ⊢
    by_cases hp : mask &&& smHyp ≠ 0
    · rw [if_pos hp] at hm2 ⊢
      refine hDetStep (m := NonDet.when (mask &&& smEl1 = 0) _)
        (fun τa ha => by
          unfold NonDet.when at ha ⊢; by_cases he : mask &&& smEl1 = 0
          · rw [if_pos he] at ha ⊢; exact hCopy_det _ σ1 τa v1 hkv1 ha
          · rw [ite_eq_right he] at ha ⊢
            have e : τa = σ1 := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj ha).1)).2.symm; subst τa
            exact ⟨hInv_refl σ1, rfl⟩)
        (by unfold NonDet.when; by_cases he : mask &&& smEl1 = 0
            · rw [if_pos he]; exact hCopy_either _ σ1 v1 hkv1
            · rw [if_neg he]; exact Or.inl ⟨σ1, rfl⟩)
        (fun τa hinva ha => by
          obtain ⟨va, hkva, -⟩ := hinva.2.1 v1 hkv1
          refine hDetStep (fun τb hb => hCopy_det _ τa τb va hkva hb) (hCopy_either _ τa va hkva)
            (fun τb hinvb hb => by
              obtain ⟨vb, hkvb, -⟩ := hinvb.2.1 va hkva
              rw [← nd_bind_assocSc] at hb ⊢
              refine hDetStep (fun τc hc => hLdSet_comm τb τc vrHcr sanitizeHcr vb hkvb hc)
                (hLdSet_either τb vrHcr sanitizeHcr vb hkvb)
                (fun τc hinvc hc => let ⟨vc', hkvc', _⟩ := hinvc.2.1 vb hkvb; hCopy_det _ τc τ2 vc' hkvc' hc) hb) ha) hm2
    · rw [ite_eq_right hp] at hm2 ⊢
      have e : τ2 = σ1 := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hm2).1)).2.symm; subst τ2
      exact ⟨hInv_refl σ1, rfl⟩
  · unfold NonDet.when; by_cases hp : mask &&& smHyp ≠ 0
    · rw [ite_eq_left hp]
      have hsub1 : (∃ τa, (if mask &&& smEl1 = 0 then copyRegsFromFrame (Z := Unit) vc frame [vrVmpidr] else NonDet.pure ()) σ1 = ({((), τa)}, False)) ∨
          (if mask &&& smEl1 = 0 then copyRegsFromFrame (Z := Unit) vc frame [vrVmpidr] else NonDet.pure ()) σ1 = (∅, True) := by
        by_cases he : mask &&& smEl1 = 0
        · rw [ite_eq_left he]; exact hCopy_either _ σ1 v1 hkv1
        · rw [ite_eq_right he]; exact Or.inl ⟨σ1, rfl⟩
      rcases hsub1 with ⟨τa, ha⟩ | hf
      · rw [nd_bind_oneSc ha]
        have hkva : ∃ va, τa.kheap vc = some (.archObj (.vcpu va)) := by
          by_cases he : mask &&& smEl1 = 0
          · rw [ite_eq_left he] at ha; obtain ⟨va, hkva, -⟩ := (hCopy_det _ σ1 τa v1 hkv1 ha).1.2.1 v1 hkv1; exact ⟨va, hkva⟩
          · rw [ite_eq_right he] at ha; have e : τa = σ1 := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj ha).1)).2.symm; subst τa; exact ⟨v1, hkv1⟩
        obtain ⟨va, hkva⟩ := hkva
        rcases hCopy_either _ τa va hkva with ⟨τb, hb⟩ | hf
        · rw [nd_bind_oneSc hb]
          obtain ⟨vb, hkvb, -⟩ := (hCopy_det _ τa τb va hkva hb).1.2.1 va hkva
          rw [← nd_bind_assocSc]
          rcases hLdSet_either τb vrHcr sanitizeHcr vb hkvb with ⟨τc, hc⟩ | hf
          · rw [nd_bind_oneSc hc]
            obtain ⟨vc', hkvc', -⟩ := (hLdSet_comm τb τc vrHcr sanitizeHcr vb hkvb hc).1.2.1 vb hkvb
            exact hCopy_either _ τc vc' hkvc'
          · right; change NonDet.bind _ _ τb = _; unfold NonDet.bind; rw [hf]; exact Prod.ext (by ext x; simp) (by simp)
        · right; change NonDet.bind _ _ τa = _; unfold NonDet.bind; rw [hf]; exact Prod.ext (by ext x; simp) (by simp)
      · right; change NonDet.bind _ _ σ1 = _; unfold NonDet.bind; rw [hf]; exact Prod.ext (by ext x; simp) (by simp)
    · rw [ite_eq_right hp]; exact Or.inl ⟨σ1, rfl⟩
  intro σ2 hinv2 h2
  obtain ⟨v2, hkv2, hv2_tcb⟩ := hinv2.2.1 v1 hkv1
  -- Stage 3: TIMER
  refine hDetStep (m := NonDet.when (mask &&& smTimer ≠ 0) _) ?_ ?_ ?_ h2
  · intro τ3 hm3; unfold NonDet.when at hm3 ⊢
    by_cases hp : mask &&& smTimer ≠ 0
    · rw [ite_eq_left hp] at hm3 ⊢
      refine hDetStep (fun τa ha => hCopy_det _ σ2 τa v2 hkv2 ha) (hCopy_either _ σ2 v2 hkv2)
        (fun τa hinva ha => let ⟨va, hkva, _⟩ := hinva.2.1 v2 hkv2; hVppi_comm τa τ3 va hkva ha) hm3
    · rw [ite_eq_right hp] at hm3 ⊢
      have e : τ3 = σ2 := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hm3).1)).2.symm; subst τ3
      exact ⟨hInv_refl σ2, rfl⟩
  · unfold NonDet.when; by_cases hp : mask &&& smTimer ≠ 0
    · rw [ite_eq_left hp]
      rcases hCopy_either _ σ2 v2 hkv2 with ⟨τa, ha⟩ | hf
      · rw [nd_bind_oneSc ha]
        obtain ⟨va, hkva, -⟩ := (hCopy_det _ σ2 τa v2 hkv2 ha).1.2.1 v2 hkv2
        exact hVppi_either τa va hkva
      · right; change NonDet.bind _ _ σ2 = _; unfold NonDet.bind; rw [hf]; exact Prod.ext (by ext x; simp) (by simp)
    · rw [ite_eq_right hp]; exact Or.inl ⟨σ2, rfl⟩
  intro σ3 hinv3 h3
  obtain ⟨v3, hkv3, hv3_tcb⟩ := hinv3.2.1 v2 hkv2
  -- Stage 4: VGIC / VGIC_LR + Stage 5: GPRS
  have hStage5 : ∀ (σ4 : State Unit) (v4 : Vcpu),
      σ4.kheap vc = some (.archObj (.vcpu v4)) → v4.vcpuTcb = some v_tcb →
      (NonDet.when (mask &&& smGprs ≠ 0) do
        let v ← getVcpu (Z := Unit) vc
        match v.vcpuTcb with
        | some t => do
          NonDet.mapMx (fun (i, r) => do
            let w ← loadWordOffs frame (64 + i)
            asUser t (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr w else w)))
            (List.range fl4UserRegs.length |>.zip fl4UserRegs)
          asUser t do
            let pc ← getRegister nextInstructionRegister
            setRegister faultRegister pc
        | none => pure ()) σ4 = ({((), σ')}, False) →
      Inv σ4 σ' ∧
      (NonDet.when (mask &&& smGprs ≠ 0) do
        let v ← getVcpu (Z := Unit) vc
        match v.vcpuTcb with
        | some t => do
          NonDet.mapMx (fun (i, r) => do
            let w ← loadWordOffs frame (64 + i)
            asUser t (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr w else w)))
            (List.range fl4UserRegs.length |>.zip fl4UserRegs)
          asUser t do
            let pc ← getRegister nextInstructionRegister
            setRegister faultRegister pc
        | none => pure ()) (updKSc σ4 ct (.tcb x1)) = ({((), updKSc σ' ct (.tcb x1))}, False) := by
    intro σ4 v4 hkv4 hv4_eq h4
    unfold NonDet.when at h4 ⊢
    by_cases hp6 : mask &&& smGprs ≠ 0
    · rw [ite_eq_left hp6] at h4 ⊢
      have hkv4' : (updKSc σ4 ct (.tcb x1)).kheap vc = some (.archObj (.vcpu v4)) := by rw [updKSc_other _ hne_vc.symm]; exact hkv4
      rw [nd_bind_oneSc (getVcpu_eqA hkv4), hv4_eq] at h4
      rw [nd_bind_oneSc (getVcpu_eqA hkv4'), hv4_eq]
      have hGpr_either : ∀ (l : List (Nat × Register)) (τ : State Unit),
          (∃ τ1, NonDet.mapMx (fun (i, r) => do
            let w ← loadWordOffs (Z := Unit) frame (64 + i)
            asUser v_tcb (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr w else w))) l τ = ({((), τ1)}, False)) ∨
          NonDet.mapMx (fun (i, r) => do
            let w ← loadWordOffs (Z := Unit) frame (64 + i)
            asUser v_tcb (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr w else w))) l τ = (∅, True) := by
        intro l; induction l with
        | nil => intro τ; exact Or.inl ⟨τ, rfl⟩
        | cons p rest ih =>
          rcases p with ⟨i, r⟩
          intro τ; unfold NonDet.mapMx; dsimp only
          change (∃ τ1, ((do let w ← loadWordOffs frame (64 + i); asUser v_tcb (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr w else w))) >>= fun _ => NonDet.mapMx _ rest) τ = _) ∨
            ((do let w ← loadWordOffs frame (64 + i); asUser v_tcb (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr w else w))) >>= fun _ => NonDet.mapMx _ rest) τ = _
          by_cases hal : bufAddr frame (64 + i) &&& Fl4SpecA64.mask 3 = 0
          · rw [nd_bind_assocSc, nd_bind_oneSc (loadWordOffs_eqA frame (64 + i) τ hal)]
            cases hkt : τ.kheap v_tcb with
            | none =>
              right; have hgf := getsThe_getTcb_failA (t := v_tcb) (σ := τ) (fun _ e => by rw [hkt] at e; cases e)
              have hf : asUser (Z := Unit) v_tcb (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr (loadWordAt τ.machineState.underlyingMemory (bufAddr frame (64 + i))) else loadWordAt τ.machineState.underlyingMemory (bufAddr frame (64 + i)))) τ = (∅, True) := by
                unfold asUser; change NonDet.bind (NonDet.getsThe (getTcb v_tcb)) _ τ = _
                unfold NonDet.bind; rw [hgf]; exact Prod.ext (by ext x; simp) (by simp)
              change NonDet.bind _ _ τ = _; unfold NonDet.bind; rw [hf]; exact Prod.ext (by ext x; simp) (by simp)
            | some ko =>
              cases ko with
              | tcb xt =>
                set w_val := if r = Register.spsrEl1 then sanitiseVcpuSpsr (loadWordAt τ.machineState.underlyingMemory (bufAddr frame (64 + i))) else loadWordAt τ.machineState.underlyingMemory (bufAddr frame (64 + i))
                have hset : asUser (Z := Unit) v_tcb (setRegister r w_val) τ =
                    ({((), updKSc τ v_tcb (.tcb { xt with tcbArch := archTcbContextSet { xt.tcbArch.tcbContext with userRegs := Function.update xt.tcbArch.tcbContext.userRegs r w_val } xt.tcbArch }))}, False) := by
                  unfold asUser; rw [nd_bind_oneSc (getsThe_getTcb_eqA hkt), nd_bind_oneSc (m := pure _) rfl]
                  have hs1 : NonDet.selectF (setRegister r w_val (archTcbContextGet xt.tcbArch)) τ = ({(((), { xt.tcbArch.tcbContext with userRegs := Function.update xt.tcbArch.tcbContext.userRegs r w_val }), τ)}, False) := selectF_oneA _ _
                  rw [nd_bind_oneSc hs1]; dsimp only; rw [nd_bind_oneSc (m := pure _) rfl, nd_bind_oneSc (setObject_tcb_eqA hkt)]; rfl
                rw [nd_bind_oneSc hset]; exact ih _
              | _ =>
                right; have hgf := getsThe_getTcb_failA (t := v_tcb) (σ := τ) (fun _ e => by rw [hkt] at e; cases e)
                have hf : asUser (Z := Unit) v_tcb (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr (loadWordAt τ.machineState.underlyingMemory (bufAddr frame (64 + i))) else loadWordAt τ.machineState.underlyingMemory (bufAddr frame (64 + i)))) τ = (∅, True) := by
                  unfold asUser; change NonDet.bind (NonDet.getsThe (getTcb v_tcb)) _ τ = _
                  unfold NonDet.bind; rw [hgf]; exact Prod.ext (by ext x; simp) (by simp)
                change NonDet.bind _ _ τ = _; unfold NonDet.bind; rw [hf]; exact Prod.ext (by ext x; simp) (by simp)
          · right; rw [nd_bind_assocSc]
            have hl_fail := loadWordOffs_failA frame (64 + i) τ hal
            change NonDet.bind (loadWordOffs frame (64 + i)) _ τ = _; unfold NonDet.bind; rw [hl_fail]
            exact Prod.ext (by ext x; simp) (by simp)
      refine hDetStep (fun τa ha => hMapGpr_comm _ σ4 τa ha) (hGpr_either _ σ4) (fun τa _ ha => by
        obtain ⟨hk1, hms1, hrel1, huf1, hcomm1⟩ := asUser_comm_updA (x1 := x1) hne_vt ha
        have hinv1 : Inv τa σ' := ⟨fun q _ hq => hk1 q hq, fun v hv => by
          have hne_vv : vc ≠ v_tcb := fun e => by
            cases hkt : τa.kheap v_tcb with
            | none =>
              have hgf := getsThe_getTcb_failA (t := v_tcb) (σ := τa) (fun _ e' => by rw [hkt] at e'; cases e')
              unfold asUser at ha; change NonDet.bind (NonDet.getsThe (getTcb v_tcb)) _ τa = _ at ha
              unfold NonDet.bind at ha; rw [hgf] at ha; simp at ha
            | some ko => cases ko with
              | tcb _ => rw [e, hkt] at hv; cases hv
              | _ =>
                have hgf := getsThe_getTcb_failA (t := v_tcb) (σ := τa) (fun _ e' => by rw [hkt] at e'; cases e')
                unfold asUser at ha; change NonDet.bind (NonDet.getsThe (getTcb v_tcb)) _ τa = _ at ha
                unfold NonDet.bind at ha; rw [hgf] at ha; simp at ha
          exact ⟨v, by rw [hk1 vc hne_vv]; exact hv, rfl⟩, hms1, hrel1, huf1⟩
        exact ⟨hinv1, hcomm1⟩) h4
    · rw [ite_eq_right hp6] at h4 ⊢
      have e : σ' = σ4 := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj h4).1)).2.symm; subst σ'
      exact ⟨hInv_refl σ4, rfl⟩
  dsimp only at h3 ⊢
  by_cases hp4 : mask &&& smVgic ≠ 0
  · rw [ite_eq_left hp4] at h3 ⊢
    rw [nd_bind_assocSc] at h3 ⊢
    obtain ⟨τa, ha, hinva, hcomma⟩ := hSet_inv σ3 vrVgicHcr vgic.1 v3 hkv3
    refine hDetBind ⟨τa, ha, hinva, hcomma⟩ (fun τa' hinva' ha' => ?_) h3
    obtain ⟨va', hkva', hv_a⟩ := hinva'.2.1 v3 hkv3
    obtain ⟨τl, hl, hinvl, hcomml⟩ := hMapLr_det _ τa' va' hkva'
    refine hDetBind ⟨τl, hl, hinvl, hcomml⟩ (fun τl' hinvl' hl' => ?_) ha'
    obtain ⟨vl', hkvl', hv_l⟩ := hinvl'.2.1 va' hkva'
    refine hDetStep (fun τb hb => hCopy_det _ τl' τb vl' hkvl' hb) (hCopy_either _ τl' vl' hkvl')
      (fun τb hinvb hb => by
        obtain ⟨vb, hkvb, hv_b⟩ := hinvb.2.1 vl' hkvl'
        refine hDetStep (fun τb2 hb2 => hCopy_det _ τb τb2 vb hkvb hb2) (hCopy_either _ τb vb hkvb)
          (fun τb2 hinvb2 hb2 => by
            obtain ⟨vb2, hkvb2, hv_b2⟩ := hinvb2.2.1 vb hkvb
            refine hDetStep (m := NonDet.when fl4GicV3 _)
              (fun τc hc => by
                unfold NonDet.when at hc ⊢; by_cases hg : fl4GicV3
                · rw [ite_eq_left hg] at hc ⊢; exact hCopy_det _ τb2 τc vb2 hkvb2 hc
                · rw [ite_eq_right hg] at hc ⊢
                  have e : τc = τb2 := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hc).1)).2.symm; subst τc
                  exact ⟨hInv_refl τb2, rfl⟩)
              (by unfold NonDet.when; by_cases hg : fl4GicV3
                  · rw [ite_eq_left hg]; exact hCopy_either _ τb2 vb2 hkvb2
                  · rw [ite_eq_right hg]; exact Or.inl ⟨τb2, rfl⟩)
              (fun τc hinvc hc => by
                obtain ⟨vc', hkvc', hv_c⟩ := hinvc.2.1 vb2 hkvb2
                rw [← nd_bind_assocSc] at hc ⊢
                obtain ⟨τe, he, hinve, hcomme⟩ := hSync_inv τc vc' hkvc'
                refine hDetBind ⟨τe, he, hinve, hcomme⟩ (fun σ4 hinv4 h4 => by
                  obtain ⟨v4, hkv4, hv4_tcb⟩ := hinv4.2.1 vc' hkvc'
                  exact hStage5 σ4 v4 hkv4
                    (hv4_tcb.trans (hv_c.trans (hv_b2.trans (hv_b.trans (hv_l.trans (hv_a.trans (hv3_tcb.trans (hv2_tcb.trans (hv1_tcb.trans hvt0))))))))) h4) hc) hb2) hb) hl'
  · rw [ite_eq_right hp4] at h3 ⊢
    refine hDetStep (m := NonDet.when (mask &&& smVgicLr ≠ 0) _)
      (fun τ4 hm4 => by
        unfold NonDet.when at hm4 ⊢
        by_cases hp5 : mask &&& smVgicLr ≠ 0
        · rw [ite_eq_left hp5, nd_bind_assocSc] at hm4 ⊢
          obtain ⟨τa, ha, hinva, hcomma⟩ := hSet_inv σ3 vrVgicHcr vgic.1 v3 hkv3
          refine hDetBind ⟨τa, ha, hinva, hcomma⟩ (fun τa' hinva' ha' => by
            obtain ⟨va', hkva', -⟩ := hinva'.2.1 v3 hkv3
            obtain ⟨τb, hb, hinvb, hcommb⟩ := hMapLr_det _ τa' va' hkva'
            refine hDetBind ⟨τb, hb, hinvb, hcommb⟩ (fun τb' hinvb' hb' => by
              obtain ⟨vb', hkvb', -⟩ := hinvb'.2.1 va' hkva'
              obtain ⟨τc, hc, hinvc, hcommc⟩ := hSync_inv τb' vb' hkvb'
              rw [hc] at hb'
              have e : τ4 = τc := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hb').1)).2.symm; subst τ4
              exact ⟨hinvc, hcommc⟩) ha') hm4
        · rw [ite_eq_right hp5] at hm4 ⊢
          have e : τ4 = σ3 := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hm4).1)).2.symm; subst τ4
          exact ⟨hInv_refl σ3, rfl⟩)
      (by
        unfold NonDet.when; by_cases hp5 : mask &&& smVgicLr ≠ 0
        · rw [ite_eq_left hp5, nd_bind_assocSc]
          obtain ⟨τa, ha, hinva, -⟩ := hSet_inv σ3 vrVgicHcr vgic.1 v3 hkv3
          rw [nd_bind_oneSc ha]; obtain ⟨va, hkva, -⟩ := hinva.2.1 v3 hkv3
          obtain ⟨τb, hb, hinvb, -⟩ := hMapLr_det _ τa va hkva
          rw [nd_bind_oneSc hb]; obtain ⟨vb, hkvb, -⟩ := hinvb.2.1 va hkva
          obtain ⟨τc, hc, -, -⟩ := hSync_inv τb vb hkvb
          exact Or.inl ⟨τc, hc⟩
        · rw [ite_eq_right hp5]; exact Or.inl ⟨σ3, rfl⟩)
      (fun σ4 hinv4 h4 => by
        obtain ⟨v4, hkv4, hv4_tcb⟩ := hinv4.2.1 v3 hkv3
        exact hStage5 σ4 v4 hkv4 (hv4_tcb.trans (hv3_tcb.trans (hv2_tcb.trans (hv1_tcb.trans hvt0)))) h4) h3

end write_frame_comm

end
end Fl4ProofsA64.P3.Vcpu
