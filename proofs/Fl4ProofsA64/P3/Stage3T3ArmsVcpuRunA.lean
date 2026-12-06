/-
P3 (aarch64, A64-P3 S4 Phase 2E): **Label 69 (`ARMVCPURun`) and unified VCPU decode dispatcher on
`JSyscallA → JStage3A`** (zero global `FrameMemRelA`; zero hand-rebuilt records; reuses
`JStage3TA.of_vcpuStepA`, `JStage3TA.of_schedWr`, `JStage3TA.of_schedWrN`,
`vcpu_write_state_from_frame_stage3TA`, `VcpuDelHookA.vcpu_complete_run_stage3TA`,
`JSyscallA.decodeFinA`, and `JStage3TA.toJA_vcpuA`).

Eliminated premises (audited from `JSyscallA` + `BufNativeA`):
- `hBufNotS2` derived directly from `J.bufNative` (`EpBufA.BufNativeA`).
- `hCurSched` (`sc ≠ 0`, `rmax ≠ 0`, `Q_RELEASE = 0`, `∉ releaseQueue`) derived directly from
  `J.cur` + `J.ent.bxi` + `J.sr`.
- `hCurNoRun` derived directly from `hnvm` + `J.runVcpu`.
- `hCurNotIdle` derived directly from `J.running` + `J.sidle`.
- `hNtfn` (`FinishNotificationA` + disjointness) derived directly from `J.ntfn` + `J.ent.bxi`.
-/
import Fl4ProofsA64.P3.Stage3T3ArmsVcpu2A
import Fl4ProofsA64.P3.Stage3T3ArmsVcpuA
import Fl4ProofsA64.P3.VcpuRunBodyA
import Fl4ProofsA64.P3.VcpuCheckJA
import Fl4ProofsA64.P3.DelNtfnEntA
import Fl4ProofsA64.P3.DelNtfnLoopFrA
import Fl4ProofsA64.P3.Stage3IpcGlueA
import Fl4ProofsA64.P3.Stage3DelInA

open Aeneas Aeneas.Std Result fl4_core_a64

set_option maxRecDepth 100000

namespace Fl4ProofsA64.P3

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Vcpu

noncomputable section

set_option maxRecDepth 100000

local notation "wa" => core.num.U64.wrapping_add

section runHelpers

variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
  {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

private theorem wa_zeroR (x : U64) : wa x 0#u64 = x :=
  UScalar.eq_of_val_eq (by rw [wa_valP]; change (x.val + 0) % 2 ^ 64 = x.val; simp [Nat.mod_eq_of_lt x.bv.isLt])

private theorem u64_eq_of_bv_eqR {a b : U64} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

private theorem lift_okR {α : Type} (v : α) : lift v = ok v := rfl

private theorem frameSize_bits_eqR (sz : capability.FrameSize) :
    ∃ bits : U64, capability.FrameSize.bits sz = ok bits ∧ bits.val = frameBitsA sz := by
  cases sz
  · exact ⟨12#u64, by unfold capability.FrameSize.bits; rfl, rfl⟩
  · exact ⟨21#u64, by unfold capability.FrameSize.bits; rfl, rfl⟩
  · exact ⟨30#u64, by unfold capability.FrameSize.bits; rfl, rfl⟩

private theorem frameBitsA_lt64R (sz : capability.FrameSize) : frameBitsA sz < 64 := by
  cases sz <;> decide

private theorem specPtr_al3R {x : U64} (h : Aligned x) : specPtr x &&& Fl4SpecA64.mask 3 = 0 := by
  unfold Aligned at h
  apply BitVec.eq_of_toNat_eq
  have hm3 : (Fl4SpecA64.mask (w := 64) 3).toNat = 7 := by decide
  have hp8 : pptrShiftA.toNat % 8 = 0 := by decide
  unfold specPtr
  rw [BitVec.toNat_and, BitVec.toNat_add, hm3]
  have h3 := Nat.and_two_pow_sub_one_eq_mod ((x.val + pptrShiftA.toNat) % 2 ^ 64) 3
  simp only [Nat.reducePow, Nat.reduceSub] at h3
  change ((x.val + pptrShiftA.toNat) % 2 ^ 64) &&& 7 = 0
  rw [h3]; omega

private theorem bv_clear_lo2_and3 (x : BitVec 64) :
    ((x &&& ~~~(3 : BitVec 64)) ||| ((0 : BitVec 64) &&& (3 : BitVec 64))) &&& (3 : BitVec 64) = 0 := by
  have h03 : ((0 : BitVec 64) &&& (3 : BitVec 64)) = 0#64 := by decide
  have hor : ∀ y : BitVec 64, y ||| 0#64 = y := fun _ => BitVec.or_zero
  have hn33 : (~~~(3 : BitVec 64) &&& (3 : BitVec 64)) = 0#64 := by decide
  have ha0 : ∀ y : BitVec 64, y &&& 0#64 = 0#64 := fun _ => BitVec.and_zero
  rw [h03, hor, BitVec.and_assoc, hn33, ha0]; rfl

private theorem bv_clear_lo2_andnot3 (x : BitVec 64) :
    ((x &&& ~~~(3 : BitVec 64)) ||| ((0 : BitVec 64) &&& (3 : BitVec 64))) &&& ~~~(3 : BitVec 64) =
      x &&& ~~~(3 : BitVec 64) := by
  have h03 : ((0 : BitVec 64) &&& (3 : BitVec 64)) = 0#64 := by decide
  have hor : ∀ y : BitVec 64, y ||| 0#64 = y := fun _ => BitVec.or_zero
  rw [h03, hor, BitVec.and_assoc,
      show (~~~(3 : BitVec 64) &&& ~~~(3 : BitVec 64)) = ~~~(3 : BitVec 64) from by decide]

private theorem do_ok_prod {α β γ} (x : α) (y : β) (f : α → β → Result γ) :
    (do let (a, b) ← ok (x, y); f a b) = f x y := by
  rw [bind_ok]; rfl

private theorem prod_let2 {α β γ} (x : α) (y : β) (f : α → γ) :
    (let (a, _) := (x, y); f a) = f x := rfl

private theorem updKSc_idemR (σ : Fl4SpecA64.State Unit) (p : ObjRef) (o1 o2 : KernelObject) :
    updKSc (updKSc σ p o1) p o2 = updKSc σ p o2 := by
  rcases σ with ⟨⟨kh, cdt, orig, ct, it, ctm, tm, csc, rep, act, dl, di, dsi, dt, cd, irqN, irqS, rq, rls, archS, ms⟩, ex⟩
  simp only [updKSc]; congr 2; funext q; by_cases h : q = p <;> simp [h]

private theorem updKSc_commR (σ : Fl4SpecA64.State Unit) {p1 p2 : ObjRef} (hne : p1 ≠ p2)
    (o1 o2 : KernelObject) :
    updKSc (updKSc σ p1 o1) p2 o2 = updKSc (updKSc σ p2 o2) p1 o1 := by
  rcases σ with ⟨⟨kh, cdt, orig, ct, it, ctm, tm, csc, rep, act, dl, di, dsi, dt, cd, irqN, irqS, rq, rls, archS, ms⟩, ex⟩
  simp only [updKSc]; congr 2; funext q
  by_cases h1 : q = p1
  · subst h1; simp [hne]
  · by_cases h2 : q = p2
    · subst h2; simp [hne.symm]
    · simp [h1, h2]

private theorem badgeRegA_eq_256 (u : U64) : badgeRegA u = wa u 256#u64 := by
  unfold badgeRegA layout.tcb.REGS layout.reg.BADGE layout.reg.X0
  apply UScalar.eq_of_val_eq
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]

/-- Step 1 of `decode_run`: write `vc + 8 := cpu + 1` (`OWNER_CPU`) on `JStage3TA` (spec unchanged). -/
theorem vcpu_set_owner_stage3TA {Ub : Set U64} [J7PpA st J7] [J7FrA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (R6 : VcpuRec6A st Z H OS Bf s σ)
    (hVcP : VcPlacedA Z OS Ub (L.ksb s))
    (hcpu128 : (L.cpu s).val < 128)
    {vc : U64} (hvc : vc ∈ Z.V) :
    let s1 := L.wr s (wa vc 8#u64) (wa (L.cpu s) 1#u64)
    JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s1 a σ m ∧
    VcpuRec6A st Z H OS Bf s1 σ ∧
    OSKeep st OS s s1 ∧
    WritesIn st s s1 (fun b => b = wa vc 8#u64) := by
  intro s1
  have hal8 : Aligned (wa vc 8#u64) := aligned_wa (hVcP.vc_al hvc) 8#u64 (by decide)
  have hw1 : WritesIn st s s1 (fun b => b = wa vc 8#u64) :=
    ⟨L.ksb_wr _ _ _, L.cpu_wr _ _ _, fun q hqa hnf => mem_wr_neA hal8 hqa (fun e => hnf e.symm)⟩
  have hw_no : WritesIn st s s1 (VcpuWrNoStA st Z OS s) :=
    hw1.mono (fun _ h => Or.inl ⟨vc, hvc, Or.inr (Or.inl h)⟩)
  have osk : OSKeep st OS s s1 := osKeep_of_vcpuWrA J R6.vcOS R6.frOff hw_no
  have hcapE : ∀ y ∈ OS, capA st s1 y = capA st s y := fun y hy => osk.capA hy
  have hne_vc : ∀ v ∈ Z.V, ∀ o : U64, o.val < 64 → (v = vc → o.val ≠ 8) → wa vc 8#u64 ≠ wa v o := fun v hv o ho hne => by
    by_cases hvv : v = vc
    · subst hvv; exact hVcP.same_vcpu_ne hv (by decide) (by omega)
        (fun e => hne rfl (by have := congrArg UScalar.val e; change 8 = o.val at this; omega))
    · exact hVcP.disj_vcpu hvc hv (Ne.symm hvv) (by decide) (by omega)
  have hvc_eq : ∀ v ∈ Z.V, L.mem s1 v = L.mem s v ∧ L.mem s1 (wa v 24#u64) = L.mem s (wa v 24#u64) := fun v hv =>
    ⟨mem_wr_neA hal8 (hVcP.vc_al hv) (by simpa [wa_zeroR] using hne_vc v hv 0#u64 (by decide) (fun _ => by decide)),
     mem_wr_neA hal8 (aligned_wa (hVcP.vc_al hv) 24#u64 (by decide)) (hne_vc v hv 24#u64 (by decide) (fun _ => by decide))⟩
  have ht_eq : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s1 (wa t o) = L.mem s (wa t o) := fun t ht o ho ho8 =>
    mem_wr_neA hal8 (aligned_wa (hVcP.al_t t ht) o ho8) (hVcP.disj_tcb vc hvc t ht 8#u64 o (by decide) ho)
  have hcore : VcpuCoreA (L := L) Z s1 σ :=
    ⟨fun v hv => by obtain ⟨x, hx, h1, h2⟩ := J.j.2.1.obj v hv; rw [(hvc_eq v hv).1, (hvc_eq v hv).2]; exact ⟨x, hx, h1, h2⟩,
     J.j.2.1.back,
     fun t ht => by
       obtain ⟨x, hx, h1, h2⟩ := J.j.2.1.tcb t ht
       refine ⟨x, hx, by rw [ht_eq t ht 3664#u64 (by decide) (by decide)]; exact h1,
         by unfold runVcpuA at h2 ⊢; rw [ht_eq t ht 3672#u64 (by decide) (by decide)]; exact h2⟩,
     fun y hy => by rw [capAtA_eq, hcapE y (J.j5.2.1 y hy), ← capAtA_eq]; exact J.j.2.1.cap y hy⟩
  have hvcRun : VcRunA st Z.T Z.V s1 :=
    ⟨fun t ht => by rw [ht_eq t ht 3664#u64 (by decide) (by decide)]; exact J.vcRun.tcb t ht,
     fun v hv => by rw [(hvc_eq v hv).2]; exact J.vcRun.vcpu v hv,
     fun v hv => by rw [(hvc_eq v hv).1]; exact J.vcRun.vtcb v hv,
     fun t ht => by unfold runVcpuA; rw [ht_eq t ht 3672#u64 (by decide) (by decide)]; exact J.vcRun.run t ht,
     fun t ht hnz => by
       rw [ht_eq t ht 3664#u64 (by decide) (by decide)] at hnz
       unfold runVcpuA; rw [ht_eq t ht 3672#u64 (by decide) (by decide)]; exact J.vcRun.disj t ht hnz⟩
  have hrunVcpu : RunVcpuInv st Z.T s1 := fun t ht hne => by
    unfold runVcpuA at hne; rw [ht_eq t ht 3672#u64 (by decide) (by decide)] at hne
    rw [stA_eq_wa, ht_eq t ht 3328#u64 (by decide) (by decide), ← stA_eq_wa]; exact J.runVcpu t ht hne
  have hEpTcb : ∀ t ∈ Z.T, ∃ x, σ.kheap (specPtr t) = some (.tcb x) ∧ TcbRelE Rp (L.mem s1) t x := fun t ht => by
    obtain ⟨x, hx, hr⟩ := J.ep.tcb t ht
    refine ⟨x, hx, hr.frame (J.iplaced.e.tcb t ht) (fun b hb htf => ?_)⟩
    obtain ⟨o, ho, ho8, rfl⟩ : ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ b = wa t o := by
      have hfit := (J.iplaced.e.tcb t ht).fits
      have hal_t := (J.iplaced.e.tcb t ht).align
      have hlt4096 : b.val - t.val < 4096 := by
        have hto := htf.2; unfold TOffN at hto
        rcases hto with h | h | h | h | h | h | h | h | ⟨_, _⟩ | h | h | h | h | h | h <;> omega
      have h1 : b.val - t.val < 2 ^ 64 := by omega
      refine ⟨⟨BitVec.ofNat 64 (b.val - t.val)⟩, ?_, ?_, UScalar.eq_of_val_eq ?_⟩
      · change (BitVec.ofNat 64 _).toNat < 4096; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]; exact hlt4096
      · change (BitVec.ofNat 64 _).toNat % 8 = 0; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]; have := hb; omega
      · rw [wa_valP]; change b.val = (t.val + (BitVec.ofNat 64 _).toNat) % 2 ^ 64
        have := htf.1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]; omega
    exact ht_eq t ht o ho ho8
  have hEpBuf : ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
      (L.mem s1 (bufW bp.1 k)).bv = loadWordAt σ.machineState.underlyingMemory (bufAddr bp.2 k.val) ∧
      (bufAddr bp.2 k.val).toNat % 8 = 0 := fun bp hbp k hk => by
    have hbw : BufW Bf (bufW bp.1 k) := ⟨bp, hbp, k, hk, rfl⟩
    rw [mem_wr_neA hal8 (J.iplaced.e.balign _ hbw) (fun e => J.bufOff.vcw _ hbw vc hvc 8#u64 (by decide) (by decide) e.symm)]
    exact J.ep.buf bp hbp k hk
  have hSnap : VcpuStateSnapA Z.V (L.mem s1) σ :=
    VcpuStateSnapA.of_vcpuStepA J R6.snap hw_no (VcpuSpecStepA.refl H σ) (fun v hv => by
      by_cases hvv : v = vc
      · subst hvv; rw [L.mem_wr_same hal8, wa_valP]
        have h1 : (1#u64 : U64).val = 1 := rfl; rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [mem_wr_neA hal8 (aligned_wa (hVcP.vc_al hv) 8#u64 (by decide)) (hne_vc v hv 8#u64 (by decide) (fun h => absurd h hvv))]
        obtain ⟨x, hx, -, -⟩ := J.j.2.1.obj v hv; exact (R6.snap.snap v hv x hx).2.2.2.2)
  have J1 : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s1 a σ m := by
    have h := JStage3TA.of_vcpuStepA J R6 hw_no (VcpuSpecStepA.refl H σ) J.j.1.ar
      (fun b hb => hw_no.mem_eq (J.vsOk.al b hb) (utVs_off_vcpuWrA J hb))
      hcore hvcRun hrunVcpu hEpTcb hEpBuf
      (fun v hv hd => J.deadExt.vcpu v hv (fun y hy => by rw [← hcapE y hy]; exact hd y hy))
      (fun t ht hd => by rw [ht_eq t ht 3664#u64 (by decide) (by decide)]; exact J.deadExt.tvcpu t ht (fun y hy => by rw [← hcapE y hy]; exact hd y hy))
      (fun v hv hd => by rw [(hvc_eq v hv).2]; exact J.deadExt.vcDeadRun v hv (fun y hy => by rw [← hcapE y hy]; exact hd y hy))
      (fun z hz u num hc => by
        have hc0 : capA st s z = .Zombie u capability.ZOMBIE_TCB num := by rw [← hcapE z hz]; exact hc
        rw [ht_eq u (J.tcbs ▸ J.zombieTcb z hz u num hc0) 3664#u64 (by decide) (by decide)]
        exact J.zombieNoVcpu z hz u num hc0)
    have hZ : ({ Z with hw := Z.hw } : XSetsA) = Z := by cases Z; rfl
    rwa [hZ] at h
  have R6_1 : VcpuRec6A st Z H OS Bf s1 σ :=
    ⟨hSnap,
     fun t ht hnz => by
       rw [ht_eq t ht 3664#u64 (by decide) (by decide)] at hnz ⊢
       rw [(hvc_eq _ ((J.vcRun.tcb t ht).resolve_left hnz)).1]; exact R6.vcSym1 t ht hnz,
     fun v hv hnz => by
       rw [(hvc_eq v hv).2] at hnz ⊢; unfold runVcpuA
       rw [ht_eq _ ((J.vcRun.vcpu v hv).resolve_left hnz) 3672#u64 (by decide) (by decide)]; exact R6.vcSym2 v hv hnz,
     fun v hv hnz => by
       rw [(hvc_eq v hv).1] at hnz ⊢
       rw [ht_eq _ ((J.vcRun.vtcb v hv).resolve_left hnz) 3664#u64 (by decide) (by decide)]; exact R6.vcBack v hv hnz,
     fun t ht hnz => by
       unfold runVcpuA at hnz ⊢; rw [ht_eq t ht 3672#u64 (by decide) (by decide)] at hnz ⊢
       have hr := J.vcRun.run t ht; unfold runVcpuA at hr
       rw [(hvc_eq _ (hr.resolve_left hnz)).2]; exact R6.runBack t ht hnz,
     R6.vcOS,
     fun y hy p sz r mp ept asid va hc b hb => by
       rw [hw1.1]; exact R6.frOff y hy p sz r mp ept asid va (by rwa [← hcapE y hy]) b hb,
     R6.userFr.keepA hcapE (fun _ _ e => e) (fun _ _ _ h => h), R6.frTh.keepA hcapE (fun _ _ e => e), R6.bfSpec⟩
  exact ⟨J1, R6_1, osk, hw1⟩

private theorem set_thread_state_running_vm_ipcA {ar : machine.Arch A} {nA : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    {ct : U64} (hct : ct ∈ Z.T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr ct) = some (.tcb x))
    (hRunC : Runnable (L.mem s (stA ct)))
    (hv : sched.TS_RUNNING_VM.val = tsCodeA (.ext .runningVM))
    (hal_st : Aligned (stA ct)) (hta : TcbAddr ct)
    (hTcbOff : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (u ≠ ct ∨ K ≠ 3328#u64) → L.mem (L.wr s (stA ct) sched.TS_RUNNING_VM) (wa u K) = L.mem s (wa u K))
    (hNonTcb : ∀ p k, H p = some k → k ≠ .tcb → (∀ z, k ≠ .other z) →
      ∀ b, Aligned b → p.val ≤ b.val → b.val < p.val + 2 ^ k.bits →
      L.mem (L.wr s (stA ct) sched.TS_RUNNING_VM) b = L.mem s b) :
    let s_vm := L.wr s (stA ct) sched.TS_RUNNING_VM
    let σ_vm := updKSc σ (specPtr ct) (.tcb { x with tcbState := .ext .runningVM })
    EpStateRel Z.T E Rp Bf (L.mem s_vm) σ_vm ∧
    NtfnStateRel N Z.T (L.mem s_vm) σ_vm ∧
    ReplyStackRelA (L.mem s_vm) Rp Z.C σ_vm (scNameA m) stack ∧
    BufCover st Z.T Bf s_vm σ_vm ∧
    IdleNoFaultA m σ_vm ∧
    McpRelA Z.T m (L.mem s_vm) σ_vm ∧
    YieldRelA Z.T Z.C m (L.mem s_vm) σ_vm := by
  intro s_vm σ_vm
  have hBufEq : ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 → L.mem s_vm (bufW bp.1 k) = L.mem s (bufW bp.1 k) := fun bp hbp k hk => by
    have hbw : BufW Bf (bufW bp.1 k) := ⟨bp, hbp, k, hk, rfl⟩
    refine mem_wr_neA hal_st (J.iplaced.e.balign _ hbw) (fun e => ?_)
    have hbt := J.iplaced.e.bt _ hbw ct hct
    have hv1 : (stA ct).val = ct.val + 3328 := by
      have h3328 : (3328#u64 : U64).val = 3328 := rfl
      rw [stA_eq, wa_valm, h3328]; exact Nat.mod_eq_of_lt (by have := hta.fits; omega)
    rw [← e, hv1] at hbt; omega
  have ep' : EpStateRel Z.T E Rp Bf (L.mem s_vm) σ_vm := by
    refine ⟨fun e he => ?_, fun r hr => ?_, fun u hu => ?_, fun bp hbp k hk => by rw [hBufEq bp hbp k hk]; exact J.ep.buf bp hbp k hk⟩
    · obtain ⟨xe, hxe, hrel⟩ := J.ep.ep e he
      have hepH : H e = some .ep := J.utIpc.ep e he
      have hfit := J.sys.ent.heap.fits e .ep hepH; have hal := J.sys.ent.heap.align e .ep hepH
      change e.val + 16 ≤ 2 ^ 64 at hfit; change e.val % 16 = 0 at hal
      have h0 : L.mem s_vm e = L.mem s e := hNonTcb e .ep hepH (fun h => by cases h) (fun _ h => by cases h) e (by show e.val % 8 = 0; omega) (le_refl _) (by change e.val < e.val + 16; omega)
      have h8 : L.mem s_vm (wa e 8#u64) = L.mem s (wa e 8#u64) := by
        have h8v : (8#u64 : U64).val = 8 := rfl
        have ev : (wa e 8#u64).val = e.val + 8 := by rw [wa_valm, h8v]; exact Nat.mod_eq_of_lt (by omega)
        exact hNonTcb e .ep hepH (fun h => by cases h) (fun _ h => by cases h) _ (by show _ % 8 = 0; rw [ev]; omega) (by omega) (by change _ < e.val + 16; omega)
      have hne_ep : specPtr e ≠ specPtr ct := fun h => by rw [h, hk] at hxe; cases hxe
      refine ⟨xe, by rw [updKSc_other _ hne_ep]; exact hxe, ?_⟩
      exact hrel.frame (by unfold epHeadA layout.ep.HEAD; rwa [wa_zeroR]) (by unfold epTSA layout.ep.TAIL_STATE; exact h8) fun y hy hmem => by
        have hny : y ≠ ct := fun ey => by
          rcases ey.symm with rfl
          cases xe with
          | idleEP => cases hmem
          | sendEP q =>
            unfold EpObjRel at hrel
            obtain ⟨-, xs, -, hqm, -, hq⟩ := hrel
            rw [hqm] at hmem
            obtain ⟨u, hu_xs, hu_eq⟩ := List.mem_map.1 hmem
            have huc := specPtr_inj hu_eq; subst huc
            have hst4 := (hq u hu_xs).1
            rcases hRunC with h | h | h <;> (rw [h] at hst4; simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM] at hst4)
          | recvEP q =>
            unfold EpObjRel at hrel
            obtain ⟨-, xs, -, hqm, -, hq⟩ := hrel
            rw [hqm] at hmem
            obtain ⟨u, hu_xs, hu_eq⟩ := List.mem_map.1 hmem
            have huc := specPtr_inj hu_eq; subst huc
            have hst3 := (hq u hu_xs).1
            rcases hRunC with h | h | h <;> (rw [h] at hst3; simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM] at hst3)
        exact ⟨by rw [stA_eq]; exact hTcbOff y hy 3328#u64 (by decide) (by decide) (Or.inl hny),
               by unfold tBlockA; exact hTcbOff y hy 3336#u64 (by decide) (by decide) (Or.inr (by decide)),
               ⟨by rw [prevA_eq']; exact hTcbOff y hy _ (by simp [prevOff]) (by simp [prevOff]) (Or.inr (by decide)),
                by rw [nextA_eq']; exact hTcbOff y hy _ (by simp [nextOff]) (by simp [nextOff]) (Or.inr (by decide))⟩⟩
    · obtain ⟨xr, hxr, hrt⟩ := J.ep.reply r hr
      have hrH : H r = some .reply := J.utIpc.reply r hr
      have hal := J.sys.ent.heap.align r .reply hrH; change r.val % 32 = 0 at hal
      have hne_r : specPtr r ≠ specPtr ct := fun h => by rw [h, hk] at hxr; cases hxr
      have hrr : L.mem s_vm (Endp.rTcbA r) = L.mem s (Endp.rTcbA r) := by
        have hr0 : Endp.rTcbA r = r := by unfold Endp.rTcbA layout.reply.TCB; exact wa_zeroR r
        rw [hr0]
        exact hNonTcb r .reply hrH (fun h => by cases h) (fun _ h => by cases h) r (by show r.val % 8 = 0; omega) (le_refl _) (by change r.val < r.val + 32; omega)
      refine ⟨xr, by rw [updKSc_other _ hne_r]; exact hxr, by rw [hrr]; exact hrt⟩
    · obtain ⟨xu, hxu, hrel⟩ := J.ep.tcb u hu
      by_cases eu : u = ct
      · subst eu; rw [hk] at hxu; cases hxu
        refine ⟨{ x with tcbState := .ext .runningVM }, updKSc_same _ _ _, ?_⟩
        refine ⟨(by rw [L.mem_wr_same hal_st]; exact hv),
          (fun e h => by cases h), (fun e d h => by cases h), (fun e r d h => by cases h), (fun r h => by cases h),
          (fun r => by
            obtain ⟨hKr, hwa_r⟩ := regA_eq_wa_KA u r; have hlt := regIdxA_lt r
            rw [hwa_r, hTcbOff u hu _ (by rw [hKr]; omega) (by rw [hKr]; omega) (Or.inr (fun e => by have := congrArg UScalar.val e; rw [hKr] at this; change _ = 3328 at this; omega)), ← hwa_r]
            exact hrel.regs r),
          (by rw [show prioA u = wa u 3448#u64 from rfl, hTcbOff u hu 3448#u64 (by decide) (by decide) (Or.inr (by decide))]; exact hrel.prio),
          (by rw [show tFaultA u = wa u 3376#u64 from rfl, hTcbOff u hu 3376#u64 (by decide) (by decide) (Or.inr (by decide))]; exact hrel.fault0),
          (by rw [show tFaultA u = wa u 3376#u64 from rfl, hTcbOff u hu 3376#u64 (by decide) (by decide) (Or.inr (by decide))]; exact hrel.faultT),
          (by rw [show tBoundA u = wa u 3368#u64 from rfl, hTcbOff u hu 3368#u64 (by decide) (by decide) (Or.inr (by decide))]; exact hrel.bound),
          hrel.faultR.congr
            (hTcbOff u hu 3376#u64 (by decide) (by decide) (Or.inr (by decide)))
            (hTcbOff u hu 3384#u64 (by decide) (by decide) (Or.inr (by decide)))
            (hTcbOff u hu 3392#u64 (by decide) (by decide) (Or.inr (by decide)))
            (hTcbOff u hu 3408#u64 (by decide) (by decide) (Or.inr (by decide)))
            (hTcbOff u hu 3416#u64 (by decide) (by decide) (Or.inr (by decide)))
            (hTcbOff u hu 3424#u64 (by decide) (by decide) (Or.inr (by decide)))
            (hTcbOff u hu 3400#u64 (by decide) (by decide) (Or.inr (by decide)))⟩
      · refine ⟨xu, by rw [updKSc_other _ (fun e => eu (specPtr_inj e))]; exact hxu,
          hrel.frame (J.iplaced.e.tcb u hu) (fun b hb htf => ?_)⟩
        have hfit := (J.iplaced.e.tcb u hu).fits; have hal_u := (J.iplaced.e.tcb u hu).align
        have hlt4096 : b.val - u.val < 4096 := by
          have hto := htf.2; unfold TOffN at hto
          rcases hto with h | h | h | h | h | h | h | h | ⟨_, _⟩ | h | h | h | h | h | h <;> omega
        have h1 : b.val - u.val < 2 ^ 64 := by omega
        have hge := htf.1
        refine hTcbOff u hu ⟨BitVec.ofNat 64 (b.val - u.val)⟩
          (by change (BitVec.ofNat 64 _).toNat < 4096; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]; exact hlt4096)
          (by change (BitVec.ofNat 64 _).toNat % 8 = 0; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]; have := hb; omega)
          (Or.inl eu) |> fun h => by
            rwa [show wa u ⟨BitVec.ofNat 64 (b.val - u.val)⟩ = b from UScalar.eq_of_val_eq (by
              rw [wa_valP]; change (u.val + (BitVec.ofNat 64 _).toNat) % 2 ^ 64 = b.val
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]; omega)] at h
  have ntfn' : NtfnStateRel N Z.T (L.mem s_vm) σ_vm := by
    refine ⟨fun nu hnu => ?_, fun u hu => ?_⟩
    · obtain ⟨xn, hxn, hrel⟩ := J.ntfn.ntfn nu hnu
      have hnH : H nu = some .ntfn := J.utIpc.ntfn nu hnu
      have hfit := J.sys.ent.heap.fits nu .ntfn hnH; have hal := J.sys.ent.heap.align nu .ntfn hnH
      change nu.val + 64 ≤ 2 ^ 64 at hfit; change nu.val % 64 = 0 at hal
      have hne_n : specPtr nu ≠ specPtr ct := fun h => by rw [h, hk] at hxn; cases hxn
      refine ⟨xn, by rw [updKSc_other _ hne_n]; exact hxn, ?_⟩
      have hn_w : ∀ o : U64, o.val < 64 → o.val % 8 = 0 → L.mem s_vm (wa nu o) = L.mem s (wa nu o) := fun o ho ho8 => by
        have ev : (wa nu o).val = nu.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        exact hNonTcb nu .ntfn hnH (fun h => by cases h) (fun _ h => by cases h) _ (by show _ % 8 = 0; rw [ev]; omega) (by omega) (by change _ < nu.val + 64; omega)
      have hst_n : stOf (L.mem s_vm) nu = stOf (L.mem s) nu := by unfold stOf; rw [epTSA_eq nu, hn_w 8#u64 (by decide) (by decide)]
      have hq_n : qOf (L.mem s_vm) nu = qOf (L.mem s) nu := by
        unfold qOf; rw [show epHeadA nu = wa nu 0#u64 from by unfold epHeadA layout.ep.HEAD; rfl, hn_w 0#u64 (by decide) (by decide),
                        epTSA_eq nu, hn_w 8#u64 (by decide) (by decide)]
      have hbd_n : L.mem s_vm (nBadgeA nu) = L.mem s (nBadgeA nu) := by rw [nBadgeA_eq]; exact hn_w 16#u64 (by decide) (by decide)
      have hbt_n : L.mem s_vm (nBoundA nu) = L.mem s (nBoundA nu) := by rw [nBoundA_eq]; exact hn_w 24#u64 (by decide) (by decide)
      have hsc_n : L.mem s_vm (nScA nu) = L.mem s (nScA nu) := by rw [nScA_eq]; exact hn_w 32#u64 (by decide) (by decide)
      have ht_ep : ∀ t ∈ Z.T, L.mem s_vm (nextA .Ep t) = L.mem s (nextA .Ep t) ∧ L.mem s_vm (prevA .Ep t) = L.mem s (prevA .Ep t) := fun t ht =>
        ⟨by rw [nextEp_eq]; exact hTcbOff t ht 3496#u64 (by decide) (by decide) (Or.inr (by decide)),
         by rw [prevEp_eq]; exact hTcbOff t ht 3504#u64 (by decide) (by decide) (Or.inr (by decide))⟩
      refine ⟨?_, (by rw [hbt_n]; exact hrel.bound), (by rw [hbt_n]; exact hrel.bound_mem), (by rw [hsc_n]; exact hrel.sc)⟩
      cases ho : xn.ntfnObj with
      | idleNtfn =>
        have h0 := hrel.obj; rw [ho] at h0
        exact ⟨(by rw [hst_n]; exact h0.1), (by rw [hq_n]; exact ⟨h0.2.nodup, h0.2.mem, h0.2.head, h0.2.last, h0.2.seg.congr fun y hy => ⟨(ht_ep y (h0.2.mem y hy)).2, (ht_ep y (h0.2.mem y hy)).1⟩⟩)⟩
      | activeNtfn b =>
        have h0 := hrel.obj; rw [ho] at h0
        exact ⟨(by rw [hst_n]; exact h0.1), (by rw [hq_n]; exact ⟨h0.2.1.nodup, h0.2.1.mem, h0.2.1.head, h0.2.1.last, h0.2.1.seg.congr fun y hy => ⟨(ht_ep y (h0.2.1.mem y hy)).2, (ht_ep y (h0.2.1.mem y hy)).1⟩⟩), (by rw [hbd_n]; exact h0.2.2)⟩
      | waitingNtfn xs =>
        have h0 := hrel.obj; rw [ho] at h0
        obtain ⟨hs0, ys, hne_y, hxs, hqr, hblk_y⟩ := h0
        refine ⟨(by rw [hst_n]; exact hs0), ys, hne_y, hxs, (by rw [hq_n]; exact ⟨hqr.nodup, hqr.mem, hqr.head, hqr.last, hqr.seg.congr fun y hy => ⟨(ht_ep y (hqr.mem y hy)).2, (ht_ep y (hqr.mem y hy)).1⟩⟩), fun y hy => ?_⟩
        have hyT := hqr.mem y hy
        have hb0 := hblk_y y hy
        have hny : y ≠ ct := fun ey => by
          rcases ey.symm with rfl
          have hst5 := hb0.1
          rcases hRunC with h | h | h <;> (rw [h] at hst5; simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM] at hst5)
        exact ⟨(by rw [stA_eq_wa, hTcbOff y hyT 3328#u64 (by decide) (by decide) (Or.inl hny), ← stA_eq_wa]; exact hb0.1),
               (by rw [tBlockA_eq, hTcbOff y hyT 3336#u64 (by decide) (by decide) (Or.inr (by decide)), ← tBlockA_eq]; exact hb0.2)⟩
    · obtain ⟨xu, hxu, hrel⟩ := J.ntfn.tcb u hu
      by_cases eu : u = ct
      · subst eu; rw [hk] at hxu; cases hxu
        refine ⟨{ x with tcbState := .ext .runningVM }, updKSc_same _ _ _,
          ⟨(by rw [L.mem_wr_same hal_st]; exact hv),
           (fun e h => by cases h),
           (by rw [badgeRegA_eq_256, hTcbOff u hu 256#u64 (by decide) (by decide) (Or.inr (by decide)), ← badgeRegA_eq_256]; exact hrel.badge),
           (by rw [show prioA u = wa u 3448#u64 from rfl, hTcbOff u hu 3448#u64 (by decide) (by decide) (Or.inr (by decide))]; exact hrel.prio)⟩⟩
      · refine ⟨xu, by rw [updKSc_other _ (fun e => eu (specPtr_inj e))]; exact hxu,
          ⟨(by rw [stA_eq, hTcbOff u hu 3328#u64 (by decide) (by decide) (Or.inl eu), ← stA_eq]; exact hrel.st),
           (fun e he => by unfold tBlockA; rw [hTcbOff u hu 3336#u64 (by decide) (by decide) (Or.inr (by decide))]; exact hrel.blk e he),
           (by rw [badgeRegA_eq_256, hTcbOff u hu 256#u64 (by decide) (by decide) (Or.inl eu), ← badgeRegA_eq_256]; exact hrel.badge),
           (by rw [show prioA u = wa u 3448#u64 from rfl, hTcbOff u hu 3448#u64 (by decide) (by decide) (Or.inr (by decide))]; exact hrel.prio)⟩⟩
  have reply' : ReplyStackRelA (L.mem s_vm) Rp Z.C σ_vm (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_)
      (fun c _ y k h => ⟨y, k, by rw [updKSc_other _ (fun e => by rw [e, hk] at h; cases h)]; exact h, rfl⟩)
      (fun r _ y h => ⟨y, by
        by_cases e : specPtr r = specPtr ct
        · rw [e, updKSc_same] at h; cases h
        · rwa [updKSc_other _ e] at h, rfl⟩)
    have hrH : H r = some .reply := J.utIpc.reply r hr
    have hfit := J.sys.ent.heap.fits r .reply hrH; have hal := J.sys.ent.heap.align r .reply hrH
    change r.val + 32 ≤ 2 ^ 64 at hfit; change r.val % 32 = 0 at hal
    have rw_r : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s_vm (wa r o) = L.mem s (wa r o) := fun o ho ho8 => by
      have ev : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact hNonTcb r .reply hrH (fun h => by cases h) (fun _ h => by cases h) _ (by show _ % 8 = 0; rw [ev]; omega) (by omega) (by change _ < r.val + 32; omega)
    exact ⟨rw_r _ (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT]),
           rw_r _ (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV])⟩
  have bufCover' : BufCover st Z.T Bf s_vm σ_vm := by
    intro u hu y b sb v hy hb hl
    have hib : IbSame (L := L) s s_vm u :=
      ⟨hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide)),
       by rw [sbWordA_eq]; exact hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide)),
       by rw [sbWordA8_eq]; exact hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide))⟩
    rw [lookup_ipc_buffer_sameA hib] at hl
    by_cases eu : u = ct
    · subst eu; rw [updKSc_same] at hy; cases hy; exact J.bufCover u hu x b sb v hk hb hl
    · rw [updKSc_other _ (fun e => eu (specPtr_inj e))] at hy; exact J.bufCover u hu y b sb v hy hb hl
  have idleNoFault' : IdleNoFaultA m σ_vm := fun c hc' => by
    obtain ⟨y, hy, hf⟩ := J.idleNoFault c hc'
    by_cases e : m.idleThreadOf c = specPtr ct
    · rw [e, hk] at hy; cases hy; exact ⟨{ x with tcbState := .ext .runningVM }, by rw [e, updKSc_same], hf⟩
    · exact ⟨y, by rw [updKSc_other _ e]; exact hy, hf⟩
  have mcp' : McpRelA Z.T m (L.mem s_vm) σ_vm := fun u hu => by
    obtain ⟨y, hy, hm, hf⟩ := J.mcp u hu
    have hmeq : L.mem s_vm (mcpA u) = L.mem s (mcpA u) := by unfold mcpA; exact hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide))
    have hfeq : L.mem s_vm (flagsA u) = L.mem s (flagsA u) := by unfold flagsA; exact hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide))
    by_cases eu : u = ct
    · subst eu; rw [hk] at hy; cases hy
      exact ⟨{ x with tcbState := .ext .runningVM }, updKSc_same _ _ _, by rw [hmeq]; exact hm,
        fun hni => by have := hf hni; unfold FlagsOkA at this ⊢; rwa [hfeq]⟩
    · exact ⟨y, by rw [updKSc_other _ (fun e => eu (specPtr_inj e))]; exact hy, by rw [hmeq]; exact hm,
        fun hni => by have := hf hni; unfold FlagsOkA at this ⊢; rwa [hfeq]⟩
  have yieldRel' : YieldRelA Z.T Z.C m (L.mem s_vm) σ_vm := by
    have hye : ∀ u ∈ Z.T, L.mem s_vm (yieldA u) = L.mem s (yieldA u) := fun u hu => by
      unfold yieldA; exact hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide))
    refine ⟨fun u hu => ?_, fun u hu h => ?_, fun c hcc y k h p hp => ?_⟩
    · obtain ⟨y, hy, e⟩ := J.yieldRel.tcb u hu
      by_cases eu : u = ct
      · subst eu; rw [hk] at hy; cases hy
        exact ⟨{ x with tcbState := .ext .runningVM }, updKSc_same _ _ _, by rw [hye u hu]; exact e⟩
      · exact ⟨y, by rw [updKSc_other _ (fun e => eu (specPtr_inj e))]; exact hy, by rw [hye u hu]; exact e⟩
    · rw [hye u hu] at h ⊢
      obtain ⟨hC, y, k, hy, e⟩ := J.yieldRel.toSc u hu h
      exact ⟨hC, y, k, by rw [updKSc_other _ (fun eq => by rw [eq, hk] at hy; cases hy)]; exact hy, e⟩
    · have h0 : σ.kheap (scNameA m c) = some (.schedContext y k) := by
        by_cases e : scNameA m c = specPtr ct
        · rw [e, updKSc_same] at h; cases h
        · rwa [updKSc_other _ e] at h
      obtain ⟨u, hu, e1, e2⟩ := J.yieldRel.frm c hcc y k h0 p hp
      exact ⟨u, hu, e1, by rw [hye u hu]; exact e2⟩
  exact ⟨ep', ntfn', reply', bufCover', idleNoFault', mcp', yieldRel'⟩

private theorem set_thread_state_running_vm_sinvA
    (hsinv : SInvXA σ m n) {ct : U64} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr ct) = some (.tcb x))
    (hrun : runnable x.tcbState = true) :
    SInvXA (updKSc σ (specPtr ct) (.tcb { x with tcbState := .ext .runningVM })) m n := by
  have htNotIdle : x.tcbState ≠ .idleThreadState := fun hi => by rw [hi] at hrun; exact absurd hrun (by decide)
  have htNeCurIdle : σ.idleThread ≠ specPtr ct := fun e => by
    obtain ⟨y, hy, hs⟩ := hsinv.idleTcb; rw [e, hk] at hy; cases hy; exact htNotIdle hs
  have CF := CurFactsA.back (σ := σ) (σ' := updKSc σ (specPtr ct) (.tcb { x with tcbState := .ext .runningVM }))
    ⟨hsinv.zc, hsinv.rlsRun, hsinv.curScReady⟩ (fun _ h => h) rfl rfl rfl
    (fun t x' hx => by
      by_cases e : t = specPtr ct
      · subst e; rw [updKSc_same] at hx; cases hx; exact ⟨x, hk, rfl⟩
      · rw [updKSc_other _ e] at hx; exact ⟨x', hx, rfl⟩)
    (fun t y hy _ => by
      by_cases e : t = specPtr ct
      · subst e; exact ⟨{ x with tcbState := .ext .runningVM }, updKSc_same _ _ _, fun _ => rfl⟩
      · exact ⟨y, by rw [updKSc_other _ e]; exact hy, id⟩)
    (fun y k hy => by
      by_cases e : σ.curSc = specPtr ct
      · rw [e, updKSc_same] at hy; cases hy
      · rw [updKSc_other _ e] at hy; exact ⟨y, hy, fun a => ⟨a, id⟩⟩)
  exact
    { zc := CF.1
      rlsRun := CF.2.1
      curScReady := CF.2.2
      faultSt := fun p y hy hf => by
        by_cases e : p = specPtr ct
        · subst e; rw [updKSc_same] at hy; cases hy
          have h0 := (hsinv.faultSt _ x hk hf).notRun
          rw [h0] at hrun; cases hrun
        · rw [updKSc_other _ e] at hy; exact hsinv.faultSt p y hy hf
      mc := hsinv.mc
      view := hsinv.view
      curTcb := by
        obtain ⟨y, hy⟩ := hsinv.curTcb
        by_cases e : σ.curThread = specPtr ct
        · rw [e, hk] at hy; cases hy; exact ⟨{ x with tcbState := .ext .runningVM }, by change (updKSc σ _ _).kheap σ.curThread = _; rw [e, updKSc_same]⟩
        · exact ⟨y, by change (updKSc σ _ _).kheap σ.curThread = _; rw [updKSc_other _ e]; exact hy⟩
      idleTcb := by
        obtain ⟨y, hy, hs⟩ := hsinv.idleTcb
        exact ⟨y, by change (updKSc σ _ _).kheap σ.idleThread = _; rw [updKSc_other _ htNeCurIdle]; exact hy, hs⟩
      onlyIdle := fun p y hy hs => by
        by_cases e : p = specPtr ct
        · rw [e, updKSc_same] at hy; cases hy; cases hs
        · rw [updKSc_other _ e] at hy; exact hsinv.onlyIdle p y hy hs
      idleSc := by
        obtain ⟨y, sc, k, hy, hsc1, hsc2, hsc3⟩ := hsinv.idleSc
        have hneSc : Fl4SpecA64.idleScPtr ≠ specPtr ct := fun e => by rw [e, hk] at hsc2; cases hsc2
        exact ⟨y, sc, k, by change (updKSc σ _ _).kheap σ.idleThread = _; rw [updKSc_other _ htNeCurIdle]; exact hy, hsc1,
          by change (updKSc σ _ _).kheap Fl4SpecA64.idleScPtr = _; rw [updKSc_other _ hneSc]; exact hsc2, hsc3⟩
      curSc := by
        obtain ⟨sc, k, hsc0⟩ := hsinv.curSc
        exact ⟨sc, k, by change (updKSc σ _ _).kheap σ.curSc = _; rw [updKSc_other _ (fun e => by rw [e, hk] at hsc0; cases hsc0)]; exact hsc0⟩
      ctQ := hsinv.ctQ
      idleQ := hsinv.idleQ
      rq := fun d p t ht => by
        obtain ⟨y, hy, hr⟩ := hsinv.rq d p t ht
        by_cases e : t = specPtr ct
        · rw [e, hk] at hy; cases hy; exact ⟨{ x with tcbState := .ext .runningVM }, by rw [e, updKSc_same], rfl⟩
        · exact ⟨y, by rw [updKSc_other _ e]; exact hy, hr⟩
      rls := fun t ht => by
        obtain ⟨y, hy⟩ := hsinv.rls t ht
        by_cases e : t = specPtr ct
        · rw [e, hk] at hy; cases hy; exact ⟨{ x with tcbState := .ext .runningVM }, by rw [e, updKSc_same]⟩
        · exact ⟨y, by rw [updKSc_other _ e]; exact hy⟩
      rpos := fun p y k hp ha => hsinv.rpos p y k (by
        by_cases e : p = specPtr ct
        · rw [e, updKSc_same] at hp; cases hp
        · rwa [updKSc_other _ e] at hp) ha
      irqN := SpecIrqA.updTcbA hsinv.irqN hk rfl }

private theorem set_thread_state_running_vm_sidleA
    (hsidle : SIdleA σ m n) {ct : U64} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr ct) = some (.tcb x))
    (hrun : runnable x.tcbState = true) :
    SIdleA (updKSc σ (specPtr ct) (.tcb { x with tcbState := .ext .runningVM })) m n := by
  have htNotIdle : x.tcbState ≠ .idleThreadState := fun hi => by rw [hi] at hrun; exact absurd hrun (by decide)
  have htNeIdle : ∀ c < n, m.idleThreadOf c ≠ specPtr ct := fun c hc e => by
    obtain ⟨y, hy, hs⟩ := hsidle.f3 c hc; rw [e, hk] at hy; cases hy; exact htNotIdle hs
  have hSpecCapEq : ∀ sl, specCapAtA (updKSc σ (specPtr ct) (.tcb { x with tcbState := .ext .runningVM })) sl = specCapAtA σ sl := fun sl => by
    unfold specCapAtA; by_cases e : sl.1 = specPtr ct
    · rw [e, updKSc_same, hk]; rfl
    · rw [updKSc_other _ e]
  exact
    { f3 := fun c hc => let ⟨y, hy, hs⟩ := hsidle.f3 c hc; ⟨y, by rw [updKSc_other _ (htNeIdle c hc)]; exact hy, hs⟩
      f4 := fun y k hsc0 => hsidle.f4 y k (by rwa [updKSc_other _ (fun e => by rw [e, updKSc_same] at hsc0; cases hsc0)] at hsc0)
      f5 := fun p y k hsc0 ht => hsidle.f5 p y k (by rwa [updKSc_other _ (fun e => by rw [e, updKSc_same] at hsc0; cases hsc0)] at hsc0) ht
      f6 := hsidle.f6.of_eq hSpecCapEq
      f7 := fun y k hsc0 => hsidle.f7 y k (by rwa [updKSc_other _ (fun e => by rw [e, updKSc_same] at hsc0; cases hsc0)] at hsc0)
      idleSlot := fun c hc => by
        have h0 := hsidle.idleSlot c hc
        unfold vtCapA at h0 ⊢; rwa [updKSc_other _ (htNeIdle c hc)]
      idleBound := fun c hc => by
        have h0 := hsidle.idleBound c hc
        unfold vcpuOfA at h0 ⊢; rwa [updKSc_other _ (htNeIdle c hc)] }

private theorem set_thread_state_running_vm_svA
    (hSV : SchedValidA σ) {ct : U64} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr ct) = some (.tcb x)) :
    SchedValidA (updKSc σ (specPtr ct) (.tcb { x with tcbState := .ext .runningVM })) :=
  { rq := fun d p t ht => by
      obtain ⟨⟨y, sc, hy, hsc0, hact⟩, hnrq⟩ := hSV.rq d p t ht
      have hact' : ScActiveAtA (updKSc σ (specPtr ct) (.tcb { x with tcbState := .ext .runningVM })) sc := by
        obtain ⟨ys, ks, hys, has⟩ := hact
        exact ⟨ys, ks, by rw [updKSc_other _ (fun e => by rw [e, hk] at hys; cases hys)]; exact hys, has⟩
      by_cases e : t = specPtr ct
      · subst e; rw [hk] at hy; cases hy; exact ⟨⟨{ x with tcbState := .ext .runningVM }, sc, updKSc_same _ _ _, hsc0, hact'⟩, hnrq⟩
      · exact ⟨⟨y, sc, by rw [updKSc_other _ e]; exact hy, hsc0, hact'⟩, hnrq⟩
    act := fun ha hni => by
      obtain ⟨⟨y, sc, hy, hsc0, hact⟩, hnrq⟩ := hSV.act ha hni
      have hact' : ScActiveAtA (updKSc σ (specPtr ct) (.tcb { x with tcbState := .ext .runningVM })) sc := by
        obtain ⟨ys, ks, hys, has⟩ := hact
        exact ⟨ys, ks, by rw [updKSc_other _ (fun e => by rw [e, hk] at hys; cases hys)]; exact hys, has⟩
      by_cases e : σ.curThread = specPtr ct
      · rw [e, hk] at hy; cases hy; exact ⟨⟨{ x with tcbState := .ext .runningVM }, sc, by change (updKSc σ _ _).kheap σ.curThread = _; rw [e, updKSc_same], hsc0, hact'⟩, hnrq⟩
      · exact ⟨⟨y, sc, by change (updKSc σ _ _).kheap σ.curThread = _; rw [updKSc_other _ e]; exact hy, hsc0, hact'⟩, hnrq⟩
    blk := fun t y sc hy hb hsc0 => by
      by_cases e : t = specPtr ct
      · subst e; rw [updKSc_same] at hy; cases hy; cases hb
      · rw [updKSc_other _ e] at hy
        obtain ⟨ys, ks, hys, has⟩ := hSV.blk t y sc hy hb hsc0
        exact ⟨ys, ks, by rw [updKSc_other _ (fun eq => by rw [eq, hk] at hys; cases hys)]; exact hys, has⟩
    rls := fun t ht => by
      obtain ⟨y, sc, hy, hsc0, hact⟩ := hSV.rls t ht
      have hact' : ScActiveAtA (updKSc σ (specPtr ct) (.tcb { x with tcbState := .ext .runningVM })) sc := by
        obtain ⟨ys, ks, hys, has⟩ := hact
        exact ⟨ys, ks, by rw [updKSc_other _ (fun e => by rw [e, hk] at hys; cases hys)]; exact hys, has⟩
      by_cases e : t = specPtr ct
      · subst e; rw [hk] at hy; cases hy; exact ⟨{ x with tcbState := .ext .runningVM }, sc, updKSc_same _ _ _, hsc0, hact'⟩
      · exact ⟨y, sc, by rw [updKSc_other _ e]; exact hy, hsc0, hact'⟩ }

private theorem set_thread_state_running_vm_rvA {ar : machine.Arch A} {nA : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    {ct : U64} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr ct) = some (.tcb x))
    (hal_st : Aligned (stA ct))
    (hTcbOff : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (u ≠ ct ∨ K ≠ 3328#u64) → L.mem (L.wr s (stA ct) sched.TS_RUNNING_VM) (wa u K) = L.mem s (wa u K)) :
    let s_vm := L.wr s (stA ct) sched.TS_RUNNING_VM
    let σ_vm := updKSc σ (specPtr ct) (.tcb { x with tcbState := .ext .runningVM })
    RunVcpuInv st Z.T s_vm ∧ BlkQueuedA Z.T E N (L.mem s_vm) σ_vm := by
  intro s_vm σ_vm
  have hrunVcpu' : RunVcpuInv st Z.T s_vm := fun u hu hne => by
    unfold runVcpuA at hne; rw [hTcbOff u hu 3672#u64 (by simp) (by simp) (Or.inr (by decide))] at hne
    by_cases eu : u = ct
    · subst eu; exact L.mem_wr_same hal_st
    · rw [stA_eq, hTcbOff u hu 3328#u64 (by simp) (by simp) (Or.inl eu), ← stA_eq]; exact J.runVcpu u hu hne
  have blkQ' : BlkQueuedA Z.T E N (L.mem s_vm) σ_vm := by
    refine ⟨fun u hu y hy e he => ?_, fun u hu y hy nu hnu => ?_⟩
    · by_cases eu : u = ct
      · subst eu; rw [updKSc_same] at hy; cases hy; cases he
      · rw [updKSc_other _ (fun e => eu (specPtr_inj e))] at hy
        obtain ⟨hE, z, hz, hm⟩ := J.blkQ.ep u hu y hy e he
        have hne : e ≠ specPtr ct := fun eq => by rw [eq, hk] at hz; cases hz
        exact ⟨by rw [tBlockA_eq, hTcbOff u hu 3336#u64 (by simp) (by simp) (Or.inr (by decide)), ← tBlockA_eq]; exact hE,
               z, by rw [updKSc_other _ hne]; exact hz, hm⟩
    · by_cases eu : u = ct
      · subst eu; rw [updKSc_same] at hy; cases hy; cases hnu
      · rw [updKSc_other _ (fun e => eu (specPtr_inj e))] at hy
        obtain ⟨hN, z, q, hz, ho, hm⟩ := J.blkQ.ntfn u hu y hy nu hnu
        have hne : nu ≠ specPtr ct := fun eq => by rw [eq, hk] at hz; cases hz
        exact ⟨by rw [tBlockA_eq, hTcbOff u hu 3336#u64 (by simp) (by simp) (Or.inr (by decide)), ← tBlockA_eq]; exact hN,
               z, q, by rw [updKSc_other _ hne]; exact hz, ho, hm⟩
  exact ⟨hrunVcpu', blkQ'⟩

set_option maxHeartbeats 1200000 in
/-- Helper: setting a runnable current TCB (with `sc ≠ 0`, `rmax ≠ 0`, not in release queue) to
`TS_RUNNING_VM` (`s_vm := L.wr s (stA ct) sched.TS_RUNNING_VM`) preserves `JStage3A`, `SchedValidA`,
and `VcpuRec6A` (no `SActA σ_vm` required, since `curThread` is now `.ext .runningVM`). -/
theorem set_thread_state_running_vm_stage3A {ar : machine.Arch A} {nA : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (R6 : VcpuRec6A st Z H OS Bf s σ)
    {ct : U64} (hct : ct ∈ Z.T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr ct) = some (.tcb x))
    (hrun : runnable x.tcbState = true)
    (hsc : L.mem s (scA ct) ≠ 0#u64) (hrm : L.rmax s (L.mem s (scA ct)) ≠ 0#u64)
    (hiq : (L.mem s (inqA ct) &&& sched.Q_RELEASE) = 0#u64)
    (hNotRel : specPtr ct ∉ σ.releaseQueue) :
    let s_vm := L.wr s (stA ct) sched.TS_RUNNING_VM
    let σ_vm := updKSc σ (specPtr ct) (.tcb { x with tcbState := .ext .runningVM })
    setThreadState (Z := Unit) (specPtr ct) (.ext .runningVM) σ = ({((), σ_vm)}, False) ∧
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s_vm a σ_vm m ∧
    (∀ u, σ_vm.schedulerAction ≠ .switchThread u) ∧
    VcpuRec6A st Z H OS Bf s_vm σ_vm ∧
    OSKeep st OS s s_vm := by
  intro s_vm σ_vm
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits7, KLv, W⟩ := J7A.unp J.j7
  have hst : StEqA Z.T (L.mem s) σ := fun u hu y hy => (J.ep.at_tcb hu hy).st
  have hv : sched.TS_RUNNING_VM.val = tsCodeA (.ext .runningVM) := by unfold sched.TS_RUNNING_VM tsCodeA; rfl
  have htH : ct ∈ H.tcbs := J.tcbs ▸ hct
  have hRunC : Runnable (L.mem s (stA ct)) := (runnable_iffA (hst ct hct x hk)).2 hrun
  have hnb : ¬ Blocked (L.mem s (stA ct)) := by
    intro hb
    rcases hRunC with h | h | h <;> rcases hb with h' | h' | h' <;>
      (rw [h] at h'; have hv' := congrArg UScalar.val h'; simp [sched.TS_RUNNING, sched.TS_RESTART,
        sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_RECV, sched.TS_BLOCKED_ON_NTFN] at hv')
  have hnr : L.mem s (stA ct) ≠ sched.TS_BLOCKED_ON_REPLY := by
    intro h'
    rcases hRunC with h | h | h <;>
      (rw [h] at h'; have hv' := congrArg UScalar.val h'; simp [sched.TS_RUNNING, sched.TS_RESTART,
        sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_REPLY] at hv')
  obtain ⟨-, hB, hX, hSg, hS⟩ := J.sys.ent.bxi
  have hnoref : ∀ r ∈ H.replies, L.mem s (P1.rTcbA r) ≠ ct :=
    hX.noref (J.sq.tcbs ct htH) hnr (fun e => hnb (Or.inr (Or.inl e)))
  have hnb_vm : ¬ Blocked sched.TS_RUNNING_VM := by
    rintro (h | h | h) <;>
      (have hv' := congrArg UScalar.val h; simp [sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_SEND,
        sched.TS_BLOCKED_ON_RECV, sched.TS_BLOCKED_ON_NTFN] at hv')
  have hne_rep : sched.TS_RUNNING_VM ≠ sched.TS_BLOCKED_ON_REPLY ∧ sched.TS_RUNNING_VM ≠ sched.TS_BLOCKED_ON_RECV :=
    ⟨fun h => by have hv' := congrArg UScalar.val h; simp [sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_REPLY] at hv',
     fun h => by have hv' := congrArg UScalar.val h; simp [sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_RECV] at hv'⟩
  have hrun_vm : Runnable sched.TS_RUNNING_VM := Or.inr (Or.inr rfl)
  -- `sched.set_thread_state st s ct sched.TS_RUNNING_VM = ok s_vm`
  have hta := J.iplaced.e.tcb ct hct
  have hscC : L.mem s (scA ct) ∈ Z.C := J.sr.rest.scMem ct hct hsc
  have hscH : ∃ z, H (L.mem s (scA ct)) = some (.sc z) := by
    change L.mem s (scA ct) ∈ H.scs; exact J.scs ▸ hscC
  obtain ⟨zsc, hzsc⟩ := hscH
  have hma_al : Aligned (maxA (L.mem s (scA ct))) := by
    have hmin := J.sys.ent.heap.scmin _ zsc hzsc
    have hal := J.sys.ent.heap.align _ (.sc zsc) hzsc
    have h8 : 8 ∣ 2 ^ zsc := Nat.pow_dvd_pow 2 (by omega : 3 ≤ zsc)
    have hc8 : (L.mem s (scA ct)).val % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans h8 (Nat.dvd_iff_mod_eq_zero.mpr hal))
    unfold maxA; exact aligned_wa hc8 _ (by unfold layout.sc.REFILL_MAX; decide)
  have hst_ne_ma : stA ct ≠ maxA (L.mem s (scA ct)) := fun e => by
    have htH' : H ct = some .tcb := htH
    have hne : ct ≠ L.mem s (scA ct) := fun h => by rw [h, hzsc] at htH'; cases htH'
    have hd := J.sys.ent.heap.disj ct .tcb _ (.sc zsc) htH' hzsc hne
    have hft := hta.fits
    have hfs := J.sys.ent.heap.fits _ (.sc zsc) hzsc
    have hmin := J.sys.ent.heap.scmin _ zsc hzsc
    have hpow : 128 ≤ 2 ^ zsc := by have : 2 ^ 7 ≤ 2 ^ zsc := Nat.pow_le_pow_right (by omega) hmin; simpa using this
    have hv1 : (stA ct).val = ct.val + 3328 := by
      have h3328 : (3328#u64 : U64).val = 3328 := rfl
      rw [stA_eq, wa_valm, h3328]; exact Nat.mod_eq_of_lt (by omega)
    have hv2 : (maxA (L.mem s (scA ct))).val = (L.mem s (scA ct)).val + 72 := by
      have h72 : layout.sc.REFILL_MAX.val = 72 := by unfold layout.sc.REFILL_MAX; rfl
      change (L.mem s (scA ct)).val + 2 ^ zsc ≤ 2 ^ 64 at hfs
      unfold maxA; rw [wa_valm, h72]; exact Nat.mod_eq_of_lt (by omega)
    have hev := congrArg UScalar.val e; rw [hv1, hv2] at hev
    change ct.val + 4096 ≤ (L.mem s (scA ct)).val ∨ (L.mem s (scA ct)).val + 2 ^ zsc ≤ ct.val at hd; omega
  have hsts_eq : sched.set_thread_state st s ct sched.TS_RUNNING_VM = ok s_vm :=
    set_thread_state_vm_wrA hta hsc hrm hiq hma_al hst_ne_ma
  -- Extract scheduler/queue/spec postconditions from `sc_set_runnable_stateA` + `sts_all`
  have hall := WP.spec_and (WP.spec_and
    (sc_set_runnable_stateA J.sr hst hct hk hrun (ts := .ext .runningVM) rfl hv)
    (set_thread_state_exAnyA J.sr hst hct hk (ts := .ext .runningVM) rfl hv))
    (sts_all s ct sched.TS_RUNNING_VM Z.Q Z.R J.sq hB hX hS hSg htH hnb_vm hne_rep (Or.inr hnb) hnoref
      ⟨fun _ _ _ _ _ => hrun_vm, fun _ _ _ => hrun_vm, fun _ => hrun_vm⟩)
  rw [hsts_eq, WP.spec_ok] at hall
  obtain ⟨⟨⟨σ', hsts, sr', hst', hkh', wS⟩, ⟨-, -, -, -, -, w2⟩⟩, ⟨sq1, hB1, hX1, hS1, hSg1, -, -⟩⟩ := hall
  have hsts_vm : setThreadState (Z := Unit) (specPtr ct) (.ext .runningVM) σ = ({((), σ_vm)}, False) := by
    have hst_eq : stUpdA σ (specPtr ct) x (.ext .runningVM) = σ_vm := rfl
    rw [← hst_eq]
    apply setThreadState_eqA σ (specPtr ct) x hk (.ext .runningVM)
    intro _ _
    obtain ⟨x0', hkt0', -, hsc_eq⟩ := J.j.1.sch.tcb ct hct
    rw [hk] at hkt0'; cases hkt0'
    have hsc_some : x.tcbSchedContext = some (scRenA m (L.mem s (scA ct))) := by
      rw [hsc_eq]; unfold optScA; simp [hsc]
    obtain ⟨y, n0, hy, hrm_eq⟩ := J.j.1.rest.refillMax _ hscC
    have hrm_eq' : y.scRefillMax = (L.rmax s (L.mem s (scA ct))).val := by
      rw [hrm_eq, LawfulStore.rmax, maxA_eqS]; rfl
    have hpos : 0 < y.scRefillMax := by
      by_contra h0; exact hrm (UScalar.eq_of_val_eq (by change (L.rmax s _).val = 0; omega))
    have hne_sc : scRenA m (L.mem s (scA ct)) ≠ specPtr ct := fun e => by rw [e, hk] at hy; cases hy
    exact schedulable_ofA (updKSc_same _ _ _) rfl hsc_some (by change (updKSc σ (specPtr ct) _).kheap _ = _; rw [updKSc_other _ hne_sc]; exact hy) hpos hNotRel
  have hσ'_eq : σ' = σ_vm :=
    congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hsts.symm.trans hsts_vm)))
  subst hσ'_eq
  have sq' : SchedQueuesInv st H.tcbs Z.Cs H.omega H s_vm Z.Q Z.R := sq1.congrX empty_congr
  have hstepW : WritesIn st s s_vm (SchedStepWA (st := st) Z m σ s) :=
    wS.mono fun b hb => hb.elim (fun h => Or.inl (Or.inr h))
      (fun e => by subst e; exact Or.inr (stA_tcbStepWA (fun u hu => J.sr.core.tcbs u hu) hct))
  have hSpecS : SpecSchedA σ σ_vm := by
    refine ⟨fun p => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    by_cases ep : p = specPtr ct
    · subst ep; exact Or.inr (Or.inl ⟨x, { x with tcbState := .ext .runningVM }, hk, updKSc_same _ _ _, ⟨rfl, rfl, rfl⟩⟩)
    · exact Or.inl (updKSc_other _ ep)
  have hSSz : SSzA σ σ_vm := fun p y k h => by
    by_cases ep : p = specPtr ct
    · subst ep; rw [updKSc_same] at h; cases h
    · exact ⟨y, by rwa [updKSc_other _ ep] at h⟩
  have hQk : QKeepA σ σ_vm := by
    refine ⟨fun p y hy => ?_, fun p x0 hp => ?_, fun p x0 hp => ?_, fun p y k hp => ?_, fun p y hp => ?_, DomKeepA.ofKey rfl⟩
    · by_cases ep : p = specPtr ct
      · subst ep; rw [updKSc_same] at hy; cases hy; exact ⟨x, hk, rfl⟩
      · exact ⟨y, by rwa [updKSc_other _ ep] at hy, rfl⟩
    · by_cases ep : p = specPtr ct
      · subst ep; rw [updKSc_same] at hp; cases hp
      · exact ⟨x0, by rwa [updKSc_other _ ep] at hp, List.Sublist.refl _⟩
    · by_cases ep : p = specPtr ct
      · subst ep; rw [updKSc_same] at hp; cases hp
      · exact ⟨x0, by rwa [updKSc_other _ ep] at hp, List.Sublist.refl _⟩
    · by_cases ep : p = specPtr ct
      · subst ep; rw [updKSc_same] at hp; cases hp
      · exact ⟨y, k, by rwa [updKSc_other _ ep] at hp, fun r => ⟨r, id⟩⟩
    · by_cases ep : p = specPtr ct
      · subst ep; rw [updKSc_same] at hp; cases hp
      · exact ⟨y, by rwa [updKSc_other _ ep] at hp, id⟩
  have kb : L.ksb s_vm = L.ksb s := L.ksb_wr _ _ _
  have osk := J.osKeep_stepA hstepW
  have capE : ∀ y ∈ OS, capA st s_vm y = capA st s y := fun y hy => osk.capA hy
  have hal_st : Aligned (stA ct) := by rw [stA_eq]; exact aligned_wa (by unfold Aligned; have := hta.align; omega) 3328#u64 (by decide)
  have hTcbOff : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (u ≠ ct ∨ K ≠ 3328#u64) → L.mem s_vm (wa u K) = L.mem s (wa u K) := fun u hu K hK1 hK8 hne => by
    refine mem_wr_neA hal_st (field_aligned (J.sr.core.tcbs u hu) hK1 hK8) (fun e => ?_)
    rw [stA_eq] at e
    exact field_ne hta (J.iplaced.e.tcb u hu) (by decide) hK1 (fun eu ev => by
      rcases hne with h | h
      · exact h eu.symm
      · exact h (UScalar.eq_of_val_eq ev.symm)) e
  have hNonTcb : ∀ p k, H p = some k → k ≠ .tcb → (∀ z, k ≠ .other z) →
      ∀ b, Aligned b → p.val ≤ b.val → b.val < p.val + 2 ^ k.bits → L.mem s_vm b = L.mem s b := fun p k hp hkT _ b hb h1 h2 => by
    refine mem_wr_neA hal_st hb (fun e => ?_)
    have hne : p ≠ ct := fun h => by rw [h, htH] at hp; cases hp; exact hkT rfl
    have hd := J.sys.ent.heap.disj p k ct .tcb hp htH hne
    have hv1 : (stA ct).val = ct.val + 3328 := by
      have h3328 : (3328#u64 : U64).val = 3328 := rfl
      rw [stA_eq, wa_valm, h3328]; exact Nat.mod_eq_of_lt (by have := hta.fits; omega)
    have := congrArg UScalar.val e; rw [hv1] at this
    change p.val + 2 ^ k.bits ≤ ct.val ∨ ct.val + 4096 ≤ p.val at hd; omega
  have hvsT : VsTyR st (L.ksb s_vm) (PoolSet st Pp s_vm) ∅ Tb Lv s_vm := by
    have hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s_vm b = L.mem s b := fun b hb => by
      refine hstepW.mem_eq (J.vsOk.al b hb) ?_
      by_cases ha : AsW (L.ksb s) b
      · obtain ⟨o, o1, o2, -, e⟩ := ha
        have ev : b.val = (L.ksb s).val + o.val := by rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by have := J.sys.ent.ksw; omega)
        exact J.asid_offStepA (by omega) (by omega)
      · exact J.vsr_offStepA J.vsOk hb ha
    exact (utVsPt_keepA J.sys.ent.vs kb hvs).1
  have ent' : EntryInvA3 st H Z.Cs OS U Ac Pp Tb Lv s_vm :=
    ppEntA3 J.sys.ent ⟨⟨Z.Q, Z.R, sq'⟩, hB1, hX1, hS1, hSg1⟩ kb hvsT
  have poolOff' : PoolOff st H Z.Cs OS s_vm := by
    refine poolOff_keepTableA (Z := Z) J.poolOff kb fun i => ?_
    have hv := AtOff.v i
    have ev : (wa (L.ksb s) (AtOff i)).val = (L.ksb s).val + (AtOff i).val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by have := J.sys.ent.ksw; omega)
    exact hstepW.mem_eq (by have := J.j.1.ksbAl; show _ % 8 = 0; omega) (J.asid_offStepA (by omega) (by omega))
  obtain ⟨ep', ntfn', reply', bufCover', idleNoFault', mcp', yieldRel'⟩ :=
    set_thread_state_running_vm_ipcA J hct hk hRunC hv hal_st hta hTcbOff hNonTcb
  have sinv' := set_thread_state_running_vm_sinvA J.sinv hk hrun
  have sidle' := set_thread_state_running_vm_sidleA J.sidle hk hrun
  have hSV' := set_thread_state_running_vm_svA J.schedValid hk
  obtain ⟨hrunVcpu', blkQ'⟩ := set_thread_state_running_vm_rvA J hk hal_st hTcbOff
  have wv_vm : WritesIn st s s_vm (VW st H.tcbs Z.Cs Z.V {b | b ∈ Ub ∧ FrBw H OS b ∧ FrCw st OS s b} (L.ksb s) (· = ct)) :=
    (writesIn_wr hal_st).mono fun _ e => by subst e; exact Or.inr (Or.inr (Or.inl ⟨ct, htH, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩))
  have hi_vm : L.idleW s_vm = L.idleW s := by
    unfold LawfulStore.idleW
    have h8 : layout.node.IDLE_THREAD.val = 8 := by unfold layout.node.IDLE_THREAD; rfl
    have hna8 := nodeAt_val (J.sq.nodes _ J.sr.sch.cpuCs) (by rw [h8]; decide)
    have hal := nodeAt_aligned (J.sq.nodes _ J.sr.sch.cpuCs) (by rw [h8]; decide) (by rw [h8])
    rw [L.cpu_wr, nodeAt_of_ksb kb]
    exact mem_wr_neA hal_st hal (fun e => by
      have hd := (J.sq.nodes _ J.sr.sch.cpuCs).disj ct htH
      have h3328 : (3328#u64 : U64).val = 3328 := rfl
      have hv1 : (stA ct).val = ct.val + 3328 := by rw [stA_eq, wa_valm, h3328]; exact Nat.mod_eq_of_lt (by have := hta.fits; omega)
      have hv := congrArg UScalar.val e; rw [hv1, hna8, h8] at hv; unfold LawfulStore.nodeBase at hd hv; omega)
  have hCw_vm : ∀ y, y = ct → L.mem s (stA y) ≠ sched.TS_BLOCKED_ON_REPLY ∧ L.mem s (stA y) ≠ sched.TS_INACTIVE := fun y hy => by
    subst y
    refine ⟨hnr, fun hi => ?_⟩
    rcases hRunC with h | h | h
    · rw [h] at hi; have hv' := congrArg UScalar.val hi; simp [sched.TS_RUNNING, sched.TS_INACTIVE] at hv'
    · rw [h] at hi; have hv' := congrArg UScalar.val hi; simp [sched.TS_RESTART, sched.TS_INACTIVE] at hv'
    · rw [h] at hi; have hv' := congrArg UScalar.val hi; simp [sched.TS_RUNNING_VM, sched.TS_INACTIVE] at hv'
  obtain ⟨sysl_vm, symL_vm⟩ := sysL_symL_of_vwA J W wv_vm hi_vm hCw_vm
  have j5' : J5A st Z H OS s_vm σ_vm m := by
    have hTr := J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
    refine ⟨⟨MdbInvA.keepO hTr.lk hTr.tree J.j5.1.1 osk, IrqRunA.keepO hTr.lk J.j5.1.2.1 osk,
      HandlersActiveA.keepO hTr.lk J.j5.1.2.2 osk kb fun i hi => ?_⟩, J.j5.2.1,
      fun y hy hn => by rw [capE y hy]; exact J.j5.2.2 y hy hn⟩
    have hv := irqWordA_val J.sr.ksFit hi
    have hal_i : Aligned (irqWordA (L.ksb s) i) := by have := J.j.1.ksbAl; show _ % 8 = 0; omega
    exact hstepW.mem_eq hal_i (J.irq_offStepA hi)
  have j7' : J7A st (J7R2A st ar nA) Z H OS s_vm σ_vm m :=
    J7PpKA.keep (st := st) Z H OS s s_vm σ σ_vm m J.j7 kb osk
      (fun Pt Ub vr b hb => hstepW.mem_eq (vr.al b hb) (by
        by_cases ha : AsW (L.ksb s) b
        · obtain ⟨o, o1, o2, -, e⟩ := ha
          have ev : b.val = (L.ksb s).val + o.val := by rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by have := J.sys.ent.ksw; omega)
          exact J.asid_offStepA (by omega) (by omega)
        · exact J.vsr_offStepA vr hb ha))
  have J_vm : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s_vm a σ_vm m :=
    JStage3A.of_schedWr (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) J
      hstepW hSpecS hSSz hQk rfl J.j.1.ar (fun _ _ => rfl)
      (fun u hu y hy => by
        by_cases eu : u = ct
        · subst eu; rw [updKSc_same] at hy; cases hy; exact J.bufAl u hu x hk
        · rw [updKSc_other _ (fun e => eu (specPtr_inj e))] at hy; exact J.bufAl u hu y hy)
      ⟨ent', sysl_vm⟩ sq' poolOff' sr'
      (fun p y k hp => J.scCov p y k (by
        by_cases e : p = specPtr ct
        · rw [e, updKSc_same] at hp; cases hp
        · rwa [updKSc_other _ e] at hp))
      ep' ntfn' reply' bufCover' idleNoFault' mcp' yieldRel' sinv' sidle' hrunVcpu' blkQ' symL_vm hSV' j5' j7'
  exact ⟨hsts_vm, J_vm, hNoSw, J_vm.vcpuRec6A, osk⟩

set_option maxHeartbeats 1200000 in
/-- Steps 3–4 of `decode_run`: write `vc.RUN_CALLER := ct`, `vc.RUN_OFFSET := a0`,
`vc.RUN_OUT_MASK := a2`, `ct.RUN_VCPU := vc`, `set_stage2_root`, and `sched.set_thread_state ... TS_RUNNING_VM`,
using write commutation (`set_thread_state_running_vm_stage3A` + `JStage3A.of_vcpuStepA (regWr := true)`). -/
theorem vcpu_enter_run_vm_stage3A {ar : machine.Arch A} {nA : U64} {Ub : Set U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u) (R6 : VcpuRec6A st Z H OS Bf s σ)
    (hS2R : VcpuStage2RootA st ar AR) (hVcP : VcPlacedA Z OS Ub (L.ksb s))
    {vc ct v_tcb a0 a2 : U64}
    (hvc : vc ∈ Z.V) (hct : ct ∈ Z.T) (hvt : v_tcb ∈ Z.T)
    (hrc0 : L.mem s (wa vc 24#u64) = 0#u64)
    (htv0 : L.mem s (wa ct 3664#u64) = 0#u64)
    (hrv0 : L.mem s (runVcpuA ct) = 0#u64)
    (hout_ok : a2.bv &&& ~~~smAll = 0)
    (hvc_live : ¬ DeadA st OS .vcpu s vc)
    (hsc : L.mem s (scA ct) ≠ 0#u64) (hrm : L.rmax s (L.mem s (scA ct)) ≠ 0#u64)
    (hiq : (L.mem s (inqA ct) &&& sched.Q_RELEASE) = 0#u64)
    (hNotRel : specPtr ct ∉ σ.releaseQueue)
    {v0 : Fl4SpecA64.Vcpu} {x0 : Fl4SpecA64.Tcb}
    (hkv0 : σ.kheap (specPtr vc) = some (.archObj (.vcpu v0)))
    (hkt0 : σ.kheap (specPtr ct) = some (.tcb x0))
    (hrun0 : runnable x0.tcbState = true) :
    (do
      let i22 ← lift (wa vc vcpu.RUN_CALLER)
      let s5 ← st.write s i22 ct
      let i23 ← lift (wa vc vcpu.RUN_OFFSET)
      let s6 ← st.write s5 i23 a0
      let i24 ← lift (wa vc vcpu.RUN_OUT_MASK)
      let s7 ← st.write s6 i24 a2
      let i25 ← layout.tcb.RUN_VCPU
      let i26 ← lift (wa ct i25)
      let s8 ← st.write s7 i26 vc
      let (s9, a4) ← vspace.set_stage2_root st ar s8 a v_tcb
      let s10 ← sched.set_thread_state st s9 ct sched.TS_RUNNING_VM
      ok (s10, a4)) ⦃ res =>
      ∃ (σ' : Fl4SpecA64.State Unit),
        (do fl4VcpuExtUpdate (Z := Unit) (specPtr vc) fun e =>
              { e with runCaller := some (specPtr ct), runOffset := a0.bv, runOutMask := a2.bv }
            setRunVcpu (specPtr ct) (some (specPtr vc))
            setThreadState (specPtr ct) (.ext .runningVM)) σ = ({((), σ')}, False) ∧
        (do fl4VcpuExtUpdate (Z := Unit) (specPtr vc) fun e =>
              { e with runCaller := some (specPtr ct), runOffset := a0.bv, runOutMask := a2.bv }
            setRunVcpu (specPtr ct) (some (specPtr vc))
            setThreadState (specPtr ct) (.ext .runningVM)) (updKSc σ (specPtr ct) (.tcb { x0 with tcbState := .restart })) = ({((), σ')}, False) ∧
        JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) res.1 res.2 σ' m ∧
        (∀ u, σ'.schedulerAction ≠ .switchThread u) ∧
        VcpuRec6A st Z H OS Bf res.1 σ' ∧
        OSKeep st OS s res.1 ∧
        L.ksb res.1 = L.ksb s ∧
        L.mem res.1 (stA ct) = sched.TS_RUNNING_VM ∧
        L.mem res.1 (runVcpuA ct) = vc ⦄ := by
  have hta := J.iplaced.e.tcb ct hct
  have hal_t : Aligned ct := by unfold Aligned; have := hta.align; omega
  have hal_24 : Aligned (wa vc 24#u64) := aligned_wa (hVcP.vc_al hvc) 24#u64 (by decide)
  have hal_32 : Aligned (wa vc 32#u64) := aligned_wa (hVcP.vc_al hvc) 32#u64 (by decide)
  have hal_40 : Aligned (wa vc 40#u64) := aligned_wa (hVcP.vc_al hvc) 40#u64 (by decide)
  have hal_rv : Aligned (runVcpuA ct) := by unfold runVcpuA; exact aligned_wa hal_t 3672#u64 (by decide)
  have hal_st : Aligned (stA ct) := by rw [stA_eq]; exact aligned_wa hal_t 3328#u64 (by decide)
  have hrc_off : vcpu.RUN_CALLER = 24#u64 := by unfold vcpu.RUN_CALLER; rfl
  have hro_off : vcpu.RUN_OFFSET = 32#u64 := by unfold vcpu.RUN_OFFSET; rfl
  have hrm_off : vcpu.RUN_OUT_MASK = 40#u64 := by unfold vcpu.RUN_OUT_MASK; rfl
  have hrv_off : layout.tcb.RUN_VCPU = ok 3672#u64 := layout_tcb_run_vcpu_eqA
  rw [hrc_off, lift_okR, bind_ok, L.write_eq, bind_ok,
      hro_off, lift_okR, bind_ok, L.write_eq, bind_ok,
      hrm_off, lift_okR, bind_ok, L.write_eq, bind_ok,
      hrv_off, bind_ok, lift_okR, bind_ok, L.write_eq, bind_ok]
  set s5 := L.wr s (wa vc 24#u64) ct
  set s6 := L.wr s5 (wa vc 32#u64) a0
  set s7 := L.wr s6 (wa vc 40#u64) a2
  set s8 := L.wr s7 (wa ct 3672#u64) vc
  obtain ⟨⟨s9, a4⟩, hs2_eq, hs9_eq, hAR'⟩ := spec_ex_fd (hS2R.set_stage2_root s8 a Z.hw v_tcb J.j.1.ar)
  dsimp only at hs9_eq hAR'; subst hs9_eq
  rw [hs2_eq, do_ok_prod]
  -- Evaluate `sched.set_thread_state st s8 ct TS_RUNNING_VM = ok (L.wr s8 (stA ct) TS_RUNNING_VM)`
  have hscC : L.mem s (scA ct) ∈ Z.C := J.sr.rest.scMem ct hct hsc
  have hscH : ∃ z, H (L.mem s (scA ct)) = some (.sc z) := by change L.mem s (scA ct) ∈ H.scs; exact J.scs ▸ hscC
  obtain ⟨zsc, hzsc⟩ := hscH
  have hma_al : Aligned (maxA (L.mem s (scA ct))) := by
    have hmin := J.sys.ent.heap.scmin _ zsc hzsc
    have hal := J.sys.ent.heap.align _ (.sc zsc) hzsc
    have h8 : 8 ∣ 2 ^ zsc := Nat.pow_dvd_pow 2 (by omega : 3 ≤ zsc)
    have hc8 : (L.mem s (scA ct)).val % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans h8 (Nat.dvd_iff_mod_eq_zero.mpr hal))
    unfold maxA; exact aligned_wa hc8 _ (by unfold layout.sc.REFILL_MAX; decide)
  have htH : ct ∈ H.tcbs := J.tcbs ▸ hct
  have hst_ne_ma : stA ct ≠ maxA (L.mem s (scA ct)) := fun e => by
    have htH' : H ct = some .tcb := htH
    have hne : ct ≠ L.mem s (scA ct) := fun h => by rw [h, hzsc] at htH'; cases htH'
    have hd := J.sys.ent.heap.disj ct .tcb _ (.sc zsc) htH' hzsc hne
    have hft := hta.fits; have hfs := J.sys.ent.heap.fits _ (.sc zsc) hzsc
    have hmin := J.sys.ent.heap.scmin _ zsc hzsc
    have hpow : 128 ≤ 2 ^ zsc := by have : 2 ^ 7 ≤ 2 ^ zsc := Nat.pow_le_pow_right (by omega) hmin; simpa using this
    have h3328 : (3328#u64 : U64).val = 3328 := rfl
    have h72 : layout.sc.REFILL_MAX.val = 72 := by unfold layout.sc.REFILL_MAX; rfl
    have hv1 : (stA ct).val = ct.val + 3328 := by rw [stA_eq, wa_valm, h3328]; exact Nat.mod_eq_of_lt (by omega)
    have hv2 : (maxA (L.mem s (scA ct))).val = (L.mem s (scA ct)).val + 72 := by
      change (L.mem s (scA ct)).val + 2 ^ zsc ≤ 2 ^ 64 at hfs
      unfold maxA; rw [wa_valm, h72]; exact Nat.mod_eq_of_lt (by omega)
    have hev := congrArg UScalar.val e; rw [hv1, hv2] at hev
    change ct.val + 4096 ≤ (L.mem s (scA ct)).val ∨ (L.mem s (scA ct)).val + 2 ^ zsc ≤ ct.val at hd; omega
  have hmem8 : ∀ q, Aligned q → q ≠ wa vc 24#u64 → q ≠ wa vc 32#u64 → q ≠ wa vc 40#u64 → q ≠ wa ct 3672#u64 →
      L.mem s8 q = L.mem s q := fun q hq h1 h2 h3 h4 => by
    simp only [s8, s7, s6, s5]
    have hal_rv' : Aligned (wa ct 3672#u64) := hal_rv
    rw [mem_wr_neA hal_rv' hq h4.symm, mem_wr_neA hal_40 hq h3.symm, mem_wr_neA hal_32 hq h2.symm, mem_wr_neA hal_24 hq h1.symm]
  have hsc8 : L.mem s8 (scA ct) = L.mem s (scA ct) := by
    rw [scA_eq]; exact hmem8 _ (aligned_wa hal_t 3464#u64 (by decide))
      (hVcP.disj_tcb vc hvc ct hct 24#u64 3464#u64 (by decide) (by decide)).symm
      (hVcP.disj_tcb vc hvc ct hct 32#u64 3464#u64 (by decide) (by decide)).symm
      (hVcP.disj_tcb vc hvc ct hct 40#u64 3464#u64 (by decide) (by decide)).symm
      (field_ne hta hta (by decide) (by decide) (fun _ => by decide))
  have hiq8 : L.mem s8 (inqA ct) = L.mem s (inqA ct) := by
    rw [inqA_eq]; exact hmem8 _ (aligned_wa hal_t 3592#u64 (by decide))
      (hVcP.disj_tcb vc hvc ct hct 24#u64 3592#u64 (by decide) (by decide)).symm
      (hVcP.disj_tcb vc hvc ct hct 32#u64 3592#u64 (by decide) (by decide)).symm
      (hVcP.disj_tcb vc hvc ct hct 40#u64 3592#u64 (by decide) (by decide)).symm
      (field_ne hta hta (by decide) (by decide) (fun _ => by decide))
  have hma8 : L.mem s8 (maxA (L.mem s (scA ct))) = L.mem s (maxA (L.mem s (scA ct))) := by
    have hdisj_sc : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → wa v o ≠ maxA (L.mem s (scA ct)) := fun v hv o ho e => by
      obtain ⟨_, _, -, arm, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
      have hvH := arm.vh v hv
      have hne : v ≠ L.mem s (scA ct) := fun h => by rw [h, hzsc] at hvH; cases hvH
      have hd := J.sys.ent.heap.disj v (.other 12) _ (.sc zsc) hvH hzsc hne
      have hfv := J.sys.ent.heap.fits v _ hvH; have hfs := J.sys.ent.heap.fits _ (.sc zsc) hzsc
      have hmin := J.sys.ent.heap.scmin _ zsc hzsc
      have hpow : 128 ≤ 2 ^ zsc := by have : 2 ^ 7 ≤ 2 ^ zsc := Nat.pow_le_pow_right (by omega) hmin; simpa using this
      have ev1 : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by change v.val + 4096 ≤ 2 ^ 64 at hfv; omega)
      have ev2 : (maxA (L.mem s (scA ct))).val = (L.mem s (scA ct)).val + 72 := by
        have h72 : layout.sc.REFILL_MAX.val = 72 := by unfold layout.sc.REFILL_MAX; rfl
        change (L.mem s (scA ct)).val + 2 ^ zsc ≤ 2 ^ 64 at hfs
        unfold maxA; rw [wa_valm, h72]; exact Nat.mod_eq_of_lt (by omega)
      have := congrArg UScalar.val e; rw [ev1, ev2] at this
      change v.val + 4096 ≤ (L.mem s (scA ct)).val ∨ (L.mem s (scA ct)).val + 2 ^ zsc ≤ v.val at hd; omega
    have hne_rv : wa ct 3672#u64 ≠ maxA (L.mem s (scA ct)) := fun e => by
      have htH' : H ct = some .tcb := htH
      have hne : ct ≠ L.mem s (scA ct) := fun h => by rw [h, hzsc] at htH'; cases htH'
      have hd := J.sys.ent.heap.disj ct .tcb _ (.sc zsc) htH' hzsc hne
      have hft := hta.fits; have hfs := J.sys.ent.heap.fits _ (.sc zsc) hzsc
      have hmin := J.sys.ent.heap.scmin _ zsc hzsc
      have hpow : 128 ≤ 2 ^ zsc := by have : 2 ^ 7 ≤ 2 ^ zsc := Nat.pow_le_pow_right (by omega) hmin; simpa using this
      have ev1 : (wa ct 3672#u64).val = ct.val + 3672 := by
        have h3672 : (3672#u64 : U64).val = 3672 := rfl
        rw [wa_valm, h3672]; exact Nat.mod_eq_of_lt (by omega)
      have ev2 : (maxA (L.mem s (scA ct))).val = (L.mem s (scA ct)).val + 72 := by
        have h72 : layout.sc.REFILL_MAX.val = 72 := by unfold layout.sc.REFILL_MAX; rfl
        change (L.mem s (scA ct)).val + 2 ^ zsc ≤ 2 ^ 64 at hfs
        unfold maxA; rw [wa_valm, h72]; exact Nat.mod_eq_of_lt (by omega)
      have := congrArg UScalar.val e; rw [ev1, ev2] at this
      change ct.val + 4096 ≤ (L.mem s (scA ct)).val ∨ (L.mem s (scA ct)).val + 2 ^ zsc ≤ ct.val at hd; omega
    exact hmem8 _ hma_al (hdisj_sc vc hvc 24#u64 (by decide)).symm (hdisj_sc vc hvc 32#u64 (by decide)).symm
      (hdisj_sc vc hvc 40#u64 (by decide)).symm hne_rv.symm
  have hsts_eq : sched.set_thread_state st s8 ct sched.TS_RUNNING_VM = ok (L.wr s8 (stA ct) sched.TS_RUNNING_VM) :=
    set_thread_state_vm_wrA hta (hsc8 ▸ hsc) (by show L.mem s8 (maxA (L.mem s8 (scA ct))) ≠ 0#u64; rw [hsc8, hma8]; exact hrm)
      (hiq8 ▸ hiq) (by rw [hsc8]; exact hma_al) (by rw [hsc8]; exact hst_ne_ma)
  rw [hsts_eq, bind_ok, WP.spec_ok]
  set s10 := L.wr s8 (stA ct) sched.TS_RUNNING_VM
  -- Commutation: first `s → s_vm` (`set_thread_state_running_vm_stage3A`), then `s_vm → s10` (`JStage3A.of_vcpuStepA (regWr := true)`)!
  obtain ⟨-, J_vm, hNoSw_vm, R6_vm, osk_vm⟩ :=
    set_thread_state_running_vm_stage3A J hNoSw R6 hct hkt0 hrun0 hsc hrm hiq hNotRel
  set s_vm := L.wr s (stA ct) sched.TS_RUNNING_VM
  set σ_vm := updKSc σ (specPtr ct) (.tcb { x0 with tcbState := .ext .runningVM })
  set v1 : Fl4SpecA64.Vcpu := { v0 with vcpuExt := { v0.vcpuExt with
    runCaller := some (specPtr ct), runOffset := a0.bv, runOutMask := a2.bv } }
  set x1 : Fl4SpecA64.Tcb := { x0 with tcbState := .ext .runningVM, tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } }
  set σ10 := updKSc (updKSc σ (specPtr vc) (.archObj (.vcpu v1))) (specPtr ct) (.tcb x1)
  have hne_vc_ct : specPtr vc ≠ specPtr ct := fun e => by rw [e, hkt0] at hkv0; cases hkv0
  have hσ10_eq : σ10 = updKSc (updKSc σ_vm (specPtr vc) (.archObj (.vcpu v1))) (specPtr ct) (.tcb x1) := by
    unfold σ10 σ_vm
    rw [updKSc_commR σ hne_vc_ct.symm, updKSc_idemR]
  have hw_vm_10 : WritesIn st s_vm s10 (VcpuWrFootA st true Z OS s_vm) := by
    refine ⟨by simp [s10, s8, s7, s6, s5, s_vm, L.ksb_wr],
            by simp [s10, s8, s7, s6, s5, s_vm, L.cpu_wr], fun q hqa hnf => ?_⟩
    by_cases hq_st : q = stA ct
    · subst hq_st; rw [L.mem_wr_same hal_st, L.mem_wr_same hal_st]
    · rw [mem_wr_neA hal_st hqa (Ne.symm hq_st), mem_wr_neA hal_st hqa (Ne.symm hq_st)]
      exact hmem8 q hqa
        (fun e => hnf (e ▸ Or.inl ⟨vc, hvc, 24#u64, by decide, by decide, rfl⟩))
        (fun e => hnf (e ▸ Or.inl ⟨vc, hvc, 32#u64, by decide, by decide, rfl⟩))
        (fun e => hnf (e ▸ Or.inl ⟨vc, hvc, 40#u64, by decide, by decide, rfl⟩))
        (fun e => hnf (e ▸ Or.inr (Or.inl ⟨ct, hct, 3672#u64, by decide, Or.inr (Or.inr rfl), rfl⟩)))
  have hHS_vm_10 : VcpuSpecStepA H σ_vm σ10 true := by
    rw [hσ10_eq]
    refine VcpuSpecStepA.ofKey rfl (fun p => ?_) (fun _ h => absurd rfl h)
    by_cases h1 : p = specPtr ct
    · subst h1; exact Or.inr (Or.inl ⟨{ x0 with tcbState := .ext .runningVM }, x1, updKSc_same _ _ _, updKSc_same _ _ _,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hs => by cases hs⟩⟩)
    · by_cases h2 : p = specPtr vc
      · subst h2; exact Or.inr (Or.inr ⟨v0, v1, by rw [updKSc_other _ hne_vc_ct]; exact hkv0,
          by rw [updKSc_other _ hne_vc_ct, updKSc_same], trivial⟩)
      · exact Or.inl (by rw [updKSc_other _ h1, updKSc_other _ h2])
  have osk_10 : OSKeep st OS s_vm s10 := osKeep_of_vcpuWrCoreA (J_vm.toVcpuCoreA hNoSw_vm) R6_vm.vcOS R6_vm.frOff hw_vm_10
  have hcapE_10 : ∀ y ∈ OS, capA st s10 y = capA st s_vm y := fun y hy => osk_10.capA hy
  have hct_nz : ct ≠ 0#u64 := fun e => hta.ne0 (congrArg UScalar.val e)
  have hvc_nz : vc ≠ 0#u64 := (hVcP.al vc hvc).1
  have hmem10_st : L.mem s10 (stA ct) = sched.TS_RUNNING_VM := L.mem_wr_same hal_st
  have hmem10_rv : L.mem s10 (runVcpuA ct) = vc := by
    have hne_st_rv : stA ct ≠ runVcpuA ct := by
      rw [stA_eq]; unfold runVcpuA; exact field_ne hta hta (by decide) (by decide) (fun _ => by decide)
    rw [mem_wr_neA hal_st hal_rv hne_st_rv]; unfold runVcpuA; exact L.mem_wr_same hal_rv
  have hmem10_vc : ∀ o : U64, (o = 24#u64 ∨ o = 32#u64 ∨ o = 40#u64) →
      L.mem s10 (wa vc o) = (if o = 24#u64 then ct else if o = 32#u64 then a0 else a2) := fun o ho => by
    have hne_st : stA ct ≠ wa vc o := by
      rw [stA_eq]; exact (hVcP.disj_tcb vc hvc ct hct o 3328#u64 (by rcases ho with rfl | rfl | rfl <;> decide) (by decide)).symm
    have hne_rv : wa ct 3672#u64 ≠ wa vc o :=
      (hVcP.disj_tcb vc hvc ct hct o 3672#u64 (by rcases ho with rfl | rfl | rfl <;> decide) (by decide)).symm
    have hal_rv' : Aligned (wa ct 3672#u64) := hal_rv
    rcases ho with rfl | rfl | rfl
    · rw [mem_wr_neA hal_st hal_24 hne_st, mem_wr_neA hal_rv' hal_24 hne_rv,
          mem_wr_neA hal_40 hal_24 (hVcP.same_vcpu_ne hvc (by decide) (by decide) (by decide)),
          mem_wr_neA hal_32 hal_24 (hVcP.same_vcpu_ne hvc (by decide) (by decide) (by decide)), L.mem_wr_same hal_24]; rfl
    · rw [mem_wr_neA hal_st hal_32 hne_st, mem_wr_neA hal_rv' hal_32 hne_rv,
          mem_wr_neA hal_40 hal_32 (hVcP.same_vcpu_ne hvc (by decide) (by decide) (by decide)), L.mem_wr_same hal_32]; rfl
    · rw [mem_wr_neA hal_st hal_40 hne_st, mem_wr_neA hal_rv' hal_40 hne_rv, L.mem_wr_same hal_40]; rfl
  have hmem10_other : ∀ q, Aligned q → q ≠ wa vc 24#u64 → q ≠ wa vc 32#u64 → q ≠ wa vc 40#u64 → q ≠ runVcpuA ct →
      L.mem s10 q = L.mem s_vm q := fun q hq h1 h2 h3 h4 => by
    by_cases hst : q = stA ct
    · subst hst; rw [L.mem_wr_same hal_st, L.mem_wr_same hal_st]
    · rw [mem_wr_neA hal_st hq (Ne.symm hst), mem_wr_neA hal_st hq (Ne.symm hst)]
      exact hmem8 q hq h1 h2 h3 h4
  have hcore10 : VcpuCoreA (L := L) Z s10 σ10 := by
    rw [hσ10_eq]
    refine ⟨fun v hv => ?_, fun p x hkp => ?_, fun t ht => ?_, fun y hy => ?_⟩
    · obtain ⟨xv, hkv, hxt, hxr⟩ := J_vm.j.2.1.obj v hv
      have h0_eq : L.mem s10 v = L.mem s_vm v := hmem10_other v (hVcP.vc_al hv)
        (by by_cases h : v = vc
            · subst h; simpa [wa_zeroR] using hVcP.same_vcpu_ne hv (o₁ := 0#u64) (o₂ := 24#u64) (by decide) (by decide) (by decide)
            · simpa [wa_zeroR] using hVcP.disj_vcpu hv hvc h (ov₁ := 0#u64) (ov₂ := 24#u64) (by decide) (by decide))
        (by by_cases h : v = vc
            · subst h; simpa [wa_zeroR] using hVcP.same_vcpu_ne hv (o₁ := 0#u64) (o₂ := 32#u64) (by decide) (by decide) (by decide)
            · simpa [wa_zeroR] using hVcP.disj_vcpu hv hvc h (ov₁ := 0#u64) (ov₂ := 32#u64) (by decide) (by decide))
        (by by_cases h : v = vc
            · subst h; simpa [wa_zeroR] using hVcP.same_vcpu_ne hv (o₁ := 0#u64) (o₂ := 40#u64) (by decide) (by decide) (by decide)
            · simpa [wa_zeroR] using hVcP.disj_vcpu hv hvc h (ov₁ := 0#u64) (ov₂ := 40#u64) (by decide) (by decide))
        (by unfold runVcpuA; simpa [wa_zeroR] using hVcP.disj_tcb v hv ct hct 0#u64 3672#u64 (by decide) (by decide))
      by_cases hvv : v = vc
      · subst hvv
        rw [updKSc_other _ hne_vc_ct] at hkv; rw [hkv0] at hkv; cases hkv
        refine ⟨v1, by rw [updKSc_other _ hne_vc_ct, updKSc_same], by rw [h0_eq]; exact hxt, ?_⟩
        rw [hmem10_vc 24#u64 (Or.inl rfl)]; simp [v1, optRefA, hct_nz]
      · have hne_s : specPtr v ≠ specPtr vc := fun e => hvv (specPtr_inj e)
        have hne_c : specPtr v ≠ specPtr ct := fun e => by rw [e, updKSc_same] at hkv; cases hkv
        refine ⟨xv, by rw [updKSc_other _ hne_c, updKSc_other _ hne_s]; exact hkv, by rw [h0_eq]; exact hxt, ?_⟩
        rw [hmem10_other (wa v 24#u64) (aligned_wa (hVcP.vc_al hv) 24#u64 (by decide))
          (hVcP.disj_vcpu hv hvc hvv (by decide) (by decide))
          (hVcP.disj_vcpu hv hvc hvv (by decide) (by decide))
          (hVcP.disj_vcpu hv hvc hvv (by decide) (by decide))
          (by unfold runVcpuA; exact hVcP.disj_tcb v hv ct hct 24#u64 3672#u64 (by decide) (by decide))]
        exact hxr
    · by_cases h1 : p = specPtr ct
      · subst h1; rw [updKSc_same] at hkp; cases hkp
      · rw [updKSc_other _ h1] at hkp
        by_cases h2 : p = specPtr vc
        · subst h2; exact ⟨vc, hvc, rfl⟩
        · rw [updKSc_other _ h2] at hkp; exact J_vm.j.2.1.back p x hkp
    · obtain ⟨xt, hkt, htv, htr⟩ := J_vm.j.2.1.tcb t ht
      have ht3664 : L.mem s10 (wa t 3664#u64) = L.mem s_vm (wa t 3664#u64) :=
        hmem10_other _ (aligned_wa (hVcP.al_t t ht) 3664#u64 (by decide))
          (hVcP.disj_tcb vc hvc t ht 24#u64 3664#u64 (by decide) (by decide)).symm
          (hVcP.disj_tcb vc hvc t ht 32#u64 3664#u64 (by decide) (by decide)).symm
          (hVcP.disj_tcb vc hvc t ht 40#u64 3664#u64 (by decide) (by decide)).symm
          (by unfold runVcpuA; exact field_ne (J.iplaced.e.tcb t ht) hta (by decide) (by decide) (fun _ => by decide))
      by_cases htt : t = ct
      · subst htt; rw [updKSc_same] at hkt; cases hkt
        refine ⟨x1, updKSc_same _ _ _, by rw [ht3664]; exact htv, ?_⟩
        rw [hmem10_rv]; simp [x1, optRefA, hvc_nz]
      · have hne_c : specPtr t ≠ specPtr ct := fun e => htt (specPtr_inj e)
        have hne_v : specPtr t ≠ specPtr vc := fun e => by rw [e, updKSc_other _ hne_vc_ct, hkv0] at hkt; cases hkt
        refine ⟨xt, by rw [updKSc_other _ hne_c, updKSc_other _ hne_v]; exact hkt, by rw [ht3664]; exact htv, ?_⟩
        rw [hmem10_other (runVcpuA t) (by unfold runVcpuA; exact aligned_wa (hVcP.al_t t ht) 3672#u64 (by decide))
          (by unfold runVcpuA; exact (hVcP.disj_tcb vc hvc t ht 24#u64 3672#u64 (by decide) (by decide)).symm)
          (by unfold runVcpuA; exact (hVcP.disj_tcb vc hvc t ht 32#u64 3672#u64 (by decide) (by decide)).symm)
          (by unfold runVcpuA; exact (hVcP.disj_tcb vc hvc t ht 40#u64 3672#u64 (by decide) (by decide)).symm)
          (by unfold runVcpuA; exact field_ne (J.iplaced.e.tcb t ht) hta (by decide) (by decide) (fun e _ => htt e))]
        exact htr
    · rw [capAtA_eq, hcapE_10 y (J_vm.j5.2.1 y hy), ← capAtA_eq]; exact J_vm.j.2.1.cap y hy
  have hvcRun10 : VcRunA st Z.T Z.V s10 := by
    refine ⟨fun t ht => ?_, fun v hv => ?_, fun v hv => ?_, fun t ht => ?_, fun t ht hnz => ?_⟩
    · rw [hmem10_other _ (aligned_wa (hVcP.al_t t ht) 3664#u64 (by decide))
        (hVcP.disj_tcb vc hvc t ht 24#u64 3664#u64 (by decide) (by decide)).symm
        (hVcP.disj_tcb vc hvc t ht 32#u64 3664#u64 (by decide) (by decide)).symm
        (hVcP.disj_tcb vc hvc t ht 40#u64 3664#u64 (by decide) (by decide)).symm
        (by unfold runVcpuA; exact field_ne (J.iplaced.e.tcb t ht) hta (by decide) (by decide) (fun _ => by decide))]
      exact J_vm.vcRun.tcb t ht
    · by_cases hvv : v = vc
      · subst hvv; rw [hmem10_vc 24#u64 (Or.inl rfl)]; exact Or.inr hct
      · rw [hmem10_other _ (aligned_wa (hVcP.vc_al hv) 24#u64 (by decide))
          (hVcP.disj_vcpu hv hvc hvv (by decide) (by decide))
          (hVcP.disj_vcpu hv hvc hvv (by decide) (by decide))
          (hVcP.disj_vcpu hv hvc hvv (by decide) (by decide))
          (by unfold runVcpuA; exact hVcP.disj_tcb v hv ct hct 24#u64 3672#u64 (by decide) (by decide))]
        exact J_vm.vcRun.vcpu v hv
    · rw [hmem10_other v (hVcP.vc_al hv)
        (by by_cases h : v = vc
            · subst h; simpa [wa_zeroR] using hVcP.same_vcpu_ne hv (o₁ := 0#u64) (o₂ := 24#u64) (by decide) (by decide) (by decide)
            · simpa [wa_zeroR] using hVcP.disj_vcpu hv hvc h (ov₁ := 0#u64) (ov₂ := 24#u64) (by decide) (by decide))
        (by by_cases h : v = vc
            · subst h; simpa [wa_zeroR] using hVcP.same_vcpu_ne hv (o₁ := 0#u64) (o₂ := 32#u64) (by decide) (by decide) (by decide)
            · simpa [wa_zeroR] using hVcP.disj_vcpu hv hvc h (ov₁ := 0#u64) (ov₂ := 32#u64) (by decide) (by decide))
        (by by_cases h : v = vc
            · subst h; simpa [wa_zeroR] using hVcP.same_vcpu_ne hv (o₁ := 0#u64) (o₂ := 40#u64) (by decide) (by decide) (by decide)
            · simpa [wa_zeroR] using hVcP.disj_vcpu hv hvc h (ov₁ := 0#u64) (ov₂ := 40#u64) (by decide) (by decide))
        (by unfold runVcpuA; simpa [wa_zeroR] using hVcP.disj_tcb v hv ct hct 0#u64 3672#u64 (by decide) (by decide))]
      exact J_vm.vcRun.vtcb v hv
    · by_cases htt : t = ct
      · subst htt; rw [hmem10_rv]; exact Or.inr hvc
      · rw [hmem10_other (runVcpuA t) (by unfold runVcpuA; exact aligned_wa (hVcP.al_t t ht) 3672#u64 (by decide))
          (by unfold runVcpuA; exact (hVcP.disj_tcb vc hvc t ht 24#u64 3672#u64 (by decide) (by decide)).symm)
          (by unfold runVcpuA; exact (hVcP.disj_tcb vc hvc t ht 32#u64 3672#u64 (by decide) (by decide)).symm)
          (by unfold runVcpuA; exact (hVcP.disj_tcb vc hvc t ht 40#u64 3672#u64 (by decide) (by decide)).symm)
          (by unfold runVcpuA; exact field_ne (J.iplaced.e.tcb t ht) hta (by decide) (by decide) (fun e _ => htt e))]
        exact J_vm.vcRun.run t ht
    · have ht3664 : L.mem s10 (wa t 3664#u64) = L.mem s_vm (wa t 3664#u64) :=
        hmem10_other _ (aligned_wa (hVcP.al_t t ht) 3664#u64 (by decide))
          (hVcP.disj_tcb vc hvc t ht 24#u64 3664#u64 (by decide) (by decide)).symm
          (hVcP.disj_tcb vc hvc t ht 32#u64 3664#u64 (by decide) (by decide)).symm
          (hVcP.disj_tcb vc hvc t ht 40#u64 3664#u64 (by decide) (by decide)).symm
          (by unfold runVcpuA; exact field_ne (J.iplaced.e.tcb t ht) hta (by decide) (by decide) (fun _ => by decide))
      rw [ht3664] at hnz
      by_cases htt : t = ct
      · subst t
        have h3664_s : L.mem s_vm (wa ct 3664#u64) = L.mem s (wa ct 3664#u64) :=
          mem_wr_neA hal_st (aligned_wa hal_t 3664#u64 (by decide)) (by rw [stA_eq]; exact field_ne hta hta (by decide) (by decide) (fun _ => by decide))
        exact absurd (h3664_s.trans htv0) hnz
      · rw [hmem10_other (runVcpuA t) (by unfold runVcpuA; exact aligned_wa (hVcP.al_t t ht) 3672#u64 (by decide))
          (by unfold runVcpuA; exact (hVcP.disj_tcb vc hvc t ht 24#u64 3672#u64 (by decide) (by decide)).symm)
          (by unfold runVcpuA; exact (hVcP.disj_tcb vc hvc t ht 32#u64 3672#u64 (by decide) (by decide)).symm)
          (by unfold runVcpuA; exact (hVcP.disj_tcb vc hvc t ht 40#u64 3672#u64 (by decide) (by decide)).symm)
          (by unfold runVcpuA; exact field_ne (J.iplaced.e.tcb t ht) hta (by decide) (by decide) (fun e _ => htt e))]
        exact J_vm.vcRun.disj t ht hnz
  have hrunVcpu10 : RunVcpuInv st Z.T s10 := fun t ht hne => by
    by_cases htt : t = ct
    · subst htt; exact hmem10_st
    · rw [hmem10_other (runVcpuA t) (by unfold runVcpuA; exact aligned_wa (hVcP.al_t t ht) 3672#u64 (by decide))
        (by unfold runVcpuA; exact (hVcP.disj_tcb vc hvc t ht 24#u64 3672#u64 (by decide) (by decide)).symm)
        (by unfold runVcpuA; exact (hVcP.disj_tcb vc hvc t ht 32#u64 3672#u64 (by decide) (by decide)).symm)
        (by unfold runVcpuA; exact (hVcP.disj_tcb vc hvc t ht 40#u64 3672#u64 (by decide) (by decide)).symm)
        (by unfold runVcpuA; exact field_ne (J.iplaced.e.tcb t ht) hta (by decide) (by decide) (fun e _ => htt e))] at hne
      rw [hmem10_other (stA t) (by rw [stA_eq]; exact aligned_wa (hVcP.al_t t ht) 3328#u64 (by decide))
        (by rw [stA_eq]; exact (hVcP.disj_tcb vc hvc t ht 24#u64 3328#u64 (by decide) (by decide)).symm)
        (by rw [stA_eq]; exact (hVcP.disj_tcb vc hvc t ht 32#u64 3328#u64 (by decide) (by decide)).symm)
        (by rw [stA_eq]; exact (hVcP.disj_tcb vc hvc t ht 40#u64 3328#u64 (by decide) (by decide)).symm)
        (by rw [stA_eq]; unfold runVcpuA; exact field_ne (J.iplaced.e.tcb t ht) hta (by decide) (by decide) (fun e _ => htt e))]
      exact J_vm.runVcpu t ht hne
  have hEpTcb10 : ∀ t ∈ Z.T, ∃ x, σ10.kheap (specPtr t) = some (.tcb x) ∧ TcbRelE Rp (L.mem s10) t x := fun t ht => by
    obtain ⟨xt, hkt, hrel⟩ := J_vm.ep.tcb t ht
    have hfr : TcbRelE Rp (L.mem s10) t xt := hrel.frame (J.iplaced.e.tcb t ht) (fun b hb htf => by
      have hfit := (J.iplaced.e.tcb t ht).fits; have hal_u := (J.iplaced.e.tcb t ht).align
      have hlt : b.val - t.val < 3664 := by have := htf.2; unfold TOffN at this; omega
      let o : U64 := ⟨BitVec.ofNat 64 (b.val - t.val)⟩
      have ho_val : o.val = b.val - t.val := by
        change (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hb_eq : b = wa t o := UScalar.eq_of_val_eq (by rw [wa_valP, ho_val]; rw [Nat.add_sub_of_le htf.1]; exact (Nat.mod_eq_of_lt (by omega)).symm)
      rw [hb_eq]
      exact hmem10_other _ (hb_eq ▸ hb)
        (hVcP.disj_tcb vc hvc t ht 24#u64 o (by decide) (by omega)).symm
        (hVcP.disj_tcb vc hvc t ht 32#u64 o (by decide) (by omega)).symm
        (hVcP.disj_tcb vc hvc t ht 40#u64 o (by decide) (by omega)).symm
        (by unfold runVcpuA; have h3672 : (3672#u64 : U64).val = 3672 := rfl
            exact field_ne (J.iplaced.e.tcb t ht) hta (by omega) (by decide) (fun _ e => by omega)))
    rw [hσ10_eq]
    by_cases htt : t = ct
    · subst htt; rw [updKSc_same] at hkt; cases hkt
      exact ⟨x1, updKSc_same _ _ _, ⟨hfr.1, hfr.2, hfr.3, hfr.4, hfr.5, hfr.6, hfr.7, hfr.8, hfr.9, hfr.10, hfr.11⟩⟩
    · have hne_c : specPtr t ≠ specPtr ct := fun e => htt (specPtr_inj e)
      have hne_v : specPtr t ≠ specPtr vc := fun e => by rw [e, updKSc_other _ hne_vc_ct, hkv0] at hkt; cases hkt
      exact ⟨xt, by rw [updKSc_other _ hne_c, updKSc_other _ hne_v]; exact hkt, hfr⟩
  have hEpBuf10 : ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
      (L.mem s10 (bufW bp.1 k)).bv = loadWordAt σ10.machineState.underlyingMemory (bufAddr bp.2 k.val) ∧
      (bufAddr bp.2 k.val).toNat % 8 = 0 := fun bp hbp k hk => by
    have hbw : BufW Bf (bufW bp.1 k) := ⟨bp, hbp, k, hk, rfl⟩
    have hbal := J.iplaced.e.balign _ hbw
    rw [hmem10_other _ hbal
      (fun e => J.bufOff.vcw _ hbw vc hvc 24#u64 (by decide) (by decide) e)
      (fun e => J.bufOff.vcw _ hbw vc hvc 32#u64 (by decide) (by decide) e)
      (fun e => J.bufOff.vcw _ hbw vc hvc 40#u64 (by decide) (by decide) e)
      (fun e => by
        have hbt := J.iplaced.e.bt _ hbw ct hct
        have h3672 : (3672#u64 : U64).val = 3672 := rfl
        have ev : (runVcpuA ct).val = ct.val + 3672 := by unfold runVcpuA; rw [wa_valP, h3672]; exact Nat.mod_eq_of_lt (by have := hta.fits; omega)
        rw [e, ev] at hbt; omega)]
    exact J_vm.ep.buf bp hbp k hk
  have osk_all : OSKeep st OS s s10 :=
    fun u hu => ⟨by rw [(osk_10 u hu).1, (osk_vm u hu).1], by rw [(osk_10 u hu).2.1, (osk_vm u hu).2.1],
                 by rw [(osk_10 u hu).2.2.1, (osk_vm u hu).2.2.1], by rw [(osk_10 u hu).2.2.2, (osk_vm u hu).2.2.2]⟩
  have hSnap10 : VcpuStateSnapA Z.V (L.mem s10) σ10 := by
    rw [hσ10_eq]
    refine ⟨fun v hv xv hkv => ?_, fun v hv xv hkv => ?_⟩
    · have hne_c : specPtr v ≠ specPtr ct := fun e => by rw [e, updKSc_same] at hkv; cases hkv
      rw [updKSc_other _ hne_c] at hkv
      have hreg_eq : ∀ i < 64, L.mem s10 (wa v ⟨BitVec.ofNat 64 (64 + 8 * i)⟩) = L.mem s_vm (wa v ⟨BitVec.ofNat 64 (64 + 8 * i)⟩) := fun i hi => by
        change L.mem s10 (vcpuRegWA v i) = L.mem s_vm (vcpuRegWA v i)
        have hne_o : ∀ o : U64, o.val < 64 → vcpuRegWA v i ≠ wa vc o := fun o ho => by
          unfold vcpuRegWA
          by_cases hvv : v = vc
          · subst hvv; exact hVcP.same_vcpu_ne hv (by rw [vcpuRegOffA_val hi]; omega) (by omega)
              (fun e => by have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi] at this; omega)
          · exact hVcP.disj_vcpu hv hvc hvv (by rw [vcpuRegOffA_val hi]; omega) (by omega)
        exact hmem10_other _ (hVcP.vcPage_al (vcpuRegWA_in_vcPage hv hi))
          (hne_o 24#u64 (by decide)) (hne_o 32#u64 (by decide)) (hne_o 40#u64 (by decide))
          (by unfold vcpuRegWA runVcpuA; exact hVcP.disj_tcb v hv ct hct (vcpuRegOffA i) 3672#u64 (by rw [vcpuRegOffA_val hi]; omega) (by decide))
      have h16_eq : L.mem s10 (wa v 16#u64) = L.mem s_vm (wa v 16#u64) :=
        hmem10_other _ (aligned_wa (hVcP.vc_al hv) 16#u64 (by decide))
          (if h : v = vc then h ▸ hVcP.same_vcpu_ne hv (by decide) (by decide) (by decide) else hVcP.disj_vcpu hv hvc h (by decide) (by decide))
          (if h : v = vc then h ▸ hVcP.same_vcpu_ne hv (by decide) (by decide) (by decide) else hVcP.disj_vcpu hv hvc h (by decide) (by decide))
          (if h : v = vc then h ▸ hVcP.same_vcpu_ne hv (by decide) (by decide) (by decide) else hVcP.disj_vcpu hv hvc h (by decide) (by decide))
          (by unfold runVcpuA; exact hVcP.disj_tcb v hv ct hct 16#u64 3672#u64 (by decide) (by decide))
      have h8_eq : L.mem s10 (wa v 8#u64) = L.mem s_vm (wa v 8#u64) :=
        hmem10_other _ (aligned_wa (hVcP.vc_al hv) 8#u64 (by decide))
          (if h : v = vc then h ▸ hVcP.same_vcpu_ne hv (by decide) (by decide) (by decide) else hVcP.disj_vcpu hv hvc h (by decide) (by decide))
          (if h : v = vc then h ▸ hVcP.same_vcpu_ne hv (by decide) (by decide) (by decide) else hVcP.disj_vcpu hv hvc h (by decide) (by decide))
          (if h : v = vc then h ▸ hVcP.same_vcpu_ne hv (by decide) (by decide) (by decide) else hVcP.disj_vcpu hv hvc h (by decide) (by decide))
          (by unfold runVcpuA; exact hVcP.disj_tcb v hv ct hct 8#u64 3672#u64 (by decide) (by decide))
      by_cases hvv : v = vc
      · subst hvv; rw [updKSc_same] at hkv; cases hkv
        obtain ⟨hr0, hvp0, -, -, how0⟩ := R6_vm.snap.snap v hv v0 (by rw [updKSc_other _ hne_vc_ct]; exact hkv0)
        refine ⟨fun i hi => by rw [hreg_eq i hi]; exact hr0 i hi, by rw [h16_eq]; exact hvp0,
          by rw [hmem10_vc 32#u64 (Or.inr (Or.inl rfl))]; rfl, by rw [hmem10_vc 40#u64 (Or.inr (Or.inr rfl))]; rfl,
          by rw [h8_eq]; exact how0⟩
      · rw [updKSc_other _ (fun e => hvv (specPtr_inj e))] at hkv
        obtain ⟨hr0, hvp0, hro0, hrm0, how0⟩ := R6_vm.snap.snap v hv xv hkv
        refine ⟨fun i hi => by rw [hreg_eq i hi]; exact hr0 i hi, by rw [h16_eq]; exact hvp0,
          by rw [hmem10_other _ (aligned_wa (hVcP.vc_al hv) 32#u64 (by decide))
              (hVcP.disj_vcpu hv hvc hvv (by decide) (by decide)) (hVcP.disj_vcpu hv hvc hvv (by decide) (by decide))
              (hVcP.disj_vcpu hv hvc hvv (by decide) (by decide)) (by unfold runVcpuA; exact hVcP.disj_tcb v hv ct hct 32#u64 3672#u64 (by decide) (by decide))]; exact hro0,
          by rw [hmem10_other _ (aligned_wa (hVcP.vc_al hv) 40#u64 (by decide))
              (hVcP.disj_vcpu hv hvc hvv (by decide) (by decide)) (hVcP.disj_vcpu hv hvc hvv (by decide) (by decide))
              (hVcP.disj_vcpu hv hvc hvv (by decide) (by decide)) (by unfold runVcpuA; exact hVcP.disj_tcb v hv ct hct 40#u64 3672#u64 (by decide) (by decide))]; exact hrm0,
          by rw [h8_eq]; exact how0⟩
    · have hne_c : specPtr v ≠ specPtr ct := fun e => by rw [e, updKSc_same] at hkv; cases hkv
      rw [updKSc_other _ hne_c] at hkv
      by_cases hvv : v = vc
      · subst hvv; rw [updKSc_same] at hkv; cases hkv; exact hout_ok
      · rw [updKSc_other _ (fun e => hvv (specPtr_inj e))] at hkv; exact R6_vm.snap.mask v hv xv hkv
  have R6_10 : VcpuRec6A st Z H OS Bf s10 σ10 := by
    refine ⟨hSnap10, fun t ht hnz => ?_, fun v hv hnz => ?_, fun v hv hnz => ?_, fun t ht hnz => ?_,
      R6_vm.vcOS,
      fun y hy p sz r mp ept asid va hc b hb => by
        rw [hw_vm_10.1]; exact R6_vm.frOff y hy p sz r mp ept asid va (by rwa [← hcapE_10 y hy]) b hb,
      R6_vm.userFr.keepA hcapE_10 (fun _ _ e => e) (fun _ _ _ h => hHS_vm_10.keepObj h (fun _ e => by cases e) (fun _ e => by cases e)),
      R6_vm.frTh.keepA hcapE_10 (fun _ _ e => e),
      R6_vm.bfSpec⟩
    · have ht3664 : L.mem s10 (wa t 3664#u64) = L.mem s_vm (wa t 3664#u64) :=
        hmem10_other _ (aligned_wa (hVcP.al_t t ht) 3664#u64 (by decide))
          (hVcP.disj_tcb vc hvc t ht 24#u64 3664#u64 (by decide) (by decide)).symm
          (hVcP.disj_tcb vc hvc t ht 32#u64 3664#u64 (by decide) (by decide)).symm
          (hVcP.disj_tcb vc hvc t ht 40#u64 3664#u64 (by decide) (by decide)).symm
          (by unfold runVcpuA; exact field_ne (J.iplaced.e.tcb t ht) hta (by decide) (by decide) (fun _ => by decide))
      rw [ht3664] at hnz ⊢
      have hv_m := (J_vm.vcRun.tcb t ht).resolve_left hnz
      rw [hmem10_other _ (hVcP.vc_al hv_m)
        (by by_cases h : L.mem s_vm (wa t 3664#u64) = vc
            · rw [h]; simpa [wa_zeroR] using hVcP.same_vcpu_ne hvc (o₁ := 0#u64) (o₂ := 24#u64) (by decide) (by decide) (by decide)
            · simpa [wa_zeroR] using hVcP.disj_vcpu hv_m hvc h (ov₁ := 0#u64) (ov₂ := 24#u64) (by decide) (by decide))
        (by by_cases h : L.mem s_vm (wa t 3664#u64) = vc
            · rw [h]; simpa [wa_zeroR] using hVcP.same_vcpu_ne hvc (o₁ := 0#u64) (o₂ := 32#u64) (by decide) (by decide) (by decide)
            · simpa [wa_zeroR] using hVcP.disj_vcpu hv_m hvc h (ov₁ := 0#u64) (ov₂ := 32#u64) (by decide) (by decide))
        (by by_cases h : L.mem s_vm (wa t 3664#u64) = vc
            · rw [h]; simpa [wa_zeroR] using hVcP.same_vcpu_ne hvc (o₁ := 0#u64) (o₂ := 40#u64) (by decide) (by decide) (by decide)
            · simpa [wa_zeroR] using hVcP.disj_vcpu hv_m hvc h (ov₁ := 0#u64) (ov₂ := 40#u64) (by decide) (by decide))
        (by unfold runVcpuA; simpa [wa_zeroR] using hVcP.disj_tcb _ hv_m ct hct 0#u64 3672#u64 (by decide) (by decide))]
      exact R6_vm.vcSym1 t ht hnz
    · by_cases hvv : v = vc
      · subst hvv; rw [hmem10_vc 24#u64 (Or.inl rfl)]; exact hmem10_rv
      · have h24 : L.mem s10 (wa v 24#u64) = L.mem s_vm (wa v 24#u64) :=
          hmem10_other _ (aligned_wa (hVcP.vc_al hv) 24#u64 (by decide))
            (hVcP.disj_vcpu hv hvc hvv (by decide) (by decide)) (hVcP.disj_vcpu hv hvc hvv (by decide) (by decide))
            (hVcP.disj_vcpu hv hvc hvv (by decide) (by decide)) (by unfold runVcpuA; exact hVcP.disj_tcb v hv ct hct 24#u64 3672#u64 (by decide) (by decide))
        rw [h24] at hnz ⊢
        have hc_m := (J_vm.vcRun.vcpu v hv).resolve_left hnz
        have hnc : L.mem s_vm (wa v 24#u64) ≠ ct := fun e => by
          have := R6_vm.vcSym2 v hv hnz; rw [e] at this
          have hrv_s : L.mem s_vm (runVcpuA ct) = L.mem s (runVcpuA ct) :=
            mem_wr_neA hal_st hal_rv (by rw [stA_eq]; unfold runVcpuA; exact field_ne hta hta (by decide) (by decide) (fun _ => by decide))
          rw [hrv_s, hrv0] at this; exact (hVcP.al v hv).1 this.symm
        rw [hmem10_other (runVcpuA _) (by unfold runVcpuA; exact aligned_wa (hVcP.al_t _ hc_m) 3672#u64 (by decide))
          (by unfold runVcpuA; exact (hVcP.disj_tcb vc hvc _ hc_m 24#u64 3672#u64 (by decide) (by decide)).symm)
          (by unfold runVcpuA; exact (hVcP.disj_tcb vc hvc _ hc_m 32#u64 3672#u64 (by decide) (by decide)).symm)
          (by unfold runVcpuA; exact (hVcP.disj_tcb vc hvc _ hc_m 40#u64 3672#u64 (by decide) (by decide)).symm)
          (by unfold runVcpuA; exact field_ne (J.iplaced.e.tcb _ hc_m) hta (by decide) (by decide) (fun e _ => hnc e))]
        exact R6_vm.vcSym2 v hv hnz
    · have hv0_eq : L.mem s10 v = L.mem s_vm v :=
        hmem10_other v (hVcP.vc_al hv)
          (by by_cases h : v = vc
              · subst h; simpa [wa_zeroR] using hVcP.same_vcpu_ne hv (o₁ := 0#u64) (o₂ := 24#u64) (by decide) (by decide) (by decide)
              · simpa [wa_zeroR] using hVcP.disj_vcpu hv hvc h (ov₁ := 0#u64) (ov₂ := 24#u64) (by decide) (by decide))
          (by by_cases h : v = vc
              · subst h; simpa [wa_zeroR] using hVcP.same_vcpu_ne hv (o₁ := 0#u64) (o₂ := 32#u64) (by decide) (by decide) (by decide)
              · simpa [wa_zeroR] using hVcP.disj_vcpu hv hvc h (ov₁ := 0#u64) (ov₂ := 32#u64) (by decide) (by decide))
          (by by_cases h : v = vc
              · subst h; simpa [wa_zeroR] using hVcP.same_vcpu_ne hv (o₁ := 0#u64) (o₂ := 40#u64) (by decide) (by decide) (by decide)
              · simpa [wa_zeroR] using hVcP.disj_vcpu hv hvc h (ov₁ := 0#u64) (ov₂ := 40#u64) (by decide) (by decide))
          (by unfold runVcpuA; simpa [wa_zeroR] using hVcP.disj_tcb v hv ct hct 0#u64 3672#u64 (by decide) (by decide))
      rw [hv0_eq] at hnz ⊢
      have ht_m := (J_vm.vcRun.vtcb v hv).resolve_left hnz
      rw [hmem10_other _ (aligned_wa (hVcP.al_t _ ht_m) 3664#u64 (by decide))
        (hVcP.disj_tcb vc hvc _ ht_m 24#u64 3664#u64 (by decide) (by decide)).symm
        (hVcP.disj_tcb vc hvc _ ht_m 32#u64 3664#u64 (by decide) (by decide)).symm
        (hVcP.disj_tcb vc hvc _ ht_m 40#u64 3664#u64 (by decide) (by decide)).symm
        (by unfold runVcpuA; exact field_ne (J.iplaced.e.tcb _ ht_m) hta (by decide) (by decide) (fun _ => by decide))]
      exact R6_vm.vcBack v hv hnz
    · by_cases htt : t = ct
      · subst htt; rw [hmem10_rv]; exact hmem10_vc 24#u64 (Or.inl rfl)
      · have hrv_eq : L.mem s10 (runVcpuA t) = L.mem s_vm (runVcpuA t) :=
          hmem10_other (runVcpuA t) (by unfold runVcpuA; exact aligned_wa (hVcP.al_t t ht) 3672#u64 (by decide))
            (by unfold runVcpuA; exact (hVcP.disj_tcb vc hvc t ht 24#u64 3672#u64 (by decide) (by decide)).symm)
            (by unfold runVcpuA; exact (hVcP.disj_tcb vc hvc t ht 32#u64 3672#u64 (by decide) (by decide)).symm)
            (by unfold runVcpuA; exact (hVcP.disj_tcb vc hvc t ht 40#u64 3672#u64 (by decide) (by decide)).symm)
            (by unfold runVcpuA; exact field_ne (J.iplaced.e.tcb t ht) hta (by decide) (by decide) (fun e _ => htt e))
        rw [hrv_eq] at hnz ⊢
        have hv_m := (J_vm.vcRun.run t ht).resolve_left hnz
        have hnv : L.mem s_vm (runVcpuA t) ≠ vc := fun e => by
          have := R6_vm.runBack t ht hnz; rw [e] at this
          have h24_s : L.mem s_vm (wa vc 24#u64) = L.mem s (wa vc 24#u64) :=
            mem_wr_neA hal_st hal_24 (by rw [stA_eq]; exact (hVcP.disj_tcb vc hvc ct hct 24#u64 3328#u64 (by decide) (by decide)).symm)
          rw [h24_s, hrc0] at this; exact (J.iplaced.e.tcb t ht).ne0 (congrArg UScalar.val this.symm)
        rw [hmem10_other _ (aligned_wa (hVcP.vc_al hv_m) 24#u64 (by decide))
          (hVcP.disj_vcpu hv_m hvc hnv (by decide) (by decide)) (hVcP.disj_vcpu hv_m hvc hnv (by decide) (by decide))
          (hVcP.disj_vcpu hv_m hvc hnv (by decide) (by decide)) (by unfold runVcpuA; exact hVcP.disj_tcb _ hv_m ct hct 24#u64 3672#u64 (by decide) (by decide))]
        exact R6_vm.runBack t ht hnz
  obtain ⟨Pt_vm, Ub_vm, Pp7_vm, Tb7_vm, Hr_vm, Te_vm, Kt_vm, Lv7_vm, Re_vm, bits7_vm, KLv_vm, W_vm⟩ := J7A.unp J_vm.j7
  have wv10 : WritesIn st s_vm s10 (VW st H.tcbs Z.Cs Z.V {b | b ∈ Ub_vm ∧ FrBw H OS b ∧ FrCw st OS s_vm b} (L.ksb s_vm) (fun _ => False)) := by
    refine ⟨hw_vm_10.1, hw_vm_10.2.1, fun q hqa hnq => hmem10_other q hqa
      (fun e => hnq (e ▸ Or.inr (Or.inl ⟨vc, hvc, 24#u64, by decide, by decide, rfl⟩)))
      (fun e => hnq (e ▸ Or.inr (Or.inl ⟨vc, hvc, 32#u64, by decide, by decide, rfl⟩)))
      (fun e => hnq (e ▸ Or.inr (Or.inl ⟨vc, hvc, 40#u64, by decide, by decide, rfl⟩)))
      (fun e => hnq (e ▸ Or.inr (Or.inr (Or.inl ⟨ct, htH, Or.inr (Or.inr (Or.inl rfl))⟩))))⟩
  have hi10 : L.idleW s10 = L.idleW s_vm := by
    unfold LawfulStore.idleW
    have h8 : layout.node.IDLE_THREAD.val = 8 := by unfold layout.node.IDLE_THREAD; rfl
    have hna8 := nodeAt_val (J_vm.sq.nodes _ J_vm.sr.sch.cpuCs) (by rw [h8]; decide)
    have hal := nodeAt_aligned (J_vm.sq.nodes _ J_vm.sr.sch.cpuCs) (by rw [h8]; decide) (by rw [h8])
    rw [hw_vm_10.2.1, nodeAt_of_ksb hw_vm_10.1]
    have hcpu128 : (L.cpu s_vm).val < 128 := by
      obtain ⟨nn, -, hkn, pcs⟩ := J_vm.sr.toSchedSRN.csN; have := (pcs _).1 J_vm.sr.sch.cpuCs; omega
    have hfit := J_vm.sys.ent.ksw
    have hVcP_vm : VcPlacedA Z OS Ub (L.ksb s_vm) := by rwa [show L.ksb s_vm = L.ksb s from L.ksb_wr _ _ _]
    have hks_off : ∀ o : U64, o.val < 64 → o.val % 8 = 0 → L.nodeAt s_vm (L.cpu s_vm) layout.node.IDLE_THREAD ≠ wa vc o := fun o ho ho8 e =>
      hVcP_vm.disj_ks _ ⟨vc, hvc, o, by omega, ho8, rfl⟩ ⟨by rw [← e, hna8, h8]; unfold LawfulStore.nodeBase; omega,
        by rw [← e, hna8, h8]; unfold LawfulStore.nodeBase ksSizeA; omega⟩
    exact hmem10_other _ hal (hks_off 24#u64 (by decide) (by decide)) (hks_off 32#u64 (by decide) (by decide))
      (hks_off 40#u64 (by decide) (by decide)) (fun e => by
        have hd := (J_vm.sq.nodes _ J_vm.sr.sch.cpuCs).disj ct htH
        have h3672 : (3672#u64 : U64).val = 3672 := rfl
        have hv1 : (runVcpuA ct).val = ct.val + 3672 := by unfold runVcpuA; rw [wa_valm, h3672]; exact Nat.mod_eq_of_lt (by have := hta.fits; omega)
        have hv := congrArg UScalar.val e; rw [hna8, h8, hv1] at hv; omega)
  obtain ⟨sysl10, symL10⟩ := sysL_symL_of_vwA J_vm W_vm wv10 hi10 (fun _ h => h.elim)
  have hZ10 : ({ Z with hw := Z.hw } : XSetsA) = Z := by cases Z; rfl
  have J10 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s10 a4 σ10 m := by
    have h := JStage3A.of_vcpuStepA (hw' := Z.hw) J_vm hNoSw_vm R6_vm hw_vm_10 hHS_vm_10 hAR'
      (fun b hb => hw_vm_10.mem_eq (J_vm.vsOk.al b hb) (utVs_off_vcpuWrCoreA (J_vm.toVcpuCoreA hNoSw_vm) hb))
      (hZ10.symm ▸ hcore10) hvcRun10 hrunVcpu10 hEpTcb10 hEpBuf10
      (fun v hv hd xv hxv => by
        have hd0 : DeadA st OS .vcpu s_vm v := fun u hu => by rw [← hcapE_10 u hu]; exact hd u hu
        by_cases hvv : v = vc
        · subst hvv; exfalso; exact hvc_live (fun u hu => by rw [← osk_all.capA hu]; exact hd u hu)
        · rw [hσ10_eq] at hxv
          have hne_c : specPtr v ≠ specPtr ct := fun e => by rw [e, updKSc_same] at hxv; cases hxv
          rw [updKSc_other _ hne_c, updKSc_other _ (fun e => hvv (specPtr_inj e))] at hxv
          exact J_vm.deadExt.vcpu v hv hd0 xv hxv)
      (fun t ht hd => by
        rw [hmem10_other _ (aligned_wa (hVcP.al_t t ht) 3664#u64 (by decide))
          (hVcP.disj_tcb vc hvc t ht 24#u64 3664#u64 (by decide) (by decide)).symm
          (hVcP.disj_tcb vc hvc t ht 32#u64 3664#u64 (by decide) (by decide)).symm
          (hVcP.disj_tcb vc hvc t ht 40#u64 3664#u64 (by decide) (by decide)).symm
          (by unfold runVcpuA; exact field_ne (J.iplaced.e.tcb t ht) hta (by decide) (by decide) (fun _ => by decide))]
        exact J_vm.deadExt.tvcpu t ht (fun u hu => by rw [← hcapE_10 u hu]; exact hd u hu))
      (fun v hv hd => by
        by_cases hvv : v = vc
        · subst hvv; exfalso; exact hvc_live (fun u hu => by rw [← osk_all.capA hu]; exact hd u hu)
        · rw [hmem10_other _ (aligned_wa (hVcP.vc_al hv) 24#u64 (by decide))
            (hVcP.disj_vcpu hv hvc hvv (by decide) (by decide))
            (hVcP.disj_vcpu hv hvc hvv (by decide) (by decide))
            (hVcP.disj_vcpu hv hvc hvv (by decide) (by decide))
            (by unfold runVcpuA; exact hVcP.disj_tcb v hv ct hct 24#u64 3672#u64 (by decide) (by decide))]
          exact J_vm.deadExt.vcDeadRun v hv (fun u hu => by rw [← hcapE_10 u hu]; exact hd u hu))
      (fun z hz u num hc => by
        have hc0 : capA st s_vm z = .Zombie u capability.ZOMBIE_TCB num := by rw [← hcapE_10 z hz]; exact hc
        have huT : u ∈ Z.T := J_vm.tcbs ▸ J_vm.zombieTcb z hz u num hc0
        rw [hmem10_other _ (aligned_wa (hVcP.al_t u huT) 3664#u64 (by decide))
          (hVcP.disj_tcb vc hvc u huT 24#u64 3664#u64 (by decide) (by decide)).symm
          (hVcP.disj_tcb vc hvc u huT 32#u64 3664#u64 (by decide) (by decide)).symm
          (hVcP.disj_tcb vc hvc u huT 40#u64 3664#u64 (by decide) (by decide)).symm
          (by unfold runVcpuA; exact field_ne (J.iplaced.e.tcb u huT) hta (by decide) (by decide) (fun _ => by decide))]
        exact J_vm.zombieNoVcpu z hz u num hc0)
      (SchedValidA.of_vcpuStepA J_vm.schedValid hHS_vm_10) (hZ10.symm ▸ R6_10) sysl10 symL10
    rwa [hZ10] at h
  -- Spec step
  have hsp10 : (do
        fl4VcpuExtUpdate (Z := Unit) (specPtr vc) (fun e =>
          { e with runCaller := some (specPtr ct), runOffset := a0.bv, runOutMask := a2.bv })
        setRunVcpu (specPtr ct) (some (specPtr vc))
        setThreadState (specPtr ct) (.ext .runningVM)) σ = ({((), σ10)}, False) := by
    have h1 : fl4VcpuExtUpdate (Z := Unit) (specPtr vc) (fun e => { e with runCaller := some (specPtr ct), runOffset := a0.bv, runOutMask := a2.bv }) σ =
        ({((), updKSc σ (specPtr vc) (.archObj (.vcpu v1)))}, False) := by
      unfold fl4VcpuExtUpdate; rw [nd_bind_oneSc (getVcpu_eqA hkv0)]; exact setVcpu_eqA hkv0
    have hkt1 : (updKSc σ (specPtr vc) (.archObj (.vcpu v1))).kheap (specPtr ct) = some (.tcb x0) := by
      rw [updKSc_other _ hne_vc_ct.symm]; exact hkt0
    have h2 : setRunVcpu (Z := Unit) (specPtr ct) (some (specPtr vc)) (updKSc σ (specPtr vc) (.archObj (.vcpu v1))) =
        ({((), updKSc (updKSc σ (specPtr vc) (.archObj (.vcpu v1))) (specPtr ct) (.tcb { x0 with tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } }))}, False) :=
      setRunVcpu_eqA (some (specPtr vc)) hkt1
    have h3 : setThreadState (Z := Unit) (specPtr ct) (.ext .runningVM)
        (updKSc (updKSc σ (specPtr vc) (.archObj (.vcpu v1))) (specPtr ct) (.tcb { x0 with tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } })) =
        ({((), σ10)}, False) := by
      have hst_eq : stUpdA (updKSc (updKSc σ (specPtr vc) (.archObj (.vcpu v1))) (specPtr ct) (.tcb { x0 with tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } }))
          (specPtr ct) { x0 with tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } } (.ext .runningVM) = σ10 := by
        unfold stUpdA setObjA σ10; exact updKSc_idemR _ _ _ _
      rw [← hst_eq]
      apply setThreadState_eqA _ (specPtr ct) _ (updKSc_same _ _ _) (.ext .runningVM)
      intro _ _
      obtain ⟨x0', hkt0', -, hsc_eq⟩ := J.j.1.sch.tcb ct hct
      rw [hkt0] at hkt0'; cases hkt0'
      have hsc_some : x0.tcbSchedContext = some (scRenA m (L.mem s (scA ct))) := by rw [hsc_eq]; unfold optScA; simp [hsc]
      obtain ⟨y, n0, hy, hrm_eq⟩ := J.j.1.rest.refillMax _ hscC
      have hne_sc : scRenA m (L.mem s (scA ct)) ≠ specPtr ct := fun e => by rw [e, hkt0] at hy; cases hy
      have hne_sv : scRenA m (L.mem s (scA ct)) ≠ specPtr vc := fun e => by rw [e, hkv0] at hy; cases hy
      have hrm_eq' : y.scRefillMax = (L.rmax s (L.mem s (scA ct))).val := by
        rw [hrm_eq, LawfulStore.rmax, maxA_eqS]; rfl
      have hpos : 0 < y.scRefillMax := by
        by_contra h0; exact hrm (UScalar.eq_of_val_eq (by change (L.rmax s _).val = 0; omega))
      exact schedulable_ofA (updKSc_same _ _ _) rfl hsc_some
        (by simp only [setObjA, Function.update_of_ne hne_sc, updKSc_other _ hne_sc, updKSc_other _ hne_sv]; exact hy) hpos hNotRel
    rw [nd_bind_oneSc h1, nd_bind_oneSc h2]; exact h3
  have hsp10_r : (do
        fl4VcpuExtUpdate (Z := Unit) (specPtr vc) (fun e =>
          { e with runCaller := some (specPtr ct), runOffset := a0.bv, runOutMask := a2.bv })
        setRunVcpu (specPtr ct) (some (specPtr vc))
        setThreadState (specPtr ct) (.ext .runningVM)) (updKSc σ (specPtr ct) (.tcb { x0 with tcbState := .restart })) = ({((), σ10)}, False) := by
    have hkv_r : (updKSc σ (specPtr ct) (.tcb { x0 with tcbState := .restart })).kheap (specPtr vc) = some (.archObj (.vcpu v0)) := by
      rw [updKSc_other _ hne_vc_ct]; exact hkv0
    have h1 : fl4VcpuExtUpdate (Z := Unit) (specPtr vc) (fun e => { e with runCaller := some (specPtr ct), runOffset := a0.bv, runOutMask := a2.bv })
        (updKSc σ (specPtr ct) (.tcb { x0 with tcbState := .restart })) =
        ({((), updKSc (updKSc σ (specPtr ct) (.tcb { x0 with tcbState := .restart })) (specPtr vc) (.archObj (.vcpu v1)))}, False) := by
      unfold fl4VcpuExtUpdate; rw [nd_bind_oneSc (getVcpu_eqA hkv_r)]; exact setVcpu_eqA hkv_r
    have hkt_r : (updKSc (updKSc σ (specPtr ct) (.tcb { x0 with tcbState := .restart })) (specPtr vc) (.archObj (.vcpu v1))).kheap (specPtr ct) =
        some (.tcb { x0 with tcbState := .restart }) := by
      rw [updKSc_other _ hne_vc_ct.symm, updKSc_same]
    have h2 : setRunVcpu (Z := Unit) (specPtr ct) (some (specPtr vc))
        (updKSc (updKSc σ (specPtr ct) (.tcb { x0 with tcbState := .restart })) (specPtr vc) (.archObj (.vcpu v1))) =
        ({((), updKSc (updKSc σ (specPtr vc) (.archObj (.vcpu v1))) (specPtr ct) (.tcb { x0 with tcbState := .restart, tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } }))}, False) := by
      have h2_raw := setRunVcpu_eqA (some (specPtr vc)) hkt_r
      have hcomm : updKSc (updKSc (updKSc σ (specPtr ct) (.tcb { x0 with tcbState := .restart })) (specPtr vc) (.archObj (.vcpu v1))) (specPtr ct)
          (.tcb { x0 with tcbState := .restart, tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } }) =
          updKSc (updKSc σ (specPtr vc) (.archObj (.vcpu v1))) (specPtr ct)
            (.tcb { x0 with tcbState := .restart, tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } }) := by
        rw [updKSc_commR σ hne_vc_ct.symm, updKSc_idemR]
      rw [hcomm] at h2_raw
      exact h2_raw
    have h3 : setThreadState (Z := Unit) (specPtr ct) (.ext .runningVM)
        (updKSc (updKSc σ (specPtr vc) (.archObj (.vcpu v1))) (specPtr ct) (.tcb { x0 with tcbState := .restart, tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } })) =
        ({((), σ10)}, False) := by
      have hst_eq : stUpdA (updKSc (updKSc σ (specPtr vc) (.archObj (.vcpu v1))) (specPtr ct) (.tcb { x0 with tcbState := .restart, tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } }))
          (specPtr ct) { x0 with tcbState := .restart, tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } } (.ext .runningVM) = σ10 := by
        unfold stUpdA setObjA σ10; exact updKSc_idemR _ _ _ _
      rw [← hst_eq]
      apply setThreadState_eqA _ (specPtr ct) _ (updKSc_same _ _ _) (.ext .runningVM)
      intro _ _
      obtain ⟨x0', hkt0', -, hsc_eq⟩ := J.j.1.sch.tcb ct hct
      rw [hkt0] at hkt0'; cases hkt0'
      have hsc_some : x0.tcbSchedContext = some (scRenA m (L.mem s (scA ct))) := by rw [hsc_eq]; unfold optScA; simp [hsc]
      obtain ⟨y, n0, hy, hrm_eq⟩ := J.j.1.rest.refillMax _ hscC
      have hne_sc : scRenA m (L.mem s (scA ct)) ≠ specPtr ct := fun e => by rw [e, hkt0] at hy; cases hy
      have hne_sv : scRenA m (L.mem s (scA ct)) ≠ specPtr vc := fun e => by rw [e, hkv0] at hy; cases hy
      have hrm_eq' : y.scRefillMax = (L.rmax s (L.mem s (scA ct))).val := by
        rw [hrm_eq, LawfulStore.rmax, maxA_eqS]; rfl
      have hpos : 0 < y.scRefillMax := by
        by_contra h0; exact hrm (UScalar.eq_of_val_eq (by change (L.rmax s _).val = 0; omega))
      exact schedulable_ofA (updKSc_same _ _ _) rfl hsc_some
        (by simp only [setObjA, Function.update_of_ne hne_sc, updKSc_other _ hne_sc, updKSc_other _ hne_sv]; exact hy) hpos hNotRel
    rw [nd_bind_oneSc h1, nd_bind_oneSc h2]; exact h3
  have hksb10_eq : L.ksb s10 = L.ksb s := by simp only [s10, s8, s7, s6, s5, L.ksb_wr]
  exact ⟨σ10, hsp10, hsp10_r, J10, hNoSw_vm, R6_10, osk_all, hksb10_eq, hmem10_st, hmem10_rv⟩

private theorem ntfn_set_idle_ipcA {ar : machine.Arch A} {nA : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    {nf : U64} (hnf : nf ∈ N) (hnfH : H nf = some .ntfn)
    (hnfAl : nf.val % 64 = 0) (hnfFit : nf.val + 64 ≤ 2 ^ 64)
    {ntfn : Notification} (hkn : σ.kheap (specPtr nf) = some (.notification ntfn))
    {badge : Fl4SpecA64.Word} (hact : ntfn.ntfnObj = .activeNtfn badge)
    (hal_ep : Aligned (epTSA nf)) (hval_ep : (epTSA nf).val = nf.val + 8)
    (hNonNtfn : ∀ p k, H p = some k → (k = .ntfn → p ≠ nf) →
      ∀ b, Aligned b → p.val ≤ b.val → b.val < p.val + 2 ^ k.bits →
      L.mem (L.wr s (epTSA nf) ((L.mem s (epTSA nf) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))) b = L.mem s b)
    (hTcbEq : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem (L.wr s (epTSA nf) ((L.mem s (epTSA nf) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))) (wa t o) = L.mem s (wa t o)) :
    let s1 := L.wr s (epTSA nf) ((L.mem s (epTSA nf) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))
    let σ1 := updKSc σ (specPtr nf) (.notification { ntfn with ntfnObj := .idleNtfn })
    EpStateRel Z.T E Rp Bf (L.mem s1) σ1 ∧
    NtfnStateRel N Z.T (L.mem s1) σ1 ∧
    ReplyStackRelA (L.mem s1) Rp Z.C σ1 (scNameA m) stack ∧
    BufCover st Z.T Bf s1 σ1 ∧
    UtBufAlA Z.T σ1 ∧
    IdleNoFaultA m σ1 ∧
    McpRelA Z.T m (L.mem s1) σ1 ∧
    YieldRelA Z.T Z.C m (L.mem s1) σ1 := by
  intro s1 σ1
  have hep' : EpStateRel Z.T E Rp Bf (L.mem s1) σ1 := by
    refine ⟨fun e he => ?_, fun r hr => ?_, fun t ht => ?_, fun bp hbp k hk => ?_⟩
    · obtain ⟨x, hx, hr⟩ := J.ep.ep e he
      have heH : H e = some .ep := J.utIpc.ep e he
      have hfit := J.sys.ent.heap.fits e .ep heH; have hal := J.sys.ent.heap.align e .ep heH
      change e.val + 16 ≤ 2 ^ 64 at hfit; change e.val % 16 = 0 at hal
      have h0 : L.mem s1 e = L.mem s e :=
        hNonNtfn e .ep heH (fun h => by cases h) e (by show e.val % 8 = 0; omega) (le_refl _) (by change e.val < e.val + 16; omega)
      have h8 : L.mem s1 (wa e 8#u64) = L.mem s (wa e 8#u64) := by
        have h8v : (8#u64 : U64).val = 8 := rfl
        have ev : (wa e 8#u64).val = e.val + 8 := by rw [wa_valm, h8v]; exact Nat.mod_eq_of_lt (by omega)
        exact hNonNtfn e .ep heH (fun h => by cases h) _ (by show _ % 8 = 0; rw [ev]; omega) (by omega) (by change _ < e.val + 16; omega)
      have hne : specPtr e ≠ specPtr nf := fun eq => by rw [eq, hkn] at hx; cases hx
      refine ⟨x, by rw [updKSc_other _ hne]; exact hx,
        hr.frame (by unfold epHeadA layout.ep.HEAD; rwa [wa_zeroR]) (by rw [epTSA_eq]; exact h8) (fun y hy _ =>
          ⟨by rw [stA_eq_wa]; exact hTcbEq y hy 3328#u64 (by decide) (by decide),
           by rw [tBlockA_eq]; exact hTcbEq y hy 3336#u64 (by decide) (by decide),
           ⟨by rw [prevA_eq']; exact hTcbEq y hy _ (by simp [prevOff]) (by simp [prevOff]),
            by rw [nextA_eq']; exact hTcbEq y hy _ (by simp [nextOff]) (by simp [nextOff])⟩⟩)⟩
    · obtain ⟨xr, hxr, hrt⟩ := J.ep.reply r hr
      have hrH : H r = some .reply := J.utIpc.reply r hr
      have hal := J.sys.ent.heap.align r .reply hrH; change r.val % 32 = 0 at hal
      have hne_r : specPtr r ≠ specPtr nf := fun h => by rw [h, hkn] at hxr; cases hxr
      have hrr : L.mem s1 (Endp.rTcbA r) = L.mem s (Endp.rTcbA r) := by
        have hr0 : Endp.rTcbA r = r := by unfold Endp.rTcbA layout.reply.TCB; exact wa_zeroR r
        rw [hr0]
        exact hNonNtfn r .reply hrH (fun h => by cases h) r (by show r.val % 8 = 0; omega) (le_refl _) (by change r.val < r.val + 32; omega)
      refine ⟨xr, by rw [updKSc_other _ hne_r]; exact hxr, by rw [hrr]; exact hrt⟩
    · obtain ⟨x, hx, hr⟩ := J.ep.tcb t ht
      have hne : specPtr t ≠ specPtr nf := fun eq => by rw [eq, hkn] at hx; cases hx
      refine ⟨x, by rw [updKSc_other _ hne]; exact hx, hr.frame (J.iplaced.e.tcb t ht) (fun b hba hb => ?_)⟩
      have htH : H t = some .tcb := by change t ∈ H.tcbs; rw [J.tcbs]; exact ht
      have hlt4096 : b.val - t.val < 4096 := by
        have hto := hb.2; unfold TOffN at hto
        rcases hto with h | h | h | h | h | h | h | h | ⟨_, _⟩ | h | h | h | h | h | h <;> omega
      exact hNonNtfn t .tcb htH (fun h => by cases h) b hba hb.1 (by change b.val < t.val + 4096; omega)
    · have hbw : BufW Bf (bufW bp.1 k) := ⟨bp, hbp, k, hk, rfl⟩
      have hnb := J.iplaced.nb nf hnf (bufW bp.1 k) hbw
      rw [mem_wr_neA hal_ep (J.iplaced.e.balign _ hbw) (fun e => by have := congrArg UScalar.val e; rw [hval_ep] at this; omega)]
      exact J.ep.buf bp hbp k hk
  have hntfn' : NtfnStateRel N Z.T (L.mem s1) σ1 := by
    refine ⟨fun q hq => ?_, fun t ht => ?_⟩
    · by_cases hqn : q = nf
      · rcases hqn.symm with rfl
        obtain ⟨x0, hx0, hr0⟩ := J.ntfn.ntfn nf hnf
        rw [hkn] at hx0; cases hx0
        refine ⟨{ ntfn with ntfnObj := .idleNtfn }, updKSc_same _ _ _, ?_⟩
        have hobj0 := hr0.obj; rw [hact] at hobj0
        have hval_wr : L.mem s1 (epTSA nf) = (L.mem s (epTSA nf) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64) :=
          L.mem_wr_same hal_ep
        have hst0 : stOf (L.mem s1) nf = 0#u64 := by
          unfold stOf; rw [hval_wr]
          apply u64_eq_of_bv_eqR; unfold obj.NTFN_IDLE
          exact bv_clear_lo2_and3 (L.mem s (epTSA nf)).bv
        have hq0 : qOf (L.mem s1) nf = qOf (L.mem s) nf := by
          unfold qOf
          have hhead : L.mem s1 (epHeadA nf) = L.mem s (epHeadA nf) := by
            have hh0 : epHeadA nf = nf := by unfold epHeadA layout.ep.HEAD; exact wa_zeroR nf
            rw [hh0]
            exact mem_wr_neA hal_ep (by unfold Aligned; omega) (by
              intro e; have := congrArg UScalar.val e; rw [hval_ep] at this; omega)
          have htail : L.mem s1 (epTSA nf) &&& ~~~3#u64 = L.mem s (epTSA nf) &&& ~~~3#u64 := by
            rw [hval_wr]; apply u64_eq_of_bv_eqR; unfold obj.NTFN_IDLE
            exact bv_clear_lo2_andnot3 (L.mem s (epTSA nf)).bv
          rw [hhead, htail]
        have hneq_off : ∀ o : U64, o.val < 64 → o.val % 8 = 0 → o.val ≠ 8 → L.mem s1 (wa nf o) = L.mem s (wa nf o) := fun o ho ho8 hne8 =>
          mem_wr_neA hal_ep (aligned_wa (by unfold Aligned; omega) o ho8) (by
            intro e; have := congrArg UScalar.val e
            rw [hval_ep, wa_valP, Nat.mod_eq_of_lt (by omega)] at this; omega)
        have hnb : L.mem s1 (nBoundA nf) = L.mem s (nBoundA nf) := by rw [nBoundA_eq]; exact hneq_off 24#u64 (by decide) (by decide) (by decide)
        have hns : L.mem s1 (nScA nf) = L.mem s (nScA nf) := by rw [nScA_eq]; exact hneq_off 32#u64 (by decide) (by decide) (by decide)
        have hht_ep : ∀ t ∈ Z.T, L.mem s1 (nextA .Ep t) = L.mem s (nextA .Ep t) ∧ L.mem s1 (prevA .Ep t) = L.mem s (prevA .Ep t) := fun t ht =>
          ⟨by rw [nextEp_eq]; exact hTcbEq t ht 3496#u64 (by decide) (by decide),
           by rw [prevEp_eq]; exact hTcbEq t ht 3504#u64 (by decide) (by decide)⟩
        refine ⟨⟨hst0, by rw [hq0]; exact ⟨hobj0.2.1.nodup, hobj0.2.1.mem, hobj0.2.1.head, hobj0.2.1.last, hobj0.2.1.seg.congr fun y hy => ⟨(hht_ep y (hobj0.2.1.mem y hy)).2, (hht_ep y (hobj0.2.1.mem y hy)).1⟩⟩⟩,
          (by rw [hnb]; exact hr0.bound), (by rw [hnb]; exact hr0.bound_mem), (by rw [hns]; exact hr0.sc)⟩
      · obtain ⟨x, hx, hr⟩ := J.ntfn.ntfn q hq
        have hne : specPtr q ≠ specPtr nf := fun e => hqn (specPtr_inj e)
        have hqH : H q = some .ntfn := J.utIpc.ntfn q hq
        have hqAl : q.val % 64 = 0 := J.sys.ent.heap.align q .ntfn hqH
        have hqFit : q.val + 64 ≤ 2 ^ 64 := J.sys.ent.heap.fits q .ntfn hqH
        have hqw : ∀ o : U64, o.val < 64 → o.val % 8 = 0 → L.mem s1 (wa q o) = L.mem s (wa q o) := fun o ho ho8 => by
          have hev : (wa q o).val = q.val + o.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
          exact hNonNtfn q .ntfn hqH (fun _ => hqn) (wa q o) (aligned_wa (by unfold Aligned; omega) o ho8) (by omega) (by change _ < q.val + 64; omega)
        refine ⟨x, by rw [updKSc_other _ hne]; exact hx, ?_⟩
        have hstq : stOf (L.mem s1) q = stOf (L.mem s) q := by unfold stOf; rw [epTSA_eq q, hqw 8#u64 (by decide) (by decide)]
        have hqq : qOf (L.mem s1) q = qOf (L.mem s) q := by
          unfold qOf; rw [show epHeadA q = wa q 0#u64 from by unfold epHeadA layout.ep.HEAD; rfl, hqw 0#u64 (by decide) (by decide),
                          epTSA_eq q, hqw 8#u64 (by decide) (by decide)]
        have hbq : L.mem s1 (nBadgeA q) = L.mem s (nBadgeA q) := by rw [nBadgeA_eq]; exact hqw 16#u64 (by decide) (by decide)
        have hbdq : L.mem s1 (nBoundA q) = L.mem s (nBoundA q) := by rw [nBoundA_eq]; exact hqw 24#u64 (by decide) (by decide)
        have hscq : L.mem s1 (nScA q) = L.mem s (nScA q) := by rw [nScA_eq]; exact hqw 32#u64 (by decide) (by decide)
        have ht_ep : ∀ t ∈ Z.T, L.mem s1 (nextA .Ep t) = L.mem s (nextA .Ep t) ∧ L.mem s1 (prevA .Ep t) = L.mem s (prevA .Ep t) := fun t ht =>
          ⟨by rw [nextEp_eq]; exact hTcbEq t ht 3496#u64 (by decide) (by decide),
           by rw [prevEp_eq]; exact hTcbEq t ht 3504#u64 (by decide) (by decide)⟩
        refine ⟨?_, (by rw [hbdq]; exact hr.bound), (by rw [hbdq]; exact hr.bound_mem), (by rw [hscq]; exact hr.sc)⟩
        cases ho : x.ntfnObj with
        | idleNtfn =>
          have h0 := hr.obj; rw [ho] at h0
          exact ⟨(by rw [hstq]; exact h0.1), (by rw [hqq]; exact ⟨h0.2.nodup, h0.2.mem, h0.2.head, h0.2.last, h0.2.seg.congr fun y hy => ⟨(ht_ep y (h0.2.mem y hy)).2, (ht_ep y (h0.2.mem y hy)).1⟩⟩)⟩
        | activeNtfn b =>
          have h0 := hr.obj; rw [ho] at h0
          exact ⟨(by rw [hstq]; exact h0.1), (by rw [hqq]; exact ⟨h0.2.1.nodup, h0.2.1.mem, h0.2.1.head, h0.2.1.last, h0.2.1.seg.congr fun y hy => ⟨(ht_ep y (h0.2.1.mem y hy)).2, (ht_ep y (h0.2.1.mem y hy)).1⟩⟩), (by rw [hbq]; exact h0.2.2)⟩
        | waitingNtfn xs =>
          have h0 := hr.obj; rw [ho] at h0
          obtain ⟨hs0, ys, hne_y, hxs, hqr, hblk_y⟩ := h0
          refine ⟨(by rw [hstq]; exact hs0), ys, hne_y, hxs, (by rw [hqq]; exact ⟨hqr.nodup, hqr.mem, hqr.head, hqr.last, hqr.seg.congr fun y hy => ⟨(ht_ep y (hqr.mem y hy)).2, (ht_ep y (hqr.mem y hy)).1⟩⟩), fun y hy => ?_⟩
          have hyT := hqr.mem y hy
          have hb0 := hblk_y y hy
          exact ⟨(by rw [stA_eq_wa, hTcbEq y hyT 3328#u64 (by decide) (by decide), ← stA_eq_wa]; exact hb0.1),
                 (by rw [tBlockA_eq, hTcbEq y hyT 3336#u64 (by decide) (by decide), ← tBlockA_eq]; exact hb0.2)⟩
    · obtain ⟨x, hx, hr⟩ := J.ntfn.tcb t ht
      have hne : specPtr t ≠ specPtr nf := fun e => by rw [e, hkn] at hx; cases hx
      refine ⟨x, by rw [updKSc_other _ hne]; exact hx,
        ⟨(by rw [stA_eq_wa, hTcbEq t ht 3328#u64 (by decide) (by decide), ← stA_eq_wa]; exact hr.st),
         (fun n0 hn0 => by rw [tBlockA_eq, hTcbEq t ht 3336#u64 (by decide) (by decide), ← tBlockA_eq]; exact hr.blk n0 hn0),
         (by rw [badgeRegA_eq_256, hTcbEq t ht 256#u64 (by decide) (by decide), ← badgeRegA_eq_256]; exact hr.badge),
         (by rw [prioA_eq', hTcbEq t ht 3448#u64 (by decide) (by decide), ← prioA_eq']; exact hr.prio)⟩⟩
  have hreply' : ReplyStackRelA (L.mem s1) Rp Z.C σ1 (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c hc y k h => by
      have hne : scNameA m c ≠ specPtr nf := fun e => by rw [e, hkn] at h; cases h
      exact ⟨y, k, by rw [updKSc_other _ hne]; exact h, rfl⟩) (fun r hr x h => by
      have hne : specPtr r ≠ specPtr nf := fun e => by rw [e, updKSc_same] at h; cases h
      exact ⟨x, by rwa [updKSc_other _ hne] at h, rfl⟩)
    have hrH : H r = some .reply := J.utIpc.reply r hr
    have hrAl : r.val % 32 = 0 := J.sys.ent.heap.align r .reply hrH
    have hrFit : r.val + 32 ≤ 2 ^ 64 := J.sys.ent.heap.fits r .reply hrH
    have hrw : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s1 (wa r o) = L.mem s (wa r o) := fun o ho ho8 => by
      have hev : (wa r o).val = r.val + o.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
      exact hNonNtfn r .reply hrH (fun h => by cases h) (wa r o) (aligned_wa (by unfold Aligned; omega) o ho8) (by omega) (by change _ < r.val + 32; omega)
    exact ⟨hrw _ (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT]),
           hrw _ (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV])⟩
  have hbuf' : BufCover st Z.T Bf s1 σ1 := by
    intro u hu y b sb v hy hb hl
    have hne : specPtr u ≠ specPtr nf := fun e => by rw [e, updKSc_same] at hy; cases hy
    rw [updKSc_other _ hne] at hy
    have hib : IbSame (L := L) s s1 u :=
      ⟨hTcbEq u hu _ (by simp) (by simp),
       by rw [sbWordA_eq]; exact hTcbEq u hu _ (by simp) (by simp),
       by rw [sbWordA8_eq]; exact hTcbEq u hu _ (by simp) (by simp)⟩
    rw [lookup_ipc_buffer_sameA hib] at hl
    exact J.bufCover u hu y b sb v hy hb hl
  have hbufAl' : UtBufAlA Z.T σ1 := fun u hu z hz => by
    have hne : specPtr u ≠ specPtr nf := fun e => by rw [e, updKSc_same] at hz; cases hz
    rw [updKSc_other _ hne] at hz; exact J.bufAl u hu z hz
  have hidle' : IdleNoFaultA m σ1 := fun c hc => by
    obtain ⟨x0, hx0, hf⟩ := J.idleNoFault c hc
    have hne : m.idleThreadOf c ≠ specPtr nf := fun e => by rw [e, hkn] at hx0; cases hx0
    exact ⟨x0, by rw [updKSc_other _ hne]; exact hx0, hf⟩
  have hmcp' : McpRelA Z.T m (L.mem s1) σ1 := fun u hu => by
    obtain ⟨y, hy, hm, hf⟩ := J.mcp u hu
    have hne : specPtr u ≠ specPtr nf := fun e => by rw [e, hkn] at hy; cases hy
    refine ⟨y, by rw [updKSc_other _ hne]; exact hy,
      by unfold mcpA; rw [hTcbEq u hu 3440#u64 (by decide) (by decide)]; exact hm,
      fun hni => by have := hf hni; unfold FlagsOkA at this ⊢; unfold flagsA; rwa [hTcbEq u hu 3456#u64 (by decide) (by decide)]⟩
  have hyr' : YieldRelA Z.T Z.C m (L.mem s1) σ1 := by
    have hye : ∀ u ∈ Z.T, L.mem s1 (yieldA u) = L.mem s (yieldA u) := fun u hu => by
      unfold yieldA; exact hTcbEq u hu 3472#u64 (by decide) (by decide)
    refine ⟨fun u hu => ?_, fun u hu h => ?_, fun c hcc y k h p hp => ?_⟩
    · obtain ⟨y, hy, e⟩ := J.yieldRel.tcb u hu
      have hne : specPtr u ≠ specPtr nf := fun eq => by rw [eq, hkn] at hy; cases hy
      exact ⟨y, by rw [updKSc_other _ hne]; exact hy, by rw [hye u hu]; exact e⟩
    · rw [hye u hu] at h ⊢
      obtain ⟨hC, y, k, hy, e⟩ := J.yieldRel.toSc u hu h
      have hne : scNameA m (L.mem s (yieldA u)) ≠ specPtr nf := fun eq => by rw [eq, hkn] at hy; cases hy
      exact ⟨hC, y, k, by rw [updKSc_other _ hne]; exact hy, e⟩
    · have h0 : σ.kheap (scNameA m c) = some (.schedContext y k) := by
        by_cases e : scNameA m c = specPtr nf
        · rw [e, updKSc_same] at h; cases h
        · rwa [updKSc_other _ e] at h
      obtain ⟨u, hu, e1, e2⟩ := J.yieldRel.frm c hcc y k h0 p hp
      exact ⟨u, hu, e1, by rw [hye u hu]; exact e2⟩
  exact ⟨hep', hntfn', hreply', hbuf', hbufAl', hidle', hmcp', hyr'⟩

private theorem ntfn_set_idle_sinvA
    (hsinv : SInvXA σ m n) {nf : U64} {ntfn : Notification}
    (hkn : σ.kheap (specPtr nf) = some (.notification ntfn)) :
    SInvXA (updKSc σ (specPtr nf) (.notification { ntfn with ntfnObj := .idleNtfn })) m n := by
  let σ1 := updKSc σ (specPtr nf) (.notification { ntfn with ntfnObj := .idleNtfn })
  have hSSm1 : SchedSameA σ σ1 :=
    { kh := fun q ko hko => by
        have hne : ∀ y, ko ≠ .notification y := fun y e => by
          rcases hko with ⟨_, e'⟩ | ⟨_, _, e'⟩ <;> rw [e] at e' <;> cases e'
        constructor
        · intro h
          by_cases e : q = specPtr nf
          · rw [e, updKSc_same] at h; exact absurd (Option.some.inj h).symm (hne _)
          · rwa [updKSc_other _ e] at h
        · intro h
          rw [updKSc_other _ (fun e => by rw [e, hkn] at h; exact hne _ (Option.some.inj h).symm)]
          exact h
      cur := rfl, idle := rfl, csc := rfl, rq := rfl, rls := rfl, time := rfl, cons := rfl }
  have hirqN1 : SpecIrqA σ1 := by
    have hct : ∀ n0 p, capTableAt n0 p σ1 ↔ capTableAt n0 p σ := fun n0 p => by
      unfold capTableAt; by_cases e : p = specPtr nf
      · subst e; simp [σ1, updKSc, hkn]
      · simp [σ1, updKSc, Function.update_of_ne e]
    have hcapK : ∀ q ob b a', σ1.kheap q = some ob → capOf ob b = some a' → σ.kheap q = some ob := fun q ob b a' h hc' => by
      by_cases e : q = specPtr nf
      · rw [e, updKSc_same] at h; cases h; cases hc'
      · rwa [updKSc_other _ e] at h
    obtain ⟨⟨⟨hinj, hcn⟩, hdom⟩, hsl, href⟩ := hsinv.irqN
    exact ⟨⟨⟨hinj, fun irq hi => (hct _ _).2 (hcn irq hi)⟩, fun irq hi n0 hn0 => hdom irq hi n0 ((hct _ _).1 hn0)⟩,
      fun irq hi o b a' h hc => hsl irq hi o b a' (hcapK _ _ _ _ h hc) hc,
      fun p o b a' h hc => href p o b a' (hcapK _ _ _ _ h hc) hc⟩
  exact hsinv.of_spec hSSm1 rfl hirqN1

private theorem ntfn_set_idle_sidleA
    (hsidle : SIdleA σ m n) {nf : U64} {ntfn : Notification}
    (hkn : σ.kheap (specPtr nf) = some (.notification ntfn)) :
    SIdleA (updKSc σ (specPtr nf) (.notification { ntfn with ntfnObj := .idleNtfn })) m n := by
  have hcap1 : ∀ sl, specCapAtA (updKSc σ (specPtr nf) (.notification { ntfn with ntfnObj := .idleNtfn })) sl = specCapAtA σ sl := fun sl => by
    unfold specCapAtA; by_cases e : sl.1 = specPtr nf
    · rw [e, updKSc_same, hkn]
    · rw [updKSc_other _ e]
  exact
    { f3 := fun c hc => let ⟨x, hx, hs⟩ := hsidle.f3 c hc; ⟨x, by rw [updKSc_other _ (fun e => by rw [e, hkn] at hx; cases hx)]; exact hx, hs⟩
      f4 := fun y k hy => hsidle.f4 y k (by rwa [updKSc_other _ (fun e => by rw [e, updKSc_same] at hy; cases hy)] at hy)
      f5 := fun p y k hy => hsidle.f5 p y k (by rwa [updKSc_other _ (fun e => by rw [e, updKSc_same] at hy; cases hy)] at hy)
      f6 := hsidle.f6.of_eq hcap1
      f7 := fun y k hy => hsidle.f7 y k (by rwa [updKSc_other _ (fun e => by rw [e, updKSc_same] at hy; cases hy)] at hy)
      idleSlot := fun c hc => by
        have h0 := hsidle.idleSlot c hc
        have hne : m.idleThreadOf c ≠ specPtr nf := fun e => by obtain ⟨x, hx, -⟩ := hsidle.f3 c hc; rw [e, hkn] at hx; cases hx
        unfold vtCapA at h0 ⊢; rwa [updKSc_other _ hne]
      idleBound := fun c hc => by
        have h0 := hsidle.idleBound c hc
        have hne : m.idleThreadOf c ≠ specPtr nf := fun e => by obtain ⟨x, hx, -⟩ := hsidle.f3 c hc; rw [e, hkn] at hx; cases hx
        unfold vcpuOfA at h0 ⊢; rwa [updKSc_other _ hne] }

private theorem ntfn_set_idle_svA
    (hSV : SchedValidA σ) {nf : U64} {ntfn : Notification}
    (hkn : σ.kheap (specPtr nf) = some (.notification ntfn)) :
    SchedValidA (updKSc σ (specPtr nf) (.notification { ntfn with ntfnObj := .idleNtfn })) :=
  hSV.congr rfl rfl rfl rfl rfl rfl
    (fun p y k hy => by rw [updKSc_other _ (fun e => by rw [e, hkn] at hy; cases hy)]; exact hy)
    (fun t x hx => ⟨x, by rw [updKSc_other _ (fun e => by rw [e, hkn] at hx; cases hx)]; exact hx, rfl⟩)
    (fun t x hx => ⟨x, by rwa [updKSc_other _ (fun e => by rw [e, updKSc_same] at hx; cases hx)] at hx, rfl, rfl⟩)

private theorem ntfn_set_idle_rvA {ar : machine.Arch A} {nA : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    {nf : U64} {ntfn : Notification}
    (hkn : σ.kheap (specPtr nf) = some (.notification ntfn))
    {badge : Fl4SpecA64.Word} (hact : ntfn.ntfnObj = .activeNtfn badge)
    (hTcbEq : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem (L.wr s (epTSA nf) ((L.mem s (epTSA nf) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))) (wa t o) = L.mem s (wa t o)) :
    let s1 := L.wr s (epTSA nf) ((L.mem s (epTSA nf) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))
    let σ1 := updKSc σ (specPtr nf) (.notification { ntfn with ntfnObj := .idleNtfn })
    RunVcpuInv st Z.T s1 ∧ BlkQueuedA Z.T E N (L.mem s1) σ1 := by
  intro s1 σ1
  have hrv' : RunVcpuInv st Z.T s1 := fun t ht hne => by
    unfold runVcpuA at hne; rw [hTcbEq t ht 3672#u64 (by simp) (by simp)] at hne
    rw [stA_eq_wa, hTcbEq t ht 3328#u64 (by simp) (by simp), ← stA_eq_wa]; exact J.runVcpu t ht hne
  have hbq' : BlkQueuedA Z.T E N (L.mem s1) σ1 :=
    ⟨fun t ht x hx e he => by
       have hne : specPtr t ≠ specPtr nf := fun eq => by rw [eq, updKSc_same] at hx; cases hx
       rw [updKSc_other _ hne] at hx
       obtain ⟨hE, y, hy, hm⟩ := J.blkQ.ep t ht x hx e he
       have hne_e : e ≠ specPtr nf := fun eq => by rw [eq, hkn] at hy; cases hy
       exact ⟨by rw [tBlockA_eq, hTcbEq t ht 3336#u64 (by simp) (by simp), ← tBlockA_eq]; exact hE,
              y, by rw [updKSc_other _ hne_e]; exact hy, hm⟩,
     fun t ht x hx p hp => by
       have hne : specPtr t ≠ specPtr nf := fun eq => by rw [eq, updKSc_same] at hx; cases hx
       rw [updKSc_other _ hne] at hx
       obtain ⟨hN, y, q, hy, ho, hm⟩ := J.blkQ.ntfn t ht x hx p hp
       have hne_p : p ≠ specPtr nf := fun eq => by
         rw [eq, hkn] at hy; cases hy; rw [hact] at ho; exact absurd ho (by intro h; cases h)
       exact ⟨by rw [tBlockA_eq, hTcbEq t ht 3336#u64 (by simp) (by simp), ← tBlockA_eq]; exact hN,
              y, q, by rw [updKSc_other _ hne_p]; exact hy, ho, hm⟩⟩
  exact ⟨hrv', hbq'⟩

private theorem ntfn_set_idle_syslA {ar : machine.Arch A} {nA : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    {nf : U64} (hnfH : H nf = some .ntfn)
    (hal_ep : Aligned (epTSA nf)) (hval_ep : (epTSA nf).val = nf.val + 8)
    (hw_ipc : IpcObjWA N E Rp (epTSA nf))
    (w' : WritesIn st s (L.wr s (epTSA nf) ((L.mem s (epTSA nf) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))) (fun b => b = epTSA nf))
    (hei2 : L.idleW (L.wr s (epTSA nf) ((L.mem s (epTSA nf) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))) = L.idleW s)
    (hNonNtfn : ∀ p k, H p = some k → (k = .ntfn → p ≠ nf) →
      ∀ b, Aligned b → p.val ≤ b.val → b.val < p.val + 2 ^ k.bits →
      L.mem (L.wr s (epTSA nf) ((L.mem s (epTSA nf) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))) b = L.mem s b)
    (hTcbEq : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem (L.wr s (epTSA nf) ((L.mem s (epTSA nf) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))) (wa t o) = L.mem s (wa t o)) :
    let s1 := L.wr s (epTSA nf) ((L.mem s (epTSA nf) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))
    SysL st H Z.Cs OS ia ie s1 ∧ SymL st H Z.Cs s1 := by
  intro s1
  have kb : L.ksb s1 = L.ksb s := w'.1
  obtain ⟨Pt_n, Ub_n, Pp_n, Tb_n, Hr_n, Te_n, Kt_n, Lv_n, Re_n, bits_n, KLv_n, W_n⟩ := J7A.unp J.j7
  have hB : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := J.sys.ent.bxi.blk
  have h0 : H 0#u64 = none := J.sys.sysl.ly.h0
  have V := J.vcOK W_n J.vcOS
  have vty := J.vcTy W_n V.bcov
  have hW : ∀ b, VcW Z.V b → b ∈ H.omega ∧ b ∉ H.frame := fun b ⟨v, hv, o, ho, h8, e⟩ => by
    subst e; exact ⟨(vty.obj v hv).1 o ho h8 |>.2.1, (vty.obj v hv).1 o ho h8 |>.2.2⟩
  have hSus : WritesIn st s s1 (SusW st H Z.Cs Z.V s) :=
    w'.mono fun _ hb => hb ▸ Or.inl (Or.inl (K8.kw_ep (show nf ∈ EH H from Or.inr hnfH) (Or.inr rfl)))
  have hLvF : LvF st H.tcbs Z.Cs H.replies H.scs H.ntfns LvX.none s s1 :=
    { ksb := kb, cpu := w'.2.1, idle := hei2
      hd := fun c hc => by
        have nd := J.sq.nodes c hc
        have hdb : layout.node.DEBUG_TCBS.val < 4288 := by unfold layout.node.DEBUG_TCBS; decide
        have hdb8 : layout.node.DEBUG_TCBS.val % 8 = 0 := by unfold layout.node.DEBUG_TCBS; decide
        rw [nodeAt_of_ksb kb]
        have hnv := nodeAt_val nd hdb
        exact mem_wr_neA hal_ep (nodeAt_aligned nd hdb hdb8) (fun e => by
          have hk := J.ipc_ksA hw_ipc
          have hc128 : c.val < 128 := by
            obtain ⟨nn, -, hkn', pcs⟩ := J.sr.toSchedSRN.csN; have := (pcs c).1 hc; omega
          have hv := congrArg UScalar.val e; rw [hnv] at hv; unfold LawfulStore.nodeBase at hv; unfold ksSizeA at hk; omega)
      t := fun y hy K hK _ => by
        have hyT : y ∈ Z.T := J.tcbs.symm ▸ hy
        have hK1 : K.val < 4096 ∧ K.val % 8 = 0 := by unfold LvO at hK; rcases hK with h | h | h | h | h | h | h | h <;> omega
        exact hTcbEq y hyT K hK1.1 hK1.2
      c := fun c hc o ho _ => by
        obtain ⟨z, hz⟩ : ∃ z, H c = some (.sc z) := hc
        have hmin := J.sys.ent.heap.scmin c z hz
        have hpow : 128 ≤ 2 ^ z := by have : 2 ^ 7 ≤ 2 ^ z := Nat.pow_le_pow_right (by omega) hmin; simpa using this
        have hft := J.sys.ent.heap.fits c (.sc z) hz; have hal := J.sys.ent.heap.align c (.sc z) hz
        have h8 : 8 ∣ 2 ^ z := Nat.pow_dvd_pow 2 (by omega : 3 ≤ z)
        have hc8 : c.val % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans h8 (Nat.dvd_iff_mod_eq_zero.mpr hal))
        have ho1 : o.val < 128 ∧ o.val % 8 = 0 := by unfold LvSO at ho; rcases ho with h | h | h | h | h <;> omega
        have hev : (wa c o).val = c.val + o.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by change c.val + 2 ^ z ≤ 2 ^ 64 at hft; omega)
        exact hNonNtfn c (.sc z) hz (fun h => by cases h) (wa c o) (aligned_wa hc8 o ho1.2) (by omega) (by change (wa c o).val < c.val + 2 ^ z; omega)
      n := fun nu hnu o ho _ => by
        have hft := J.sys.ent.heap.fits nu .ntfn hnu; have hal := J.sys.ent.heap.align nu .ntfn hnu
        change nu.val + 64 ≤ 2 ^ 64 at hft; change nu.val % 64 = 0 at hal
        have ho1 : o.val < 64 ∧ o.val % 8 = 0 ∧ o.val ≠ 8 := by unfold LvNO at ho; rcases ho with h | h <;> omega
        have hev : (wa nu o).val = nu.val + o.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
        by_cases hnn : nu = nf
        · subst hnn
          exact mem_wr_neA hal_ep (aligned_wa (by unfold Aligned; omega) o ho1.2.1) (fun e => by
            have := congrArg UScalar.val e; rw [hval_ep, hev] at this; omega)
        · exact hNonNtfn nu .ntfn hnu (fun _ => hnn) (wa nu o) (aligned_wa (by unfold Aligned; omega) o ho1.2.1) (by omega) (by change (wa nu o).val < nu.val + 64; omega)
      r := fun r hr o ho _ => by
        have hft := J.sys.ent.heap.fits r .reply hr; have hal := J.sys.ent.heap.align r .reply hr
        change r.val + 32 ≤ 2 ^ 64 at hft; change r.val % 32 = 0 at hal
        have ho1 : o.val < 32 ∧ o.val % 8 = 0 := by unfold LvRO at ho; rcases ho with h | h | h <;> omega
        have hev : (wa r o).val = r.val + o.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
        exact hNonNtfn r .reply hr (fun h => by cases h) (wa r o) (aligned_wa (by unfold Aligned; omega) o ho1.2) (by omega) (by change (wa r o).val < r.val + 32; omega) }
  have hEpM : EpM st H s s1 := by
    refine ⟨fun e he hne => ?_, fun nu hnu h1 => ?_⟩
    · have hft := J.sys.ent.heap.fits e .ep he; have hal := J.sys.ent.heap.align e .ep he
      change e.val + 16 ≤ 2 ^ 64 at hft; change e.val % 16 = 0 at hal
      have he8 : (epTSA e).val = e.val + 8 := by rw [epTSA_eq, wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
      have heq : L.mem s1 (epTSA e) = L.mem s (epTSA e) :=
        hNonNtfn e .ep he (fun h => by cases h) (epTSA e) (by unfold Aligned; omega) (by omega) (by change (epTSA e).val < e.val + 16; omega)
      rwa [LawfulStore.epState, heq] at hne
    · by_cases hnn : nu = nf
      · subst nu
        have h0_nf : L.epState s1 nf = 0#u64 := by
          rw [LawfulStore.epState, L.mem_wr_same hal_ep]
          apply u64_eq_of_bv_eqR; unfold obj.NTFN_IDLE
          exact bv_clear_lo2_and3 (L.mem s (epTSA nf)).bv
        rw [h0_nf] at h1; exact absurd h1 (by decide)
      · have hft := J.sys.ent.heap.fits nu .ntfn hnu; have hal := J.sys.ent.heap.align nu .ntfn hnu
        change nu.val + 64 ≤ 2 ^ 64 at hft; change nu.val % 64 = 0 at hal
        have hn8 : (epTSA nu).val = nu.val + 8 := by rw [epTSA_eq, wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
        have heq : L.mem s1 (epTSA nu) = L.mem s (epTSA nu) :=
          hNonNtfn nu .ntfn hnu (fun _ => hnn) (epTSA nu) (by unfold Aligned; omega) (by omega) (by change (epTSA nu).val < nu.val + 64; omega)
        rwa [LawfulStore.epState, heq] at h1
  have d : DMB st H Z.Cs Z.V OS s 0#u64 0#u64 s s1 :=
    (DMR.ofNoneE hB h0 J.symL J.sys.sysl.vr hSus hLvF hEpM).toU.toB
  have hp0 : ∀ k, H 0#u64 = some k → ∃ y ∈ OS, NamesA (capA st s y) 0#u64 k := fun k hk => by rw [h0] at hk; cases hk
  exact SysL.dfMDB J.sys.ent.heap J.sys.ent.os V (fun b hb => (hW b hb).1) hB J.ap.sca hp0 hp0 J.sys.sysl d

set_option maxHeartbeats 800000 in
/-- Step 4a of `vcpu.check`: clear an active notification's state word (`epTSA nf`) to `NTFN_IDLE`
on `JStage3A` via `JStage3A.of_stepFinA` (NO `SActA σ` required — valid when `curThread` is in
`.ext .runningVM`). -/
theorem ntfn_set_idle_stage3A {ar : machine.Arch A} {nA : U64} {Ub : Set U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (_R6 : VcpuRec6A st Z H OS Bf s σ)
    (_hVcP : VcPlacedA Z OS Ub (L.ksb s))
    {nf : U64} (hnf : nf ∈ N) {ntfn : Notification}
    (hkn : σ.kheap (specPtr nf) = some (.notification ntfn))
    {badge : Fl4SpecA64.Word} (hact : ntfn.ntfnObj = .activeNtfn badge) :
    let s1 := L.wr s (epTSA nf) ((L.mem s (epTSA nf) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))
    let σ1 := updKSc σ (specPtr nf) (.notification { ntfn with ntfnObj := .idleNtfn })
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s1 a σ1 m ∧
    (∀ u, σ1.schedulerAction ≠ .switchThread u) ∧
    VcpuRec6A st Z H OS Bf s1 σ1 ∧
    OSKeep st OS s s1 := by
  intro s1 σ1
  have hnfH : H nf = some .ntfn := J.utIpc.ntfn nf hnf
  have hnfAl : nf.val % 64 = 0 := J.sys.ent.heap.align nf .ntfn hnfH
  have hnfFit : nf.val + 64 ≤ 2 ^ 64 := J.sys.ent.heap.fits nf .ntfn hnfH
  have hep8 : epTSA nf = wa nf 8#u64 := epTSA_eq nf
  have hal_ep : Aligned (epTSA nf) := by rw [hep8]; exact aligned_wa (by unfold Aligned; omega) 8#u64 (by decide)
  have hval_ep : (epTSA nf).val = nf.val + 8 := by
    have h8 : (8#u64 : U64).val = 8 := rfl
    rw [hep8, wa_valP, h8]; exact Nat.mod_eq_of_lt (by omega)
  have hw_ipc : IpcObjWA N E Rp (epTSA nf) := Or.inl ⟨nf, hnf, by omega, by omega⟩
  have w' : WritesIn st s s1 (fun b => b = epTSA nf) :=
    ⟨L.ksb_wr _ _ _, L.cpu_wr _ _ _, fun q hqa hne => mem_wr_neA hal_ep hqa (fun e => hne e.symm)⟩
  have w : WritesIn st s s1 (SchedStepNWA (st := st) N E Rp Z m σ s) :=
    w'.mono fun b hb => Or.inr (hb ▸ hw_ipc)
  have hNonNtfn : ∀ p k, H p = some k → (k = .ntfn → p ≠ nf) →
      ∀ b, Aligned b → p.val ≤ b.val → b.val < p.val + 2 ^ k.bits → L.mem s1 b = L.mem s b := fun p k hp hne b hba hb1 hb2 => by
    have hnp : p ≠ nf := fun e => by subst e; rw [hnfH] at hp; cases hp; exact hne rfl rfl
    have hd := J.sys.ent.heap.disj nf .ntfn p k hnfH hp hnp.symm
    exact mem_wr_neA hal_ep hba (fun e => by
      have hv := congrArg UScalar.val e; rw [hval_ep] at hv; change nf.val + 64 ≤ p.val ∨ p.val + 2 ^ k.bits ≤ nf.val at hd; omega)
  have hTcbEq : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s1 (wa t o) = L.mem s (wa t o) := fun t ht o ho ho8 => by
    have htH : H t = some .tcb := by change t ∈ H.tcbs; rw [J.tcbs]; exact ht
    have hft := J.sys.ent.heap.fits t .tcb htH
    have hat := J.sys.ent.heap.align t .tcb htH
    have hev : (wa t o).val = t.val + o.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by change t.val + 4096 ≤ 2 ^ 64 at hft; omega)
    exact hNonNtfn t .tcb htH (fun h => by cases h) (wa t o) (aligned_wa (by unfold Aligned; change t.val % 4096 = 0 at hat; omega) o ho8)
      (by omega) (by change (wa t o).val < t.val + 4096; omega)
  have hHS : SpecSchedA σ σ1 :=
    { kh := fun p => by
        by_cases e : p = specPtr nf
        · subst e; exact Or.inr (Or.inr ⟨_, _, hkn, updKSc_same _ _ _, Or.inr (Or.inl ⟨ntfn, { ntfn with ntfnObj := .idleNtfn }, rfl, rfl⟩)⟩)
        · exact Or.inl (updKSc_other _ e)
      irqS := rfl, irqN := rfl, asid := rfl, vcur := rfl, cdt := rfl, orig := rfl }
  have hSSz : SSzA σ σ1 := fun p y k hp => by
    by_cases e : p = specPtr nf
    · rw [e, updKSc_same] at hp; cases hp
    · rw [updKSc_other _ e] at hp; exact ⟨y, hp⟩
  have hQk : QKeepA σ σ1 :=
    ⟨fun t y hy => by
       by_cases e : t = specPtr nf
       · rw [e, updKSc_same] at hy; cases hy
       · rw [updKSc_other _ e] at hy; exact ⟨y, hy, rfl⟩,
     fun p x hx => by
       by_cases e : p = specPtr nf
       · rw [e, updKSc_same] at hx; cases hx
       · rw [updKSc_other _ e] at hx; exact ⟨x, hx, List.Sublist.refl _⟩,
     fun p x hx => by
       by_cases e : p = specPtr nf
       · subst e; rw [updKSc_same] at hx; cases hx; exact ⟨ntfn, hkn, List.nil_sublist _⟩
       · rw [updKSc_other _ e] at hx; exact ⟨x, hx, List.Sublist.refl _⟩,
     fun p y k hy => by
       by_cases e : p = specPtr nf
       · rw [e, updKSc_same] at hy; cases hy
       · rw [updKSc_other _ e] at hy; exact ⟨y, k, hy, fun r => ⟨r, id⟩⟩,
     fun p y hy => by
       by_cases e : p = specPtr nf
       · rw [e, updKSc_same] at hy; cases hy
       · rw [updKSc_other _ e] at hy; exact ⟨y, hy, id⟩,
     DomKeepA.ofKey rfl⟩
  obtain ⟨-, hB0, hX0, hSg0, hS0⟩ := J.sys.ent.bxi
  have hst_act : L.epState s nf = 2#u64 := by
    obtain ⟨x0, hx0, hr0⟩ := J.ntfn.ntfn nf hnf
    rw [hkn] at hx0; cases hx0
    have hobj0 := hr0.obj; rw [hact] at hobj0
    exact hobj0.1
  obtain ⟨hsq', hB2, hX2, hS2, hSg2, -, -, -, hei2, -⟩ :=
    ntfn_idle_all J.sq hB0 hX0 hS0 hSg0 hnfH hst_act
  have hblk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 :=
    ⟨⟨Z.Q, Z.R, hsq'⟩, hB2, hX2, hS2, hSg2⟩
  have kb : L.ksb s1 = L.ksb s := w.1
  have hbxi' : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 :=
    ⟨hblk'.1, hblk'.2.1, hblk'.2.2.1, hblk'.2.2.2.2, hblk'.2.2.2.1⟩
  have hsr' : SchedSRA st Z m κ s1 σ1 := by
    have hS_step : SStepA σ σ1 :=
      { fix := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        act := rfl, rq := rfl, rel := rfl
        sc := fun u x k hx => by
          have hne : u ≠ specPtr nf := fun e => by rw [e, hkn] at hx; cases hx
          exact updKSc_other _ hne
        tcb := fun u x hx => by
          have hne : u ≠ specPtr nf := fun e => by rw [e, hkn] at hx; cases hx
          exact ⟨x, by rw [updKSc_other _ hne]; exact hx, rfl, rfl, rfl⟩
        scBack := fun u x k hx => by
          have hne : u ≠ specPtr nf := fun e => by rw [e, updKSc_same] at hx; cases hx
          exact (updKSc_other _ hne).symm
        tcbBack := fun u y hy => by
          have hne : u ≠ specPtr nf := fun e => by rw [e, updKSc_same] at hy; cases hy
          exact ⟨y, by rwa [updKSc_other _ hne] at hy⟩
        ntfnBack := fun u y hy => by
          by_cases e : u = specPtr nf
          · subst e; rw [updKSc_same] at hy; cases hy; exact ⟨ntfn, hkn, rfl⟩
          · exact ⟨y, by rwa [updKSc_other _ e] at hy, rfl⟩ }
    have hNB : NoBlockESc σ σ1 := fun u x y hx hy => by
      have hne : u ≠ specPtr nf := fun e => by rw [e, hkn] at hx; cases hx
      rw [updKSc_other _ hne, hx] at hy; cases hy; exact Or.inl ⟨rfl, id⟩
    refine J.sr.stable w' (fun b hb => ?_) hS_step hNB
    subst hb
    rintro (⟨c, hc', o, ho, e⟩ | e | e | ⟨u, hu, K, hK, e⟩ | h)
    · have hn := J.sr.node_in hc' ho
      have hk := J.ipc_ksA hw_ipc
      rw [← e] at hn; omega
    · have hk := J.ipc_ksA hw_ipc
      have hfit := J.sr.ksFit
      have h8 : (wa (L.ksb s) 8#u64).val = (L.ksb s).val + 8 := by
        rw [wa_valm, show (8#u64 : U64).val = 8 by simp]; unfold ksSizeA at hfit; exact Nat.mod_eq_of_lt (by omega)
      rw [e, h8] at hk; unfold ksSizeA at hk; omega
    · have hk := J.ipc_ksA hw_ipc
      have hfit := J.sr.ksFit
      have h16 : (wa (L.ksb s) 16#u64).val = (L.ksb s).val + 16 := by
        rw [wa_valm, show (16#u64 : U64).val = 16 by simp]; unfold ksSizeA at hfit; exact Nat.mod_eq_of_lt (by omega)
      rw [e, h16] at hk; unfold ksSizeA at hk; omega
    · have huH : H u = some .tcb := by change u ∈ H.tcbs; rw [J.tcbs]; exact hu
      have k4 : K.val < 4096 := by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have hfit := (J.sr.core.tcbs u hu).fits
      have hv : (wa u K).val = u.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact J.ipc_off_hobjA (v := u) (kv := .tcb) huH (by simp)
        ⟨by rw [e, hv]; omega, by rw [e, hv]; simp only [HKind.bits]; omega⟩ hw_ipc
    · have := J.sr.scp.th_out h (J.ipcPlace.notification nf hnf)
      simp only [ObjKindA.size] at this; omega
  have hscCov' : ScCovA Z.C m σ1 := fun q z k h => by
    obtain ⟨z', hz⟩ := hSSz q z k h; exact J.scCov q z' k hz
  obtain ⟨hep', hntfn', hreply', hbuf', hbufAl', hidle', hmcp', hyr'⟩ :=
    ntfn_set_idle_ipcA J hnf hnfH hnfAl hnfFit hkn hact hal_ep hval_ep hNonNtfn hTcbEq
  have hsinv1 := ntfn_set_idle_sinvA J.sinv hkn
  have hsidle1 := ntfn_set_idle_sidleA J.sidle hkn
  have hSV1 := ntfn_set_idle_svA J.schedValid hkn
  obtain ⟨hrv', hbq'⟩ := ntfn_set_idle_rvA J hkn hact hTcbEq
  obtain ⟨sysl1, symL1⟩ := ntfn_set_idle_syslA J hnfH hal_ep hval_ep hw_ipc w' hei2 hNonNtfn hTcbEq
  have osk1 : OSKeep st OS s s1 := J.osKeep_stepNA w
  have hj7_1 : J7A st (J7R2A st ar nA) Z H OS s1 σ1 m :=
    J7PpKA.keep (st := st) Z H OS s s1 σ σ1 m J.j7 kb osk1 (fun Pt Ub vr b hb =>
      w.mem_eq (vr.al b hb) (by
        by_cases ha : AsW (L.ksb s) b
        · obtain ⟨o, o1, o2, -, e⟩ := ha
          have ev : b.val = (L.ksb s).val + o.val := by rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by have := J.sys.ent.ksw; omega)
          exact J.asid_offStepNA (by omega) (by omega)
        · exact J.vsr_offStepNA vr hb ha))
  have huser1 : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s1 :=
    J.sys.ent.user.ksb kb
  have J1 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s1 a σ1 m :=
    JStage3A.of_stepFinA (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) J
      w hHS hSSz hQk rfl (fun _ _ => rfl) hbxi' sysl1 symL1 huser1 hj7_1 hsr'
      hep' hntfn' hreply' hbuf' hbufAl' hidle' hmcp' hyr' hsinv1 hsidle1 hrv' hbq' hSV1
  exact ⟨J1, hNoSw, J1.vcpuRec6A, osk1⟩

set_option maxHeartbeats 600000 in
/-- Step 4 of `decode_run`: `vcpu.check` when `ct` is in `TS_RUNNING_VM` with `runVcpuA ct ≠ 0`
refines `fl4VcpuCheck` on `JStage3A` (zero `FrameMemRelA`; NO `SActA σ`). -/
theorem vcpu_check_running_vm_stage3A {ar : machine.Arch A} {nA : U64} {Ub : Set U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (R6 : VcpuRec6A st Z H OS Bf s σ)
    (hVcP : VcPlacedA Z OS Ub (L.ksb s))
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    {ct : U64} (hct : ct ∈ Z.T)
    (hvm : L.mem s (stA ct) = sched.TS_RUNNING_VM)
    (hrv_nz : L.mem s (runVcpuA ct) ≠ 0#u64) :
    vcpu.check st ar s a ct ⦃ res =>
      ∃ (hw' : HwRootA) (σ' : Fl4SpecA64.State Unit),
        fl4VcpuCheck (Z := Unit) (specPtr ct) σ = ({((), σ')}, False) ∧
        JStage3A st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) res.1 res.2 σ' m ∧
        OSKeep st OS s res.1 ⦄ := by
  unfold vcpu.check
  rw [eq_of_spec_fd (obj.Tcb.state.spec s ct), bind_ok]
  rw [if_neg (by rw [bne_iff_ne]; exact not_not.2 hvm)]
  have hrv_const : layout.tcb.RUN_VCPU = ok 3672#u64 :=
    eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec
  have hrun_eq : wa ct 3672#u64 = runVcpuA ct := rfl
  rw [hrv_const, bind_ok, show lift (wa ct 3672#u64) = ok (wa ct 3672#u64) from rfl, bind_ok, hrun_eq, L.read_eq, bind_ok]
  rw [if_neg hrv_nz, eq_of_spec_fd (obj.Tcb.bound_ntfn.val s ct), bind_ok]
  obtain ⟨xct, hkc, -, hrv_c⟩ := J.j.2.1.tcb ct hct
  obtain ⟨xct_n, hkc_n, htr_n⟩ := J.ntfn.tcb ct hct
  rw [hkc] at hkc_n; cases hkc_n
  have hvm_s : xct.tcbState = .ext .runningVM := by
    have hst := htr_n.st; rw [hvm] at hst
    have h8 : sched.TS_RUNNING_VM.val = 8 := by unfold sched.TS_RUNNING_VM; rfl
    rw [h8] at hst; cases hs : xct.tcbState with
    | ext e => cases e; rfl
    | _ => rw [hs] at hst; cases hst
  have hsp_pre : fl4VcpuCheck (Z := Unit) (specPtr ct) σ = (do
      let nOpt ← getTcbObjRef Tcb.tcbBoundNotification (specPtr ct)
      match nOpt with
      | some n0 => do
        let ntfn ← getNotification n0
        match ntfn.ntfnObj with
        | .activeNtfn badge => do
          setNotification n0 { ntfn with ntfnObj := .idleNtfn }
          fl4CompleteRun (specPtr ct) .interrupt badge 0 0
        | _ => pure ()
      | none => pure ()) σ := by
    unfold fl4VcpuCheck
    rw [nd_bind_oneSc (by unfold getThreadState; exact threadGet_eqSc _ hkc), hvm_s]; unfold NonDet.when; rw [if_pos rfl]
    rw [nd_bind_oneSc (getRunVcpu_eqA hkc), hrv_c]; unfold optRefA; rw [if_neg hrv_nz]; rfl
  obtain ⟨xct_e, hkc_e, htr_e⟩ := J.ep.tcb ct hct
  rw [hkc] at hkc_e; cases hkc_e
  have hbound : getTcbObjRef (Z := Unit) Tcb.tcbBoundNotification (specPtr ct) σ =
      ({(optRefA (L.mem s (boundA ct)), σ)}, False) := by
    unfold getTcbObjRef; rw [threadGet_eqSc _ hkc]; exact congrArg (fun r => ({(r, σ)}, False)) htr_e.bound
  set nf := L.mem s (boundA ct)
  by_cases hnf0 : nf = 0#u64
  · rw [if_neg (by rw [bne_iff_ne]; exact not_not.2 hnf0), WP.spec_ok]
    refine ⟨Z.hw, σ, ?_, J, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    rw [hsp_pre, nd_bind_oneSc hbound]; unfold optRefA; rw [if_pos hnf0]; rfl
  · rw [if_pos (bne_iff_ne.2 hnf0)]
    have hnfN : nf ∈ N :=
      J.ipcHeapCov.ntfn nf (J.sys.ent.bxi.2.2.1.2.2.bnd ct (J.tcbs.symm ▸ hct) hnf0)
    obtain ⟨ntfn, hkn, hnr⟩ := J.ntfn.ntfn nf hnfN
    rw [eq_of_spec_fd (obj.Ntfn.state.spec s nf), bind_ok]
    have hsp_n : fl4VcpuCheck (Z := Unit) (specPtr ct) σ = (do
        match ntfn.ntfnObj with
        | .activeNtfn badge => do
          setNotification (specPtr nf) { ntfn with ntfnObj := .idleNtfn }
          fl4CompleteRun (specPtr ct) .interrupt badge 0 0
        | _ => pure ()) σ := by
      rw [hsp_pre, nd_bind_oneSc hbound]; unfold optRefA; rw [if_neg hnf0]; dsimp only
      change (getNotification (specPtr nf) >>= _) σ = _
      rw [nd_bind_oneSc (getNotification_eq hkn)]
    cases hno : ntfn.ntfnObj with
    | idleNtfn =>
      have hst0 := hnr.obj; rw [hno] at hst0
      have hne2 : L.epState s nf ≠ obj.NTFN_ACTIVE := by
        rw [epState_eq, hst0.1]; unfold obj.NTFN_ACTIVE; decide
      rw [if_neg hne2, WP.spec_ok]
      exact ⟨Z.hw, σ, by rw [hsp_n, hno]; rfl, J, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    | waitingNtfn q =>
      have hst0 := hnr.obj; rw [hno] at hst0
      have hne2 : L.epState s nf ≠ obj.NTFN_ACTIVE := by
        rw [epState_eq, hst0.1]; unfold obj.NTFN_ACTIVE; decide
      rw [if_neg hne2, WP.spec_ok]
      exact ⟨Z.hw, σ, by rw [hsp_n, hno]; rfl, J, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    | activeNtfn b =>
      have hst0 := hnr.obj; rw [hno] at hst0
      have heq2 : L.epState s nf = obj.NTFN_ACTIVE := by
        rw [epState_eq, hst0.1]; unfold obj.NTFN_ACTIVE; rfl
      rw [if_pos heq2, eq_of_spec_fd (obj.Ntfn.badge.val s nf), bind_ok,
          eq_of_spec_fd (obj.Ntfn.set_state.val (st := st) s nf obj.NTFN_IDLE), bind_ok]
      obtain ⟨J1, hNoSw1, R6_1, osk1⟩ := ntfn_set_idle_stage3A J hNoSw R6 hVcP hnfN hkn hno
      have hstop_i : fl4_abi.consts.vcpu_run_stop.INTERRUPT.bv = RunStop.interrupt.word := by
        unfold fl4_abi.consts.vcpu_run_stop.INTERRUPT RunStop.word; rfl
      have hbd_eq : (L.mem s (ntfnBdA nf)).bv = b := hst0.2.2
      refine WP.spec_mono (vcpu_complete_run_stage3A (Clock := fun a' _ => ∃ h', AR a' h') J1 hNoSw1 ⟨Z.hw, J1.j.1.ar⟩
        (fun s' a' _ u ⟨h', har'⟩ => WP.spec_mono (hVR.set_vm_root s' a' h' u har') (fun _ h => h.2))
        (fun a' _ vc om ⟨h', har'⟩ => WP.spec_mono (hAK.vcpu_flush_state a' h' vc om har') (fun _ h => ⟨h', h⟩))
        (fun _ _ _ h _ _ => h) hP hAK hVR hct hstop_i (L.mem s (ntfnBdA nf)) 0#u64 0#u64) ?_
      rintro ⟨s2, a2⟩ ⟨hw', σ2, hcr, J2, -, -, -, -, -, -, -, osk2⟩
      refine ⟨hw', σ2, ?_, J2,
        fun y hy => ⟨(osk2 y hy).1.trans (osk1 y hy).1, (osk2 y hy).2.1.trans (osk1 y hy).2.1,
          (osk2 y hy).2.2.1.trans (osk1 y hy).2.2.1, (osk2 y hy).2.2.2.trans (osk1 y hy).2.2.2⟩⟩
      rw [hsp_n, hno]
      change (setNotification (specPtr nf) { ntfn with ntfnObj := .idleNtfn } >>=
        fun _ => fl4CompleteRun (specPtr ct) .interrupt b 0 0) σ = _
      rw [nd_bind_oneSc (setNotification_eq _ hkn), ← hbd_eq]; exact hcr

/-! ## The current thread's state set to `Running` (A64 P6 guest-A: the no-run-link branch of `vcpu::check`)

The block below is `set_thread_state_running_vm_*` with the target state `TS_RUNNING` / `.running` in place of
`TS_RUNNING_VM` / `.ext .runningVM`: the old state is any runnable one (here `runningVM`). -/

/-- `sched.set_thread_state … TS_RUNNING` on a bound thread with an active SC out of the release queue performs a
single state-word write (`set_thread_state_vm_wrA` with the target `TS_RUNNING`). -/
private theorem set_thread_state_run_wrA {s : S} {t : U64} (hta : TcbAddr t)
    (hsc : L.mem s (scA t) ≠ 0#u64) (hrm : L.rmax s (L.mem s (scA t)) ≠ 0#u64)
    (hiq : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)
    (hma : Aligned (maxA (L.mem s (scA t)))) (hmx : stA t ≠ maxA (L.mem s (scA t))) :
    sched.set_thread_state st s t sched.TS_RUNNING = ok (L.wr s (stA t) sched.TS_RUNNING) := by
  have sA : Aligned (stA t) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  have aS : Aligned (scA t) := field_aligned (K := 3464#u64) hta (by simp) (by simp)
  have aQ : Aligned (inqA t) := field_aligned (K := 3592#u64) hta (by simp) (by simp)
  have nsc : stA t ≠ scA t := by
    rw [stA_eq]; exact field_ne (K2 := 3464#u64) hta hta (by simp) (by simp) (fun _ => by simp)
  have niq : stA t ≠ inqA t := by
    rw [stA_eq]; exact field_ne (K2 := 3592#u64) hta hta (by simp) (by simp) (fun _ => by simp)
  have hs : sched.is_schedulable st (L.wr s (stA t) sched.TS_RUNNING) t = ok true := by
    apply is_schedA
    · rw [L.mem_wr_same sA]; exact Or.inl rfl
    · rw [mem_wr_ne' sA aS nsc]; exact hsc
    · rw [mem_wr_ne' sA aQ niq]; exact hiq
    · rw [mem_wr_ne' sA aS nsc]
      show L.mem _ (maxA _) ≠ 0#u64
      rw [mem_wr_ne' sA hma hmx]; exact hrm
  unfold sched.set_thread_state
  rw [eq_of_spec_fd (obj.Tcb.set_state.spec (L := L) s t _)]
  simp only [bind_ok]
  exact schedule_tcb_sch _ _ hs

private theorem set_thread_state_vm_running_ipcA {ar : machine.Arch A} {nA : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    {ct : U64} (hct : ct ∈ Z.T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr ct) = some (.tcb x))
    (hRunC : Runnable (L.mem s (stA ct)))
    (hv : sched.TS_RUNNING.val = tsCodeA (.running))
    (hal_st : Aligned (stA ct)) (hta : TcbAddr ct)
    (hTcbOff : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (u ≠ ct ∨ K ≠ 3328#u64) → L.mem (L.wr s (stA ct) sched.TS_RUNNING) (wa u K) = L.mem s (wa u K))
    (hNonTcb : ∀ p k, H p = some k → k ≠ .tcb → (∀ z, k ≠ .other z) →
      ∀ b, Aligned b → p.val ≤ b.val → b.val < p.val + 2 ^ k.bits →
      L.mem (L.wr s (stA ct) sched.TS_RUNNING) b = L.mem s b) :
    let s_vm := L.wr s (stA ct) sched.TS_RUNNING
    let σ_vm := updKSc σ (specPtr ct) (.tcb { x with tcbState := .running })
    EpStateRel Z.T E Rp Bf (L.mem s_vm) σ_vm ∧
    NtfnStateRel N Z.T (L.mem s_vm) σ_vm ∧
    ReplyStackRelA (L.mem s_vm) Rp Z.C σ_vm (scNameA m) stack ∧
    BufCover st Z.T Bf s_vm σ_vm ∧
    IdleNoFaultA m σ_vm ∧
    McpRelA Z.T m (L.mem s_vm) σ_vm ∧
    YieldRelA Z.T Z.C m (L.mem s_vm) σ_vm := by
  intro s_vm σ_vm
  have hBufEq : ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 → L.mem s_vm (bufW bp.1 k) = L.mem s (bufW bp.1 k) := fun bp hbp k hk => by
    have hbw : BufW Bf (bufW bp.1 k) := ⟨bp, hbp, k, hk, rfl⟩
    refine mem_wr_neA hal_st (J.iplaced.e.balign _ hbw) (fun e => ?_)
    have hbt := J.iplaced.e.bt _ hbw ct hct
    have hv1 : (stA ct).val = ct.val + 3328 := by
      have h3328 : (3328#u64 : U64).val = 3328 := rfl
      rw [stA_eq, wa_valm, h3328]; exact Nat.mod_eq_of_lt (by have := hta.fits; omega)
    rw [← e, hv1] at hbt; omega
  have ep' : EpStateRel Z.T E Rp Bf (L.mem s_vm) σ_vm := by
    refine ⟨fun e he => ?_, fun r hr => ?_, fun u hu => ?_, fun bp hbp k hk => by rw [hBufEq bp hbp k hk]; exact J.ep.buf bp hbp k hk⟩
    · obtain ⟨xe, hxe, hrel⟩ := J.ep.ep e he
      have hepH : H e = some .ep := J.utIpc.ep e he
      have hfit := J.sys.ent.heap.fits e .ep hepH; have hal := J.sys.ent.heap.align e .ep hepH
      change e.val + 16 ≤ 2 ^ 64 at hfit; change e.val % 16 = 0 at hal
      have h0 : L.mem s_vm e = L.mem s e := hNonTcb e .ep hepH (fun h => by cases h) (fun _ h => by cases h) e (by show e.val % 8 = 0; omega) (le_refl _) (by change e.val < e.val + 16; omega)
      have h8 : L.mem s_vm (wa e 8#u64) = L.mem s (wa e 8#u64) := by
        have h8v : (8#u64 : U64).val = 8 := rfl
        have ev : (wa e 8#u64).val = e.val + 8 := by rw [wa_valm, h8v]; exact Nat.mod_eq_of_lt (by omega)
        exact hNonTcb e .ep hepH (fun h => by cases h) (fun _ h => by cases h) _ (by show _ % 8 = 0; rw [ev]; omega) (by omega) (by change _ < e.val + 16; omega)
      have hne_ep : specPtr e ≠ specPtr ct := fun h => by rw [h, hk] at hxe; cases hxe
      refine ⟨xe, by rw [updKSc_other _ hne_ep]; exact hxe, ?_⟩
      exact hrel.frame (by unfold epHeadA layout.ep.HEAD; rwa [wa_zeroR]) (by unfold epTSA layout.ep.TAIL_STATE; exact h8) fun y hy hmem => by
        have hny : y ≠ ct := fun ey => by
          rcases ey.symm with rfl
          cases xe with
          | idleEP => cases hmem
          | sendEP q =>
            unfold EpObjRel at hrel
            obtain ⟨-, xs, -, hqm, -, hq⟩ := hrel
            rw [hqm] at hmem
            obtain ⟨u, hu_xs, hu_eq⟩ := List.mem_map.1 hmem
            have huc := specPtr_inj hu_eq; subst huc
            have hst4 := (hq u hu_xs).1
            rcases hRunC with h | h | h <;> (rw [h] at hst4; simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM] at hst4)
          | recvEP q =>
            unfold EpObjRel at hrel
            obtain ⟨-, xs, -, hqm, -, hq⟩ := hrel
            rw [hqm] at hmem
            obtain ⟨u, hu_xs, hu_eq⟩ := List.mem_map.1 hmem
            have huc := specPtr_inj hu_eq; subst huc
            have hst3 := (hq u hu_xs).1
            rcases hRunC with h | h | h <;> (rw [h] at hst3; simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM] at hst3)
        exact ⟨by rw [stA_eq]; exact hTcbOff y hy 3328#u64 (by decide) (by decide) (Or.inl hny),
               by unfold tBlockA; exact hTcbOff y hy 3336#u64 (by decide) (by decide) (Or.inr (by decide)),
               ⟨by rw [prevA_eq']; exact hTcbOff y hy _ (by simp [prevOff]) (by simp [prevOff]) (Or.inr (by decide)),
                by rw [nextA_eq']; exact hTcbOff y hy _ (by simp [nextOff]) (by simp [nextOff]) (Or.inr (by decide))⟩⟩
    · obtain ⟨xr, hxr, hrt⟩ := J.ep.reply r hr
      have hrH : H r = some .reply := J.utIpc.reply r hr
      have hal := J.sys.ent.heap.align r .reply hrH; change r.val % 32 = 0 at hal
      have hne_r : specPtr r ≠ specPtr ct := fun h => by rw [h, hk] at hxr; cases hxr
      have hrr : L.mem s_vm (Endp.rTcbA r) = L.mem s (Endp.rTcbA r) := by
        have hr0 : Endp.rTcbA r = r := by unfold Endp.rTcbA layout.reply.TCB; exact wa_zeroR r
        rw [hr0]
        exact hNonTcb r .reply hrH (fun h => by cases h) (fun _ h => by cases h) r (by show r.val % 8 = 0; omega) (le_refl _) (by change r.val < r.val + 32; omega)
      refine ⟨xr, by rw [updKSc_other _ hne_r]; exact hxr, by rw [hrr]; exact hrt⟩
    · obtain ⟨xu, hxu, hrel⟩ := J.ep.tcb u hu
      by_cases eu : u = ct
      · subst eu; rw [hk] at hxu; cases hxu
        refine ⟨{ x with tcbState := .running }, updKSc_same _ _ _, ?_⟩
        refine ⟨(by rw [L.mem_wr_same hal_st]; exact hv),
          (fun e h => by cases h), (fun e d h => by cases h), (fun e r d h => by cases h), (fun r h => by cases h),
          (fun r => by
            obtain ⟨hKr, hwa_r⟩ := regA_eq_wa_KA u r; have hlt := regIdxA_lt r
            rw [hwa_r, hTcbOff u hu _ (by rw [hKr]; omega) (by rw [hKr]; omega) (Or.inr (fun e => by have := congrArg UScalar.val e; rw [hKr] at this; change _ = 3328 at this; omega)), ← hwa_r]
            exact hrel.regs r),
          (by rw [show prioA u = wa u 3448#u64 from rfl, hTcbOff u hu 3448#u64 (by decide) (by decide) (Or.inr (by decide))]; exact hrel.prio),
          (by rw [show tFaultA u = wa u 3376#u64 from rfl, hTcbOff u hu 3376#u64 (by decide) (by decide) (Or.inr (by decide))]; exact hrel.fault0),
          (by rw [show tFaultA u = wa u 3376#u64 from rfl, hTcbOff u hu 3376#u64 (by decide) (by decide) (Or.inr (by decide))]; exact hrel.faultT),
          (by rw [show tBoundA u = wa u 3368#u64 from rfl, hTcbOff u hu 3368#u64 (by decide) (by decide) (Or.inr (by decide))]; exact hrel.bound),
          hrel.faultR.congr
            (hTcbOff u hu 3376#u64 (by decide) (by decide) (Or.inr (by decide)))
            (hTcbOff u hu 3384#u64 (by decide) (by decide) (Or.inr (by decide)))
            (hTcbOff u hu 3392#u64 (by decide) (by decide) (Or.inr (by decide)))
            (hTcbOff u hu 3408#u64 (by decide) (by decide) (Or.inr (by decide)))
            (hTcbOff u hu 3416#u64 (by decide) (by decide) (Or.inr (by decide)))
            (hTcbOff u hu 3424#u64 (by decide) (by decide) (Or.inr (by decide)))
            (hTcbOff u hu 3400#u64 (by decide) (by decide) (Or.inr (by decide)))⟩
      · refine ⟨xu, by rw [updKSc_other _ (fun e => eu (specPtr_inj e))]; exact hxu,
          hrel.frame (J.iplaced.e.tcb u hu) (fun b hb htf => ?_)⟩
        have hfit := (J.iplaced.e.tcb u hu).fits; have hal_u := (J.iplaced.e.tcb u hu).align
        have hlt4096 : b.val - u.val < 4096 := by
          have hto := htf.2; unfold TOffN at hto
          rcases hto with h | h | h | h | h | h | h | h | ⟨_, _⟩ | h | h | h | h | h | h <;> omega
        have h1 : b.val - u.val < 2 ^ 64 := by omega
        have hge := htf.1
        refine hTcbOff u hu ⟨BitVec.ofNat 64 (b.val - u.val)⟩
          (by change (BitVec.ofNat 64 _).toNat < 4096; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]; exact hlt4096)
          (by change (BitVec.ofNat 64 _).toNat % 8 = 0; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]; have := hb; omega)
          (Or.inl eu) |> fun h => by
            rwa [show wa u ⟨BitVec.ofNat 64 (b.val - u.val)⟩ = b from UScalar.eq_of_val_eq (by
              rw [wa_valP]; change (u.val + (BitVec.ofNat 64 _).toNat) % 2 ^ 64 = b.val
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]; omega)] at h
  have ntfn' : NtfnStateRel N Z.T (L.mem s_vm) σ_vm := by
    refine ⟨fun nu hnu => ?_, fun u hu => ?_⟩
    · obtain ⟨xn, hxn, hrel⟩ := J.ntfn.ntfn nu hnu
      have hnH : H nu = some .ntfn := J.utIpc.ntfn nu hnu
      have hfit := J.sys.ent.heap.fits nu .ntfn hnH; have hal := J.sys.ent.heap.align nu .ntfn hnH
      change nu.val + 64 ≤ 2 ^ 64 at hfit; change nu.val % 64 = 0 at hal
      have hne_n : specPtr nu ≠ specPtr ct := fun h => by rw [h, hk] at hxn; cases hxn
      refine ⟨xn, by rw [updKSc_other _ hne_n]; exact hxn, ?_⟩
      have hn_w : ∀ o : U64, o.val < 64 → o.val % 8 = 0 → L.mem s_vm (wa nu o) = L.mem s (wa nu o) := fun o ho ho8 => by
        have ev : (wa nu o).val = nu.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        exact hNonTcb nu .ntfn hnH (fun h => by cases h) (fun _ h => by cases h) _ (by show _ % 8 = 0; rw [ev]; omega) (by omega) (by change _ < nu.val + 64; omega)
      have hst_n : stOf (L.mem s_vm) nu = stOf (L.mem s) nu := by unfold stOf; rw [epTSA_eq nu, hn_w 8#u64 (by decide) (by decide)]
      have hq_n : qOf (L.mem s_vm) nu = qOf (L.mem s) nu := by
        unfold qOf; rw [show epHeadA nu = wa nu 0#u64 from by unfold epHeadA layout.ep.HEAD; rfl, hn_w 0#u64 (by decide) (by decide),
                        epTSA_eq nu, hn_w 8#u64 (by decide) (by decide)]
      have hbd_n : L.mem s_vm (nBadgeA nu) = L.mem s (nBadgeA nu) := by rw [nBadgeA_eq]; exact hn_w 16#u64 (by decide) (by decide)
      have hbt_n : L.mem s_vm (nBoundA nu) = L.mem s (nBoundA nu) := by rw [nBoundA_eq]; exact hn_w 24#u64 (by decide) (by decide)
      have hsc_n : L.mem s_vm (nScA nu) = L.mem s (nScA nu) := by rw [nScA_eq]; exact hn_w 32#u64 (by decide) (by decide)
      have ht_ep : ∀ t ∈ Z.T, L.mem s_vm (nextA .Ep t) = L.mem s (nextA .Ep t) ∧ L.mem s_vm (prevA .Ep t) = L.mem s (prevA .Ep t) := fun t ht =>
        ⟨by rw [nextEp_eq]; exact hTcbOff t ht 3496#u64 (by decide) (by decide) (Or.inr (by decide)),
         by rw [prevEp_eq]; exact hTcbOff t ht 3504#u64 (by decide) (by decide) (Or.inr (by decide))⟩
      refine ⟨?_, (by rw [hbt_n]; exact hrel.bound), (by rw [hbt_n]; exact hrel.bound_mem), (by rw [hsc_n]; exact hrel.sc)⟩
      cases ho : xn.ntfnObj with
      | idleNtfn =>
        have h0 := hrel.obj; rw [ho] at h0
        exact ⟨(by rw [hst_n]; exact h0.1), (by rw [hq_n]; exact ⟨h0.2.nodup, h0.2.mem, h0.2.head, h0.2.last, h0.2.seg.congr fun y hy => ⟨(ht_ep y (h0.2.mem y hy)).2, (ht_ep y (h0.2.mem y hy)).1⟩⟩)⟩
      | activeNtfn b =>
        have h0 := hrel.obj; rw [ho] at h0
        exact ⟨(by rw [hst_n]; exact h0.1), (by rw [hq_n]; exact ⟨h0.2.1.nodup, h0.2.1.mem, h0.2.1.head, h0.2.1.last, h0.2.1.seg.congr fun y hy => ⟨(ht_ep y (h0.2.1.mem y hy)).2, (ht_ep y (h0.2.1.mem y hy)).1⟩⟩), (by rw [hbd_n]; exact h0.2.2)⟩
      | waitingNtfn xs =>
        have h0 := hrel.obj; rw [ho] at h0
        obtain ⟨hs0, ys, hne_y, hxs, hqr, hblk_y⟩ := h0
        refine ⟨(by rw [hst_n]; exact hs0), ys, hne_y, hxs, (by rw [hq_n]; exact ⟨hqr.nodup, hqr.mem, hqr.head, hqr.last, hqr.seg.congr fun y hy => ⟨(ht_ep y (hqr.mem y hy)).2, (ht_ep y (hqr.mem y hy)).1⟩⟩), fun y hy => ?_⟩
        have hyT := hqr.mem y hy
        have hb0 := hblk_y y hy
        have hny : y ≠ ct := fun ey => by
          rcases ey.symm with rfl
          have hst5 := hb0.1
          rcases hRunC with h | h | h <;> (rw [h] at hst5; simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM] at hst5)
        exact ⟨(by rw [stA_eq_wa, hTcbOff y hyT 3328#u64 (by decide) (by decide) (Or.inl hny), ← stA_eq_wa]; exact hb0.1),
               (by rw [tBlockA_eq, hTcbOff y hyT 3336#u64 (by decide) (by decide) (Or.inr (by decide)), ← tBlockA_eq]; exact hb0.2)⟩
    · obtain ⟨xu, hxu, hrel⟩ := J.ntfn.tcb u hu
      by_cases eu : u = ct
      · subst eu; rw [hk] at hxu; cases hxu
        refine ⟨{ x with tcbState := .running }, updKSc_same _ _ _,
          ⟨(by rw [L.mem_wr_same hal_st]; exact hv),
           (fun e h => by cases h),
           (by rw [badgeRegA_eq_256, hTcbOff u hu 256#u64 (by decide) (by decide) (Or.inr (by decide)), ← badgeRegA_eq_256]; exact hrel.badge),
           (by rw [show prioA u = wa u 3448#u64 from rfl, hTcbOff u hu 3448#u64 (by decide) (by decide) (Or.inr (by decide))]; exact hrel.prio)⟩⟩
      · refine ⟨xu, by rw [updKSc_other _ (fun e => eu (specPtr_inj e))]; exact hxu,
          ⟨(by rw [stA_eq, hTcbOff u hu 3328#u64 (by decide) (by decide) (Or.inl eu), ← stA_eq]; exact hrel.st),
           (fun e he => by unfold tBlockA; rw [hTcbOff u hu 3336#u64 (by decide) (by decide) (Or.inr (by decide))]; exact hrel.blk e he),
           (by rw [badgeRegA_eq_256, hTcbOff u hu 256#u64 (by decide) (by decide) (Or.inl eu), ← badgeRegA_eq_256]; exact hrel.badge),
           (by rw [show prioA u = wa u 3448#u64 from rfl, hTcbOff u hu 3448#u64 (by decide) (by decide) (Or.inr (by decide))]; exact hrel.prio)⟩⟩
  have reply' : ReplyStackRelA (L.mem s_vm) Rp Z.C σ_vm (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_)
      (fun c _ y k h => ⟨y, k, by rw [updKSc_other _ (fun e => by rw [e, hk] at h; cases h)]; exact h, rfl⟩)
      (fun r _ y h => ⟨y, by
        by_cases e : specPtr r = specPtr ct
        · rw [e, updKSc_same] at h; cases h
        · rwa [updKSc_other _ e] at h, rfl⟩)
    have hrH : H r = some .reply := J.utIpc.reply r hr
    have hfit := J.sys.ent.heap.fits r .reply hrH; have hal := J.sys.ent.heap.align r .reply hrH
    change r.val + 32 ≤ 2 ^ 64 at hfit; change r.val % 32 = 0 at hal
    have rw_r : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s_vm (wa r o) = L.mem s (wa r o) := fun o ho ho8 => by
      have ev : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact hNonTcb r .reply hrH (fun h => by cases h) (fun _ h => by cases h) _ (by show _ % 8 = 0; rw [ev]; omega) (by omega) (by change _ < r.val + 32; omega)
    exact ⟨rw_r _ (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT]),
           rw_r _ (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV])⟩
  have bufCover' : BufCover st Z.T Bf s_vm σ_vm := by
    intro u hu y b sb v hy hb hl
    have hib : IbSame (L := L) s s_vm u :=
      ⟨hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide)),
       by rw [sbWordA_eq]; exact hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide)),
       by rw [sbWordA8_eq]; exact hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide))⟩
    rw [lookup_ipc_buffer_sameA hib] at hl
    by_cases eu : u = ct
    · subst eu; rw [updKSc_same] at hy; cases hy; exact J.bufCover u hu x b sb v hk hb hl
    · rw [updKSc_other _ (fun e => eu (specPtr_inj e))] at hy; exact J.bufCover u hu y b sb v hy hb hl
  have idleNoFault' : IdleNoFaultA m σ_vm := fun c hc' => by
    obtain ⟨y, hy, hf⟩ := J.idleNoFault c hc'
    by_cases e : m.idleThreadOf c = specPtr ct
    · rw [e, hk] at hy; cases hy; exact ⟨{ x with tcbState := .running }, by rw [e, updKSc_same], hf⟩
    · exact ⟨y, by rw [updKSc_other _ e]; exact hy, hf⟩
  have mcp' : McpRelA Z.T m (L.mem s_vm) σ_vm := fun u hu => by
    obtain ⟨y, hy, hm, hf⟩ := J.mcp u hu
    have hmeq : L.mem s_vm (mcpA u) = L.mem s (mcpA u) := by unfold mcpA; exact hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide))
    have hfeq : L.mem s_vm (flagsA u) = L.mem s (flagsA u) := by unfold flagsA; exact hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide))
    by_cases eu : u = ct
    · subst eu; rw [hk] at hy; cases hy
      exact ⟨{ x with tcbState := .running }, updKSc_same _ _ _, by rw [hmeq]; exact hm,
        fun hni => by have := hf hni; unfold FlagsOkA at this ⊢; rwa [hfeq]⟩
    · exact ⟨y, by rw [updKSc_other _ (fun e => eu (specPtr_inj e))]; exact hy, by rw [hmeq]; exact hm,
        fun hni => by have := hf hni; unfold FlagsOkA at this ⊢; rwa [hfeq]⟩
  have yieldRel' : YieldRelA Z.T Z.C m (L.mem s_vm) σ_vm := by
    have hye : ∀ u ∈ Z.T, L.mem s_vm (yieldA u) = L.mem s (yieldA u) := fun u hu => by
      unfold yieldA; exact hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide))
    refine ⟨fun u hu => ?_, fun u hu h => ?_, fun c hcc y k h p hp => ?_⟩
    · obtain ⟨y, hy, e⟩ := J.yieldRel.tcb u hu
      by_cases eu : u = ct
      · subst eu; rw [hk] at hy; cases hy
        exact ⟨{ x with tcbState := .running }, updKSc_same _ _ _, by rw [hye u hu]; exact e⟩
      · exact ⟨y, by rw [updKSc_other _ (fun e => eu (specPtr_inj e))]; exact hy, by rw [hye u hu]; exact e⟩
    · rw [hye u hu] at h ⊢
      obtain ⟨hC, y, k, hy, e⟩ := J.yieldRel.toSc u hu h
      exact ⟨hC, y, k, by rw [updKSc_other _ (fun eq => by rw [eq, hk] at hy; cases hy)]; exact hy, e⟩
    · have h0 : σ.kheap (scNameA m c) = some (.schedContext y k) := by
        by_cases e : scNameA m c = specPtr ct
        · rw [e, updKSc_same] at h; cases h
        · rwa [updKSc_other _ e] at h
      obtain ⟨u, hu, e1, e2⟩ := J.yieldRel.frm c hcc y k h0 p hp
      exact ⟨u, hu, e1, by rw [hye u hu]; exact e2⟩
  exact ⟨ep', ntfn', reply', bufCover', idleNoFault', mcp', yieldRel'⟩

private theorem set_thread_state_vm_running_sinvA
    (hsinv : SInvXA σ m n) {ct : U64} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr ct) = some (.tcb x))
    (hrun : runnable x.tcbState = true) :
    SInvXA (updKSc σ (specPtr ct) (.tcb { x with tcbState := .running })) m n := by
  have htNotIdle : x.tcbState ≠ .idleThreadState := fun hi => by rw [hi] at hrun; exact absurd hrun (by decide)
  have htNeCurIdle : σ.idleThread ≠ specPtr ct := fun e => by
    obtain ⟨y, hy, hs⟩ := hsinv.idleTcb; rw [e, hk] at hy; cases hy; exact htNotIdle hs
  have CF := CurFactsA.back (σ := σ) (σ' := updKSc σ (specPtr ct) (.tcb { x with tcbState := .running }))
    ⟨hsinv.zc, hsinv.rlsRun, hsinv.curScReady⟩ (fun _ h => h) rfl rfl rfl
    (fun t x' hx => by
      by_cases e : t = specPtr ct
      · subst e; rw [updKSc_same] at hx; cases hx; exact ⟨x, hk, rfl⟩
      · rw [updKSc_other _ e] at hx; exact ⟨x', hx, rfl⟩)
    (fun t y hy _ => by
      by_cases e : t = specPtr ct
      · subst e; exact ⟨{ x with tcbState := .running }, updKSc_same _ _ _, fun _ => rfl⟩
      · exact ⟨y, by rw [updKSc_other _ e]; exact hy, id⟩)
    (fun y k hy => by
      by_cases e : σ.curSc = specPtr ct
      · rw [e, updKSc_same] at hy; cases hy
      · rw [updKSc_other _ e] at hy; exact ⟨y, hy, fun a => ⟨a, id⟩⟩)
  exact
    { zc := CF.1
      rlsRun := CF.2.1
      curScReady := CF.2.2
      faultSt := fun p y hy hf => by
        by_cases e : p = specPtr ct
        · subst e; rw [updKSc_same] at hy; cases hy
          have h0 := (hsinv.faultSt _ x hk hf).notRun
          rw [h0] at hrun; cases hrun
        · rw [updKSc_other _ e] at hy; exact hsinv.faultSt p y hy hf
      mc := hsinv.mc
      view := hsinv.view
      curTcb := by
        obtain ⟨y, hy⟩ := hsinv.curTcb
        by_cases e : σ.curThread = specPtr ct
        · rw [e, hk] at hy; cases hy; exact ⟨{ x with tcbState := .running }, by change (updKSc σ _ _).kheap σ.curThread = _; rw [e, updKSc_same]⟩
        · exact ⟨y, by change (updKSc σ _ _).kheap σ.curThread = _; rw [updKSc_other _ e]; exact hy⟩
      idleTcb := by
        obtain ⟨y, hy, hs⟩ := hsinv.idleTcb
        exact ⟨y, by change (updKSc σ _ _).kheap σ.idleThread = _; rw [updKSc_other _ htNeCurIdle]; exact hy, hs⟩
      onlyIdle := fun p y hy hs => by
        by_cases e : p = specPtr ct
        · rw [e, updKSc_same] at hy; cases hy; cases hs
        · rw [updKSc_other _ e] at hy; exact hsinv.onlyIdle p y hy hs
      idleSc := by
        obtain ⟨y, sc, k, hy, hsc1, hsc2, hsc3⟩ := hsinv.idleSc
        have hneSc : Fl4SpecA64.idleScPtr ≠ specPtr ct := fun e => by rw [e, hk] at hsc2; cases hsc2
        exact ⟨y, sc, k, by change (updKSc σ _ _).kheap σ.idleThread = _; rw [updKSc_other _ htNeCurIdle]; exact hy, hsc1,
          by change (updKSc σ _ _).kheap Fl4SpecA64.idleScPtr = _; rw [updKSc_other _ hneSc]; exact hsc2, hsc3⟩
      curSc := by
        obtain ⟨sc, k, hsc0⟩ := hsinv.curSc
        exact ⟨sc, k, by change (updKSc σ _ _).kheap σ.curSc = _; rw [updKSc_other _ (fun e => by rw [e, hk] at hsc0; cases hsc0)]; exact hsc0⟩
      ctQ := hsinv.ctQ
      idleQ := hsinv.idleQ
      rq := fun d p t ht => by
        obtain ⟨y, hy, hr⟩ := hsinv.rq d p t ht
        by_cases e : t = specPtr ct
        · rw [e, hk] at hy; cases hy; exact ⟨{ x with tcbState := .running }, by rw [e, updKSc_same], rfl⟩
        · exact ⟨y, by rw [updKSc_other _ e]; exact hy, hr⟩
      rls := fun t ht => by
        obtain ⟨y, hy⟩ := hsinv.rls t ht
        by_cases e : t = specPtr ct
        · rw [e, hk] at hy; cases hy; exact ⟨{ x with tcbState := .running }, by rw [e, updKSc_same]⟩
        · exact ⟨y, by rw [updKSc_other _ e]; exact hy⟩
      rpos := fun p y k hp ha => hsinv.rpos p y k (by
        by_cases e : p = specPtr ct
        · rw [e, updKSc_same] at hp; cases hp
        · rwa [updKSc_other _ e] at hp) ha
      irqN := SpecIrqA.updTcbA hsinv.irqN hk rfl }

private theorem set_thread_state_vm_running_sidleA
    (hsidle : SIdleA σ m n) {ct : U64} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr ct) = some (.tcb x))
    (hrun : runnable x.tcbState = true) :
    SIdleA (updKSc σ (specPtr ct) (.tcb { x with tcbState := .running })) m n := by
  have htNotIdle : x.tcbState ≠ .idleThreadState := fun hi => by rw [hi] at hrun; exact absurd hrun (by decide)
  have htNeIdle : ∀ c < n, m.idleThreadOf c ≠ specPtr ct := fun c hc e => by
    obtain ⟨y, hy, hs⟩ := hsidle.f3 c hc; rw [e, hk] at hy; cases hy; exact htNotIdle hs
  have hSpecCapEq : ∀ sl, specCapAtA (updKSc σ (specPtr ct) (.tcb { x with tcbState := .running })) sl = specCapAtA σ sl := fun sl => by
    unfold specCapAtA; by_cases e : sl.1 = specPtr ct
    · rw [e, updKSc_same, hk]; rfl
    · rw [updKSc_other _ e]
  exact
    { f3 := fun c hc => let ⟨y, hy, hs⟩ := hsidle.f3 c hc; ⟨y, by rw [updKSc_other _ (htNeIdle c hc)]; exact hy, hs⟩
      f4 := fun y k hsc0 => hsidle.f4 y k (by rwa [updKSc_other _ (fun e => by rw [e, updKSc_same] at hsc0; cases hsc0)] at hsc0)
      f5 := fun p y k hsc0 ht => hsidle.f5 p y k (by rwa [updKSc_other _ (fun e => by rw [e, updKSc_same] at hsc0; cases hsc0)] at hsc0) ht
      f6 := hsidle.f6.of_eq hSpecCapEq
      f7 := fun y k hsc0 => hsidle.f7 y k (by rwa [updKSc_other _ (fun e => by rw [e, updKSc_same] at hsc0; cases hsc0)] at hsc0)
      idleSlot := fun c hc => by
        have h0 := hsidle.idleSlot c hc
        unfold vtCapA at h0 ⊢; rwa [updKSc_other _ (htNeIdle c hc)]
      idleBound := fun c hc => by
        have h0 := hsidle.idleBound c hc
        unfold vcpuOfA at h0 ⊢; rwa [updKSc_other _ (htNeIdle c hc)] }

private theorem set_thread_state_vm_running_svA
    (hSV : SchedValidA σ) {ct : U64} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr ct) = some (.tcb x)) :
    SchedValidA (updKSc σ (specPtr ct) (.tcb { x with tcbState := .running })) :=
  { rq := fun d p t ht => by
      obtain ⟨⟨y, sc, hy, hsc0, hact⟩, hnrq⟩ := hSV.rq d p t ht
      have hact' : ScActiveAtA (updKSc σ (specPtr ct) (.tcb { x with tcbState := .running })) sc := by
        obtain ⟨ys, ks, hys, has⟩ := hact
        exact ⟨ys, ks, by rw [updKSc_other _ (fun e => by rw [e, hk] at hys; cases hys)]; exact hys, has⟩
      by_cases e : t = specPtr ct
      · subst e; rw [hk] at hy; cases hy; exact ⟨⟨{ x with tcbState := .running }, sc, updKSc_same _ _ _, hsc0, hact'⟩, hnrq⟩
      · exact ⟨⟨y, sc, by rw [updKSc_other _ e]; exact hy, hsc0, hact'⟩, hnrq⟩
    act := fun ha hni => by
      obtain ⟨⟨y, sc, hy, hsc0, hact⟩, hnrq⟩ := hSV.act ha hni
      have hact' : ScActiveAtA (updKSc σ (specPtr ct) (.tcb { x with tcbState := .running })) sc := by
        obtain ⟨ys, ks, hys, has⟩ := hact
        exact ⟨ys, ks, by rw [updKSc_other _ (fun e => by rw [e, hk] at hys; cases hys)]; exact hys, has⟩
      by_cases e : σ.curThread = specPtr ct
      · rw [e, hk] at hy; cases hy; exact ⟨⟨{ x with tcbState := .running }, sc, by change (updKSc σ _ _).kheap σ.curThread = _; rw [e, updKSc_same], hsc0, hact'⟩, hnrq⟩
      · exact ⟨⟨y, sc, by change (updKSc σ _ _).kheap σ.curThread = _; rw [updKSc_other _ e]; exact hy, hsc0, hact'⟩, hnrq⟩
    blk := fun t y sc hy hb hsc0 => by
      by_cases e : t = specPtr ct
      · subst e; rw [updKSc_same] at hy; cases hy; cases hb
      · rw [updKSc_other _ e] at hy
        obtain ⟨ys, ks, hys, has⟩ := hSV.blk t y sc hy hb hsc0
        exact ⟨ys, ks, by rw [updKSc_other _ (fun eq => by rw [eq, hk] at hys; cases hys)]; exact hys, has⟩
    rls := fun t ht => by
      obtain ⟨y, sc, hy, hsc0, hact⟩ := hSV.rls t ht
      have hact' : ScActiveAtA (updKSc σ (specPtr ct) (.tcb { x with tcbState := .running })) sc := by
        obtain ⟨ys, ks, hys, has⟩ := hact
        exact ⟨ys, ks, by rw [updKSc_other _ (fun e => by rw [e, hk] at hys; cases hys)]; exact hys, has⟩
      by_cases e : t = specPtr ct
      · subst e; rw [hk] at hy; cases hy; exact ⟨{ x with tcbState := .running }, sc, updKSc_same _ _ _, hsc0, hact'⟩
      · exact ⟨y, sc, by rw [updKSc_other _ e]; exact hy, hsc0, hact'⟩ }

private theorem set_thread_state_vm_running_rvA {ar : machine.Arch A} {nA : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    {ct : U64} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr ct) = some (.tcb x))
    (hal_st : Aligned (stA ct)) (hrv0 : L.mem s (runVcpuA ct) = 0#u64)
    (hTcbOff : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (u ≠ ct ∨ K ≠ 3328#u64) → L.mem (L.wr s (stA ct) sched.TS_RUNNING) (wa u K) = L.mem s (wa u K)) :
    let s_vm := L.wr s (stA ct) sched.TS_RUNNING
    let σ_vm := updKSc σ (specPtr ct) (.tcb { x with tcbState := .running })
    RunVcpuInv st Z.T s_vm ∧ BlkQueuedA Z.T E N (L.mem s_vm) σ_vm := by
  intro s_vm σ_vm
  have hrunVcpu' : RunVcpuInv st Z.T s_vm := fun u hu hne => by
    unfold runVcpuA at hne; rw [hTcbOff u hu 3672#u64 (by simp) (by simp) (Or.inr (by decide))] at hne
    by_cases eu : u = ct
    · subst eu; exact absurd hrv0 hne
    · rw [stA_eq, hTcbOff u hu 3328#u64 (by simp) (by simp) (Or.inl eu), ← stA_eq]; exact J.runVcpu u hu hne
  have blkQ' : BlkQueuedA Z.T E N (L.mem s_vm) σ_vm := by
    refine ⟨fun u hu y hy e he => ?_, fun u hu y hy nu hnu => ?_⟩
    · by_cases eu : u = ct
      · subst eu; rw [updKSc_same] at hy; cases hy; cases he
      · rw [updKSc_other _ (fun e => eu (specPtr_inj e))] at hy
        obtain ⟨hE, z, hz, hm⟩ := J.blkQ.ep u hu y hy e he
        have hne : e ≠ specPtr ct := fun eq => by rw [eq, hk] at hz; cases hz
        exact ⟨by rw [tBlockA_eq, hTcbOff u hu 3336#u64 (by simp) (by simp) (Or.inr (by decide)), ← tBlockA_eq]; exact hE,
               z, by rw [updKSc_other _ hne]; exact hz, hm⟩
    · by_cases eu : u = ct
      · subst eu; rw [updKSc_same] at hy; cases hy; cases hnu
      · rw [updKSc_other _ (fun e => eu (specPtr_inj e))] at hy
        obtain ⟨hN, z, q, hz, ho, hm⟩ := J.blkQ.ntfn u hu y hy nu hnu
        have hne : nu ≠ specPtr ct := fun eq => by rw [eq, hk] at hz; cases hz
        exact ⟨by rw [tBlockA_eq, hTcbOff u hu 3336#u64 (by simp) (by simp) (Or.inr (by decide)), ← tBlockA_eq]; exact hN,
               z, q, by rw [updKSc_other _ hne]; exact hz, ho, hm⟩
  exact ⟨hrunVcpu', blkQ'⟩

set_option maxHeartbeats 1200000 in
/-- Helper: setting a runnable current TCB (with `sc ≠ 0`, `rmax ≠ 0`, not in release queue) to
`TS_RUNNING_VM` (`s_vm := L.wr s (stA ct) sched.TS_RUNNING`) preserves `JStage3A`, `SchedValidA`,
and `VcpuRec6A` (no `SActA σ_vm` required, since `curThread` is now `.running`). -/
theorem set_thread_state_vm_running_stage3A {ar : machine.Arch A} {nA : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (R6 : VcpuRec6A st Z H OS Bf s σ)
    {ct : U64} (hct : ct ∈ Z.T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr ct) = some (.tcb x))
    (hrun : runnable x.tcbState = true)
    (hsc : L.mem s (scA ct) ≠ 0#u64) (hrm : L.rmax s (L.mem s (scA ct)) ≠ 0#u64)
    (hiq : (L.mem s (inqA ct) &&& sched.Q_RELEASE) = 0#u64)
    (hNotRel : specPtr ct ∉ σ.releaseQueue)
    (hrv0 : L.mem s (runVcpuA ct) = 0#u64) :
    let s_vm := L.wr s (stA ct) sched.TS_RUNNING
    let σ_vm := updKSc σ (specPtr ct) (.tcb { x with tcbState := .running })
    setThreadState (Z := Unit) (specPtr ct) (.running) σ = ({((), σ_vm)}, False) ∧
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s_vm a σ_vm m ∧
    (∀ u, σ_vm.schedulerAction ≠ .switchThread u) ∧
    VcpuRec6A st Z H OS Bf s_vm σ_vm ∧
    OSKeep st OS s s_vm := by
  intro s_vm σ_vm
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits7, KLv, W⟩ := J7A.unp J.j7
  have hst : StEqA Z.T (L.mem s) σ := fun u hu y hy => (J.ep.at_tcb hu hy).st
  have hv : sched.TS_RUNNING.val = tsCodeA (.running) := by unfold sched.TS_RUNNING tsCodeA; rfl
  have htH : ct ∈ H.tcbs := J.tcbs ▸ hct
  have hRunC : Runnable (L.mem s (stA ct)) := (runnable_iffA (hst ct hct x hk)).2 hrun
  have hnb : ¬ Blocked (L.mem s (stA ct)) := by
    intro hb
    rcases hRunC with h | h | h <;> rcases hb with h' | h' | h' <;>
      (rw [h] at h'; have hv' := congrArg UScalar.val h'; simp [sched.TS_RUNNING, sched.TS_RESTART,
        sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_RECV, sched.TS_BLOCKED_ON_NTFN] at hv')
  have hnr : L.mem s (stA ct) ≠ sched.TS_BLOCKED_ON_REPLY := by
    intro h'
    rcases hRunC with h | h | h <;>
      (rw [h] at h'; have hv' := congrArg UScalar.val h'; simp [sched.TS_RUNNING, sched.TS_RESTART,
        sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_REPLY] at hv')
  obtain ⟨-, hB, hX, hSg, hS⟩ := J.sys.ent.bxi
  have hnoref : ∀ r ∈ H.replies, L.mem s (P1.rTcbA r) ≠ ct :=
    hX.noref (J.sq.tcbs ct htH) hnr (fun e => hnb (Or.inr (Or.inl e)))
  have hnb_vm : ¬ Blocked sched.TS_RUNNING := by
    rintro (h | h | h) <;>
      (have hv' := congrArg UScalar.val h; simp [sched.TS_RUNNING, sched.TS_BLOCKED_ON_SEND,
        sched.TS_BLOCKED_ON_RECV, sched.TS_BLOCKED_ON_NTFN] at hv')
  have hne_rep : sched.TS_RUNNING ≠ sched.TS_BLOCKED_ON_REPLY ∧ sched.TS_RUNNING ≠ sched.TS_BLOCKED_ON_RECV :=
    ⟨fun h => by have hv' := congrArg UScalar.val h; simp [sched.TS_RUNNING, sched.TS_BLOCKED_ON_REPLY] at hv',
     fun h => by have hv' := congrArg UScalar.val h; simp [sched.TS_RUNNING, sched.TS_BLOCKED_ON_RECV] at hv'⟩
  have hrun_vm : Runnable sched.TS_RUNNING := Or.inl rfl
  -- `sched.set_thread_state st s ct sched.TS_RUNNING = ok s_vm`
  have hta := J.iplaced.e.tcb ct hct
  have hscC : L.mem s (scA ct) ∈ Z.C := J.sr.rest.scMem ct hct hsc
  have hscH : ∃ z, H (L.mem s (scA ct)) = some (.sc z) := by
    change L.mem s (scA ct) ∈ H.scs; exact J.scs ▸ hscC
  obtain ⟨zsc, hzsc⟩ := hscH
  have hma_al : Aligned (maxA (L.mem s (scA ct))) := by
    have hmin := J.sys.ent.heap.scmin _ zsc hzsc
    have hal := J.sys.ent.heap.align _ (.sc zsc) hzsc
    have h8 : 8 ∣ 2 ^ zsc := Nat.pow_dvd_pow 2 (by omega : 3 ≤ zsc)
    have hc8 : (L.mem s (scA ct)).val % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans h8 (Nat.dvd_iff_mod_eq_zero.mpr hal))
    unfold maxA; exact aligned_wa hc8 _ (by unfold layout.sc.REFILL_MAX; decide)
  have hst_ne_ma : stA ct ≠ maxA (L.mem s (scA ct)) := fun e => by
    have htH' : H ct = some .tcb := htH
    have hne : ct ≠ L.mem s (scA ct) := fun h => by rw [h, hzsc] at htH'; cases htH'
    have hd := J.sys.ent.heap.disj ct .tcb _ (.sc zsc) htH' hzsc hne
    have hft := hta.fits
    have hfs := J.sys.ent.heap.fits _ (.sc zsc) hzsc
    have hmin := J.sys.ent.heap.scmin _ zsc hzsc
    have hpow : 128 ≤ 2 ^ zsc := by have : 2 ^ 7 ≤ 2 ^ zsc := Nat.pow_le_pow_right (by omega) hmin; simpa using this
    have hv1 : (stA ct).val = ct.val + 3328 := by
      have h3328 : (3328#u64 : U64).val = 3328 := rfl
      rw [stA_eq, wa_valm, h3328]; exact Nat.mod_eq_of_lt (by omega)
    have hv2 : (maxA (L.mem s (scA ct))).val = (L.mem s (scA ct)).val + 72 := by
      have h72 : layout.sc.REFILL_MAX.val = 72 := by unfold layout.sc.REFILL_MAX; rfl
      change (L.mem s (scA ct)).val + 2 ^ zsc ≤ 2 ^ 64 at hfs
      unfold maxA; rw [wa_valm, h72]; exact Nat.mod_eq_of_lt (by omega)
    have hev := congrArg UScalar.val e; rw [hv1, hv2] at hev
    change ct.val + 4096 ≤ (L.mem s (scA ct)).val ∨ (L.mem s (scA ct)).val + 2 ^ zsc ≤ ct.val at hd; omega
  have hsts_eq : sched.set_thread_state st s ct sched.TS_RUNNING = ok s_vm :=
    set_thread_state_run_wrA hta hsc hrm hiq hma_al hst_ne_ma
  -- Extract scheduler/queue/spec postconditions from `sc_set_runnable_stateA` + `sts_all`
  have hall := WP.spec_and (WP.spec_and
    (sc_set_runnable_stateA J.sr hst hct hk hrun (ts := .running) rfl hv)
    (set_thread_state_exAnyA J.sr hst hct hk (ts := .running) rfl hv))
    (sts_all s ct sched.TS_RUNNING Z.Q Z.R J.sq hB hX hS hSg htH hnb_vm hne_rep (Or.inr hnb) hnoref
      ⟨fun _ _ _ _ _ => hrun_vm, fun _ _ _ => hrun_vm, fun _ => hrun_vm⟩)
  rw [hsts_eq, WP.spec_ok] at hall
  obtain ⟨⟨⟨σ', hsts, sr', hst', hkh', wS⟩, ⟨-, -, -, -, -, w2⟩⟩, ⟨sq1, hB1, hX1, hS1, hSg1, -, -⟩⟩ := hall
  have hsts_vm : setThreadState (Z := Unit) (specPtr ct) (.running) σ = ({((), σ_vm)}, False) := by
    have hst_eq : stUpdA σ (specPtr ct) x (.running) = σ_vm := rfl
    rw [← hst_eq]
    apply setThreadState_eqA σ (specPtr ct) x hk (.running)
    intro _ _
    obtain ⟨x0', hkt0', -, hsc_eq⟩ := J.j.1.sch.tcb ct hct
    rw [hk] at hkt0'; cases hkt0'
    have hsc_some : x.tcbSchedContext = some (scRenA m (L.mem s (scA ct))) := by
      rw [hsc_eq]; unfold optScA; simp [hsc]
    obtain ⟨y, n0, hy, hrm_eq⟩ := J.j.1.rest.refillMax _ hscC
    have hrm_eq' : y.scRefillMax = (L.rmax s (L.mem s (scA ct))).val := by
      rw [hrm_eq, LawfulStore.rmax, maxA_eqS]; rfl
    have hpos : 0 < y.scRefillMax := by
      by_contra h0; exact hrm (UScalar.eq_of_val_eq (by change (L.rmax s _).val = 0; omega))
    have hne_sc : scRenA m (L.mem s (scA ct)) ≠ specPtr ct := fun e => by rw [e, hk] at hy; cases hy
    exact schedulable_ofA (updKSc_same _ _ _) rfl hsc_some (by change (updKSc σ (specPtr ct) _).kheap _ = _; rw [updKSc_other _ hne_sc]; exact hy) hpos hNotRel
  have hσ'_eq : σ' = σ_vm :=
    congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hsts.symm.trans hsts_vm)))
  subst hσ'_eq
  have sq' : SchedQueuesInv st H.tcbs Z.Cs H.omega H s_vm Z.Q Z.R := sq1.congrX empty_congr
  have hstepW : WritesIn st s s_vm (SchedStepWA (st := st) Z m σ s) :=
    wS.mono fun b hb => hb.elim (fun h => Or.inl (Or.inr h))
      (fun e => by subst e; exact Or.inr (stA_tcbStepWA (fun u hu => J.sr.core.tcbs u hu) hct))
  have hSpecS : SpecSchedA σ σ_vm := by
    refine ⟨fun p => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    by_cases ep : p = specPtr ct
    · subst ep; exact Or.inr (Or.inl ⟨x, { x with tcbState := .running }, hk, updKSc_same _ _ _, ⟨rfl, rfl, rfl⟩⟩)
    · exact Or.inl (updKSc_other _ ep)
  have hSSz : SSzA σ σ_vm := fun p y k h => by
    by_cases ep : p = specPtr ct
    · subst ep; rw [updKSc_same] at h; cases h
    · exact ⟨y, by rwa [updKSc_other _ ep] at h⟩
  have hQk : QKeepA σ σ_vm := by
    refine ⟨fun p y hy => ?_, fun p x0 hp => ?_, fun p x0 hp => ?_, fun p y k hp => ?_, fun p y hp => ?_, DomKeepA.ofKey rfl⟩
    · by_cases ep : p = specPtr ct
      · subst ep; rw [updKSc_same] at hy; cases hy; exact ⟨x, hk, rfl⟩
      · exact ⟨y, by rwa [updKSc_other _ ep] at hy, rfl⟩
    · by_cases ep : p = specPtr ct
      · subst ep; rw [updKSc_same] at hp; cases hp
      · exact ⟨x0, by rwa [updKSc_other _ ep] at hp, List.Sublist.refl _⟩
    · by_cases ep : p = specPtr ct
      · subst ep; rw [updKSc_same] at hp; cases hp
      · exact ⟨x0, by rwa [updKSc_other _ ep] at hp, List.Sublist.refl _⟩
    · by_cases ep : p = specPtr ct
      · subst ep; rw [updKSc_same] at hp; cases hp
      · exact ⟨y, k, by rwa [updKSc_other _ ep] at hp, fun r => ⟨r, id⟩⟩
    · by_cases ep : p = specPtr ct
      · subst ep; rw [updKSc_same] at hp; cases hp
      · exact ⟨y, by rwa [updKSc_other _ ep] at hp, id⟩
  have kb : L.ksb s_vm = L.ksb s := L.ksb_wr _ _ _
  have osk := J.osKeep_stepA hstepW
  have capE : ∀ y ∈ OS, capA st s_vm y = capA st s y := fun y hy => osk.capA hy
  have hal_st : Aligned (stA ct) := by rw [stA_eq]; exact aligned_wa (by unfold Aligned; have := hta.align; omega) 3328#u64 (by decide)
  have hTcbOff : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (u ≠ ct ∨ K ≠ 3328#u64) → L.mem s_vm (wa u K) = L.mem s (wa u K) := fun u hu K hK1 hK8 hne => by
    refine mem_wr_neA hal_st (field_aligned (J.sr.core.tcbs u hu) hK1 hK8) (fun e => ?_)
    rw [stA_eq] at e
    exact field_ne hta (J.iplaced.e.tcb u hu) (by decide) hK1 (fun eu ev => by
      rcases hne with h | h
      · exact h eu.symm
      · exact h (UScalar.eq_of_val_eq ev.symm)) e
  have hNonTcb : ∀ p k, H p = some k → k ≠ .tcb → (∀ z, k ≠ .other z) →
      ∀ b, Aligned b → p.val ≤ b.val → b.val < p.val + 2 ^ k.bits → L.mem s_vm b = L.mem s b := fun p k hp hkT _ b hb h1 h2 => by
    refine mem_wr_neA hal_st hb (fun e => ?_)
    have hne : p ≠ ct := fun h => by rw [h, htH] at hp; cases hp; exact hkT rfl
    have hd := J.sys.ent.heap.disj p k ct .tcb hp htH hne
    have hv1 : (stA ct).val = ct.val + 3328 := by
      have h3328 : (3328#u64 : U64).val = 3328 := rfl
      rw [stA_eq, wa_valm, h3328]; exact Nat.mod_eq_of_lt (by have := hta.fits; omega)
    have := congrArg UScalar.val e; rw [hv1] at this
    change p.val + 2 ^ k.bits ≤ ct.val ∨ ct.val + 4096 ≤ p.val at hd; omega
  have hvsT : VsTyR st (L.ksb s_vm) (PoolSet st Pp s_vm) ∅ Tb Lv s_vm := by
    have hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s_vm b = L.mem s b := fun b hb => by
      refine hstepW.mem_eq (J.vsOk.al b hb) ?_
      by_cases ha : AsW (L.ksb s) b
      · obtain ⟨o, o1, o2, -, e⟩ := ha
        have ev : b.val = (L.ksb s).val + o.val := by rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by have := J.sys.ent.ksw; omega)
        exact J.asid_offStepA (by omega) (by omega)
      · exact J.vsr_offStepA J.vsOk hb ha
    exact (utVsPt_keepA J.sys.ent.vs kb hvs).1
  have ent' : EntryInvA3 st H Z.Cs OS U Ac Pp Tb Lv s_vm :=
    ppEntA3 J.sys.ent ⟨⟨Z.Q, Z.R, sq'⟩, hB1, hX1, hS1, hSg1⟩ kb hvsT
  have poolOff' : PoolOff st H Z.Cs OS s_vm := by
    refine poolOff_keepTableA (Z := Z) J.poolOff kb fun i => ?_
    have hv := AtOff.v i
    have ev : (wa (L.ksb s) (AtOff i)).val = (L.ksb s).val + (AtOff i).val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by have := J.sys.ent.ksw; omega)
    exact hstepW.mem_eq (by have := J.j.1.ksbAl; show _ % 8 = 0; omega) (J.asid_offStepA (by omega) (by omega))
  obtain ⟨ep', ntfn', reply', bufCover', idleNoFault', mcp', yieldRel'⟩ :=
    set_thread_state_vm_running_ipcA J hct hk hRunC hv hal_st hta hTcbOff hNonTcb
  have sinv' := set_thread_state_vm_running_sinvA J.sinv hk hrun
  have sidle' := set_thread_state_vm_running_sidleA J.sidle hk hrun
  have hSV' := set_thread_state_vm_running_svA J.schedValid hk
  obtain ⟨hrunVcpu', blkQ'⟩ := set_thread_state_vm_running_rvA J hk hal_st hrv0 hTcbOff
  have wv_vm : WritesIn st s s_vm (VW st H.tcbs Z.Cs Z.V {b | b ∈ Ub ∧ FrBw H OS b ∧ FrCw st OS s b} (L.ksb s) (· = ct)) :=
    (writesIn_wr hal_st).mono fun _ e => by subst e; exact Or.inr (Or.inr (Or.inl ⟨ct, htH, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩))
  have hi_vm : L.idleW s_vm = L.idleW s := by
    unfold LawfulStore.idleW
    have h8 : layout.node.IDLE_THREAD.val = 8 := by unfold layout.node.IDLE_THREAD; rfl
    have hna8 := nodeAt_val (J.sq.nodes _ J.sr.sch.cpuCs) (by rw [h8]; decide)
    have hal := nodeAt_aligned (J.sq.nodes _ J.sr.sch.cpuCs) (by rw [h8]; decide) (by rw [h8])
    rw [L.cpu_wr, nodeAt_of_ksb kb]
    exact mem_wr_neA hal_st hal (fun e => by
      have hd := (J.sq.nodes _ J.sr.sch.cpuCs).disj ct htH
      have h3328 : (3328#u64 : U64).val = 3328 := rfl
      have hv1 : (stA ct).val = ct.val + 3328 := by rw [stA_eq, wa_valm, h3328]; exact Nat.mod_eq_of_lt (by have := hta.fits; omega)
      have hv := congrArg UScalar.val e; rw [hv1, hna8, h8] at hv; unfold LawfulStore.nodeBase at hd hv; omega)
  have hCw_vm : ∀ y, y = ct → L.mem s (stA y) ≠ sched.TS_BLOCKED_ON_REPLY ∧ L.mem s (stA y) ≠ sched.TS_INACTIVE := fun y hy => by
    subst y
    refine ⟨hnr, fun hi => ?_⟩
    rcases hRunC with h | h | h
    · rw [h] at hi; have hv' := congrArg UScalar.val hi; simp [sched.TS_RUNNING, sched.TS_INACTIVE] at hv'
    · rw [h] at hi; have hv' := congrArg UScalar.val hi; simp [sched.TS_RESTART, sched.TS_INACTIVE] at hv'
    · rw [h] at hi; have hv' := congrArg UScalar.val hi; simp [sched.TS_RUNNING_VM, sched.TS_INACTIVE] at hv'
  obtain ⟨sysl_vm, symL_vm⟩ := sysL_symL_of_vwA J W wv_vm hi_vm hCw_vm
  have j5' : J5A st Z H OS s_vm σ_vm m := by
    have hTr := J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
    refine ⟨⟨MdbInvA.keepO hTr.lk hTr.tree J.j5.1.1 osk, IrqRunA.keepO hTr.lk J.j5.1.2.1 osk,
      HandlersActiveA.keepO hTr.lk J.j5.1.2.2 osk kb fun i hi => ?_⟩, J.j5.2.1,
      fun y hy hn => by rw [capE y hy]; exact J.j5.2.2 y hy hn⟩
    have hv := irqWordA_val J.sr.ksFit hi
    have hal_i : Aligned (irqWordA (L.ksb s) i) := by have := J.j.1.ksbAl; show _ % 8 = 0; omega
    exact hstepW.mem_eq hal_i (J.irq_offStepA hi)
  have j7' : J7A st (J7R2A st ar nA) Z H OS s_vm σ_vm m :=
    J7PpKA.keep (st := st) Z H OS s s_vm σ σ_vm m J.j7 kb osk
      (fun Pt Ub vr b hb => hstepW.mem_eq (vr.al b hb) (by
        by_cases ha : AsW (L.ksb s) b
        · obtain ⟨o, o1, o2, -, e⟩ := ha
          have ev : b.val = (L.ksb s).val + o.val := by rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by have := J.sys.ent.ksw; omega)
          exact J.asid_offStepA (by omega) (by omega)
        · exact J.vsr_offStepA vr hb ha))
  have J_vm : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s_vm a σ_vm m :=
    JStage3A.of_schedWr (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) J
      hstepW hSpecS hSSz hQk rfl J.j.1.ar (fun _ _ => rfl)
      (fun u hu y hy => by
        by_cases eu : u = ct
        · subst eu; rw [updKSc_same] at hy; cases hy; exact J.bufAl u hu x hk
        · rw [updKSc_other _ (fun e => eu (specPtr_inj e))] at hy; exact J.bufAl u hu y hy)
      ⟨ent', sysl_vm⟩ sq' poolOff' sr'
      (fun p y k hp => J.scCov p y k (by
        by_cases e : p = specPtr ct
        · rw [e, updKSc_same] at hp; cases hp
        · rwa [updKSc_other _ e] at hp))
      ep' ntfn' reply' bufCover' idleNoFault' mcp' yieldRel' sinv' sidle' hrunVcpu' blkQ' symL_vm hSV' j5' j7'
  exact ⟨hsts_vm, J_vm, hNoSw, J_vm.vcpuRec6A, osk⟩


end runHelpers

section decodeRun

variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
  {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

private theorem u64_sub_okR {x y : U64} (h : y.val ≤ x.val) :
    x - y = ok ⟨BitVec.ofNat 64 (x.val - y.val)⟩ := by
  change UScalar.sub x y = _; unfold UScalar.sub; rw [if_neg (Nat.not_lt.mpr h)]; rfl

private theorem u64_shl_okR {x y : U64} (hy : y.val < 64) :
    x <<< y = ok ⟨x.bv <<< y.val⟩ := by
  change UScalar.shiftLeft x y = _; unfold UScalar.shiftLeft
  have hy' : y.val < UScalarTy.numBits UScalarTy.U64 := hy
  rw [if_pos hy']; rfl

set_option maxHeartbeats 1200000 in
/-- **Label 69 (`ARMVCPURun`) on `JSyscallA → JStage3A`** (zero global `FrameMemRelA`; zero
hand-rebuilt records; all `hBufNotS2`/`hCurSched`/`hCurNoRun`/`hCurNotIdle`/`hNtfn` premises
eliminated from `JSyscallA`; only slice-local `FrameInputAgreeA` `[scope limit]` when `in_mask ≠ 0`). -/
theorem JSyscallA.vcpuRunA {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR)
    (hVR : VcpuVmRootA st ar AR) (hS2R : VcpuStage2RootA st ar AR)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (hCsN : ∀ c ∈ Z.Cs, c.val < n)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    {slot vc length buf : U64} {blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hcap : capA st s slot = .Vcpu vc) (hvc : vc ∈ Z.V)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    {mi : MessageInfo} {sl : CslotPtr} {excaps : List (Fl4SpecA64.Cap × CslotPtr)}
    {buffer : Option ObjRef} {args : List U64}
    (hfp : VcpuFrontPinA Z.th σ slot mi sl (.archObjectCap (.vcpuCap (specPtr vc))) excaps buffer (args.map UScalar.bv))
    (hlbl : fl4LabelOf mi.miLabel = .ext .armVCPURun)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    -- `[scope limit]` slice-local input-frame agreement on the 1 KiB window when `in_mask ≠ 0`.
    (hAgree : ∀ ptr sz rights mp ept asid va offset in_mask,
      capA st s (sbWordA (L.curW s)) = .Frame ptr sz rights false mp ept asid va →
      args[0]? = some offset → args[1]? = some in_mask → in_mask ≠ 0#u64 →
      FrameInputAgreeA st s σ (wa ptr offset))
    {s3 : S} {a3 : A}
    (hdec : syscall.decode_invocation st ar s a fl4_abi.label.ARMVCPURun length slot (.Vcpu vc)
      blk call don fp buf extra = ok (core.result.Result.Ok (), s3, a3)) :
    ∃ (x : Fl4SpecA64.Tcb) (frame offset inMask outMask : U64) (vgicSpec : Word × List Word)
      (hw' : HwRootA) (σ3 : Fl4SpecA64.State Unit),
      σ.kheap σ.curThread = some (.tcb x) ∧
      VcpuDecPinA call Z.th σ slot (.invokeArchObject (.vcpu (.run (specPtr vc) (specPtr (L.curW s)) (specPtr frame) offset.bv inMask.bv outMask.bv vgicSpec))) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit)
        (.vcpu (.run (specPtr vc) (specPtr (L.curW s)) (specPtr frame) offset.bv inMask.bv outMask.bv vgicSpec))).run
        (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m := by
  have J3 := J.toJStage3A
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits7, KLv, W⟩ := J7A.unp J3.j7
  have hpl := J3.vcPlacedA W
  have hU := J3.ubFootDisjA W
  have C := J.vcpuDecCtxA W hCs hCsN h1 hvc
  have RS := J3.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hCs128 : ∀ c ∈ Z.Cs, c.val < 128 := fun c hc => by
    have := hCs c hc; rw [h1] at this; omega
  have hcpu128 : (L.cpu s).val < 128 := hCs128 _ J3.j.1.sch.cpuCs
  set ct := L.curW s
  have hcurT : ct ∈ Z.T := J3.sr.curT
  have hdec0 := hdec
  unfold syscall.decode_invocation at hdec
  rw [show sched.cur_thread st s = ok ct from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok] at hdec
  dsimp only at hdec; unfold vcpu.decode at hdec
  simp only [fl4_abi.label.ARMVCPURun, fl4_abi.label.ARMVCPUWriteState, fl4_abi.label.ARMVCPUReadState,
    fl4_abi.label.ARMVCPUSetTCB, fl4_abi.label.ARMVCPUInjectIRQ, fl4_abi.label.ARMVCPUReadReg,
    fl4_abi.label.ARMVCPUWriteReg, fl4_abi.label.ARMVCPUAckVPPI] at hdec
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_pos trivial] at hdec
  unfold vcpu.decode_run at hdec
  cases hcall : call with
  | false => rw [hcall] at hdec; simp [error.illegal, bind_ok] at hdec
  | true =>
    rw [hcall, if_pos rfl] at hdec
    by_cases hlen3 : length < 3#u64
    · rw [if_pos hlen3] at hdec; simp [error.truncated, bind_ok] at hdec
    rw [if_neg hlen3] at hdec
    have hge3 : 3 ≤ args.length := by have : ¬ length.val < 3 := hlen3; omega
    cases hargs_eq : args with
    | nil => simp [hargs_eq] at hge3
    | cons offset rest1 =>
      cases hrest1_eq : rest1 with
      | nil => simp [hargs_eq, hrest1_eq] at hge3
      | cons in_mask rest2 =>
        cases hrest2_eq : rest2 with
        | nil => simp [hargs_eq, hrest1_eq, hrest2_eq] at hge3
        | cons out_mask rest3 =>
          rw [show sched.cur_thread st s = ok ct from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok,
              hargs 0#u64 offset (by simp [hargs_eq]), bind_ok,
              hargs 1#u64 in_mask (by simp [hargs_eq, hrest1_eq]), bind_ok,
              hargs 2#u64 out_mask (by simp [hargs_eq, hrest1_eq, hrest2_eq]), bind_ok] at hdec
          have hall_ok : fl4_abi.consts.vcpu_state_mask.ALL = ok 63#u64 :=
            eq_of_spec_fd Fl4ProofsA64.P0.Consts.fl4_abi.consts.vcpu_state_mask.ALL.spec
          rw [hall_ok, bind_ok, lift_okR, bind_ok, lift_okR, bind_ok] at hdec
          by_cases hm1 : ((in_mask &&& ~~~63#u64) != 0#u64) = true
          · rw [if_pos hm1] at hdec; simp [error.invalid_arg, bind_ok] at hdec
          rw [if_neg hm1, lift_okR, bind_ok, lift_okR, bind_ok] at hdec
          have hm1_0 : in_mask &&& ~~~63#u64 = 0#u64 := by by_contra hne; exact hm1 (bne_iff_ne.2 hne)
          have hm1_bv : ¬ (in_mask.bv &&& ~~~smAll ≠ 0) := by
            intro h; exact h (congrArg UScalar.bv hm1_0)
          by_cases hm2 : ((out_mask &&& ~~~63#u64) != 0#u64) = true
          · rw [if_pos hm2] at hdec; simp [error.invalid_arg, bind_ok] at hdec
          rw [if_neg hm2] at hdec
          have hm2_0 : out_mask &&& ~~~63#u64 = 0#u64 := by by_contra hne; exact hm2 (bne_iff_ne.2 hne)
          have hm2_bv : ¬ (out_mask.bv &&& ~~~smAll ≠ 0) := by
            intro h; exact h (congrArg UScalar.bv hm2_0)
          -- Read buffer cap from `obj.Tcb.slot ct SLOT_BUFFER`
          have hslot_buf : obj.Tcb.slot ct layout.tcb.SLOT_BUFFER = ok (sbWordA ct) := by
            simp [obj.Tcb.slot, lift, sbWordA, layout.tcb.SLOT_BUFFER, layout.cte.SIZE]
          have hsb_os : sbWordA ct ∈ OS :=
            J3.j5.2.1 _ ⟨ct, Or.inr ⟨(J3.sr.thT ct).2 hcurT, 2, by unfold tcbSlotsA; decide, (bufSlot_eqA ct).symm⟩⟩
          have hbuf_slot_cap : obj.Slot.cap st (sbWordA ct) s = ok (capA st s (sbWordA ct)) :=
            Fl4ProofsA64.P1.W7.R.ST.capA_eq s (sbWordA ct)
          rw [hslot_buf, bind_ok, hbuf_slot_cap, bind_ok] at hdec
          cases hcap_buf : capA st s (sbWordA ct) with
          | Frame ptr sz rights is_dev mapped ept asid va =>
            rw [hcap_buf] at hdec
            cases hdev : is_dev with
            | true => rw [hdev] at hdec; simp [error.illegal, bind_ok] at hdec
            | false =>
              rw [hdev] at hdec; dsimp only at hdec; rw [if_neg Bool.false_ne_true] at hdec
              by_cases hrw : (rights != capability.VM_READ_WRITE) = true
              · rw [if_pos hrw] at hdec; simp [error.illegal, bind_ok] at hdec
              rw [if_neg hrw] at hdec
              have hrights : rights = capability.VM_READ_WRITE := by
                by_contra hne; exact hrw (bne_iff_ne.2 hne)
              -- Derive `ept = false` directly from `J.bufNative`!
              have hept_f : ept = false := by
                have hbn := J.bufNative ct hcurT
                rw [bufSlot_eqA ct, capAtA_eq, hcap_buf] at hbn; exact hbn
              obtain ⟨bits, hbits_ok, hbits_val⟩ := frameSize_bits_eqR sz
              rw [hbits_ok, bind_ok, lift_okR, bind_ok] at hdec
              have hbits_lt64 : bits.val < 64 := by rw [hbits_val]; exact frameBitsA_lt64R sz
              have hbits_and : bits &&& 63#u64 = bits := by
                apply UScalar.eq_of_val_eq
                change bits.val &&& 63 = bits.val
                have h6 := Nat.and_two_pow_sub_one_eq_mod bits.val 6
                simp only [Nat.reducePow, Nat.reduceSub] at h6
                rw [h6]; exact Nat.mod_eq_of_lt hbits_lt64
              rw [hbits_and, u64_shl_okR hbits_lt64, bind_ok, lift_okR, bind_ok] at hdec
              set size1 : U64 := ⟨(1#u64 : U64).bv <<< bits.val⟩
              have hsize1_val : size1.val = 2 ^ frameBitsA sz := by
                have h1bv : (1#u64 : U64).bv = (1 : BitVec 64) := rfl
                change ((1#u64 : U64).bv <<< bits.val).toNat = 2 ^ frameBitsA sz
                rw [h1bv, hbits_val]; cases sz <;> decide
              by_cases hoff63 : ((offset &&& 63#u64) != 0#u64) = true
              · rw [if_pos hoff63] at hdec; simp [error.invalid_arg, bind_ok] at hdec
              rw [if_neg hoff63] at hdec
              have hoff63_0 : offset &&& 63#u64 = 0#u64 := by by_contra hne; exact hoff63 (bne_iff_ne.2 hne)
              have hoff_al64 : offset.val % 64 = 0 := by
                have hv : (offset &&& 63#u64).val = 0 := by rw [hoff63_0]; rfl
                change offset.val &&& 63 = 0 at hv
                have h6 := Nat.and_two_pow_sub_one_eq_mod offset.val 6
                simp only [Nat.reducePow, Nat.reduceSub] at h6; omega
              by_cases hge_sz : offset >= size1
              · rw [if_pos hge_sz] at hdec; simp [error.invalid_arg, bind_ok] at hdec
              rw [if_neg hge_sz] at hdec
              have hoff_lt : offset.val < size1.val := by
                have : ¬ size1.val ≤ offset.val := hge_sz; omega
              rw [u64_sub_okR (by omega), bind_ok] at hdec
              by_cases hlt_sm : (⟨BitVec.ofNat 64 (size1.val - offset.val)⟩ : U64) < fl4_abi.consts.vcpu_state_mask.SIZE
              · rw [if_pos hlt_sm] at hdec; simp [error.invalid_arg, bind_ok] at hdec
              rw [if_neg hlt_sm] at hdec
              have hrem : 1024 ≤ size1.val - offset.val := by
                have hsm : fl4_abi.consts.vcpu_state_mask.SIZE.val = 1024 := by
                  unfold fl4_abi.consts.vcpu_state_mask.SIZE; rfl
                have hsub_v : (⟨BitVec.ofNat 64 (size1.val - offset.val)⟩ : U64).val = size1.val - offset.val := by
                  change (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]
                  exact Nat.mod_eq_of_lt (by have := size1.bv.isLt; change size1.val < 2 ^ 64 at this; omega)
                change ¬ (⟨BitVec.ofNat 64 (size1.val - offset.val)⟩ : U64).val < fl4_abi.consts.vcpu_state_mask.SIZE.val at hlt_sm
                omega
              -- Read `vc.TCB`, `vcpu.bound ct`, `vc.RUN_CALLER`
              have htcb_off : vcpu.TCB = 0#u64 := by unfold vcpu.TCB; rfl
              have hrc_off : vcpu.RUN_CALLER = 24#u64 := by unfold vcpu.RUN_CALLER; rfl
              rw [htcb_off, lift_okR, bind_ok, wa_zeroR, L.read_eq, bind_ok] at hdec
              set v_tcb := L.mem s vc
              by_cases hvt0 : v_tcb = 0#u64
              · rw [if_pos hvt0] at hdec; simp [error.illegal, bind_ok] at hdec
              rw [if_neg hvt0] at hdec
              by_cases hvt_ct : v_tcb = ct
              · rw [if_pos hvt_ct] at hdec; simp [error.illegal, bind_ok] at hdec
              rw [if_neg hvt_ct] at hdec
              have hvb_eq : vcpu.bound st s ct = ok (L.mem s (wa ct 3664#u64)) := by
                unfold vcpu.bound
                rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec, bind_ok, lift_okR, bind_ok, L.read_eq]
              rw [hvb_eq, bind_ok] at hdec
              by_cases hct_v : (L.mem s (wa ct 3664#u64) != 0#u64) = true
              · rw [if_pos hct_v] at hdec; simp [error.illegal, bind_ok] at hdec
              rw [if_neg hct_v, hrc_off, lift_okR, bind_ok, L.read_eq, bind_ok] at hdec
              have hct_v0 : L.mem s (wa ct 3664#u64) = 0#u64 := by by_contra hne; exact hct_v (bne_iff_ne.2 hne)
              by_cases hrc_nz : (L.mem s (wa vc 24#u64) != 0#u64) = true
              · rw [if_pos hrc_nz] at hdec; simp at hdec
              rw [if_neg hrc_nz] at hdec
              have hrc0 : L.mem s (wa vc 24#u64) = 0#u64 := by by_contra hne; exact hrc_nz (bne_iff_ne.2 hne)
              -- Frame window properties from `W.fu` + `J3.sys.ent.heap`
              have hvtT : v_tcb ∈ Z.T := (J3.vcRun.vtcb vc hvc).resolve_left hvt0
              set frame := wa ptr offset
              have hptrF : FrAt H ptr bits :=
                W.cc.fo (sbWordA ct) hsb_os ptr sz rights mapped ept asid va (by rwa [hdev] at hcap_buf) bits hbits_ok
              have hptrAl : ptr.val % 2 ^ frameBitsA sz = 0 := by
                rw [← hbits_val]; exact hptrF.al J3.sys.ent.heap
              have hptrFit : ptr.val + 2 ^ frameBitsA sz ≤ 2 ^ 64 := by
                rw [← hbits_val]; exact hptrF.fits J3.sys.ent.heap
              have hfr_val : frame.val = ptr.val + offset.val := by
                rw [wa_valP, Nat.mod_eq_of_lt (by omega)]
              have hfr_fit : frame.val + 1024 ≤ 2 ^ 64 := by omega
              have hfr_al : Aligned frame := by
                unfold Aligned; rw [hfr_val]
                have h64_dvd : 64 ∣ 2 ^ frameBitsA sz := by cases sz <;> decide
                have hptr8 : ptr.val % 8 = 0 :=
                  Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (by decide : 8 ∣ 64) (Nat.dvd_trans h64_dvd (Nat.dvd_iff_mod_eq_zero.mpr hptrAl)))
                omega
              have hWin : FrameWinA Ub frame := by
                refine ⟨hfr_fit, fun k hk => ?_⟩
                have h8k_lt : 8 * k < 2 ^ 64 := by omega
                have h8k_v : (⟨BitVec.ofNat 64 (8 * k)⟩ : U64).val = 8 * k := by
                  change (BitVec.ofNat 64 (8 * k)).toNat = 8 * k
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8k_lt]
                have hal_fk : Aligned (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩) :=
                  aligned_wa hfr_al _ (by rw [h8k_v]; omega)
                have hval_fk : (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩).val = ptr.val + offset.val + 8 * k := by
                  rw [wa_valP, h8k_v, hfr_val, Nat.mod_eq_of_lt (by omega)]
                exact W.fu (sbWordA ct) hsb_os ptr sz rights mapped ept asid va (by rwa [hdev] at hcap_buf) bits hbits_ok
                  _ hal_fk (by omega) (by rw [hbits_val]; omega)
              have hfr_dt : ∀ t ∈ Z.T, ∀ k < 128, ∀ K : U64, K.val < 4096 → wa frame ⟨BitVec.ofNat 64 (8 * k)⟩ ≠ wa t K := fun t ht k hk K hK e => by
                have htH : t ∈ H.tcbs := J3.tcbs ▸ ht
                change H t = some .tcb at htH
                have hd0 := hptrF.disjK J3.sys.ent.heap htH (fun z => by simp)
                have hft := (hU.tcb_al t ht).fits
                have hv1 : (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩).val = frame.val + 8 * k := by
                  rw [wa_valP]; change (frame.val + (BitVec.ofNat 64 (8 * k)).toNat) % 2 ^ 64 = _
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                have hv2 : (wa t K).val = t.val + K.val := by rw [wa_valP, Nat.mod_eq_of_lt (by omega)]
                have hv := congrArg UScalar.val e; rw [hv1, hv2] at hv
                rw [hbits_val] at hd0
                have hd : ptr.val + 2 ^ frameBitsA sz ≤ t.val ∨ t.val + 4096 ≤ ptr.val := hd0.symm
                omega
              -- Bind `num_lrs`, `vcpu_gic_version`, VGIC masks
              rw [lift_okR, bind_ok, vcpu_num_lrs_eqA hP a, bind_ok] at hdec
              obtain ⟨g, hg_eq, hgv⟩ := hP.gic a
              rw [hg_eq, bind_ok] at hdec
              have hsmV : fl4_abi.consts.vcpu_state_mask.VGIC = ok 8#u64 := by unfold fl4_abi.consts.vcpu_state_mask.VGIC; rfl
              have hsmL : fl4_abi.consts.vcpu_state_mask.VGIC_LR = ok 32#u64 := by unfold fl4_abi.consts.vcpu_state_mask.VGIC_LR; rfl
              rw [hsmV, bind_ok, hsmL, bind_ok, lift_okR, bind_ok, lift_okR, bind_ok] at hdec
              have hAg_m : in_mask ≠ 0#u64 → FrameInputAgreeA st s σ frame := fun hm => by
                simpa [frame] using hAgree ptr sz rights mapped ept asid va offset in_mask (hdev ▸ hcap_buf)
                  (by simp [hargs_eq]) (by simp [hargs_eq, hrest1_eq]) hm
              -- Step A + B: read VGIC frame (if `(in_mask &&& (8 ||| 32)) != 0`), stall (no-op on 1-node), arch flush (`AR a3' Z.hw`), write `vc.OWNER_CPU`
              have hst_noop : ∀ (x : U64), (if x != sched.TS_INACTIVE then smp.remote_tcb_stall st ar s a v_tcb else ok (s, a)) = ok (s, a) := fun x => by
                by_cases hi : (x != sched.TS_INACTIVE) = true
                · rw [if_pos hi]; exact C.hStallT hvt0
                · rw [if_neg hi]
              have hfl_state : ∀ (fi : U64), ∃ a4, ar.vcpu_flush_state a vc fi = ok a4 ∧ AR a4 Z.hw := fun fi =>
                spec_ex_fd (hAK.vcpu_flush_state a Z.hw vc fi J3.j.1.ar)
              have hvg_step : ∃ (a3' : A) (vgic : U64 × Array U64 16#usize) (vgicSpec : Word × List Word),
                  AR a3' Z.hw ∧
                  (do
                    let s4' ← vcpu.write_state_from_frame st ar (L.wr s (wa vc 8#u64) (wa (L.cpu s) 1#u64)) a3' vc frame in_mask vgic
                    let i22 ← lift (wa vc vcpu.RUN_CALLER)
                    let s5' ← st.write s4' i22 ct
                    let i23 ← lift (wa vc vcpu.RUN_OFFSET)
                    let s6' ← st.write s5' i23 offset
                    let i24 ← lift (wa vc vcpu.RUN_OUT_MASK)
                    let s7' ← st.write s6' i24 out_mask
                    let i25 ← layout.tcb.RUN_VCPU
                    let i26 ← lift (wa ct i25)
                    let s8' ← st.write s7' i26 vc
                    let (s9', a4') ← vspace.set_stage2_root st ar s8' a3' v_tcb
                    let s10' ← sched.set_thread_state st s9' ct sched.TS_RUNNING_VM
                    let (s11', a5') ← vcpu.check st ar s10' a4' ct
                    ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s11', a5')) =
                    ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a3) ∧
                  (in_mask.bv &&& (smVgic ||| smVgicLr) ≠ 0 →
                    vgic.1.bv = vgicSpec.1 ∧ vgicSpec.1 >>> 32 = 0 ∧
                    vgicSpec.2.length = fl4NumLrs ∧
                    (∀ j, j < fl4NumLrs → (vgic.2.val[j]!).bv = vgicSpec.2[j]!) ∧
                    readVgicFrame (specPtr frame) σ = ({(some vgicSpec, σ)}, False)) ∧
                  (in_mask.bv &&& (smVgic ||| smVgicLr) = 0 → vgicSpec = (0, [])) := by
                have how_off : vcpu.OWNER_CPU = 8#u64 := by unfold vcpu.OWNER_CPU; rfl
                by_cases hvg_m : (in_mask &&& (8#u64 ||| 32#u64) != 0#u64) = true
                · have hvg_mb : in_mask.bv &&& (smVgic ||| smVgicLr) ≠ 0 := fun e => by
                    have : in_mask &&& (8#u64 ||| 32#u64) = 0#u64 := u64_eq_of_bv_eqR e; simp [this] at hvg_m
                  have hmnz : in_mask ≠ 0#u64 := fun e => by subst e; exact hvg_mb (by decide)
                  rw [if_pos hvg_m] at hdec
                  have hread_vg := read_vgic_frame_localA (st := st) (Z := Z) hfr_fit hfr_al (hAg_m hmnz)
                    (fun k hk => by rcases W.col.kb.ksU _ (hWin.2 k hk) with h | h <;> (unfold ksSizeA; omega))
                  unfold fl4GicV3 at hread_vg; rw [← hgv] at hread_vg
                  obtain ⟨res, hres_eq, hres_sp⟩ := spec_ex_fd hread_vg
                  rw [hres_eq, bind_ok] at hdec
                  cases res with
                  | none => simp [error.invalid_arg, bind_ok] at hdec
                  | some vg =>
                    rcases vg with ⟨vgHcr, vgArr⟩
                    obtain ⟨lrsList, hlrs_len, hlrs_arr, hread_spec⟩ := hres_sp
                    have hal3 : ∀ k < 128, bufAddr (specPtr frame) k &&& Fl4SpecA64.mask 3 = 0 := fun k hk => by
                      rw [← specPtr_wa_wordA (by omega)]
                      exact specPtr_al3R (aligned_wa hfr_al _ (by
                        change (BitVec.ofNat 64 (8 * k)).toNat % 8 = 0
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]; omega))
                    have hvg_u32 : vgHcr.bv >>> 32 = 0 := by
                      rw [readVgicFrame_eqA _ _ hal3] at hread_spec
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
                    dsimp only at hdec
                    have hst_c : (if (L.mem s (stA v_tcb) != sched.TS_INACTIVE) = true then smp.remote_tcb_stall st ar s a v_tcb else ok (s, a)) = ok (s, a) := by
                      split_ifs
                      · exact C.hStallT hvt0
                      · rfl
                    rw [eq_of_spec_fd (obj.Tcb.state.spec s v_tcb), bind_ok, hst_c, do_ok_prod,
                        L.cur_cpu_eq, bind_ok, lift_okR, bind_ok, how_off, lift_okR, bind_ok, L.read_eq, bind_ok] at hdec
                    have hfinish : ∀ a3' : A, AR a3' Z.hw →
                        (do
                          let (a3_0, vgic_0) ← ok (a3', (vgHcr, vgArr))
                          let i21 ← ok (wa vc 8#u64)
                          let s3_0 ← st.write s i21 (wa (L.cpu s) 1#u64)
                          let s4' ← vcpu.write_state_from_frame st ar s3_0 a3_0 vc frame in_mask vgic_0
                          let i22 ← ok (wa vc 24#u64)
                          let s5' ← st.write s4' i22 ct
                          let i23 ← lift (wa vc vcpu.RUN_OFFSET)
                          let s6' ← st.write s5' i23 offset
                          let i24 ← lift (wa vc vcpu.RUN_OUT_MASK)
                          let s7' ← st.write s6' i24 out_mask
                          let i25 ← layout.tcb.RUN_VCPU
                          let i26 ← lift (wa ct i25)
                          let s8' ← st.write s7' i26 vc
                          let (s9', a4') ← vspace.set_stage2_root st ar s8' a3_0 v_tcb
                          let s10' ← sched.set_thread_state st s9' ct sched.TS_RUNNING_VM
                          let (s11', a5') ← vcpu.check st ar s10' a4' ct
                          ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s11', a5')) =
                          ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a3) →
                        ∃ (a3' : A) (vgic : U64 × Array U64 16#usize) (vgicSpec : Fl4SpecA64.Word × List Fl4SpecA64.Word),
                          AR a3' Z.hw ∧
                          (do
                            let s4' ← vcpu.write_state_from_frame st ar (L.wr s (wa vc 8#u64) (wa (L.cpu s) 1#u64)) a3' vc frame in_mask vgic
                            let i22 ← lift (wa vc vcpu.RUN_CALLER)
                            let s5' ← st.write s4' i22 ct
                            let i23 ← lift (wa vc vcpu.RUN_OFFSET)
                            let s6' ← st.write s5' i23 offset
                            let i24 ← lift (wa vc vcpu.RUN_OUT_MASK)
                            let s7' ← st.write s6' i24 out_mask
                            let i25 ← layout.tcb.RUN_VCPU
                            let i26 ← lift (wa ct i25)
                            let s8' ← st.write s7' i26 vc
                            let (s9', a4') ← vspace.set_stage2_root st ar s8' a3' v_tcb
                            let s10' ← sched.set_thread_state st s9' ct sched.TS_RUNNING_VM
                            let (s11', a5') ← vcpu.check st ar s10' a4' ct
                            ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s11', a5')) =
                            ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a3) ∧
                          (in_mask.bv &&& (smVgic ||| smVgicLr) ≠ 0 →
                            vgic.1.bv = vgicSpec.1 ∧ vgicSpec.1 >>> 32 = 0 ∧
                            vgicSpec.2.length = fl4NumLrs ∧
                            (∀ j, j < fl4NumLrs → (vgic.2.val[j]!).bv = vgicSpec.2[j]!) ∧
                            readVgicFrame (specPtr frame) σ = ({(some vgicSpec, σ)}, False)) ∧
                          (in_mask.bv &&& (smVgic ||| smVgicLr) = 0 → vgicSpec = (0, [])) := by
                      intro a3' hAR3' hd_in
                      rw [do_ok_prod, bind_ok, L.write_eq, bind_ok,
                          show (ok (wa vc 24#u64) : Result U64) = lift (wa vc vcpu.RUN_CALLER) from by unfold vcpu.RUN_CALLER; rfl] at hd_in
                      exact ⟨a3', (vgHcr, vgArr), (vgHcr.bv, lrsList), hAR3', hd_in,
                        fun _ => ⟨rfl, hvg_u32, hlrs_len, hlrs_arr, hread_spec⟩,
                        fun h0 => absurd h0 hvg_mb⟩
                    have hfl_branch : (do
                          let (a3_0, vgic_0) ← (do
                            let i21 ← ok (in_mask &&& 8#u64)
                            let (vgic1, flush_in) ←
                              if i21 = 0#u64 then do
                                let i22 ← lift (in_mask &&& 32#u64)
                                if i22 != 0#u64 then
                                  let i24 ← lift (vgHcr &&& 240#u64)
                                  let i25 ← if i24 != 0#u64 then ok (in_mask ||| 8#u64) else ok in_mask
                                  ok ((vgHcr, vgArr), i25)
                                else ok ((vgHcr, vgArr), in_mask)
                              else ok ((vgHcr, vgArr), in_mask)
                            let a4 ← ar.vcpu_flush_state a vc flush_in
                            ok (a4, vgic1))
                          let i21 ← ok (wa vc 8#u64)
                          let s3_0 ← st.write s i21 (wa (L.cpu s) 1#u64)
                          let s4' ← vcpu.write_state_from_frame st ar s3_0 a3_0 vc frame in_mask vgic_0
                          let i22 ← ok (wa vc 24#u64)
                          let s5' ← st.write s4' i22 ct
                          let i23 ← lift (wa vc vcpu.RUN_OFFSET)
                          let s6' ← st.write s5' i23 offset
                          let i24 ← lift (wa vc vcpu.RUN_OUT_MASK)
                          let s7' ← st.write s6' i24 out_mask
                          let i25 ← layout.tcb.RUN_VCPU
                          let i26 ← lift (wa ct i25)
                          let s8' ← st.write s7' i26 vc
                          let (s9', a4') ← vspace.set_stage2_root st ar s8' a3_0 v_tcb
                          let s10' ← sched.set_thread_state st s9' ct sched.TS_RUNNING_VM
                          let (s11', a5') ← vcpu.check st ar s10' a4' ct
                          ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s11', a5')) =
                          ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a3) →
                        ∃ (a3' : A) (vgic : U64 × Array U64 16#usize) (vgicSpec : Fl4SpecA64.Word × List Fl4SpecA64.Word),
                          AR a3' Z.hw ∧
                          (do
                            let s4' ← vcpu.write_state_from_frame st ar (L.wr s (wa vc 8#u64) (wa (L.cpu s) 1#u64)) a3' vc frame in_mask vgic
                            let i22 ← lift (wa vc vcpu.RUN_CALLER)
                            let s5' ← st.write s4' i22 ct
                            let i23 ← lift (wa vc vcpu.RUN_OFFSET)
                            let s6' ← st.write s5' i23 offset
                            let i24 ← lift (wa vc vcpu.RUN_OUT_MASK)
                            let s7' ← st.write s6' i24 out_mask
                            let i25 ← layout.tcb.RUN_VCPU
                            let i26 ← lift (wa ct i25)
                            let s8' ← st.write s7' i26 vc
                            let (s9', a4') ← vspace.set_stage2_root st ar s8' a3' v_tcb
                            let s10' ← sched.set_thread_state st s9' ct sched.TS_RUNNING_VM
                            let (s11', a5') ← vcpu.check st ar s10' a4' ct
                            ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s11', a5')) =
                            ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a3) ∧
                          (in_mask.bv &&& (smVgic ||| smVgicLr) ≠ 0 →
                            vgic.1.bv = vgicSpec.1 ∧ vgicSpec.1 >>> 32 = 0 ∧
                            vgicSpec.2.length = fl4NumLrs ∧
                            (∀ j, j < fl4NumLrs → (vgic.2.val[j]!).bv = vgicSpec.2[j]!) ∧
                            readVgicFrame (specPtr frame) σ = ({(some vgicSpec, σ)}, False)) ∧
                          (in_mask.bv &&& (smVgic ||| smVgicLr) = 0 → vgicSpec = (0, [])) := by
                      intro hd_in
                      rw [bind_ok] at hd_in
                      by_cases h1i : in_mask &&& 8#u64 = 0#u64
                      · rw [if_pos h1i, lift_okR, bind_ok] at hd_in
                        by_cases h2i : (in_mask &&& 32#u64 != 0#u64) = true
                        · rw [if_pos h2i, lift_okR, bind_ok] at hd_in
                          by_cases h3i : (vgHcr &&& 240#u64 != 0#u64) = true
                          · rw [if_pos h3i, bind_ok, do_ok_prod] at hd_in
                            obtain ⟨a4, h4, hAR4⟩ := hfl_state (in_mask ||| 8#u64)
                            rw [h4, bind_ok] at hd_in; exact hfinish a4 hAR4 hd_in
                          · rw [if_neg h3i, bind_ok, do_ok_prod] at hd_in
                            obtain ⟨a4, h4, hAR4⟩ := hfl_state in_mask
                            rw [h4, bind_ok] at hd_in; exact hfinish a4 hAR4 hd_in
                        · rw [if_neg h2i, do_ok_prod] at hd_in
                          obtain ⟨a4, h4, hAR4⟩ := hfl_state in_mask
                          rw [h4, bind_ok] at hd_in; exact hfinish a4 hAR4 hd_in
                      · rw [if_neg h1i, do_ok_prod] at hd_in
                        obtain ⟨a4, h4, hAR4⟩ := hfl_state in_mask
                        rw [h4, bind_ok] at hd_in; exact hfinish a4 hAR4 hd_in
                    by_cases hp0 : (L.mem s (wa vc 8#u64) != 0#u64) = true
                    · rw [if_pos hp0] at hdec
                      by_cases hpm : (L.mem s (wa vc 8#u64) != wa (L.cpu s) 1#u64) = true
                      · rw [if_pos hpm] at hdec
                        obtain ⟨a4, h4, hAR4⟩ := spec_ex_fd (hAK.vcpu_flush a Z.hw vc J3.j.1.ar)
                        obtain ⟨a5, h5, hAR5⟩ := spec_ex_fd (hAK.fpu_flush a4 Z.hw v_tcb hAR4)
                        obtain ⟨a6, h6, hAR6⟩ := spec_ex_fd (hAK.fpu_release a5 Z.hw v_tcb hAR5)
                        rw [h4, bind_ok, h5, bind_ok, h6, bind_ok] at hdec
                        exact hfinish a6 hAR6 hdec
                      · rw [if_neg hpm] at hdec; exact hfl_branch hdec
                    · rw [if_neg hp0] at hdec; exact hfl_branch hdec
                · have hvg_m0 : in_mask.bv &&& (smVgic ||| smVgicLr) = 0 := by
                    have h0 : in_mask &&& (8#u64 ||| 32#u64) = 0#u64 := by
                      by_contra hne; exact hvg_m (bne_iff_ne.2 hne)
                    exact congrArg UScalar.bv h0
                  have hst_c : (if (L.mem s (stA v_tcb) != sched.TS_INACTIVE) = true then smp.remote_tcb_stall st ar s a v_tcb else ok (s, a)) = ok (s, a) := by
                    split_ifs
                    · exact C.hStallT hvt0
                    · rfl
                  rw [if_neg hvg_m, eq_of_spec_fd (obj.Tcb.state.spec s v_tcb), bind_ok, hst_c, do_ok_prod,
                      L.cur_cpu_eq, bind_ok, lift_okR, bind_ok, how_off, lift_okR, bind_ok, L.read_eq, bind_ok] at hdec
                  have hfinish0 : ∀ a3' : A, AR a3' Z.hw →
                      (do
                        let a3_0 ← ok a3'
                        let i21 ← ok (wa vc 8#u64)
                        let s3_0 ← st.write s i21 (wa (L.cpu s) 1#u64)
                        let s4' ← vcpu.write_state_from_frame st ar s3_0 a3_0 vc frame in_mask (0#u64, Array.repeat 16#usize 0#u64)
                        let i22 ← ok (wa vc 24#u64)
                        let s5' ← st.write s4' i22 ct
                        let i23 ← lift (wa vc vcpu.RUN_OFFSET)
                        let s6' ← st.write s5' i23 offset
                        let i24 ← lift (wa vc vcpu.RUN_OUT_MASK)
                        let s7' ← st.write s6' i24 out_mask
                        let i25 ← layout.tcb.RUN_VCPU
                        let i26 ← lift (wa ct i25)
                        let s8' ← st.write s7' i26 vc
                        let (s9', a4') ← vspace.set_stage2_root st ar s8' a3_0 v_tcb
                        let s10' ← sched.set_thread_state st s9' ct sched.TS_RUNNING_VM
                        let (s11', a5') ← vcpu.check st ar s10' a4' ct
                        ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s11', a5')) =
                        ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a3) →
                      ∃ (a3' : A) (vgic : U64 × Array U64 16#usize) (vgicSpec : Fl4SpecA64.Word × List Fl4SpecA64.Word),
                        AR a3' Z.hw ∧
                        (do
                          let s4' ← vcpu.write_state_from_frame st ar (L.wr s (wa vc 8#u64) (wa (L.cpu s) 1#u64)) a3' vc frame in_mask vgic
                          let i22 ← lift (wa vc vcpu.RUN_CALLER)
                          let s5' ← st.write s4' i22 ct
                          let i23 ← lift (wa vc vcpu.RUN_OFFSET)
                          let s6' ← st.write s5' i23 offset
                          let i24 ← lift (wa vc vcpu.RUN_OUT_MASK)
                          let s7' ← st.write s6' i24 out_mask
                          let i25 ← layout.tcb.RUN_VCPU
                          let i26 ← lift (wa ct i25)
                          let s8' ← st.write s7' i26 vc
                          let (s9', a4') ← vspace.set_stage2_root st ar s8' a3' v_tcb
                          let s10' ← sched.set_thread_state st s9' ct sched.TS_RUNNING_VM
                          let (s11', a5') ← vcpu.check st ar s10' a4' ct
                          ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s11', a5')) =
                          ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a3) ∧
                        (in_mask.bv &&& (smVgic ||| smVgicLr) ≠ 0 →
                          vgic.1.bv = vgicSpec.1 ∧ vgicSpec.1 >>> 32 = 0 ∧
                          vgicSpec.2.length = fl4NumLrs ∧
                          (∀ j, j < fl4NumLrs → (vgic.2.val[j]!).bv = vgicSpec.2[j]!) ∧
                          readVgicFrame (specPtr frame) σ = ({(some vgicSpec, σ)}, False)) ∧
                        (in_mask.bv &&& (smVgic ||| smVgicLr) = 0 → vgicSpec = (0, [])) := by
                    intro a3' hAR3' hd_in
                    rw [bind_ok, bind_ok, L.write_eq, bind_ok,
                        show (ok (wa vc 24#u64) : Result U64) = lift (wa vc vcpu.RUN_CALLER) from by unfold vcpu.RUN_CALLER; rfl] at hd_in
                    exact ⟨a3', (0#u64, Array.repeat 16#usize 0#u64), (0, []), hAR3', hd_in,
                      fun hne => absurd hvg_m0 hne, fun _ => rfl⟩
                  have hfl_branch0 : (do
                        let a3_0 ← (do
                          let i21 ← ok (in_mask &&& 8#u64)
                          let flush_in ←
                            if i21 = 0#u64 then do
                              let i22 ← lift (in_mask &&& 32#u64)
                              if i22 != 0#u64 then
                                let i23 ← lift (0#u64 &&& 240#u64)
                                if i23 != 0#u64 then ok (in_mask ||| 8#u64) else ok in_mask
                              else ok in_mask
                            else ok in_mask
                          ar.vcpu_flush_state a vc flush_in)
                        let i21 ← ok (wa vc 8#u64)
                        let s3_0 ← st.write s i21 (wa (L.cpu s) 1#u64)
                        let s4' ← vcpu.write_state_from_frame st ar s3_0 a3_0 vc frame in_mask (0#u64, Array.repeat 16#usize 0#u64)
                        let i22 ← ok (wa vc 24#u64)
                        let s5' ← st.write s4' i22 ct
                        let i23 ← lift (wa vc vcpu.RUN_OFFSET)
                        let s6' ← st.write s5' i23 offset
                        let i24 ← lift (wa vc vcpu.RUN_OUT_MASK)
                        let s7' ← st.write s6' i24 out_mask
                        let i25 ← layout.tcb.RUN_VCPU
                        let i26 ← lift (wa ct i25)
                        let s8' ← st.write s7' i26 vc
                        let (s9', a4') ← vspace.set_stage2_root st ar s8' a3_0 v_tcb
                        let s10' ← sched.set_thread_state st s9' ct sched.TS_RUNNING_VM
                        let (s11', a5') ← vcpu.check st ar s10' a4' ct
                        ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s11', a5')) =
                        ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a3) →
                      ∃ (a3' : A) (vgic : U64 × Array U64 16#usize) (vgicSpec : Fl4SpecA64.Word × List Fl4SpecA64.Word),
                        AR a3' Z.hw ∧
                        (do
                          let s4' ← vcpu.write_state_from_frame st ar (L.wr s (wa vc 8#u64) (wa (L.cpu s) 1#u64)) a3' vc frame in_mask vgic
                          let i22 ← lift (wa vc vcpu.RUN_CALLER)
                          let s5' ← st.write s4' i22 ct
                          let i23 ← lift (wa vc vcpu.RUN_OFFSET)
                          let s6' ← st.write s5' i23 offset
                          let i24 ← lift (wa vc vcpu.RUN_OUT_MASK)
                          let s7' ← st.write s6' i24 out_mask
                          let i25 ← layout.tcb.RUN_VCPU
                          let i26 ← lift (wa ct i25)
                          let s8' ← st.write s7' i26 vc
                          let (s9', a4') ← vspace.set_stage2_root st ar s8' a3' v_tcb
                          let s10' ← sched.set_thread_state st s9' ct sched.TS_RUNNING_VM
                          let (s11', a5') ← vcpu.check st ar s10' a4' ct
                          ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s11', a5')) =
                          ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a3) ∧
                        (in_mask.bv &&& (smVgic ||| smVgicLr) ≠ 0 →
                          vgic.1.bv = vgicSpec.1 ∧ vgicSpec.1 >>> 32 = 0 ∧
                          vgicSpec.2.length = fl4NumLrs ∧
                          (∀ j, j < fl4NumLrs → (vgic.2.val[j]!).bv = vgicSpec.2[j]!) ∧
                          readVgicFrame (specPtr frame) σ = ({(some vgicSpec, σ)}, False)) ∧
                        (in_mask.bv &&& (smVgic ||| smVgicLr) = 0 → vgicSpec = (0, [])) := by
                    intro hd_in
                    rw [bind_ok] at hd_in
                    by_cases h1i : in_mask &&& 8#u64 = 0#u64
                    · rw [if_pos h1i, lift_okR, bind_ok] at hd_in
                      by_cases h2i : (in_mask &&& 32#u64 != 0#u64) = true
                      · rw [if_pos h2i, lift_okR, bind_ok, if_neg (by decide), bind_ok] at hd_in
                        obtain ⟨a4, h4, hAR4⟩ := hfl_state in_mask
                        rw [h4] at hd_in; exact hfinish0 a4 hAR4 hd_in
                      · rw [if_neg h2i, bind_ok] at hd_in
                        obtain ⟨a4, h4, hAR4⟩ := hfl_state in_mask
                        rw [h4] at hd_in; exact hfinish0 a4 hAR4 hd_in
                    · rw [if_neg h1i, bind_ok] at hd_in
                      obtain ⟨a4, h4, hAR4⟩ := hfl_state in_mask
                      rw [h4] at hd_in; exact hfinish0 a4 hAR4 hd_in
                  by_cases hp0 : (L.mem s (wa vc 8#u64) != 0#u64) = true
                  · rw [if_pos hp0] at hdec
                    by_cases hpm : (L.mem s (wa vc 8#u64) != wa (L.cpu s) 1#u64) = true
                    · rw [if_pos hpm] at hdec
                      obtain ⟨a4, h4, hAR4⟩ := spec_ex_fd (hAK.vcpu_flush a Z.hw vc J3.j.1.ar)
                      obtain ⟨a5, h5, hAR5⟩ := spec_ex_fd (hAK.fpu_flush a4 Z.hw v_tcb hAR4)
                      obtain ⟨a6, h6, hAR6⟩ := spec_ex_fd (hAK.fpu_release a5 Z.hw v_tcb hAR5)
                      rw [h4, bind_ok, h5, bind_ok, h6] at hdec
                      exact hfinish0 a6 hAR6 hdec
                    · rw [if_neg hpm] at hdec; exact hfl_branch0 hdec
                  · rw [if_neg hp0] at hdec; exact hfl_branch0 hdec
              obtain ⟨a3', vgic, vgicSpec, hAR3', hdec_vg, hvg_pos, hvg_zero⟩ := hvg_step
              -- Step C: `vcpu_set_owner_stage3TA` → `vcpu_write_state_from_frame_stage3TA` → `vcpu_enter_run_vm_stage3A` → `vcpu_check_running_vm_stage3A`!
              have hJ3_a3 : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
                  (J7A st (J7R2A st ar hPl.ipa)) s a3' σ m :=
                { J3.toTA J.sact J.noSwitch with j := ⟨{ J3.j.1 with ar := hAR3' }, J3.j.2⟩ }
              have R6_0 : VcpuRec6A st Z H OS Bf s σ := J3.vcpuRec6A
              obtain ⟨J_ow, R6_ow, osk_ow, hw_ow⟩ := vcpu_set_owner_stage3TA hJ3_a3 R6_0 hpl hcpu128 hvc
              set s_ow := L.wr s (wa vc 8#u64) (wa (L.cpu s) 1#u64)
              have hksb_ow : L.ksb s_ow = L.ksb s := hw_ow.1
              have hAg_ow : in_mask ≠ 0#u64 → FrameInputAgreeA st s_ow σ frame := fun hm k hk => by
                have h8k_lt : 8 * k < 2 ^ 64 := by omega
                have hwal : Aligned (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩) := aligned_wa hfr_al _ (by
                  change (BitVec.ofNat 64 (8 * k)).toNat % 8 = 0
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8k_lt]; omega)
                have hne : wa vc 8#u64 ≠ wa frame ⟨BitVec.ofNat 64 (8 * k)⟩ := fun e =>
                  hpl.disj_ub (wa vc 8#u64) ⟨vc, hvc, 8#u64, by decide, by decide, rfl⟩ (e ▸ hWin.2 k hk)
                rw [mem_wr_neA (aligned_wa (hpl.vc_al hvc) 8#u64 (by decide)) hwal hne]
                exact hAg_m hm k hk
              have hwsf := vcpu_write_state_from_frame_stage3TA (Ub := Ub) J_ow J3.schedValid R6_ow hP
                (hksb_ow ▸ hpl) (hksb_ow ▸ hU) hCs128 hCsN hvc hWin hfr_al hAg_ow
                (fun t ht k hk K _ hK2 => hfr_dt t ht k hk K (by omega))
                (vgic := vgic) (vgicSpec := vgicSpec)
                (fun h => let ⟨a, b, c, d, _⟩ := hvg_pos h; ⟨a, b, c, d⟩)
              obtain ⟨s4, hs4_eq, σ4, hsp4, J4, hSV4, R6_4, hw4⟩ := spec_ex_fd hwsf
              rw [hs4_eq, bind_ok] at hdec_vg
              have hvc_tcb_ow : L.mem s_ow vc = v_tcb :=
                mem_wr_neA (aligned_wa (hpl.vc_al hvc) 8#u64 (by decide)) (hpl.vc_al hvc)
                  (by simpa [wa_zeroR] using hpl.same_vcpu_ne hvc (o₁ := 8#u64) (o₂ := 0#u64) (by decide) (by decide) (by decide))
              have hw_no4 : WritesIn st s_ow s4 (VcpuWrFootA st true Z OS s_ow) :=
                hw4.mono fun b hb => by
                  rcases hb with rfl | ⟨i, hi, rfl⟩ | ⟨_, K, hK8, hK1, hK2, rfl⟩
                  · exact Or.inl ⟨vc, hvc, 16#u64, by decide, by decide, rfl⟩
                  · exact Or.inl ⟨vc, hvc, vcpuRegOffA i, by rw [vcpuRegOffA_val hi]; omega, by rw [vcpuRegOffA_val hi]; omega, rfl⟩
                  · rw [hvc_tcb_ow]; exact Or.inr (Or.inl ⟨v_tcb, hvtT, K, hK8, Or.inl ⟨hK1, hK2⟩, rfl⟩)
              have osk4 : OSKeep st OS s_ow s4 := osKeep_of_vcpuWrA J_ow R6_ow.vcOS R6_ow.frOff hw_no4
              have hw_s_s4_vw : WritesIn st s s4 (VW st H.tcbs Z.Cs Z.V {b | b ∈ Ub ∧ FrBw H OS b ∧ FrCw st OS s b} (L.ksb s) (fun _ => False)) := by
                refine ⟨hw4.1.trans hksb_ow, hw4.2.1.trans hw_ow.2.1, fun q hqa hnf => ?_⟩
                rw [hw4.mem_eq hqa (fun hb => hnf (by
                  rcases hb with rfl | ⟨i, hi, rfl⟩ | ⟨_, K, hK8, hK1, hK2, rfl⟩
                  · exact Or.inr (Or.inl ⟨vc, hvc, 16#u64, by decide, by decide, rfl⟩)
                  · exact Or.inr (Or.inl ⟨vc, hvc, vcpuRegOffA i, by rw [vcpuRegOffA_val hi]; omega, by rw [vcpuRegOffA_val hi]; omega, rfl⟩)
                  · rw [hvc_tcb_ow]; exact Or.inr (Or.inr (Or.inl ⟨v_tcb, J3.tcbs ▸ hvtT, Or.inl ⟨K, hK1, hK2, hK8, rfl⟩⟩)))),
                  hw_ow.mem_eq hqa (fun hb => hnf (hb ▸ Or.inr (Or.inl ⟨vc, hvc, 8#u64, by decide, by decide, rfl⟩)))]
              have hi_s4 : L.idleW s4 = L.idleW s := by
                unfold LawfulStore.idleW
                have h8 : layout.node.IDLE_THREAD.val = 8 := by unfold layout.node.IDLE_THREAD; rfl
                have hna8 := nodeAt_val (J3.sq.nodes _ J3.sr.sch.cpuCs) (by rw [h8]; decide)
                have hal := nodeAt_aligned (J3.sq.nodes _ J3.sr.sch.cpuCs) (by rw [h8]; decide) (by rw [h8])
                have hnd_in : (L.ksb s).val ≤ (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD).val ∧
                    (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD).val < (L.ksb s).val + ksSizeA := by
                  rw [hna8, h8]; unfold LawfulStore.nodeBase ksSizeA; omega
                rw [hw_s_s4_vw.2.1, nodeAt_of_ksb hw_s_s4_vw.1]
                rw [hw4.mem_eq hal (fun hb => by
                  rcases hb with heq | ⟨i, hi, heq⟩ | ⟨_, K, hK8, hK1, hK2, heq⟩
                  · exact hpl.disj_ks _ ⟨vc, hvc, 16#u64, by decide, by decide, heq⟩ hnd_in
                  · exact hpl.disj_ks _ ⟨vc, hvc, vcpuRegOffA i, by rw [vcpuRegOffA_val hi]; omega, by rw [vcpuRegOffA_val hi]; omega, heq⟩ hnd_in
                  · rw [hvc_tcb_ow] at heq
                    have hnd := (J3.sq.nodes _ J3.sr.sch.cpuCs).disj v_tcb (J3.tcbs ▸ hvtT)
                    have hft := (J3.iplaced.e.tcb v_tcb hvtT).fits
                    have hv := congrArg UScalar.val heq; rw [hna8, wa_valm, Nat.mod_eq_of_lt (by omega)] at hv
                    unfold LawfulStore.nodeBase at hnd hv; omega),
                  hw_ow.mem_eq hal (fun hb => hpl.disj_ks _ ⟨vc, hvc, 8#u64, by decide, by decide, hb⟩ hnd_in)]
              obtain ⟨sysl4, symL4⟩ := sysL_symL_of_vwA J3 W hw_s_s4_vw hi_s4 (fun _ h => h.elim)
              have osk_s4 : OSKeep st OS s s4 := fun u hu =>
                ⟨(osk4 u hu).1.trans (osk_ow u hu).1, (osk4 u hu).2.1.trans (osk_ow u hu).2.1,
                 (osk4 u hu).2.2.1.trans (osk_ow u hu).2.2.1, (osk4 u hu).2.2.2.trans (osk_ow u hu).2.2.2⟩
              have J4_A : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
                  (J7A st (J7R2A st ar hPl.ipa)) s4 a3' σ4 m := by
                have hZ_eq : ({ Z with hw := Z.hw } : XSetsA) = Z := by cases Z; rfl
                have h := J4.toJA_vcpuA { J3 with j := ⟨{ J3.j.1 with ar := hAR3' }, J3.j.2⟩ } hSV4 R6_4 osk_s4 sysl4 symL4
                rwa [hZ_eq] at h
              have hksb4 : L.ksb s4 = L.ksb s := hw4.1.trans hksb_ow
              have hcpu4 : L.cpu s4 = L.cpu s := hw4.2.1.trans hw_ow.2.1
              have hvc_tcb4 : L.mem s4 vc = v_tcb := by
                have h1 : L.mem s4 vc = L.mem s_ow vc := hw4.mem_eq (hpl.vc_al hvc) (by
                  intro h; rcases h with h16 | ⟨i, hi, heq⟩ | ⟨_, K, _, hK1, hK2, heq⟩
                  · exact hpl.same_vcpu_ne hvc (o₁ := 0#u64) (o₂ := 16#u64) (by decide) (by decide) (by decide) (by simpa [wa_zeroR] using h16)
                  · exact hpl.same_vcpu_ne hvc (o₁ := 0#u64) (o₂ := vcpuRegOffA i) (by decide) (by rw [vcpuRegOffA_val hi]; omega)
                      (fun e => by have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi] at this; change 0 = _ at this; omega) (by simpa [wa_zeroR, vcpuRegWA] using heq)
                  · rw [hvc_tcb_ow] at heq
                    exact hpl.disj_tcb vc hvc v_tcb hvtT 0#u64 K (by decide) (by omega) (by simpa [wa_zeroR] using heq))
                rw [h1]; exact mem_wr_neA (aligned_wa (hpl.vc_al hvc) 8#u64 (by decide)) (hpl.vc_al hvc)
                  (by simpa [wa_zeroR] using hpl.same_vcpu_ne hvc (o₁ := 8#u64) (o₂ := 0#u64) (by decide) (by decide) (by decide))
              have hct_eq4 : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s4 (wa ct o) = L.mem s (wa ct o) := fun o ho ho8 => by
                have hal_o : Aligned (wa ct o) := aligned_wa (hpl.al_t ct hcurT) o ho8
                have h1 : L.mem s4 (wa ct o) = L.mem s_ow (wa ct o) := hw4.mem_eq hal_o (by
                  intro h; rcases h with h16 | ⟨i, hi, heq⟩ | ⟨_, K, _, hK1, hK2, heq⟩
                  · exact hpl.disj_tcb vc hvc ct hcurT 16#u64 o (by decide) ho h16.symm
                  · exact hpl.disj_tcb vc hvc ct hcurT (vcpuRegOffA i) o (by rw [vcpuRegOffA_val hi]; omega) ho heq.symm
                  · rw [hvc_tcb_ow] at heq
                    exact field_ne (J3.iplaced.e.tcb ct hcurT) (J3.iplaced.e.tcb v_tcb hvtT) ho (by omega) (fun e _ => hvt_ct e.symm) heq)
                rw [h1]; exact mem_wr_neA (aligned_wa (hpl.vc_al hvc) 8#u64 (by decide)) hal_o (hpl.disj_tcb vc hvc ct hcurT 8#u64 o (by decide) ho)
              have hrc4 : L.mem s4 (wa vc 24#u64) = 0#u64 := by
                have hal24 : Aligned (wa vc 24#u64) := aligned_wa (hpl.vc_al hvc) 24#u64 (by decide)
                have h1 : L.mem s4 (wa vc 24#u64) = L.mem s_ow (wa vc 24#u64) := hw4.mem_eq hal24 (by
                  intro h; rcases h with h16 | ⟨i, hi, heq⟩ | ⟨_, K, _, hK1, hK2, heq⟩
                  · exact hpl.same_vcpu_ne hvc (o₁ := 24#u64) (o₂ := 16#u64) (by decide) (by decide) (by decide) h16
                  · exact hpl.same_vcpu_ne hvc (o₁ := 24#u64) (o₂ := vcpuRegOffA i) (by decide) (by rw [vcpuRegOffA_val hi]; omega)
                      (fun e => by have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi] at this; change 24 = _ at this; omega) heq
                  · rw [hvc_tcb_ow] at heq
                    exact hpl.disj_tcb vc hvc v_tcb hvtT 24#u64 K (by decide) (by omega) heq)
                rw [h1, mem_wr_neA (aligned_wa (hpl.vc_al hvc) 8#u64 (by decide)) hal24
                  (hpl.same_vcpu_ne hvc (o₁ := 8#u64) (o₂ := 24#u64) (by decide) (by decide) (by decide))]; exact hrc0
              have hrv0 : L.mem s (runVcpuA ct) = 0#u64 := by
                by_contra hne; exact hnvm (J3.runVcpu ct hcurT hne)
              have hrv4 : L.mem s4 (runVcpuA ct) = 0#u64 := by
                unfold runVcpuA at hrv0 ⊢; rw [hct_eq4 3672#u64 (by decide) (by decide)]; exact hrv0
              have hct_v4 : L.mem s4 (wa ct 3664#u64) = 0#u64 := by rw [hct_eq4 3664#u64 (by decide) (by decide)]; exact hct_v0
              -- Derive `hcur_s4`, `hsc4`, `hrm4`, `hiq4`, `hNotRel4`, `hrun4` from `J3` + `J.running` + `J.cur`!
              have hct_spec : σ.curThread = specPtr ct := J3.j.1.sch.curThread
              obtain ⟨xct, hkx_ct, hsc_xct⟩ := J3.sr.sch.tcb ct hcurT
              have hkx : σ.kheap σ.curThread = some (.tcb xct) := by rwa [hct_spec]
              have hrun_xct : runnable xct.tcbState = true :=
                (runnable_iffA (J3.ep.at_tcb hcurT hkx_ct).st).1 J.running
              have hiq_0 : (L.mem s (inqA ct) &&& sched.Q_RELEASE) = 0#u64 := J.cur.1
              have hsc_nz : L.mem s (scA ct) ≠ 0#u64 := J.cur.2
              have hscC : L.mem s (scA ct) ∈ Z.C := J3.sr.rest.scMem ct hcurT hsc_nz
              have hsc_s : xct.tcbSchedContext = some (scRenA m (L.mem s (scA ct))) := by
                rw [hsc_xct]; unfold optScA; simp [hsc_nz]
              have hrm_nz : L.rmax s (L.mem s (scA ct)) ≠ 0#u64 := by
                obtain ⟨y, n0, hy, hrm_eq⟩ := J3.sr.rest.refillMax _ hscC
                have hni : σ.curThread ≠ σ.idleThread := fun e => by
                  obtain ⟨xi, hxi, hsti⟩ := J.sinv.idleTcb
                  rw [← e, hkx] at hxi; cases hxi; rw [hsti] at hrun_xct; exact absurd hrun_xct (by decide)
                have hact_y : scActive y = true := by
                  obtain ⟨⟨x0, sc0, hx0, hsc0, ys, ks, hys, has⟩, -⟩ := J3.schedValid.act J.act hni
                  rw [hkx] at hx0; cases hx0; rw [hsc_s] at hsc0; cases hsc0
                  rw [hy] at hys; cases hys; exact has
                have hpos : 0 < y.scRefillMax := by
                  unfold scActive activeSc at hact_y; simp at hact_y; omega
                intro h0
                have h0' : (L.mem s (wa (L.mem s (scA ct)) 72#u64)).val = 0 := by
                  have := congrArg UScalar.val h0
                  simpa [LawfulStore.rmax, maxA, layout.sc.REFILL_MAX] using this
                have : y.scRefillMax = 0 := by rw [hrm_eq, h0']
                omega
              have hNotRel0 : specPtr ct ∉ σ.releaseQueue := fun hm => by
                rw [J3.sr.rest.rel] at hm
                obtain ⟨u, hu, he⟩ := List.mem_map.1 hm
                have heu : u = ct := specPtr_inj he; subst heu
                have haff : L.mem s (affA ct) = L.cpu s := UScalar.eq_of_val_eq (by
                  have h1' := hCs _ J3.sr.sch.cpuCs
                  have h2' := hCs _ (J3.sr.core.aff ct hcurT)
                  omega)
                exact (J3.sr.core.released ct hcurT).2 (haff.symm ▸ hu) hiq_0
              have hsts_spec_r : setThreadState (Z := Unit) σ.curThread .restart σ =
                  ({((), stUpdA σ σ.curThread xct .restart)}, False) := by
                rw [hct_spec]
                apply setThreadState_eqA σ (specPtr ct) xct hkx_ct .restart
                intro _ _
                obtain ⟨y, n0, hy, hrm_eq⟩ := J3.sr.rest.refillMax _ hscC
                have hne_sc : scRenA m (L.mem s (scA ct)) ≠ specPtr ct := fun e => by rw [e, hkx_ct] at hy; cases hy
                exact schedulable_ofA (updKSc_same _ _ _) rfl hsc_s
                  (by change (updKSc σ (specPtr ct) _).kheap _ = _; rw [updKSc_other _ hne_sc]; exact hy)
                  (by by_contra h0
                      exact hrm_nz (UScalar.eq_of_val_eq (by
                        show (L.mem s (wa (L.mem s (scA ct)) layout.sc.REFILL_MAX)).val = 0
                        have h72 : layout.sc.REFILL_MAX = 72#u64 := by unfold layout.sc.REFILL_MAX; rfl
                        rw [h72, ← hrm_eq]; omega))) hNotRel0
              obtain ⟨v0, hkv0, hvt0_s, -⟩ := J3.j.2.1.obj vc hvc
              have hvt0_some : v0.vcpuTcb = some (specPtr v_tcb) := by
                rw [hvt0_s]; unfold optRefA; rw [if_neg (show L.mem s vc ≠ 0#u64 from hvt0)]
              have hne_ct_vc : specPtr ct ≠ specPtr vc := fun e => by rw [e, hkv0] at hkx_ct; cases hkx_ct
              have hne_ct_vt : specPtr ct ≠ specPtr v_tcb := fun e => hvt_ct (specPtr_inj e).symm
              obtain ⟨hkh4_other, -, hrel4, -, hsp4_r⟩ :=
                fl4WriteStateFromFrame_comm_updA (x1 := { xct with tcbState := .restart }) hne_ct_vc hne_ct_vt hkv0 hvt0_some hsp4
              have hkt4 : σ4.kheap (specPtr ct) = some (.tcb xct) := by
                rw [hkh4_other (specPtr ct) hne_ct_vc hne_ct_vt]; exact hkx_ct
              have hsc4_eq : L.mem s4 (scA ct) = L.mem s (scA ct) := by unfold scA; exact hct_eq4 3464#u64 (by decide) (by decide)
              have hrm4_nz : L.rmax s4 (L.mem s4 (scA ct)) ≠ 0#u64 := by
                rw [hsc4_eq]
                obtain ⟨zsc, hzsc⟩ : ∃ z, H (L.mem s (scA ct)) = some (.sc z) := by
                  change L.mem s (scA ct) ∈ H.scs; exact J3.scs ▸ hscC
                have hmin_sc := J3.sys.ent.heap.scmin _ zsc hzsc
                have hal_sc := J3.sys.ent.heap.align _ (.sc zsc) hzsc
                have h8_sc : 8 ∣ 2 ^ zsc := Nat.pow_dvd_pow 2 (by omega : 3 ≤ zsc)
                have hc8 : (L.mem s (scA ct)).val % 8 = 0 :=
                  Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans h8_sc (Nat.dvd_iff_mod_eq_zero.mpr hal_sc))
                have h72_off : layout.sc.REFILL_MAX = 72#u64 := by unfold layout.sc.REFILL_MAX; rfl
                have hal_mx : Aligned (maxA (L.mem s (scA ct))) := by
                  unfold maxA; rw [h72_off]; exact aligned_wa hc8 72#u64 (by decide)
                have hmx_eq : L.rmax s4 (L.mem s (scA ct)) = L.rmax s (L.mem s (scA ct)) := by
                  unfold LawfulStore.rmax
                  have h1 : L.mem s4 (maxA (L.mem s (scA ct))) = L.mem s_ow (maxA (L.mem s (scA ct))) :=
                    hw4.mem_eq hal_mx (by
                      intro h; rcases h with h16 | ⟨i, hi, heq⟩ | ⟨_, K, _, hK1, hK2, heq⟩
                      · exact hpl.disj_sc vc hvc _ hscC 16#u64 layout.sc.REFILL_MAX (by decide) (by rw [h72_off]; decide) h16.symm
                      · exact hpl.disj_sc vc hvc _ hscC (vcpuRegOffA i) layout.sc.REFILL_MAX (by rw [vcpuRegOffA_val hi]; omega) (by rw [h72_off]; decide) heq.symm
                      · rw [hvc_tcb_ow] at heq
                        have hvtH : H v_tcb = some .tcb := by change v_tcb ∈ H.tcbs; exact J3.tcbs ▸ hvtT
                        have hne_st : L.mem s (scA ct) ≠ v_tcb := fun e => by rw [e, hvtH] at hzsc; cases hzsc
                        have hd := J3.sys.ent.heap.disj _ (.sc zsc) v_tcb .tcb hzsc hvtH hne_st
                        have hfs := J3.sys.ent.heap.fits _ (.sc zsc) hzsc
                        have hft := (J3.iplaced.e.tcb v_tcb hvtT).fits
                        have hpow : 128 ≤ 2 ^ zsc := by have : 2 ^ 7 ≤ 2 ^ zsc := Nat.pow_le_pow_right (by omega) hmin_sc; simpa using this
                        have h72v : (72#u64 : U64).val = 72 := rfl
                        have hv1 : (maxA (L.mem s (scA ct))).val = (L.mem s (scA ct)).val + 72 := by
                          unfold maxA; rw [h72_off, wa_valm, h72v]; exact Nat.mod_eq_of_lt (by change (L.mem s (scA ct)).val + 2 ^ zsc ≤ 2 ^ 64 at hfs; omega)
                        have hv2 : (wa v_tcb K).val = v_tcb.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
                        have hev := congrArg UScalar.val heq; rw [hv1, hv2] at hev
                        change (L.mem s (scA ct)).val + 2 ^ zsc ≤ v_tcb.val ∨ v_tcb.val + 4096 ≤ (L.mem s (scA ct)).val at hd; omega)
                  rw [h1]; exact mem_wr_neA (aligned_wa (hpl.vc_al hvc) 8#u64 (by decide)) hal_mx
                    (hpl.disj_sc vc hvc _ hscC 8#u64 layout.sc.REFILL_MAX (by decide) (by rw [h72_off]; decide))
                rw [hmx_eq]; exact hrm_nz
              have hiq4_0 : (L.mem s4 (inqA ct) &&& sched.Q_RELEASE) = 0#u64 := by
                unfold inqA; rw [hct_eq4 3592#u64 (by decide) (by decide)]; exact hiq_0
              have hNotRel4 : specPtr ct ∉ σ4.releaseQueue := by rw [hrel4]; exact hNotRel0
              -- Step D: `vcpu_enter_run_vm_stage3A`!
              obtain ⟨v4, hkv4, -, -⟩ := J4.j.2.1.obj vc hvc
              have hvc_live4 : ¬ DeadA st OS .vcpu s4 vc := fun hd =>
                hd slot hslot (by rw [osk_s4.capA hslot]; exact hcap)
              have hEnter := vcpu_enter_run_vm_stage3A (Ub := Ub) (a0 := offset) J4_A J4.noSwitch R6_4 hS2R (hksb4 ▸ hpl)
                hvc hcurT hvtT hrc4 hct_v4 hrv4 (by by_contra hne; exact hm2_bv hne) hvc_live4
                (hsc4_eq ▸ hsc_nz) hrm4_nz hiq4_0 hNotRel4 hkv4 hkt4 hrun_xct
              obtain ⟨⟨s10, a4'⟩, hEnter_eq, σ10, hsp10, hsp10_r, J10, hNoSw10, R6_10, osk10, hksb10_4, hvm10, hrv10_vc⟩ := spec_ex_fd hEnter
              -- Match `hdec_vg` with `hEnter_eq`
              have hdec_ent : (do
                  let (s10', a4'') ← (do
                    let i22 ← lift (wa vc vcpu.RUN_CALLER)
                    let s5' ← st.write s4 i22 ct
                    let i23 ← lift (wa vc vcpu.RUN_OFFSET)
                    let s6' ← st.write s5' i23 offset
                    let i24 ← lift (wa vc vcpu.RUN_OUT_MASK)
                    let s7' ← st.write s6' i24 out_mask
                    let i25 ← layout.tcb.RUN_VCPU
                    let i26 ← lift (wa ct i25)
                    let s8' ← st.write s7' i26 vc
                    let (s9', a4') ← vspace.set_stage2_root st ar s8' a3' v_tcb
                    let s10' ← sched.set_thread_state st s9' ct sched.TS_RUNNING_VM
                    ok (s10', a4'))
                  let (s11', a5') ← vcpu.check st ar s10' a4'' ct
                  ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s11', a5')) =
                  ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a3) := by
                rw [← hdec_vg]
                simp only [Aeneas.Std.bind_assoc]
                congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _
                congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _
                congr 1; funext _; congr 1; funext ⟨s9', a4'⟩
                change (do
                  let (s10', a4'') ← (do
                    let s10' ← sched.set_thread_state st s9' ct sched.TS_RUNNING_VM
                    ok (s10', a4'))
                  let (s11', a5') ← vcpu.check st ar s10' a4'' ct
                  ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s11', a5')) = (do
                  let s10' ← sched.set_thread_state st s9' ct sched.TS_RUNNING_VM
                  let (s11', a5') ← vcpu.check st ar s10' a4' ct
                  ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s11', a5'))
                rw [LawfulMonad.bind_assoc]; congr 1; funext s10'
                rw [show (ok (s10', a4') : Result (S × A)) = pure (s10', a4') from rfl, LawfulMonad.pure_bind]
                all_goals rfl
              rw [hEnter_eq, do_ok_prod] at hdec_ent
              -- Step E: `vcpu_check_running_vm_stage3A`!
              have hrv10_nz : L.mem s10 (runVcpuA ct) ≠ 0#u64 := by rw [hrv10_vc]; exact (hpl.al vc hvc).1
              have hksb10 : L.ksb s10 = L.ksb s := hksb10_4.trans hksb4
              obtain ⟨⟨s11, a5'⟩, hchk_eq, hw11, σ11, hsp11, J11, -⟩ :=
                spec_ex_fd (vcpu_check_running_vm_stage3A J10 hNoSw10 R6_10 (hksb10 ▸ hpl) hP hAK hVR hcurT hvm10 hrv10_nz)
              rw [hchk_eq, do_ok_prod] at hdec_ent
              have hpair := ok_inj_ff hdec_ent
              have hs11_eq : s11 = s3 := congrArg (fun p => p.2.1) hpair
              have ha5_eq : a5' = a3 := congrArg (fun p => p.2.2) hpair
              subst hs11_eq; subst ha5_eq
              -- Spec `VcpuDecPinA` + `fl4ArchPerformInvocation`
              have hframe_spec : specPtr frame = specPtr ptr + offset.bv := by
                unfold frame specPtr
                rw [core.num.U64.wrapping_add_bv_eq, BitVec.add_assoc, BitVec.add_comm offset.bv pptrShiftA, ← BitVec.add_assoc]
              have hd_ok : (decodeVcpuRun (Z := Unit) (specPtr vc) ((offset :: in_mask :: out_mask :: rest3).map UScalar.bv) true).run σ =
                  ({(.ok (.run (specPtr vc) (specPtr ct) (specPtr frame) offset.bv in_mask.bv out_mask.bv vgicSpec), σ)}, False) := by
                unfold decodeVcpuRun
                rw [NonDetE.whenE, if_neg (by simp), ndE_pure_bindA]
                rw [NonDetE.unlessE, if_pos rfl, ndE_pure_bindA]
                unfold NonDetE.liftE
                change ((NonDet.gets (fun s : Fl4SpecA64.State Unit => s.curThread) >>= fun c => NonDet.pure (Except.ok c)) >>= _) σ = _
                rw [nd_bind_assocSc, nd_bind_oneSc (m := NonDet.gets _) rfl, nd_bind_oneSc (m := NonDet.pure _) rfl, hct_spec]
                simp only [ExceptT.bindCont]
                rw [show the (List.map UScalar.bv (offset :: in_mask :: out_mask :: rest3))[1]? = in_mask.bv from rfl,
                    show the (List.map UScalar.bv (offset :: in_mask :: out_mask :: rest3))[2]? = out_mask.bv from rfl,
                    show the (List.map UScalar.bv (offset :: in_mask :: out_mask :: rest3))[0]? = offset.bv from rfl]
                rw [show NonDetE.whenE (σ := Fl4SpecA64.State Unit) (in_mask.bv &&& ~~~smAll ≠ 0) (NonDetE.throwError (SyscallError.invalidArgument 1)) = pure () from by
                      unfold NonDetE.whenE; exact if_neg hm1_bv, ndE_pure_bindA]
                rw [show NonDetE.whenE (σ := Fl4SpecA64.State Unit) (out_mask.bv &&& ~~~smAll ≠ 0) (NonDetE.throwError (SyscallError.invalidArgument 2)) = pure () from by
                      unfold NonDetE.whenE; exact if_neg hm2_bv, ndE_pure_bindA]
                -- `getCap (specPtr ct, tcbCnodeIndex 2)` = `xct.tcbIpcframe`
                obtain ⟨xct_s, hkct_s, hslots_ct⟩ := C.E.j.1.st.tcb ct ((C.E.j.1.thT ct).2 hcurT)
                rw [hkx_ct] at hkct_s; cases hkct_s
                have hsr2 := hslots_ct 2 (by unfold tcbSlotsA; decide)
                rw [bufSlot_eqA ct] at hsr2
                have hbuf_rel : CapRelA (capAtA (L.mem s) (sbWordA ct)) xct.tcbIpcframe := by
                  simpa [SlotRelA, show tcbCnodeMap xct (tcbCnodeIndex 2) = some xct.tcbIpcframe from rfl] using hsr2
                have hcap_at : capAtA (L.mem s) (sbWordA ct) =
                    capability.Cap.Frame ptr sz rights false mapped false asid va := by
                  have h1 : capA st s (sbWordA ct) = capAtA (L.mem s) (sbWordA ct) := rfl
                  rw [← h1, hcap_buf, hdev, hept_f]
                rw [hcap_at] at hbuf_rel
                have hbuf_spec : xct.tcbIpcframe =
                    .archObjectCap (.frameCap (specPtr ptr) (vmRightsOfA rights) (frameSizeOfA sz) false (mapDataA mapped asid va)) := by
                  rw [← hbuf_rel.2]; rfl
                change ((getCap (specPtr ct, tcbCnodeIndex 2) >>= fun c => NonDet.pure (Except.ok c)) >>= _) σ = _
                rw [nd_bind_assocSc, nd_bind_oneSc (getCap_tcbIpcframe_runA hkx_ct), nd_bind_oneSc (m := NonDet.pure _) rfl]
                simp only [ExceptT.bindCont]; rw [hbuf_spec]
                unfold frameRightsDev stateWindow; dsimp only
                have hsz_bv : ((1 : Fl4SpecA64.Word) <<< pageBitsForSize (frameSizeOfA sz)) = size1.bv := by
                  apply BitVec.eq_of_toNat_eq
                  have hpb : pageBitsForSize (frameSizeOfA sz) = frameBitsA sz := by cases sz <;> rfl
                  rw [hpb, BitVec.toNat_shiftLeft, show (1 : Fl4SpecA64.Word).toNat = 1 from rfl, Nat.one_shiftLeft,
                      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (frameBitsA_lt64R sz)), ← hsize1_val]; rfl
                rw [hsz_bv]
                have hwin_ok : ¬ (offset.bv &&& 63 ≠ 0 ∨ offset.bv ≥ size1.bv ∨ size1.bv - offset.bv < smSize) := by
                  rintro (h | h | h)
                  · exact h (congrArg UScalar.bv hoff63_0)
                  · exact hge_sz h
                  · have hsub_toNat : (size1.bv - offset.bv).toNat = size1.val - offset.val := by
                      have hle : offset.bv.toNat ≤ size1.bv.toNat := by show offset.val ≤ size1.val; omega
                      rw [BitVec.toNat_sub_of_le hle]; rfl
                    have hlt : (size1.bv - offset.bv).toNat < (smSize : Fl4SpecA64.Word).toNat := h
                    have hsm : (smSize : Fl4SpecA64.Word).toNat = 1024 := by unfold smSize; decide
                    omega
                rw [if_neg hwin_ok]; dsimp only
                have hr_sp : vmRightsOfA rights = vmReadWrite := by
                  rw [hrights]; unfold vmRightsOfA capability.VM_READ_WRITE vmReadWrite; rfl
                rw [show NonDetE.whenE (σ := Fl4SpecA64.State Unit) (false = true ∨ vmRightsOfA rights ≠ vmReadWrite)
                      (NonDetE.throwError SyscallError.illegalOperation) = pure () from by
                      unfold NonDetE.whenE; exact if_neg (by simp [hr_sp]), ndE_pure_bindA]
                change ((getVcpu (specPtr vc) >>= fun v => NonDet.pure (Except.ok v)) >>= _) σ = _
                rw [nd_bind_assocSc, nd_bind_oneSc (getVcpu_eqA hkv0), nd_bind_oneSc (m := NonDet.pure _) rfl]
                simp only [ExceptT.bindCont]
                change ((archThreadGet ArchTcb.tcbVcpu (specPtr ct) >>= fun tv => NonDet.pure (Except.ok tv)) >>= _) σ = _
                rw [nd_bind_assocSc, nd_bind_oneSc (archThreadGet_eqA _ hkx_ct), nd_bind_oneSc (m := NonDet.pure _) rfl]
                simp only [ExceptT.bindCont]
                obtain ⟨xct', hkx', htv_ct, -⟩ := J3.j.2.1.tcb ct hcurT
                rw [hkx_ct] at hkx'; cases hkx'
                obtain ⟨v0', hkv0', -, hrc0_s⟩ := J3.j.2.1.obj vc hvc
                rw [hkv0] at hkv0'; cases hkv0'
                have hno_ill : ¬ (v0.vcpuTcb = none ∨ v0.vcpuTcb = some (specPtr ct) ∨ xct.tcbArch.tcbVcpu ≠ none) := by
                  push_neg
                  refine ⟨by rw [hvt0_s]; unfold optRefA; rw [if_neg hvt0]; simp,
                          by rw [hvt0_s]; unfold optRefA; rw [if_neg hvt0]; intro e; exact hvt_ct (specPtr_inj (Option.some.inj e)),
                          by rw [htv_ct, hct_v0]; rfl⟩
                have hrc_none : v0.vcpuExt.runCaller = none := by rw [hrc0_s, hrc0]; rfl
                rw [show NonDetE.whenE (σ := Fl4SpecA64.State Unit) (v0.vcpuTcb = none ∨ v0.vcpuTcb = some (specPtr ct) ∨ xct.tcbArch.tcbVcpu ≠ none)
                      (NonDetE.throwError SyscallError.illegalOperation) = pure () from by
                      unfold NonDetE.whenE; exact if_neg hno_ill, ndE_pure_bindA,
                    show NonDetE.whenE (σ := Fl4SpecA64.State Unit) (v0.vcpuExt.runCaller ≠ none)
                      (NonDetE.throwError SyscallError.deleteFirst) = pure () from by
                      unfold NonDetE.whenE; exact if_neg (by simp [hrc_none]), ndE_pure_bindA, ← hframe_spec]
                by_cases hvg_mb : in_mask.bv &&& (smVgic ||| smVgicLr) ≠ 0
                · rw [if_pos hvg_mb]
                  obtain ⟨-, -, -, -, hread_sp⟩ := hvg_pos hvg_mb
                  change ((readVgicFrame (specPtr frame) >>= fun r => NonDet.pure (Except.ok r)) >>= _) σ = _
                  rw [nd_bind_assocSc, nd_bind_oneSc hread_sp, nd_bind_oneSc (m := NonDet.pure _) rfl]
                  simp only [ExceptT.bindCont]; rfl
                · rw [if_neg hvg_mb, hvg_zero (not_not.1 hvg_mb)]; rfl
              have hargs3 : args = offset :: in_mask :: out_mask :: rest3 := by rw [hargs_eq, hrest1_eq, hrest2_eq]
              have hpin : VcpuDecPinA true Z.th σ slot
                  (.invokeArchObject (.vcpu (.run (specPtr vc) (specPtr ct) (specPtr frame) offset.bv in_mask.bv out_mask.bv vgicSpec))) := by
                refine ⟨mi, sl, .archObjectCap (.vcpuCap (specPtr vc)), excaps, buffer,
                  (offset :: in_mask :: out_mask :: rest3).map UScalar.bv,
                  hargs3 ▸ hfp, fun cptr => fl4DecodeInvocation_vcpu_of_archA ?_⟩
                rw [hlbl]; unfold fl4ArchDecodeInvocation
                simp only [↓reduceIte]
                unfold NonDetE.liftME; change ((decodeVcpuRun _ _ true).run >>= _) σ = _
                rw [nd_bind_oneSc hd_ok]; rfl
              have hperf : (.ok ([] : List Data), σ11) ∈ ((fl4ArchPerformInvocation (Z := Unit)
                  (.vcpu (.run (specPtr vc) (specPtr ct) (specPtr frame) offset.bv in_mask.bv out_mask.bv vgicSpec))).run
                  (stUpdA σ σ.curThread xct .restart)).1 := by
                unfold fl4ArchPerformInvocation NonDetE.liftE
                change (Except.ok [], σ11) ∈ ((fl4PerformVcpuInv _ >>= _) _).1
                have hperf_r : fl4PerformVcpuInv (Z := Unit)
                    (.run (specPtr vc) (specPtr ct) (specPtr frame) offset.bv in_mask.bv out_mask.bv vgicSpec)
                    (stUpdA σ σ.curThread xct .restart) = ({([], σ11)}, False) := by
                  unfold fl4PerformVcpuInv; dsimp only
                  have hfl : fl4VcpuFlush (Z := Unit) (specPtr vc) (stUpdA σ σ.curThread xct .restart) =
                      ({((), stUpdA σ σ.curThread xct .restart)}, False) := by
                    unfold fl4VcpuFlush NonDet.when
                    rw [nd_bind_oneSc (m := NonDet.gets _) rfl]
                    have hcur : (stUpdA σ σ.curThread xct .restart).archState.armCurrentVcpu = none := J3.curVcpuNone
                    rw [hcur]; rfl
                  rw [nd_bind_oneSc hfl]
                  have hsr_eq : stUpdA σ σ.curThread xct .restart = updKSc σ (specPtr ct) (.tcb { xct with tcbState := .restart }) := by
                    rw [hct_spec]; rfl
                  rw [hsr_eq, nd_bind_oneSc hsp4_r]
                  have h10_assoc : (do
                      fl4VcpuExtUpdate (Z := Unit) (specPtr vc) (fun e =>
                        { e with runCaller := some (specPtr ct), runOffset := offset.bv, runOutMask := out_mask.bv })
                      setRunVcpu (specPtr ct) (some (specPtr vc))
                      setThreadState (specPtr ct) (.ext .runningVM)
                      fl4VcpuCheck (specPtr ct)
                      pure ([] : List Data)) (updKSc σ4 (specPtr ct) (.tcb { xct with tcbState := .restart })) =
                      ({([], σ11)}, False) := by
                    have h10' := hsp10_r
                    rw [← nd_bind_assocSc] at h10'
                    rw [← nd_bind_assocSc, ← nd_bind_assocSc, nd_bind_oneSc h10']
                    rw [nd_bind_oneSc hsp11]; rfl
                  exact h10_assoc
                rw [nd_bind_oneSc hperf_r]; exact Set.mem_singleton _
              exact ⟨xct, frame, offset, in_mask, out_mask, vgicSpec, hw11, σ11, hkx, hpin, hsts_spec_r, hperf, J11⟩
          | _ => rw [hcap_buf] at hdec; simp [error.illegal, bind_ok] at hdec

/-- **The VCPU invocations that touch no thread state but the caller's own** (every one but `SetTCB` and `Run`):
`fl4PerformVcpuInv` of these is a `DlA` step (`P3/Stage3VcpuKeepA`). -/
def VcpuPlainA : Fl4VcpuInvocation → Prop
  | .setTcb _ _ => False
  | .run _ _ _ _ _ _ _ => False
  | _ => True

/-- The VCPU label constants (`fl4_abi::label`) that `vcpuDecodeA` tells apart. -/
theorem vcpuLabelNe : fl4_abi.label.ARMVCPUSetTCB ≠ fl4_abi.label.ARMVCPURun ∧
    fl4_abi.label.ARMVCPUInjectIRQ ≠ fl4_abi.label.ARMVCPURun ∧ fl4_abi.label.ARMVCPUReadReg ≠ fl4_abi.label.ARMVCPURun ∧
    fl4_abi.label.ARMVCPUWriteReg ≠ fl4_abi.label.ARMVCPURun ∧ fl4_abi.label.ARMVCPUAckVPPI ≠ fl4_abi.label.ARMVCPURun ∧
    fl4_abi.label.ARMVCPUReadState ≠ fl4_abi.label.ARMVCPURun ∧
    fl4_abi.label.ARMVCPUWriteState ≠ fl4_abi.label.ARMVCPURun ∧
    fl4_abi.label.ARMVCPURun ≠ fl4_abi.label.ARMVCPUSetTCB := by
  unfold fl4_abi.label.ARMVCPUSetTCB fl4_abi.label.ARMVCPURun fl4_abi.label.ARMVCPUInjectIRQ
    fl4_abi.label.ARMVCPUReadReg fl4_abi.label.ARMVCPUWriteReg fl4_abi.label.ARMVCPUAckVPPI
    fl4_abi.label.ARMVCPUReadState fl4_abi.label.ARMVCPUWriteState
  decide

/-- **Unified VCPU invocation dispatcher (`JSyscallA → JStage3A`)** covering all 8 AArch64 VCPU
labels (`60` SetTCB, `61` InjectIRQ, `62` ReadReg, `63` WriteReg, `64` AckVPPI, `67` ReadState,
`68` WriteState, `69` Run) plus illegal labels. Zero global `FrameMemRelA`; zero hand-rebuilt
records; only slice-local `FrameInputAgreeA` `[scope limit]` when `WriteState`/`Run` has non-zero
input mask. -/
theorem JSyscallA.vcpuDecodeA {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR)
    (hVR : VcpuVmRootA st ar AR) (hS2R : VcpuStage2RootA st ar AR)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (hCsN : ∀ c ∈ Z.Cs, c.val < n)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    {label slot vc length buf : U64} {blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hcap : capA st s slot = .Vcpu vc) (hvc : vc ∈ Z.V)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    {mi : MessageInfo} {sl : CslotPtr} {excaps : List (Fl4SpecA64.Cap × CslotPtr)}
    {buffer : Option ObjRef} {args : List U64}
    (hfp : VcpuFrontPinA Z.th σ slot mi sl (.archObjectCap (.vcpuCap (specPtr vc))) excaps buffer (args.map UScalar.bv))
    (hlbl : mi.miLabel = label.bv)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (hex0 : ∀ s1, Array.index_usize extra 0#usize = ok s1 → s1 ≠ 0#u64 →
      ∃ c0 sl0, excaps[0]? = some (c0, sl0) ∧ CapRelA (capA st s s1) c0)
    (hNoZomb : ∀ s1 ptr, Array.index_usize extra 0#usize = ok s1 → capA st s s1 = .Thread ptr →
      ∀ u ∈ OS, ∀ num, capA st s u ≠ .Zombie ptr capability.ZOMBIE_TCB num)
    (hNoS2 : ∀ s1 p sz r d mp ept asid va, Array.index_usize extra 0#usize = ok s1 →
      capA st s s1 = .Frame p sz r d mp ept asid va → ept = false)
    -- `[scope limit]` slice-local input-frame agreement for `WriteState` (68) when `mask ≠ 0`.
    (hAgreeWS : ∀ s1 p sz r mp ept asid va offset mask,
      Array.index_usize extra 0#usize = ok s1 → s1 ≠ 0#u64 →
      capA st s s1 = .Frame p sz r false mp ept asid va →
      args[0]? = some offset → args[1]? = some mask → mask ≠ 0#u64 →
      FrameInputAgreeA st s σ (wa p offset))
    -- `[scope limit]` slice-local input-frame agreement for `Run` (69) when `in_mask ≠ 0`.
    (hAgreeRun : ∀ ptr sz rights mp ept asid va offset in_mask,
      capA st s (sbWordA (L.curW s)) = .Frame ptr sz rights false mp ept asid va →
      args[0]? = some offset → args[1]? = some in_mask → in_mask ≠ 0#u64 →
      FrameInputAgreeA st s σ (wa ptr offset))
    {s3 : S} {a3 : A}
    (hdec : syscall.decode_invocation st ar s a label length slot (.Vcpu vc)
      blk call don fp buf extra = ok (core.result.Result.Ok (), s3, a3)) :
    ∃ (x : Fl4SpecA64.Tcb) (inv : Fl4VcpuInvocation) (hw' : HwRootA) (Ac' : Set U64) (σ3 : Fl4SpecA64.State Unit),
      σ.kheap σ.curThread = some (.tcb x) ∧
      VcpuDecPinA call Z.th σ slot (.invokeArchObject (.vcpu inv)) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (((.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu inv)).run
          (stUpdA σ σ.curThread x .restart)).1) ∨
       (∃ σ2 ws,
          (.ok ws, σ2) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu inv)).run
            (stUpdA σ σ.curThread x .restart)).1 ∧
          ((), σ3) ∈ ((do
            Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, ws))
            Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1)) ∧
      JStage3A st AR { Z with hw := hw' } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m ∧
      ((label ≠ fl4_abi.label.ARMVCPUSetTCB → label ≠ fl4_abi.label.ARMVCPURun → VcpuPlainA inv) ∧
        (label = fl4_abi.label.ARMVCPUSetTCB → (∃ v t, inv = .setTcb v t) ∧
          (.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu inv)).run
            (stUpdA σ σ.curThread x .restart)).1) ∧
        (label = fl4_abi.label.ARMVCPURun →
          (∃ v fr o i p g, inv = .run v (specPtr (L.curW s)) fr o i p g) ∧
          (.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu inv)).run
            (stUpdA σ σ.curThread x .restart)).1)) := by
  by_cases h60 : label = fl4_abi.label.ARMVCPUSetTCB
  · subst h60
    obtain ⟨x, ptr, hw', σ3, hx, hpin, hst, hperf, J3'⟩ :=
      J.vcpuSetTcbA hA hM hPl hfm hP hAK hVR hCs h1 hnvm hslot hcov hcap hvc hext hSC hfp
        (by rw [hlbl]; unfold fl4_abi.label.ARMVCPUSetTCB fl4LabelOf; rfl) hex0 hNoZomb hdec
    exact ⟨x, .setTcb (specPtr vc) (specPtr ptr), hw', Ac, σ3, hx, hpin, hst, Or.inl hperf, ⟨J3', fun h => absurd rfl h, fun _ => ⟨⟨_, _, rfl⟩, hperf⟩, fun h => absurd h vcpuLabelNe.1⟩⟩
  by_cases h61 : label = fl4_abi.label.ARMVCPUInjectIRQ
  · subst h61
    obtain ⟨x, idx, lr, σ3, Ac', hx, hpin, hst, hperf, J3'⟩ :=
      J.vcpuInjectIrqA hA hM hPl hfm hP hAK hCs hCsN h1 hnvm hslot hcov hcap hvc hext hSC hfp
        (by rw [hlbl]; unfold fl4_abi.label.ARMVCPUInjectIRQ fl4LabelOf; rfl) hlen hargs hdec
    exact ⟨x, .injectIrq (specPtr vc) idx lr, Z.hw, Ac', σ3, hx, hpin, hst, Or.inl hperf, ⟨J3', fun _ _ => trivial, fun h => absurd h h60, fun h => absurd h vcpuLabelNe.2.1⟩⟩
  by_cases h62 : label = fl4_abi.label.ARMVCPUReadReg
  · subst h62
    obtain ⟨x, field, σ2, σ3, ws, Ac', hx, hpin, hst, hperf, hrep, J3'⟩ :=
      J.vcpuReadRegA hA hM hPl hfm hP hAK hCs hCsN h1 hnvm hslot hcov hcap hvc hext hSC hfp
        (by rw [hlbl]; unfold fl4_abi.label.ARMVCPUReadReg fl4LabelOf; rfl) hlen hargs hdec
    exact ⟨x, .readReg (specPtr vc) field, Z.hw, Ac', σ3, hx, hpin, hst, Or.inr ⟨σ2, ws, hperf, hrep⟩, ⟨J3', fun _ _ => trivial, fun h => absurd h h60, fun h => absurd h vcpuLabelNe.2.2.1⟩⟩
  by_cases h63 : label = fl4_abi.label.ARMVCPUWriteReg
  · subst h63
    obtain ⟨x, field, val, σ3, Ac', hx, hpin, hst, hperf, J3'⟩ :=
      J.vcpuWriteRegA hA hM hPl hfm hP hAK hCs hCsN h1 hnvm hslot hcov hcap hvc hext hSC hfp
        (by rw [hlbl]; unfold fl4_abi.label.ARMVCPUWriteReg fl4LabelOf; rfl) hlen hargs hdec
    exact ⟨x, .writeReg (specPtr vc) field val, Z.hw, Ac', σ3, hx, hpin, hst, Or.inl hperf, ⟨J3', fun _ _ => trivial, fun h => absurd h h60, fun h => absurd h vcpuLabelNe.2.2.2.1⟩⟩
  by_cases h64 : label = fl4_abi.label.ARMVCPUAckVPPI
  · subst h64
    obtain ⟨x, σ3, Ac', hx, hpin, hst, hperf, J3'⟩ :=
      J.vcpuAckVppiA hA hM hPl hfm hAK hCs hCsN h1 hnvm hslot hcov hcap hvc hext hSC hfp
        (by rw [hlbl]; unfold fl4_abi.label.ARMVCPUAckVPPI fl4LabelOf; rfl) hlen hargs hdec
    exact ⟨x, .ackVppi (specPtr vc), Z.hw, Ac', σ3, hx, hpin, hst, Or.inl hperf, ⟨J3', fun _ _ => trivial, fun h => absurd h h60, fun h => absurd h vcpuLabelNe.2.2.2.2.1⟩⟩
  by_cases h67 : label = fl4_abi.label.ARMVCPUReadState
  · subst h67
    obtain ⟨x, frame, mask, σ3, hx, hpin, hst, hperf, J3'⟩ :=
      J.vcpuReadStateA hA hM hPl hfm hP hAK hCs hCsN h1 hnvm hslot hcov hcap hvc hext hSC hfp
        (by rw [hlbl]; unfold fl4_abi.label.ARMVCPUReadState fl4LabelOf; rfl) hlen hargs hex0 hNoS2 hdec
    exact ⟨x, .stateTransfer (specPtr vc) (specPtr frame) mask.bv true (0, []), Z.hw, Ac, σ3, hx, hpin, hst, Or.inl hperf, ⟨J3', fun _ _ => trivial, fun h => absurd h h60, fun h => absurd h vcpuLabelNe.2.2.2.2.2.1⟩⟩
  by_cases h68 : label = fl4_abi.label.ARMVCPUWriteState
  · subst h68
    obtain ⟨x, frame, mask, vgicSpec, σ3, hx, hpin, hst, hperf, J3'⟩ :=
      J.vcpuWriteStateA hA hM hPl hfm hP hAK hCs hCsN h1 hnvm hslot hcov hcap hvc hext hSC hfp
        (by rw [hlbl]; unfold fl4_abi.label.ARMVCPUWriteState fl4LabelOf; rfl) hlen hargs hex0 hNoS2 hAgreeWS hdec
    exact ⟨x, .stateTransfer (specPtr vc) (specPtr frame) mask.bv false vgicSpec, Z.hw, Ac, σ3, hx, hpin, hst, Or.inl hperf, ⟨J3', fun _ _ => trivial, fun h => absurd h h60, fun h => absurd h vcpuLabelNe.2.2.2.2.2.2.1⟩⟩
  by_cases h69 : label = fl4_abi.label.ARMVCPURun
  · subst h69
    obtain ⟨x, frame, offset, inMask, outMask, vgicSpec, hw', σ3, hx, hpin, hst, hperf, J3'⟩ :=
      J.vcpuRunA hA hM hPl hfm hP hAK hVR hS2R hCs hCsN h1 hnvm hslot hcov hcap hvc hext hSC hfp
        (by rw [hlbl]; unfold fl4_abi.label.ARMVCPURun fl4LabelOf; rfl) hlen hargs hAgreeRun hdec
    exact ⟨x, .run (specPtr vc) (specPtr (L.curW s)) (specPtr frame) offset.bv inMask.bv outMask.bv vgicSpec, hw', Ac, σ3, hx, hpin, hst, Or.inl hperf, ⟨J3', fun _ h => absurd rfl h, fun h => absurd h vcpuLabelNe.2.2.2.2.2.2.2, fun _ => ⟨⟨_, _, _, _, _, _, rfl⟩, hperf⟩⟩⟩
  -- Illegal label: `vcpu.decode` returns `error.illegal`
  unfold syscall.decode_invocation at hdec
  rw [show sched.cur_thread st s = ok (L.curW s) from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok] at hdec
  dsimp only at hdec; unfold vcpu.decode at hdec
  rw [if_neg h60, if_neg h61, if_neg h62, if_neg h63, if_neg h64, if_neg h67, if_neg h68, if_neg h69] at hdec
  simp [error.illegal, bind_ok] at hdec

end decodeRun

end
end Fl4ProofsA64.P3
