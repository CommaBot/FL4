/-
P3 (aarch64, A64-P3 S4): **VCPU deletion / suspend helper steps on `JStage3TA`**.

Provides the core `JStage3TA` step lemmas used by `TCB_Suspend` (`suspend_recA`),
`vcpu.complete_run`, `vcpu.unbind`, and `vcpu.detach` (`VcpuDelHookA`):
- `utVs_off_vcpuWrA`: discharges `hUtVs` for `JStage3TA.of_vcpuStepA` from `J.vsOk` + `J7FrA.fr`.
- `remote_tcb_stall_singleA`: discharges `smp.remote_tcb_stall st ar s a t = ok (s, a)` from
  `[S] numNodes = 1` + `J.sr.sch.aff` + `J.sr.sch.cpuCs` + `J.vcRun` (no `[P]` premise).
- `vcpu_cancel_run_stage3TA`: live `vcpu.cancel_run` refinement on `JStage3TA` (matching
  `handoff/s4-vcpu-arms-stmt.lean` Section 2 verbatim).
-/
import Fl4ProofsA64.P3.VcpuDelFrameA
import Fl4ProofsA64.P3.VcpuDelSpecA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST
open Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section steps
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

private theorem wa_zeroVcS (x : U64) : wa x 0#u64 = x := by
  apply UScalar.eq_of_val_eq
  have h0v : (0#u64).val = 0 := rfl
  rw [wa_valm, h0v, Nat.add_zero]; exact Nat.mod_eq_of_lt x.hBounds

/-- Any word in `VcHdrWrA` or a TCB register/link word (`256..3327, 3664, 3672`) is off
`VsR (L.ksb s) (utVsPtA st Pp Tb Lv s)`. -/
theorem utVs_off_vcpuNoFrA
    {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S}
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b →
      ¬ (VcHdrWrA Z.V b ∨ ∃ t ∈ Z.T, ∃ K : U64, K.val % 8 = 0 ∧
          ((256 ≤ K.val ∧ K.val < 3328) ∨ K = 3664#u64 ∨ K = 3672#u64) ∧ b = wa t K) := by
  intro b hb hw
  have vr := J.vsOk
  rcases hw with hvc | ⟨t, ht, K, -, hK, rfl⟩
  · exact vr.vc b hb hvc.in_vcW
  · have htH : H t = some .tcb := show t ∈ H.tcbs by rw [J.tcbs]; exact ht
    have hfit := J.ent.heap.fits t .tcb htH
    change t.val + 4096 ≤ 2 ^ 64 at hfit
    have hKv : K.val < 4096 := by
      rcases hK with h | rfl | rfl
      · omega
      · change (3664 : Nat) < 4096; omega
      · change (3672 : Nat) < 4096; omega
    have ev : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨-, p, k, hp, hk, hin⟩ := vr.om (wa t K) hb
    have hne : p ≠ t := fun e => by
      rw [e, htH] at hp
      rcases hk with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, -⟩ <;> cases hp
    have hd := J.ent.heap.disj p k t .tcb hp htH hne
    unfold InObj at hin; change p.val + 2 ^ k.bits ≤ t.val ∨ t.val + 4096 ≤ p.val at hd
    rcases hd with hd | hd <;> omega

/-- **Single-core `smp.remote_tcb_stall` no-op**: when `numNodes = 1` and all cores in `Z.Cs`
satisfy `c.val < numNodes`, both `t` and any `runCaller` of `t`'s bound VCPU have affinity equal
to `cur_cpu`, so `smp.remote_tcb_stall` returns `ok (s, a)` with zero arch calls. -/
theorem remote_tcb_stall_singleA
    {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S}
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    {t : U64} (ht : t ∈ Z.T) :
    smp.remote_tcb_stall st ar s a t = ok (s, a) := by
  have hcpu_eq : ∀ u ∈ Z.T, L.mem s (affA u) = L.cpu s := fun u hu => by
    have ha := hCs _ (J.sr.core.aff u hu)
    have hc := hCs _ J.sr.sch.cpuCs
    apply UScalar.eq_of_val_eq; omega
  unfold smp.remote_tcb_stall
  have haff_off : layout.tcb.AFFINITY = ok 3520#u64 :=
    eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.AFFINITY.spec
  have haff_t : obj.Tcb.affinity st t s = ok (L.mem s (affA t)) := by
    unfold obj.Tcb.affinity affA; rw [haff_off]; simp only [lift, bind_ok, L.read_eq]
  have hcur_eq : st.cur_cpu s = ok (L.cpu s) := L.cur_cpu_eq s
  rw [haff_t, bind_ok, hcur_eq, bind_ok, hcpu_eq t ht]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
  have hvcpu_off : layout.tcb.VCPU = ok 3664#u64 :=
    eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec
  have hbound : vcpu.bound st s t = ok (L.mem s (wa t 3664#u64)) := by
    unfold vcpu.bound; rw [hvcpu_off]; simp only [lift, bind_ok, L.read_eq]
  change (do
    let v ← vcpu.bound st s t
    if (v != 0#u64) = true then _ else ok (s, a)) = ok (s, a)
  rw [hbound, bind_ok]
  by_cases hv0 : L.mem s (wa t 3664#u64) = 0#u64
  · rw [hv0]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  · have hne_v : (L.mem s (wa t 3664#u64) != 0#u64) = true := bne_iff_ne.mpr hv0
    rw [hne_v]; simp only [↓reduceIte]
    have hvV : L.mem s (wa t 3664#u64) ∈ Z.V := (J.vcRun.tcb t ht).resolve_left hv0
    simp only [vcpu.RUN_CALLER, L.read_eq, bind_ok, lift]
    by_cases hc0 : L.mem s (wa (L.mem s (wa t 3664#u64)) 24#u64) = 0#u64
    · rw [hc0]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    · have hne_c : (L.mem s (wa (L.mem s (wa t 3664#u64)) 24#u64) != 0#u64) = true := bne_iff_ne.mpr hc0
      rw [hne_c]; simp only [↓reduceIte]
      have hcT : L.mem s (wa (L.mem s (wa t 3664#u64)) 24#u64) ∈ Z.T :=
        (J.vcRun.vcpu _ hvV).resolve_left hc0
      have haff_c : obj.Tcb.affinity st (L.mem s (wa (L.mem s (wa t 3664#u64)) 24#u64)) s =
          ok (L.mem s (affA (L.mem s (wa (L.mem s (wa t 3664#u64)) 24#u64)))) := by
        unfold obj.Tcb.affinity affA; rw [haff_off]; simp only [lift, bind_ok, L.read_eq]
      rw [haff_c, bind_ok, hcur_eq, bind_ok, hcpu_eq _ hcT]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

private theorem fl4CancelRun_vcpuStepA {H : Heap} {σ : Fl4SpecA64.State Unit} {t vc : ObjRef}
    {xt : Fl4SpecA64.Tcb} {xv : Fl4SpecA64.Vcpu}
    (hkt : σ.kheap t = some (.tcb xt)) (hkv : σ.kheap vc = some (.archObj (.vcpu xv))) :
    VcpuSpecStepA H σ
      { σ with kheap := (Function.update
          (Function.update σ.kheap vc (some (.archObj (.vcpu { xv with vcpuExt := { xv.vcpuExt with runCaller := none } }))))
          t (some (.tcb { xt with tcbExt := { xt.tcbExt with tcbRunVcpu := none } }))) } := by
  have hne : t ≠ vc := fun e => by rw [e, hkv] at hkt; cases hkt
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun _ h => absurd rfl h⟩
  intro p
  by_cases ept : p = t
  · subst ept
    refine Or.inr (Or.inl ⟨xt, { xt with tcbExt := { xt.tcbExt with tcbRunVcpu := none } }, hkt,
      by simp [Function.update], ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => by first | exact id | exact fun _ => rfl⟩⟩)
  · by_cases epv : p = vc
    · subst epv
      refine Or.inr (Or.inr ⟨xv, { xv with vcpuExt := { xv.vcpuExt with runCaller := none } }, hkv,
        by simp [Function.update, ept], rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · exact Or.inl (by simp [Function.update, ept, epv])

/-- **Live `vcpu.cancel_run` on `JStage3TA`** (matching `handoff/s4-vcpu-arms-stmt.lean` Section 2
verbatim): clears `t`'s `RUN_VCPU` (`t + 3672`) and (when `t` was running `vc ≠ 0`) `vc`'s
`RUN_CALLER` (`vc + 24`); preserves `JStage3TA`, `SchedValidA`, `VcpuRec6A`, `Clock`, spec time,
and `OSKeep`. -/
theorem vcpu_cancel_run_stage3TA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ)
    (R6 : VcpuRec6A st Z OS Bf s σ)
    (hCl : Clock a σ.machineState)
    {t : U64} (ht : t ∈ Z.T) :
    vcpu.cancel_run st ar s a t ⦃ res =>
      ∃ σ' : Fl4SpecA64.State Unit,
        res.2 = a ∧
        ((), σ') ∈ (fl4CancelRun (Z := Unit) (specPtr t) σ).1 ∧
        JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 res.1 a σ' m ∧
        SchedValidA σ' ∧
        VcpuRec6A st Z OS Bf res.1 σ' ∧
        Clock a σ'.machineState ∧
        σ'.machineState.timeState = σ.machineState.timeState ∧
        σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
        L.mem res.1 (runVcpuA t) = 0#u64 ∧
        (L.mem s (runVcpuA t) ≠ 0#u64 → L.mem res.1 (wa (L.mem s (runVcpuA t)) 24#u64) = 0#u64) ∧
        L.ksb res.1 = L.ksb s ∧ L.cpu res.1 = L.cpu s ∧
        OSKeep st OS s res.1 ∧
        WritesIn st s res.1 (VcpuWrNoStA st Z OS s) ∧
        VcpuSpecStepA H σ σ' ∧
      FrKeepA st OS s σ res.1 σ' ⦄ := by
  unfold vcpu.cancel_run
  have hrun_off : layout.tcb.RUN_VCPU = ok 3672#u64 :=
    eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec
  rw [hrun_off, bind_ok]
  simp only [lift, bind_ok, L.read_eq]
  have hrunA : wa t 3672#u64 = runVcpuA t := by unfold runVcpuA; rfl
  rw [hrunA]
  obtain ⟨xt, hkt, -, hrv_t⟩ := J.j.2.1.tcb t ht
  by_cases hr0 : L.mem s (runVcpuA t) = 0#u64
  · have hne0 : (L.mem s (runVcpuA t) != 0#u64) = false := by rw [hr0]; rfl
    rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [WP.spec_ok]
    have hnone : xt.tcbExt.tcbRunVcpu = none := by rw [hrv_t, hr0]; unfold optRefA; simp
    have hspec : ((), σ) ∈ (fl4CancelRun (Z := Unit) (specPtr t) σ).1 := by
      rw [fl4CancelRun_noneA hkt hnone]; simp
    exact ⟨σ, rfl, hspec, J, hSV, R6, hCl, rfl, rfl, hr0, fun h => absurd hr0 h,
      rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, fun _ _ _ => rfl⟩, VcpuSpecStepA.refl H σ, FrKeepA.refl⟩
  · have hne0 : (L.mem s (runVcpuA t) != 0#u64) = true := bne_iff_ne.mpr hr0
    rw [hne0]; simp only [↓reduceIte]
    set vc := L.mem s (runVcpuA t) with hvc_def
    have hvcV : vc ∈ Z.V := (J.vcRun.run t ht).resolve_left hr0
    have hrc_eq : L.mem s (wa vc 24#u64) = t := R6.runBack t ht hr0
    have hrv_some : xt.tcbExt.tcbRunVcpu = some (specPtr vc) := by
      rw [hrv_t]; unfold optRefA; simp [hr0]
    obtain ⟨xv, hkv, -, -⟩ := J.j.2.1.obj vc hvcV
    simp only [vcpu.RUN_CALLER, bind_ok, L.write_eq, WP.spec_ok]
    set s1 := L.wr s (wa vc 24#u64) 0#u64 with hs1_def
    set s2 := L.wr s1 (runVcpuA t) 0#u64 with hs2_def
    set σ' : Fl4SpecA64.State Unit :=
      { σ with kheap := (Function.update
          (Function.update σ.kheap (specPtr vc) (some (.archObj (.vcpu { xv with vcpuExt := { xv.vcpuExt with runCaller := none } }))))
          (specPtr t) (some (.tcb { xt with tcbExt := { xt.tcbExt with tcbRunVcpu := none } }))) } with hσ'_def
    have hspec : ((), σ') ∈ (fl4CancelRun (Z := Unit) (specPtr t) σ).1 := by
      rw [fl4CancelRun_someA hkt hkv hrv_some]; simp [hσ'_def, updKSc]
    have hHS : VcpuSpecStepA H σ σ' := fl4CancelRun_vcpuStepA hkt hkv
    have htH : H t = some .tcb := show t ∈ H.tcbs by rw [J.tcbs]; exact ht
    have hvH : H vc = some (.other 12) := by
      obtain ⟨_, _, -, arm, -, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
      exact arm.vh vc hvcV
    have al_wa4096 : ∀ {p o : U64}, p.val + 4096 ≤ 2 ^ 64 → p.val % 4096 = 0 →
        o.val < 4096 → o.val % 8 = 0 → Aligned (wa p o) := fun {p o} hf ha ho1 ho8 => by
      have ev : (wa p o).val = p.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      show (wa p o).val % 8 = 0; rw [ev]; omega
    have al_tcb : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → Aligned (wa u K) := fun u hu K hK h8 => by
      have huH : H u = some .tcb := by rw [← J.tcbs] at hu; exact hu
      exact al_wa4096 (J.ent.heap.fits u .tcb huH) (J.ent.heap.align u .tcb huH) hK h8
    have al_vc : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → Aligned (wa v o) := fun v hv o ho h8 => by
      obtain ⟨_, _, -, arm, -, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
      have hv'H := arm.vh v hv
      exact al_wa4096 (J.ent.heap.fits v _ hv'H) (J.ent.heap.align v _ hv'H) ho h8
    have hal_vc24 : Aligned (wa vc 24#u64) := al_vc vc hvcV 24#u64 (by change 24 < 4096; omega) (by change 24 % 8 = 0; omega)
    have hal_rt : Aligned (runVcpuA t) := al_tcb t ht 3672#u64 (by change 3672 < 4096; omega) (by change 3672 % 8 = 0; omega)
    have hne_addr : wa vc 24#u64 ≠ runVcpuA t := by
      intro e
      have hfit_v := J.ent.heap.fits vc _ hvH; change vc.val + 4096 ≤ 2 ^ 64 at hfit_v
      have hfit_t := J.ent.heap.fits t .tcb htH; change t.val + 4096 ≤ 2 ^ 64 at hfit_t
      have hne_vt : vc ≠ t := fun h => by rw [h, htH] at hvH; cases hvH
      have hd := J.ent.heap.disj vc (.other 12) t .tcb hvH htH hne_vt
      change vc.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ vc.val at hd
      have h24v : (24#u64).val = 24 := rfl
      have h3672v : (3672#u64).val = 3672 := rfl
      have e1 : (wa vc 24#u64).val = vc.val + 24 := by rw [wa_valm, h24v]; exact Nat.mod_eq_of_lt (by omega)
      have e2 : (runVcpuA t).val = t.val + 3672 := by unfold runVcpuA; rw [wa_valm, h3672v]; exact Nat.mod_eq_of_lt (by omega)
      have := congrArg UScalar.val e; omega
    have hw : WritesIn st s s2 (VcpuWrNoStA st Z OS s) := by
      refine ⟨by rw [hs2_def, hs1_def, L.ksb_wr, L.ksb_wr],
              by rw [hs2_def, hs1_def, L.cpu_wr, L.cpu_wr], fun b hb hnot => ?_⟩
      have hne1 : (runVcpuA t).val ≠ b.val := fun e =>
        hnot (Or.inr (Or.inl ⟨t, ht, 3672#u64, by change (3672 : Nat) % 8 = 0; omega, Or.inr (Or.inr rfl), (UScalar.eq_of_val_eq e).symm⟩))
      have hne2 : (wa vc 24#u64).val ≠ b.val := fun e =>
        hnot (Or.inl ⟨vc, hvcV, Or.inr (Or.inr (UScalar.eq_of_val_eq e).symm)⟩)
      rw [hs2_def, L.mem_wr_ne hal_rt hb hne1, hs1_def, L.mem_wr_ne hal_vc24 hb hne2]
    have hmem_rt : L.mem s2 (runVcpuA t) = 0#u64 := by
      rw [hs2_def, L.mem_wr_same hal_rt]
    have hmem_vc24 : L.mem s2 (wa vc 24#u64) = 0#u64 := by
      rw [hs2_def, L.mem_wr_ne hal_rt hal_vc24 (fun e => hne_addr (UScalar.eq_of_val_eq e).symm), hs1_def, L.mem_wr_same hal_vc24]
    have hmem_other : ∀ b, Aligned b → b ≠ wa vc 24#u64 → b ≠ runVcpuA t → L.mem s2 b = L.mem s b :=
      fun b hb h1 h2 => by
        rw [hs2_def, L.mem_wr_ne hal_rt hb (fun e => h2 (UScalar.eq_of_val_eq e).symm),
            hs1_def, L.mem_wr_ne hal_vc24 hb (fun e => h1 (UScalar.eq_of_val_eq e).symm)]
    have hne_spec : specPtr t ≠ specPtr vc := fun e => by
      have : t = vc := specPtr_inj e
      rw [this, hvH] at htH; cases htH
    -- Helper: disjointness of `wa u K` from `wa vc 24#u64` and `runVcpuA t`
    have hdisj_tcb_vc : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → wa u K ≠ wa vc 24#u64 := fun u hu K hK e => by
      have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
      have hfit_u := J.ent.heap.fits u .tcb huH; change u.val + 4096 ≤ 2 ^ 64 at hfit_u
      have hfit_v := J.ent.heap.fits vc _ hvH; change vc.val + 4096 ≤ 2 ^ 64 at hfit_v
      have hne_uv : u ≠ vc := fun h => by rw [h, hvH] at huH; cases huH
      have hd := J.ent.heap.disj u .tcb vc (.other 12) huH hvH hne_uv
      change u.val + 4096 ≤ vc.val ∨ vc.val + 4096 ≤ u.val at hd
      have h24v : (24#u64).val = 24 := rfl
      have e1 : (wa u K).val = u.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have e2 : (wa vc 24#u64).val = vc.val + 24 := by rw [wa_valm, h24v]; exact Nat.mod_eq_of_lt (by omega)
      have := congrArg UScalar.val e; omega
    have hdisj_vc_t : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → wa v o ≠ runVcpuA t := fun v hv o ho e => by
      obtain ⟨_, _, -, arm, -, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
      have hv'H := arm.vh v hv
      have hfit_v := J.ent.heap.fits v _ hv'H; change v.val + 4096 ≤ 2 ^ 64 at hfit_v
      have hfit_t := J.ent.heap.fits t .tcb htH; change t.val + 4096 ≤ 2 ^ 64 at hfit_t
      have hne_vt : v ≠ t := fun h => by rw [h, htH] at hv'H; cases hv'H
      have hd := J.ent.heap.disj v (.other 12) t .tcb hv'H htH hne_vt
      change v.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ v.val at hd
      have h3672v : (3672#u64).val = 3672 := rfl
      have e1 : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have e2 : (runVcpuA t).val = t.val + 3672 := by unfold runVcpuA; rw [wa_valm, h3672v]; exact Nat.mod_eq_of_lt (by omega)
      have := congrArg UScalar.val e; omega
    have hdisj_tcb_t : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → (u ≠ t ∨ K.val ≠ 3672) → wa u K ≠ runVcpuA t :=
      fun u hu K hK hor e => by
        have huH : u ∈ H.tcbs := by rw [J.tcbs]; exact hu
        have hfit_u := J.ent.heap.fits u .tcb huH; change u.val + 4096 ≤ 2 ^ 64 at hfit_u
        have hfit_t := J.ent.heap.fits t .tcb htH; change t.val + 4096 ≤ 2 ^ 64 at hfit_t
        have h3672v : (3672#u64).val = 3672 := rfl
        have e1 : (wa u K).val = u.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        have e2 : (runVcpuA t).val = t.val + 3672 := by unfold runVcpuA; rw [wa_valm, h3672v]; exact Nat.mod_eq_of_lt (by omega)
        have := congrArg UScalar.val e
        by_cases eu : u = t
        · subst eu; rcases hor with h | h
          · exact h rfl
          · omega
        · have hd := J.ent.heap.disj u .tcb t .tcb huH htH eu
          change u.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ u.val at hd; omega
    have hdisj_vc_vc : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → (v ≠ vc ∨ o.val ≠ 24) → wa v o ≠ wa vc 24#u64 :=
      fun v hv o ho hor e => by
        obtain ⟨_, _, -, arm, -, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
        have hv'H := arm.vh v hv
        have hfit_v := J.ent.heap.fits v _ hv'H; change v.val + 4096 ≤ 2 ^ 64 at hfit_v
        have hfit_vc := J.ent.heap.fits vc _ hvH; change vc.val + 4096 ≤ 2 ^ 64 at hfit_vc
        have h24v : (24#u64).val = 24 := rfl
        have e1 : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        have e2 : (wa vc 24#u64).val = vc.val + 24 := by rw [wa_valm, h24v]; exact Nat.mod_eq_of_lt (by omega)
        have hval := congrArg UScalar.val e
        by_cases ev : v = vc
        · subst ev; rcases hor with h | h
          · exact h rfl
          · omega
        · have hd := J.ent.heap.disj v (.other 12) vc (.other 12) hv'H hvH ev
          change v.val + 4096 ≤ vc.val ∨ vc.val + 4096 ≤ v.val at hd; omega
    have hVcCore : VcpuCoreA (L := L) Z s2 σ' := by
      have osk := osKeep_of_vcpuWrA J R6.vcOS R6.frOff hw
      refine ⟨fun v hv => ?_, fun p x hx => ?_, fun u hu => ?_, fun y hy p hc => ?_⟩
      · obtain ⟨_, _, -, arm, -, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
        have hv'H := arm.vh v hv
        have hal0 : Aligned v := by have := al_vc v hv 0#u64 (by change 0 < 4096; omega) (by change 0 % 8 = 0; omega); rwa [wa_zeroVcS] at this
        have hal24 : Aligned (wa v 24#u64) := al_vc v hv 24#u64 (by change 24 < 4096; omega) (by change 24 % 8 = 0; omega)
        have hm0 : L.mem s2 v = L.mem s v := by
          have h1 := hdisj_vc_vc v hv 0#u64 (by change 0 < 4096; omega) (Or.inr (by change 0 ≠ 24; omega))
          have h2 := hdisj_vc_t v hv 0#u64 (by change 0 < 4096; omega)
          rw [wa_zeroVcS] at h1 h2; exact hmem_other v hal0 h1 h2
        by_cases ev : v = vc
        · subst ev
          obtain ⟨xv0, hkv0, h1, -⟩ := J.j.2.1.obj vc hvcV
          rw [hkv] at hkv0; cases hkv0
          refine ⟨{ xv with vcpuExt := { xv.vcpuExt with runCaller := none } },
            by simp [hσ'_def, Function.update, hne_spec.symm], by rw [hm0]; exact h1, by rw [hmem_vc24]; rfl⟩
        · obtain ⟨xv0, hkv0, h1, h2⟩ := J.j.2.1.obj v hv
          have hne_s1 : specPtr v ≠ specPtr t := fun e => by
            have : v = t := specPtr_inj e; rw [this, htH] at hv'H; cases hv'H
          have hne_s2 : specPtr v ≠ specPtr vc := fun e => ev (specPtr_inj e)
          have hm24 : L.mem s2 (wa v 24#u64) = L.mem s (wa v 24#u64) :=
            hmem_other _ hal24 (hdisj_vc_vc v hv 24#u64 (by change 24 < 4096; omega) (Or.inl ev)) (hdisj_vc_t v hv 24#u64 (by change 24 < 4096; omega))
          exact ⟨xv0, by simp [hσ'_def, Function.update, hne_s1, hne_s2, hkv0],
            by rw [hm0]; exact h1, by rw [hm24]; exact h2⟩
      · rcases hHS.kh p with e | ⟨_, _, _, h2, -⟩ | ⟨v0, _, h1, h2, -⟩
        · exact J.j.2.1.back p x (by rw [← e]; exact hx)
        · rw [hx] at h2; cases h2
        · rw [hx] at h2; cases h2; exact J.j.2.1.back p v0 h1
      · have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
        have hal3664 : Aligned (wa u 3664#u64) := al_tcb u hu 3664#u64 (by change 3664 < 4096; omega) (by change 3664 % 8 = 0; omega)
        have hal3672 : Aligned (runVcpuA u) := al_tcb u hu 3672#u64 (by change 3672 < 4096; omega) (by change 3672 % 8 = 0; omega)
        have hm3664 : L.mem s2 (wa u 3664#u64) = L.mem s (wa u 3664#u64) :=
          hmem_other _ hal3664 (hdisj_tcb_vc u hu 3664#u64 (by change 3664 < 4096; omega))
            (hdisj_tcb_t u hu 3664#u64 (by change 3664 < 4096; omega) (Or.inr (by change 3664 ≠ 3672; omega)))
        by_cases eu : u = t
        · subst u
          obtain ⟨xt0, hkt0, h1, -⟩ := J.j.2.1.tcb t ht
          rw [hkt] at hkt0; cases hkt0
          exact ⟨{ xt with tcbExt := { xt.tcbExt with tcbRunVcpu := none } },
            by simp [hσ'_def, Function.update], by rw [hm3664]; exact h1, by rw [hmem_rt]; rfl⟩
        · obtain ⟨xt0, hkt0, h1, h2⟩ := J.j.2.1.tcb u hu
          have hne_s1 : specPtr u ≠ specPtr t := fun e => eu (specPtr_inj e)
          have hne_s2 : specPtr u ≠ specPtr vc := fun e => by
            have : u = vc := specPtr_inj e; rw [this, hvH] at huH; cases huH
          have hm3672 : L.mem s2 (runVcpuA u) = L.mem s (runVcpuA u) :=
            hmem_other _ hal3672 (hdisj_tcb_vc u hu 3672#u64 (by change 3672 < 4096; omega))
              (hdisj_tcb_t u hu 3672#u64 (by change 3672 < 4096; omega) (Or.inl eu))
          exact ⟨xt0, by simp [hσ'_def, Function.update, hne_s1, hne_s2, hkt0],
            by rw [hm3664]; exact h1, by rw [hm3672]; exact h2⟩
      · have hyOS : y ∈ OS := J.j5.2.1 y hy
        unfold capAtA at hc; rw [(osk y hyOS).1, (osk y hyOS).2.1] at hc
        exact J.j.2.1.cap y hy p hc
    have hVcRun : VcRunA st Z.T Z.V s2 := by
      refine ⟨fun u hu => ?_, fun v hv => ?_, fun v hv => ?_, fun u hu => ?_, fun u hu h => ?_⟩
      · have hal : Aligned (wa u 3664#u64) := al_tcb u hu 3664#u64 (by change 3664 < 4096; omega) (by change 3664 % 8 = 0; omega)
        rw [hmem_other _ hal (hdisj_tcb_vc u hu 3664#u64 (by change 3664 < 4096; omega))
          (hdisj_tcb_t u hu 3664#u64 (by change 3664 < 4096; omega) (Or.inr (by change 3664 ≠ 3672; omega)))]
        exact J.vcRun.tcb u hu
      · by_cases ev : v = vc
        · subst ev; exact Or.inl hmem_vc24
        · have hal : Aligned (wa v 24#u64) := al_vc v hv 24#u64 (by change 24 < 4096; omega) (by change 24 % 8 = 0; omega)
          rw [hmem_other _ hal (hdisj_vc_vc v hv 24#u64 (by change 24 < 4096; omega) (Or.inl ev))
            (hdisj_vc_t v hv 24#u64 (by change 24 < 4096; omega))]
          exact J.vcRun.vcpu v hv
      · have hal : Aligned v := by have := al_vc v hv 0#u64 (by change 0 < 4096; omega) (by change 0 % 8 = 0; omega); rwa [wa_zeroVcS] at this
        have h1 := hdisj_vc_vc v hv 0#u64 (by change 0 < 4096; omega) (Or.inr (by change 0 ≠ 24; omega))
        have h2 := hdisj_vc_t v hv 0#u64 (by change 0 < 4096; omega)
        rw [wa_zeroVcS] at h1 h2; rw [hmem_other v hal h1 h2]
        exact J.vcRun.vtcb v hv
      · by_cases eu : u = t
        · subst eu; exact Or.inl hmem_rt
        · have hal : Aligned (runVcpuA u) := al_tcb u hu 3672#u64 (by change 3672 < 4096; omega) (by change 3672 % 8 = 0; omega)
          rw [hmem_other _ hal (hdisj_tcb_vc u hu 3672#u64 (by change 3672 < 4096; omega))
            (hdisj_tcb_t u hu 3672#u64 (by change 3672 < 4096; omega) (Or.inl eu))]
          exact J.vcRun.run u hu
      · by_cases eu : u = t
        · subst eu; exact hmem_rt
        · have hal : Aligned (wa u 3664#u64) := al_tcb u hu 3664#u64 (by change 3664 < 4096; omega) (by change 3664 % 8 = 0; omega)
          rw [hmem_other _ hal (hdisj_tcb_vc u hu 3664#u64 (by change 3664 < 4096; omega))
            (hdisj_tcb_t u hu 3664#u64 (by change 3664 < 4096; omega) (Or.inr (by change 3664 ≠ 3672; omega)))] at h
          have hal2 : Aligned (runVcpuA u) := al_tcb u hu 3672#u64 (by change 3672 < 4096; omega) (by change 3672 % 8 = 0; omega)
          rw [hmem_other _ hal2 (hdisj_tcb_vc u hu 3672#u64 (by change 3672 < 4096; omega))
            (hdisj_tcb_t u hu 3672#u64 (by change 3672 < 4096; omega) (Or.inl eu))]
          exact J.vcRun.disj u hu h
    have hRunVcpu : RunVcpuInv st Z.T s2 := fun u hu => by
      have hst_eq : L.mem s2 (stA u) = L.mem s (stA u) := by
        rw [stA_eq]
        exact hmem_other _ (al_tcb u hu 3328#u64 (by change 3328 < 4096; omega) (by change 3328 % 8 = 0; omega))
          (hdisj_tcb_vc u hu 3328#u64 (by change 3328 < 4096; omega))
          (hdisj_tcb_t u hu 3328#u64 (by change 3328 < 4096; omega) (Or.inr (by change 3328 ≠ 3672; omega)))
      by_cases eu : u = t
      · subst u; intro h; exact absurd hmem_rt h
      · have hal_rv : Aligned (runVcpuA u) := al_tcb u hu 3672#u64 (by change 3672 < 4096; omega) (by change 3672 % 8 = 0; omega)
        rw [hst_eq, hmem_other _ hal_rv (hdisj_tcb_vc u hu 3672#u64 (by change 3672 < 4096; omega))
          (hdisj_tcb_t u hu 3672#u64 (by change 3672 < 4096; omega) (Or.inl eu))]
        exact J.runVcpu u hu
    have hEpTcb : ∀ u ∈ Z.T, ∃ x, σ'.kheap (specPtr u) = some (.tcb x) ∧ TcbRelE Rp (L.mem s2) u x := fun u hu => by
      obtain ⟨x0, hkx0, hrel0⟩ := J.ep.tcb u hu
      have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
      have hfit_u := J.ent.heap.fits u .tcb huH; change u.val + 4096 ≤ 2 ^ 64 at hfit_u
      have hrel_s2 : TcbRelE Rp (L.mem s2) u x0 := by
        refine hrel0.frame (J.sq.tcbs u huH) fun a h8 ha => ?_
        have hlt : a.val - u.val < 3664 := by
          have := ha.2; unfold TOffN at this; omega
        have ha_eq : a = wa u ⟨BitVec.ofNat 64 (a.val - u.val)⟩ := by
          apply UScalar.eq_of_val_eq; rw [wa_valm]
          have hdv : (⟨BitVec.ofNat 64 (a.val - u.val)⟩ : U64).val = a.val - u.val := by
            show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          rw [hdv, Nat.add_sub_of_le ha.1]; exact (Nat.mod_eq_of_lt (by omega)).symm
        rw [ha_eq]
        have hdv : (⟨BitVec.ofNat 64 (a.val - u.val)⟩ : U64).val = a.val - u.val := by
          show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        exact hmem_other _ (by rw [← ha_eq]; exact h8) (hdisj_tcb_vc u hu _ (by omega))
          (hdisj_tcb_t u hu _ (by omega) (Or.inr (by omega)))
      by_cases eu : u = t
      · subst eu; rw [hkt] at hkx0; cases hkx0
        exact ⟨{ xt with tcbExt := { xt.tcbExt with tcbRunVcpu := none } },
          by simp [hσ'_def, Function.update], { hrel_s2 with }⟩
      · have hne_s1 : specPtr u ≠ specPtr t := fun e => eu (specPtr_inj e)
        have hne_s2 : specPtr u ≠ specPtr vc := fun e => by
          have : u = vc := specPtr_inj e; rw [this, hvH] at huH; cases huH
        exact ⟨x0, by simp [hσ'_def, Function.update, hne_s1, hne_s2, hkx0], hrel_s2⟩
    have hEpBuf : ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
        (L.mem s2 (bufW bp.1 k)).bv = loadWordAt σ'.machineState.underlyingMemory (bufAddr bp.2 k.val) ∧
        (bufAddr bp.2 k.val).toNat % 8 = 0 := fun bp hbp k hk => by
      have ⟨h1, h2⟩ := J.ep.buf bp hbp k hk
      have hbufW : BufW Bf (bufW bp.1 k) := ⟨bp, hbp, k, hk, rfl⟩
      have hbw : L.mem s2 (bufW bp.1 k) = L.mem s (bufW bp.1 k) := by
        refine hmem_other _ (J.iplaced.e.balign _ hbufW)
          (J.bufOff.vcw _ hbufW vc hvcV 24#u64 (by decide) (by decide)) ?_
        intro e
        have hfit_t := J.ent.heap.fits t .tcb htH; change t.val + 4096 ≤ 2 ^ 64 at hfit_t
        have h3672 : (3672#u64).val = 3672 := rfl
        have ev : (runVcpuA t).val = t.val + 3672 := by unfold runVcpuA; rw [wa_valm, h3672]; exact Nat.mod_eq_of_lt (by omega)
        have hbt := J.iplaced.e.bt _ hbufW t ht
        rw [e, ev] at hbt; omega
      rw [hbw]; exact ⟨h1, h2⟩
    have osk := osKeep_of_vcpuWrA J R6.vcOS R6.frOff hw
    have capE : ∀ y ∈ OS, capA st s2 y = capA st s y := fun y hy => by
      unfold capA; rw [(osk y hy).1, (osk y hy).2.1]
    have hDeadVcpu : ∀ v ∈ Z.V, DeadA st OS .vcpu s2 v → ∀ x, σ'.kheap (specPtr v) = some (.archObj (.vcpu x)) →
        x.vcpuTcb = none := fun v hv hd x hx => by
      have hd0 : DeadA st OS .vcpu s v := fun y hy hc => hd y hy (by rw [capE y hy]; exact hc)
      by_cases ev : v = vc
      · subst ev; simp [hσ'_def, Function.update, hne_spec.symm] at hx; subst hx
        exact J.deadExt.vcpu vc hvcV hd0 xv hkv
      · have hne_s1 : specPtr v ≠ specPtr t := fun e => by
          obtain ⟨_, _, -, arm, -, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
          have : v = t := specPtr_inj e
          have hv'H := arm.vh v hv; rw [this, htH] at hv'H; cases hv'H
        have hne_s2 : specPtr v ≠ specPtr vc := fun e => ev (specPtr_inj e)
        simp [hσ'_def, Function.update, hne_s1, hne_s2] at hx
        exact J.deadExt.vcpu v hv hd0 x hx
    have hDeadTvcpu : ∀ u ∈ Z.T, DeadA st OS .tcb s2 u → L.mem s2 (wa u 3664#u64) = 0#u64 := fun u hu hd => by
      have hd0 : DeadA st OS .tcb s u := fun y hy hc => hd y hy (by rw [capE y hy]; exact hc)
      have hal : Aligned (wa u 3664#u64) := al_tcb u hu 3664#u64 (by change 3664 < 4096; omega) (by change 3664 % 8 = 0; omega)
      rw [hmem_other _ hal (hdisj_tcb_vc u hu 3664#u64 (by change 3664 < 4096; omega))
        (hdisj_tcb_t u hu 3664#u64 (by change 3664 < 4096; omega) (Or.inr (by change 3664 ≠ 3672; omega)))]
      exact J.deadExt.tvcpu u hu hd0
    have hDeadVcRun : ∀ v ∈ Z.V, DeadA st OS .vcpu s2 v → L.mem s2 (wa v 24#u64) = 0#u64 := fun v hv hd => by
      by_cases ev : v = vc
      · subst ev; exact hmem_vc24
      · have hd0 : DeadA st OS .vcpu s v := fun y hy hc => hd y hy (by rw [capE y hy]; exact hc)
        have hal : Aligned (wa v 24#u64) := al_vc v hv 24#u64 (by change 24 < 4096; omega) (by change 24 % 8 = 0; omega)
        rw [hmem_other _ hal (hdisj_vc_vc v hv 24#u64 (by change 24 < 4096; omega) (Or.inl ev))
          (hdisj_vc_t v hv 24#u64 (by change 24 < 4096; omega))]
        exact J.deadExt.vcDeadRun v hv hd0
    have hZombNoVc : ZombieTcbNoVcpuA st OS s2 := fun y hy u num hz => by
      have hz0 : capA st s y = .Zombie u capability.ZOMBIE_TCB num := by rwa [capE y hy] at hz
      have huT : u ∈ Z.T := J.tcbs ▸ J.zombieTcb y hy u num hz0
      have hal : Aligned (wa u 3664#u64) := al_tcb u huT 3664#u64 (by change 3664 < 4096; omega) (by change 3664 % 8 = 0; omega)
      rw [hmem_other _ hal (hdisj_tcb_vc u huT 3664#u64 (by change 3664 < 4096; omega))
        (hdisj_tcb_t u huT 3664#u64 (by change 3664 < 4096; omega) (Or.inr (by change 3664 ≠ 3672; omega)))]
      exact J.zombieNoVcpu y hy u num hz0
    have hUtVs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s2 b = L.mem s b := by
      intro b hb
      have hno := utVs_off_vcpuNoFrA J b hb
      exact hmem_other b (J.vsOk.al b hb)
        (fun e => hno (Or.inl ⟨vc, hvcV, Or.inr (Or.inr e)⟩))
        (fun e => hno (Or.inr ⟨t, ht, 3672#u64, by change (3672 : Nat) % 8 = 0; omega, Or.inr (Or.inr rfl), e⟩))
    have J' := JStage3TA.of_vcpuStepA J R6 hw hHS J.j.1.ar hUtVs hVcCore hVcRun hRunVcpu
      hEpTcb hEpBuf hDeadVcpu hDeadTvcpu hDeadVcRun hZombNoVc
    have hSV' := SchedValidA.of_vcpuStepA hSV hHS
    have hSnap' := VcpuStateSnapA.of_vcpuStepA J R6.snap hw hHS (fun v hv => by
      rw [hmem_other _ (al_vc v hv 8#u64 (by change 8 < 4096; omega) (by change 8 % 8 = 0; omega))
        (hdisj_vc_vc v hv 8#u64 (by change 8 < 4096; omega) (Or.inr (by change (8 : Nat) ≠ 24; omega)))
        (hdisj_vc_t v hv 8#u64 (by change 8 < 4096; omega))]
      exact JStage3TA.ownLeA J R6.snap v hv)
    have hFrOff' : FrOff st Z.Cs OS (L.ksb s2) s2 := by
      rw [hw.1]
      intro u hu ptr sz r mp ept asid va hc bits hbits
      exact R6.frOff u hu ptr sz r mp ept asid va ((capE u hu).symm.trans hc) bits hbits
    have hFrTh' : FrThA st Z.th OS s2 := R6.frTh.keepA capE fun _ _ e => e
    have hUserFr' : UserFrSpecA st OS s2 σ' :=
      R6.userFr.keepA capE fun _ _ _ h => hHS.keepObj h (fun _ e => by cases e) (fun _ e => by cases e)
    have hR6' : VcpuRec6A st Z OS Bf s2 σ' := by
      refine ⟨hSnap', fun u hu => ?_, fun v hv => ?_, fun v hv hv0 => ?_, fun u hu hu0 => ?_,
        R6.vcOS, hFrOff', hUserFr', hFrTh', R6.bfSpec⟩
      · have hal3664 : Aligned (wa u 3664#u64) := al_tcb u hu 3664#u64 (by change 3664 < 4096; omega) (by change 3664 % 8 = 0; omega)
        have h3664 : L.mem s2 (wa u 3664#u64) = L.mem s (wa u 3664#u64) :=
          hmem_other _ hal3664 (hdisj_tcb_vc u hu 3664#u64 (by change 3664 < 4096; omega))
            (hdisj_tcb_t u hu 3664#u64 (by change 3664 < 4096; omega) (Or.inr (by change 3664 ≠ 3672; omega)))
        rw [h3664]; intro hne
        have hvV' : L.mem s (wa u 3664#u64) ∈ Z.V := (J.vcRun.tcb u hu).resolve_left hne
        have hal0 : Aligned (L.mem s (wa u 3664#u64)) := by
          have := al_vc _ hvV' 0#u64 (by change 0 < 4096; omega) (by change 0 % 8 = 0; omega); rwa [wa_zeroVcS] at this
        have h1 := hdisj_vc_vc _ hvV' 0#u64 (by change 0 < 4096; omega) (Or.inr (by change 0 ≠ 24; omega))
        have h2 := hdisj_vc_t _ hvV' 0#u64 (by change 0 < 4096; omega)
        rw [wa_zeroVcS] at h1 h2; rw [hmem_other _ hal0 h1 h2]
        exact R6.vcSym1 u hu hne
      · have hal24 : Aligned (wa v 24#u64) := al_vc v hv 24#u64 (by change 24 < 4096; omega) (by change 24 % 8 = 0; omega)
        by_cases ev : v = vc
        · subst ev; intro h; exact absurd hmem_vc24 h
        · have h24 : L.mem s2 (wa v 24#u64) = L.mem s (wa v 24#u64) :=
            hmem_other _ hal24 (hdisj_vc_vc v hv 24#u64 (by change 24 < 4096; omega) (Or.inl ev))
              (hdisj_vc_t v hv 24#u64 (by change 24 < 4096; omega))
          rw [h24]; intro hne
          have huT : L.mem s (wa v 24#u64) ∈ Z.T := (J.vcRun.vcpu v hv).resolve_left hne
          have hne_ut : L.mem s (wa v 24#u64) ≠ t := fun e => by
            have := R6.vcSym2 v hv hne; rw [e] at this; exact ev this.symm
          have hal_rv : Aligned (runVcpuA (L.mem s (wa v 24#u64))) := al_tcb _ huT 3672#u64 (by change 3672 < 4096; omega) (by change 3672 % 8 = 0; omega)
          rw [hmem_other _ hal_rv (hdisj_tcb_vc _ huT 3672#u64 (by change 3672 < 4096; omega))
            (hdisj_tcb_t _ huT 3672#u64 (by change 3672 < 4096; omega) (Or.inl hne_ut))]
          exact R6.vcSym2 v hv hne
      · have hal0 : Aligned v := by have := al_vc v hv 0#u64 (by change 0 < 4096; omega) (by change 0 % 8 = 0; omega); rwa [wa_zeroVcS] at this
        have h1 := hdisj_vc_vc v hv 0#u64 (by change 0 < 4096; omega) (Or.inr (by change 0 ≠ 24; omega))
        have h2 := hdisj_vc_t v hv 0#u64 (by change 0 < 4096; omega)
        rw [wa_zeroVcS] at h1 h2
        rw [hmem_other v hal0 h1 h2] at hv0 ⊢
        have huT : L.mem s v ∈ Z.T := (J.vcRun.vtcb v hv).resolve_left hv0
        have hal3664 : Aligned (wa (L.mem s v) 3664#u64) := al_tcb _ huT 3664#u64 (by change 3664 < 4096; omega) (by change 3664 % 8 = 0; omega)
        rw [hmem_other _ hal3664 (hdisj_tcb_vc _ huT 3664#u64 (by change 3664 < 4096; omega))
          (hdisj_tcb_t _ huT 3664#u64 (by change 3664 < 4096; omega) (Or.inr (by change 3664 ≠ 3672; omega)))]
        exact R6.vcBack v hv hv0
      · by_cases eu : u = t
        · subst eu; exact absurd hmem_rt hu0
        · have hal_rv : Aligned (runVcpuA u) := al_tcb u hu 3672#u64 (by change 3672 < 4096; omega) (by change 3672 % 8 = 0; omega)
          rw [hmem_other _ hal_rv (hdisj_tcb_vc u hu 3672#u64 (by change 3672 < 4096; omega))
            (hdisj_tcb_t u hu 3672#u64 (by change 3672 < 4096; omega) (Or.inl eu))] at hu0 ⊢
          have hvV' : L.mem s (runVcpuA u) ∈ Z.V := (J.vcRun.run u hu).resolve_left hu0
          have hne_v : L.mem s (runVcpuA u) ≠ vc := fun e => by
            have := R6.runBack u hu hu0; rw [e, hrc_eq] at this; exact eu this.symm
          have hal24 : Aligned (wa (L.mem s (runVcpuA u)) 24#u64) := al_vc _ hvV' 24#u64 (by change 24 < 4096; omega) (by change 24 % 8 = 0; omega)
          rw [hmem_other _ hal24 (hdisj_vc_vc _ hvV' 24#u64 (by change 24 < 4096; omega) (Or.inl hne_v))
            (hdisj_vc_t _ hvV' 24#u64 (by change 24 < 4096; omega))]
          exact R6.runBack u hu hu0
    exact ⟨σ', True.intro, hspec, J', hSV', hR6', hCl, rfl, rfl, hmem_rt, fun _ => hmem_vc24,
      hw.1, hw.2.1, osk, hw, hHS, FrKeepA.kerA J osk rfl fun b al nv nt =>
        hmem_other b al (fun e => nv ⟨vc, hvcV, 24#u64, by decide, by decide, e⟩) (nt t ht 3672#u64 (by decide))⟩

end steps
end
end Fl4ProofsA64.P3.Vcpu
