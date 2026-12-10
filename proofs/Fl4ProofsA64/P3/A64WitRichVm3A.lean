/-
P3 (aarch64, A64 P6 guest-A, Wave-11 slot 3, E4/E11 stage 3): **the root-as-guest record at `w1r`: unbind, then `vcpu_enter_run_vm`.**

From the post-`schedule` rich state `richWS c0 …` (`rich_J`: `JSyscallA` with the root TCB current and bound to `vb`):
`rwvm2_unbind_stage3A` (`P3/A64WitRichVm2A`) clears `root ↔ vb` (the store is `rwvmUbS`, the spec state `rwvm2S`), whose
word-level facts (`P3/A64WitRichVm1A`) discharge `vcpu_enter_run_vm_stage3A`'s premises; its result is the record `J` at the
guest-run state (root `TS_RUNNING_VM`, `RUN_VCPU = vb`, `vb.RUN_CALLER = root`). The model arch `AR1` keeps the clock
(`set_stage2_root_both`), so `WClock'` carries.

Hypotheses: `OpaqueWA`-premises of `rich_J` (`hsl`, `hr`), the arch clock `WClock'` at the entry. Named premises: [P] `OpaqueWA`.
New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitRichVm2A
import Fl4ProofsA64.P3.A64WitRichE10A
import Fl4ProofsA64.P3.A64WitVmHypsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit.RP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add
variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}
local notation "S1" => richS KB IB 1 r now mt sl uw
local notation "S2" => richWS c0 1 r now mt sl uw
local notation "σ2" => richWSA c0 KB IB 1 now mt sl uw

theorem rwvm3_sp_vr_ne : specPtr (bwv VRn) ≠ specPtr (bwv VBn) := sp_vr_ne_vb

/-- The post-`schedule` spec heap at the root and at `vb`. -/
theorem rwvm3_hkt0 : (σ2).kheap (specPtr (bwv RTb)) = some (.tcb (witTcbRA c0)) := by
  have : (σ2).kheap = Function.update (richKA KB IB 1 now mt sl) (specPtr (bwv RTb)) (some (.tcb (witTcbRA c0))) := rfl
  rw [this]; simp

theorem rwvm3_hkv0 : (σ2).kheap (specPtr (bwv VBn)) = some (.archObj (.vcpu vcpuBA)) := by
  have : (σ2).kheap = Function.update (richKA KB IB 1 now mt sl) (specPtr (bwv RTb)) (some (.tcb (witTcbRA c0))) := rfl
  rw [this, Function.update_apply, if_neg sp_vb_ne_rt]
  unfold richKA
  simp [sp_tv_ne_vb, rwvm3_sp_vr_ne, Ne.symm sp_tv_ne_vb, Ne.symm rwvm3_sp_vr_ne]

/-- The root's TCB links at the post-`schedule` store: bound to `vb`, and `vb`'s `TCB` word is the root. -/
theorem rwvm3_hbind : bL.mem S2 (wa (bwv RTb) 3664#u64) = bwv VBn := by
  have v : (wa (bwv RTb) 3664#u64).val = RTb + 3664 := rwvm_rtv rfl (by omega)
  have e1 : bL.mem S2 (wa (bwv RTb) 3664#u64) = bL.mem S1 (wa (bwv RTb) 3664#u64) :=
    ks_keep (Or.inr (Or.inr (by rw [v]; omega)))
  rw [e1, richMem (by show (wa (bwv RTb) 3664#u64).val % 8 = 0; rw [v])]
  exact richFM_rt (by norm_num) v

theorem rwvm3_hback : bL.mem S2 (bwv VBn) = bwv RTb := by
  have e1 : bL.mem S2 (bwv VBn) = bL.mem S1 (bwv VBn) :=
    ks_keep (Or.inr (Or.inr (by rw [vVB]; omega)))
  rw [e1, richMem (by show (bwv VBn).val % 8 = 0; rw [vVB])]
  exact (richFM_vb (nc := 1) (by norm_num) (o := 0) (by norm_num) (by rw [vVB])).trans (by simp [vbW])

end

end Fl4ProofsA64.P3.Wit.RP

namespace Fl4ProofsA64.P3.Wit.RE
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Wit.RP Fl4ProofsA64.P3.Vcpu

noncomputable section
open Classical

open Fl4ProofsA64.P3.Wit2 (WA AR1 WClock OpaqueWA)

set_option quotPrecheck false
local notation "wa" => core.num.U64.wrapping_add
variable {c0 : WitMsg} {r mt sl : U64} {uw : U64 → U64}
local notation "S2" => richWS c0 1 r wNow mt sl uw
local notation "σ2" => richWSA c0 KB IB 1 wNow mt sl uw
local notation "IA" => (IB : U64).val
local notation "IE" => (IB : U64).val + 1 * 8192
local notation "κr" => w1SchedScCoreA IB
local notation "Mr" => richMA IB 1
local notation "ipa" => Wit2.ar1_plat.ipa
local notation "ZW" => richWZA KB IB 1
local notation "HK" => KtH (richH KB IB 1) {bwv KTb}
local notation "OSr" => richOS KB IB 1
local notation "ACr" => (richH KB IB 1).scs

/-- The model arch keeps the Stage-2 root step's memory and `WClock'` (`set_stage2_root_both`). -/
theorem rwvm3_s2root {S : Type} {st : machine.Store S} [LawfulStore st] :
    VcpuStage2RootA st AR1 (fun (_ : WA) (_ : HwRootA) => True) where
  set_stage2_root s a h t _ :=
    WP.spec_mono (Wit3.set_stage2_root_both Wit3.ar1_keepPi Wit2.ar1_total s a t) fun r e => ⟨e.1, trivial⟩

end

end Fl4ProofsA64.P3.Wit.RE

/-! ## The spec step of `vcpu_enter_run_vm`, evaluated (generic over the record) -/

namespace Fl4ProofsA64.P3
open fl4_core_a64

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Vcpu

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **The spec state after `vcpu_enter_run_vm`**: `vb` runs for the caller, the caller is `runningVM` with `RUN_VCPU = vb`. -/
def rwvm3S10 (σ : Fl4SpecA64.State Unit) (vc ct : U64) (x0 : Fl4SpecA64.Tcb) (v0 : Fl4SpecA64.Vcpu) (a0 a2 : U64) :
    Fl4SpecA64.State Unit :=
  updKSc (updKSc σ (specPtr vc) (.archObj (.vcpu { v0 with vcpuExt := { v0.vcpuExt with
    runCaller := some (specPtr ct), runOffset := a0.bv, runOutMask := a2.bv } })))
    (specPtr ct) (.tcb { x0 with tcbState := .ext .runningVM, tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } })

section eval

variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
  {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 800000 in
theorem rwvm3_spec_eval {ar : machine.Arch A} {nA : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    {ct vc a0 a2 : U64} (hct : ct ∈ Z.T)
    {v0 : Fl4SpecA64.Vcpu} {x0 : Fl4SpecA64.Tcb}
    (hkv0 : σ.kheap (specPtr vc) = some (.archObj (.vcpu v0)))
    (hkt0 : σ.kheap (specPtr ct) = some (.tcb x0))
    (hsc : L.mem s (scA ct) ≠ 0#u64) (hrm : L.rmax s (L.mem s (scA ct)) ≠ 0#u64)
    (hNotRel : specPtr ct ∉ σ.releaseQueue) :
    (do fl4VcpuExtUpdate (Z := Unit) (specPtr vc) fun e =>
          { e with runCaller := some (specPtr ct), runOffset := a0.bv, runOutMask := a2.bv }
        setRunVcpu (specPtr ct) (some (specPtr vc))
        setThreadState (specPtr ct) (.ext .runningVM)) σ = ({((), rwvm3S10 σ vc ct x0 v0 a0 a2)}, False) := by
  have hne_vc_ct : specPtr vc ≠ specPtr ct := fun e => by rw [e, hkt0] at hkv0; cases hkv0
  have hscC : L.mem s (scA ct) ∈ Z.C := J.j.1.rest.scMem ct hct hsc
  set v1 : Fl4SpecA64.Vcpu := { v0 with vcpuExt := { v0.vcpuExt with
    runCaller := some (specPtr ct), runOffset := a0.bv, runOutMask := a2.bv } }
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
      ({((), rwvm3S10 σ vc ct x0 v0 a0 a2)}, False) := by
    have hst_eq : stUpdA (updKSc (updKSc σ (specPtr vc) (.archObj (.vcpu v1))) (specPtr ct) (.tcb { x0 with tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } }))
        (specPtr ct) { x0 with tcbExt := { x0.tcbExt with tcbRunVcpu := some (specPtr vc) } } (.ext .runningVM) = rwvm3S10 σ vc ct x0 v0 a0 a2 := by
      unfold stUpdA setObjA rwvm3S10; exact updKSc_updKSc _ _ _ _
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

end eval

end

end Fl4ProofsA64.P3

/-! ## The guest-run record at `w1r` -/

namespace Fl4ProofsA64.P3.Wit.RE
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Wit.RP Fl4ProofsA64.P3.Vcpu

noncomputable section
open Classical

open Fl4ProofsA64.P3.Wit2 (WA AR1 WClock OpaqueWA)

set_option quotPrecheck false
local notation "wa" => core.num.U64.wrapping_add
variable {c0 : WitMsg} {r mt sl : U64} {uw : U64 → U64}
local notation "S2" => richWS c0 1 r wNow mt sl uw
local notation "σ2" => richWSA c0 KB IB 1 wNow mt sl uw
local notation "IA" => (IB : U64).val
local notation "IE" => (IB : U64).val + 1 * 8192
local notation "κr" => w1SchedScCoreA IB
local notation "Mr" => richMA IB 1
local notation "ipa" => Wit2.ar1_plat.ipa
local notation "ZW" => richWZA KB IB 1
local notation "HK" => KtH (richH KB IB 1) {bwv KTb}
local notation "OSr" => richOS KB IB 1
local notation "ACr" => (richH KB IB 1).scs

/-- **`vcpu_enter_run_vm`'s program keeps `WClock'`** (`set_stage2_root_both`; the other steps do not touch the arch). -/
theorem rwvm3_prog_clock {ms : Fl4SpecA64.MachineState} (s : BS) (a : WA) (vc ct v_tcb a0 a2 : U64) (h : Wit3.WClock' a ms) :
    (do
      let i22 ← lift (wa vc vcpu.RUN_CALLER)
      let s5 ← bst.write s i22 ct
      let i23 ← lift (wa vc vcpu.RUN_OFFSET)
      let s6 ← bst.write s5 i23 a0
      let i24 ← lift (wa vc vcpu.RUN_OUT_MASK)
      let s7 ← bst.write s6 i24 a2
      let i25 ← layout.tcb.RUN_VCPU
      let i26 ← lift (wa ct i25)
      let s8 ← bst.write s7 i26 vc
      let (s9, a4) ← vspace.set_stage2_root bst AR1 s8 a v_tcb
      let s10 ← sched.set_thread_state bst s9 ct sched.TS_RUNNING_VM
      ok (s10, a4)) ⦃ res => Wit3.WClock' res.2 ms ⦄ := by
  have hrc_off : vcpu.RUN_CALLER = 24#u64 := by unfold vcpu.RUN_CALLER; rfl
  have hro_off : vcpu.RUN_OFFSET = 32#u64 := by unfold vcpu.RUN_OFFSET; rfl
  have hrm_off : vcpu.RUN_OUT_MASK = 40#u64 := by unfold vcpu.RUN_OUT_MASK; rfl
  have hrv_off : layout.tcb.RUN_VCPU = ok 3672#u64 := layout_tcb_run_vcpu_eqA
  rw [hrc_off, hro_off, hrm_off, hrv_off]
  simp only [bind_ok, show ∀ x : U64, lift x = ok x from fun _ => rfl, bL.write_eq]
  refine WP.spec_bind (Wit3.set_stage2_root_both Wit3.ar1_keepPi Wit2.ar1_total _ a v_tcb) (fun r hr => ?_)
  obtain ⟨s9, a4⟩ := r
  refine WP.spec_bind (Fl4ProofsA64.P0.sched.set_thread_state.p0 bst s9 ct sched.TS_RUNNING_VM bstTotal)
    (fun s10 _ => (WP.spec_ok _).2 ?_)
  exact ⟨by rw [show a4.ms = a.ms from hr.2]; exact h.1, by rw [show a4.ms = a.ms from hr.2]; exact h.2⟩

/-- **E4/E11 stage 3: the root as a guest at `w1r`.** From `rich_J` (root current, bound to `vb`), unbind `root ↔ vb`
(`rwvm2_unbind_stage3A`) and enter the run (`vcpu_enter_run_vm_stage3A`): the record `JStage3A` at the guest-run state, whose
spec state is `rwvm3S10` (caller `TS_RUNNING_VM` with `RUN_VCPU = vb`, `vb.RUN_CALLER = root`), with the arch clock kept. -/
theorem rwvm3_enter (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : Wit3.WClock' a (σ2).machineState) (a0 a2 : U64) (ha2 : a2.bv &&& ~~~Fl4SpecA64.smAll = 0) :
    ∃ (s' : BS) (a' : WA),
      JStage3A bst (fun _ _ => True) ZW HK OSr w1U ACr w1Pp richTbS richLvS IA IE ∅ ∅ ∅ w1BfA (fun _ => []) κr
        Fl4SpecA64.fl4A64Platform.numNodes (J5A bst) (J7A bst (J7R2A bst AR1 ipa)) s' a'
        (rwvm3S10 (rwvm2S (σ2) (witTcbRA c0) vcpuBA) (bwv VBn) (bwv RTb)
          { witTcbRA c0 with tcbArch := { (witTcbRA c0).tcbArch with tcbVcpu := none } }
          { vcpuBA with vcpuTcb := none } a0 a2) Mr ∧
      Wit3.WClock' a' (σ2).machineState := by
  have J0 := rich_J (c0 := c0) (mt := mt) (uw := uw) O hsl hr a
  have hNoSw := J0.noSwitch
  have hct : bwv RTb ∈ (ZW).T := rtMem1
  have hvc : bwv VBn ∈ (ZW).V := Or.inl rfl
  obtain ⟨J1, hNoSw1⟩ := rwvm2_unbind_stage3A J0.toJStage3EntryA.toJStage3A hNoSw J0.sact hct hvc
    rwvm3_hbind rwvm3_hback rwvm3_hkt0 rwvm3_hkv0
  have J1' : JStage3A bst (fun _ _ => True) ZW HK OSr w1U ACr w1Pp richTbS richLvS IA IE ∅ ∅ ∅ w1BfA (fun _ => []) κr
      Fl4SpecA64.fl4A64Platform.numNodes (J5A bst) (J7A bst (J7R2A bst AR1 ipa)) (rwvmUbS S2) a
      (rwvm2S (σ2) (witTcbRA c0) vcpuBA) Mr := J1
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits7, KLv, W1⟩ := J7A.unp J1'.j7
  have hVcP := J1'.vcPlacedA W1
  have hkv0 := rwvm2_hkv0 (σ2) (witTcbRA c0) vcpuBA
  have hkt0 := rwvm2_hkt0 (σ2) (witTcbRA c0) vcpuBA
  have e_rc0 := rwvm_hrc0 (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have e_tv0 := rwvm_htv0 (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have e_rv0 := rwvm_hrv0 (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have e_sc := rwvm_hsc (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have e_rm := rwvm_hrm (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have e_iq := rwvm_hiq (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have e_nr := rwvm_hNotRel (c0 := c0) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have e_live := rwvm2_hvc_live (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have hP := vcpu_enter_run_vm_stage3A (nA := ipa) (ar := AR1) J1' hNoSw1 J1'.vcpuRec6A rwvm3_s2root hVcP
    (vc := bwv VBn) (ct := bwv RTb) (v_tcb := bwv RTb) (a0 := a0) (a2 := a2) hvc hct hct
    e_rc0 e_tv0 e_rv0 ha2 e_live e_sc e_rm e_iq e_nr hkv0 hkt0 (rwvm2_hrun0 (c0 := c0))
  have hclk := rwvm3_prog_clock (ms := (σ2).machineState) (rwvmUbS S2) a (bwv VBn) (bwv RTb) (bwv RTb) a0 a2 ha
  obtain ⟨⟨s10, a4⟩, hprog, σ', hsp, -, J2, -, -⟩ := spec_ex_fd hP
  have heval := rwvm3_spec_eval J1' hct hkv0 hkt0 e_sc e_rm e_nr (a0 := a0) (a2 := a2)
  have hσ : σ' = rwvm3S10 (rwvm2S (σ2) (witTcbRA c0) vcpuBA) (bwv VBn) (bwv RTb)
      { witTcbRA c0 with tcbArch := { (witTcbRA c0).tcbArch with tcbVcpu := none } }
      { vcpuBA with vcpuTcb := none } a0 a2 := by
    have := hsp.symm.trans heval
    exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.mp (Prod.mk.inj this).1)).2
  rw [hprog] at hclk
  exact ⟨s10, a4, hσ ▸ J2, (WP.spec_ok ((s10, a4) : BS × WA)).1 hclk⟩

end

end Fl4ProofsA64.P3.Wit.RE
