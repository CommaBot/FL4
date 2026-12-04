/-
P3 (AArch64, delete hooks W4, SC finaliser): **`remote_tcb_stall` of a bound thread of this core stalls nothing, with
or without a bound VCPU** (AArch64's stall also looks at a bound VCPU's `RUN_CALLER`), and `unbind_all_tcbs` with
that hypothesis.

* `stall_localA`: the thread, and a bound VCPU's run caller, are on this core.
* `JStage3TA.stall_singleA`: at one core ([S] `h1`) the record gives it for every TCB (`vcRun`, `onCore_single`).
* `sc_unbind_all_tcbs_stA`: `P3/ScUnbAllA`'s `sc_unbind_all_tcbs_localA` with the stall as a hypothesis.

Premises: [P] `hCs`; [S] `h1`. New module.
-/
import Fl4ProofsA64.P3.ScUnbAllA
import Fl4ProofsA64.P3.DelNtfnRecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **The stall of a thread of this core stalls nothing** (module docstring). -/
theorem stall_localA (a : A) {s : S} {t : U64} (hT : TcbAddr t) (haff : L.mem s (affA t) = L.cpu s)
    (hrun : ∀ v, L.mem s (wa t 3664#u64) = v → v ≠ 0#u64 →
      L.mem s (wa v 24#u64) = 0#u64 ∨ L.mem s (affA (L.mem s (wa v 24#u64))) = L.cpu s) :
    smp.remote_tcb_stall st ar s a t = ok (s, a) := by
  have e1 : obj.Tcb.affinity st t s = ok (L.cpu s) := by
    rw [eq_of_spec_fd (obj.Tcb.affinity.spec (L := L) s t), haff]
  have eb : vcpu.bound st s t = ok (L.mem s (wa t 3664#u64)) := by
    unfold vcpu.bound
    rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec]
    simp only [bind_ok, lift, L.read_eq]
  have eR : vcpu.RUN_CALLER = 24#u64 := by unfold vcpu.RUN_CALLER; rfl
  unfold smp.remote_tcb_stall
  rw [e1, bind_ok, L.cur_cpu_eq s, bind_ok]
  rw [if_neg (by simp)]
  simp only [bind_ok, uncurry_apply_pair]
  rw [eb, bind_ok]
  by_cases hv : L.mem s (wa t 3664#u64) = 0#u64
  · rw [if_neg (by simp [hv])]
  rw [if_pos (by simpa using hv), eR]
  simp only [lift, bind_ok, L.read_eq]
  by_cases hc : L.mem s (wa (L.mem s (wa t 3664#u64)) 24#u64) = 0#u64
  · rw [if_neg (by simp [hc])]
  rw [if_pos (by simpa using hc)]
  have haff2 := (hrun _ rfl hv).resolve_left hc
  rw [eq_of_spec_fd (obj.Tcb.affinity.spec (L := L) s _), bind_ok, haff2, L.cur_cpu_eq s, bind_ok,
    if_neg (by simp)]

/-- **At one core the record gives the stall for every TCB** (module docstring). -/
theorem JStage3TA.stall_singleA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S} [J7PpA st J7] {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) {t : U64} (ht : t ∈ Z.T) :
    smp.remote_tcb_stall st ar s a t = ok (s, a) := by
  refine stall_localA a (J.sr.core.tcbs t ht) (J.onCore_single hCs h1 ht) fun v ev hv => ?_
  have vV : v ∈ Z.V := by
    rcases J.vcRun.tcb t ht with h | h
    · exact absurd (ev ▸ h) hv
    · exact ev ▸ h
  rcases J.vcRun.vcpu v vV with h | h
  · exact Or.inl h
  · exact Or.inr (J.onCore_single hCs h1 h)

/-- **`unbind_all_tcbs`** for a non-idle SC whose bound thread's stall does nothing (`P3/ScUnbAllA`). -/
theorem sc_unbind_all_tcbs_stA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) (a : A)
    {sc : U64} (hsc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hni : scNameA m sc ≠ Fl4SpecA64.idleScPtr)
    (hbind : ∀ t, L.mem s (scTcbA sc) = t → t ≠ 0#u64 →
      t ∈ Z.T ∧ L.mem s (scA t) = sc ∧ L.mem s (affA t) = L.cpu s ∧
        smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    schedcontext.unbind_all_tcbs st ar s a sc ⦃ r => r.2 = a ∧ ∃ σ' Q' R',
      Fl4SpecA64.schedContextUnbindAllTcbs (Z := Unit) (scNameA m sc) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with Q := Q', R := R' } m κ r.1 σ' ∧ MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
  obtain ⟨xs, ns, hk, hx⟩ := H.scr.sc sc hsc
  obtain ⟨t, et⟩ : ∃ t, L.mem s (scTcbA sc) = t := ⟨_, rfl⟩
  have hxT : xs.scTcb = optRefS t := by
    rw [← et, scTcbA_eqSc]
    exact hx.tcb
  unfold schedcontext.unbind_all_tcbs
  refine WP.spec_bind (obj.Sc.tcb.spec s sc) ?_
  rintro i rfl
  rw [et]
  by_cases ht0 : t = 0#u64
  · rw [if_neg (by simp [ht0]), WP.spec_ok]
    refine ⟨rfl, σ, Z.Q, Z.R, ?_, H, MFrA.refl Z m s σ⟩
    exact schedContextUnbindAllTcbs_noneA hk (by rw [hxT, ht0, optRefS_zero])
  · rw [if_pos (by simpa using ht0)]
    obtain ⟨ht, hts, hon, hstall⟩ := hbind t et ht0
    rw [hstall, bind_ok]
    refine WP.spec_bind (sc_unbind_tcb_localA H hst hsc hsc0 ht et hts hon) ?_
    rintro s' ⟨σ', Q', R', hu, H', F⟩
    rw [WP.spec_ok]
    refine ⟨rfl, σ', Q', R', ?_, H', F⟩
    unfold Fl4SpecA64.schedContextUnbindAllTcbs
    rw [nd_bind_oneSc (getSchedContext_eqA hk), hxT, optRefS_ne ht0]
    unfold Fl4Spec.NonDet.when
    rw [if_pos ⟨by simp, hni⟩]
    exact hu

end

end

end Fl4ProofsA64.P3
