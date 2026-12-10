/-
P1 (aarch64, A64-P1 Wave-31 slot 4): **the `SysVMEnter` entry ends with `S1aChainD`, `SchedAct`, `CurRun` and [J] `RunVcpuInv`**.

`SysVMEnter` (`i64::MIN`) is out of the API range, so it enters through `handle_unknown_syscall`. On A64 `vcpu.enter` is the identity
(`fl4-core/src/arch/aarch64/vcpu.rs`: guests run via `ARMVCPURun`), so no `TS_RUNNING_VM` thread and no `RUN_VCPU` word appears here:
the arm with virtualization and a bound VCPU is `budget_ok.keep`, then `finish.entD` / `finish.chainKD`; the two other arms are
`unknown_syscall_fault.chainKD` / `.curRun`.

* **`syscall.handle_unknown_syscall.vm`**: the handler (`fast = false`) from a chain state with `DelIn`, the kernel base kept.
* **`syscall.syscall.vm.entD`**: the entry: `S1aStepEnt ∧ SchedAct ∧ CurRun ∧ RunVcpuInv` and the exit `S1aChainD`.

**Premises**: [P] `P0.ArchTotal`; [J] `RunVcpuInv`; at the start `CurRun` and a caller not in `TS_RUNNING_VM` (the fault arm); the per-run
fact `UnkPreV` (`S1aEntrySysUnkVA`; witnessed at the concrete state `S2` in `S1aActVmWit`). No `[S]`. Not covered: `ARMVCPURun`. New file only.
-/
import Fl4ProofsA64.P1.S1aActUnkX
import Fl4ProofsA64.P1.S1aActFinD
import Fl4ProofsA64.P1.S1aEntrySysUnkVA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

set_option maxHeartbeats 16000000 in
/-- **`handle_unknown_syscall` (`fast = false`) on `SysVMEnter`** (module docstring). -/
theorem syscall.handle_unknown_syscall.vm (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hC : CurRun st s)
    (hRV : RunVcpuInv st H.tcbs s) (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hpre : UnkPreV st ar H Ac Cs OS extra slot fl4_abi.syscall.SysVMEnter s a) :
    syscall.handle_unknown_syscall st ar s a fl4_abi.syscall.SysVMEnter false ⦃ _ s' _ =>
      (∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ∧
        L.ksb s' = L.ksb s) ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  obtain ⟨nPC, nDS, nTLS, nNT⟩ := vm_ne
  have B := D.ch.blk
  have eP : fl4_abi.config.PRINTING = true := by simp [fl4_abi.config.PRINTING]
  have eD : fl4_abi.config.DEBUG_BUILD = true := by simp [fl4_abi.config.DEBUG_BUILD]
  have eT : fl4_abi.config.SET_TLS_BASE_SELF = true := by simp [fl4_abi.config.SET_TLS_BASE_SELF]
  have fault : ∀ (a1 : A) (i : U64), i = IScalar.hcast .U64 fl4_abi.syscall.SysVMEnter →
      UnkFaultFact st ar H Ac Cs OS extra slot fl4_abi.syscall.SysVMEnter s a1 →
      syscall.unknown_syscall_fault st ar s a1 i false ⦃ _ s' _ =>
        (∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ∧
          L.ksb s' = L.ksb s) ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
    intro a1 i ei hf
    subst ei
    refine WP.spec_mono (WP.spec_and (syscall.unknown_syscall_fault.chainKD hA a1 _ D hf)
      (syscall.unknown_syscall_fault.curRun hA a1 _ D hC nvm (WP.spec_mono hf fun r h => by
        obtain ⟨s2, a2⟩ := r
        simp only [WP.uncurry'_pair] at h ⊢
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩))) fun r h => ?_
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    exact h
  unfold syscall.handle_unknown_syscall
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  simp only [eP, eD, eT, ↓reduceIte]
  rw [if_neg nPC, if_neg nDS]
  refine WP.spec_bind (WP.spec_and (syscall.debug_syscall.chainDK hA a _ nNT D Pz)
    (syscall.debug_syscall.keep hA a _ nNT B)) ?_
  rintro ⟨b, s1, a1⟩ ⟨⟨hT, hF⟩, c1, rv1⟩
  cases b
  swap
  · obtain ⟨Ub', hs, D', k⟩ := hT rfl
    exact (WP.spec_ok _).2 ⟨⟨Ac, Ub', hs, D', k⟩, SchedAct.ofCurKeep (SchedAct.ofCurRun hC) c1, hC.of_keep c1, rv1 hRV⟩
  obtain ⟨e1, e2⟩ := hF rfl
  subst e1 e2
  simp only [if_neg nTLS]
  refine WP.spec_bind hpre ?_
  intro i ⟨hv1, hv0⟩
  by_cases hi : (i != 0#u64) = true
  · rw [if_pos hi]
    refine WP.spec_bind (hv1 hi) ?_
    intro i1 ⟨hb1, hb0⟩
    by_cases hb : (i1 != 0#u64) = true
    · rw [if_pos hb]
      refine WP.spec_bind (syscall.budget_ok.keep hA a1 D (hb1 hb)) ?_
      rintro ⟨b', s2, a2⟩ ⟨-, ⟨Ub2, hs2, D2, k2⟩, c, hRV2⟩
      simp only [vcpu.enter, ite_self]
      refine WP.spec_bind (Pₘ := fun r : S × A => r.1 = s2 ∧ r.2 = a2) ((WP.spec_ok _).2 ⟨rfl, rfl⟩) ?_
      rintro ⟨s3, a3⟩ ⟨e3, e4⟩
      obtain rfl : s3 = s2 := e3
      obtain rfl : a3 = a2 := e4
      refine WP.spec_bind (WP.spec_and (syscall.finish.entD hA _ D2 hRV2 (SchedAct.ofCurKeep (SchedAct.ofCurRun hC) c))
        (syscall.finish.chainKD hA _ D2 hRV2)) ?_
      rintro ⟨s4, a4⟩ h
      simp only [WP.uncurry'_pair] at h
      obtain ⟨⟨-, hsa, hcr, hrv⟩, Ac', Ub', hs, c4, k⟩ := h
      exact (WP.spec_ok _).2 ⟨⟨Ac', Ub', fun x hx => hs2 (hs hx), c4, k.trans k2⟩, hsa, hcr, hrv⟩
    · rw [if_neg hb]
      have hb0' : i1 = 0#u64 := UScalar.eq_of_val_eq (by simpa using hb)
      simp only [lift, bind_ok]
      exact fault _ _ rfl (hb0 hb0')
  · rw [if_neg hi]
    have hi0 : i = 0#u64 := UScalar.eq_of_val_eq (by simpa using hi)
    simp only [lift, bind_ok]
    exact fault _ _ rfl (hv0 hi0)

set_option maxHeartbeats 16000000 in
/-- **The `SysVMEnter` entry** (module docstring): `S1aStepEnt`, `SchedAct`, `CurRun`, [J] `RunVcpuInv` and the exit `S1aChainD`. -/
theorem syscall.syscall.vm.entD (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hC : CurRun st s)
    (hRV : RunVcpuInv st H.tcbs s) (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          UnkPreV st ar H Ac Cs OS extra slot fl4_abi.syscall.SysVMEnter s1 a ⦄ ⦄ ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysVMEnter false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  have B := D.ch.blk
  have hlt : fl4_abi.syscall.SysVMEnter < fl4_abi.syscall.SYSCALL_MIN := by
    simp only [fl4_abi.syscall.SysVMEnter, fl4_abi.syscall.SYSCALL_MIN]
    decide
  unfold syscall.syscall
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  refine WP.spec_bind hpre ?_
  intro next hn
  simp only [lift, bind_ok]
  refine WP.spec_bind (WP.spec_and (syscall.fault_ip_set.chainDK _ D Pz hn)
    (curreg_set.keep layout.reg.FAULT_IP _ (by simp [layout.reg.FAULT_IP]) B)) ?_
  rintro s1 ⟨⟨⟨Ub1, hs1, D1, k1⟩, Pz1, h1⟩, c1, rv1⟩
  refine WP.spec_bind h1 ?_
  intro f ⟨hf0, hrest⟩
  simp only [hf0, bne_self_eq_false, hlt, ite_true]
  refine WP.spec_mono (syscall.handle_unknown_syscall.vm hA a D1 Pz1 (hC.of_keep c1) (rv1 hRV) (c1.nvm nvm) hrest)
    fun r h => ?_
  obtain ⟨b, s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨⟨Ac', Ub', hs, c, k⟩, hsa, hcr, hrv⟩ := h
  have se : S1aStepEnt st H Cs OS U ia ie s' := S1aStepEnt.ofChain c.ch hU (k.trans k1)
  have hch : ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' :=
    ⟨Ac', Ub', fun x hx => hs1 (hs hx), c⟩
  exact ⟨se, hsa, hcr, hrv, hch⟩

end Fl4ProofsA64.P1.W7.R.ST
