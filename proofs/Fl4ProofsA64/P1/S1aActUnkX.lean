import Fl4ProofsA64.P1.S1aActFaultX
import Fl4ProofsA64.P1.S1aActYield
import Fl4ProofsA64.P1.S1aActRv
import Fl4ProofsA64.P1.S1aEntrySysUnkA
import Fl4ProofsA64.P1.S1aEntryRpWVG

/-!
P1 (aarch64, A64-P1 Wave-30 slot 3): **`SchedAct` and `CurRun` through the out-of-range `syscall`** (`syscall.syscall.unk.entCA`).

Every arm of `handle_unknown_syscall` but the faulting ones writes only registers of the current thread, so `SchedAct` and `CurRun` follow from
`CurKeep` (the seven words `CurRun` reads); the faulting arms (`SetTLSBase`'s `finish`, `unknown_syscall_fault`) go through `finish.schedAct`, and
`unknown_syscall_fault` through `faults.handle_fault.schedActX` (S1aActFaultX):

* **`curreg_set.keep`**, **`syscall.budget_ok.keep`** (`update_timestamp`'s footprint, `CurKeep.ofPP`), **`syscall.debug_syscall.keep`**;
* **`syscall.set_tls_base_self.curRun`**, **`syscall.unknown_syscall_fault.curRun`**, **`syscall.handle_unknown_syscall.curRun`**: post
  `SchedAct ∧ CurRun`, from the chain state and `CurRun` at the start and `UnkPre` (the existing per-run premise);
* **`syscall.syscall.unk.entCA`**: `unk.ent`'s `S1aStepEnt` with `SchedAct ∧ CurRun` at the exit.

Not covered: `RunVcpuInv` at the exit. Named premises: those of `syscall.syscall.unk.ent` (`UnkPre`, [S] `hksb`) and `CurRun` at the start; no new one.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

/-- `CurRun` gives `SchedAct` (the same two lines as `yield.entB`). -/
theorem SchedAct.ofCurRun {s : S} (hC : CurRun st s) : SchedAct st s := fun _ hn =>
  have f := hC hn
  ⟨f.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1⟩

theorem CurKeep.refl' (s : S) : CurKeep st s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **A register write of the current thread keeps `CurKeep` and [J] `RunVcpuInv`** (`reg_rw`, `CurKeep.ofReg`). -/
theorem curreg_set.keep {s : S} (r v : U64) (hr : r.val < 384) (B : BK s) :
    obj.Tcb.set_reg st (L.curW s) s r v ⦃ s' => CurKeep st s s' ∧
      (RunVcpuInv st H.tcbs s → RunVcpuInv st H.tcbs s') ⦄ := by
  have q := B.1.choose_spec.choose_spec
  refine WP.spec_mono (WP.spec_and (reg_rw (Ω := H.omega) (s := s) (d := L.curW s) (r := r) (v := v) (q.tcbs _ q.curT) hr)
    (obj.Tcb.set_reg.wrK s _ r v (q.tcbs _ q.curT) hr)) ?_
  rintro s' ⟨w, K, hK, e⟩
  subst e
  exact ⟨CurKeep.ofReg q w, fun hRV => hRV.wr_field q.tcbs q.curT (by omega) (by omega) (by omega) (by omega)⟩

/-- **`budget_ok` keeps `CurKeep`** (`budget_ok.chainDK` with `update_timestamp`'s footprint `PPW`). -/
theorem syscall.budget_ok.keep (hA : P0.ArchTotal ar) {s : S} (a : A) {Q : S → A → Prop} (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧ Q s1 a1 ⦄) :
    syscall.budget_ok st ar s a ⦃ b s' a' => b = true ∧ KD Ub s s' ∧ CurKeep st s s' ∧ Q s' a' ⦄ := by
  have q := D.ch.blk.1.choose_spec.choose_spec
  have hw := sched.update_timestamp.w (T := H.tcbs) hA s a (q.nodes _ q.cur)
  unfold syscall.budget_ok
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.update_timestamp.chainDK hA a D) hpre) hw) ?_
  rintro ⟨s1, a1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨⟨K1, hsuf, hQ⟩, w⟩ := h1
  have w' : WritesIn st s s1 (PPW st s) := w
  obtain ⟨sc, c, e1, e2, e3⟩ := hsuf
  have e := Fl4ProofsA64.P1.check_budget_restart_suf ar e1 e2 e3
  simp [e]
  exact ⟨K1, CurKeep.ofPP q (ks_work_units D.ch.blk).2.1 w', hQ⟩

set_option maxHeartbeats 16000000 in
/-- **`debug_syscall` (not `NameThread`) keeps `CurKeep`** (`chainDK`'s arms: the state kept, or a `CAP` write of the current thread). -/
theorem syscall.debug_syscall.keep (hA : P0.ArchTotal ar) {s : S} (a : A) (number : Std.I64)
    (hN : number ≠ fl4_abi.syscall.SysDebugNameThread) (B : BK s) :
    syscall.debug_syscall st ar s a (L.curW s) number ⦃ _ s' _ => CurKeep st s s' ∧ (RunVcpuInv st H.tcbs s → RunVcpuInv st H.tcbs s') ⦄ := by
  have KT : ∀ (b : Bool) (a1 : A), (ok (b, s, a1) : Result (Bool × S × A)) ⦃ _ s' _ => CurKeep st s s' ∧
      (RunVcpuInv st H.tcbs s → RunVcpuInv st H.tcbs s') ⦄ :=
    fun _ _ => (WP.spec_ok _).2 ⟨CurKeep.refl' s, id⟩
  have SR : ∀ v : U64, (do let s1 ← obj.Tcb.set_reg st (L.curW s) s layout.reg.CAP v
                           ok (true, s1, a) : Result (Bool × S × A)) ⦃ _ s' _ => CurKeep st s s' ∧
      (RunVcpuInv st H.tcbs s → RunVcpuInv st H.tcbs s') ⦄ := fun v =>
    WP.spec_bind (curreg_set.keep layout.reg.CAP v (by simp [layout.reg.CAP, layout.reg.X0]) B)
      fun s1 h => (WP.spec_ok _).2 h
  have e : fl4_abi.config.ENABLE_SMP_SUPPORT = true := by simp [fl4_abi.config.ENABLE_SMP_SUPPORT]
  unfold syscall.debug_syscall
  simp only [e, ↓reduceIte]
  by_cases h1 : number = fl4_abi.syscall.SysDebugHalt
  · rw [if_pos h1]; exact WP.spec_bind (hA.halt a) fun a1 _ => KT true a1
  rw [if_neg h1]
  by_cases h2 : number = fl4_abi.syscall.SysDebugSnapshot
  · rw [if_pos h2]; exact KT true a
  rw [if_neg h2]
  by_cases h3 : number = fl4_abi.syscall.SysDebugCapIdentify
  · rw [if_pos h3]
    exact WP.spec_bind (P0.syscall.invoked_cap.p0 st s _ L.total) fun c _ =>
      WP.spec_bind (P0.syscall.cap_type_code.p0 c) fun i _ => SR i
  rw [if_neg h3, if_neg hN]
  by_cases h5 : number = fl4_abi.syscall.SysDebugGetThreadAffinity
  · rw [if_pos h5]
    refine WP.spec_bind (P0.syscall.invoked_cap.p0 st s _ L.total) fun c _ => ?_
    refine WP.spec_bind (P0.syscall.thread_of.p0 c) fun o _ => ?_
    cases o with
    | none => exact WP.spec_bind (hA.halt a) fun a1 _ => KT true a1
    | some target =>
      exact WP.spec_bind (P0.obj.Tcb.affinity.p0 st target s L.total) fun aff _ => SR aff
  rw [if_neg h5]
  by_cases h6 : number = fl4_abi.syscall.SysDebugSendIPI
  · rw [if_pos h6]; exact KT true a
  · rw [if_neg h6]; exact KT false a

set_option maxHeartbeats 16000000 in
/-- **`set_tls_base_self` keeps `SchedAct` and gives `CurRun`** (`budget_ok.keep`, the `TLS_BASE` write, `finish.schedAct`). -/
theorem syscall.set_tls_base_self.curRun (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (D : CD Ub s) (hC : CurRun st s)
    (hTl : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
      obj.Tcb.reg st (L.curW s1) s1 layout.reg.CAP ⦃ base => regs.sanitise layout.reg.TLS_BASE base ⦃ i =>
        obj.Tcb.set_reg st (L.curW s1) s1 layout.reg.TLS_BASE i ⦃ s3 => RunVcpuInv st H.tcbs s3 ⦄ ⦄ ⦄ ⦄) :
    syscall.set_tls_base_self st ar s a ⦃ s' _ => SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  unfold syscall.set_tls_base_self
  refine WP.spec_bind (syscall.budget_ok.keep hA a D hTl) ?_
  rintro ⟨b', s2, a2⟩ ⟨hb', ⟨Ub2, hs2, D2, k2⟩, c2, Pz2, hreg⟩
  subst hb'
  simp
  step with sched.cur_thread.spec as ⟨t2, et2⟩
  have et2' : t2 = L.curW s2 := et2
  subst et2'
  refine WP.spec_bind hreg fun base hb2 => ?_
  refine WP.spec_bind hb2 fun i hi => ?_
  refine WP.spec_bind (WP.spec_and (WP.spec_and (curreg_set.chainDK layout.reg.TLS_BASE i
    (by simp [layout.reg.TLS_BASE, layout.reg.TPIDR_EL0]) D2 Pz2) hi)
    (curreg_set.keep layout.reg.TLS_BASE i (by simp [layout.reg.TLS_BASE, layout.reg.TPIDR_EL0]) D2.ch.blk)) ?_
  rintro s3 ⟨⟨⟨⟨Ub3, hs3, D3, k3⟩, -⟩, hRV3⟩, c3, -⟩
  refine WP.spec_mono (WP.spec_and (syscall.finish.schedAct hA a2 D3 hRV3
    (SchedAct.ofCurKeep (SchedAct.ofCurRun hC) (c2.trans c3))) (syscall.finish.rvi hA a2 D3 hRV3)) fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  first | exact h | exact ⟨h.1.1, h.1.2, h.2⟩

set_option maxHeartbeats 16000000 in
/-- **The unknown-syscall fault arm (`fast = false`) keeps `SchedAct` and gives `CurRun`** (`handle_fault.schedActX`, `finish.schedAct`). -/
theorem syscall.unknown_syscall_fault.curRun (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number : U64) (D : CD Ub s) (hC : CurRun st s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ⦄) :
    syscall.unknown_syscall_fault st ar s a number false ⦃ _ s' _ => SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  unfold syscall.unknown_syscall_fault
  refine WP.spec_bind (syscall.budget_ok.keep hA a D hpre) ?_
  rintro ⟨b, s1, a1⟩ h1
  obtain ⟨hb, ⟨Ub1, hs1, D1, k1⟩, c1, Pz, hc, hrun, hRV1⟩ := h1
  subst hb
  simp
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s1 := et
  subst et'
  refine WP.spec_bind (WP.spec_and (faults.handle_fault.chainDK hA a1 _ _ D1 Pz hc hrun hRV1)
    (faults.handle_fault.schedRvX hA a1 _ _ Pz (RpWV.start D1.ch.sys D1.ch.sym D1.ch.blk) D1.I D1.ch.hks hc hRV1
      (c1.nvm nvm) (SchedAct.ofCurKeep (SchedAct.ofCurRun hC) c1) (fun _ => rfl))) ?_
  rintro ⟨s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3
  obtain ⟨⟨Ub3, hs3, D3, k3⟩, hsa3, hRV3⟩ := h3
  have F : syscall.finish st ar s3 a3 ⦃ s' _ => SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ :=
    WP.spec_mono (WP.spec_and (syscall.finish.schedAct hA a3 D3 hRV3 hsa3) (syscall.finish.rvi hA a3 D3 hRV3)) fun r h => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at h ⊢
      first | exact h | exact ⟨h.1.1, h.1.2, h.2⟩
  refine WP.spec_bind F fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h
  exact (WP.spec_ok _).2 h

variable (st ar) in
/-- **`UnkPre` without the fault's `RunVcpuInv` fact** (`handle_fault.schedRvX` supplies it): the per-run premise of the out-of-range arms. -/
def UnkPreR (H : Heap) (Ac : Set U64) (Cs OS : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64)
    (number : Std.I64) (s : S) (a : A) : Prop :=
  number ≠ fl4_abi.syscall.SysDebugPutChar → number ≠ fl4_abi.syscall.SysDebugDumpScheduler →
  syscall.debug_syscall st ar s a (L.curW s) number ⦃ b s1 a1 => b = false →
    (number = fl4_abi.syscall.SysSetTLSBase →
      sched.update_timestamp st ar s1 a1 ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧
        obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP ⦃ base => regs.sanitise layout.reg.TLS_BASE base ⦃ i =>
          obj.Tcb.set_reg st (L.curW s2) s2 layout.reg.TLS_BASE i ⦃ s3 => RunVcpuInv st H.tcbs s3 ⦄ ⦄ ⦄ ⦄) ∧
    (number ≠ fl4_abi.syscall.SysSetTLSBase →
      sched.update_timestamp st ar s1 a1 ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
        L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s2 ⦄) ⦄

set_option maxHeartbeats 16000000 in
/-- **`UnkPreR` gives `UnkPre`** on a chain state with `CurRun` (`update_timestamp` keeps `CurKeep`, then `handle_fault.schedRvX`). -/
theorem UnkPre.ofR (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A)
    (number : Std.I64) (hN1 : number ≠ fl4_abi.syscall.SysDebugNameThread) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hC : CurRun st s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (h : UnkPreR st ar H Ac Cs OS extra slot number s a) :
    UnkPre st ar H Ac Cs OS extra slot number s a := by
  intro hp hd
  have q := D.ch.blk.1.choose_spec.choose_spec
  refine WP.spec_mono (WP.spec_and (syscall.debug_syscall.chainDK hA a number hN1 D Pz) (h hp hd)) ?_
  rintro ⟨b, s1, a1⟩ ⟨⟨hT, hF⟩, hX⟩ hb
  obtain ⟨e1, e2⟩ := hF hb
  subst e1 e2
  obtain ⟨hTl, hFl⟩ := hX hb
  refine ⟨hTl, fun hn => ?_⟩
  refine WP.spec_mono (WP.spec_and (WP.spec_and (sched.update_timestamp.chainDK hA a1 D) (hFl hn))
    (sched.update_timestamp.w (T := H.tcbs) hA s1 a1 (q.nodes _ q.cur))) ?_
  rintro ⟨s2, a2⟩ h2
  simp only [WP.uncurry'_pair] at h2
  obtain ⟨⟨⟨Ub2, hs2, D2, k2⟩, hb2, Pz2, hc, hrun, hRV⟩, w⟩ := h2
  have ck : CurKeep st s1 s2 := CurKeep.ofPP q (ks_work_units D.ch.blk).2.1 (w : WritesIn st s1 s2 (PPW st s1))
  refine ⟨hb2, Pz2, hc, hrun, hRV, ?_⟩
  refine WP.spec_mono (faults.handle_fault.schedRvX hA a2 _ _ Pz2 (RpWV.start D2.ch.sys D2.ch.sym D2.ch.blk) D2.I D2.ch.hks
    hc hRV (ck.nvm nvm) (SchedAct.ofCurKeep (SchedAct.ofCurRun hC) ck) (fun _ => rfl)) fun r hr => ?_
  obtain ⟨s3, a3⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  exact hr.2

set_option maxHeartbeats 16000000 in
/-- **`handle_unknown_syscall` (`fast = false`, not `NameThread` / `VMEnter`) keeps `SchedAct` and gives `CurRun`.** -/
theorem syscall.handle_unknown_syscall.curRun (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number : Std.I64) (hN1 : number ≠ fl4_abi.syscall.SysDebugNameThread)
    (hN2 : number ≠ fl4_abi.syscall.SysVMEnter) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hC : CurRun st s)
    (hRV : RunVcpuInv st H.tcbs s) (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hpre : UnkPreR st ar H Ac Cs OS extra slot number s a) :
    syscall.handle_unknown_syscall st ar s a number false ⦃ _ s' _ => SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  have B := D.ch.blk
  have fin : ∀ {s' : S} {a' : A}, CurKeep st s s' → RunVcpuInv st H.tcbs s' →
      (ok (false, s', a') : Result (Bool × S × A)) ⦃ _ s'' _ => SchedAct st s'' ∧ CurRun st s'' ∧ RunVcpuInv st H.tcbs s'' ⦄ :=
    fun k rv => (WP.spec_ok _).2 ⟨SchedAct.ofCurKeep (SchedAct.ofCurRun hC) k, hC.of_keep k, rv⟩
  have eP : fl4_abi.config.PRINTING = true := by simp [fl4_abi.config.PRINTING]
  have eD : fl4_abi.config.DEBUG_BUILD = true := by simp [fl4_abi.config.DEBUG_BUILD]
  have eT : fl4_abi.config.SET_TLS_BASE_SELF = true := by simp [fl4_abi.config.SET_TLS_BASE_SELF]
  unfold syscall.handle_unknown_syscall
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  simp only [eP, eD, eT, ↓reduceIte]
  split
  · refine WP.spec_bind (P0.obj.Tcb.reg.p0 st _ s _ L.total) fun c _ => ?_
    simp only [lift, bind_ok]
    exact WP.spec_bind (hA.putc a _) fun a1 _ => fin (CurKeep.refl' s) hRV
  rename_i hp
  split
  · exact fin (CurKeep.refl' s) hRV
  rename_i hd
  refine WP.spec_bind (WP.spec_and (WP.spec_and (syscall.debug_syscall.chainDK hA a number hN1 D Pz)
    (syscall.debug_syscall.keep hA a number hN1 B)) (hpre hp hd)) ?_
  rintro ⟨b, s1, a1⟩ ⟨⟨⟨hT, hF⟩, ck1⟩, hX⟩
  cases b
  swap
  · exact fin ck1.1 (ck1.2 hRV)
  obtain ⟨e1, e2⟩ := hF rfl
  subst e1 e2
  obtain ⟨hTl, hFl⟩ := hX rfl
  have tail : (if number = fl4_abi.syscall.SysSetTLSBase then
      (do let (s2, a2) ← syscall.set_tls_base_self st ar s1 a1
          ok (false, s2, a2) : Result (Bool × S × A))
    else (do let i ← lift (IScalar.hcast UScalarTy.U64 number)
             syscall.unknown_syscall_fault st ar s1 a1 i false)) ⦃ _ s' _ => SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
    by_cases hn : number = fl4_abi.syscall.SysSetTLSBase
    · rw [if_pos hn]
      refine WP.spec_bind (syscall.set_tls_base_self.curRun hA a1 D hC (hTl hn)) ?_
      rintro ⟨s2, a2⟩ h
      simp only [WP.uncurry'_pair] at h
      exact (WP.spec_ok _).2 h
    rw [if_neg hn]
    simp only [lift, bind_ok]
    exact syscall.unknown_syscall_fault.curRun hA _ _ D hC nvm (hFl hn)
  exact tail

/-- **`UnkPreR` gives `UnkPre` through the entry prefix** (the `FAULT_IP` write keeps `CurKeep`; `UnkPre.ofR` at the state after it). -/
theorem syscall.syscall.unk.preOfR (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64} (hN1 : number ≠ fl4_abi.syscall.SysDebugNameThread)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hC : CurRun st s)
    (hRV : RunVcpuInv st H.tcbs s) (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          UnkPreR st ar H Ac Cs OS extra slot number s1 a ⦄ ⦄ ⦄) :
    obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          UnkPre st ar H Ac Cs OS extra slot number s1 a ⦄ ⦄ ⦄ := by
  have B := D.ch.blk
  refine WP.spec_mono hpre fun next hn => ?_
  refine WP.spec_mono (WP.spec_and (syscall.fault_ip_set.chainDK _ D Pz hn)
    (curreg_set.keep layout.reg.FAULT_IP _ (by simp [layout.reg.FAULT_IP]) B)) ?_
  rintro s1 ⟨⟨⟨Ub1, hs1, D1, k1⟩, Pz1, h1⟩, c1, -⟩
  exact WP.spec_mono h1 fun f ⟨hf0, hr⟩ => ⟨hf0, UnkPre.ofR hA a number hN1 D1 Pz1 (hC.of_keep c1) (c1.nvm nvm) hr⟩

set_option maxHeartbeats 16000000 in
/-- **The out-of-range `syscall` from the start state with `CurRun`** (module docstring). -/
theorem syscall.syscall.unk.entCA (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64}
    (hu : number < fl4_abi.syscall.SYSCALL_MIN ∨ number > fl4_abi.syscall.SYSCALL_MAX)
    (hN1 : number ≠ fl4_abi.syscall.SysDebugNameThread) (hN2 : number ≠ fl4_abi.syscall.SysVMEnter)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hC : CurRun st s)
    (hRV : RunVcpuInv st H.tcbs s) (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          UnkPreR st ar H Ac Cs OS extra slot number s1 a ⦄ ⦄ ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.syscall st ar s a number false ⦃ _ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  have B := D.ch.blk
  have hpre' := syscall.syscall.unk.preOfR hA a hN1 D Pz hC hRV nvm hpre
  have KS : syscall.syscall st ar s a number false ⦃ _ s' _ => SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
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
    simp only [lift, bind_ok, hf0, bne_self_eq_false, ite_false]
    have KU := syscall.handle_unknown_syscall.curRun hA a number hN1 hN2 D1 Pz1 (hC.of_keep c1) (rv1 hRV) (c1.nvm nvm) hrest
    by_cases hlt : number < fl4_abi.syscall.SYSCALL_MIN
    · simp only [hlt, ite_true]; exact KU
    · have hgt : number > fl4_abi.syscall.SYSCALL_MAX := hu.resolve_left hlt
      simp only [hlt, hgt, ite_true, ite_false]; exact KU
  exact WP.spec_mono (WP.spec_and (syscall.syscall.unk.ent hA a hu hN1 hN2 D Pz hpre' hU hksb) KS) fun r h => by
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    exact h

set_option maxHeartbeats 16000000 in
/-- **The out-of-range `syscall`'s exit four-piece with `S1aChainD`** (`unk.entCA` with `[S] hksb` discharged by `unk.chainKD`, the exit chain
state with `DelIn`): the instantiation check of `unk.chainKD`. -/
theorem syscall.syscall.unk.entD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64}
    (hu : number < fl4_abi.syscall.SYSCALL_MIN ∨ number > fl4_abi.syscall.SYSCALL_MAX)
    (hN1 : number ≠ fl4_abi.syscall.SysDebugNameThread) (hN2 : number ≠ fl4_abi.syscall.SysVMEnter)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hC : CurRun st s)
    (hRV : RunVcpuInv st H.tcbs s) (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          UnkPreR st ar H Ac Cs OS extra slot number s1 a ⦄ ⦄ ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  have KC := syscall.syscall.unk.chainKD hA a hu hN1 hN2 D Pz (syscall.syscall.unk.preOfR hA a hN1 D Pz hC hRV nvm hpre)
  refine WP.spec_mono (WP.spec_and (syscall.syscall.unk.entCA hA a hu hN1 hN2 D Pz hC hRV nvm hpre hU
    (WP.spec_mono KC fun r h => by
      obtain ⟨b, s', a'⟩ := r
      simp only [WP.uncurry'_pair] at h ⊢
      obtain ⟨Ac', Ub', hs, c, k⟩ := h
      exact k)) KC) fun r h => ?_
  obtain ⟨b, s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨h1, Ac', Ub', hs, c, -⟩ := h
  exact ⟨h1, Ac', Ub', hs, c⟩

end Fl4ProofsA64.P1.W7.R.ST
