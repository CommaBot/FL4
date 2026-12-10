/-
P1 (aarch64, A64-P1 entry composition, Wave 14 slot 1, T2): **`syscall.syscall` (`fast = false`) on an out-of-range number**, `.chain` and `.ent`, and the dead `dispatch_syscall` fallback.

`fl4_abi.config.PRINTING`, `DEBUG_BUILD`, `SET_TLS_BASE_SELF` and `ENABLE_SMP_SUPPORT` are all `true` on A64, so every debug arm of `handle_unknown_syscall` is reachable:
* `curreg_set.chainD`: a register write of the current thread (`r.val < 384`) keeps the chain state and the placement (`syscall.fault_ip_set.chainD` for any register); `curreg_set.chainDT` is the same for any TCB of the heap (Wave 31);
* `syscall.debug_syscall.chainD`: `Halt` / `Snapshot` / `SendIPI` keep the state, `CapIdentify` / `GetThreadAffinity` are `curreg_set.chainD` writes of `CAP`;
  `b = false` is the state kept unchanged;
* `syscall.handle_unknown_syscall.chain`: `PutChar` / `DumpScheduler` keep the state; `SetTLSBase` is `set_tls_base_self` (`budget_ok.chainD`, `sanitise`,
  `curreg_set.chainD`, `finish.chain`); anything else is `unknown_syscall_fault.chain`;
* `syscall.syscall.unk.chain` / `.ent`: the `FAULT_IP` write, the `TRAP_SYSCALLS` test, then the out-of-range arm.
**Deferred to Wave 15 ([S] on the number): `number ≠ SysDebugNameThread` (`debug_name_thread`'s name-word loop) and `number ≠ SysVMEnter` (`vcpu.enter`)**; both need a new walk
bundle and are not covered here. `dispatch_syscall`'s final `ok (s, a)` is unreachable: `SYSCALL_MIN = -11` and `SYSCALL_MAX = -1` are exactly the eleven
call numbers (`syscall.dispatch_fallback_dead`).
Named premises: [P] `P0.ArchTotal`; per-run nested `⦃ ⦄` facts about the states this run reaches (`UnkPre`); `.ent` additionally [S] the run keeps `ksb`. No new [J]/[W]; no free `∀ σ` hook.
New file only.
Wave 21 (rule R): also hosts `curreg_set.chainDK`, `debug_syscall.chainDK`, `unknown_syscall_fault.chainK`, `handle_unknown_syscall.chainK`, `unkGen.chainK` (moved from `S1aKsbUnkA`); `debug_syscall.chainD`, `handle_unknown_syscall.chain`, `syscall.unk.chain` are their corollaries. Imports `S1aKsbD` (no cycle).
-/
import Fl4ProofsA64.P1.S1aEntrySysYieldA
import Fl4ProofsA64.P1.S1aEntryRpWVG
import Fl4ProofsA64.P1.S1aKsbD

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

set_option maxHeartbeats 16000000 in
/-- **A register write of any TCB of the heap keeps the chain state with `DelIn` and the placement** (`syscall.fault_ip_set.chainD` for any register and thread). -/
theorem curreg_set.chainDT {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} {t : U64} (hct : t ∈ H.tcbs)
    (r v : U64) (hr : r.val < 384)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) :
    obj.Tcb.set_reg st t s r v ⦃ s3 => ∃ Ub3, Ub3 ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub3 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s3 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s3 extra slot ⦄ := by
  have I := D.I
  have B := D.ch.sys
  have Y := D.ch.sym
  have hb1 := D.ch.blk
  have hc0 := D.ch.hc0
  have hks := D.ch.hks
  have h0 := B.ly.h0
  have q := hb1.1.choose_spec.choose_spec
  refine WP.spec_mono (obj.Tcb.set_reg.wrK s _ r v (q.tcbs _ hct) hr) ?_
  rintro s3 ⟨K, hK, e3⟩
  subst e3
  have hKb : K.val < 3328 := by omega
  obtain ⟨h2, -, -⟩ := regW_all (K := K) (v := v) hb1 hct (by omega) hKb (by omega)
  have d2 : DMD st H Cs 0#u64 s (L.wr s (wa t K) v) :=
    DMD.ofFld 0#u64 hb1 h0 Y B.vr ((writesIn_wr (field_aligned (q.tcbs _ hct) (by omega) (by omega))).mono
      fun b e => ⟨_, hct, K, by omega, by omega, by omega, by unfold LvO; omega, by omega, by omega, by omega, e⟩)
  have hp : ∀ k, H 0#u64 = some k → ¬ (ia ≤ (0#u64).val ∧ (0#u64).val < ie) →
      ∃ x ∈ OS, NamesA (capA st s x) 0#u64 k := fun k hk _ => by rw [h0] at hk; cases hk
  have W0 : RpWV st H Cs OS Vc ia ie Ac s s := RpWV.start B Y hb1
  obtain ⟨R3, k3⟩ := W0.1.dmdK I.del.heap I.del.os I.del.sca hc0 I.del.vr hks hp d2 h2
  have W3 := W0.dmd I hc0 hks hp d2 h2
  obtain ⟨Ub3, hs3, D3⟩ := S1aChainD.ofRpWV D W3 (IrqN.ofK I rfl R3.ksb I.irq k3)
  exact ⟨Ub3, hs3, D3, SysPlace.ofXfer Pz R3.sys.sys.stz.1.1.mdbS R3.xs R3.ksb⟩

/-- **A register write of the current thread keeps the chain state with `DelIn` and the placement** (`curreg_set.chainDT` at `curW`). -/
theorem curreg_set.chainD {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (r v : U64) (hr : r.val < 384)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) :
    obj.Tcb.set_reg st (L.curW s) s r v ⦃ s3 => ∃ Ub3, Ub3 ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub3 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s3 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s3 extra slot ⦄ :=
  curreg_set.chainDT D.ch.blk.1.choose_spec.choose_spec.curT r v hr D Pz

set_option maxHeartbeats 16000000 in
theorem curreg_set.chainDK {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (r v : U64) (hr : r.val < 384)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) :
    obj.Tcb.set_reg st (L.curW s) s r v ⦃ s3 => KD Ub s s3 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s3 extra slot ⦄ := by
  have q := D.ch.blk.1.choose_spec.choose_spec
  refine WP.spec_mono (WP.spec_and (curreg_set.chainD r v hr D Pz)
    (obj.Tcb.set_reg.wrK s _ r v (q.tcbs _ q.curT) hr)) ?_
  rintro s3 ⟨⟨Ub3, hs3, D3, Pz3⟩, K, -, e3⟩
  exact ⟨⟨Ub3, hs3, D3, by rw [e3]; exact L.ksb_wr _ _ _⟩, Pz3⟩

set_option maxHeartbeats 16000000 in
/-- **`debug_syscall` (not `NameThread`) on the current thread, the kernel base kept**: `b = true` is `S1aKD`; `b = false` leaves the state and arch state. -/
theorem syscall.debug_syscall.chainDK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number : Std.I64) (hN : number ≠ fl4_abi.syscall.SysDebugNameThread)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) :
    syscall.debug_syscall st ar s a (L.curW s) number ⦃ b s' a' =>
      (b = true → KD Ub s s') ∧ (b = false → s' = s ∧ a' = a) ⦄ := by
  have KT : ∀ a1 : A, (ok (true, s, a1) : Result (Bool × S × A)) ⦃ b s' a' =>
      (b = true → KD Ub s s') ∧ (b = false → s' = s ∧ a' = a) ⦄ := fun a1 =>
    (WP.spec_ok _).2 ⟨fun _ => S1aKD.refl D, fun h => absurd h (by simp)⟩
  have KF : (ok (false, s, a) : Result (Bool × S × A)) ⦃ b s' a' =>
      (b = true → KD Ub s s') ∧ (b = false → s' = s ∧ a' = a) ⦄ :=
    (WP.spec_ok _).2 ⟨fun h => absurd h (by simp), fun _ => ⟨rfl, rfl⟩⟩
  have SR : ∀ v : U64, (do let s1 ← obj.Tcb.set_reg st (L.curW s) s layout.reg.CAP v
                           ok (true, s1, a) : Result (Bool × S × A)) ⦃ b s' a' =>
      (b = true → KD Ub s s') ∧ (b = false → s' = s ∧ a' = a) ⦄ := fun v =>
    WP.spec_bind (curreg_set.chainDK layout.reg.CAP v (by simp [layout.reg.CAP, layout.reg.X0]) D Pz)
      fun s1 h3 => (WP.spec_ok _).2 ⟨fun _ => h3.1, fun h => absurd h (by simp)⟩
  have e : fl4_abi.config.ENABLE_SMP_SUPPORT = true := by simp [fl4_abi.config.ENABLE_SMP_SUPPORT]
  unfold syscall.debug_syscall
  simp only [e, ↓reduceIte]
  by_cases h1 : number = fl4_abi.syscall.SysDebugHalt
  · rw [if_pos h1]; exact WP.spec_bind (hA.halt a) fun a1 _ => KT a1
  rw [if_neg h1]
  by_cases h2 : number = fl4_abi.syscall.SysDebugSnapshot
  · rw [if_pos h2]; exact KT a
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
    | none => exact WP.spec_bind (hA.halt a) fun a1 _ => KT a1
    | some target =>
      exact WP.spec_bind (P0.obj.Tcb.affinity.p0 st target s L.total) fun aff _ => SR aff
  rw [if_neg h5]
  by_cases h6 : number = fl4_abi.syscall.SysDebugSendIPI
  · rw [if_pos h6]; exact KT a
  · rw [if_neg h6]; exact KF

set_option maxHeartbeats 16000000 in
/-- **`debug_syscall` (not `NameThread`) on the current thread**: `b = true` maps the chain state with `DelIn` to one; `b = false` leaves the state and arch state. -/
theorem syscall.debug_syscall.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number : Std.I64) (hN : number ≠ fl4_abi.syscall.SysDebugNameThread)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) :
    syscall.debug_syscall st ar s a (L.curW s) number ⦃ b s' a' =>
      (b = true → ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s') ∧
      (b = false → s' = s ∧ a' = a) ⦄ := by
  refine WP.spec_mono (syscall.debug_syscall.chainDK hA a number hN D Pz) ?_
  rintro ⟨b, s', a'⟩ ⟨hT, hF⟩
  exact ⟨fun h => by obtain ⟨Ub', hs, D', -⟩ := hT h; exact ⟨Ub', hs, D'⟩, hF⟩

variable (st ar) in
/-- **The per-run premise of `handle_unknown_syscall` on the general arms** (module docstring): beyond `PutChar` / `DumpScheduler`, if `debug_syscall` declines
(`b = false`, the state kept), `SetTLSBase` has its budget and write facts, anything else the unknown-syscall fault's. -/
def UnkPre (H : Heap) (Ac : Set U64) (Cs OS : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64)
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
        L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s2 ∧
        faults.handle_fault st ar s2 a2 (L.curW s2) (.UnknownSyscall (IScalar.hcast .U64 number)) ⦃ s3 _ =>
          RunVcpuInv st H.tcbs s3 ⦄ ⦄) ⦄

set_option maxHeartbeats 16000000 in
/-- **`handle_unknown_syscall` (`fast = false`, not `NameThread` / `VMEnter`) maps a chain state with `DelIn` to one, the kernel base kept** (`finish.chainKD`). -/
theorem syscall.handle_unknown_syscall.chainKD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number : Std.I64)
    (hN1 : number ≠ fl4_abi.syscall.SysDebugNameThread) (hN2 : number ≠ fl4_abi.syscall.SysVMEnter)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : UnkPre st ar H Ac Cs OS extra slot number s a) :
    syscall.handle_unknown_syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ∧ L.ksb s' = L.ksb s ⦄ := by
  have fin : ∀ {s' : S} {a' : A}, KD Ub s s' →
      (ok (false, s', a') : Result (Bool × S × A)) ⦃ _ s'' _ => ∃ Ac', ∃ Ub'', Ub'' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub'' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s'' ∧
          L.ksb s'' = L.ksb s ⦄ :=
    fun ⟨Ub', hs, D', k⟩ => (WP.spec_ok _).2 ⟨Ac, _, hs, D', k⟩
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
    exact WP.spec_bind (hA.putc a _) fun a1 _ => fin (S1aKD.refl D)
  rename_i hp
  split
  · exact fin (S1aKD.refl D)
  rename_i hd
  refine WP.spec_bind (WP.spec_and (syscall.debug_syscall.chainDK hA a number hN1 D Pz) (hpre hp hd)) ?_
  rintro ⟨b, s1, a1⟩ ⟨⟨hT, hF⟩, hX⟩
  cases b
  swap
  · exact fin (hT rfl)
  obtain ⟨e1, e2⟩ := hF rfl
  subst e1 e2
  obtain ⟨hTl, hFl⟩ := hX rfl
  have tail : (if number = fl4_abi.syscall.SysSetTLSBase then
      (do let (s2, a2) ← syscall.set_tls_base_self st ar s1 a1
          ok (false, s2, a2) : Result (Bool × S × A))
    else (do let i ← lift (IScalar.hcast UScalarTy.U64 number)
             syscall.unknown_syscall_fault st ar s1 a1 i false)) ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ∧
        L.ksb s' = L.ksb s1 ⦄ := by
    by_cases hn : number = fl4_abi.syscall.SysSetTLSBase
    · rw [if_pos hn]
      have KT : syscall.set_tls_base_self st ar s1 a1 ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
          S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ∧
            L.ksb s' = L.ksb s1 ⦄ := by
        unfold syscall.set_tls_base_self
        refine WP.spec_bind (syscall.budget_ok.chainDK hA _ D (hTl hn)) ?_
        rintro ⟨b', s2, a2⟩ ⟨hb', ⟨Ub2, hs2, D2, k2⟩, Pz2, hreg⟩
        subst hb'
        simp
        step with sched.cur_thread.spec as ⟨t2, et2⟩
        have et2' : t2 = L.curW s2 := et2
        subst et2'
        refine WP.spec_bind hreg fun base hb2 => ?_
        refine WP.spec_bind hb2 fun i hi => ?_
        refine WP.spec_bind (WP.spec_and (curreg_set.chainDK layout.reg.TLS_BASE i
          (by simp [layout.reg.TLS_BASE, layout.reg.TPIDR_EL0]) D2 Pz2) hi) ?_
        rintro s3 ⟨⟨⟨Ub3, hs3, D3, k3⟩, -⟩, hRV3⟩
        refine WP.spec_mono (syscall.finish.chainKD hA a2 D3 hRV3) fun r hr => ?_
        obtain ⟨s', a'⟩ := r
        simp only [WP.uncurry'_pair] at hr ⊢
        obtain ⟨Ac', Ub', hs, c, k⟩ := hr
        exact ⟨Ac', Ub', fun x hx => hs2 (hs3 (hs hx)), c, k.trans (k3.trans k2)⟩
      refine WP.spec_bind KT ?_
      rintro ⟨s2, a2⟩ h
      simp only [WP.uncurry'_pair] at h
      exact (WP.spec_ok _).2 h
    rw [if_neg hn]
    simp only [lift, bind_ok]
    exact syscall.unknown_syscall_fault.chainKD hA _ _ D (hFl hn)
  exact tail


set_option maxHeartbeats 16000000 in
/-- **`handle_unknown_syscall` (`fast = false`, not `NameThread` / `VMEnter`) maps a chain state to a chain state, the kernel base kept** (the corollary of `chainKD`). -/
theorem syscall.handle_unknown_syscall.chainK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number : Std.I64)
    (hN1 : number ≠ fl4_abi.syscall.SysDebugNameThread) (hN2 : number ≠ fl4_abi.syscall.SysVMEnter)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : UnkPre st ar H Ac Cs OS extra slot number s a) :
    syscall.handle_unknown_syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ :=
  WP.spec_mono (syscall.handle_unknown_syscall.chainKD hA a number hN1 hN2 D Pz hpre) fun r h => by
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', hs, c, k⟩ := h
    exact ⟨Ac', Ub', hs, c.ch, k⟩

set_option maxHeartbeats 16000000 in
/-- **`handle_unknown_syscall` (`fast = false`, not `NameThread` / `VMEnter`) maps a chain state with `DelIn` to a chain state.** -/
theorem syscall.handle_unknown_syscall.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number : Std.I64)
    (hN1 : number ≠ fl4_abi.syscall.SysDebugNameThread) (hN2 : number ≠ fl4_abi.syscall.SysVMEnter)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : UnkPre st ar H Ac Cs OS extra slot number s a) :
    syscall.handle_unknown_syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  refine WP.spec_mono (syscall.handle_unknown_syscall.chainK hA a number hN1 hN2 D Pz hpre) ?_
  rintro ⟨b, s', a'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨Ac', Ub', hs, c, -⟩ := h
  exact ⟨Ac', Ub', hs, c⟩

set_option maxHeartbeats 16000000 in
/-- **`syscall` (`fast = false`) on an out-of-range number over any handler, with `DelIn`, the kernel base kept** (module docstring): `hh` is the handler, guarded by the run's own
`P` (`hpre`'s post), the chain and the placement. -/
theorem syscall.syscall.unkGen.chainKD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64}
    (hu : number < fl4_abi.syscall.SYSCALL_MIN ∨ number > fl4_abi.syscall.SYSCALL_MAX)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) {P : S → Prop}
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧ P s1 ⦄ ⦄ ⦄)
    (hh : ∀ {Ub1 : Set U64} {s1 : S}, P s1 → CD Ub1 s1 →
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot →
      syscall.handle_unknown_syscall st ar s1 a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub1 ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ∧ L.ksb s' = L.ksb s1 ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ∧ L.ksb s' = L.ksb s ⦄ := by
  unfold syscall.syscall
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  refine WP.spec_bind hpre ?_
  intro next hn
  simp only [lift, bind_ok]
  refine WP.spec_bind (syscall.fault_ip_set.chainDK _ D Pz hn) ?_
  rintro s1 ⟨⟨Ub1, hs1, D1, k1⟩, Pz1, h1⟩
  refine WP.spec_bind h1 ?_
  intro f ⟨hf0, hrest⟩
  simp only [lift, bind_ok, hf0, bne_self_eq_false, ite_false]
  have KU : syscall.handle_unknown_syscall st ar s1 a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ∧ L.ksb s' = L.ksb s ⦄ :=
    WP.spec_mono (hh hrest D1 Pz1) fun r h => by
      obtain ⟨b, s', a'⟩ := r
      simp only [WP.uncurry'_pair] at h ⊢
      obtain ⟨Ac', Ub', hs, c, k⟩ := h
      exact ⟨Ac', Ub', fun x hx => hs1 (hs hx), c, k.trans k1⟩
  by_cases hlt : number < fl4_abi.syscall.SYSCALL_MIN
  · simp only [hlt, ite_true]; exact KU
  · have hgt : number > fl4_abi.syscall.SYSCALL_MAX := hu.resolve_left hlt
    simp only [hlt, hgt, ite_true, ite_false]; exact KU

set_option maxHeartbeats 16000000 in
/-- **`syscall` (`fast = false`) on an out-of-range number over any handler, the kernel base kept** (module docstring): `hh` is the handler, guarded by the run's own
`P` (`hpre`'s post), the chain and the placement. -/
theorem syscall.syscall.unkGen.chainK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64}
    (hu : number < fl4_abi.syscall.SYSCALL_MIN ∨ number > fl4_abi.syscall.SYSCALL_MAX)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) {P : S → Prop}
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧ P s1 ⦄ ⦄ ⦄)
    (hh : ∀ {Ub1 : Set U64} {s1 : S}, P s1 → CD Ub1 s1 →
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot →
      syscall.handle_unknown_syscall st ar s1 a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub1 ∧
        S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s1 ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ := by
  unfold syscall.syscall
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  refine WP.spec_bind hpre ?_
  intro next hn
  simp only [lift, bind_ok]
  refine WP.spec_bind (syscall.fault_ip_set.chainDK _ D Pz hn) ?_
  rintro s1 ⟨⟨Ub1, hs1, D1, k1⟩, Pz1, h1⟩
  refine WP.spec_bind h1 ?_
  intro f ⟨hf0, hrest⟩
  simp only [lift, bind_ok, hf0, bne_self_eq_false, ite_false]
  have KU : syscall.handle_unknown_syscall st ar s1 a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ :=
    WP.spec_mono (hh hrest D1 Pz1) fun r h => by
      obtain ⟨b, s', a'⟩ := r
      simp only [WP.uncurry'_pair] at h ⊢
      obtain ⟨Ac', Ub', hs, c, k⟩ := h
      exact ⟨Ac', Ub', fun x hx => hs1 (hs hx), c, k.trans k1⟩
  by_cases hlt : number < fl4_abi.syscall.SYSCALL_MIN
  · simp only [hlt, ite_true]; exact KU
  · have hgt : number > fl4_abi.syscall.SYSCALL_MAX := hu.resolve_left hlt
    simp only [hlt, hgt, ite_true, ite_false]; exact KU

theorem syscall.syscall.unk.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64}
    (hu : number < fl4_abi.syscall.SYSCALL_MIN ∨ number > fl4_abi.syscall.SYSCALL_MAX)
    (hN1 : number ≠ fl4_abi.syscall.SysDebugNameThread) (hN2 : number ≠ fl4_abi.syscall.SysVMEnter)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          UnkPre st ar H Ac Cs OS extra slot number s1 a ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  refine WP.spec_mono (syscall.syscall.unkGen.chainK hA a hu D Pz
    (P := fun s1 => UnkPre st ar H Ac Cs OS extra slot number s1 a) hpre
    (fun hP D1 Pz1 => syscall.handle_unknown_syscall.chainK hA a number hN1 hN2 D1 Pz1 hP)) ?_
  rintro ⟨b, s', a'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨Ac', Ub', hs, c, -⟩ := h
  exact ⟨Ac', Ub', hs, c⟩

/-- **The out-of-range `syscall` maps a chain state to a chain state with `DelIn`, the kernel base kept** (`unkGen.chainKD` over
`handle_unknown_syscall.chainKD`). -/
theorem syscall.syscall.unk.chainKD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64}
    (hu : number < fl4_abi.syscall.SYSCALL_MIN ∨ number > fl4_abi.syscall.SYSCALL_MAX)
    (hN1 : number ≠ fl4_abi.syscall.SysDebugNameThread) (hN2 : number ≠ fl4_abi.syscall.SysVMEnter)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          UnkPre st ar H Ac Cs OS extra slot number s1 a ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ∧ L.ksb s' = L.ksb s ⦄ :=
  syscall.syscall.unkGen.chainKD hA a hu D Pz (P := fun s1 => UnkPre st ar H Ac Cs OS extra slot number s1 a) hpre
    (fun hP D1 Pz1 => syscall.handle_unknown_syscall.chainKD hA a number hN1 hN2 D1 Pz1 hP)

set_option maxHeartbeats 16000000 in
/-- **The out-of-range `syscall`'s `S1aStepEnt`** (`S1aStepEnt.ofChain` on `syscall.syscall.unk.chain`; [S] the run keeps `ksb`). -/
theorem syscall.syscall.unk.ent (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64}
    (hu : number < fl4_abi.syscall.SYSCALL_MIN ∨ number > fl4_abi.syscall.SYSCALL_MAX)
    (hN1 : number ≠ fl4_abi.syscall.SysDebugNameThread) (hN2 : number ≠ fl4_abi.syscall.SysVMEnter)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          UnkPre st ar H Ac Cs OS extra slot number s1 a ⦄ ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.syscall st ar s a number false ⦃ _ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (WP.spec_and (syscall.syscall.unk.chain hA a hu hN1 hN2 D Pz hpre) hksb) fun r h => by
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨Ac', Ub', -, c⟩, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

/-- **`dispatch_syscall`'s final `ok (s, a)` is dead**: an in-range number is one of the eleven call numbers. -/
theorem syscall.dispatch_fallback_dead (number : Std.I64)
    (h1 : ¬ number < fl4_abi.syscall.SYSCALL_MIN) (h2 : ¬ number > fl4_abi.syscall.SYSCALL_MAX) :
    number = fl4_abi.syscall.SysSend ∨ number = fl4_abi.syscall.SysNBSend ∨ number = fl4_abi.syscall.SysCall ∨
    number = fl4_abi.syscall.SysRecv ∨ number = fl4_abi.syscall.SysNBRecv ∨ number = fl4_abi.syscall.SysWait ∨
    number = fl4_abi.syscall.SysNBWait ∨ number = fl4_abi.syscall.SysReplyRecv ∨
    number = fl4_abi.syscall.SysNBSendRecv ∨ number = fl4_abi.syscall.SysNBSendWait ∨
    number = fl4_abi.syscall.SysYield := by
  simp only [fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX, fl4_abi.syscall.SysSend,
    fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv, fl4_abi.syscall.SysNBRecv,
    fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysReplyRecv,
    fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait, fl4_abi.syscall.SysYield] at *
  simp only [gt_iff_lt, not_lt, IScalar.lt_equiv, IScalar.eq_equiv] at *
  scalar_tac

end Fl4ProofsA64.P1.W7.R.ST
