/-
P1 (aarch64, gen 150): **IRQ control to `ArmQIAt ∧ TabKeepOrZero`** (Architect ruling for gen 150, item 1): the
`IRQIssueIRQHandler` / `…Trigger` / `…TriggerCore` arms of `decode_irq_control` and its `GetMSI` arm
`decode_irq_control_msi` (crates/fl4-core/src/arch/aarch64/interrupt.rs 4–90), restated over MdbIrqC's `SysL` walk
with the end `BlkOK`, the `VcCap` carry and MdbPoolDelR's `PoolR`, then MdbHiVsArm's `ArmQIAt.ofPR`.

* **`interrupt.set_irq_state.tabK`**: the IRQ-state write (state-block word `ksb + 224 + 8·irq`, below the table
  offsets) keeps the ASID table (`TabKeep`, by `VrOK.ks`).
* **`interrupt.invoke_irq_control.armQ`**: the IRQ-state write (MdbIrqC's `set_irq_state.sysL` ∧ `tabK`), then the
  insert of the `IrqHandler` cap: MdbIrqC's `insert_with_cap.sysLI` ∧ MdbStepF's `lrF` (the `CapW` footprint gives
  the end `BlkOK` by QueueSlots7's `W7.blk_of_capw`; the new cap is no VCPU cap, so `VcCap` is kept) ∧ MdbHiVsArm's
  `insert_with_cap.poolR` (neither cap is an `AsidPool` cap).
* **`sched.set_thread_state.restartQ`**: the caller's restart at the decode's state is MdbHiVsArm's
  `tcb.restart_caller.delRP` (`DelR ∧ PoolR`) with the `OS` words kept (MdbCopyD's `stt_osk`).
* Arms: **`interrupt.decode_irq_control_msi.armQAt`**, **`interrupt.decode_irq_control.armQAt`** (MdbIrqC's walk,
  every error leaf `ArmQIAt.ofPR` at the decode's state), top **`syscall.decode_invocation.irqCtl_armQIAt`**.

(A64-S1A gen 37, K1) the new `IrqHandler` cap's carry by `CapSrc.irq`.
(A64-S1A gen 41) the IRQ-state write and CTE insert keep every placed `VsR` word. The invocation
and decode tops export their `ArmVsK` as the last conjunct.

Named premises: QueueDecIrq's [P] `MaxSpi` (the arch's `max_spi ≤ 1019`, existing; a pure arch-level platform contract,
placed beside `P0.ArchTotal`). Case facts: MdbDelIn's `DelIn` (its `IrqStApart`, `VrOK`).
-/
import Fl4ProofsA64.P1.MdbTcbArmQ
import Fl4ProofsA64.P1.MdbIrqC
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## The IRQ-state write keeps the table -/

set_option maxHeartbeats 1000000 in
/-- **The IRQ-state write keeps the ASID table** (module docstring). -/
theorem interrupt.set_irq_state.tabK (hA : P0.ArchTotal ar) {Ω' Sg' Scs' Vc' Ub' Pt' : Set U64} {Z' : U64 → Nat}
    {s : S} (a : A) (v irq : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hvr : VrOK Ω' Sg' Scs' Z' OS Vc' Ub' (L.ksb s) Pt') (hi : irq.val < 5376) :
    interrupt.set_irq_state st ar s a v irq ⦃ r => TabKeep st s r.1 ∧ ArmVsK st H OS Vc s r.1 ⦄ := by
  have q := h.1.choose_spec.choose_spec
  unfold interrupt.set_irq_state interrupt.state_off
  simp only [lift, bind_ok]
  refine WP.spec_bind (Pₘ := fun o : U64 => o.val = 224 + 8 * irq.val) ?_ fun o ho => ?_
  · refine WP.spec_bind P0.Consts.layout.ks.IRQ_STATE.spec fun b eb => ?_
    subst eb
    refine (WP.spec_ok _).2 ?_
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
  refine WP.spec_bind (obj.ks_set.spec s o v) fun s1 e1 => ?_
  subst e1
  have ho' : o.val < 223488 := by omega
  have h8 : o.val % 8 = 0 := by omega
  refine WP.spec_bind (hA.mask_irq a irq _) fun a1 _ => (WP.spec_ok _).2 ?_
  have w : WritesIn st s (L.wr s (wa (L.ksb s) o) v) (· = wa (L.ksb s) o) := writesIn_wr (ks_aligned q ho' h8)
  exact ⟨TabKeep.ofW hvr w fun b hb hb' => hvr.ks b (Or.inr hb') o ho' hb.symm,
    ArmVsK.ofW w fun _ _ hvr' _ b hb hv => hvr'.ks b hv o ho' hb.symm⟩

/-! ## The slots' capabilities -/

/-- (A64-S1A gen 41) The slot fact of an IrqControl invocation: every `OS` slot keeps its capability, except an empty
one that receives the handler. -/
def IrqSlots (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s r : S) : Prop :=
  ∀ z ∈ OS, capA st r z = capA st s z ∨ (capA st s z = .Null ∧ ∃ i, capA st r z = .IrqHandler i)

theorem IrqSlots.refl (s : S) : IrqSlots st OS s s := fun _ _ => Or.inl rfl

theorem IrqSlots.after {s q r : S} (keep : OSKeep st OS s q) (h : IrqSlots st OS q r) : IrqSlots st OS s r :=
  fun z hz => by rw [← keep.capA hz]; exact h z hz

/-! ## `invoke_irq_control` -/

set_option maxHeartbeats 4000000 in
/-- **`invoke_irq_control.armQ` exporting the slot fact** (A64-S1A gen 41). -/
theorem interrupt.invoke_irq_control.armS (hA : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hW : WinOK H.tcbs H.omega) {Ω' Sg' Scs' Vc' Ub' Pt' : Set U64}
    {Z' : U64 → Nat} {s0 s : S} (a : A) {irq y x : U64}
    (hvr : VrOK Ω' Sg' Scs' Z' OS Vc' Ub' (L.ksb s0) Pt') (hk : L.ksb s = L.ksb s0)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hap : IrqStApart OS (L.ksb s)) (hi : irq.val < 5376) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (V : VcCap st Vc OS s) (Q : PoolR st OS s0 s) (Z : ArmVsZ st H OS Vc s0 s ∧ FrC st OS s0 s)
    (hx : x ∈ OS) (hsc : capA st s x = .IrqControl) (hy : y ∈ OS) (hy0 : capA st s y = .Null)
    (hyB : y ∉ BufS H.tcbs) (hyE : y ∉ EptS H.tcbs) (hcd : ∃ z ∈ OS, CovZ (capA st s z) y) :
    interrupt.invoke_irq_control st ar s a irq y x ⦃ r => (SysL st H Cs OS ia ie r.1 ∧ SymL st H Cs r.1) ∧
      (∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' r.1) ∧
      VcCap st Vc OS r.1 ∧ PoolR st OS s0 r.1 ∧ ArmVsZ st H OS Vc s0 r.1 ∧ FrC st OS s0 r.1 ∧
      ArmVsK st H OS Vc s r.1 ∧ IrqSlots st OS s r.1 ⦄ := by
  unfold interrupt.invoke_irq_control
  refine WP.spec_bind (WP.spec_and (interrupt.set_irq_state.sysL hA hH hO a _ irq h hap hi B Y)
    (interrupt.set_irq_state.tabK (Vc := Vc) hA a _ irq h (by rw [hk]; exact hvr) hi)) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, k1, B1, Y1⟩, t1⟩
  try simp only [uncurry_apply_pair]
  unfold cdt.insert
  rw [capA_eq, bind_ok, k1.capA hx, hsc]
  obtain ⟨z, hz, hcz⟩ := hcd
  have Q1 : PoolR st OS s0 s1 := PoolR.keepT Q k1 t1.1
  have Z1 := ArmVsZ.thenK Z t1.2 k1
  have hk1 : L.ksb s1 = L.ksb s0 := t1.1.1.trans hk
  have hy0' : capA st s1 y = .Null := by rw [k1.capA hy]; exact hy0
  have hsc' : capA st s1 x = .IrqControl := by rw [k1.capA hx]; exact hsc
  have hxy : x ≠ y := fun e => by rw [e, hy0'] at hsc'; cases hsc'
  have hm : MdbS st OS s1 := B1.sys.stz.1.1.mdbS
  have V1 : VcCap st Vc OS s1 := V.keepO k1
  have hyc : obj.sext48 y = ok y := OSOK.canon hO hW hy
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (WP.spec_and (WP.spec_and (cdt.insert_with_cap.sysLI (i := irq) hH hO h1.bxi B1 Y1
      hx hy hyc
      hsc' hy0' hyB hyE ⟨z, hz, by rw [k1.capA hz]; exact hcz⟩)
    (cdt.insert_with_cap.lrF (nc := .IrqHandler irq) hO (LR.self s1) hx hy hxy hyc hsc' (fun h => by cases h)
      trivial (hm.lnk hO hx).2))
    (cdt.insert_with_cap.poolR (nc := .IrqHandler irq) hO hvr hk1 hm hx hy hxy hyc hsc' (fun h => by cases h)
      trivial (fun _ _ h => by cases h) (fun _ _ h => by cases h) (CapSrc.irq _ irq) hy0' Q1))
    (cdt.insert_with_cap.armVsZ (nc := .IrqHandler irq) hO hm hx hy hxy hyc hsc' (fun h => by cases h) trivial
      (fun _ _ _ _ _ _ _ _ _ h => by cases h) Z1))
    (cdt.insert_with_cap.armVsK (H := H) (Vc := Vc) (nc := .IrqHandler irq) hO hm hx hy hxy hyc hsc'
      (fun h => by cases h) trivial))
    (cdt.insert_with_cap.srcF (nc := .IrqHandler irq) hO hx hy hxy hsc' trivial (hm.lnk hO hx).2)) ?_
  rintro s2 ⟨⟨⟨⟨⟨hS2, w2, -, ed, -, -, ek, -⟩, q2⟩, z2⟩, K2⟩, full⟩
  have slots : IrqSlots st OS s s2 := IrqSlots.after k1 fun z hz => by
    by_cases e1 : z = y
    · subst e1
      exact Or.inr ⟨hy0', _, ed⟩
    by_cases e2 : z = x
    · subst e2
      refine Or.inl (full.elim (fun e => e.trans hsc'.symm) ?_)
      rintro ⟨_, _, _, _, _, bad, -⟩
      cases bad
    exact Or.inl (ek z hz e2 e1)
  refine (WP.spec_ok _).2 ⟨hS2, ⟨_, (W7.blk_of_capw h1 w2 fun _ h => h).1⟩, fun z hz => ?_, q2,
    z2.1, z2.2, t1.2.trans k1 K2, slots⟩
  by_cases e1 : z = y
  · rw [e1, ed]; exact fun _ h => by cases h
  by_cases e2 : z = x
  · subst e2
    refine full.elim (fun e => by rw [e.trans hsc'.symm]; exact V1 z hz) ?_
    rintro ⟨_, _, _, _, _, bad, -⟩
    cases bad
  · rw [ek z hz e2 e1]; exact V1 z hz

set_option maxHeartbeats 4000000 in
/-- **`invoke_irq_control` to `SysL ∧ SymL`, `BlkOK`, `VcCap` and `PoolR`** (module docstring). -/
theorem interrupt.invoke_irq_control.armQ (hA : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hW : WinOK H.tcbs H.omega) {Ω' Sg' Scs' Vc' Ub' Pt' : Set U64}
    {Z' : U64 → Nat} {s0 s : S} (a : A) {irq y x : U64}
    (hvr : VrOK Ω' Sg' Scs' Z' OS Vc' Ub' (L.ksb s0) Pt') (hk : L.ksb s = L.ksb s0)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hap : IrqStApart OS (L.ksb s)) (hi : irq.val < 5376) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (V : VcCap st Vc OS s) (Q : PoolR st OS s0 s) (Z : ArmVsZ st H OS Vc s0 s ∧ FrC st OS s0 s)
    (hx : x ∈ OS) (hsc : capA st s x = .IrqControl) (hy : y ∈ OS) (hy0 : capA st s y = .Null)
    (hyB : y ∉ BufS H.tcbs) (hyE : y ∉ EptS H.tcbs) (hcd : ∃ z ∈ OS, CovZ (capA st s z) y) :
    interrupt.invoke_irq_control st ar s a irq y x ⦃ r => (SysL st H Cs OS ia ie r.1 ∧ SymL st H Cs r.1) ∧
      (∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' r.1) ∧
      VcCap st Vc OS r.1 ∧ PoolR st OS s0 r.1 ∧ ArmVsZ st H OS Vc s0 r.1 ∧ FrC st OS s0 r.1 ∧
      ArmVsK st H OS Vc s r.1 ⦄ :=
  WP.spec_mono (interrupt.invoke_irq_control.armS hA hH hO hW a hvr hk h hap hi B Y V Q Z hx hsc hy hy0 hyB hyE hcd)
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-! ## The caller's restart -/

set_option maxHeartbeats 1000000 in
/-- **The caller's restart at the decode's state: `DelR ∧ PoolR`, every `OS` word kept** (module docstring). -/
theorem sched.set_thread_state.restartQ {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      DelR st H Cs OS Vc Ub Ac Ty ia ie s s1 ∧ PoolR st OS s s1 ∧ OSKeep st OS s s1 ∧ ArmVsK st H OS Vc s s1 ⦄ := by
  have er : tcb.restart_caller st s = sched.set_thread_state st s (L.curW s) sched.TS_RESTART := by
    unfold tcb.restart_caller; rw [cur_thread_ok, bind_ok]
  rw [← er]
  have h1 := Stalled.refl0 D
  have q1 := h1.bxi.1.choose_spec.choose_spec
  have hct : L.curW s ∈ H.tcbs := q1.curT
  exact WP.spec_mono (WP.spec_and (tcb.restart_caller.delRP I D P B Y h1 (DF.refl s) (DS.refl s) (VsKeep.refl s))
    (tcb.restart_caller.sts (q1.nodes _ q1.cur) (q1.tcbs _ hct)))
    fun s1 ⟨⟨⟨_, R1⟩, Q1, _⟩, w1⟩ => ⟨R1, Q1, stt_osk P.os q1 hct w1, ⟨w1.1, fun _ _ hvr _ => vsk_sts hvr q1 hct w1⟩⟩

/-! ## The IRQ control decode -/

set_option hygiene false in
/-- An error leaf with the state unchanged. -/
local macro "errQ" : tactic => `(tactic| (
  obtain ⟨q, t⟩ := ArmQIAt.ofPR (Vc := Vc) ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)
  first
  | exact (WP.spec_ok _).2 ⟨q, t, ArmVsK.refl s, IrqSlots.refl s⟩
  | (simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      error.illegal, error.truncated, error.range, error.invalid_cap, error.invalid_arg]
     exact (WP.spec_ok _).2 ⟨q, t, ArmVsK.refl s, IrqSlots.refl s⟩)))

set_option hygiene false in
/-- The target slot's lookup from the extra cap `c` (held by a nonzero extra slot, `ho`) and its empty check. -/
local macro "tgtQ" : tactic => `(tactic| (
  obtain ⟨x0, hx0m, hx00, hx0c⟩ := ho _ rfl
  have hx0 : x0 ∈ OS := P.ext x0 hx0m hx00
  refine WP.spec_bind (lookup_tgt_irq P.heap P.ty B.cn _ (RootOK.of_slot P.ty hx0 (by rw [capA_eq, hx0c]))
    ⟨x0, hx0, hx0c⟩ _ _) fun r hr => ?_
  rcases r with v | e
  swap
  · errQ
  obtain ⟨hv, hvc, hvB, hvE⟩ := hr v rfl
  obtain ⟨z, hz, hcz⟩ := SlotCov.covZ P.os P.ty B.sys.stz.1.1 hv hvc
  simp only [irq_branch_ok, bind_ok]
  refine WP.spec_bind (cdt.ensure_empty_slot.nullS s v) fun r1 hr1 => ?_
  rcases r1 with _ | e
  swap
  · errQ
  have hv0 := hr1 rfl
  simp only [irq_branch_ok, bind_ok]))

set_option hygiene false in
/-- The restart (at the decode's state) and the invocation, after an arch step. -/
local macro "invQ" : tactic => `(tactic| (
  refine WP.spec_bind (sched.set_thread_state.restartQ I D P B Y) fun s1 ⟨R1, Q1, k1, K1⟩ => ?_
  refine WP.spec_bind (Pₘ := fun _ => True) (by a64triv) fun a1 _ => ?_
  obtain ⟨Ac1, hb1⟩ := R1.jv.1.parts
  refine WP.spec_bind (interrupt.invoke_irq_control.armS hA P.heap P.os P.win a1 I.del.vr R1.jv.ksb hb1.blk
    (by rw [R1.jv.ksb]; exact hap) hi R1.sys R1.sym R1.vc Q1 ⟨K1.toZ, fun _ hf => FrUb.keepO hf k1⟩ P.src (by rw [k1.capA P.src]; exact hsc) hv
    (by rw [k1.capA hv]; exact hv0) hvB hvE ⟨z, hz, by rw [k1.capA hz]; exact hcz⟩) ?_
  rintro ⟨s2, a2⟩ ⟨h2, b2, v2, q2, z2, _, K2, S2⟩
  obtain ⟨q, t⟩ := ArmQIAt.ofPR h2 b2 (fun _ => v2) q2 z2.toVs
  exact (WP.spec_ok _).2 ⟨q, t, K1.trans k1 K2, IrqSlots.after k1 S2⟩))

/-- The decode's walk (MdbIrqC's `gicRL` with the `ArmQIAt` leaves). -/
syntax "gicRQ" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| gicRQ) => `(tactic| first
      | (refine WP.spec_bind (layout.irq.of.lt _ hmx) fun irq hi => ?_
         refine WP.spec_bind (P0.interrupt.is_irq_active.p0 st s irq hS) fun b _ => ?_
         refine spec_ite (fun _ => ?_) (fun _ => ?_)
         · errQ
         tgtQ
         invQ)
      | (refine WP.spec_bind (hM a) fun mx hmx0 => ?_
         refine spec_ite (fun hgt => ?_) (fun hgt => ?_)
         · errQ
         have hmx := le1019_of hgt hmx0
         gicRQ)
      | (refine spec_ite (fun _ => ?_) (fun _ => ?_) <;> gicRQ)
      | (refine WP.spec_bind (P0.obj.ks_get.p0 st s _ hS) fun _ _ => ?_; gicRQ)
      | (refine WP.spec_bind (interrupt.extra0.held s extra) fun o ho => ?_
         rcases o with _ | c <;> gicRQ)
      | (refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun _ _ => ?_; gicRQ)
      | (refine WP.spec_bind (Pₘ := fun _ => True) (by a64triv) fun ⟨_, _, _⟩ _ => ?_; gicRQ)
      | (refine WP.spec_bind (Pₘ := fun _ => True) (by a64triv) fun _ _ => ?_; gicRQ)
      | errQ)

set_option maxHeartbeats 4000000 in
/-- **`decode_irq_control_msi.armQAt` exporting the slot fact** (A64-S1A gen 41). -/
theorem interrupt.decode_irq_control_msi.armSAt (hA : P0.ArchTotal ar) {s : S}
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hsc : capA st s slot = .IrqControl) (a : A) (len buf : U64) :
    interrupt.decode_irq_control_msi st ar s a len slot buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ IrqSlots st OS s s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hap : IrqStApart OS (L.ksb s) := I.del.irqSt
  unfold interrupt.decode_irq_control_msi
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_bind (interrupt.extra0.held s extra) fun o ho => ?_
  rcases o with _ | c
  · errQ
  try dsimp only
  split
  swap
  · errQ
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun n _ => ?_
  iterate 4
    refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun _ _ => ?_
  try simp only [lift, bind_ok]
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun cpu _ => ?_
  split
  · step as ⟨i1, _⟩
    errQ
  rename_i hn
  have hn' : n.val < 256 := by simp only [layout.irq.NUM_LPIS, ge_iff_le, not_le] at hn; scalar_tac
  refine WP.spec_bind (P0.obj.ks_get.p0 st s _ hS) fun nn _ => ?_
  split
  · errQ
  refine WP.spec_bind P0.Consts.layout.irq.LPI_BASE.spec fun i2 ei2 => ?_
  subst ei2
  step as ⟨irq, eirq⟩
  have hi : irq.val < 5376 := by scalar_tac
  refine WP.spec_bind (P0.interrupt.is_irq_active.p0 st s irq hS) fun b _ => ?_
  split
  · errQ
  tgtQ
  refine WP.spec_bind (hA.msi_map a _ _ _ _) ?_
  rintro ⟨i3, a1⟩ _
  try simp only [uncurry_apply_pair]
  try dsimp only
  split
  · refine WP.spec_bind (sched.set_thread_state.restartQ I D P B Y) fun s1 ⟨R1, Q1, k1, K1⟩ => ?_
    obtain ⟨Ac1, hb1⟩ := R1.jv.1.parts
    refine WP.spec_bind (interrupt.invoke_irq_control.armS hA P.heap P.os P.win a1 I.del.vr R1.jv.ksb hb1.blk
      (by rw [R1.jv.ksb]; exact hap) hi R1.sys R1.sym R1.vc Q1 ⟨K1.toZ, fun _ hf => FrUb.keepO hf k1⟩ P.src (by rw [k1.capA P.src]; exact hsc) hv
      (by rw [k1.capA hv]; exact hv0) hvB hvE ⟨z, hz, by rw [k1.capA hz]; exact hcz⟩) ?_
    rintro ⟨s2, a2⟩ ⟨h2, b2, v2, q2, z2, _, K2, S2⟩
    obtain ⟨q, t⟩ := ArmQIAt.ofPR h2 b2 (fun _ => v2) q2 z2.toVs
    exact (WP.spec_ok _).2 ⟨q, t, K1.trans k1 K2, IrqSlots.after k1 S2⟩
  all_goals errQ

set_option maxHeartbeats 4000000 in
/-- **`decode_irq_control_msi` to `ArmQIAt ∧ TabKeepOrZero`** (`GetMSI`; MdbIrqC's `decode_irq_control_msi.sysL`
walk). -/
theorem interrupt.decode_irq_control_msi.armQAt (hA : P0.ArchTotal ar) {s : S}
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hsc : capA st s slot = .IrqControl) (a : A) (len buf : U64) :
    interrupt.decode_irq_control_msi st ar s a len slot buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ :=
  WP.spec_mono (interrupt.decode_irq_control_msi.armSAt hA I D P B Y hsc a len buf) fun r h => by
    obtain ⟨_, _, _⟩ := r
    exact ⟨h.1, h.2.1, h.2.2.1⟩

set_option maxHeartbeats 4000000 in
/-- **`decode_irq_control.armQAt` exporting the slot fact** (A64-S1A gen 41). -/
theorem interrupt.decode_irq_control.armSAt (hA : P0.ArchTotal ar) (hM : MaxSpi ar) {s : S}
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hsc : capA st s slot = .IrqControl) (a : A) (lbl len buf : U64) :
    interrupt.decode_irq_control st ar s a lbl len slot buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ IrqSlots st OS s s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hap : IrqStApart OS (L.ksb s) := I.del.irqSt
  unfold interrupt.decode_irq_control
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · exact interrupt.decode_irq_control_msi.armSAt hA I D P B Y hsc a len buf
  rw [cur_thread_ok, bind_ok]
  gicRQ

set_option maxHeartbeats 4000000 in
/-- **`decode_irq_control` to `ArmQIAt ∧ TabKeepOrZero`** (module docstring; [P] `MaxSpi`). -/
theorem interrupt.decode_irq_control.armQAt (hA : P0.ArchTotal ar) (hM : MaxSpi ar) {s : S}
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hsc : capA st s slot = .IrqControl) (a : A) (lbl len buf : U64) :
    interrupt.decode_irq_control st ar s a lbl len slot buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ :=
  WP.spec_mono (interrupt.decode_irq_control.armSAt hA hM I D P B Y hsc a lbl len buf) fun r h => by
    obtain ⟨_, _, _⟩ := r
    exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **`irqCtl_armQIAt` exporting the slot fact** (A64-S1A gen 41). -/
theorem syscall.decode_invocation.irqCtl_armSAt (hA : P0.ArchTotal ar) (hM : MaxSpi ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .IrqControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok .IrqControl) (a : A) (lbl len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .IrqControl blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ IrqSlots st OS s s' ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  exact interrupt.decode_irq_control.armSAt hA hM I D P B Y (okinj ((capA_eq s slot).symm.trans hcap)) a lbl len buf

/-- **The IrqControl arm of `decode_invocation` to `ArmQIAt ∧ TabKeepOrZero`** (every label; [P] `MaxSpi`). -/
theorem syscall.decode_invocation.irqCtl_armQIAt (hA : P0.ArchTotal ar) (hM : MaxSpi ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .IrqControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok .IrqControl) (a : A) (lbl len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .IrqControl blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.irqCtl_armSAt hA hM I D P B Y hcap a lbl len blk call don fp buf)
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
