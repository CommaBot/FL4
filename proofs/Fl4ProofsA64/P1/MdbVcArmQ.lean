/-
P1 (aarch64, gen 154): **the VCPU-object arms to `ArmQIAt ∧ TabKeepOrZero`** (Architect ruling of 12:44Z, item 2) on
MdbRunQ's frame: a MdbLiveX `DFB (curW s) ∅ (VcW Vc)` step (the stall, the caller's restart, VCPU words of the
invoked VCPU) closed through MdbRunF's `RunW` (`dfbv_runW`), MdbLiveX's `SysL.dfB` (VCPU words are words of
`Ω \ Sg` off the `OS` slots: `VcTy.w`, `VcOK.os`) and MdbRunQ's `ArmQIAt.ofRunW0`.

* **`ArmQIAt.ofDFBv`**: the close.
* **`vcpu.decode_ack_vppi.vq`** (AckVPPI: `stall_vcpu`, the caller's restart, the `VPPI_MASKED` word) and
  **`syscall.decode_invocation.ackVppi_armQIAt`**.
* **`VQ`** (the carry: `BlkOK ∧` that `DFB` step), `VQ.wr` / `VQ.regSet` / `VQ.sync`; **`vcpu.decode_write_reg.vq`**,
  **`vcpu.decode_inject_irq.vq`** (QueueDecVcpuRegA's walks over `VQ`) and **`syscall.decode_invocation.vcWr_armQIAt`**.
* Not here: SetTCB (writes the target thread's bound-VCPU word, offset 3664, outside MdbRunF's `RunW`), ReadState /
  WriteState (owed, gen 155).

(A64-S1A gen 40, Architect ruling for gen 40, R3) `ArmQIAt.ofDFBv`, `ackVppi_armQIAt` and `vcWr_armQIAt` also post
`ArmVsK` (last conjunct; MdbRunQ's `ofRunW0`).

Named premises: none. Case facts: none new (`DelIn`, `HeapKsOff`; `vc ∈ Vc` by `DelIn.vcc` at the invoked slot).
-/
import Fl4ProofsA64.P1.MdbRunQ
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

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat} {sd : S}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **A `DFB c ∅ (VcW Vc)` word is a `RunW` word.** -/
theorem dfbv_runW {s0 : S} {b : U64}
    (h : DfW st H.tcbs Cs H.frame H.scBits ∅ s0 b ∨ VcW Vc b) : RunW st H Cs Vc OS sd s0 b := by
  rcases h with ((⟨y, hy, K, h1, h2, h3, h4, e⟩ | hn | hs | ⟨c, hc, -⟩ | ⟨e, he, -⟩) | ⟨o, ho, -⟩) | hv
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨y, hy, K, h1, h2, h3, h4, e⟩)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl hn))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hs)))))
  · exact absurd hc (Set.notMem_empty c)
  · exact absurd he (Set.notMem_empty e)
  · exact absurd ho (Set.notMem_empty _)
  · exact Or.inl (Or.inl (Or.inr (Or.inr hv)))

/-- **The close of a VCPU-word `DFB` step** (module docstring). -/
theorem ArmQIAt.ofDFBv {s s' : S} {cap : capability.Cap} {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Ac' : Set U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (d : DFB st H Cs (L.curW s) ∅ (VcW Vc) s s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' := by
  have hS := SysL.dfB P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) (fun b hb => (I.vty.w hb).2)
    (fun x hx b h1 h2 hv => I.del.vc.os b hv ⟨x, hx, h1, h2⟩) B Y d
  have A' := ArmQIAt.ofRunW0 I B hks P.core0 D.bxi.blk (d.w.mono fun b hb => dfbv_runW hb) hS hb
  exact ⟨A'.1, A'.2.1.toDel, A'.2.2⟩

set_option maxHeartbeats 2000000 in
/-- **AckVPPI is a VCPU-word `DFB` step keeping `BlkOK`** (module docstring). -/
theorem vcpu.decode_ack_vppi.vq (hA : P0.ArchTotal ar) {s : S} {vc : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (hw : VcWords H.omega H.frame vc) (hvc : vc ∈ Vc) (hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame) (a : A)
    (len buf : U64) :
    vcpu.decode_ack_vppi st ar s a vc len buf ⦃ r => DFB st H Cs (L.curW s) ∅ (VcW Vc) s r.2.1 ∧
      ∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have E0 : DFB st H Cs (L.curW s) ∅ (VcW Vc) s s ∧
      ∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s :=
    ⟨DFB.ofDF (DF.refl _), Ac, D.bxi.blk⟩
  unfold vcpu.decode_ack_vppi
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · simp only [error.truncated, bind_ok]; exact (WP.spec_ok _).2 E0
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun irq _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · simp only [error.invalid_arg, bind_ok]; exact (WP.spec_ok _).2 E0
  refine WP.spec_bind (vcpu.stall_vcpu.stD hA (Stalled.refl0 D) (DF.refl s)) ?_
  rintro ⟨s1, a1⟩ ⟨h1, d1⟩
  try simp only [uncurry_apply_pair]
  have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by
    rw [stA_eq, h1.fld _ hct _ (by simp) (by simp), ← stA_eq]; exact D.run
  refine WP.spec_bind (WP.spec_and (sched.set_thread_state.dfR s1 (L.curW s) h1.bxi.blk hct run1)
    (sched.set_thread_state.restart_blk (Es := ∅) s1 (L.curW s) h1.bxi.blk hct (runnable_ok run1).1
      (runnable_ok run1).2)) fun s2 hs2 => ?_
  obtain ⟨⟨h2, fw2, l2⟩, -⟩ := hs2
  have d2 : DF st H Cs (L.curW s) ∅ s s2 := d1.trans (DF.ofKL fw2 l2 (tc_le _ _))
  simp only [lift, bind_ok, L.read_eq, L.write_eq]
  have hx := hw vcpu.VPPI_MASKED (by simp [vcpu.VPPI_MASKED]) (by simp [vcpu.VPPI_MASKED])
  have w3 := writesIn_wr (st := st) (s := s2)
    (v := L.mem s2 (wa vc vcpu.VPPI_MASKED) &&& ~~~1#u64) hx.1
  have b3 := (blk_of_capw h2 w3 fun b e => by subst e; exact Or.inr ⟨hx.2.1, hx.2.2⟩).1
  have d3 : DFB st H Cs (L.curW s) ∅ (VcW Vc) s2 (L.wr s2 (wa vc vcpu.VPPI_MASKED)
      (L.mem s2 (wa vc vcpu.VPPI_MASKED) &&& ~~~1#u64)) :=
    DFB.ofBw (LvC.of_blk h2) (w3.mono fun b e => by
      rw [e]; exact vcw_of hvc (by simp [vcpu.VPPI_MASKED]) (by simp [vcpu.VPPI_MASKED]))
      hWv
  exact (WP.spec_ok _).2 ⟨(DFB.ofDF d2).trans d3, Ac, b3⟩

/-! ## VCPU word steps behind a restart -/

/-- **The VCPU-arm carry**: `BlkOK` and a VCPU-word `DFB c` step from `s`. -/
def VQ (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Vc Ac : Set U64) (c : U64) (s x : S) : Prop :=
  BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x ∧ DFB st H Cs c ∅ (VcW Vc) s x

section vq
variable {c vc : U64} {s : S}

theorem VQ.fin {x : S} (p : VQ st H Cs Vc Ac c s x) : DFB st H Cs c ∅ (VcW Vc) s x ∧
    ∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' x :=
  ⟨p.2, Ac, p.1⟩

theorem VQ.wr (hw : VcWords H.omega H.frame vc) (hvc : vc ∈ Vc)
    (hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame) {x : S} (p : VQ st H Cs Vc Ac c s x) {o v : U64}
    (ho : o.val < 4096) (h8 : o.val % 8 = 0) : VQ st H Cs Vc Ac c s (L.wr x (wa vc o) v) := by
  have hx := hw o ho h8
  have w := writesIn_wr (st := st) (s := x) (v := v) hx.1
  exact ⟨(blk_of_capw p.1 w fun b e => by subst e; exact Or.inr ⟨hx.2.1, hx.2.2⟩).1,
    p.2.trans (DFB.ofBw (LvC.of_blk p.1) (w.mono fun b e => by rw [e]; exact vcw_of hvc ho h8) hWv)⟩

theorem VQ.regSet (hw : VcWords H.omega H.frame vc) (hvc : vc ∈ Vc)
    (hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame) {x : S} {idx v : U64} (p : VQ st H Cs Vc Ac c s x)
    (hi : idx.val < 64) : vcpu.reg_set st x vc idx v ⦃ VQ st H Cs Vc Ac c s ⦄ :=
  vcpu.reg_set.of_wr hi fun _ _ ho h8 => VQ.wr hw hvc hWv p ho h8

set_option maxHeartbeats 2000000 in
theorem VQ.sync (hw : VcWords H.omega H.frame vc) (hvc : vc ∈ Vc)
    (hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame) {x : S} {lrs : U64} {g : Bool}
    (p : VQ st H Cs Vc Ac c s x) (hl : lrs.val ≤ 64) :
    vcpu.sync_vgic_status st x vc lrs g ⦃ VQ st H Cs Vc Ac c s ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold vcpu.sync_vgic_status
  refine WP.spec_bind (Pₘ := fun _ => True)
    (WP.spec_mono (P0.vcpu.sync_vgic_status_loop.p0 st x vc lrs g 0#u64 0#u64 0#u64 false 0#u64 hS hl
      (by simp)) fun _ _ => trivial) ?_
  rintro ⟨elrsr, eisr, vl, hp⟩ -
  try simp only [uncurry_apply_pair]
  refine WP.spec_bind (P0.vcpu.reg_get.p0 st x vc _ hS) fun hcr _ => ?_
  refine WP.spec_bind (P0.vcpu.reg_get.p0 st x vc _ hS) fun vmcr _ => ?_
  simp only [lift, bind_ok]
  repeat' (first
    | exact VQ.regSet hw hvc hWv (p := by assumption) (by
        simp [fl4_abi.consts.vcpu_reg.VGIC_MISR])
    | (refine WP.spec_bind (VQ.regSet hw hvc hWv (p := by assumption) (by
        simp [fl4_abi.consts.vcpu_reg.VGIC_ELRSR, fl4_abi.consts.vcpu_reg.VGIC_EISR])) fun _ _ => ?_)
    | (refine WP.spec_bind (Pₘ := fun _ => True) (by p0_split) fun _ _ => ?_))

end vq

set_option hygiene false in
/-- An error leaf with the state unchanged. -/
local macro "errV" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 E0
  | (simp only [bind_ok, bind_tc_ok, lift, error.illegal, error.truncated, error.range, error.invalid_arg]
     first | exact E0 | exact (WP.spec_ok _).2 E0))

set_option hygiene false in
/-- The caller's restart from a `Stalled ∧ DF` state `h1`, `d1`: the carry `p2`. -/
local macro "rsV" : tactic => `(tactic| (
  have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by
    rw [stA_eq, h1.fld _ hct _ (by simp) (by simp), ← stA_eq]; exact D.run
  refine WP.spec_bind (WP.spec_and (sched.set_thread_state.dfR s1 (L.curW s) h1.bxi.blk hct run1)
    (sched.set_thread_state.restart_blk (Es := ∅) s1 (L.curW s) h1.bxi.blk hct (runnable_ok run1).1
      (runnable_ok run1).2)) fun s2 hs2 => ?_
  obtain ⟨⟨h2, fw2, l2⟩, -⟩ := hs2
  have p2 : VQ st H Cs Vc Ac (L.curW s) s s2 := ⟨h2, DFB.ofDF (d1.trans (DF.ofKL fw2 l2 (tc_le _ _)))⟩))

set_option hygiene false in
/-- The stall of the VCPU (`h1`, `d1`). -/
local macro "stV" : tactic => `(tactic| (
  refine WP.spec_bind (vcpu.stall_vcpu.stD hA (Stalled.refl0 D) (DF.refl s)) ?_
  rintro ⟨s1, a1⟩ ⟨h1, d1⟩
  try simp only [uncurry_apply_pair]))

set_option hygiene false in
/-- WriteReg's tail after the restart (`p2`). -/
local macro "wrTailV" : tactic => `(tactic| (
  refine WP.spec_bind (Pₘ := fun _ => True) (by p0_split) fun v _ => ?_
  refine WP.spec_bind (VQ.regSet hw hvc hWv p2 hf) fun s3 p3 => ?_
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · exact WP.spec_bind (VQ.sync hw hvc hWv p3 (by omega)) fun s4 p4 => (WP.spec_ok _).2 p4.fin
  refine spec_ite (fun _ => ?_) (fun _ => (WP.spec_ok _).2 p3.fin)
  exact WP.spec_bind (VQ.sync hw hvc hWv p3 (by omega)) fun s4 p4 => (WP.spec_ok _).2 p4.fin))

set_option maxHeartbeats 2000000 in
/-- **WriteReg is a VCPU-word `DFB` step keeping `BlkOK`** (QueueDecVcpuRegA's `decode_write_reg.dec` walk). -/
theorem vcpu.decode_write_reg.vq (hA : P0.ArchTotal ar) {s : S} {vc : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (hw : VcWords H.omega H.frame vc) (hvc : vc ∈ Vc) (hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame) (a : A)
    (len buf : U64) :
    vcpu.decode_write_reg st ar s a vc len buf ⦃ r => DFB st H Cs (L.curW s) ∅ (VcW Vc) s r.2.1 ∧
      ∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have E0 : DFB st H Cs (L.curW s) ∅ (VcW Vc) s s ∧
      ∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s :=
    ⟨DFB.ofDF (DF.refl _), Ac, D.bxi.blk⟩
  unfold vcpu.decode_write_reg
  refine spec_ite (fun _ => by errV) (fun _ => ?_)
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun field _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun val _ => ?_
  refine spec_ite (fun _ => by errV) (fun hn => ?_)
  have hf := vcpu.field_lt hn
  refine WP.spec_bind (P0.vcpu.is_readonly_reg.p0 _) fun b _ => ?_
  refine spec_ite (fun _ => by errV) (fun _ => ?_)
  refine WP.spec_bind (P0.vcpu.num_lrs.p0 ar a hA) fun lrs hl => ?_
  refine WP.spec_bind (hA.vcpu_gic_version a) fun gv _ => ?_
  refine spec_ite (fun hge => ?_) (fun _ => ?_)
  · refine WP.spec_bind (Pₘ := fun _ => True)
      (WP.spec_mono (UScalar.sub_spec (by scalar_tac)) fun _ _ => trivial) fun i _ => ?_
    refine spec_ite (fun _ => by errV) (fun _ => ?_)
    refine WP.spec_bind (P0.vcpu.sanitize_vgic_lr.p0 _ _) fun o _ => ?_
    rcases o with _ | san
    · errV
    try dsimp only
    stV
    rsV
    refine WP.spec_bind (VQ.regSet hw hvc hWv p2 hf) fun s3 p3 => ?_
    exact WP.spec_bind (VQ.sync hw hvc hWv p3 (by omega)) fun s4 p4 => (WP.spec_ok _).2 p4.fin
  stV
  rsV
  refine spec_ite (fun _ => by wrTailV) (fun _ => ?_)
  refine WP.spec_bind (P0.vcpu.is_vgic_ap1r.p0 _) fun b1 _ => ?_
  refine spec_ite (fun _ => (WP.spec_ok _).2 p2.fin) (fun _ => by wrTailV)

set_option hygiene false in
/-- InjectIRQ's body after the checks: the stall, the list register read, the restart, the write, the resync. -/
local macro "injV" : tactic => `(tactic| (
  stV
  refine WP.spec_bind (P0.vcpu.reg_get.p0 st s1 vc _ hS) fun cur _ => ?_
  refine WP.spec_bind (P0.vcpu.lr_is_empty.p0 _ _) fun b _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => (WP.spec_ok _).2 ⟨DFB.ofDF d1, Ac, h1.bxi.blk⟩)
  refine WP.spec_bind (Pₘ := fun _ => True) (by p0_split) fun lr _ => ?_
  rsV
  refine WP.spec_bind (VQ.regSet hw hvc hWv p2 (vcpu.lr_idx_lt hix hl)) fun s3 p3 => ?_
  exact WP.spec_bind (VQ.sync hw hvc hWv p3 (by omega)) fun s4 p4 => (WP.spec_ok _).2 p4.fin))

set_option maxHeartbeats 4000000 in
/-- **InjectIRQ is a VCPU-word `DFB` step keeping `BlkOK`** (QueueDecVcpuRegA's `decode_inject_irq.dec` walk). -/
theorem vcpu.decode_inject_irq.vq (hA : P0.ArchTotal ar) {s : S} {vc : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (hw : VcWords H.omega H.frame vc) (hvc : vc ∈ Vc) (hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame) (a : A)
    (len buf : U64) :
    vcpu.decode_inject_irq st ar s a vc len buf ⦃ r => DFB st H Cs (L.curW s) ∅ (VcW Vc) s r.2.1 ∧
      ∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have E0 : DFB st H Cs (L.curW s) ∅ (VcW Vc) s s ∧
      ∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s :=
    ⟨DFB.ofDF (DF.refl _), Ac, D.bxi.blk⟩
  unfold vcpu.decode_inject_irq
  refine spec_ite (fun _ => by errV) (fun _ => ?_)
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun mr0 _ => ?_
  simp only [lift, bind_ok]
  refine WP.spec_bind (Pₘ := fun _ => True) (by p0_split) fun _ _ => ?_
  refine WP.spec_bind (Pₘ := fun _ => True) (by p0_split) fun _ _ => ?_
  refine WP.spec_bind (Pₘ := fun _ => True) (by p0_split) fun _ _ => ?_
  refine WP.spec_bind (P0.vcpu.num_lrs.p0 ar a hA) fun lrs hl => ?_
  refine WP.spec_bind (hA.vcpu_gic_version a) fun gv _ => ?_
  refine spec_ite (fun _ => by errV) (fun hix => ?_)
  refine spec_ite (fun _ => by errV) (fun _ => ?_)
  refine spec_ite (fun _ => ?_) (fun _ => by injV)
  refine spec_ite (fun _ => ?_) (fun _ => by errV)
  refine spec_ite (fun _ => by injV) (fun _ => by errV)

local macro "lbl_neV" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.ARMVCPUSetTCB, fl4_abi.label.ARMVCPUInjectIRQ, fl4_abi.label.ARMVCPUReadReg,
    fl4_abi.label.ARMVCPUWriteReg, fl4_abi.label.ARMVCPUAckVPPI, fl4_abi.label.ARMVCPUReadState,
    fl4_abi.label.ARMVCPUWriteState, fl4_abi.label.ARMVCPURun]))

/-- **`ackVppi_armQIAt` exporting the slot fact** (A64-S1A gen 41). -/
theorem syscall.decode_invocation.ackVppi_armSAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {vc : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Vcpu vc))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.ARMVCPUAckVPPI)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Vcpu vc) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ := by
  have hvc : vc ∈ Vc := I.vcc slot P.src vc (by rw [capA_eq] at hcap; exact okinj hcap)
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  unfold vcpu.decode
  iterate 4
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_neV
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact WP.spec_mono (vcpu.decode_ack_vppi.vq hA D (I.vty.obj vc hvc).1 hvc (fun b hb => (I.vty.w hb).2) a len buf)
    fun r d => by
      obtain ⟨_, s', a'⟩ := r
      obtain ⟨Ac', hb'⟩ := d.2
      have arm := ArmQIAt.ofDFBv I D P B Y hks d.1 hb'
      exact ⟨arm.1, arm.2.1, arm.2.2, DFB.osk P.os D.bxi.blk
        (fun x hx b h1 h2 hv => I.del.vc.os b hv ⟨x, hx, h1, h2⟩) d.1⟩

/-- **The `Vcpu` arm of `decode_invocation` at AckVPPI to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem syscall.decode_invocation.ackVppi_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {vc : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Vcpu vc))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.ARMVCPUAckVPPI)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Vcpu vc) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.ackVppi_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

/-- **`vcWr_armQIAt` exporting the slot fact** (A64-S1A gen 41). -/
theorem syscall.decode_invocation.vcWr_armSAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {vc : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Vcpu vc))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.ARMVCPUWriteReg ∨ lbl = fl4_abi.label.ARMVCPUInjectIRQ)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Vcpu vc) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ := by
  have hvc : vc ∈ Vc := I.vcc slot P.src vc (by rw [capA_eq] at hcap; exact okinj hcap)
  have hw : VcWords H.omega H.frame vc := (I.vty.obj vc hvc).1
  have hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => (I.vty.w hb).2
  have cl : ∀ (r : (core.result.Result Unit error.Exc) × S × A),
      (DFB st H Cs (L.curW s) ∅ (VcW Vc) s r.2.1 ∧
        ∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' r.2.1) →
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ ArmVsK st H OS Vc s r.2.1 ∧
        OSKeep st OS s r.2.1 := fun r d => by
    obtain ⟨Ac', hb'⟩ := d.2
    have arm := ArmQIAt.ofDFBv I D P B Y hks d.1 hb'
    exact ⟨arm.1, arm.2.1, arm.2.2, DFB.osk P.os D.bxi.blk (fun x hx b h1 h2 hv => I.del.vc.os b hv ⟨x, hx, h1, h2⟩) d.1⟩
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  unfold vcpu.decode
  refine spec_ite (fun hc => absurd hc ?_) fun _ => ?_
  · rcases hl with rfl | rfl <;> lbl_neV
  rcases hl with rfl | rfl
  · iterate 2
      refine spec_ite (fun hc => absurd hc.symm ?_) fun _ => ?_
      · lbl_neV
    refine spec_ite (fun _ => ?_) fun hc => absurd rfl hc
    exact WP.spec_mono (vcpu.decode_write_reg.vq hA D hw hvc hWv a len buf) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact cl _ d
  · refine spec_ite (fun _ => ?_) fun hc => absurd rfl hc
    exact WP.spec_mono (vcpu.decode_inject_irq.vq hA D hw hvc hWv a len buf) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact cl _ d

/-- **The `Vcpu` arm at WriteReg / InjectIRQ to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem syscall.decode_invocation.vcWr_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {vc : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Vcpu vc))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.ARMVCPUWriteReg ∨ lbl = fl4_abi.label.ARMVCPUInjectIRQ)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Vcpu vc) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.vcWr_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
