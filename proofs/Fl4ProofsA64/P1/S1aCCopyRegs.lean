/-
P1 (aarch64, A64-P1 completion, stage 1 (a10)): **TCB CopyRegisters keeps every capability** (tcb.rs
`decode_copy_registers`, `copy_registers`).

* **`obj.Tcb.set_reg.dmr`**: a register write from a `BlkOK` state is a MdbSspBind `DMR p q` step (any `p`, `q`):
  MdbRegL's `set_reg.dfX` (its `K8` footprint, no SC word) and MdbLiveF's `regW_lv` (no liveness word), so MdbSigL's
  `DMD.ofNone`; `BlkOK` by QueueDecTcb's `blk_rf`.
* **`tcb.copy_registers_loop0/1/2.dmr`**: the copy loops keep `BlkOK` and stay one `DMR p q` step.
* **`tcb.copy_registers.dmr`**: after the caller's restart (a `DelR` / `RsR` state), the whole `copy_registers`
  (the optional `suspend src` by MdbSusQ's `sched.suspend.dmr`, the optional `restart dest` by S1aCRestart's
  `sched.restart.dm`, the copy loops, the `NEXT_IP` write, S1aCRegs' `resched.dm`) is one `DMR dest src` step over
  MdbSspTail's `SusW`, from `BlkOK` to `BlkOK`.
* Tops: **`tcb.decode_copy_registers.armSAt`** (the second stall by MdbVcRdL's `Stalled.stallD`, QueueVcTyThr's
  `remote_tcb_stall.ds` and `vsk_node`; MdbHiVsArm's `restart_caller.delRP` / `armVsK`; then `SysL.dfMDR` with both
  threads named by `OS` slots, `ArmQIAt.ofSusW`, `ArmVsK.ofSusW` and `ArmQIAt.transZ`, as MdbRegRQ's ReadRegisters),
  **`tcb.decode.copyRegsSAt`**, **`syscall.decode_invocation.copyRegs_armS`** (the `*_armS` shape).

Named premises: [P] `P0.ArchTotal`. Case facts: none new (`DelIn`, `HeapKsOff`, the invoked slot's cap).
-/
import Fl4ProofsA64.P1.S1aCRegs
import Fl4ProofsA64.P1.MdbRegRQ

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- A `K8` word with no SC is a `K8` word with the heap's SCs. -/
theorem kw8_scs {s0 : S} {b : U64} (h : K8.KW st H.tcbs Cs H.frame ∅ H.scBits ∅ s0 b) :
    K8.KW st H.tcbs Cs H.frame H.scs H.scBits ∅ s0 b := by
  rcases h with h | h | h | ⟨c, hc, -⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact absurd hc (Set.notMem_empty c)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- The empty `DMR p q` step. -/
theorem DMR.refl' (p q : U64) {s : S} (VR : ValidReplies st H s) (Y : SymL st H Cs s) :
    DMR st H Cs Vc p q s s :=
  ⟨WritesIn.refl _ _, fun _ _ _ h => h, rfl, rfl, VR, Y⟩

/-- **A register write is a `DMR p q` step** (module docstring). -/
theorem obj.Tcb.set_reg.dmr {p q : U64} {s : S} (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) {t r v : U64} (ht : t ∈ H.tcbs) (hr : r.val < 384) :
    obj.Tcb.set_reg st t s r v ⦃ s' => (BK s') ∧ DMR st H Cs Vc p q s s' ⦄ := by
  have C := LvC.of_blk h
  refine WP.spec_mono (WP.spec_and (obj.Tcb.set_reg.dfX (c := 0#u64) (Ko := ∅) (v := v) C ht hr)
    (regW_lv C (v := v) ht hr)) ?_
  rintro s' ⟨⟨d, w⟩, g⟩
  have f : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits ∅ s s' := K8.Foot.d (d.w.mono fun b hb => by
    rcases hb with hb | ⟨o, ho, -⟩
    · exact kw8_scs hb
    · exact absurd ho (Set.notMem_empty _))
  exact ⟨(blk_rf h w).1, DMV.toR (DMD.toV (q := q) (DMD.ofNone (p := p) h h0 Y VR f g))⟩

set_option maxHeartbeats 1000000 in
theorem tcb.copy_registers_loop0.dmr {p q : U64} {s0 s : S} {dest src i : U64} (h0 : H 0#u64 = none)
    (hd : dest ∈ H.tcbs) (h : (BK s) ∧ DMR st H Cs Vc p q s0 s) :
    tcb.copy_registers_loop0 st s dest src i ⦃ s' => (BK s') ∧ DMR st H Cs Vc p q s0 s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.copy_registers_loop0
  apply loop.spec_decr_nat (measure := fun y => 17 - y.2.val)
    (inv := fun y => (BK y.1) ∧ DMR st H Cs Vc p q s0 y.1)
  · rintro ⟨s1, j⟩ h1
    simp only at h1
    try dsimp only
    unfold tcb.copy_registers_loop0.body
    try dsimp only
    split
    swap
    · exact (WP.spec_ok _).2 h1
    rename_i hj
    have hj' : j.val < 17 := by simpa [tcb.N_FRAME, tcb.N_GP] using hj
    simp only [lift, bind_ok]
    have hl : (UScalar.cast .Usize j : Usize).val < regs.FRAME_REGISTERS.val.length := by
      rw [regs.FRAME_REGISTERS.property]; rw [cast_usize_small (by omega)]; simp; omega
    refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec _ _ hl) fun r hr => ?_
    have hr' : r.val < 384 := by
      rw [hr]; unfold regs.FRAME_REGISTERS
      exact regs_lt _ _ (by simp [layout.reg.FAULT_IP, layout.reg.SP_EL0, layout.reg.SPSR_EL1, layout.reg.X0, layout.reg.X1, layout.reg.X2, layout.reg.X3, layout.reg.X4, layout.reg.X5, layout.reg.X6, layout.reg.X7, layout.reg.X8, layout.reg.X16, layout.reg.X17, layout.reg.X18, layout.reg.X29, layout.reg.X30]) _ (List.getElem_mem _)
    refine WP.spec_bind (P0.obj.Tcb.reg.p0 st src s1 _ hS) fun v _ => ?_
    refine WP.spec_bind (P0.regs.sanitise_for_tcb.p0 st s1 dest r v hS) fun v5 _ => ?_
    refine WP.spec_bind (obj.Tcb.set_reg.dmr (Vc := Vc) (p := p) (q := q) (v := v5) h1.1 h0 h1.2.sym h1.2.vr hd hr')
      fun s2 ⟨b2, d2⟩ => ?_
    step as ⟨j2, hj2⟩
    exact ⟨b2, h1.2.trans d2, by omega⟩
  · exact h

set_option maxHeartbeats 1000000 in
theorem tcb.copy_registers_loop1.dmr {p q : U64} {s0 s : S} {dest src i : U64} (h0 : H 0#u64 = none)
    (hd : dest ∈ H.tcbs) (h : (BK s) ∧ DMR st H Cs Vc p q s0 s) :
    tcb.copy_registers_loop1 st s dest src i ⦃ s' => (BK s') ∧ DMR st H Cs Vc p q s0 s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.copy_registers_loop1
  apply loop.spec_decr_nat (measure := fun y => 19 - y.2.val)
    (inv := fun y => (BK y.1) ∧ DMR st H Cs Vc p q s0 y.1)
  · rintro ⟨s1, j⟩ h1
    simp only at h1
    try dsimp only
    unfold tcb.copy_registers_loop1.body
    try dsimp only
    split
    swap
    · exact (WP.spec_ok _).2 h1
    rename_i hj
    have hj' : j.val < 19 := by simpa [tcb.N_FRAME, tcb.N_GP] using hj
    simp only [lift, bind_ok]
    have hl : (UScalar.cast .Usize j : Usize).val < regs.GP_REGISTERS.val.length := by
      rw [regs.GP_REGISTERS.property]; rw [cast_usize_small (by omega)]; simp; omega
    refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec _ _ hl) fun r hr => ?_
    have hr' : r.val < 384 := by
      rw [hr]; unfold regs.GP_REGISTERS
      exact regs_lt _ _ (by simp [layout.reg.X9, layout.reg.X10, layout.reg.X11, layout.reg.X12, layout.reg.X13, layout.reg.X14, layout.reg.X15, layout.reg.X19, layout.reg.X20, layout.reg.X21, layout.reg.X22, layout.reg.X23, layout.reg.X24, layout.reg.X25, layout.reg.X26, layout.reg.X27, layout.reg.X28, layout.reg.TPIDR_EL0, layout.reg.TPIDRRO_EL0]
      ) _ (List.getElem_mem _)
    refine WP.spec_bind (P0.obj.Tcb.reg.p0 st src s1 _ hS) fun v _ => ?_
    refine WP.spec_bind (P0.regs.sanitise_for_tcb.p0 st s1 dest r v hS) fun v5 _ => ?_
    refine WP.spec_bind (obj.Tcb.set_reg.dmr (Vc := Vc) (p := p) (q := q) (v := v5) h1.1 h0 h1.2.sym h1.2.vr hd hr')
      fun s2 ⟨b2, d2⟩ => ?_
    step as ⟨j2, hj2⟩
    exact ⟨b2, h1.2.trans d2, by omega⟩
  · exact h

set_option maxHeartbeats 1000000 in
theorem tcb.copy_registers_loop2.dmr {p q : U64} {s0 s : S} {dest src i : U64} (h0 : H 0#u64 = none)
    (hd : dest ∈ H.tcbs) (h : (BK s) ∧ DMR st H Cs Vc p q s0 s) :
    tcb.copy_registers_loop2 st s dest src i ⦃ s' => (BK s') ∧ DMR st H Cs Vc p q s0 s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.copy_registers_loop2
  apply loop.spec_decr_nat (measure := fun y => 19 - y.2.val)
    (inv := fun y => (BK y.1) ∧ DMR st H Cs Vc p q s0 y.1)
  · rintro ⟨s1, j⟩ h1
    simp only at h1
    try dsimp only
    unfold tcb.copy_registers_loop2.body
    try dsimp only
    split
    swap
    · exact (WP.spec_ok _).2 h1
    rename_i hj
    have hj' : j.val < 19 := by simpa [tcb.N_FRAME, tcb.N_GP] using hj
    simp only [lift, bind_ok]
    have hl : (UScalar.cast .Usize j : Usize).val < regs.GP_REGISTERS.val.length := by
      rw [regs.GP_REGISTERS.property]; rw [cast_usize_small (by omega)]; simp; omega
    refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec _ _ hl) fun r hr => ?_
    have hr' : r.val < 384 := by
      rw [hr]; unfold regs.GP_REGISTERS
      exact regs_lt _ _ (by simp [layout.reg.X9, layout.reg.X10, layout.reg.X11, layout.reg.X12, layout.reg.X13, layout.reg.X14, layout.reg.X15, layout.reg.X19, layout.reg.X20, layout.reg.X21, layout.reg.X22, layout.reg.X23, layout.reg.X24, layout.reg.X25, layout.reg.X26, layout.reg.X27, layout.reg.X28, layout.reg.TPIDR_EL0, layout.reg.TPIDRRO_EL0]
      ) _ (List.getElem_mem _)
    refine WP.spec_bind (P0.obj.Tcb.reg.p0 st src s1 _ hS) fun v _ => ?_
    refine WP.spec_bind (P0.regs.sanitise_for_tcb.p0 st s1 dest r v hS) fun v5 _ => ?_
    refine WP.spec_bind (obj.Tcb.set_reg.dmr (Vc := Vc) (p := p) (q := q) (v := v5) h1.1 h0 h1.2.sym h1.2.vr hd hr')
      fun s2 ⟨b2, d2⟩ => ?_
    step as ⟨j2, hj2⟩
    exact ⟨b2, h1.2.trans d2, by omega⟩
  · exact h

/-- `copy_registers`' tail: `post_modify_registers` and the reschedule if `dest` is current. -/
theorem tcb.copy_tail.dmr {s2 s5 : S} (a2 : A) {dest src : U64} (h0 : H 0#u64 = none) (b5 : BK s5)
    (d5 : DMR st H Cs Vc dest src s2 s5) :
    (do
      let s6 ← tcb.post_modify_registers st s5 dest
      let t ← sched.cur_thread st s6
      let b ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq dest t
      if b then do
        let s7 ← sched.reschedule_required st s6
        ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s7, a2)
      else ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s6, a2)) ⦃ r => (BK r.2.1) ∧ DMR st H Cs Vc dest src s2 r.2.1 ⦄ := by
  unfold tcb.post_modify_registers
  simp only [bind_ok]
  refine WP.spec_bind (sched.cur_thread.spec s5) fun t1 _ => ?_
  simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
  split
  · refine WP.spec_bind (resched.dm dest b5 h0 d5.sym d5.vr) fun s7 h7 => ?_
    exact (WP.spec_ok _).2 ⟨h7.1, d5.trans (DMV.toR (DMD.toV (DM.toDMD h7.2.2)))⟩
  · exact (WP.spec_ok _).2 ⟨b5, d5⟩

set_option maxHeartbeats 4000000 in
/-- **`copy_registers` after the caller's restart is one `DMR dest src` step** (module docstring). -/
theorem tcb.copy_registers.dmr (hA : P0.ArchTotal ar) {s0 s2 : S} {a : A} {dest src flags : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R2 : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s2)
    (R : RsR st H Cs OS ia ie H.replies H.ntfns Ac extra slot s0 s2) (hd : dest ∈ H.tcbs) (hsrc : src ∈ H.tcbs) :
    tcb.copy_registers st ar s2 a dest src flags ⦃ r => (BK r.2.1) ∧ DMR st H Cs Vc dest src s2 r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hW : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  have h0 : H 0#u64 = none := R.sys.ly.h0
  unfold tcb.copy_registers
  simp only [lift, bind_ok]
  refine WP.spec_bind (Pₘ := fun r : S × A => (BK r.1) ∧ DMR st H Cs Vc dest src s2 r.1) ?_ ?_
  · split
    · refine WP.spec_mono (sched.suspend.dmr a src R.blk hsrc h0 R.sys.vr R.sym (R.na src hsrc)
        (fun hnz => (R2.jv.2.run src hsrc).resolve_left hnz) hW hsrc) ?_
      rintro ⟨s3, a3⟩ hh
      simp only [WP.uncurry'_pair] at hh ⊢
      obtain ⟨b3, d3, -, -⟩ := hh
      exact ⟨b3, ⟨d3.w, fun x _ hq hl => d3.lv x hq hq hl, d3.idle, d3.isc, d3.vr, d3.sym⟩⟩
    · exact (WP.spec_ok _).2 ⟨R.blk, DMR.refl' dest src R.sys.vr R.sym⟩
  rintro ⟨s3, a1⟩ ⟨b3, d3⟩
  try simp only [uncurry_apply_pair]
  refine WP.spec_bind (Pₘ := fun r : S × A => (BK r.1) ∧ DMR st H Cs Vc dest src s2 r.1) ?_ ?_
  · split
    · refine WP.spec_mono (sched.restart.dm hA a1 dest b3 hd h0 d3.vr d3.sym) ?_
      rintro ⟨s4, a4⟩ hh
      simp only [WP.uncurry'_pair] at hh ⊢
      obtain ⟨b4, -, d4⟩ := hh
      exact ⟨b4, d3.trans (DMV.toR (DMD.toV (DM.toDMD d4)))⟩
    · exact (WP.spec_ok _).2 ⟨b3, d3⟩
  rintro ⟨s4, a2⟩ ⟨b4, d4⟩
  try simp only [uncurry_apply_pair]
  split
  · refine WP.spec_bind (tcb.copy_registers_loop0.dmr h0 hd ⟨b4, d4⟩) fun s5 ⟨b5, d5⟩ => ?_
    refine WP.spec_bind (P0.obj.Tcb.reg.p0 st dest s5 _ hS) fun pc _ => ?_
    refine WP.spec_bind (obj.Tcb.set_reg.dmr (Vc := Vc) (p := dest) (q := src) (v := pc) b5 h0 d5.sym d5.vr hd
      (by simp [layout.reg.NEXT_IP])) fun s6 ⟨b6, d6⟩ => ?_
    have d6' := d5.trans d6
    split
    · refine WP.spec_bind (tcb.copy_registers_loop1.dmr h0 hd ⟨b6, d6'⟩) fun s7 ⟨b7, d7⟩ => ?_
      exact tcb.copy_tail.dmr a2 h0 b7 d7
    · exact tcb.copy_tail.dmr a2 h0 b6 d6'
  · split
    · refine WP.spec_bind (tcb.copy_registers_loop2.dmr h0 hd ⟨b4, d4⟩) fun s5 ⟨b5, d5⟩ => ?_
      exact tcb.copy_tail.dmr a2 h0 b5 d5
    · exact tcb.copy_tail.dmr a2 h0 b4 d4

set_option maxHeartbeats 4000000 in
/-- **CopyRegisters after the target's stall** (module docstring): the `*_armS` post. -/
theorem tcb.decode_copy_registers.armSAt (hA : P0.ArchTotal ar) {s s1 : S} {a1 : A} {t len buf : U64}
    {call : Bool} {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_copy_registers st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ ArmVsK st H OS Vc s r.2.1 ∧
        OSKeep st OS s r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hW : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  have q := D.bxi.1.choose_spec.choose_spec
  have E1 : ArmQIAt st H Cs OS Vc ia ie s s1 ∧ TabKeepOrZero st s s1 ∧ ArmVsK st H OS Vc s s1 ∧
      OSKeep st OS s s1 :=
    (fun h => ⟨h.1, h.2, ArmVsK.ofDFI I D P B d1, ds1.1⟩) (ArmQIAt.ofStall I h1 d1 ds1 vk1
      (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1) (ArmVsK.ofDFI I D P B d1))
  unfold tcb.decode_copy_registers
  refine WP.spec_bind (tcb.extra_with_length.mem _ 1#u64) ?_
  rintro r ⟨-, hx⟩
  rcases r with x | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 E1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hxm, hx0⟩ := hx x rfl
  have hxO : x ∈ OS := P.ext x hxm hx0
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun flags _ => ?_
  refine WP.spec_bind (Pₘ := fun r : core.result.Result obj.Tcb error.Exc =>
      ∀ p, r = .Ok p → p ∈ H.tcbs ∧ capA st s1 x = .Thread p) ?_ ?_
  · unfold tcb.thread_arg
    refine WP.spec_bind (WP.spec_and (D.extra s1 h1.node x hxm hx0)
      (show obj.Slot.cap st x s1 ⦃ c => c = capA st s1 x ⦄ by rw [capA_eq]; exact (WP.spec_ok _).2 rfl))
      fun c ⟨hc, ec⟩ => ?_
    have H1 : ∀ p, c = .Thread p → p ∈ H.tcbs ∧ capA st s1 x = .Thread p :=
      fun p e => ⟨hc.2.1 p e, ec.symm.trans e⟩
    clear hc ec
    cases c
    all_goals first | (simp [error.invalid_cap, WP.spec_ok]; done) | skip
    exact (WP.spec_ok _).2 fun p e => by cases e; exact H1 _ rfl
  rintro r hr
  rcases r with src | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 E1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hsrc, hcx⟩ := hr src rfl
  refine WP.spec_bind (WP.spec_and (Stalled.stallD hA (y := src) h1 d1)
    (smp.remote_tcb_stall.ds hA I.del.os I.del.vc hW (Stalled.cur0 D h1) a1 src)) ?_
  rintro ⟨s1', a1'⟩ hh
  simp only [WP.uncurry'_pair] at hh
  obtain ⟨⟨h1', d1'⟩, ds2⟩ := hh
  try simp only [uncurry_apply_pair]
  have ds1' : DS st H.tcbs OS Vc s s1' := ds1.trans ds2
  have vk1' : VsKeep st (L.ksb s) Pt s s1' := vsk_node I.del.vr q h1'.node
  refine WP.spec_bind (WP.spec_and (tcb.restart_caller.delRP I D P B Y h1' d1' ds1' vk1')
    (tcb.restart_caller.armVsK I D P B h1' d1' ds1')) ?_
  rintro s2 ⟨⟨⟨RS2, R2⟩, Q2, Z2⟩, K2⟩
  have hcs : obj.Slot.cap st x s = ok (.Thread src) := by
    rw [capA_eq, ← ds1.1.capA hxO, hcx]
  have hnS := namedT_keep hxO hcs hsrc K2.2
  refine WP.spec_mono (tcb.copy_registers.dmr (flags := flags) (a := a1') hA I R2 RS2 ht hsrc) ?_
  rintro ⟨r3, s3, a3⟩ ⟨b3, d3⟩
  have hS3 := SysL.dfMDR I.del.heap I.del.os I.del.vc (fun b hb => (R2.jv.2.w hb).2.1) RS2.blk I.del.sca
    (RS2.namedT hcap ht) hnS R2.sys d3
  have A3 := ArmQIAt.ofSusW I R2 hks P.core0 RS2.blk d3.w hS3 b3
  have vk := (ArmVsK.ofSusW I R2 hks P.core0 RS2.blk d3.w).2
  exact (fun h => ⟨h.1, h.2, ArmVsK.trans K2.1 K2.2 vk.1, OSKeep.trans' K2.2 vk.2⟩)
    (ArmQIAt.transZ (ArmQIAt.ofDelR R2 Q2 Z2.1.toVs) Z2 A3 vk)

local macro "lbl_neC" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBSetPACKeys, fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetEPTRoot,
    core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 2000000 in
/-- **TCB CopyRegisters** at `tcb.decode` (the `*_armS` post). -/
theorem tcb.decode.copyRegsSAt (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hl : lbl = fl4_abi.label.TCBCopyRegisters) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ ArmVsK st H OS Vc s r.2.1 ∧
        OSKeep st OS s r.2.1 ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  iterate 5
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_neC
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact tcb.decode_copy_registers.armSAt hA I D P B Y hks hcap h1 d1 ds1 vk1

/-- **TCB CopyRegisters keeps every capability** (the Thread arm of `decode_invocation`, `*_armS` shape). -/
theorem syscall.decode_invocation.copyRegs_armS (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBCopyRegisters)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ :=
  syscall.decode_invocation.tcbG
    (Φ := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x ∧ ArmVsK st H OS Vc s x ∧
      OSKeep st OS s x)
    ((fun h => ⟨h.1, h.2, ArmVsK.refl s, OSKeep.rfl' s⟩) (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)))
    a len blk call don fp buf
    fun _ _ e => tcb.decode.copyRegsSAt hA I D P B Y hks hcap (e.trans hl)

end Fl4ProofsA64.P1.W7.R.ST
