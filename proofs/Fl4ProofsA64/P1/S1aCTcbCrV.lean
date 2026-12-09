/-
P1 (aarch64, A64-P1 Wave-19 slot 3): **TCB `CopyRegisters` keeps the VCPU typing** (prefix `tccr_`).

`copy_registers` may `suspend src` (`vcpu::cancel_run` zeroes VCPU words, so `VKeep` fails), and its `DMR` footprint `SusW` contains every
`VcW Vc` word, so `VcTy` does not follow from `tcb.copy_registers.dmr`'s post: the top-level body is walked segment by segment.

* **`VKeep.ofRfOS`**: a user-context footprint (`XferFoot`: TCB words below offset 3328) that keeps the `OS` words keeps the `VcTy` words.
* **`tccr_J`** (`BlkOK`, a `DMR dest src` step from the caller's restart, `VcTy`), **`tccr_J.rf`**: a register-writing segment keeps it.
* **`tcb.copy_registers.vcty`**: the suspend by `sched.suspend.vcty`; the restart and the reschedule by their `DM` frames and `VKeep.ofDmW`;
  the copy loops and the `NEXT_IP` write by their `.dmr` and `.rf` lemmas and `VKeep.ofRfOS`.
* **`tcb.decode_copy_registers.vcty`**: after the target's stall, `BlkOK`, `VcTy` and the state block's base at the end.

Named premises: [P] `P0.ArchTotal`. No [J]/[W]/[S]. New file only.
-/
import Fl4ProofsA64.P1.S1aCCopyRegs
import Fl4ProofsA64.P1.S1aCTcbRsV

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "VT" s => VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Uq s

/-- **A user-context footprint keeping the `OS` words keeps the `VcTy` words** (module docstring). -/
theorem VKeep.ofRfOS {s s' : S} (h : BK s) (hV : VcOK H.tcbs H.scs H.scBits OS Vc Uq) (hv : VT s)
    (w : WritesIn st s s' (XferFoot H.tcbs ∅)) (k : OSKeep st OS s s') : VKeep st H.tcbs Vc s s' := by
  have hhi := (blk_rf h w).2.2.2
  obtain ⟨Q, R, q⟩ := h.1
  refine { ksb := w.1, vc := (fun b hb => ?_),
           bnd := (fun t ht => hhi t ht _ (by simp) (by simp) (by simp)),
           run := (fun t ht => hhi t ht 3672#u64 (by simp) (by simp) (by simp)),
           cap := cap_of_os hV k }
  obtain ⟨hal, hΩ, -⟩ := hv.w hb
  refine WritesIn.mem_eq w hal fun hF => ?_
  rcases hF with ⟨y, hy, K', hK, -, e⟩ | hu
  · exact out_ne_field (K := K') (q.omega _ hΩ) hy (q.tcbs y hy) (by omega) (by rw [e])
  · exact absurd hu (Set.notMem_empty _)

variable (st) in
/-- **The walk's invariant** from the state `s2` after the caller's restart (module docstring). -/
def tccr_J (H : Heap) (Cs Vc Uq Ac : Set U64) (dest src : U64) (s2 s : S) : Prop :=
  BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s ∧ DMR st H Cs Vc dest src s2 s ∧
    VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Uq s

/-- **A user-context segment keeps the invariant** (`VKeep.ofRfOS`, the `OS` words by `SusW.osk`). -/
theorem tccr_J.rf {s0 s2 s s' : S} {dest src : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0)
    (h : tccr_J st H Cs Vc Uq Ac dest src s2 s) (r : (BK s') ∧ DMR st H Cs Vc dest src s s')
    (w : WritesIn st s s' (XferFoot H.tcbs ∅)) : tccr_J st H Cs Vc Uq Ac dest src s2 s' :=
  ⟨r.1, h.2.1.trans r.2, h.2.2.keep (VKeep.ofRfOS h.1 I.del.vc h.2.2 w (SusW.osk I h.1 r.2.w))⟩

/-- `copy_registers`' tail keeps the VCPU typing. -/
theorem tcb.copy_tail.vcty {s0 s2 s5 : S} (a2 : A) {dest src : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0)
    (h0 : H 0#u64 = none)
    (kslo : ∀ o : U64, o.val < 224 → ∀ y ∈ OS, ¬ (y.val ≤ (wa (L.ksb s2) o).val ∧ (wa (L.ksb s2) o).val < y.val + 32))
    (h : tccr_J st H Cs Vc Uq Ac dest src s2 s5) :
    (do
      let s6 ← tcb.post_modify_registers st s5 dest
      let t ← sched.cur_thread st s6
      let b ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq dest t
      if b then do
        let s7 ← sched.reschedule_required st s6
        ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s7, a2)
      else ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s6, a2)) ⦃ r => VT r.2.1 ⦄ := by
  unfold tcb.post_modify_registers
  simp only [bind_ok]
  refine WP.spec_bind (sched.cur_thread.spec s5) fun t1 _ => ?_
  simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
  split
  · refine WP.spec_bind (resched.dm dest h.1 h0 h.2.1.sym h.2.1.vr) fun s7 h7 => ?_
    exact (WP.spec_ok _).2 (h.2.2.keep (VKeep.ofDmW h.1 I.del.os I.del.vc I.del.sca h.2.2
      (by rw [h.2.1.w.1]; exact kslo) (DmW.ofDM h7.2.2)))
  · exact (WP.spec_ok _).2 h.2.2

set_option maxHeartbeats 4000000 in
/-- **`copy_registers` after the caller's restart keeps the VCPU typing** (module docstring). -/
theorem tcb.copy_registers.vcty (hA : P0.ArchTotal ar) {s0 s2 : S} {a : A} {dest src flags : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0)
    (R2 : DelR st H Cs OS Vc Uq Ac Ty ia ie s0 s2)
    (R : RsR st H Cs OS ia ie H.replies H.ntfns Ac extra slot s0 s2) (hd : dest ∈ H.tcbs) (hsrc : src ∈ H.tcbs) :
    tcb.copy_registers st ar s2 a dest src flags ⦃ r => VT r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hW : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  have h0 : H 0#u64 = none := R.sys.ly.h0
  have hT := R.blk.1.choose_spec.choose_spec.tcbs
  have kslo := R.sys.ly.kslo
  have J2 : tccr_J st H Cs Vc Uq Ac dest src s2 s2 := ⟨R.blk, DMR.refl' dest src R.sys.vr R.sym, R2.jv.2⟩
  unfold tcb.copy_registers
  simp only [lift, bind_ok]
  refine WP.spec_bind (Pₘ := fun r : S × A => tccr_J st H Cs Vc Uq Ac dest src s2 r.1) ?_ ?_
  · split
    · refine WP.spec_mono (WP.spec_and (sched.suspend.dmr a src R.blk hsrc h0 R.sys.vr R.sym (R.na src hsrc)
        (fun hnz => (R2.jv.2.run src hsrc).resolve_left hnz) hW hsrc)
        (sched.suspend.vcty I.del.os I.del.vc I.del.sca a src R.blk R2.jv.2 hsrc (R.na src hsrc))) ?_
      rintro ⟨s3, a3⟩ ⟨hh, hv3⟩
      simp only [WP.uncurry'_pair] at hh hv3 ⊢
      obtain ⟨b3, d3, -, -⟩ := hh
      exact ⟨b3, { w := d3.w, lv := fun x _ hq hl => d3.lv x hq hq hl, idle := d3.idle, isc := d3.isc,
                   vr := d3.vr, sym := d3.sym }, hv3⟩
    · exact (WP.spec_ok _).2 J2
  rintro ⟨s3, a1⟩ J3
  try simp only [uncurry_apply_pair]
  refine WP.spec_bind (Pₘ := fun r : S × A => tccr_J st H Cs Vc Uq Ac dest src s2 r.1) ?_ ?_
  · split
    · refine WP.spec_mono (sched.restart.dm hA a1 dest J3.1 hd h0 J3.2.1.vr J3.2.1.sym) ?_
      rintro ⟨s4, a4⟩ hh
      simp only [WP.uncurry'_pair] at hh ⊢
      obtain ⟨b4, -, d4⟩ := hh
      exact ⟨b4, J3.2.1.trans (DMV.toR (DMD.toV (DM.toDMD d4))), J3.2.2.keep (VKeep.ofDmW J3.1 I.del.os I.del.vc
        I.del.sca J3.2.2 (by rw [J3.2.1.w.1]; exact kslo) (DmW.ofDM d4))⟩
    · exact (WP.spec_ok _).2 J3
  rintro ⟨s4, a2⟩ J4
  try simp only [uncurry_apply_pair]
  have TL : ∀ s5, tccr_J st H Cs Vc Uq Ac dest src s2 s5 → _ :=
    fun s5 h => tcb.copy_tail.vcty (s5 := s5) a2 I h0 kslo h
  split
  · refine WP.spec_bind (WP.spec_and (tcb.copy_registers_loop0.dmr (Vc := Vc) (src := src) h0 hd
      ⟨J4.1, DMR.refl' dest src J4.2.1.vr J4.2.1.sym⟩)
      (tcb.copy_registers_loop0.rf (s0 := s4) hT hd (WritesIn.refl _ _))) fun s5 ⟨r5, w5⟩ => ?_
    have J5 := J4.rf I r5 w5
    refine WP.spec_bind (P0.obj.Tcb.reg.p0 st dest s5 _ hS) fun pc _ => ?_
    have hn : layout.reg.NEXT_IP.val < 384 := by simp [layout.reg.NEXT_IP]
    refine WP.spec_bind (WP.spec_and (obj.Tcb.set_reg.dmr (Vc := Vc) (p := dest) (q := src) (v := pc) J5.1 h0
      J5.2.1.sym J5.2.1.vr hd hn) (obj.Tcb.set_reg.rf (v := pc) (s := s5) hT hd hn)) fun s6 ⟨r6, w6⟩ => ?_
    have J6 := J5.rf I r6 w6
    split
    · refine WP.spec_bind (WP.spec_and (tcb.copy_registers_loop1.dmr (Vc := Vc) (src := src) h0 hd
        ⟨J6.1, DMR.refl' dest src J6.2.1.vr J6.2.1.sym⟩)
        (tcb.copy_registers_loop1.rf (s0 := s6) hT hd (WritesIn.refl _ _))) fun s7 ⟨r7, w7⟩ => ?_
      exact TL s7 (J6.rf I r7 w7)
    · exact TL s6 J6
  · split
    · refine WP.spec_bind (WP.spec_and (tcb.copy_registers_loop2.dmr (Vc := Vc) (src := src) h0 hd
        ⟨J4.1, DMR.refl' dest src J4.2.1.vr J4.2.1.sym⟩)
        (tcb.copy_registers_loop2.rf (s0 := s4) hT hd (WritesIn.refl _ _))) fun s5 ⟨r5, w5⟩ => ?_
      exact TL s5 (J4.rf I r5 w5)
    · exact TL s4 J4

set_option maxHeartbeats 4000000 in
/-- **`decode_copy_registers` after the target's stall**: `BlkOK`, `VcTy` and the state block's base at the end. -/
theorem tcb.decode_copy_registers.vcty (hA : P0.ArchTotal ar) {s s1 : S} {a1 : A} {t len buf : U64}
    {call : Bool} {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s)
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_copy_registers st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      (BK r.2.1) ∧ (VT r.2.1) ∧ L.ksb r.2.1 = L.ksb s ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hW : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  have q := D.bxi.1.choose_spec.choose_spec
  have E1 : (BK s1) ∧ (VT s1) ∧ L.ksb s1 = L.ksb s := ⟨h1.bxi.blk, I.vty.keepZ ds1.2, ds1.2.ksb⟩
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
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun flags _ => ?_
  refine WP.spec_bind (Pₘ := fun r : core.result.Result obj.Tcb error.Exc => ∀ p, r = .Ok p → p ∈ H.tcbs) ?_ ?_
  · unfold tcb.thread_arg
    refine WP.spec_bind (D.extra s1 h1.node x hxm hx0) fun c hc => ?_
    have H1 : ∀ p, c = .Thread p → p ∈ H.tcbs := fun p e => hc.2.1 p e
    clear hc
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
  have hsrc := hr src rfl
  refine WP.spec_bind (WP.spec_and (Stalled.stallD hA (y := src) h1 d1)
    (smp.remote_tcb_stall.ds hA I.del.os I.del.vc hW (Stalled.cur0 D h1) a1 src)) ?_
  rintro ⟨s1', a1'⟩ hh
  simp only [WP.uncurry'_pair] at hh
  obtain ⟨⟨h1', d1'⟩, ds2⟩ := hh
  try simp only [uncurry_apply_pair]
  have ds1' : DS st H.tcbs OS Vc s s1' := ds1.trans ds2
  have vk1' : VsKeep st (L.ksb s) Pt s s1' := vsk_node I.del.vr q h1'.node
  refine WP.spec_bind (tcb.restart_caller.delRP I D P B Y h1' d1' ds1' vk1') fun s2 ⟨⟨RS2, R2⟩, _, _⟩ => ?_
  refine WP.spec_mono (WP.spec_and (tcb.copy_registers.dmr (flags := flags) (a := a1') hA I R2 RS2 ht hsrc)
    (tcb.copy_registers.vcty (flags := flags) (a := a1') hA I R2 RS2 ht hsrc)) ?_
  rintro ⟨r3, s3, a3⟩ ⟨⟨b3, d3⟩, v3⟩
  exact ⟨b3, v3, d3.w.1.trans R2.jv.ksb⟩

end Fl4ProofsA64.P1.W7.R.ST
