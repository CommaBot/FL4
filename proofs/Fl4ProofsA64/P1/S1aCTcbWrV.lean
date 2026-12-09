/-
P1 (aarch64, A64-P1 Wave-18 slot 4, G): **the real TCB `WriteRegisters` arm of `decode_invocation` with the VCPU typing** (prefix `tcwr_`).

S1aCRegs' `writeRegs_armS` walk (the stall, the caller's restart, the register loops, the optional `restart`, `reschedule_required`) is inline there, so it is
repeated here as a `DmPost`; it has no `cancel_run`, so the arm keeps the VCPU words.

* **`tcb.decode.writeRegsV`**: the walk, then `ArmQIAt.ofDMK`, S1aCTcbRsV's `VKeep.ofDmW`, `ArmVPost.ofK`.
* **`syscall.decode_invocation.writeRegs_armT`** (post `ArmTPost`).

Named premises: [P] `P0.ArchTotal`. No [S]/[J]/[W]. New file only.
-/
import Fl4ProofsA64.P1.S1aCTcbRsV
import Fl4ProofsA64.P1.S1aCRegs

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "FK" => K8.Foot st H.tcbs Cs H.frame H.scs H.scBits (EH H)

set_option maxHeartbeats 2000000 in
/-- **TCB WriteRegisters to `ArmVPost`** (module docstring). -/
theorem tcb.decode.writeRegsV (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hl : lbl = fl4_abi.label.TCBWriteRegisters) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmVPost st H Cs OS Vc ia ie Ac s r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hSA : ScApart H.scs H.scBits OS := I.del.sca
  have key : tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      DmPost st H Cs OS ia ie Ac s r.2.1 ⦄ := by
    unfold tcb.decode
    refine WP.spec_bind (smp.remote_tcb_stall.stS hA a t D.bxi) ?_
    rintro ⟨s1, a1⟩ ⟨h1, d1⟩
    try simp only [uncurry_apply_pair]
    iterate 4
      refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
      · exact lbl_ne_of_val (by simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBSetPACKeys, fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetEPTRoot, core.num.U64.MAX, U64.rMax])
    refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
    have E1 : DmPost st H Cs OS ia ie Ac s s1 :=
      DmPost.mk' (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)
        h1.bxi.blk (DmW.ofDF d1)
    unfold tcb.decode_write_registers
    refine spec_ite (fun _ => ?_) fun _ => ?_
    · simp only [error.truncated, bind_ok]; exact (WP.spec_ok _).2 E1
    refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun flags _ => ?_
    refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun w _ => ?_
    step as ⟨i, _⟩
    split
    · simp only [error.truncated, bind_ok]; exact (WP.spec_ok _).2 E1
    refine WP.spec_bind (sched.cur_thread.spec s1) fun ct _ => ?_
    simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
    split
    · simp only [error.illegal, bind_ok]; exact (WP.spec_ok _).2 E1
    refine WP.spec_bind (tcb.restart_caller.restartRK D P B Y h1 d1) fun s2 ⟨R, d2⟩ => ?_
    try simp only [lift, bind_ok]
    refine WP.spec_bind (Pₘ := fun r : S × A => DmPost st H Cs OS ia ie Ac s r.1) ?_
      (fun r hr => by obtain ⟨_, _⟩ := r; exact (WP.spec_ok _).2 hr)
    unfold tcb.write_registers
    refine WP.spec_bind (sched.cur_thread.spec s2) fun ct2 _ => ?_
    step as ⟨i2, _⟩
    refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun nn _ => ?_
    have C2 := LvC.of_blk R.blk
    have hT2 := C2.tcb
    refine WP.spec_bind (tcb.write_registers_loop0.dfR (c := L.curW s) (Ko := ∅) (s0 := s2) C2 ht
      ⟨DF.refl _, WritesIn.refl _ _⟩) fun s3 h3 => ?_
    refine WP.spec_bind (tcb.write_registers_loop1.dfR (c := L.curW s) (Ko := ∅) (s0 := s2) C2 ht h3) fun s4 h4 => ?_
    refine WP.spec_bind (P0.obj.Tcb.reg.p0 st t s4 _ hS) fun pc _ => ?_
    refine WP.spec_bind (obj.Tcb.set_reg.dfX (c := L.curW s) (Ko := ∅) (v := pc) (s := s4) (C2.of_lv h4.1.lv) ht
      (by simp [layout.reg.NEXT_IP])) fun s5 ⟨d5, w5⟩ => ?_
    unfold tcb.post_modify_registers
    simp only [bind_ok]
    have dr : DF st H Cs (L.curW s) ∅ s s5 := d2.trans (h4.1.trans d5)
    have b5 := (blk_rf R.blk (rf_trans h4.2 w5)).1
    obtain ⟨B5, Y5⟩ := SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y dr
    have k5 : OSKeep st OS s s5 := (DF.osTab I.del.heap I.del.os D.bxi B I.del.vr P.core0 dr).1
    have P5 := P.keepO k5 dr.w.1
    have fin : ∀ (s6 : S) (a6 : A), (BK s6) → FK s5 s6 → DM st H Cs t s5 s6 →
        (do
          let t_1 ← sched.cur_thread st s6
          let b ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t t_1
          if b then do
            let s7 ← sched.reschedule_required st s6
            ok (s7, a6)
          else ok (s6, a6)) ⦃ r => (BK r.1) ∧ FK s5 r.1 ∧ DM st H Cs t s5 r.1 ⦄ := by
      intro s6 a6 b6 f6 d6
      refine WP.spec_bind (sched.cur_thread.spec s6) fun t1 _ => ?_
      simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
      split
      · refine WP.spec_bind (resched.dm t b6 B.ly.h0 d6.sym d6.vr) fun s7 ⟨b7, f7, d7⟩ => ?_
        exact (WP.spec_ok _).2 ⟨b7, f6.trans f7, d6.trans d7⟩
      · exact (WP.spec_ok _).2 ⟨b6, f6, d6⟩
    have rs : ∀ (flag : Bool), (if flag then sched.restart st ar s5 a1 t else ok (s5, a1)) ⦃ r =>
        (BK r.1) ∧ FK s5 r.1 ∧ DM st H Cs t s5 r.1 ⦄ := fun flag => by
      cases flag
      · have d := DMD.refl (st := st) (H := H) (Cs := Cs) t b5 B.ly.h0 Y5 B5.vr
        exact (WP.spec_ok _).2 ⟨b5, WritesIn.refl _ _, { w := WritesIn.refl _ _, lv := d.lv, idle := d.idle, isc := d.isc, vr := d.vr, sym := d.sym }⟩
      · refine WP.spec_mono (sched.restart.dm hA a1 t b5 ht B.ly.h0 B5.vr Y5) ?_
        rintro ⟨s6, a6⟩ hh
        simpa only [WP.uncurry'_pair] using hh
    refine WP.spec_bind (rs _) ?_
    rintro ⟨s6, a6⟩ ⟨b6, f6, d6⟩
    refine WP.spec_mono (fin s6 a6 b6 f6 d6) ?_
    rintro ⟨s7, a7⟩ ⟨b7, f7, d7⟩
    exact DmPost.mk' (SysL.dfM P5 b5.bxi hSA (namedT_keep P.src hcap ht k5) B5 d7) b7
      (DmW.trans (DmW.ofDF dr) (WritesIn.mono f7 fun _ hb => Or.inr hb))
  refine WP.spec_mono key fun r d => ?_
  obtain ⟨_, s', a'⟩ := r
  exact ArmVPost.ofK I (ArmQIAt.ofDMK D P B I.del.vr hks hSA d.w d.sys d.blk) d.blk
    (VKeep.ofDmW D.bxi.blk I.del.os I.del.vc I.del.sca I.vty B.ly.kslo d.w)

/-- **The Thread arm of `decode_invocation` at WriteRegisters posts `ArmTPost`** (module docstring). -/
theorem syscall.decode_invocation.writeRegs_armT (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBWriteRegisters)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s' _ =>
      ArmTPost st H Cs OS Vc Uq ia ie Ac s s' ⦄ :=
  syscall.decode_invocation.tcbG
    (Φ := fun x => ArmTPost st H Cs OS Vc Uq ia ie Ac s x)
    (ArmTPost.refl B Y D.bxi.blk I.irq) a len blk call don fp buf
    fun _ _ e => WP.spec_mono (tcb.decode.writeRegsV hA I D P B Y hks hcap (e.trans hl)) fun _ h => ArmTPost.ofV h

end Fl4ProofsA64.P1.W7.R.ST
