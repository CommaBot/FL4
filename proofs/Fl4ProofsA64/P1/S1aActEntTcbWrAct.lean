import Fl4ProofsA64.P1.S1aActEntTcbWrRv
import Fl4ProofsA64.P1.S1aSchedWrRegsNoRes
import Fl4ProofsA64.P1.S1aActArm
import Fl4ProofsA64.P1.S1aActYield
import Fl4ProofsA64.P1.S1aSchedRestartAct

/-!
P1 (aarch64, Wave 36 slot 2, leaf 1d): **TCB `WriteRegisters` keeps `SchedAct`** (the decode hook `InvDec`'s resume-action fact), every return path, resume included.

* **`tcb.write_registers.act`**: for a target other than the caller: without resume by S5's `noResume.keep`; with resume by S5's `sched.restart.schedAct` after the register writes (`CurKeep`, footprint `XferFoot`), and the final
  `reschedule_required` branch is not taken (`dest ≠ cur`).
* **`tcb.decode_write_registers.act`**, **`tcb.decode.writeRegsAct`**, **`syscall.decode_invocation.writeRegsAct`**: the decode (stall, `restart_caller`, `write_registers`).

Premises: [P] `P0.ArchTotal`; the decode's entry facts (`DecPre`, `Stalled`). No `[S]`/`[W]`/`[V?]`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1.W7.R.ST

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64} {U : Set U64} {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- **`write_registers` of a thread other than the caller keeps `SchedAct`** (module docstring). -/
theorem tcb.write_registers.act (hA : P0.ArchTotal ar) {s : S} {a : A} {dest : U64} {resume : Bool} {n buf : U64}
    (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hd : dest ∈ T) (hne : dest ≠ L.curW s) (hSA : SchedAct st s) :
    tcb.write_registers st ar s a dest resume n buf ⦃ r => SchedAct st r.1 ⦄ := by
  obtain ⟨Q, R, q⟩ := h.1
  cases resume
  · exact WP.spec_mono (tcb.write_registers.noResume.keep (ar := ar) (a := a) (n := n) (buf := buf) q hd hne)
      fun r k => SchedAct.ofCurKeep hSA k
  have hS : P0.StoreTotal st := L.total
  have hT := q.tcbs
  have hct : L.curW s ∈ T := q.curT
  unfold tcb.write_registers
  refine WP.spec_bind (sched.cur_thread.spec s) fun ct _ => ?_
  step as ⟨i, _⟩
  refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun nn _ => ?_
  refine WP.spec_bind (tcb.write_registers_loop0.rf (s0 := s) hT hd (WritesIn.refl _ _)) fun s1 w1 => ?_
  refine WP.spec_bind (tcb.write_registers_loop1.rf (s0 := s) hT hd w1) fun s2 w2 => ?_
  refine WP.spec_bind (P0.obj.Tcb.reg.p0 st dest s2 _ hS) fun pc _ => ?_
  refine WP.spec_bind (obj.Tcb.set_reg.rf (v := pc) (s := s2) hT hd (by simp [layout.reg.NEXT_IP])) fun s3 w3 => ?_
  refine WP.spec_bind (tcb.post_modify_registers.rf (s := s3) hT hd) fun s4 w4 => ?_
  have w := rf_trans (rf_trans w2 w3) w4
  have hn : ∀ o : U64, (o.val = 0 ∨ o.val = 8 ∨ o.val = 16 ∨ o.val = 24) →
      ¬ XferFoot T ∅ (L.nodeAt s (L.cpu s) o) := by
    rintro o ho (⟨y, hy, K, hK, -, e⟩ | hb)
    · exact node_ne_field (q.nodes _ q.cur) (by omega) hy (hT y hy) (by omega) e
    · exact hb
  have hf : ∀ K : U64, (K.val = 3328 ∨ K.val = 3464 ∨ K.val = 3592) →
      ¬ XferFoot T ∅ (core.num.U64.wrapping_add (L.curW s) K) := by
    rintro K hK (⟨y, hy, K', hK', -, e⟩ | hb)
    · exact field_ne (hT _ hct) (hT y hy) (by omega) (by omega) (fun _ => by omega) e
    · exact hb
  have k : CurKeep st s s4 := CurKeep.ofW q w hn hf
  have h4 := (blk_rf h w).1
  obtain ⟨⟨Q4, R4, q4⟩, hB4, hX4, hS4, -⟩ := h4
  simp only [↓reduceIte, bind_ok]
  refine WP.spec_bind (sched.restart.schedAct hA s4 a dest Q4 R4 q4 hd hB4 hX4 hS4 (by rw [k.1]; exact hne)
    (SchedAct.ofCurKeep hSA k)) ?_
  rintro ⟨s5, a5⟩ ⟨hs5, c5⟩
  refine WP.spec_bind (sched.cur_thread.spec s5) fun t1 ht1 => ?_
  simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
  split
  · rename_i hb
    exfalso
    have e1 : t1 = L.curW s5 := ht1
    exact hne ((of_decide_eq_true hb).trans (e1.trans (c5.trans k.1)))
  · exact (WP.spec_ok _).2 hs5

set_option maxHeartbeats 2000000 in
/-- **`decode_write_registers` after the stall keeps `SchedAct`** (module docstring). -/
theorem tcb.decode_write_registers.act (hA : P0.ArchTotal ar)
    {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : obj.Slot}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st T Cs Ω H Sg Rp Scs Nt Z U Ac s (.Thread t) extra) (h1 : Stalled st T Cs Ω H Sg Rp Scs Nt Z Ac s s1)
    (hs1 : SchedAct st s1) :
    tcb.decode_write_registers st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ _ s' _ =>
      SchedAct st s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ T := D.cap.2.1 t rfl
  unfold tcb.decode_write_registers
  split
  · simp only [error.truncated, bind_ok]; exact (WP.spec_ok _).2 hs1
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun flags _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun w _ => ?_
  step as ⟨i, _⟩
  split
  · simp only [error.truncated, bind_ok]; exact (WP.spec_ok _).2 hs1
  refine WP.spec_bind (sched.cur_thread.spec s1) fun ct ect => ?_
  have ect' : ct = L.curW s1 := ect
  simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
  split
  · simp only [error.illegal, bind_ok]; exact (WP.spec_ok _).2 hs1
  rename_i hb
  have rc : tcb.restart_caller st s1 ⦃ s2 => SchedAct st s2 ⦄ := by
    unfold tcb.restart_caller
    step with sched.cur_thread.spec as ⟨c2, ec2⟩
    obtain ⟨Q1, R1, q1⟩ := h1.bxi.blk.1
    subst ec2
    exact sched.set_thread_state.schedAct s1 _ _ q1 q1.curT hs1
  refine WP.spec_bind (WP.spec_and (h1.restart D) rc) fun s2 ⟨⟨h2, _, ec2, _⟩, hs2⟩ => ?_
  simp only [lift, bind_ok]
  refine WP.spec_bind (tcb.write_registers.act hA h2 ht ?_ hs2) ?_
  · rw [ec2, ← h1.cur, ← ect']; exact fun e => hb (by simp [e])
  rintro ⟨s3, a3⟩ h3
  exact (WP.spec_ok _).2 h3

local macro "lbl_ne4" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetEPTRoot, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 2000000 in
/-- **`tcb.decode` at `TCBWriteRegisters` keeps `SchedAct`** (the stall, the label walk, `decode_write_registers.act`). -/
theorem tcb.decode.writeRegsAct (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (hl : lbl = fl4_abi.label.TCBWriteRegisters) (hs : SchedAct st s) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r => SchedAct st r.2.1 ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (WP.spec_and (smp.remote_tcb_stall.bxi hA s a t D.bxi)
    (smp.remote_tcb_stall.schedAct hA s a t D.bxi hs)) ?_
  rintro ⟨s1, a1⟩ ⟨⟨hb1, ea, ec, eid, ecs, fld, eΩ, wn⟩, hs1, -⟩
  have h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1 := { bxi := hb1, act := ea, cur := ec, csc := ecs, fld := fld, node := wn }
  try simp only [uncurry_apply_pair, WP.uncurry'_pair]
  iterate 4
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne4
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact WP.spec_mono (tcb.decode_write_registers.act hA D h1 hs1) fun _ h => h

/-- **The Thread arm of `decode_invocation` at `TCBWriteRegisters` keeps `SchedAct`.** -/
theorem syscall.decode_invocation.writeRegsAct (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (hs : SchedAct st s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBWriteRegisters) (len slot : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s' _ =>
      SchedAct st s' ⦄ :=
  syscall.decode_invocation.tcbG (Φ := fun x => SchedAct st x) hs a len blk call don fp buf
    fun _ _ e => WP.spec_mono (tcb.decode.writeRegsAct hA D (e.trans hl) hs) fun _ h => h

end

end Fl4ProofsA64.P1
