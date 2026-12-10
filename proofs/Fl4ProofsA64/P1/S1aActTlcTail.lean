import Fl4ProofsA64.P1.S1aActTmoTail
import Fl4ProofsA64.P1.S1aActReplyCc
import Fl4ProofsA64.P1.S1aActFault
import Fl4ProofsA64.P1.RunVcpuKeep

/-!
P1 (aarch64, Wave 31 slot 2): **the scheduling tail of `do_reply_transfer` per call, from chain facts** (the leaf of `TlcHook`).

`TlcHook` (S1aActReplyArm) asks that `replyTailProg` (the tail of `ipc.do_reply_transfer`: `possible_switch_to`, `postpone`, or the timeout
fault `handle_timeout → send_fault_ipc → send_ipc`) keeps `BXI`, `PC` and `RunVcpuInv`. The timeout arm needs per-call transfer facts
(`SysPlace`, `DelIn`, the walk `RpWI` from the chain start `s0`), which `bxiPC`'s hooks did not carry.

* **`replyTailProg.gen`**: the program of `replyTailProg` with a state predicate `Q`: it holds at the start, after `possible_switch_to`
  and `postpone` on the SC of `i` (runnable `i`), and after the timeout fault (`hto`).
* **`replyTailProg.tlc`**: with `Q := BXI ∧ PC i ∧ RunVcpuInv`: the three arms are `RTail.switch`/`RTail.postpone` with `PC.possible_switch_to`
  and the `STATE`/`RUN_VCPU` frames of `possible_switch_to.fld`/`postpone.fld`, and the timeout fault is
  `faults.handle_timeout.schedRvXWG` (S1aActTmoTail) from `RpWI s0 s`; `BXI` comes from its `RpPI` post.
* The signature change a later `bxiPC` needs: its hooks `hHF`, `hST`, `hCF` and `hTLC` take `Cc` (the chain predicate `CcR s0 s` of
  S1aActReplyCc) at their state, and `hTLC` is `replyTailProg.tlc` with `W := Cc`.

Premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv`. No [S] / [W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Pt Ac : Set U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "BX" s => BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **`RvSt` from the frames of the `STATE` and `RUN_VCPU` words.** -/
theorem RvSt.ofFld2 {s s' : S} {T : Set U64}
    (f1 : ∀ y ∈ T, L.mem s' (core.num.U64.wrapping_add y 3328#u64) = L.mem s (core.num.U64.wrapping_add y 3328#u64))
    (f2 : ∀ y ∈ T, L.mem s' (core.num.U64.wrapping_add y 3672#u64) = L.mem s (core.num.U64.wrapping_add y 3672#u64)) :
    RvSt st T s s' := fun y hy => ⟨by rw [stA_eq]; exact f1 y hy, f2 y hy⟩

/-- **The program of `replyTailProg` over a state predicate `Q`** (module docstring). -/
theorem replyTailProg.gen (hA : P0.ArchTotal ar) {s3 : S} {a2 : A} {i ft : U64} {Q : S → Prop} (hQ : Q s3)
    (hsw : Runnable (L.mem s3 (stA i)) → L.mem s3 (scA i) ≠ 0#u64 → sched.possible_switch_to st s3 i ⦃ s4 => Q s4 ⦄)
    (hpp : Runnable (L.mem s3 (stA i)) → L.mem s3 (scA i) ≠ 0#u64 →
      sched.postpone st s3 (L.mem s3 (scA i)) ⦃ s4 => Q s4 ⦄)
    (hto : Runnable (L.mem s3 (stA i)) → ∀ badge : U64,
      faults.handle_timeout st ar s3 a2 i (error.Fault.Timeout badge) ⦃ r' => Q r'.1 ⦄) :
    replyTailProg ar st s3 a2 i ft ⦃ r' => Q r'.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold replyTailProg
  step with obj.Tcb.sc.spec as ⟨i3, ei3⟩
  step with obj.Sc.is_null.spec as ⟨b2, eb2⟩
  split
  · exact (WP.spec_ok _).2 hQ
  rename_i hb2
  have hi0 : L.mem s3 (scA i) ≠ 0#u64 := fun e => hb2 (by rw [eb2, ei3, e]; rfl)
  subst ei3
  refine WP.spec_bind (sched.is_runnable.spec' s3 i) fun b3 hb3 => ?_
  split
  swap
  · exact (WP.spec_ok _).2 hQ
  rename_i hb3t
  have hrun := hb3 hb3t
  have PP : (do
      let s4 ← sched.postpone st s3 (L.mem s3 (scA i))
      ok (s4, a2) : Result (S × A)) ⦃ r' => Q r'.1 ⦄ :=
    WP.spec_bind (hpp hrun hi0) fun s4 h4 => (WP.spec_ok _).2 h4
  have VT : (do
      let b6 ← faults.valid_timeout_handler st s3 i
      if b6 then
        if ft != fl4_abi.consts.fault.Timeout then
          let badge ← obj.Sc.badge st (L.mem s3 (scA i)) s3
          faults.handle_timeout st ar s3 a2 i (error.Fault.Timeout badge)
        else
          let s4 ← sched.postpone st s3 (L.mem s3 (scA i))
          ok (s4, a2)
      else
        let s4 ← sched.postpone st s3 (L.mem s3 (scA i))
        ok (s4, a2)) ⦃ r' => Q r'.1 ⦄ := by
    refine WP.spec_bind (P0.faults.valid_timeout_handler.p0 st s3 i hS) fun b6 _ => ?_
    split
    · split
      · exact WP.spec_bind (P0.obj.Sc.badge.p0 st _ s3 hS) fun badge _ => hto hrun badge
      · exact PP
    · exact PP
  refine WP.spec_bind (sporadic.ready.spec s3 _) fun b4 _ => ?_
  split
  · refine WP.spec_bind (sporadic.sufficient.ok hA s3 a2 _ 0#u64) fun b5 _ => ?_
    split
    · exact WP.spec_bind (hsw hrun hi0) fun s4 h4 => (WP.spec_ok _).2 h4
    · exact VT
  · exact VT

set_option maxHeartbeats 8000000 in
/-- **`TlcHook`'s leaf: the scheduling tail keeps `BXI`, `PC` and `RunVcpuInv`, from the chain's per-call facts** (module docstring). `hvm`: the
replied-to thread is not in `TS_RUNNING_VM` (after `set_thread_state i v` with `v ∈ {RUNNING, RESTART, INACTIVE}`; the hook `hST` of `bxiPC` must
carry it, with `hCF`). -/
theorem replyTailProg.tlc (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s0 s : S} (a : A)
    (i ft : U64) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (W : CcR st H Cs OS Vc ia ie Ac s0 s)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hks : HeapKsOff H (L.ksb s0)) (h : BX s) (r : RTail st H.tcbs Ac s i)
    (hP : PC st i s) (hRV : RunVcpuInv st H.tcbs s) (hvm : L.mem s (stA i) ≠ sched.TS_RUNNING_VM) :
    replyTailProg ar st s a i ft ⦃ r' => (BX r'.1) ∧ PC st i r'.1 ∧ RunVcpuInv st H.tcbs r'.1 ⦄ := by
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hSg, hS⟩ := id h
  refine replyTailProg.gen hA (Q := fun s' => (BX s') ∧ PC st i s' ∧ RunVcpuInv st H.tcbs s') ⟨h, hP, hRV⟩ ?_ ?_ ?_
  · intro hrun hi0
    have hrv : sched.possible_switch_to st s i ⦃ s4 => (BX s4) ∧ RunVcpuInv st H.tcbs s4 ⦄ :=
      WP.spec_mono (WP.spec_and (r.switch h hrun)
        (WP.spec_and (sched.possible_switch_to.fld s i h0 hB hSg r.mem (K := 3328#u64) (by simp) (by simp) (by simp) (by simp))
          (sched.possible_switch_to.fld s i h0 hB hSg r.mem (K := 3672#u64) (by simp) (by simp) (by simp) (by simp))))
        fun _ ⟨b, f1, f2⟩ => ⟨b, hRV.rvSt (RvSt.ofFld2 f1 f2)⟩
    refine WP.spec_mono (PC.possible_switch_to s i Q R h0 hB hSg r.mem hrun r.ac rfl hP _ hrv) fun s4 hh => ?_
    exact ⟨hh.1.1, hh.2, hh.1.2⟩
  · intro hrun hi0
    obtain ⟨hcS, htc, hcc⟩ := hX.2.2.bound i r.mem hi0
    have hm : scCoreA (L.mem s (scA i)) ∈ H.omega := hSg.sub _ (hX.1.fixW _ hcS).2
    have hcore := h0.omega _ hm
    have hcurE : L.curW s = L.mem s (scTcbA (L.mem s (scA i))) → L.actionW s ≠ 0#u64 := fun e h0a => by
      rw [htc] at e
      exact hP.2 h0a (fun hid => r.ni (hid.trans e)) e
    refine WP.spec_mono (WP.spec_and (WP.spec_and (r.postpone h hrun hi0)
      (WP.spec_and (sched.postpone.all s _ Q R h0 (by rw [htc]; exact r.mem) hB hX hSg (by rw [htc]; exact r.nr) hcore hcc
        (by rw [htc]; exact hrun) (by rw [htc]; exact r.na) (by rw [htc]; exact hi0) (by rw [htc]; exact r.ac hi0))
        (sched.postpone.schedAct s _ Q R h0 hSg (by rw [htc]; exact r.mem) (by rw [htc]; exact r.nr) hcore hcc hP.1 hcurE)))
      (WP.spec_and (sched.postpone.fld s _ Q R h0 (by rw [htc]; exact r.mem) (by rw [htc]; exact r.nr) hcore hcc
          (K := 3328#u64) (by simp) (by simp) (by simp) (by simp))
        (sched.postpone.fld s _ Q R h0 (by rw [htc]; exact r.mem) (by rw [htc]; exact r.nr) hcore hcc
          (K := 3672#u64) (by simp) (by simp) (by simp) (by simp)))) ?_
    rintro s4 ⟨⟨b4, ⟨Q4, R4, h4, hB4, hX4, hSg4, fr4, ea4, ec4⟩, hs4⟩, f1, f2⟩
    exact ⟨b4, ⟨hs4, CurNeW.of_frames hP.2 (Or.inl ea4) ec4 fr4.idle⟩, hRV.rvSt (RvSt.ofFld2 f1 f2)⟩
  · intro hrun badge
    have hrunI : L.mem s (stA i) ≠ sched.TS_INACTIVE := fun e => not_runnable_inactive (e ▸ hrun)
    refine WP.spec_mono (faults.handle_timeout.schedRvXWG hA a i (error.Fault.Timeout badge) Pz W.1 I hks r.cb hrunI hRV hvm
      hP.1 (Or.inr hP.2)) ?_
    rintro ⟨s2, a2⟩ hh
    simp only [WP.uncurry'_pair] at hh ⊢
    obtain ⟨hs', hRV', hpi, hn⟩ := hh
    exact ⟨hpi.1.2.2.1.bxi, ⟨hs', hn hP.2⟩, hRV'⟩

end Fl4ProofsA64.P1.W7.R.ST
